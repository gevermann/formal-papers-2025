module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander While, Chen Chen, "QUBO
   Formulations for MIP Symmetry Detection", arXiv:2512.15070 (v1),
   https://arxiv.org/abs/2512.15070v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15070.Defs
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import PaperLib.Analysis.Matrix.SymmetricScaling
public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum
public import PaperLib.Optimization.Qubo.Assignment

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full and Reduced Symmetry-Detecting QUBOs and QUBO-Plus Formulations

Quadratic unconstrained binary optimization (QUBO) and linearly constrained QUBO-Plus formulations
for detecting mixed-integer linear programming (MIP) formulation symmetries, together with the
exact equivalence between zero-energy binary solutions and formulation symmetry pairs.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2512_15070`:

- **Binary doubly-stochastic and permutation matrix bridge**:
  `isBinaryMatrix_permMatrix`, `permMatrix_injective`,
  `isDoublyStochastic_iff_mem_doublyStochastic`,
  `isDoublyStochastic_iff_isPermutationMatrix_of_isBinary`,
  `mem_doublyStochastic_iff_exists_permMatrix_of_isBinary`.
- **Doubly-stochastic penalty, reasonable sets, and variable counts**:
  `hBMatrix`, `hBMatrix_eq_bijectionPenalty`, `hBMatrix_eq_zero_iff`, `qFull`,
  `MipProblem.piVarSet`, `MipProblem.sigmaConSet`, `MipProblem.qReduced`,
  `MipProblem.le_qReduced`, `MipProblem.qReduced_le_qFull`.
- **Full and Reduced QUBOs and symmetry characterizations**:
  `MipProblem.hFull`, `MipProblem.hFull_permMatrix_eq_zero_iff`,
  `MipProblem.prop_full_symmetry_of_hFull_eq_zero`,
  `MipProblem.prop_full_exists_hFull_eq_zero_of_isFormulationSymmetry`,
  `MipProblem.isLeast_hFull`, `MipProblem.isMinOn_hFull_iff`,
  `MipProblem.extendPiVar`, `MipProblem.extendPiVar_apply_of_mem`,
  `MipProblem.extendSigmaCon`, `MipProblem.extendSigmaCon_apply_of_mem`,
  `MipProblem.hCoeff_extendPiVar_extendSigmaCon`, `MipProblem.hReduced`,
  `MipProblem.hReduced_eq_hFull_extend`,
  `MipProblem.cor_reduced_symmetry_of_hReduced_eq_zero`,
  `MipProblem.cor_reduced_exists_hReduced_eq_zero_of_isFormulationSymmetry`,
  `MipProblem.isLeast_hReduced`, `MipProblem.isMinOn_hReduced_iff`.
- **Full and Reduced QUBO-Plus formulations**:
  `quboPlusConstraintCount`, `IsFullQuboPlusFeasible`, `MipProblem.hFullQuboPlusObj`,
  `MipProblem.isFullQuboPlus_opt_iff`, `MipProblem.isLeast_hFullQuboPlusObj`,
  `MipProblem.IsReducedQuboPlusFeasible`, `MipProblem.hReducedQuboPlusObj`,
  `MipProblem.isReducedQuboPlus_opt_iff`, `MipProblem.isLeast_hReducedQuboPlusObj`.

## Source correspondence

Formalizes Section 2.1 (reasonable permutation sets $\Pi$ and $\Sigma$, lines 106–123),
Section 2.2 (Full and Reduced QUBOs), and
Section 2.2.2 (Full and Reduced QUBO-Plus formulations) of `00ipco.tex`
(`arXiv:2512.15070v1`). All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_15070

open scoped Matrix
open PaperLib

/-! ### 1. Binary doubly-stochastic and permutation matrix bridge -/

private lemma permMatrix_apply {ι : Type*} [DecidableEq ι] (π : Equiv.Perm ι) (i j : ι) :
    π.permMatrix ℝ i j = if π i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

/-- Every permutation matrix over `ℝ` has binary `{0, 1}` entries. -/
theorem isBinaryMatrix_permMatrix {ι : Type*} [DecidableEq ι] (π : Equiv.Perm ι) :
    UnitCommitment.IsBinaryMatrix (π.permMatrix ℝ) := by
  rw [UnitCommitment.isBinaryMatrix_iff]; intro i j; rw [permMatrix_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The identity matrix over `ℝ` has binary `{0, 1}` entries. -/
theorem isBinaryMatrix_one {ι : Type*} [DecidableEq ι] :
    UnitCommitment.IsBinaryMatrix (1 : Matrix ι ι ℝ) := by
  rw [← Matrix.permMatrix_one (R := ℝ)]; exact isBinaryMatrix_permMatrix 1

/-- Distinct permutations have distinct real permutation matrices. -/
theorem permMatrix_injective {ι : Type*} [DecidableEq ι] :
    Function.Injective (fun π : Equiv.Perm ι ↦ π.permMatrix ℝ) := by
  intro π₁ π₂ h; ext i
  have hi : π₁.permMatrix ℝ i (π₁ i) = π₂.permMatrix ℝ i (π₁ i) :=
    congr_fun (congr_fun h i) (π₁ i)
  simp only [permMatrix_apply, ↓reduceIte] at hi
  split_ifs at hi with hEq
  · exact hEq.symm
  · exfalso; norm_num at hi

/-- Equivalence between `Matrix.IsDoublyStochastic` and membership in `doublyStochastic ℝ ι`. -/
theorem isDoublyStochastic_iff_mem_doublyStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : M.IsDoublyStochastic ↔ M ∈ doublyStochastic ℝ ι := by
  rw [Matrix.isDoublyStochastic_iff, mem_doublyStochastic_iff_sum]

private lemma exists_unique_one_of_binary_sum_eq_one {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hBin : ∀ k, f k = 0 ∨ f k = 1) (hSum : ∑ k, f k = 1) :
    ∃ j, f j = 1 ∧ ∀ k, k ≠ j → f k = 0 := by
  classical
  have hNonneg : ∀ k, 0 ≤ f k := fun k ↦ by rcases hBin k with h0 | h1 <;> linarith
  have hex : ∃ j, f j = 1 := by
    by_contra hno; push Not at hno
    have h0 : ∑ k, f k = 0 := Finset.sum_eq_zero fun k _ ↦ (hBin k).resolve_right (hno k)
    linarith
  rcases hex with ⟨j, hfj⟩
  refine ⟨j, hfj, fun k hkj ↦ (hBin k).resolve_right fun h1 ↦ ?_⟩
  have hle : ∑ x ∈ ({j, k} : Finset ι), f x ≤ ∑ x : ι, f x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦ hNonneg x
  rw [Finset.sum_pair hkj.symm, hfj, h1, hSum] at hle
  linarith

/-- A binary real square matrix is doubly stochastic if and only if it is a permutation matrix. -/
theorem isDoublyStochastic_iff_isPermutationMatrix_of_isBinary {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} (hBin : UnitCommitment.IsBinaryMatrix M) :
    M.IsDoublyStochastic ↔ M.IsPermutationMatrix := by
  rw [UnitCommitment.isBinaryMatrix_iff] at hBin
  constructor
  · intro hDS
    rcases Matrix.isDoublyStochastic_iff M |>.mp hDS with ⟨_, hRow, hCol⟩
    exact (Matrix.isPermutationMatrix_iff_unique_one M).mpr
      ⟨fun i ↦ exists_unique_one_of_binary_sum_eq_one (fun j ↦ hBin i j) (hRow i),
        fun j ↦ exists_unique_one_of_binary_sum_eq_one (fun i ↦ hBin i j) (hCol j)⟩
  · rw [Matrix.isPermutationMatrix_def]
    rintro ⟨π, rfl⟩
    exact (isDoublyStochastic_iff_mem_doublyStochastic _).mpr permMatrix_mem_doublyStochastic

/-- A binary real square matrix belongs to `doublyStochastic ℝ ι` if and only if it equals
`π.permMatrix ℝ` for some permutation `π : Equiv.Perm ι`. -/
theorem mem_doublyStochastic_iff_exists_permMatrix_of_isBinary {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} (hBin : UnitCommitment.IsBinaryMatrix M) :
    M ∈ doublyStochastic ℝ ι ↔ ∃ π : Equiv.Perm ι, M = π.permMatrix ℝ := by
  rw [← isDoublyStochastic_iff_mem_doublyStochastic,
    isDoublyStochastic_iff_isPermutationMatrix_of_isBinary hBin, Matrix.isPermutationMatrix_def]

/-! ### 2. Doubly-stochastic quadratic penalty -/

/-- Quadratic penalty enforcing unit row sums and unit column sums on a `k × k` real matrix:
$H_B(M) = \sum_i (\sum_{i'} M_{i i'} - 1)^2 + \sum_{i'} (\sum_i M_{i i'} - 1)^2$. -/
def hBMatrix {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  (∑ i : Fin k, (∑ i' : Fin k, M i i' - 1) ^ 2) + ∑ i' : Fin k, (∑ i : Fin k, M i i' - 1) ^ 2

lemma hBMatrix_def {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    hBMatrix M =
      (∑ i : Fin k, (∑ i' : Fin k, M i i' - 1) ^ 2) +
        ∑ i' : Fin k, (∑ i : Fin k, M i i' - 1) ^ 2 := by rfl

/-- `hBMatrix M` coincides identically with `Optimization.Qubo.bijectionPenalty M`. -/
theorem hBMatrix_eq_bijectionPenalty {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    hBMatrix M = Optimization.Qubo.bijectionPenalty M := by
  rw [hBMatrix_def, Optimization.Qubo.bijectionPenalty_def]
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun _ _ ↦ ?_) (Finset.sum_congr rfl fun _ _ ↦ ?_) <;> ring

/-- The doubly-stochastic quadratic penalty `hBMatrix` is nonnegative for every real matrix. -/
theorem hBMatrix_nonneg {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : 0 ≤ hBMatrix M := by
  rw [hBMatrix_def]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Penalty `hBMatrix M` vanishes if and only if every row sum and column sum of `M` is `1`. -/
theorem hBMatrix_eq_zero_iff {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    hBMatrix M = 0 ↔ (∀ i, ∑ i', M i i' = 1) ∧ ∀ i', ∑ i, M i i' = 1 := by
  rw [hBMatrix_def, add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [sub_eq_zero]

/-- On a binary matrix `M`, `hBMatrix M = 0` if and only if `M` is a permutation matrix. -/
theorem hBMatrix_eq_zero_iff_isPermutationMatrix_of_isBinary {k : ℕ}
    {M : Matrix (Fin k) (Fin k) ℝ} (hBin : UnitCommitment.IsBinaryMatrix M) :
    hBMatrix M = 0 ↔ M.IsPermutationMatrix := by
  have hNonneg : ∀ i i', 0 ≤ M i i' := fun i i' ↦ (hBin.isUnitBoxMatrix i i').1
  rw [hBMatrix_eq_zero_iff, ← isDoublyStochastic_iff_isPermutationMatrix_of_isBinary hBin,
    Matrix.isDoublyStochastic_iff]
  exact ⟨fun h ↦ ⟨hNonneg, h⟩, fun h ↦ h.2⟩

/-- Every permutation matrix achieves zero doubly-stochastic penalty. -/
@[simp] theorem hBMatrix_permMatrix {k : ℕ} (π : Equiv.Perm (Fin k)) :
    hBMatrix (π.permMatrix ℝ) = 0 :=
  (hBMatrix_eq_zero_iff_isPermutationMatrix_of_isBinary (isBinaryMatrix_permMatrix π)).mpr
    (Matrix.isPermutationMatrix_def _ |>.mpr ⟨π, rfl⟩)

/-- The identity matrix achieves zero doubly-stochastic penalty. -/
@[simp] theorem hBMatrix_one {k : ℕ} : hBMatrix (1 : Matrix (Fin k) (Fin k) ℝ) = 0 := by
  rw [← Matrix.permMatrix_one (R := ℝ), hBMatrix_permMatrix]

/-! ### 3. Reasonable index sets and QUBO variable counts -/

/-- Total number `n^2 + m^2` of binary decision variables in the Full QUBO formulation. -/
def qFull (m n : ℕ) : ℕ := n ^ 2 + m ^ 2

lemma qFull_def (m n : ℕ) : qFull m n = n ^ 2 + m ^ 2 := by rfl

@[simp, grind =] lemma qFull_apply (m n : ℕ) : qFull m n = n ^ 2 + m ^ 2 := by rfl

/-- Total number `2n + 2m` of linear doubly-stochastic constraints in QUBO-Plus formulations. -/
def quboPlusConstraintCount (m n : ℕ) : ℕ := 2 * n + 2 * m

lemma quboPlusConstraintCount_def (m n : ℕ) :
    quboPlusConstraintCount m n = 2 * n + 2 * m := by rfl

@[simp, grind =]
lemma quboPlusConstraintCount_apply (m n : ℕ) :
    quboPlusConstraintCount m n = 2 * n + 2 * m := by rfl

/-- Feasibility predicate for the Full QUBO-Plus formulation: binary matrices `π` and `σ` whose
columns and rows each sum to `1`. -/
def IsFullQuboPlusFeasible {m n : ℕ} (π : Matrix (Fin n) (Fin n) ℝ)
    (σ : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  UnitCommitment.IsBinaryMatrix π ∧ UnitCommitment.IsBinaryMatrix σ ∧
    (∀ j' : Fin n, ∑ j : Fin n, π j j' = 1) ∧ (∀ j : Fin n, ∑ j' : Fin n, π j j' = 1) ∧
    (∀ i' : Fin m, ∑ i : Fin m, σ i i' = 1) ∧ ∀ i : Fin m, ∑ i' : Fin m, σ i i' = 1

lemma isFullQuboPlusFeasible_def {m n : ℕ} (π : Matrix (Fin n) (Fin n) ℝ)
    (σ : Matrix (Fin m) (Fin m) ℝ) :
    IsFullQuboPlusFeasible π σ =
      (UnitCommitment.IsBinaryMatrix π ∧ UnitCommitment.IsBinaryMatrix σ ∧
        (∀ j' : Fin n, ∑ j : Fin n, π j j' = 1) ∧ (∀ j : Fin n, ∑ j' : Fin n, π j j' = 1) ∧
        (∀ i' : Fin m, ∑ i : Fin m, σ i i' = 1) ∧ ∀ i : Fin m, ∑ i' : Fin m, σ i i' = 1) := by rfl

@[simp, grind =]
lemma isFullQuboPlusFeasible_iff {m n : ℕ} {π : Matrix (Fin n) (Fin n) ℝ}
    {σ : Matrix (Fin m) (Fin m) ℝ} :
    IsFullQuboPlusFeasible π σ ↔
      UnitCommitment.IsBinaryMatrix π ∧ UnitCommitment.IsBinaryMatrix σ ∧
        (∀ j' : Fin n, ∑ j : Fin n, π j j' = 1) ∧ (∀ j : Fin n, ∑ j' : Fin n, π j j' = 1) ∧
        (∀ i' : Fin m, ∑ i : Fin m, σ i i' = 1) ∧ ∀ i : Fin m, ∑ i' : Fin m, σ i i' = 1 := by rfl

/-- A matrix pair `(π, σ)` is feasible for the Full QUBO-Plus constraints if and only if both `π`
and `σ` are permutation matrices. -/
theorem isFullQuboPlusFeasible_iff_isPermutationMatrix {m n : ℕ}
    (π : Matrix (Fin n) (Fin n) ℝ) (σ : Matrix (Fin m) (Fin m) ℝ) :
    IsFullQuboPlusFeasible π σ ↔ π.IsPermutationMatrix ∧ σ.IsPermutationMatrix := by
  constructor
  · rintro ⟨hπ, hσ, hπCol, hπRow, hσCol, hσRow⟩
    exact ⟨(hBMatrix_eq_zero_iff_isPermutationMatrix_of_isBinary hπ).mp
        ((hBMatrix_eq_zero_iff π).mpr ⟨hπRow, hπCol⟩),
      (hBMatrix_eq_zero_iff_isPermutationMatrix_of_isBinary hσ).mp
        ((hBMatrix_eq_zero_iff σ).mpr ⟨hσRow, hσCol⟩)⟩
  · rw [Matrix.isPermutationMatrix_def, Matrix.isPermutationMatrix_def]
    rintro ⟨⟨π₀, rfl⟩, ⟨σ₀, rfl⟩⟩
    obtain ⟨hπRow, hπCol⟩ := (hBMatrix_eq_zero_iff (π₀.permMatrix ℝ)).mp (hBMatrix_permMatrix π₀)
    obtain ⟨hσRow, hσCol⟩ := (hBMatrix_eq_zero_iff (σ₀.permMatrix ℝ)).mp (hBMatrix_permMatrix σ₀)
    exact ⟨isBinaryMatrix_permMatrix π₀, isBinaryMatrix_permMatrix σ₀, hπCol, hπRow, hσCol, hσRow⟩

namespace MipProblem

variable {m n : ℕ} (P : MipProblem m n)

/-- Set `Π` of reasonable variable index pairs `(j, j')` with `j' ∈ P.rVar j`. -/
noncomputable def piVarSet : Finset (Fin n × Fin n) :=
  @Finset.filter (Fin n × Fin n) (fun p ↦ p.2 ∈ P.rVar p.1) (Classical.decPred _) Finset.univ

lemma piVarSet_def :
    P.piVarSet =
      @Finset.filter (Fin n × Fin n) (fun p ↦ p.2 ∈ P.rVar p.1)
        (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
lemma mem_piVarSet_iff {p : Fin n × Fin n} : p ∈ P.piVarSet ↔ p.2 ∈ P.rVar p.1 := by
  simp [piVarSet]

lemma diag_mem_piVarSet (j : Fin n) : (j, j) ∈ P.piVarSet :=
  P.mem_piVarSet_iff.mpr (P.mem_rVar_self j)

lemma mem_piVarSet_comm {j j' : Fin n} : (j, j') ∈ P.piVarSet ↔ (j', j) ∈ P.piVarSet := by
  rw [P.mem_piVarSet_iff, P.mem_piVarSet_iff, P.mem_rVar_comm]

/-- Set `Σ` of reasonable constraint index pairs `(i, i')` with `i' ∈ P.rCon i`. -/
noncomputable def sigmaConSet : Finset (Fin m × Fin m) :=
  @Finset.filter (Fin m × Fin m) (fun p ↦ p.2 ∈ P.rCon p.1) (Classical.decPred _) Finset.univ

lemma sigmaConSet_def :
    P.sigmaConSet =
      @Finset.filter (Fin m × Fin m) (fun p ↦ p.2 ∈ P.rCon p.1)
        (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
lemma mem_sigmaConSet_iff {p : Fin m × Fin m} : p ∈ P.sigmaConSet ↔ p.2 ∈ P.rCon p.1 := by
  simp [sigmaConSet]

lemma diag_mem_sigmaConSet (i : Fin m) : (i, i) ∈ P.sigmaConSet :=
  P.mem_sigmaConSet_iff.mpr (P.mem_rCon_self i)

lemma mem_sigmaConSet_comm {i i' : Fin m} :
    (i, i') ∈ P.sigmaConSet ↔ (i', i) ∈ P.sigmaConSet := by
  rw [P.mem_sigmaConSet_iff, P.mem_sigmaConSet_iff, P.mem_rCon_comm]

/-- The cardinality of the reasonable variable pair set `P.piVarSet` equals `P.nu`. -/
theorem card_piVarSet : P.piVarSet.card = P.nu := by
  rw [P.nu_def, ← Finset.card_sigma Finset.univ P.rVar]
  refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
  · exact fun p hp ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _, P.mem_piVarSet_iff.mp hp⟩
  · exact fun a _ b _ hab ↦
      Prod.ext (congr_arg Sigma.fst hab) (eq_of_heq (Sigma.ext_iff.mp hab).2)
  · exact fun b hb ↦ ⟨(b.1, b.2), P.mem_piVarSet_iff.mpr (Finset.mem_sigma.mp hb).2, rfl⟩

/-- The cardinality of the reasonable constraint pair set `P.sigmaConSet` equals `P.mu`. -/
theorem card_sigmaConSet : P.sigmaConSet.card = P.mu := by
  rw [P.mu_def, ← Finset.card_sigma Finset.univ P.rCon]
  refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
  · exact fun p hp ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _, P.mem_sigmaConSet_iff.mp hp⟩
  · exact fun a _ b _ hab ↦
      Prod.ext (congr_arg Sigma.fst hab) (eq_of_heq (Sigma.ext_iff.mp hab).2)
  · exact fun b hb ↦ ⟨(b.1, b.2), P.mem_sigmaConSet_iff.mpr (Finset.mem_sigma.mp hb).2, rfl⟩

/-- Total number `ν + μ` of binary decision variables in the Reduced QUBO formulation. -/
noncomputable def qReduced : ℕ := P.nu + P.mu

lemma qReduced_def : P.qReduced = P.nu + P.mu := by rfl

/-- Characterization of `P.qReduced` as the sum of the cardinalities of `Π` and `Σ`. -/
theorem qReduced_eq_card : P.qReduced = P.piVarSet.card + P.sigmaConSet.card := by
  rw [P.qReduced_def, P.card_piVarSet, P.card_sigmaConSet]

/-- Lower bound `n + m ≤ P.qReduced` on the Reduced QUBO variable count. -/
theorem le_qReduced : n + m ≤ P.qReduced := by
  rw [P.qReduced_def]; exact Nat.add_le_add P.le_nu P.le_mu

/-- Upper bound `P.qReduced ≤ qFull m n` comparing Reduced and Full QUBO variable counts. -/
theorem qReduced_le_qFull : P.qReduced ≤ qFull m n := by
  rw [P.qReduced_def, qFull_def, sq, sq]; exact Nat.add_le_add P.nu_le_sq P.mu_le_sq

/-! ### 4. Full QUBO penalties and formulation symmetry equivalence -/

/-- Penalty $H_\pi(\pi) = \sum_{(j, j') \in \Pi^\complement} \pi_{j j'}^2$ eliminating
unreasonable variable assignments. -/
noncomputable def hPi (π : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ p ∈ P.piVarSetᶜ, (π p.1 p.2) ^ 2

lemma hPi_def (π : Matrix (Fin n) (Fin n) ℝ) :
    P.hPi π = ∑ p ∈ P.piVarSetᶜ, (π p.1 p.2) ^ 2 := by rfl

theorem hPi_nonneg (π : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ P.hPi π :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem hPi_eq_zero_iff (π : Matrix (Fin n) (Fin n) ℝ) :
    P.hPi π = 0 ↔ ∀ j j', (j, j') ∉ P.piVarSet → π j j' = 0 := by
  rw [P.hPi_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h j j' hmem ↦ sq_eq_zero_iff.mp (h (j, j') (Finset.mem_compl.mpr hmem)),
    fun h p hp ↦ sq_eq_zero_iff.mpr (h p.1 p.2 (Finset.mem_compl.mp hp))⟩

theorem hPi_permMatrix_eq_zero_iff (π₀ : Equiv.Perm (Fin n)) :
    P.hPi (π₀.permMatrix ℝ) = 0 ↔ ∀ j, π₀ j ∈ P.rVar j := by
  rw [P.hPi_eq_zero_iff]
  constructor
  · intro h j
    by_contra hnot
    have h0 := h j (π₀ j) (by rwa [P.mem_piVarSet_iff])
    simp at h0
  · intro h j j' hnot
    rw [permMatrix_apply]
    refine ite_eq_right_iff.mpr fun hEq ↦ False.elim (hnot ?_)
    rw [P.mem_piVarSet_iff, ← hEq]
    exact h j

/-- Penalty $H_\sigma(\sigma) = \sum_{(i, i') \in \Sigma^\complement} \sigma_{i i'}^2$ eliminating
unreasonable constraint assignments. -/
noncomputable def hSigma (σ : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ∑ p ∈ P.sigmaConSetᶜ, (σ p.1 p.2) ^ 2

lemma hSigma_def (σ : Matrix (Fin m) (Fin m) ℝ) :
    P.hSigma σ = ∑ p ∈ P.sigmaConSetᶜ, (σ p.1 p.2) ^ 2 := by rfl

theorem hSigma_nonneg (σ : Matrix (Fin m) (Fin m) ℝ) : 0 ≤ P.hSigma σ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem hSigma_eq_zero_iff (σ : Matrix (Fin m) (Fin m) ℝ) :
    P.hSigma σ = 0 ↔ ∀ i i', (i, i') ∉ P.sigmaConSet → σ i i' = 0 := by
  rw [P.hSigma_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h i i' hmem ↦ sq_eq_zero_iff.mp (h (i, i') (Finset.mem_compl.mpr hmem)),
    fun h p hp ↦ sq_eq_zero_iff.mpr (h p.1 p.2 (Finset.mem_compl.mp hp))⟩

theorem hSigma_permMatrix_eq_zero_iff (σ₀ : Equiv.Perm (Fin m)) :
    P.hSigma (σ₀.permMatrix ℝ) = 0 ↔ ∀ i, σ₀ i ∈ P.rCon i := by
  rw [P.hSigma_eq_zero_iff]
  constructor
  · intro h i
    by_contra hnot
    have h0 := h i (σ₀ i) (by rwa [P.mem_sigmaConSet_iff])
    simp at h0
  · intro h i i' hnot
    rw [permMatrix_apply]
    refine ite_eq_right_iff.mpr fun hEq ↦ False.elim (hnot ?_)
    rw [P.mem_sigmaConSet_iff, ← hEq]
    exact h i

/-- Bilinear coefficient-mismatch penalty
$H_A(\pi, \sigma) = \sum_{A_{i j} \ne A_{i' j'}} \sigma_{i i'} \pi_{j j'}$. -/
noncomputable def hCoeff (π : Matrix (Fin n) (Fin n) ℝ) (σ : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ i' : Fin m, ∑ j : Fin n, ∑ j' : Fin n,
    @ite ℝ (P.coeff i j ≠ P.coeff i' j') (Classical.dec _) (σ i i' * π j j') 0

lemma hCoeff_def (π : Matrix (Fin n) (Fin n) ℝ) (σ : Matrix (Fin m) (Fin m) ℝ) :
    P.hCoeff π σ =
      ∑ i : Fin m, ∑ i' : Fin m, ∑ j : Fin n, ∑ j' : Fin n,
        @ite ℝ (P.coeff i j ≠ P.coeff i' j') (Classical.dec _) (σ i i' * π j j') 0 := by rfl

private lemma ite_coeff_nonneg {π : Matrix (Fin n) (Fin n) ℝ} {σ : Matrix (Fin m) (Fin m) ℝ}
    (hπ : ∀ j j', 0 ≤ π j j') (hσ : ∀ i i', 0 ≤ σ i i') (i i' : Fin m) (j j' : Fin n) :
    0 ≤ @ite ℝ (P.coeff i j ≠ P.coeff i' j') (Classical.dec _) (σ i i' * π j j') 0 := by
  split_ifs
  · exact mul_nonneg (hσ i i') (hπ j j')
  · exact le_rfl

theorem hCoeff_nonneg_of_nonneg {π : Matrix (Fin n) (Fin n) ℝ} {σ : Matrix (Fin m) (Fin m) ℝ}
    (hπ : ∀ j j', 0 ≤ π j j') (hσ : ∀ i i', 0 ≤ σ i i') : 0 ≤ P.hCoeff π σ := by
  rw [P.hCoeff_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun i' _ ↦
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun j' _ ↦
      P.ite_coeff_nonneg hπ hσ i i' j j'

theorem hCoeff_nonneg_of_isBinary {π : Matrix (Fin n) (Fin n) ℝ} {σ : Matrix (Fin m) (Fin m) ℝ}
    (hπ : UnitCommitment.IsBinaryMatrix π) (hσ : UnitCommitment.IsBinaryMatrix σ) :
    0 ≤ P.hCoeff π σ :=
  P.hCoeff_nonneg_of_nonneg (fun j j' ↦ (hπ.isUnitBoxMatrix j j').1)
    (fun i i' ↦ (hσ.isUnitBoxMatrix i i').1)

theorem hCoeff_eq_zero_iff_of_nonneg {π : Matrix (Fin n) (Fin n) ℝ}
    {σ : Matrix (Fin m) (Fin m) ℝ} (hπ : ∀ j j', 0 ≤ π j j') (hσ : ∀ i i', 0 ≤ σ i i') :
    P.hCoeff π σ = 0 ↔
      ∀ i i' j j', P.coeff i j ≠ P.coeff i' j' → σ i i' * π j j' = 0 := by
  rw [P.hCoeff_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun i' _ ↦
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun j' _ ↦
      P.ite_coeff_nonneg hπ hσ i i' j j']
  simp_rw [Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun j' _ ↦ P.ite_coeff_nonneg hπ hσ _ i' j j']
  simp_rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    Finset.sum_nonneg fun j' _ ↦ P.ite_coeff_nonneg hπ hσ _ _ j j']
  simp_rw [Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ P.ite_coeff_nonneg hπ hσ _ _ _ j']
  simp

theorem hCoeff_permMatrix_eq_zero_iff (π₀ : Equiv.Perm (Fin n)) (σ₀ : Equiv.Perm (Fin m)) :
    P.hCoeff (π₀.permMatrix ℝ) (σ₀.permMatrix ℝ) = 0 ↔
      ∀ i j, P.coeff (σ₀ i) (π₀ j) = P.coeff i j := by
  have hπ0 : ∀ j j', 0 ≤ π₀.permMatrix ℝ j j' :=
    fun j j' ↦ ((isBinaryMatrix_permMatrix π₀).isUnitBoxMatrix j j').1
  have hσ0 : ∀ i i', 0 ≤ σ₀.permMatrix ℝ i i' :=
    fun i i' ↦ ((isBinaryMatrix_permMatrix σ₀).isUnitBoxMatrix i i').1
  rw [P.hCoeff_eq_zero_iff_of_nonneg hπ0 hσ0]
  constructor
  · intro h i j
    by_contra hne
    have h0 := h i (σ₀ i) j (π₀ j) (Ne.symm hne)
    simp at h0
  · intro h i i' j j' hne
    rw [permMatrix_apply, permMatrix_apply]
    by_cases hσEq : σ₀ i = i'
    · by_cases hπEq : π₀ j = j'
      · exact False.elim (hne (by rw [← hσEq, ← hπEq, h i j]))
      · simp [hσEq, hπEq]
    · simp [hσEq]

/-- Full QUBO objective $H_{\mathrm{Full}}(\pi, \sigma) =
H_{B,\pi} + H_{B,\sigma} + H_\pi + H_\sigma + H_A$. -/
noncomputable def hFull (π : Matrix (Fin n) (Fin n) ℝ) (σ : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  hBMatrix π + hBMatrix σ + P.hPi π + P.hSigma σ + P.hCoeff π σ

lemma hFull_def (π : Matrix (Fin n) (Fin n) ℝ) (σ : Matrix (Fin m) (Fin m) ℝ) :
    P.hFull π σ = hBMatrix π + hBMatrix σ + P.hPi π + P.hSigma σ + P.hCoeff π σ := by rfl

/-- `P.hFull π σ` is nonnegative for all binary matrices `π` and `σ`. -/
theorem hFull_nonneg_of_isBinary {P : MipProblem m n} {π : Matrix (Fin n) (Fin n) ℝ}
    {σ : Matrix (Fin m) (Fin m) ℝ} (hπ : UnitCommitment.IsBinaryMatrix π)
    (hσ : UnitCommitment.IsBinaryMatrix σ) : 0 ≤ P.hFull π σ := by
  rw [P.hFull_def]
  have h1 := hBMatrix_nonneg π; have h2 := hBMatrix_nonneg σ
  have h3 := P.hPi_nonneg π; have h4 := P.hSigma_nonneg σ
  have h5 := P.hCoeff_nonneg_of_isBinary hπ hσ
  linarith

/-- On binary matrices `π` and `σ`, `P.hFull π σ = 0` if and only if each of its five penalty
components vanishes individually. -/
theorem hFull_eq_zero_iff_of_isBinary {P : MipProblem m n} {π : Matrix (Fin n) (Fin n) ℝ}
    {σ : Matrix (Fin m) (Fin m) ℝ} (hπ : UnitCommitment.IsBinaryMatrix π)
    (hσ : UnitCommitment.IsBinaryMatrix σ) :
    P.hFull π σ = 0 ↔
      hBMatrix π = 0 ∧ hBMatrix σ = 0 ∧ P.hPi π = 0 ∧ P.hSigma σ = 0 ∧ P.hCoeff π σ = 0 := by
  rw [P.hFull_def]
  have h1 := hBMatrix_nonneg π; have h2 := hBMatrix_nonneg σ
  have h3 := P.hPi_nonneg π; have h4 := P.hSigma_nonneg σ
  have h5 := P.hCoeff_nonneg_of_isBinary hπ hσ
  exact ⟨fun h ↦ ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
    fun ⟨e1, e2, e3, e4, e5⟩ ↦ by linarith⟩

/-- On permutation matrices `(π₀.permMatrix ℝ, σ₀.permMatrix ℝ)`, `P.hFull` vanishes if and only
if `(π₀, σ₀)` is a formulation symmetry pair of `P`. -/
theorem hFull_permMatrix_eq_zero_iff (π₀ : Equiv.Perm (Fin n)) (σ₀ : Equiv.Perm (Fin m)) :
    P.hFull (π₀.permMatrix ℝ) (σ₀.permMatrix ℝ) = 0 ↔ P.IsFormulationSymmetryPair π₀ σ₀ := by
  rw [P.hFull_eq_zero_iff_of_isBinary (isBinaryMatrix_permMatrix π₀)
      (isBinaryMatrix_permMatrix σ₀),
    hBMatrix_permMatrix, hBMatrix_permMatrix,
    P.hPi_permMatrix_eq_zero_iff, P.hSigma_permMatrix_eq_zero_iff,
    P.hCoeff_permMatrix_eq_zero_iff, P.isFormulationSymmetryPair_iff]
  simp only [true_and, P.mem_rVar_iff, P.mem_rCon_iff, funext_iff, Function.comp_apply]
  exact ⟨fun ⟨hπ, hσ, hA⟩ ↦ ⟨fun j ↦ (hπ j).1, fun j ↦ (hπ j).2, hσ, hA⟩,
    fun ⟨hInt, hObj, hRhs, hA⟩ ↦ ⟨fun j ↦ ⟨hInt j, hObj j⟩, hRhs, hA⟩⟩

/-- Identity permutation matrices always achieve Full QUBO objective value `0`. -/
@[simp]
theorem hFull_one_eq_zero : P.hFull 1 1 = 0 := by
  rw [← Matrix.permMatrix_one (R := ℝ), ← Matrix.permMatrix_one (R := ℝ),
    P.hFull_permMatrix_eq_zero_iff]
  exact P.isFormulationSymmetryPair_iff.mpr ⟨fun _ ↦ Iff.rfl, rfl, rfl, fun _ _ ↦ rfl⟩

/-- Every zero-energy binary solution `(π, σ)` of the Full QUBO comes from a pair `(π₀, σ₀)` of
permutations forming a formulation symmetry pair of `P`. -/
theorem prop_full_symmetry_of_hFull_eq_zero {P : MipProblem m n}
    {π : Matrix (Fin n) (Fin n) ℝ} {σ : Matrix (Fin m) (Fin m) ℝ}
    (hπ : UnitCommitment.IsBinaryMatrix π) (hσ : UnitCommitment.IsBinaryMatrix σ)
    (hZero : P.hFull π σ = 0) :
    ∃ (π₀ : Equiv.Perm (Fin n)) (σ₀ : Equiv.Perm (Fin m)),
      π = π₀.permMatrix ℝ ∧ σ = σ₀.permMatrix ℝ ∧ P.IsFormulationSymmetryPair π₀ σ₀ := by
  obtain ⟨hBπ, hBσ, _, _, _⟩ := (P.hFull_eq_zero_iff_of_isBinary hπ hσ).mp hZero
  obtain ⟨π₀, rfl⟩ := Matrix.isPermutationMatrix_def _ |>.mp
    ((hBMatrix_eq_zero_iff_isPermutationMatrix_of_isBinary hπ).mp hBπ)
  obtain ⟨σ₀, rfl⟩ := Matrix.isPermutationMatrix_def _ |>.mp
    ((hBMatrix_eq_zero_iff_isPermutationMatrix_of_isBinary hσ).mp hBσ)
  exact ⟨π₀, σ₀, rfl, rfl, (P.hFull_permMatrix_eq_zero_iff π₀ σ₀).mp hZero⟩

/-- Every zero-energy binary solution `(π, σ)` of the Full QUBO yields a variable formulation
symmetry `π₀` representing `π`. -/
theorem prop_full_isFormulationSymmetry_of_hFull_eq_zero {P : MipProblem m n}
    {π : Matrix (Fin n) (Fin n) ℝ} {σ : Matrix (Fin m) (Fin m) ℝ}
    (hπ : UnitCommitment.IsBinaryMatrix π) (hσ : UnitCommitment.IsBinaryMatrix σ)
    (hZero : P.hFull π σ = 0) :
    ∃ π₀ : Equiv.Perm (Fin n), π = π₀.permMatrix ℝ ∧ P.IsFormulationSymmetry π₀ := by
  obtain ⟨π₀, σ₀, rfl, _, hPair⟩ := P.prop_full_symmetry_of_hFull_eq_zero hπ hσ hZero
  exact ⟨π₀, rfl, P.isFormulationSymmetry_iff.mpr ⟨σ₀, hPair⟩⟩

/-- Conversely, for every variable formulation symmetry `π₀` of `P`, there exists a corresponding
constraint permutation `σ₀` such that `(π₀.permMatrix ℝ, σ₀.permMatrix ℝ)` achieves `P.hFull = 0`.
-/
theorem prop_full_exists_hFull_eq_zero_of_isFormulationSymmetry {P : MipProblem m n}
    {π₀ : Equiv.Perm (Fin n)} (hSym : P.IsFormulationSymmetry π₀) :
    ∃ σ₀ : Equiv.Perm (Fin m),
      P.IsFormulationSymmetryPair π₀ σ₀ ∧
      P.hFull (π₀.permMatrix ℝ) (σ₀.permMatrix ℝ) = 0 := by
  obtain ⟨σ₀, hPair⟩ := P.isFormulationSymmetry_iff.mp hSym
  exact ⟨σ₀, hPair, (P.hFull_permMatrix_eq_zero_iff π₀ σ₀).mpr hPair⟩

/-- The minimum binary objective value of `P.hFull` is `0`, attained at `(1, 1)`. -/
theorem isLeast_hFull :
    IsLeast
      {v : ℝ | ∃ (π : Matrix (Fin n) (Fin n) ℝ) (σ : Matrix (Fin m) (Fin m) ℝ),
        UnitCommitment.IsBinaryMatrix π ∧ UnitCommitment.IsBinaryMatrix σ ∧ P.hFull π σ = v}
      0 :=
  ⟨⟨1, 1, isBinaryMatrix_one, isBinaryMatrix_one, P.hFull_one_eq_zero⟩,
    by rintro v ⟨π, σ, hπ, hσ, rfl⟩; exact P.hFull_nonneg_of_isBinary hπ hσ⟩

/-- A binary matrix pair `(π, σ)` minimizes `P.hFull` over all binary matrix pairs if and only if
`(π, σ)` equals `(π₀.permMatrix ℝ, σ₀.permMatrix ℝ)` for a formulation symmetry pair `(π₀, σ₀)`
of `P`. -/
theorem isMinOn_hFull_iff {P : MipProblem m n} {π : Matrix (Fin n) (Fin n) ℝ}
    {σ : Matrix (Fin m) (Fin m) ℝ} (hπ : UnitCommitment.IsBinaryMatrix π)
    (hσ : UnitCommitment.IsBinaryMatrix σ) :
    IsMinOn (fun x : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin m) (Fin m) ℝ ↦ P.hFull x.1 x.2)
      {x | UnitCommitment.IsBinaryMatrix x.1 ∧ UnitCommitment.IsBinaryMatrix x.2} (π, σ) ↔
      ∃ (π₀ : Equiv.Perm (Fin n)) (σ₀ : Equiv.Perm (Fin m)),
        π = π₀.permMatrix ℝ ∧ σ = σ₀.permMatrix ℝ ∧ P.IsFormulationSymmetryPair π₀ σ₀ := by
  rw [isMinOn_iff]
  constructor
  · intro hMin
    have hLe : P.hFull π σ ≤ P.hFull 1 1 :=
      hMin (1, 1) ⟨isBinaryMatrix_one, isBinaryMatrix_one⟩
    rw [P.hFull_one_eq_zero] at hLe
    exact P.prop_full_symmetry_of_hFull_eq_zero hπ hσ
      (le_antisymm hLe (P.hFull_nonneg_of_isBinary hπ hσ))
  · rintro ⟨π₀, σ₀, rfl, rfl, hPair⟩ ⟨π', σ'⟩ ⟨hπ', hσ'⟩
    rw [(P.hFull_permMatrix_eq_zero_iff π₀ σ₀).mpr hPair]
    exact P.hFull_nonneg_of_isBinary hπ' hσ'

/-! ### 5. Reduced QUBO, zero-extension maps, and symmetry equivalence -/

/-- Zero-extension of reduced variable decision vector `πR : P.piVarSet → ℝ` to an `n × n` matrix
by fixing entries outside `Π` to `0`. -/
noncomputable def extendPiVar (πR : P.piVarSet → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j j' ↦ if h : (j, j') ∈ P.piVarSet then πR ⟨(j, j'), h⟩ else 0

lemma extendPiVar_def (πR : P.piVarSet → ℝ) :
    P.extendPiVar πR =
      Matrix.of fun j j' ↦ if h : (j, j') ∈ P.piVarSet then πR ⟨(j, j'), h⟩ else 0 := by rfl

@[simp]
lemma extendPiVar_apply (πR : P.piVarSet → ℝ) (j j' : Fin n) :
    P.extendPiVar πR j j' = if h : (j, j') ∈ P.piVarSet then πR ⟨(j, j'), h⟩ else 0 := by rfl

@[simp 1100]
theorem extendPiVar_apply_of_mem {πR : P.piVarSet → ℝ} {j j' : Fin n}
    (h : (j, j') ∈ P.piVarSet) : P.extendPiVar πR j j' = πR ⟨(j, j'), h⟩ :=
  by simp [h]

/-- Zero-extension of reduced constraint decision vector `σR : P.sigmaConSet → ℝ` to an `m × m`
matrix by fixing entries outside `Σ` to `0`. -/
noncomputable def extendSigmaCon (σR : P.sigmaConSet → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i i' ↦ if h : (i, i') ∈ P.sigmaConSet then σR ⟨(i, i'), h⟩ else 0

lemma extendSigmaCon_def (σR : P.sigmaConSet → ℝ) :
    P.extendSigmaCon σR =
      Matrix.of fun i i' ↦ if h : (i, i') ∈ P.sigmaConSet then σR ⟨(i, i'), h⟩ else 0 := by rfl

@[simp]
lemma extendSigmaCon_apply (σR : P.sigmaConSet → ℝ) (i i' : Fin m) :
    P.extendSigmaCon σR i i' =
      if h : (i, i') ∈ P.sigmaConSet then σR ⟨(i, i'), h⟩ else 0 := by rfl

@[simp 1100]
theorem extendSigmaCon_apply_of_mem {σR : P.sigmaConSet → ℝ} {i i' : Fin m}
    (h : (i, i') ∈ P.sigmaConSet) : P.extendSigmaCon σR i i' = σR ⟨(i, i'), h⟩ :=
  by simp [h]

/-- Restriction of an `n × n` variable matrix `π` to the reasonable variable set `P.piVarSet`. -/
def restrictPiVar (π : Matrix (Fin n) (Fin n) ℝ) : P.piVarSet → ℝ := fun p ↦ π p.1.1 p.1.2

lemma restrictPiVar_def (π : Matrix (Fin n) (Fin n) ℝ) :
    P.restrictPiVar π = fun p ↦ π p.1.1 p.1.2 := by rfl

@[simp]
lemma restrictPiVar_apply (π : Matrix (Fin n) (Fin n) ℝ) (p : P.piVarSet) :
    P.restrictPiVar π p = π p.1.1 p.1.2 := by rfl

/-- Restriction of an `m × m` constraint matrix `σ` to the reasonable constraint set
`P.sigmaConSet`. -/
def restrictSigmaCon (σ : Matrix (Fin m) (Fin m) ℝ) : P.sigmaConSet → ℝ := fun p ↦ σ p.1.1 p.1.2

lemma restrictSigmaCon_def (σ : Matrix (Fin m) (Fin m) ℝ) :
    P.restrictSigmaCon σ = fun p ↦ σ p.1.1 p.1.2 := by rfl

@[simp]
lemma restrictSigmaCon_apply (σ : Matrix (Fin m) (Fin m) ℝ) (p : P.sigmaConSet) :
    P.restrictSigmaCon σ p = σ p.1.1 p.1.2 := by rfl

@[simp]
theorem restrictPiVar_extendPiVar (πR : P.piVarSet → ℝ) :
    P.restrictPiVar (P.extendPiVar πR) = πR := by ext ⟨⟨j, j'⟩, hp⟩; simp [hp]

@[simp]
theorem restrictSigmaCon_extendSigmaCon (σR : P.sigmaConSet → ℝ) :
    P.restrictSigmaCon (P.extendSigmaCon σR) = σR := by ext ⟨⟨i, i'⟩, hp⟩; simp [hp]

theorem extendPiVar_restrictPiVar_of_hPi_eq_zero {P : MipProblem m n}
    {π : Matrix (Fin n) (Fin n) ℝ} (h : P.hPi π = 0) :
    P.extendPiVar (P.restrictPiVar π) = π := by
  have h0 := (P.hPi_eq_zero_iff π).mp h
  ext j j'; rw [P.extendPiVar_apply]
  split_ifs with hmem
  · rfl
  · exact (h0 j j' hmem).symm

theorem extendSigmaCon_restrictSigmaCon_of_hSigma_eq_zero {P : MipProblem m n}
    {σ : Matrix (Fin m) (Fin m) ℝ} (h : P.hSigma σ = 0) :
    P.extendSigmaCon (P.restrictSigmaCon σ) = σ := by
  have h0 := (P.hSigma_eq_zero_iff σ).mp h
  ext i i'; rw [P.extendSigmaCon_apply]
  split_ifs with hmem
  · rfl
  · exact (h0 i i' hmem).symm

theorem isBinaryMatrix_extendPiVar_iff {πR : P.piVarSet → ℝ} :
    UnitCommitment.IsBinaryMatrix (P.extendPiVar πR) ↔ UnitCommitment.IsBinaryVec πR := by
  rw [UnitCommitment.isBinaryMatrix_iff, UnitCommitment.isBinaryVec_iff]
  refine ⟨fun h ⟨⟨j, j'⟩, hp⟩ ↦ by simpa [hp] using h j j', fun h j j' ↦ ?_⟩
  rw [P.extendPiVar_apply]; split_ifs with hp
  · exact h ⟨(j, j'), hp⟩
  · exact Or.inl rfl

theorem isBinaryMatrix_extendSigmaCon_iff {σR : P.sigmaConSet → ℝ} :
    UnitCommitment.IsBinaryMatrix (P.extendSigmaCon σR) ↔ UnitCommitment.IsBinaryVec σR := by
  rw [UnitCommitment.isBinaryMatrix_iff, UnitCommitment.isBinaryVec_iff]
  refine ⟨fun h ⟨⟨i, i'⟩, hp⟩ ↦ by simpa [hp] using h i i', fun h i i' ↦ ?_⟩
  rw [P.extendSigmaCon_apply]; split_ifs with hp
  · exact h ⟨(i, i'), hp⟩
  · exact Or.inl rfl

theorem isBinaryVec_restrictPiVar {P : MipProblem m n} {π : Matrix (Fin n) (Fin n) ℝ}
    (h : UnitCommitment.IsBinaryMatrix π) : UnitCommitment.IsBinaryVec (P.restrictPiVar π) := by
  rw [UnitCommitment.isBinaryVec_iff]; rw [UnitCommitment.isBinaryMatrix_iff] at h
  exact fun p ↦ h p.1.1 p.1.2

theorem isBinaryVec_restrictSigmaCon {P : MipProblem m n} {σ : Matrix (Fin m) (Fin m) ℝ}
    (h : UnitCommitment.IsBinaryMatrix σ) :
    UnitCommitment.IsBinaryVec (P.restrictSigmaCon σ) := by
  rw [UnitCommitment.isBinaryVec_iff]; rw [UnitCommitment.isBinaryMatrix_iff] at h
  exact fun p ↦ h p.1.1 p.1.2

/-- Zero-extended reduced variable matrices automatically satisfy `P.hPi = 0`. -/
@[simp] theorem hPi_extendPiVar (πR : P.piVarSet → ℝ) : P.hPi (P.extendPiVar πR) = 0 := by
  rw [P.hPi_eq_zero_iff]; intro j j' hnot; simp [hnot]

/-- Zero-extended reduced constraint matrices automatically satisfy `P.hSigma = 0`. -/
@[simp] theorem hSigma_extendSigmaCon (σR : P.sigmaConSet → ℝ) :
    P.hSigma (P.extendSigmaCon σR) = 0 := by
  rw [P.hSigma_eq_zero_iff]; intro i i' hnot; simp [hnot]

/-- Row sum of `P.extendPiVar πR` reduces to the sum over the reasonable set `P.rVar j`. -/
theorem sum_row_extendPiVar (πR : P.piVarSet → ℝ) (j : Fin n) :
    ∑ j' : Fin n, P.extendPiVar πR j j' = ∑ j' ∈ P.rVar j, P.extendPiVar πR j j' := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j' _ hj' ↦ ?_
  have hnot : (j, j') ∉ P.piVarSet := by rwa [P.mem_piVarSet_iff]
  simp [hnot]

/-- Column sum of `P.extendPiVar πR` reduces to the sum over the reasonable set `P.rVar j'`. -/
theorem sum_col_extendPiVar (πR : P.piVarSet → ℝ) (j' : Fin n) :
    ∑ j : Fin n, P.extendPiVar πR j j' = ∑ j ∈ P.rVar j', P.extendPiVar πR j j' := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  have hnot : (j, j') ∉ P.piVarSet := by rwa [P.mem_piVarSet_iff, P.mem_rVar_comm]
  simp [hnot]

/-- Row sum of `P.extendSigmaCon σR` reduces to the sum over the reasonable set `P.rCon i`. -/
theorem sum_row_extendSigmaCon (σR : P.sigmaConSet → ℝ) (i : Fin m) :
    ∑ i' : Fin m, P.extendSigmaCon σR i i' = ∑ i' ∈ P.rCon i, P.extendSigmaCon σR i i' := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i' _ hi' ↦ ?_
  have hnot : (i, i') ∉ P.sigmaConSet := by rwa [P.mem_sigmaConSet_iff]
  simp [hnot]

/-- Column sum of `P.extendSigmaCon σR` reduces to the sum over the reasonable set `P.rCon i'`. -/
theorem sum_col_extendSigmaCon (σR : P.sigmaConSet → ℝ) (i' : Fin m) :
    ∑ i : Fin m, P.extendSigmaCon σR i i' = ∑ i ∈ P.rCon i', P.extendSigmaCon σR i i' := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  have hnot : (i, i') ∉ P.sigmaConSet := by rwa [P.mem_sigmaConSet_iff, P.mem_rCon_comm]
  simp [hnot]

/-- On zero-extended reduced vectors `(πR, σR)`, the bilinear coefficient-mismatch penalty
`P.hCoeff` restricts to the sum over pairs in `P.sigmaConSet` and `P.piVarSet`. -/
theorem hCoeff_extendPiVar_extendSigmaCon (πR : P.piVarSet → ℝ) (σR : P.sigmaConSet → ℝ) :
    P.hCoeff (P.extendPiVar πR) (P.extendSigmaCon σR) =
      ∑ q : P.sigmaConSet, ∑ p : P.piVarSet,
        @ite ℝ (P.coeff q.1.1 p.1.1 ≠ P.coeff q.1.2 p.1.2) (Classical.dec _)
          (σR q * πR p) 0 := by
  rw [P.hCoeff_def]
  have hInner (i i' : Fin m) :
      (∑ j : Fin n, ∑ j' : Fin n,
        @ite ℝ (P.coeff i j ≠ P.coeff i' j') (Classical.dec _)
          (P.extendSigmaCon σR i i' * P.extendPiVar πR j j') 0) =
        ∑ p : P.piVarSet,
          @ite ℝ (P.coeff i p.1.1 ≠ P.coeff i' p.1.2) (Classical.dec _)
            (P.extendSigmaCon σR i i' * πR p) 0 := by
    trans ∑ p : Fin n × Fin n,
        @ite ℝ (P.coeff i p.1 ≠ P.coeff i' p.2) (Classical.dec _)
          (P.extendSigmaCon σR i i' * P.extendPiVar πR p.1 p.2) 0
    · exact (Fintype.sum_prod_type fun p : Fin n × Fin n ↦
        @ite ℝ (P.coeff i p.1 ≠ P.coeff i' p.2) (Classical.dec _)
          (P.extendSigmaCon σR i i' * P.extendPiVar πR p.1 p.2) 0).symm
    have hSub :
        (∑ p : Fin n × Fin n,
          @ite ℝ (P.coeff i p.1 ≠ P.coeff i' p.2) (Classical.dec _)
            (P.extendSigmaCon σR i i' * P.extendPiVar πR p.1 p.2) 0) =
          ∑ p ∈ P.piVarSet,
            @ite ℝ (P.coeff i p.1 ≠ P.coeff i' p.2) (Classical.dec _)
              (P.extendSigmaCon σR i i' * P.extendPiVar πR p.1 p.2) 0 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
      have h0 : P.extendPiVar πR p.1 p.2 = 0 := by
        rw [P.extendPiVar_apply]
        exact dite_eq_right_iff.mpr fun hm ↦ False.elim (hp hm)
      rw [h0, mul_zero, ite_self]
    rw [hSub, ← Finset.sum_coe_sort P.piVarSet]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [P.extendPiVar_apply_of_mem p.2]
  simp_rw [hInner]
  trans ∑ q : Fin m × Fin m, ∑ p : P.piVarSet,
      @ite ℝ (P.coeff q.1 p.1.1 ≠ P.coeff q.2 p.1.2) (Classical.dec _)
        (P.extendSigmaCon σR q.1 q.2 * πR p) 0
  · exact (Fintype.sum_prod_type fun q : Fin m × Fin m ↦ ∑ p : P.piVarSet,
      @ite ℝ (P.coeff q.1 p.1.1 ≠ P.coeff q.2 p.1.2) (Classical.dec _)
        (P.extendSigmaCon σR q.1 q.2 * πR p) 0).symm
  have hOuter :
      (∑ q : Fin m × Fin m, ∑ p : P.piVarSet,
        @ite ℝ (P.coeff q.1 p.1.1 ≠ P.coeff q.2 p.1.2) (Classical.dec _)
          (P.extendSigmaCon σR q.1 q.2 * πR p) 0) =
        ∑ q ∈ P.sigmaConSet, ∑ p : P.piVarSet,
          @ite ℝ (P.coeff q.1 p.1.1 ≠ P.coeff q.2 p.1.2) (Classical.dec _)
            (P.extendSigmaCon σR q.1 q.2 * πR p) 0 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ ?_
    have h0 : P.extendSigmaCon σR q.1 q.2 = 0 := by
      rw [P.extendSigmaCon_apply]
      exact dite_eq_right_iff.mpr fun hm ↦ False.elim (hq hm)
    simp only [h0, zero_mul, ite_self, Finset.sum_const_zero]
  rw [hOuter, ← Finset.sum_coe_sort P.sigmaConSet]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  rw [P.extendSigmaCon_apply_of_mem q.2]

/-- Matrix-level Reduced QUBO sum $H_{B,\pi} + H_{B,\sigma} + H_A$ without $H_\pi, H_\sigma$. -/
noncomputable def hReducedMat (π : Matrix (Fin n) (Fin n) ℝ) (σ : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  hBMatrix π + hBMatrix σ + P.hCoeff π σ

lemma hReducedMat_def (π : Matrix (Fin n) (Fin n) ℝ) (σ : Matrix (Fin m) (Fin m) ℝ) :
    P.hReducedMat π σ = hBMatrix π + hBMatrix σ + P.hCoeff π σ := by rfl

/-- Reduced QUBO objective $H_{\mathrm{Reduced}}(\Pi, \Sigma)$ evaluated on reduced variable and
constraint decision vectors by zero-extending outside $\Pi$ and $\Sigma$. -/
noncomputable def hReduced (πR : P.piVarSet → ℝ) (σR : P.sigmaConSet → ℝ) : ℝ :=
  P.hReducedMat (P.extendPiVar πR) (P.extendSigmaCon σR)

lemma hReduced_def (πR : P.piVarSet → ℝ) (σR : P.sigmaConSet → ℝ) :
    P.hReduced πR σR = P.hReducedMat (P.extendPiVar πR) (P.extendSigmaCon σR) := by rfl

/-- Evaluating `P.hReduced` on `(πR, σR)` coincides identically with evaluating `P.hFull` on the
zero-extended matrices `(P.extendPiVar πR, P.extendSigmaCon σR)`. -/
theorem hReduced_eq_hFull_extend (πR : P.piVarSet → ℝ) (σR : P.sigmaConSet → ℝ) :
    P.hReduced πR σR = P.hFull (P.extendPiVar πR) (P.extendSigmaCon σR) := by
  rw [P.hReduced_def, P.hReducedMat_def, P.hFull_def, P.hPi_extendPiVar, P.hSigma_extendSigmaCon]
  ring

/-- `P.hReduced πR σR` is nonnegative on all binary reduced vectors `πR` and `σR`. -/
theorem hReduced_nonneg_of_isBinary {P : MipProblem m n} {πR : P.piVarSet → ℝ}
    {σR : P.sigmaConSet → ℝ} (hπ : UnitCommitment.IsBinaryVec πR)
    (hσ : UnitCommitment.IsBinaryVec σR) : 0 ≤ P.hReduced πR σR := by
  rw [P.hReduced_eq_hFull_extend]
  exact P.hFull_nonneg_of_isBinary (P.isBinaryMatrix_extendPiVar_iff.mpr hπ)
    (P.isBinaryMatrix_extendSigmaCon_iff.mpr hσ)

/-- Restricting the identity matrices `(1, 1)` to `Π` and `Σ` achieves `P.hReduced = 0`. -/
theorem hReduced_restrict_one_eq_zero :
    P.hReduced (P.restrictPiVar 1) (P.restrictSigmaCon 1) = 0 := by
  have hPi1 : P.hPi 1 = 0 := by
    rw [← Matrix.permMatrix_one (R := ℝ), P.hPi_permMatrix_eq_zero_iff]; exact P.mem_rVar_self
  have hSig1 : P.hSigma 1 = 0 := by
    rw [← Matrix.permMatrix_one (R := ℝ), P.hSigma_permMatrix_eq_zero_iff]; exact P.mem_rCon_self
  rw [P.hReduced_eq_hFull_extend, P.extendPiVar_restrictPiVar_of_hPi_eq_zero hPi1,
    P.extendSigmaCon_restrictSigmaCon_of_hSigma_eq_zero hSig1, P.hFull_one_eq_zero]

/-- Every zero-energy binary solution `(πR, σR)` of the Reduced QUBO zero-extends to permutation
matrices `(π₀.permMatrix ℝ, σ₀.permMatrix ℝ)` for a formulation symmetry pair `(π₀, σ₀)`. -/
theorem cor_reduced_symmetry_of_hReduced_eq_zero {P : MipProblem m n}
    {πR : P.piVarSet → ℝ} {σR : P.sigmaConSet → ℝ}
    (hπ : UnitCommitment.IsBinaryVec πR) (hσ : UnitCommitment.IsBinaryVec σR)
    (hZero : P.hReduced πR σR = 0) :
    ∃ (π₀ : Equiv.Perm (Fin n)) (σ₀ : Equiv.Perm (Fin m)),
      P.extendPiVar πR = π₀.permMatrix ℝ ∧ P.extendSigmaCon σR = σ₀.permMatrix ℝ ∧
      P.IsFormulationSymmetryPair π₀ σ₀ := by
  rw [P.hReduced_eq_hFull_extend] at hZero
  exact P.prop_full_symmetry_of_hFull_eq_zero (P.isBinaryMatrix_extendPiVar_iff.mpr hπ)
    (P.isBinaryMatrix_extendSigmaCon_iff.mpr hσ) hZero

/-- Every zero-energy binary solution `(πR, σR)` of the Reduced QUBO induces a variable
formulation symmetry `π₀` whose permutation matrix equals `P.extendPiVar πR`. -/
theorem cor_reduced_isFormulationSymmetry_of_hReduced_eq_zero {P : MipProblem m n}
    {πR : P.piVarSet → ℝ} {σR : P.sigmaConSet → ℝ}
    (hπ : UnitCommitment.IsBinaryVec πR) (hσ : UnitCommitment.IsBinaryVec σR)
    (hZero : P.hReduced πR σR = 0) :
    ∃ π₀ : Equiv.Perm (Fin n),
      P.extendPiVar πR = π₀.permMatrix ℝ ∧ P.IsFormulationSymmetry π₀ := by
  obtain ⟨π₀, σ₀, hExt, _, hPair⟩ := P.cor_reduced_symmetry_of_hReduced_eq_zero hπ hσ hZero
  exact ⟨π₀, hExt, P.isFormulationSymmetry_iff.mpr ⟨σ₀, hPair⟩⟩

/-- Conversely, for every variable formulation symmetry `π₀` of `P`, there exists a corresponding
constraint permutation `σ₀` whose restrictions to `Π` and `Σ` recover `(π₀.permMatrix ℝ,
σ₀.permMatrix ℝ)` under zero-extension and achieve `P.hReduced = 0`. -/
theorem cor_reduced_exists_hReduced_eq_zero_of_isFormulationSymmetry {P : MipProblem m n}
    {π₀ : Equiv.Perm (Fin n)} (hSym : P.IsFormulationSymmetry π₀) :
    ∃ σ₀ : Equiv.Perm (Fin m),
      P.IsFormulationSymmetryPair π₀ σ₀ ∧
      P.extendPiVar (P.restrictPiVar (π₀.permMatrix ℝ)) = π₀.permMatrix ℝ ∧
      P.extendSigmaCon (P.restrictSigmaCon (σ₀.permMatrix ℝ)) = σ₀.permMatrix ℝ ∧
      P.hReduced (P.restrictPiVar (π₀.permMatrix ℝ))
        (P.restrictSigmaCon (σ₀.permMatrix ℝ)) = 0 := by
  obtain ⟨σ₀, hPair, hFullZero⟩ := P.prop_full_exists_hFull_eq_zero_of_isFormulationSymmetry hSym
  have hExtPi := P.extendPiVar_restrictPiVar_of_hPi_eq_zero
    ((P.hPi_permMatrix_eq_zero_iff π₀).mpr hPair.mem_rVar)
  have hExtSig := P.extendSigmaCon_restrictSigmaCon_of_hSigma_eq_zero
    ((P.hSigma_permMatrix_eq_zero_iff σ₀).mpr hPair.mem_rCon)
  refine ⟨σ₀, hPair, hExtPi, hExtSig, ?_⟩
  rw [P.hReduced_eq_hFull_extend, hExtPi, hExtSig, hFullZero]

/-- The minimum binary objective value of `P.hReduced` is `0`, attained by restricting
`(1, 1)`. -/
theorem isLeast_hReduced :
    IsLeast
      {v : ℝ | ∃ (πR : P.piVarSet → ℝ) (σR : P.sigmaConSet → ℝ),
        UnitCommitment.IsBinaryVec πR ∧ UnitCommitment.IsBinaryVec σR ∧
        P.hReduced πR σR = v}
      0 :=
  ⟨⟨P.restrictPiVar 1, P.restrictSigmaCon 1,
      P.isBinaryVec_restrictPiVar isBinaryMatrix_one,
      P.isBinaryVec_restrictSigmaCon isBinaryMatrix_one,
      P.hReduced_restrict_one_eq_zero⟩,
    by rintro v ⟨πR, σR, hπ, hσ, rfl⟩; exact P.hReduced_nonneg_of_isBinary hπ hσ⟩

/-- A binary reduced pair `(πR, σR)` minimizes `P.hReduced` over all binary reduced pairs if and
only if its zero-extensions equal `(π₀.permMatrix ℝ, σ₀.permMatrix ℝ)` for a formulation symmetry
pair `(π₀, σ₀)` of `P`. -/
theorem isMinOn_hReduced_iff {P : MipProblem m n} {πR : P.piVarSet → ℝ} {σR : P.sigmaConSet → ℝ}
    (hπ : UnitCommitment.IsBinaryVec πR) (hσ : UnitCommitment.IsBinaryVec σR) :
    IsMinOn (fun x : (P.piVarSet → ℝ) × (P.sigmaConSet → ℝ) ↦ P.hReduced x.1 x.2)
      {x | UnitCommitment.IsBinaryVec x.1 ∧ UnitCommitment.IsBinaryVec x.2} (πR, σR) ↔
      ∃ (π₀ : Equiv.Perm (Fin n)) (σ₀ : Equiv.Perm (Fin m)),
        P.extendPiVar πR = π₀.permMatrix ℝ ∧ P.extendSigmaCon σR = σ₀.permMatrix ℝ ∧
        P.IsFormulationSymmetryPair π₀ σ₀ := by
  rw [isMinOn_iff]
  constructor
  · intro hMin
    have hLe :
        P.hReduced πR σR ≤ P.hReduced (P.restrictPiVar 1) (P.restrictSigmaCon 1) :=
      hMin (P.restrictPiVar 1, P.restrictSigmaCon 1)
        ⟨P.isBinaryVec_restrictPiVar isBinaryMatrix_one,
          P.isBinaryVec_restrictSigmaCon isBinaryMatrix_one⟩
    rw [P.hReduced_restrict_one_eq_zero] at hLe
    exact P.cor_reduced_symmetry_of_hReduced_eq_zero hπ hσ
      (le_antisymm hLe (P.hReduced_nonneg_of_isBinary hπ hσ))
  · rintro ⟨π₀, σ₀, hExtPi, hExtSig, hPair⟩ ⟨πR', σR'⟩ ⟨hπ', hσ'⟩
    have hZero : P.hReduced πR σR = 0 := by
      rw [P.hReduced_eq_hFull_extend, hExtPi, hExtSig]
      exact (P.hFull_permMatrix_eq_zero_iff π₀ σ₀).mpr hPair
    rw [hZero]
    exact P.hReduced_nonneg_of_isBinary hπ' hσ'

/-! ### 6. Full and Reduced QUBO-Plus formulations -/

/-- Objective $H_A + H_\pi + H_\sigma$ of the Full QUBO-Plus formulation. -/
noncomputable def hFullQuboPlusObj (π : Matrix (Fin n) (Fin n) ℝ)
    (σ : Matrix (Fin m) (Fin m) ℝ) : ℝ := P.hCoeff π σ + P.hPi π + P.hSigma σ

lemma hFullQuboPlusObj_def (π : Matrix (Fin n) (Fin n) ℝ) (σ : Matrix (Fin m) (Fin m) ℝ) :
    P.hFullQuboPlusObj π σ = P.hCoeff π σ + P.hPi π + P.hSigma σ := by rfl

/-- `P.hFullQuboPlusObj` is nonnegative on every Full QUBO-Plus feasible pair `(π, σ)`. -/
theorem hFullQuboPlusObj_nonneg_of_feasible {P : MipProblem m n}
    {π : Matrix (Fin n) (Fin n) ℝ} {σ : Matrix (Fin m) (Fin m) ℝ}
    (hFeas : IsFullQuboPlusFeasible π σ) : 0 ≤ P.hFullQuboPlusObj π σ := by
  rcases hFeas with ⟨hπ, hσ, _, _, _, _⟩; rw [P.hFullQuboPlusObj_def]
  have h1 := P.hCoeff_nonneg_of_isBinary hπ hσ
  have h2 := P.hPi_nonneg π; have h3 := P.hSigma_nonneg σ; linarith

/-- On any Full QUBO-Plus feasible pair `(π, σ)`, `P.hFull` equals `P.hFullQuboPlusObj`. -/
theorem hFull_eq_hFullQuboPlusObj_of_feasible {P : MipProblem m n}
    {π : Matrix (Fin n) (Fin n) ℝ} {σ : Matrix (Fin m) (Fin m) ℝ}
    (hFeas : IsFullQuboPlusFeasible π σ) : P.hFull π σ = P.hFullQuboPlusObj π σ := by
  rcases hFeas with ⟨_, _, hπCol, hπRow, hσCol, hσRow⟩
  rw [P.hFull_def, P.hFullQuboPlusObj_def, (hBMatrix_eq_zero_iff π).mpr ⟨hπRow, hπCol⟩,
    (hBMatrix_eq_zero_iff σ).mpr ⟨hσRow, hσCol⟩]; ring

/-- A pair `(π, σ)` is Full QUBO-Plus feasible with objective value `0` if and only if it arises
from permutation matrices of a formulation symmetry pair `(π₀, σ₀)` of `P`. -/
theorem isFullQuboPlus_opt_iff {π : Matrix (Fin n) (Fin n) ℝ} {σ : Matrix (Fin m) (Fin m) ℝ} :
    IsFullQuboPlusFeasible π σ ∧ P.hFullQuboPlusObj π σ = 0 ↔
      ∃ (π₀ : Equiv.Perm (Fin n)) (σ₀ : Equiv.Perm (Fin m)),
        π = π₀.permMatrix ℝ ∧ σ = σ₀.permMatrix ℝ ∧ P.IsFormulationSymmetryPair π₀ σ₀ := by
  constructor
  · rintro ⟨hFeas, hObj⟩
    exact P.prop_full_symmetry_of_hFull_eq_zero hFeas.1 hFeas.2.1
      ((P.hFull_eq_hFullQuboPlusObj_of_feasible hFeas).trans hObj)
  · rintro ⟨π₀, σ₀, rfl, rfl, hPair⟩
    have hFeas : IsFullQuboPlusFeasible (π₀.permMatrix ℝ) (σ₀.permMatrix ℝ) :=
      (isFullQuboPlusFeasible_iff_isPermutationMatrix _ _).mpr
        ⟨Matrix.isPermutationMatrix_def _ |>.mpr ⟨π₀, rfl⟩,
          Matrix.isPermutationMatrix_def _ |>.mpr ⟨σ₀, rfl⟩⟩
    exact ⟨hFeas, (P.hFull_eq_hFullQuboPlusObj_of_feasible hFeas).symm.trans
      ((P.hFull_permMatrix_eq_zero_iff π₀ σ₀).mpr hPair)⟩

/-- The minimum Full QUBO-Plus objective value over feasible pairs is `0`, attained at `(1, 1)`. -/
theorem isLeast_hFullQuboPlusObj :
    IsLeast
      {v : ℝ | ∃ (π : Matrix (Fin n) (Fin n) ℝ) (σ : Matrix (Fin m) (Fin m) ℝ),
        IsFullQuboPlusFeasible π σ ∧ P.hFullQuboPlusObj π σ = v}
      0 := by
  have hOpt1 : IsFullQuboPlusFeasible (1 : Matrix (Fin n) (Fin n) ℝ)
      (1 : Matrix (Fin m) (Fin m) ℝ) ∧
      P.hFullQuboPlusObj (1 : Matrix (Fin n) (Fin n) ℝ)
        (1 : Matrix (Fin m) (Fin m) ℝ) = 0 := by
    rw [P.isFullQuboPlus_opt_iff]
    exact ⟨1, 1, Matrix.permMatrix_one.symm, Matrix.permMatrix_one.symm,
      P.isFormulationSymmetryPair_iff.mpr ⟨fun _ ↦ Iff.rfl, rfl, rfl, fun _ _ ↦ rfl⟩⟩
  exact ⟨⟨1, 1, hOpt1⟩,
    by rintro v ⟨π, σ, hFeas, rfl⟩; exact P.hFullQuboPlusObj_nonneg_of_feasible hFeas⟩

/-- Feasibility predicate for the Reduced QUBO-Plus formulation: binary reduced vectors `(πR, σR)`
satisfying the restricted column-sum and row-sum linear constraints over `rVar` and `rCon`. -/
def IsReducedQuboPlusFeasible (πR : P.piVarSet → ℝ) (σR : P.sigmaConSet → ℝ) : Prop :=
  UnitCommitment.IsBinaryVec πR ∧ UnitCommitment.IsBinaryVec σR ∧
    (∀ j' : Fin n, ∑ j ∈ P.rVar j', P.extendPiVar πR j j' = 1) ∧
    (∀ j : Fin n, ∑ j' ∈ P.rVar j, P.extendPiVar πR j j' = 1) ∧
    (∀ i' : Fin m, ∑ i ∈ P.rCon i', P.extendSigmaCon σR i i' = 1) ∧
    ∀ i : Fin m, ∑ i' ∈ P.rCon i, P.extendSigmaCon σR i i' = 1

lemma isReducedQuboPlusFeasible_def (πR : P.piVarSet → ℝ) (σR : P.sigmaConSet → ℝ) :
    P.IsReducedQuboPlusFeasible πR σR =
      (UnitCommitment.IsBinaryVec πR ∧ UnitCommitment.IsBinaryVec σR ∧
        (∀ j' : Fin n, ∑ j ∈ P.rVar j', P.extendPiVar πR j j' = 1) ∧
        (∀ j : Fin n, ∑ j' ∈ P.rVar j, P.extendPiVar πR j j' = 1) ∧
        (∀ i' : Fin m, ∑ i ∈ P.rCon i', P.extendSigmaCon σR i i' = 1) ∧
        ∀ i : Fin m, ∑ i' ∈ P.rCon i, P.extendSigmaCon σR i i' = 1) := by rfl

@[simp, grind =]
lemma isReducedQuboPlusFeasible_iff {πR : P.piVarSet → ℝ} {σR : P.sigmaConSet → ℝ} :
    P.IsReducedQuboPlusFeasible πR σR ↔
      UnitCommitment.IsBinaryVec πR ∧ UnitCommitment.IsBinaryVec σR ∧
        (∀ j' : Fin n, ∑ j ∈ P.rVar j', P.extendPiVar πR j j' = 1) ∧
        (∀ j : Fin n, ∑ j' ∈ P.rVar j, P.extendPiVar πR j j' = 1) ∧
        (∀ i' : Fin m, ∑ i ∈ P.rCon i', P.extendSigmaCon σR i i' = 1) ∧
        ∀ i : Fin m, ∑ i' ∈ P.rCon i, P.extendSigmaCon σR i i' = 1 := by rfl

/-- Reduced vectors `(πR, σR)` are Reduced QUBO-Plus feasible if and only if their zero-extensions
are Full QUBO-Plus feasible. -/
theorem isReducedQuboPlusFeasible_iff_full {πR : P.piVarSet → ℝ} {σR : P.sigmaConSet → ℝ} :
    P.IsReducedQuboPlusFeasible πR σR ↔
      IsFullQuboPlusFeasible (P.extendPiVar πR) (P.extendSigmaCon σR) := by
  rw [P.isReducedQuboPlusFeasible_iff, isFullQuboPlusFeasible_iff,
    P.isBinaryMatrix_extendPiVar_iff, P.isBinaryMatrix_extendSigmaCon_iff]
  simp_rw [P.sum_col_extendPiVar, P.sum_row_extendPiVar,
    P.sum_col_extendSigmaCon, P.sum_row_extendSigmaCon]

/-- Objective $H_A(\mathrm{extendPiVar}(\Pi), \mathrm{extendSigmaCon}(\Sigma))$ of the Reduced
QUBO-Plus formulation. -/
noncomputable def hReducedQuboPlusObj (πR : P.piVarSet → ℝ) (σR : P.sigmaConSet → ℝ) : ℝ :=
  P.hCoeff (P.extendPiVar πR) (P.extendSigmaCon σR)

lemma hReducedQuboPlusObj_def (πR : P.piVarSet → ℝ) (σR : P.sigmaConSet → ℝ) :
    P.hReducedQuboPlusObj πR σR = P.hCoeff (P.extendPiVar πR) (P.extendSigmaCon σR) := by rfl

/-- `P.hReducedQuboPlusObj` coincides with `P.hFullQuboPlusObj` on zero-extended matrices. -/
theorem hReducedQuboPlusObj_eq_hFullQuboPlusObj_extend (πR : P.piVarSet → ℝ)
    (σR : P.sigmaConSet → ℝ) :
    P.hReducedQuboPlusObj πR σR =
      P.hFullQuboPlusObj (P.extendPiVar πR) (P.extendSigmaCon σR) := by
  rw [P.hReducedQuboPlusObj_def, P.hFullQuboPlusObj_def,
    P.hPi_extendPiVar, P.hSigma_extendSigmaCon]; ring

/-- `P.hReducedQuboPlusObj` is nonnegative on every Reduced QUBO-Plus feasible pair `(πR, σR)`. -/
theorem hReducedQuboPlusObj_nonneg_of_feasible {P : MipProblem m n}
    {πR : P.piVarSet → ℝ} {σR : P.sigmaConSet → ℝ}
    (hFeas : P.IsReducedQuboPlusFeasible πR σR) : 0 ≤ P.hReducedQuboPlusObj πR σR := by
  rw [P.hReducedQuboPlusObj_eq_hFullQuboPlusObj_extend]
  exact P.hFullQuboPlusObj_nonneg_of_feasible (P.isReducedQuboPlusFeasible_iff_full.mp hFeas)

/-- A reduced pair `(πR, σR)` is Reduced QUBO-Plus feasible with objective `0` if and only if
its zero-extensions equal `(π₀.permMatrix ℝ, σ₀.permMatrix ℝ)` for a formulation symmetry pair
`(π₀, σ₀)` of `P`. -/
theorem isReducedQuboPlus_opt_iff {πR : P.piVarSet → ℝ} {σR : P.sigmaConSet → ℝ} :
    P.IsReducedQuboPlusFeasible πR σR ∧ P.hReducedQuboPlusObj πR σR = 0 ↔
      ∃ (π₀ : Equiv.Perm (Fin n)) (σ₀ : Equiv.Perm (Fin m)),
        P.extendPiVar πR = π₀.permMatrix ℝ ∧ P.extendSigmaCon σR = σ₀.permMatrix ℝ ∧
        P.IsFormulationSymmetryPair π₀ σ₀ := by
  rw [P.isReducedQuboPlusFeasible_iff_full, P.hReducedQuboPlusObj_eq_hFullQuboPlusObj_extend,
    P.isFullQuboPlus_opt_iff]

/-- The minimum Reduced QUBO-Plus objective value over feasible pairs is `0`, attained by
restricting `(1, 1)`. -/
theorem isLeast_hReducedQuboPlusObj :
    IsLeast
      {v : ℝ | ∃ (πR : P.piVarSet → ℝ) (σR : P.sigmaConSet → ℝ),
        P.IsReducedQuboPlusFeasible πR σR ∧ P.hReducedQuboPlusObj πR σR = v}
      0 := by
  have hPi1 : P.hPi 1 = 0 := by
    rw [← Matrix.permMatrix_one (R := ℝ), P.hPi_permMatrix_eq_zero_iff]; exact P.mem_rVar_self
  have hSig1 : P.hSigma 1 = 0 := by
    rw [← Matrix.permMatrix_one (R := ℝ), P.hSigma_permMatrix_eq_zero_iff]; exact P.mem_rCon_self
  have hOpt1 :
      P.IsReducedQuboPlusFeasible (P.restrictPiVar 1) (P.restrictSigmaCon 1) ∧
        P.hReducedQuboPlusObj (P.restrictPiVar 1) (P.restrictSigmaCon 1) = 0 := by
    rw [P.isReducedQuboPlus_opt_iff, P.extendPiVar_restrictPiVar_of_hPi_eq_zero hPi1,
      P.extendSigmaCon_restrictSigmaCon_of_hSigma_eq_zero hSig1]
    exact ⟨1, 1, Matrix.permMatrix_one.symm, Matrix.permMatrix_one.symm,
      P.isFormulationSymmetryPair_iff.mpr ⟨fun _ ↦ Iff.rfl, rfl, rfl, fun _ _ ↦ rfl⟩⟩
  exact ⟨⟨P.restrictPiVar 1, P.restrictSigmaCon 1, hOpt1⟩,
    by rintro v ⟨πR, σR, hFeas, rfl⟩; exact P.hReducedQuboPlusObj_nonneg_of_feasible hFeas⟩

end MipProblem

end Papers.arxiv_2512_15070
end
