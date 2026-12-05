module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Alfredo Marín, Justo
   Puerto, "Exact Matrix Seriation through Mathematical Optimization: Stress and
   Effectiveness-Based Models", arXiv:2506.19821, https://arxiv.org/abs/2506.19821. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import PaperLib.Optimization.BigM.IntervalIndicator
public import Papers.arxiv_2506_19821.SeriationDefs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Position Assignment Models for Stress Seriation

Formalization of Section 2 and Section 2.1 of `heatmaps_arxiv.tex`
(`arXiv:2506.19821`), establishing exact equivalences between permutation-based stress seriation
and binary/mixed-integer position assignment optimization models under standard Lean axioms.

## Main declarations

- **Binary assignment matrices & permutation bijection**: `IsAssignmentMatrix`,
  `isAssignmentMatrix_iff_isPermutationMatrix`, `isAssignmentMatrix_iff_exists_perm`,
  `assignMatrixOfPerm`, `permOfAssignMatrix`, `reorderMatrix_eq_assignMatrix_mul`.
- **(PAM) nonlinear model**: `IsPAMFeasible`, `pamObjective`, `IsPAMOptimal`,
  `pamObjective_assignMatrixOfPerm`, `pamObjective_eq_totalStress`,
  `isPAMOptimal_iff_isOptimalStressSeriation`, `exists_isPAMOptimal`.
- **Epigraph reformulation**: `IsPAMEpigraphFeasible`, `pamEpigraphObjective`,
  `IsPAMEpigraphOptimal`, `pamObjective_le_pamEpigraphObjective`,
  `exists_isPAMEpigraphFeasible_eq`, `isPAMEpigraphOptimal_iff_isOptimalStressSeriation`.
- **Linearization 1 (`PAM_L1`)**: `IsPAML1Constraints`, `IsPAML1Constraints.isBinary`,
  `IsPAML1Constraints.eq_mul`, `isPAML1Constraints_iff_eq_mul`, `IsPAML1Feasible`,
  `pamL1Objective`, `IsPAML1Optimal`, `IsPAML1L1Feasible`, `IsPAML1L1Optimal`,
  `IsCoordPAML1Feasible`, `IsCoordPAML1Optimal`.
- **Symmetry breaking**: `SatisfiesSymmetryBreaking`, `satisfiesSymmetryBreaking_iff_perm_lt`,
  `exists_isOptimalStressSeriation_symmBroken`, `exists_isOptimalCoordStressSeriation_symmBroken`.

## Source correspondence

- `heatmaps_arxiv.tex` Section 2 (`sec:2`): assignment variables `x_{ik}, y_{j\ell}`,
  formulation `(PAM)` (`f1:obj`, `f1:ctr1`–`f1:ctr5`), epigraph variables `v, w, \theta`
  (`ctr:NL1`, `ctr:NL2`, `f1:p`).
- `heatmaps_arxiv.tex` Section 2.1: Fortet linearization `(PAM_L1)` with `z_{ijk\ell}`,
  `p = 1` MILP specialization, coordinated square case (`x = y`), and symmetry breaking
  constraint `\sum_k 2^k x_{1k} \le \sum_k 2^k x_{2k}`.
-/

public section

namespace Papers.arxiv_2506_19821

open Finset
open scoped Matrix

/-! ### Binary assignment matrices and permutation bijection -/

section AssignmentMatrices

/-- A square matrix `x` over `ℝ` is a binary assignment matrix if every entry lies in `{0, 1}`
and every column and every row sums to `1`. -/
def IsAssignmentMatrix {n : ℕ} (x : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i k, Optimization.IsBinary (x i k)) ∧
    (∀ k, ∑ i : Fin n, x i k = 1) ∧ (∀ i, ∑ k : Fin n, x i k = 1)

lemma isAssignmentMatrix_iff {n : ℕ} (x : Matrix (Fin n) (Fin n) ℝ) :
    IsAssignmentMatrix x ↔
      (∀ i k, Optimization.IsBinary (x i k)) ∧
        (∀ k, ∑ i : Fin n, x i k = 1) ∧ (∀ i, ∑ k : Fin n, x i k = 1) :=
  Iff.rfl

lemma IsAssignmentMatrix.isBinary {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : IsAssignmentMatrix x) (i k : Fin n) : Optimization.IsBinary (x i k) :=
  ((isAssignmentMatrix_iff x).mp hx).1 i k

lemma IsAssignmentMatrix.nonneg {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : IsAssignmentMatrix x) (i k : Fin n) : 0 ≤ x i k :=
  (hx.isBinary i k).nonneg

lemma IsAssignmentMatrix.col_sum {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : IsAssignmentMatrix x) (k : Fin n) : ∑ i : Fin n, x i k = 1 :=
  ((isAssignmentMatrix_iff x).mp hx).2.1 k

lemma IsAssignmentMatrix.row_sum {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : IsAssignmentMatrix x) (i : Fin n) : ∑ k : Fin n, x i k = 1 :=
  ((isAssignmentMatrix_iff x).mp hx).2.2 i

private lemma unique_one_of_binary_sum {n : ℕ} {r : Fin n → ℝ}
    (hbin : ∀ j, Optimization.IsBinary (r j)) (hsum : ∑ j, r j = 1) :
    ∃ k, r k = 1 ∧ ∀ l, l ≠ k → r l = 0 := by
  have hne : ∑ j, r j ≠ 0 := by rw [hsum]; norm_num
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine ⟨k, (hbin k).eq_one_of_ne_zero hk, fun l hlk ↦ ?_⟩
  by_contra hl
  have hk1 : r k = 1 := (hbin k).eq_one_of_ne_zero hk
  have hl1 : r l = 1 := (hbin l).eq_one_of_ne_zero hl
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({k, l} : Finset _))
    (fun j _ _ ↦ (hbin j).nonneg)
  rw [Finset.sum_pair hlk.symm] at hle
  linarith

/-- Characterization of binary assignment matrices by a unique `1` (and `0` elsewhere) in every
row and every column. -/
theorem isAssignmentMatrix_iff_unique_one {n : ℕ} (x : Matrix (Fin n) (Fin n) ℝ) :
    IsAssignmentMatrix x ↔
      (∀ i, ∃ k, x i k = 1 ∧ ∀ l, l ≠ k → x i l = 0) ∧
      (∀ k, ∃ i, x i k = 1 ∧ ∀ j, j ≠ i → x j k = 0) := by
  constructor
  · intro hx
    exact ⟨fun i ↦ unique_one_of_binary_sum (fun k ↦ hx.isBinary i k) (hx.row_sum i),
      fun k ↦ unique_one_of_binary_sum (fun i ↦ hx.isBinary i k) (hx.col_sum k)⟩
  · rintro ⟨hrow, hcol⟩
    refine (isAssignmentMatrix_iff x).mpr ⟨fun i k ↦ ?_, fun k ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨k₀, hk1, hk0⟩ := hrow i
      by_cases h : k = k₀
      · subst h; exact Or.inr hk1
      · exact Or.inl (hk0 k h)
    · obtain ⟨i₀, hi1, hi0⟩ := hcol k
      rwa [Finset.sum_eq_single i₀ (fun j _ hj ↦ hi0 j hj)
        (fun hm ↦ (hm (Finset.mem_univ i₀)).elim)]
    · obtain ⟨k₀, hk1, hk0⟩ := hrow i
      rwa [Finset.sum_eq_single k₀ (fun l _ hl ↦ hk0 l hl)
        (fun hm ↦ (hm (Finset.mem_univ k₀)).elim)]

/-- Binary assignment matrices are exactly permutation matrices. -/
theorem isAssignmentMatrix_iff_isPermutationMatrix {n : ℕ} (x : Matrix (Fin n) (Fin n) ℝ) :
    IsAssignmentMatrix x ↔ Matrix.IsPermutationMatrix x :=
  (isAssignmentMatrix_iff_unique_one x).trans (Matrix.isPermutationMatrix_iff_unique_one x).symm

/-- Position assignment matrix associated with a permutation `σ`, placing `1` at `(i, σ i)` and
`0` elsewhere (`x_{ik} = 1 ↔ σ(i) = k`). -/
def assignMatrixOfPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  σ.permMatrix ℝ

lemma assignMatrixOfPerm_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    assignMatrixOfPerm σ = σ.permMatrix ℝ := by
  rfl

@[simp]
lemma assignMatrixOfPerm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i k : Fin n) :
    assignMatrixOfPerm σ i k = if σ i = k then 1 else 0 := by
  rw [assignMatrixOfPerm_def]
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

theorem isAssignmentMatrix_assignMatrixOfPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsAssignmentMatrix (assignMatrixOfPerm σ) :=
  (isAssignmentMatrix_iff_isPermutationMatrix _).mpr
    ((Matrix.isPermutationMatrix_def _).mpr ⟨σ, assignMatrixOfPerm_def σ⟩)

theorem assignMatrixOfPerm_injective {n : ℕ} :
    Function.Injective (assignMatrixOfPerm (n := n)) := by
  intro σ τ h
  ext i
  have hi : assignMatrixOfPerm τ i (σ i) = 1 := by rw [← h, assignMatrixOfPerm_apply]; simp
  rw [assignMatrixOfPerm_apply] at hi
  split_ifs at hi with heq
  · exact Fin.val_eq_of_eq heq.symm
  · norm_num at hi

/-- The transpose of `assignMatrixOfPerm σ` is `(σ⁻¹).permMatrix ℝ`. -/
theorem transpose_assignMatrixOfPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (assignMatrixOfPerm σ)ᵀ = (σ⁻¹).permMatrix ℝ := by
  rw [assignMatrixOfPerm_def, Matrix.transpose_permMatrix]

/-- A matrix `x` is a binary assignment matrix iff it is the indicator matrix of a permutation
`σ : Equiv.Perm (Fin n)`. -/
theorem isAssignmentMatrix_iff_exists_perm {n : ℕ} (x : Matrix (Fin n) (Fin n) ℝ) :
    IsAssignmentMatrix x ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ i k, x i k = if σ i = k then (1 : ℝ) else 0 := by
  rw [isAssignmentMatrix_iff_isPermutationMatrix, Matrix.isPermutationMatrix_def]
  constructor
  · rintro ⟨σ, rfl⟩
    refine ⟨σ, fun i k ↦ ?_⟩
    rw [← assignMatrixOfPerm_def, assignMatrixOfPerm_apply]
  · rintro ⟨σ, h⟩
    refine ⟨σ, ?_⟩
    ext i k
    rw [h i k, ← assignMatrixOfPerm_apply σ i k, assignMatrixOfPerm_def]

/-- Unique permutation `σ` induced by a binary assignment matrix `x`. -/
noncomputable def permOfAssignMatrix {n : ℕ} (x : Matrix (Fin n) (Fin n) ℝ)
    (hx : IsAssignmentMatrix x) : Equiv.Perm (Fin n) :=
  Classical.choose ((Matrix.isPermutationMatrix_def x).mp
    ((isAssignmentMatrix_iff_isPermutationMatrix x).mp hx))

@[simp]
theorem assignMatrixOfPerm_permOfAssignMatrix {n : ℕ} (x : Matrix (Fin n) (Fin n) ℝ)
    (hx : IsAssignmentMatrix x) :
    assignMatrixOfPerm (permOfAssignMatrix x hx) = x := by
  have hspec := Classical.choose_spec ((Matrix.isPermutationMatrix_def x).mp
    ((isAssignmentMatrix_iff_isPermutationMatrix x).mp hx))
  rw [assignMatrixOfPerm_def]
  exact hspec.symm

@[simp]
theorem permOfAssignMatrix_assignMatrixOfPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permOfAssignMatrix (assignMatrixOfPerm σ) (isAssignmentMatrix_assignMatrixOfPerm σ) = σ :=
  assignMatrixOfPerm_injective (assignMatrixOfPerm_permOfAssignMatrix _ _)

theorem permOfAssignMatrix_apply_eq_one_iff {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : IsAssignmentMatrix x) (i k : Fin n) :
    permOfAssignMatrix x hx i = k ↔ x i k = 1 := by
  have h := congrFun (congrFun (assignMatrixOfPerm_permOfAssignMatrix x hx) i) k
  rw [assignMatrixOfPerm_apply] at h
  rw [← h]
  split_ifs with heq <;> simp [heq]

/-- Matrix multiplication representation `reorderMatrix A σr σc = xᵀ * A * y` for the induced
row and column assignment matrices `x = assignMatrixOfPerm σr` and `y = assignMatrixOfPerm σc`. -/
theorem reorderMatrix_eq_assignMatrix_mul {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    reorderMatrix A σr σc = (assignMatrixOfPerm σr)ᵀ * A * assignMatrixOfPerm σc := by
  rw [reorderMatrix_eq_permMatrix_mul, transpose_assignMatrixOfPerm, assignMatrixOfPerm_def]

/-- Bilinear entry expression `∑ i, ∑ j, A i j * x i k * y j l` representing the `(k, l)` entry
of the matrix reordered by assignment matrices `x` and `y`. -/
def assignMatrixEntry {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ) (k : Fin n) (l : Fin m) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin m, A i j * x i k * y j l

lemma assignMatrixEntry_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ) (k : Fin n) (l : Fin m) :
    assignMatrixEntry A x y k l = ∑ i : Fin n, ∑ j : Fin m, A i j * x i k * y j l := by
  rfl

theorem assignMatrixEntry_eq_mul {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ) (k : Fin n) (l : Fin m) :
    assignMatrixEntry A x y k l = (xᵀ * A * y) k l := by
  rw [assignMatrixEntry_def]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

@[simp]
theorem assignMatrixEntry_assignMatrixOfPerm {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) (k : Fin n) (l : Fin m) :
    assignMatrixEntry A (assignMatrixOfPerm σr) (assignMatrixOfPerm σc) k l =
      reorderMatrix A σr σc k l := by
  rw [assignMatrixEntry_def, reorderMatrix_eq_sum_indicator]
  simp_rw [assignMatrixOfPerm_apply]

end AssignmentMatrices

/-! ### Nonlinear Position Assignment Model `(PAM)` -/

section PAMModel

/-- Feasibility predicate for the nonlinear Position Assignment Model `(PAM)`. -/
def IsPAMFeasible {n m : ℕ} (x : Matrix (Fin n) (Fin n) ℝ)
    (y : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  IsAssignmentMatrix x ∧ IsAssignmentMatrix y

@[simp]
lemma isPAMFeasible_iff {n m : ℕ} (x : Matrix (Fin n) (Fin n) ℝ)
    (y : Matrix (Fin m) (Fin m) ℝ) :
    IsPAMFeasible x y ↔ IsAssignmentMatrix x ∧ IsAssignmentMatrix y :=
  Iff.rfl

/-- Objective function of the nonlinear Position Assignment Model `(PAM)`. -/
noncomputable def pamObjective {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ∑ k : Fin n, ∑ l : Fin m, ∑ kl' ∈ N (k, l),
    |(∑ i, ∑ j, A i j * x i k * y j l) - (∑ i, ∑ j, A i j * x i kl'.1 * y j kl'.2)| ^ p

lemma pamObjective_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ) :
    pamObjective A N p x y =
      ∑ k : Fin n, ∑ l : Fin m, ∑ kl' ∈ N (k, l),
        |(∑ i, ∑ j, A i j * x i k * y j l) -
          (∑ i, ∑ j, A i j * x i kl'.1 * y j kl'.2)| ^ p := by
  rfl

theorem pamObjective_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ) :
    0 ≤ pamObjective A N p x y := by
  rw [pamObjective_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _

/-- Evaluation of the `(PAM)` objective at permutation assignment matrices equals
`totalStress`. -/
theorem pamObjective_assignMatrixOfPerm {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    pamObjective A N p (assignMatrixOfPerm σr) (assignMatrixOfPerm σc) =
      totalStress A N p σr σc := by
  rw [pamObjective_def, totalStress_eq_reordered]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun kl' _ ↦ ?_
  have h1 := assignMatrixEntry_assignMatrixOfPerm A σr σc k l
  have h2 := assignMatrixEntry_assignMatrixOfPerm A σr σc kl'.1 kl'.2
  rw [assignMatrixEntry_def] at h1 h2
  rw [h1, h2]

theorem pamObjective_eq_totalStress {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    (hx : IsAssignmentMatrix x) (hy : IsAssignmentMatrix y) :
    pamObjective A N p x y =
      totalStress A N p (permOfAssignMatrix x hx) (permOfAssignMatrix y hy) := by
  rw [← pamObjective_assignMatrixOfPerm A N p
    (permOfAssignMatrix x hx) (permOfAssignMatrix y hy)]
  rw [assignMatrixOfPerm_permOfAssignMatrix, assignMatrixOfPerm_permOfAssignMatrix]

/-- Optimality predicate for `(PAM)`. -/
def IsPAMOptimal {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  IsPAMFeasible x y ∧
    ∀ x' y', IsPAMFeasible x' y' → pamObjective A N p x y ≤ pamObjective A N p x' y'

lemma isPAMOptimal_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ) :
    IsPAMOptimal A N p x y ↔
      IsPAMFeasible x y ∧
        ∀ x' y', IsPAMFeasible x' y' → pamObjective A N p x y ≤ pamObjective A N p x' y' :=
  Iff.rfl

theorem isPAMOptimal_assignMatrixOfPerm_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    IsPAMOptimal A N p (assignMatrixOfPerm σr) (assignMatrixOfPerm σc) ↔
      IsOptimalStressSeriation A N p σr σc := by
  rw [isPAMOptimal_iff, isOptimalStressSeriation_iff]
  constructor
  · rintro ⟨_, hopt⟩ τr τc
    have hle := hopt (assignMatrixOfPerm τr) (assignMatrixOfPerm τc)
      ⟨isAssignmentMatrix_assignMatrixOfPerm τr, isAssignmentMatrix_assignMatrixOfPerm τc⟩
    rwa [pamObjective_assignMatrixOfPerm, pamObjective_assignMatrixOfPerm] at hle
  · intro hopt
    refine ⟨⟨isAssignmentMatrix_assignMatrixOfPerm σr, isAssignmentMatrix_assignMatrixOfPerm σc⟩,
      fun x' y' hxy' ↦ ?_⟩
    rw [isPAMFeasible_iff] at hxy'
    rw [pamObjective_assignMatrixOfPerm, pamObjective_eq_totalStress A N p hxy'.1 hxy'.2]
    exact hopt _ _

theorem isPAMOptimal_iff_isOptimalStressSeriation {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ) :
    IsPAMOptimal A N p x y ↔
      ∃ (hx : IsAssignmentMatrix x) (hy : IsAssignmentMatrix y),
        IsOptimalStressSeriation A N p
          (permOfAssignMatrix x hx) (permOfAssignMatrix y hy) := by
  constructor
  · intro hopt
    rw [isPAMOptimal_iff, isPAMFeasible_iff] at hopt
    refine ⟨hopt.1.1, hopt.1.2, ?_⟩
    rw [← isPAMOptimal_assignMatrixOfPerm_iff]
    rwa [assignMatrixOfPerm_permOfAssignMatrix, assignMatrixOfPerm_permOfAssignMatrix]
  · rintro ⟨hx, hy, hopt⟩
    rw [← isPAMOptimal_assignMatrixOfPerm_iff] at hopt
    rwa [assignMatrixOfPerm_permOfAssignMatrix, assignMatrixOfPerm_permOfAssignMatrix] at hopt

theorem exists_isPAMOptimal {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ) :
    ∃ x y, IsPAMOptimal A N p x y := by
  obtain ⟨σr, σc, hopt, -⟩ := exists_isOptimalStressSeriation A N p
  exact ⟨assignMatrixOfPerm σr, assignMatrixOfPerm σc,
    (isPAMOptimal_assignMatrixOfPerm_iff A N p σr σc).mpr hopt⟩

end PAMModel

/-! ### Epigraph reformulation (`ctr:NL1`, `ctr:NL2`, `f1:p`, `θ`) -/

section PAMEpigraph

/-- Feasibility predicate for the epigraph reformulation of `(PAM)` introducing `v_{klk'l'}`,
`w_{klk'l'}`, and `θ_{kl}`. -/
def IsPAMEpigraphFeasible {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (v w : Fin n → Fin m → Fin n → Fin m → ℝ) (θ : Fin n → Fin m → ℝ) : Prop :=
  IsPAMFeasible x y ∧
    (∀ k l k' l', (k', l') ∈ N (k, l) →
      (∑ i, ∑ j, A i j * x i k * y j l) - (∑ i, ∑ j, A i j * x i k' * y j l') ≤ v k l k' l') ∧
    (∀ k l k' l', (k', l') ∈ N (k, l) →
      -(∑ i, ∑ j, A i j * x i k * y j l) + (∑ i, ∑ j, A i j * x i k' * y j l') ≤ v k l k' l') ∧
    (∀ k l k' l', (k', l') ∈ N (k, l) → (v k l k' l') ^ p ≤ w k l k' l') ∧
    (∀ k l, ∑ kl' ∈ N (k, l), w k l kl'.1 kl'.2 ≤ θ k l)

lemma isPAMEpigraphFeasible_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (v w : Fin n → Fin m → Fin n → Fin m → ℝ) (θ : Fin n → Fin m → ℝ) :
    IsPAMEpigraphFeasible A N p x y v w θ ↔
      IsPAMFeasible x y ∧
        (∀ k l k' l', (k', l') ∈ N (k, l) →
          (∑ i, ∑ j, A i j * x i k * y j l) -
            (∑ i, ∑ j, A i j * x i k' * y j l') ≤ v k l k' l') ∧
        (∀ k l k' l', (k', l') ∈ N (k, l) →
          -(∑ i, ∑ j, A i j * x i k * y j l) +
            (∑ i, ∑ j, A i j * x i k' * y j l') ≤ v k l k' l') ∧
        (∀ k l k' l', (k', l') ∈ N (k, l) → (v k l k' l') ^ p ≤ w k l k' l') ∧
        (∀ k l, ∑ kl' ∈ N (k, l), w k l kl'.1 kl'.2 ≤ θ k l) :=
  Iff.rfl

lemma IsPAMEpigraphFeasible.pamFeasible {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {N : Fin n × Fin m → Finset (Fin n × Fin m)} {p : ℝ}
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    {v w : Fin n → Fin m → Fin n → Fin m → ℝ} {θ : Fin n → Fin m → ℝ}
    (h : IsPAMEpigraphFeasible A N p x y v w θ) : IsPAMFeasible x y :=
  ((isPAMEpigraphFeasible_iff A N p x y v w θ).mp h).1

/-- Epigraph objective `∑_{k, l} θ_{kl}`. -/
def pamEpigraphObjective {n m : ℕ} (θ : Fin n → Fin m → ℝ) : ℝ :=
  ∑ k : Fin n, ∑ l : Fin m, θ k l

lemma pamEpigraphObjective_def {n m : ℕ} (θ : Fin n → Fin m → ℝ) :
    pamEpigraphObjective θ = ∑ k : Fin n, ∑ l : Fin m, θ k l := by
  rfl

/-- Optimality predicate for the epigraph reformulation of `(PAM)`. -/
def IsPAMEpigraphOptimal {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (v w : Fin n → Fin m → Fin n → Fin m → ℝ) (θ : Fin n → Fin m → ℝ) : Prop :=
  IsPAMEpigraphFeasible A N p x y v w θ ∧
    ∀ x' y' v' w' θ', IsPAMEpigraphFeasible A N p x' y' v' w' θ' →
      pamEpigraphObjective θ ≤ pamEpigraphObjective θ'

lemma isPAMEpigraphOptimal_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (v w : Fin n → Fin m → Fin n → Fin m → ℝ) (θ : Fin n → Fin m → ℝ) :
    IsPAMEpigraphOptimal A N p x y v w θ ↔
      IsPAMEpigraphFeasible A N p x y v w θ ∧
        ∀ x' y' v' w' θ', IsPAMEpigraphFeasible A N p x' y' v' w' θ' →
          pamEpigraphObjective θ ≤ pamEpigraphObjective θ' :=
  Iff.rfl

/-- For `0 ≤ p`, every epigraph-feasible tuple gives an upper bound on `pamObjective`. -/
theorem pamObjective_le_pamEpigraphObjective {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) {p : ℝ} (hp : 0 ≤ p)
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    {v w : Fin n → Fin m → Fin n → Fin m → ℝ} {θ : Fin n → Fin m → ℝ}
    (hfeas : IsPAMEpigraphFeasible A N p x y v w θ) :
    pamObjective A N p x y ≤ pamEpigraphObjective θ := by
  obtain ⟨-, hv1, hv2, hw, hθ⟩ := (isPAMEpigraphFeasible_iff A N p x y v w θ).mp hfeas
  rw [pamObjective_def, pamEpigraphObjective_def]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦
    le_trans (Finset.sum_le_sum fun kl' hkl' ↦ ?_) (hθ k l)
  have habs : |(∑ i, ∑ j, A i j * x i k * y j l) -
      (∑ i, ∑ j, A i j * x i kl'.1 * y j kl'.2)| ≤ v k l kl'.1 kl'.2 :=
    abs_le.mpr ⟨by linarith [hv2 k l kl'.1 kl'.2 hkl'],
      by linarith [hv1 k l kl'.1 kl'.2 hkl']⟩
  exact (Real.rpow_le_rpow (abs_nonneg _) habs hp).trans (hw k l kl'.1 kl'.2 hkl')

theorem totalStress_le_pamEpigraphObjective {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) {p : ℝ} (hp : 0 ≤ p)
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    {v w : Fin n → Fin m → Fin n → Fin m → ℝ} {θ : Fin n → Fin m → ℝ}
    (hfeas : IsPAMEpigraphFeasible A N p x y v w θ) :
    totalStress A N p (permOfAssignMatrix x ((isPAMFeasible_iff x y).mp hfeas.pamFeasible).1)
        (permOfAssignMatrix y ((isPAMFeasible_iff x y).mp hfeas.pamFeasible).2) ≤
      pamEpigraphObjective θ := by
  have hxy := (isPAMFeasible_iff x y).mp hfeas.pamFeasible
  rw [← pamObjective_eq_totalStress A N p hxy.1 hxy.2]
  exact pamObjective_le_pamEpigraphObjective A N hp hfeas

/-- Every feasible `(PAM)` solution lifts to a tight epigraph-feasible tuple achieving
equality. -/
theorem exists_isPAMEpigraphFeasible_eq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ} (hxy : IsPAMFeasible x y) :
    ∃ v w θ, IsPAMEpigraphFeasible A N p x y v w θ ∧
      pamEpigraphObjective θ = pamObjective A N p x y := by
  let v : Fin n → Fin m → Fin n → Fin m → ℝ := fun k l k' l' ↦
    |(∑ i, ∑ j, A i j * x i k * y j l) - (∑ i, ∑ j, A i j * x i k' * y j l')|
  let w : Fin n → Fin m → Fin n → Fin m → ℝ := fun k l k' l' ↦ (v k l k' l') ^ p
  let θ : Fin n → Fin m → ℝ := fun k l ↦ ∑ kl' ∈ N (k, l), w k l kl'.1 kl'.2
  refine ⟨v, w, θ, (isPAMEpigraphFeasible_iff A N p x y v w θ).mpr ⟨hxy, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun _ _ _ _ _ ↦ le_abs_self _
  · exact fun k l k' l' _ ↦
      (neg_le_abs ((∑ i, ∑ j, A i j * x i k * y j l) -
        (∑ i, ∑ j, A i j * x i k' * y j l'))).trans_eq' (by ring)
  · exact fun _ _ _ _ _ ↦ le_rfl
  · exact fun _ _ ↦ le_rfl
  · rw [pamEpigraphObjective_def, pamObjective_def]

/-- Exact equivalence between epigraph optimality and `(PAM)` optimality for `0 ≤ p`. -/
theorem isPAMEpigraphOptimal_iff_isPAMOptimal_and_eq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) {p : ℝ} (hp : 0 ≤ p)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (v w : Fin n → Fin m → Fin n → Fin m → ℝ) (θ : Fin n → Fin m → ℝ) :
    IsPAMEpigraphOptimal A N p x y v w θ ↔
      IsPAMEpigraphFeasible A N p x y v w θ ∧ IsPAMOptimal A N p x y ∧
        pamEpigraphObjective θ = pamObjective A N p x y := by
  rw [isPAMEpigraphOptimal_iff, isPAMOptimal_iff]
  constructor
  · rintro ⟨hfeas, hopt⟩
    obtain ⟨v₀, w₀, θ₀, hfeas₀, heq₀⟩ :=
      exists_isPAMEpigraphFeasible_eq A N p hfeas.pamFeasible
    have heq : pamEpigraphObjective θ = pamObjective A N p x y :=
      le_antisymm ((hopt x y v₀ w₀ θ₀ hfeas₀).trans_eq heq₀)
        (pamObjective_le_pamEpigraphObjective A N hp hfeas)
    refine ⟨hfeas, ⟨hfeas.pamFeasible, fun x' y' hxy' ↦ ?_⟩, heq⟩
    obtain ⟨v', w', θ', hfeas', heq'⟩ := exists_isPAMEpigraphFeasible_eq A N p hxy'
    exact (heq.symm.trans_le (hopt x' y' v' w' θ' hfeas')).trans_eq heq'
  · rintro ⟨hfeas, hopt, heq⟩
    refine ⟨hfeas, fun x' y' v' w' θ' hfeas' ↦ ?_⟩
    exact ((heq.trans_le (hopt.2 x' y' hfeas'.pamFeasible)).trans
      (pamObjective_le_pamEpigraphObjective A N hp hfeas'))

theorem isPAMEpigraphOptimal_iff_isOptimalStressSeriation {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (N : Fin n × Fin m → Finset (Fin n × Fin m))
    {p : ℝ} (hp : 0 ≤ p) (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (v w : Fin n → Fin m → Fin n → Fin m → ℝ) (θ : Fin n → Fin m → ℝ) :
    IsPAMEpigraphOptimal A N p x y v w θ ↔
      IsPAMEpigraphFeasible A N p x y v w θ ∧
        ∃ (hx : IsAssignmentMatrix x) (hy : IsAssignmentMatrix y),
          IsOptimalStressSeriation A N p (permOfAssignMatrix x hx) (permOfAssignMatrix y hy) ∧
          pamEpigraphObjective θ =
            totalStress A N p (permOfAssignMatrix x hx) (permOfAssignMatrix y hy) := by
  rw [isPAMEpigraphOptimal_iff_isPAMOptimal_and_eq A N hp]
  constructor
  · rintro ⟨hfeas, hopt, heq⟩
    have hxy := (isPAMFeasible_iff x y).mp hfeas.pamFeasible
    obtain ⟨_, _, hser⟩ := (isPAMOptimal_iff_isOptimalStressSeriation A N p x y).mp hopt
    exact ⟨hfeas, hxy.1, hxy.2, hser,
      heq.trans (pamObjective_eq_totalStress A N p hxy.1 hxy.2)⟩
  · rintro ⟨hfeas, hx, hy, hopt, heq⟩
    exact ⟨hfeas, (isPAMOptimal_iff_isOptimalStressSeriation A N p x y).mpr ⟨hx, hy, hopt⟩,
      heq.trans (pamObjective_eq_totalStress A N p hx hy).symm⟩

theorem exists_isPAMEpigraphOptimal {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) {p : ℝ} (hp : 0 ≤ p) :
    ∃ x y v w θ, IsPAMEpigraphOptimal A N p x y v w θ := by
  obtain ⟨x, y, hopt⟩ := exists_isPAMOptimal A N p
  obtain ⟨v, w, θ, hfeas, heq⟩ :=
    exists_isPAMEpigraphFeasible_eq A N p ((isPAMOptimal_iff A N p x y).mp hopt).1
  exact ⟨x, y, v, w, θ,
    (isPAMEpigraphOptimal_iff_isPAMOptimal_and_eq A N hp x y v w θ).mpr ⟨hfeas, hopt, heq⟩⟩

end PAMEpigraph

/-! ### Linearization 1 (`PAM_L1`), `p = 1` MILP, and coordinated square case -/

section PAML1Model

/-- Fortet/McCormick bilinear linearization constraints linking `z_{ijkl}` to `x_{ik}` and
`y_{jl}` without requiring explicit integrality on `z`. -/
def IsPAML1Constraints {n m : ℕ} (x : Matrix (Fin n) (Fin n) ℝ)
    (y : Matrix (Fin m) (Fin m) ℝ) (z : Fin n → Fin m → Fin n → Fin m → ℝ) : Prop :=
  ∀ i : Fin n, ∀ j : Fin m, ∀ k : Fin n, ∀ l : Fin m,
    x i k + y j l - 1 ≤ z i j k l ∧ z i j k l ≤ x i k ∧ z i j k l ≤ y j l ∧ 0 ≤ z i j k l

lemma isPAML1Constraints_iff {n m : ℕ} (x : Matrix (Fin n) (Fin n) ℝ)
    (y : Matrix (Fin m) (Fin m) ℝ) (z : Fin n → Fin m → Fin n → Fin m → ℝ) :
    IsPAML1Constraints x y z ↔
      ∀ i j k l, x i k + y j l - 1 ≤ z i j k l ∧
        z i j k l ≤ x i k ∧ z i j k l ≤ y j l ∧ 0 ≤ z i j k l :=
  Iff.rfl

/-- Scalar Fortet exactness: for binary `α, β ∈ {0, 1}` and continuous `γ ≥ 0`, the Fortet
bounds automatically force `IsBinary γ` and (via `Optimization.isConjLinearized_of_fortet`)
`γ = α * β`. -/
theorem isBinary_and_eq_mul_of_fortet {α β γ : ℝ}
    (hα : Optimization.IsBinary α) (hβ : Optimization.IsBinary β)
    (h1 : α + β - 1 ≤ γ) (h2 : γ ≤ α) (h3 : γ ≤ β) (h0 : 0 ≤ γ) :
    Optimization.IsBinary γ ∧ γ = α * β := by
  have hγ : Optimization.IsBinary γ := by
    rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  exact ⟨hγ, (Optimization.isConjLinearized_of_fortet h1 h2 h3).eq_mul hα hβ hγ⟩

theorem IsPAML1Constraints.isBinary {n m : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    {y : Matrix (Fin m) (Fin m) ℝ} {z : Fin n → Fin m → Fin n → Fin m → ℝ}
    (hxy : IsPAMFeasible x y) (hz : IsPAML1Constraints x y z)
    (i : Fin n) (j : Fin m) (k : Fin n) (l : Fin m) :
    Optimization.IsBinary (z i j k l) := by
  have hf := (isPAMFeasible_iff x y).mp hxy
  obtain ⟨h1, h2, h3, h0⟩ := (isPAML1Constraints_iff x y z).mp hz i j k l
  exact (isBinary_and_eq_mul_of_fortet (hf.1.isBinary i k) (hf.2.isBinary j l) h1 h2 h3 h0).1

theorem IsPAML1Constraints.eq_mul {n m : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    {y : Matrix (Fin m) (Fin m) ℝ} {z : Fin n → Fin m → Fin n → Fin m → ℝ}
    (hxy : IsPAMFeasible x y) (hz : IsPAML1Constraints x y z)
    (i : Fin n) (j : Fin m) (k : Fin n) (l : Fin m) :
    z i j k l = x i k * y j l := by
  have hf := (isPAMFeasible_iff x y).mp hxy
  obtain ⟨h1, h2, h3, h0⟩ := (isPAML1Constraints_iff x y z).mp hz i j k l
  exact (isBinary_and_eq_mul_of_fortet (hf.1.isBinary i k) (hf.2.isBinary j l) h1 h2 h3 h0).2

theorem isPAML1Constraints_iff_eq_mul {n m : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    {y : Matrix (Fin m) (Fin m) ℝ} (z : Fin n → Fin m → Fin n → Fin m → ℝ)
    (hxy : IsPAMFeasible x y) :
    IsPAML1Constraints x y z ↔ ∀ i j k l, z i j k l = x i k * y j l := by
  constructor
  · exact fun hz i j k l ↦ hz.eq_mul hxy i j k l
  · intro heq i j k l
    rw [heq i j k l]
    have hf := (isPAMFeasible_iff x y).mp hxy
    rcases hf.1.isBinary i k with h | h <;> rcases hf.2.isBinary j l with g | g <;> simp [h, g]

/-- Feasibility predicate for Linearization 1 `(PAM_L1)`. -/
def IsPAML1Feasible {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (z v w : Fin n → Fin m → Fin n → Fin m → ℝ) (θ : Fin n → Fin m → ℝ) : Prop :=
  IsPAMFeasible x y ∧ IsPAML1Constraints x y z ∧
    (∀ k l k' l', (k', l') ∈ N (k, l) →
      (∑ i, ∑ j, A i j * z i j k l) - (∑ i, ∑ j, A i j * z i j k' l') ≤ v k l k' l') ∧
    (∀ k l k' l', (k', l') ∈ N (k, l) →
      -(∑ i, ∑ j, A i j * z i j k l) + (∑ i, ∑ j, A i j * z i j k' l') ≤ v k l k' l') ∧
    (∀ k l k' l', (k', l') ∈ N (k, l) → (v k l k' l') ^ p ≤ w k l k' l') ∧
    (∀ k l, ∑ kl' ∈ N (k, l), w k l kl'.1 kl'.2 ≤ θ k l)

lemma isPAML1Feasible_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (z v w : Fin n → Fin m → Fin n → Fin m → ℝ) (θ : Fin n → Fin m → ℝ) :
    IsPAML1Feasible A N p x y z v w θ ↔
      IsPAMFeasible x y ∧ IsPAML1Constraints x y z ∧
        (∀ k l k' l', (k', l') ∈ N (k, l) →
          (∑ i, ∑ j, A i j * z i j k l) - (∑ i, ∑ j, A i j * z i j k' l') ≤ v k l k' l') ∧
        (∀ k l k' l', (k', l') ∈ N (k, l) →
          -(∑ i, ∑ j, A i j * z i j k l) + (∑ i, ∑ j, A i j * z i j k' l') ≤ v k l k' l') ∧
        (∀ k l k' l', (k', l') ∈ N (k, l) → (v k l k' l') ^ p ≤ w k l k' l') ∧
        (∀ k l, ∑ kl' ∈ N (k, l), w k l kl'.1 kl'.2 ≤ θ k l) :=
  Iff.rfl

lemma IsPAML1Feasible.pamFeasible {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {N : Fin n × Fin m → Finset (Fin n × Fin m)} {p : ℝ}
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    {z v w : Fin n → Fin m → Fin n → Fin m → ℝ} {θ : Fin n → Fin m → ℝ}
    (h : IsPAML1Feasible A N p x y z v w θ) : IsPAMFeasible x y :=
  ((isPAML1Feasible_iff A N p x y z v w θ).mp h).1

/-- Equivalence between `(PAM_L1)` feasibility and Fortet constraints together with epigraph
feasibility. -/
theorem isPAML1Feasible_iff_constraints_and_epigraph {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (z v w : Fin n → Fin m → Fin n → Fin m → ℝ) (θ : Fin n → Fin m → ℝ) :
    IsPAML1Feasible A N p x y z v w θ ↔
      IsPAML1Constraints x y z ∧ IsPAMEpigraphFeasible A N p x y v w θ := by
  rw [isPAML1Feasible_iff, isPAMEpigraphFeasible_iff]
  constructor
  · rintro ⟨hxy, hz, hv1, hv2, hw, hθ⟩
    have hmul := hz.eq_mul hxy
    refine ⟨hz, hxy, fun k l k' l' hm ↦ ?_, fun k l k' l' hm ↦ ?_, hw, hθ⟩
    · have h := hv1 k l k' l' hm; simp_rw [hmul, ← mul_assoc] at h; exact h
    · have h := hv2 k l k' l' hm; simp_rw [hmul, ← mul_assoc] at h; exact h
  · rintro ⟨hz, hxy, hv1, hv2, hw, hθ⟩
    have hmul := hz.eq_mul hxy
    refine ⟨hxy, hz, fun k l k' l' hm ↦ ?_, fun k l k' l' hm ↦ ?_, hw, hθ⟩
    · have h := hv1 k l k' l' hm; simp_rw [hmul, ← mul_assoc]; exact h
    · have h := hv2 k l k' l' hm; simp_rw [hmul, ← mul_assoc]; exact h

/-- Objective function `∑_{k, l} θ_{kl}` of `(PAM_L1)`. -/
def pamL1Objective {n m : ℕ} (θ : Fin n → Fin m → ℝ) : ℝ :=
  ∑ k : Fin n, ∑ l : Fin m, θ k l

lemma pamL1Objective_def {n m : ℕ} (θ : Fin n → Fin m → ℝ) :
    pamL1Objective θ = ∑ k : Fin n, ∑ l : Fin m, θ k l := by
  rfl

lemma pamL1Objective_eq_pamEpigraphObjective {n m : ℕ} (θ : Fin n → Fin m → ℝ) :
    pamL1Objective θ = pamEpigraphObjective θ := by
  rw [pamL1Objective_def, pamEpigraphObjective_def]

/-- Optimality predicate for `(PAM_L1)`. -/
def IsPAML1Optimal {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (z v w : Fin n → Fin m → Fin n → Fin m → ℝ) (θ : Fin n → Fin m → ℝ) : Prop :=
  IsPAML1Feasible A N p x y z v w θ ∧
    ∀ x' y' z' v' w' θ', IsPAML1Feasible A N p x' y' z' v' w' θ' →
      pamL1Objective θ ≤ pamL1Objective θ'

lemma isPAML1Optimal_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (z v w : Fin n → Fin m → Fin n → Fin m → ℝ) (θ : Fin n → Fin m → ℝ) :
    IsPAML1Optimal A N p x y z v w θ ↔
      IsPAML1Feasible A N p x y z v w θ ∧
        ∀ x' y' z' v' w' θ', IsPAML1Feasible A N p x' y' z' v' w' θ' →
          pamL1Objective θ ≤ pamL1Objective θ' :=
  Iff.rfl

theorem pamObjective_le_pamL1Objective {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) {p : ℝ} (hp : 0 ≤ p)
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    {z v w : Fin n → Fin m → Fin n → Fin m → ℝ} {θ : Fin n → Fin m → ℝ}
    (hfeas : IsPAML1Feasible A N p x y z v w θ) :
    pamObjective A N p x y ≤ pamL1Objective θ := by
  rw [pamL1Objective_eq_pamEpigraphObjective]
  exact pamObjective_le_pamEpigraphObjective A N hp
    ((isPAML1Feasible_iff_constraints_and_epigraph A N p x y z v w θ).mp hfeas).2

theorem totalStress_le_pamL1Objective {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) {p : ℝ} (hp : 0 ≤ p)
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    {z v w : Fin n → Fin m → Fin n → Fin m → ℝ} {θ : Fin n → Fin m → ℝ}
    (hfeas : IsPAML1Feasible A N p x y z v w θ) :
    totalStress A N p (permOfAssignMatrix x ((isPAMFeasible_iff x y).mp hfeas.pamFeasible).1)
        (permOfAssignMatrix y ((isPAMFeasible_iff x y).mp hfeas.pamFeasible).2) ≤
      pamL1Objective θ := by
  have hxy := (isPAMFeasible_iff x y).mp hfeas.pamFeasible
  rw [← pamObjective_eq_totalStress A N p hxy.1 hxy.2]
  exact pamObjective_le_pamL1Objective A N hp hfeas

theorem exists_isPAML1Feasible_eq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ} (hxy : IsPAMFeasible x y) :
    ∃ z v w θ, IsPAML1Feasible A N p x y z v w θ ∧
      pamL1Objective θ = pamObjective A N p x y := by
  obtain ⟨v, w, θ, hepi, heq⟩ := exists_isPAMEpigraphFeasible_eq A N p hxy
  let z : Fin n → Fin m → Fin n → Fin m → ℝ := fun i j k l ↦ x i k * y j l
  have hz : IsPAML1Constraints x y z :=
    (isPAML1Constraints_iff_eq_mul z hxy).mpr fun _ _ _ _ ↦ rfl
  exact ⟨z, v, w, θ,
    (isPAML1Feasible_iff_constraints_and_epigraph A N p x y z v w θ).mpr ⟨hz, hepi⟩,
    (pamL1Objective_eq_pamEpigraphObjective θ).trans heq⟩

theorem isPAML1Optimal_iff_isOptimalStressSeriation {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) {p : ℝ} (hp : 0 ≤ p)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (z v w : Fin n → Fin m → Fin n → Fin m → ℝ) (θ : Fin n → Fin m → ℝ) :
    IsPAML1Optimal A N p x y z v w θ ↔
      IsPAML1Feasible A N p x y z v w θ ∧
        ∃ (hx : IsAssignmentMatrix x) (hy : IsAssignmentMatrix y),
          IsOptimalStressSeriation A N p (permOfAssignMatrix x hx) (permOfAssignMatrix y hy) ∧
          pamL1Objective θ =
            totalStress A N p (permOfAssignMatrix x hx) (permOfAssignMatrix y hy) := by
  rw [isPAML1Optimal_iff]
  constructor
  · rintro ⟨hfeas, hopt⟩
    have hepi := ((isPAML1Feasible_iff_constraints_and_epigraph A N p x y z v w θ).mp hfeas).2
    have hoptEpi : IsPAMEpigraphOptimal A N p x y v w θ := by
      refine (isPAMEpigraphOptimal_iff A N p x y v w θ).mpr ⟨hepi, fun x' y' v' w' θ' hf' ↦ ?_⟩
      let z' : Fin n → Fin m → Fin n → Fin m → ℝ := fun i j k l ↦ x' i k * y' j l
      have hz' := (isPAML1Constraints_iff_eq_mul z' hf'.pamFeasible).mpr fun _ _ _ _ ↦ rfl
      rw [← pamL1Objective_eq_pamEpigraphObjective, ← pamL1Objective_eq_pamEpigraphObjective]
      exact hopt x' y' z' v' w' θ'
        ((isPAML1Feasible_iff_constraints_and_epigraph A N p x' y' z' v' w' θ').mpr ⟨hz', hf'⟩)
    obtain ⟨_, hx, hy, hser, heq⟩ :=
      (isPAMEpigraphOptimal_iff_isOptimalStressSeriation A N hp x y v w θ).mp hoptEpi
    exact ⟨hfeas, hx, hy, hser, (pamL1Objective_eq_pamEpigraphObjective θ).trans heq⟩
  · rintro ⟨hfeas, hx, hy, hser, heq⟩
    have hepi := ((isPAML1Feasible_iff_constraints_and_epigraph A N p x y z v w θ).mp hfeas).2
    have hoptEpi := (isPAMEpigraphOptimal_iff_isOptimalStressSeriation A N hp x y v w θ).mpr
      ⟨hepi, hx, hy, hser, (pamL1Objective_eq_pamEpigraphObjective θ).symm.trans heq⟩
    refine ⟨hfeas, fun x' y' z' v' w' θ' hf' ↦ ?_⟩
    rw [pamL1Objective_eq_pamEpigraphObjective, pamL1Objective_eq_pamEpigraphObjective]
    exact ((isPAMEpigraphOptimal_iff A N p x y v w θ).mp hoptEpi).2 x' y' v' w' θ'
      ((isPAML1Feasible_iff_constraints_and_epigraph A N p x' y' z' v' w' θ').mp hf').2

theorem exists_isPAML1Optimal {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) {p : ℝ} (hp : 0 ≤ p) :
    ∃ x y z v w θ, IsPAML1Optimal A N p x y z v w θ := by
  obtain ⟨x, y, hopt⟩ := exists_isPAMOptimal A N p
  obtain ⟨z, v, w, θ, hfeas, heq⟩ :=
    exists_isPAML1Feasible_eq A N p ((isPAMOptimal_iff A N p x y).mp hopt).1
  obtain ⟨hx, hy, hser⟩ := (isPAMOptimal_iff_isOptimalStressSeriation A N p x y).mp hopt
  rw [pamObjective_eq_totalStress A N p hx hy] at heq
  exact ⟨x, y, z, v, w, θ,
    (isPAML1Optimal_iff_isOptimalStressSeriation A N hp x y z v w θ).mpr
      ⟨hfeas, hx, hy, hser, heq⟩⟩

/-- Pure-MILP `p = 1` specialization of `(PAM_L1)`, eliminating the auxiliary `w` variables. -/
def IsPAML1L1Feasible {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m))
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (z v : Fin n → Fin m → Fin n → Fin m → ℝ) (θ : Fin n → Fin m → ℝ) : Prop :=
  IsPAMFeasible x y ∧ IsPAML1Constraints x y z ∧
    (∀ k l k' l', (k', l') ∈ N (k, l) →
      (∑ i, ∑ j, A i j * z i j k l) - (∑ i, ∑ j, A i j * z i j k' l') ≤ v k l k' l') ∧
    (∀ k l k' l', (k', l') ∈ N (k, l) →
      -(∑ i, ∑ j, A i j * z i j k l) + (∑ i, ∑ j, A i j * z i j k' l') ≤ v k l k' l') ∧
    (∀ k l, ∑ kl' ∈ N (k, l), v k l kl'.1 kl'.2 ≤ θ k l)

lemma isPAML1L1Feasible_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m))
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (z v : Fin n → Fin m → Fin n → Fin m → ℝ) (θ : Fin n → Fin m → ℝ) :
    IsPAML1L1Feasible A N x y z v θ ↔
      IsPAMFeasible x y ∧ IsPAML1Constraints x y z ∧
        (∀ k l k' l', (k', l') ∈ N (k, l) →
          (∑ i, ∑ j, A i j * z i j k l) - (∑ i, ∑ j, A i j * z i j k' l') ≤ v k l k' l') ∧
        (∀ k l k' l', (k', l') ∈ N (k, l) →
          -(∑ i, ∑ j, A i j * z i j k l) + (∑ i, ∑ j, A i j * z i j k' l') ≤ v k l k' l') ∧
        (∀ k l, ∑ kl' ∈ N (k, l), v k l kl'.1 kl'.2 ≤ θ k l) :=
  Iff.rfl

lemma IsPAML1L1Feasible.pamFeasible {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {N : Fin n × Fin m → Finset (Fin n × Fin m)}
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    {z v : Fin n → Fin m → Fin n → Fin m → ℝ} {θ : Fin n → Fin m → ℝ}
    (h : IsPAML1L1Feasible A N x y z v θ) : IsPAMFeasible x y :=
  ((isPAML1L1Feasible_iff A N x y z v θ).mp h).1

theorem isPAML1L1Feasible_iff_isPAML1Feasible {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m))
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (z v : Fin n → Fin m → Fin n → Fin m → ℝ) (θ : Fin n → Fin m → ℝ) :
    IsPAML1L1Feasible A N x y z v θ ↔ IsPAML1Feasible A N 1 x y z v v θ := by
  simp only [isPAML1L1Feasible_iff, isPAML1Feasible_iff, Real.rpow_one]
  exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, fun _ _ _ _ _ ↦ le_rfl, h5⟩,
    fun ⟨h1, h2, h3, h4, _, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Optimality predicate for the `p = 1` pure-MILP specialization of `(PAM_L1)`. -/
def IsPAML1L1Optimal {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m))
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (z v : Fin n → Fin m → Fin n → Fin m → ℝ) (θ : Fin n → Fin m → ℝ) : Prop :=
  IsPAML1L1Feasible A N x y z v θ ∧
    ∀ x' y' z' v' θ', IsPAML1L1Feasible A N x' y' z' v' θ' →
      pamL1Objective θ ≤ pamL1Objective θ'

lemma isPAML1L1Optimal_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m))
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (z v : Fin n → Fin m → Fin n → Fin m → ℝ) (θ : Fin n → Fin m → ℝ) :
    IsPAML1L1Optimal A N x y z v θ ↔
      IsPAML1L1Feasible A N x y z v θ ∧
        ∀ x' y' z' v' θ', IsPAML1L1Feasible A N x' y' z' v' θ' →
          pamL1Objective θ ≤ pamL1Objective θ' :=
  Iff.rfl

theorem totalStress_le_pamL1Objective_one {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m))
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    {z v : Fin n → Fin m → Fin n → Fin m → ℝ} {θ : Fin n → Fin m → ℝ}
    (hfeas : IsPAML1L1Feasible A N x y z v θ) :
    totalStress A N 1 (permOfAssignMatrix x ((isPAMFeasible_iff x y).mp hfeas.pamFeasible).1)
        (permOfAssignMatrix y ((isPAMFeasible_iff x y).mp hfeas.pamFeasible).2) ≤
      pamL1Objective θ :=
  totalStress_le_pamL1Objective A N zero_le_one
    ((isPAML1L1Feasible_iff_isPAML1Feasible A N x y z v θ).mp hfeas)

theorem exists_isPAML1L1Feasible_eq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m))
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    ∃ z v θ, IsPAML1L1Feasible A N (assignMatrixOfPerm σr) (assignMatrixOfPerm σc) z v θ ∧
      pamL1Objective θ = totalStress A N 1 σr σc := by
  let x := assignMatrixOfPerm σr
  let y := assignMatrixOfPerm σc
  let z : Fin n → Fin m → Fin n → Fin m → ℝ := fun i j k l ↦ x i k * y j l
  let v : Fin n → Fin m → Fin n → Fin m → ℝ := fun k l k' l' ↦
    |(∑ i, ∑ j, A i j * z i j k l) - (∑ i, ∑ j, A i j * z i j k' l')|
  let θ : Fin n → Fin m → ℝ := fun k l ↦ ∑ kl' ∈ N (k, l), v k l kl'.1 kl'.2
  have hxy : IsPAMFeasible x y :=
    ⟨isAssignmentMatrix_assignMatrixOfPerm σr, isAssignmentMatrix_assignMatrixOfPerm σc⟩
  have hz : IsPAML1Constraints x y z :=
    (isPAML1Constraints_iff_eq_mul z hxy).mpr fun _ _ _ _ ↦ rfl
  refine ⟨z, v, θ, (isPAML1L1Feasible_iff A N x y z v θ).mpr
    ⟨hxy, hz, fun _ _ _ _ _ ↦ le_abs_self _, ?_, fun _ _ ↦ le_rfl⟩, ?_⟩
  · exact fun k l k' l' _ ↦
      (neg_le_abs ((∑ i, ∑ j, A i j * z i j k l) -
        (∑ i, ∑ j, A i j * z i j k' l'))).trans_eq' (by ring)
  · rw [← pamObjective_assignMatrixOfPerm A N 1 σr σc, pamObjective_def, pamL1Objective_def]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun kl' _ ↦ ?_
    have hzmul : ∀ p₁ q₁, ∑ i : Fin n, ∑ j : Fin m, A i j * z i j p₁ q₁ =
        ∑ i : Fin n, ∑ j : Fin m, A i j * x i p₁ * y j q₁ := fun p₁ q₁ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp only [z, mul_assoc]
    simp only [v, x, y, hzmul, Real.rpow_one]

theorem isPAML1L1Optimal_iff_isOptimalStressSeriation {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (N : Fin n × Fin m → Finset (Fin n × Fin m))
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (z v : Fin n → Fin m → Fin n → Fin m → ℝ) (θ : Fin n → Fin m → ℝ) :
    IsPAML1L1Optimal A N x y z v θ ↔
      IsPAML1L1Feasible A N x y z v θ ∧
        ∃ (hx : IsAssignmentMatrix x) (hy : IsAssignmentMatrix y),
          IsOptimalStressSeriation A N 1 (permOfAssignMatrix x hx) (permOfAssignMatrix y hy) ∧
          pamL1Objective θ =
            totalStress A N 1 (permOfAssignMatrix x hx) (permOfAssignMatrix y hy) := by
  rw [isPAML1L1Optimal_iff]
  constructor
  · rintro ⟨hfeas, hopt⟩
    have hxy := (isPAMFeasible_iff x y).mp hfeas.pamFeasible
    refine ⟨hfeas, hxy.1, hxy.2, ?_, ?_⟩
    · rw [isOptimalStressSeriation_iff]
      intro τr τc
      obtain ⟨z', v', θ', hfeas', heq'⟩ := exists_isPAML1L1Feasible_eq A N τr τc
      calc
        totalStress A N 1 (permOfAssignMatrix x hxy.1) (permOfAssignMatrix y hxy.2)
          ≤ pamL1Objective θ := totalStress_le_pamL1Objective_one A N hfeas
        _ ≤ pamL1Objective θ' := hopt _ _ z' v' θ' hfeas'
        _ = totalStress A N 1 τr τc := heq'
    · obtain ⟨z₀, v₀, θ₀, hfeas₀, heq₀⟩ := exists_isPAML1L1Feasible_eq A N
        (permOfAssignMatrix x hxy.1) (permOfAssignMatrix y hxy.2)
      rw [assignMatrixOfPerm_permOfAssignMatrix, assignMatrixOfPerm_permOfAssignMatrix] at hfeas₀
      exact le_antisymm ((hopt x y z₀ v₀ θ₀ hfeas₀).trans_eq heq₀)
        (totalStress_le_pamL1Objective_one A N hfeas)
  · rintro ⟨hfeas, hx, hy, hser, heq⟩
    refine ⟨hfeas, fun x' y' z' v' θ' hfeas' ↦ ?_⟩
    have hxy' := (isPAMFeasible_iff x' y').mp hfeas'.pamFeasible
    exact (heq.trans_le ((isOptimalStressSeriation_iff A N 1 _ _).mp hser _ _)).trans
      (totalStress_le_pamL1Objective_one A N hfeas')

theorem exists_isPAML1L1Optimal {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) :
    ∃ x y z v θ, IsPAML1L1Optimal A N x y z v θ := by
  obtain ⟨σr, σc, hopt, -⟩ := exists_isOptimalStressSeriation A N 1
  obtain ⟨z, v, θ, hfeas, heq⟩ := exists_isPAML1L1Feasible_eq A N σr σc
  refine ⟨assignMatrixOfPerm σr, assignMatrixOfPerm σc, z, v, θ,
    (isPAML1L1Optimal_iff_isOptimalStressSeriation A N _ _ z v θ).mpr
      ⟨hfeas, isAssignmentMatrix_assignMatrixOfPerm σr, isAssignmentMatrix_assignMatrixOfPerm σc,
        ?_, ?_⟩⟩
  · simpa only [permOfAssignMatrix_assignMatrixOfPerm] using hopt
  · simpa only [permOfAssignMatrix_assignMatrixOfPerm] using heq

/-- Feasibility predicate for the coordinated square `(PAM_L1)` model (`n = m`, `x = y`). -/
def IsCoordPAML1Feasible {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n × Fin n → Finset (Fin n × Fin n)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (z v w : Fin n → Fin n → Fin n → Fin n → ℝ)
    (θ : Fin n → Fin n → ℝ) : Prop :=
  IsPAML1Feasible A N p x x z v w θ

lemma isCoordPAML1Feasible_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n × Fin n → Finset (Fin n × Fin n)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (z v w : Fin n → Fin n → Fin n → Fin n → ℝ)
    (θ : Fin n → Fin n → ℝ) :
    IsCoordPAML1Feasible A N p x z v w θ ↔
      IsAssignmentMatrix x ∧ IsPAML1Constraints x x z ∧
        (∀ k l k' l', (k', l') ∈ N (k, l) →
          (∑ i, ∑ j, A i j * z i j k l) - (∑ i, ∑ j, A i j * z i j k' l') ≤ v k l k' l') ∧
        (∀ k l k' l', (k', l') ∈ N (k, l) →
          -(∑ i, ∑ j, A i j * z i j k l) + (∑ i, ∑ j, A i j * z i j k' l') ≤ v k l k' l') ∧
        (∀ k l k' l', (k', l') ∈ N (k, l) → (v k l k' l') ^ p ≤ w k l k' l') ∧
        (∀ k l, ∑ kl' ∈ N (k, l), w k l kl'.1 kl'.2 ≤ θ k l) := by
  change IsPAML1Feasible A N p x x z v w θ ↔ _
  rw [isPAML1Feasible_iff, isPAMFeasible_iff]
  exact ⟨fun ⟨⟨hx, _⟩, hr⟩ ↦ ⟨hx, hr⟩, fun ⟨hx, hr⟩ ↦ ⟨⟨hx, hx⟩, hr⟩⟩

lemma IsCoordPAML1Feasible.isAssignmentMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {N : Fin n × Fin n → Finset (Fin n × Fin n)} {p : ℝ}
    {x : Matrix (Fin n) (Fin n) ℝ} {z v w : Fin n → Fin n → Fin n → Fin n → ℝ}
    {θ : Fin n → Fin n → ℝ} (h : IsCoordPAML1Feasible A N p x z v w θ) :
    IsAssignmentMatrix x :=
  ((isCoordPAML1Feasible_iff A N p x z v w θ).mp h).1

/-- Optimality predicate for the coordinated square `(PAM_L1)` model (`x = y`). -/
def IsCoordPAML1Optimal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n × Fin n → Finset (Fin n × Fin n)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (z v w : Fin n → Fin n → Fin n → Fin n → ℝ)
    (θ : Fin n → Fin n → ℝ) : Prop :=
  IsCoordPAML1Feasible A N p x z v w θ ∧
    ∀ x' z' v' w' θ', IsCoordPAML1Feasible A N p x' z' v' w' θ' →
      pamL1Objective θ ≤ pamL1Objective θ'

lemma isCoordPAML1Optimal_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n × Fin n → Finset (Fin n × Fin n)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (z v w : Fin n → Fin n → Fin n → Fin n → ℝ)
    (θ : Fin n → Fin n → ℝ) :
    IsCoordPAML1Optimal A N p x z v w θ ↔
      IsCoordPAML1Feasible A N p x z v w θ ∧
        ∀ x' z' v' w' θ', IsCoordPAML1Feasible A N p x' z' v' w' θ' →
          pamL1Objective θ ≤ pamL1Objective θ' :=
  Iff.rfl

theorem totalStress_le_pamL1Objective_coord {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n × Fin n → Finset (Fin n × Fin n)) {p : ℝ} (hp : 0 ≤ p)
    {x : Matrix (Fin n) (Fin n) ℝ} {z v w : Fin n → Fin n → Fin n → Fin n → ℝ}
    {θ : Fin n → Fin n → ℝ} (hfeas : IsCoordPAML1Feasible A N p x z v w θ) :
    totalStress A N p (permOfAssignMatrix x hfeas.isAssignmentMatrix)
        (permOfAssignMatrix x hfeas.isAssignmentMatrix) ≤
      pamL1Objective θ := by
  have hx := hfeas.isAssignmentMatrix
  rw [← pamObjective_eq_totalStress A N p hx hx]
  have hf : IsPAML1Feasible A N p x x z v w θ :=
    (isPAML1Feasible_iff A N p x x z v w θ).mpr
      ⟨⟨hx, hx⟩, ((isCoordPAML1Feasible_iff A N p x z v w θ).mp hfeas).2⟩
  exact pamObjective_le_pamL1Objective A N hp hf

theorem exists_isCoordPAML1Feasible_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n × Fin n → Finset (Fin n × Fin n)) (p : ℝ) (σ : Equiv.Perm (Fin n)) :
    ∃ z v w θ, IsCoordPAML1Feasible A N p (assignMatrixOfPerm σ) z v w θ ∧
      pamL1Objective θ = totalStress A N p σ σ := by
  have hx := isAssignmentMatrix_assignMatrixOfPerm σ
  obtain ⟨z, v, w, θ, hfeas, heq⟩ := exists_isPAML1Feasible_eq A N p ⟨hx, hx⟩
  rw [pamObjective_assignMatrixOfPerm] at heq
  exact ⟨z, v, w, θ, hfeas, heq⟩

theorem isCoordPAML1Optimal_iff_isOptimalCoordStressSeriation {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (N : Fin n × Fin n → Finset (Fin n × Fin n))
    {p : ℝ} (hp : 0 ≤ p) (x : Matrix (Fin n) (Fin n) ℝ)
    (z v w : Fin n → Fin n → Fin n → Fin n → ℝ) (θ : Fin n → Fin n → ℝ) :
    IsCoordPAML1Optimal A N p x z v w θ ↔
      IsCoordPAML1Feasible A N p x z v w θ ∧
        ∃ hx : IsAssignmentMatrix x,
          IsOptimalCoordStressSeriation A N p (permOfAssignMatrix x hx) ∧
          pamL1Objective θ =
            totalStress A N p (permOfAssignMatrix x hx) (permOfAssignMatrix x hx) := by
  rw [isCoordPAML1Optimal_iff]
  constructor
  · rintro ⟨hfeas, hopt⟩
    have hx := hfeas.isAssignmentMatrix
    refine ⟨hfeas, hx, ?_, ?_⟩
    · rw [isOptimalCoordStressSeriation_iff]
      intro τ
      obtain ⟨z', v', w', θ', hfeas', heq'⟩ := exists_isCoordPAML1Feasible_eq A N p τ
      calc
        totalStress A N p (permOfAssignMatrix x hx) (permOfAssignMatrix x hx)
          ≤ pamL1Objective θ := totalStress_le_pamL1Objective_coord A N hp hfeas
        _ ≤ pamL1Objective θ' := hopt _ z' v' w' θ' hfeas'
        _ = totalStress A N p τ τ := heq'
    · obtain ⟨z₀, v₀, w₀, θ₀, hfeas₀, heq₀⟩ :=
        exists_isCoordPAML1Feasible_eq A N p (permOfAssignMatrix x hx)
      rw [assignMatrixOfPerm_permOfAssignMatrix] at hfeas₀
      exact le_antisymm ((hopt x z₀ v₀ w₀ θ₀ hfeas₀).trans_eq heq₀)
        (totalStress_le_pamL1Objective_coord A N hp hfeas)
  · rintro ⟨hfeas, hx, hser, heq⟩
    refine ⟨hfeas, fun x' z' v' w' θ' hfeas' ↦ ?_⟩
    exact (heq.trans_le ((isOptimalCoordStressSeriation_iff A N p _).mp hser _)).trans
      (totalStress_le_pamL1Objective_coord A N hp hfeas')

theorem exists_isCoordPAML1Optimal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n × Fin n → Finset (Fin n × Fin n)) {p : ℝ} (hp : 0 ≤ p) :
    ∃ x z v w θ, IsCoordPAML1Optimal A N p x z v w θ := by
  obtain ⟨σ, hopt, -⟩ := exists_isOptimalCoordStressSeriation A N p
  obtain ⟨z, v, w, θ, hfeas, heq⟩ := exists_isCoordPAML1Feasible_eq A N p σ
  refine ⟨assignMatrixOfPerm σ, z, v, w, θ,
    (isCoordPAML1Optimal_iff_isOptimalCoordStressSeriation A N hp _ z v w θ).mpr
      ⟨hfeas, isAssignmentMatrix_assignMatrixOfPerm σ, ?_, ?_⟩⟩
  · simpa only [permOfAssignMatrix_assignMatrixOfPerm] using hopt
  · simpa only [permOfAssignMatrix_assignMatrixOfPerm] using heq

end PAML1Model

/-! ### Symmetry breaking (`L296–300`) -/

section SymmetryBreaking

/-- Binary-weighted symmetry-breaking constraint: for `2 ≤ n`,
`∑ k, 2 ^ k * x 0 k ≤ ∑ k, 2 ^ k * x 1 k`. -/
def SatisfiesSymmetryBreaking {n : ℕ} (x : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ hn : 2 ≤ n,
    ∑ k : Fin n, (2 : ℝ) ^ (k : ℕ) * x ⟨0, lt_of_lt_of_le (by decide) hn⟩ k ≤
      ∑ k : Fin n, (2 : ℝ) ^ (k : ℕ) * x ⟨1, lt_of_lt_of_le (by decide) hn⟩ k

lemma satisfiesSymmetryBreaking_iff {n : ℕ} (x : Matrix (Fin n) (Fin n) ℝ) :
    SatisfiesSymmetryBreaking x ↔
      ∀ hn : 2 ≤ n,
        ∑ k : Fin n, (2 : ℝ) ^ (k : ℕ) * x ⟨0, lt_of_lt_of_le (by decide) hn⟩ k ≤
          ∑ k : Fin n, (2 : ℝ) ^ (k : ℕ) * x ⟨1, lt_of_lt_of_le (by decide) hn⟩ k :=
  Iff.rfl

private lemma sum_two_pow_mul_assignMatrixOfPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ∑ k : Fin n, (2 : ℝ) ^ (k : ℕ) * assignMatrixOfPerm σ i k = (2 : ℝ) ^ (σ i : ℕ) := by
  rw [Finset.sum_eq_single (σ i)]
  · simp
  · intro k _ hk
    simp [hk.symm]
  · intro hmem
    exact (hmem (Finset.mem_univ (σ i))).elim

theorem satisfiesSymmetryBreaking_assignMatrixOfPerm_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    SatisfiesSymmetryBreaking (assignMatrixOfPerm σ) ↔
      ∀ hn : 2 ≤ n,
        σ ⟨0, lt_of_lt_of_le (by decide) hn⟩ < σ ⟨1, lt_of_lt_of_le (by decide) hn⟩ := by
  rw [satisfiesSymmetryBreaking_iff]
  refine forall_congr' fun hn ↦ ?_
  rw [sum_two_pow_mul_assignMatrixOfPerm, sum_two_pow_mul_assignMatrixOfPerm]
  rw [pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]
  change (σ ⟨0, lt_of_lt_of_le (by decide) hn⟩ : ℕ) ≤
      (σ ⟨1, lt_of_lt_of_le (by decide) hn⟩ : ℕ) ↔
    σ ⟨0, lt_of_lt_of_le (by decide) hn⟩ < σ ⟨1, lt_of_lt_of_le (by decide) hn⟩
  rw [← Fin.le_def]
  have hne : σ ⟨0, lt_of_lt_of_le (by decide) hn⟩ ≠
      σ ⟨1, lt_of_lt_of_le (by decide) hn⟩ := fun h ↦ by
    have := σ.injective h
    simp [Fin.ext_iff] at this
  exact ⟨fun hle ↦ lt_of_le_of_ne hle hne, le_of_lt⟩

theorem satisfiesSymmetryBreaking_iff_perm_lt {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    SatisfiesSymmetryBreaking (assignMatrixOfPerm σ) ↔
      σ ⟨0, lt_of_lt_of_le (by decide) hn⟩ < σ ⟨1, lt_of_lt_of_le (by decide) hn⟩ := by
  rw [satisfiesSymmetryBreaking_assignMatrixOfPerm_iff]
  exact ⟨fun h ↦ h hn, fun h _ ↦ h⟩

theorem satisfiesSymmetryBreaking_iff_permOfAssignMatrix_lt {n : ℕ} (hn : 2 ≤ n)
    {x : Matrix (Fin n) (Fin n) ℝ} (hx : IsAssignmentMatrix x) :
    SatisfiesSymmetryBreaking x ↔
      permOfAssignMatrix x hx ⟨0, lt_of_lt_of_le (by decide) hn⟩ <
        permOfAssignMatrix x hx ⟨1, lt_of_lt_of_le (by decide) hn⟩ := by
  conv_lhs => rw [← assignMatrixOfPerm_permOfAssignMatrix x hx]
  exact satisfiesSymmetryBreaking_iff_perm_lt hn _

/-- Post-composition of a permutation `σ : Equiv.Perm (Fin n)` with order reversal `Fin.rev`. -/
def revPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  ⟨fun i ↦ (σ i).rev, fun k ↦ σ.symm k.rev, fun i ↦ by simp, fun k ↦ by simp⟩

@[simp]
lemma revPerm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    revPerm σ i = (σ i).rev := by
  rfl

@[simp]
lemma revPerm_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    (revPerm σ).symm k = σ.symm k.rev := by
  rfl

private lemma fin_rev_lt_rev_iff {n : ℕ} (a b : Fin n) : a.rev < b.rev ↔ b < a := by
  have hpos : 1 ≤ n := Nat.succ_le_of_lt (Fin.pos a)
  change (a.rev : ℕ) < (b.rev : ℕ) ↔ (b : ℕ) < (a : ℕ)
  simp [Fin.val_rev]
  omega

/-- Any row-reversal invariant neighborhood preserves total stress under `revPerm σr`. -/
theorem totalStress_revPerm_left_eq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m))
    (hN : ∀ p q : Fin n × Fin m, (q.1.rev, q.2) ∈ N (p.1.rev, p.2) ↔ q ∈ N p)
    (p : ℝ) (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    totalStress A N p (revPerm σr) σc = totalStress A N p σr σc := by
  rw [totalStress_eq_reordered, totalStress_eq_reordered]
  refine Finset.sum_bij (fun k _ ↦ k.rev) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ hab ↦ Fin.rev_inj.mp hab)
    (fun k _ ↦ ⟨k.rev, Finset.mem_univ _, Fin.rev_rev k⟩) ?_
  intro k _
  refine Finset.sum_congr rfl fun l _ ↦
    Finset.sum_bij (fun kl' _ ↦ (kl'.1.rev, kl'.2)) (fun _ h ↦ (hN (k, l) _).mpr h)
      (fun _ _ _ _ hab ↦
        let hp := Prod.ext_iff.mp hab; Prod.ext (Fin.rev_inj.mp hp.1) hp.2)
      (fun kl' h ↦ ⟨(kl'.1.rev, kl'.2), (hN (k, l) _).mp (by simpa using h), by ext <;> simp⟩)
      (fun _ _ ↦ by simp [reorderMatrix_apply])

/-- Any jointly reversal invariant neighborhood preserves total stress under `(revPerm σ,
revPerm σ)`. -/
theorem totalStress_revPerm_both_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n × Fin n → Finset (Fin n × Fin n))
    (hN : ∀ p q : Fin n × Fin n, (q.1.rev, q.2.rev) ∈ N (p.1.rev, p.2.rev) ↔ q ∈ N p)
    (p : ℝ) (σ : Equiv.Perm (Fin n)) :
    totalStress A N p (revPerm σ) (revPerm σ) = totalStress A N p σ σ := by
  rw [totalStress_eq_reordered, totalStress_eq_reordered]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Finset.sum_bij (fun kl _ ↦ (kl.1.rev, kl.2.rev)) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ hab ↦
      let hp := Prod.ext_iff.mp hab; Prod.ext (Fin.rev_inj.mp hp.1) (Fin.rev_inj.mp hp.2))
    (fun kl _ ↦ ⟨(kl.1.rev, kl.2.rev), Finset.mem_univ _, by ext <;> simp⟩) ?_
  intro kl _
  refine Finset.sum_bij (fun kl' _ ↦ (kl'.1.rev, kl'.2.rev)) (fun _ h ↦ (hN kl _).mpr h)
    (fun _ _ _ _ hab ↦
      let hp := Prod.ext_iff.mp hab; Prod.ext (Fin.rev_inj.mp hp.1) (Fin.rev_inj.mp hp.2))
    (fun kl' h ↦ ⟨(kl'.1.rev, kl'.2.rev), (hN kl _).mp (by simpa using h), by ext <;> simp⟩)
    (fun _ _ ↦ by simp [reorderMatrix_apply])

theorem exists_isOptimalStressSeriation_symmBroken_of_rowRev {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (N : Fin n × Fin m → Finset (Fin n × Fin m))
    (hN : ∀ p q : Fin n × Fin m, (q.1.rev, q.2) ∈ N (p.1.rev, p.2) ↔ q ∈ N p) (p : ℝ) :
    ∃ σr : Equiv.Perm (Fin n), ∃ σc : Equiv.Perm (Fin m),
      IsOptimalStressSeriation A N p σr σc ∧
        SatisfiesSymmetryBreaking (assignMatrixOfPerm σr) := by
  obtain ⟨σr, σc, hopt, -⟩ := exists_isOptimalStressSeriation A N p
  by_cases hn : 2 ≤ n
  · let i0 : Fin n := ⟨0, lt_of_lt_of_le (by decide) hn⟩
    let i1 : Fin n := ⟨1, lt_of_lt_of_le (by decide) hn⟩
    by_cases hlt : σr i0 < σr i1
    · exact ⟨σr, σc, hopt, (satisfiesSymmetryBreaking_iff_perm_lt hn σr).mpr hlt⟩
    · have hne : σr i0 ≠ σr i1 := fun h ↦ by
        have := σr.injective h; simp [i0, i1, Fin.ext_iff] at this
      have hrevlt : revPerm σr i0 < revPerm σr i1 :=
        (fin_rev_lt_rev_iff (σr i0) (σr i1)).mpr (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
      refine ⟨revPerm σr, σc, ?_, (satisfiesSymmetryBreaking_iff_perm_lt hn _).mpr hrevlt⟩
      rw [isOptimalStressSeriation_iff]
      intro τr τc
      rw [totalStress_revPerm_left_eq A N hN p σr σc]
      exact (isOptimalStressSeriation_iff A N p σr σc).mp hopt τr τc
  · exact ⟨σr, σc, hopt, fun h ↦ (hn h).elim⟩

/-- Existence of a symmetry-broken optimal seriation (`σr 0 < σr 1` when `2 ≤ n`) for any
Euclidean ball neighborhood `ballNeighborhood n m ε`. -/
theorem exists_isOptimalStressSeriation_symmBroken {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (ε p : ℝ) :
    ∃ σr : Equiv.Perm (Fin n), ∃ σc : Equiv.Perm (Fin m),
      IsOptimalStressSeriation A (ballNeighborhood n m ε) p σr σc ∧
        SatisfiesSymmetryBreaking (assignMatrixOfPerm σr) :=
  exists_isOptimalStressSeriation_symmBroken_of_rowRev A (ballNeighborhood n m ε)
    (fun _ _ ↦ rowRev_mem_ballNeighborhood_iff) p

theorem exists_isPAMOptimal_symmBroken {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (ε p : ℝ) :
    ∃ x y, IsPAMOptimal A (ballNeighborhood n m ε) p x y ∧ SatisfiesSymmetryBreaking x := by
  obtain ⟨σr, σc, hopt, hsymm⟩ := exists_isOptimalStressSeriation_symmBroken A ε p
  exact ⟨assignMatrixOfPerm σr, assignMatrixOfPerm σc,
    (isPAMOptimal_assignMatrixOfPerm_iff A (ballNeighborhood n m ε) p σr σc).mpr hopt, hsymm⟩

theorem exists_isOptimalCoordStressSeriation_symmBroken_of_bothRev {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (N : Fin n × Fin n → Finset (Fin n × Fin n))
    (hN : ∀ p q : Fin n × Fin n, (q.1.rev, q.2.rev) ∈ N (p.1.rev, p.2.rev) ↔ q ∈ N p)
    (p : ℝ) :
    ∃ σ : Equiv.Perm (Fin n),
      IsOptimalCoordStressSeriation A N p σ ∧
        SatisfiesSymmetryBreaking (assignMatrixOfPerm σ) := by
  obtain ⟨σ, hopt, -⟩ := exists_isOptimalCoordStressSeriation A N p
  by_cases hn : 2 ≤ n
  · let i0 : Fin n := ⟨0, lt_of_lt_of_le (by decide) hn⟩
    let i1 : Fin n := ⟨1, lt_of_lt_of_le (by decide) hn⟩
    by_cases hlt : σ i0 < σ i1
    · exact ⟨σ, hopt, (satisfiesSymmetryBreaking_iff_perm_lt hn σ).mpr hlt⟩
    · have hne : σ i0 ≠ σ i1 := fun h ↦ by
        have := σ.injective h; simp [i0, i1, Fin.ext_iff] at this
      have hrevlt : revPerm σ i0 < revPerm σ i1 :=
        (fin_rev_lt_rev_iff (σ i0) (σ i1)).mpr (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
      refine ⟨revPerm σ, ?_, (satisfiesSymmetryBreaking_iff_perm_lt hn _).mpr hrevlt⟩
      rw [isOptimalCoordStressSeriation_iff]
      intro τ
      rw [totalStress_revPerm_both_eq A N hN p σ]
      exact (isOptimalCoordStressSeriation_iff A N p σ).mp hopt τ
  · exact ⟨σ, hopt, fun h ↦ (hn h).elim⟩

/-- Existence of a symmetry-broken optimal coordinated seriation (`σ 0 < σ 1` when `2 ≤ n`) for
any square Euclidean ball neighborhood `ballNeighborhood n n ε`. -/
theorem exists_isOptimalCoordStressSeriation_symmBroken {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (ε p : ℝ) :
    ∃ σ : Equiv.Perm (Fin n),
      IsOptimalCoordStressSeriation A (ballNeighborhood n n ε) p σ ∧
        SatisfiesSymmetryBreaking (assignMatrixOfPerm σ) :=
  exists_isOptimalCoordStressSeriation_symmBroken_of_bothRev A (ballNeighborhood n n ε)
    (fun _ _ ↦ bothRev_mem_ballNeighborhood_iff) p

end SymmetryBreaking

end Papers.arxiv_2506_19821
