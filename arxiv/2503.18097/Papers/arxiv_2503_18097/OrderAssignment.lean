/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Blanco, Miguel A. Pozo, Justo
   Puerto, Alberto Torrejon, "Linear, nested, and quadratic ordered measures: Computation and
   incorporation into optimization problems", arXiv:2503.18097,
   https://arxiv.org/abs/2503.18097. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2503_18097.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Order-Assignment Integer Programming Formulation for Linear Ordered Measures

Order-assignment constraint set `IsOrderAssignment` (`\mathcal{O}(x)`), its characterization via
permutation matrices (`Equiv.Perm.permMatrix`), the invariance of sorted coordinates across all
feasible assignment matrices (`TauCeti.orderStatistic`), and the assignment-based integer linear
programming formulation (`l1Obj`, `isLeast_l1Obj`) of `lMeasure`.

## Main declarations

- **Order-assignment predicate & API**: `IsOrderAssignment`, `isOrderAssignment_def`,
  `isOrderAssignment_iff`, `IsOrderAssignment.isBinary`, `IsOrderAssignment.sum_col`,
  `IsOrderAssignment.sum_row`, `IsOrderAssignment.step_le`.
- **Permutation-matrix characterization**: `existsUnique_permMatrix_of_isBinary_sum_eq_one`,
  `isOrderAssignment_inv_permMatrix_iff`, `isOrderAssignment_iff_exists_perm`,
  `sum_mul_eq_orderStatistic_of_isOrderAssignment`, `sortingAssignmentMatrix`,
  `sortingAssignmentMatrix_def`, `sortingAssignmentMatrix_apply`,
  `isOrderAssignment_sortingMatrix`, `exists_isOrderAssignment`, `isOrderAssignment_comp_perm`.
- **Assignment LP formulation**: `l1Obj`, `l1Obj_def`, `l1Obj_eq_sum_col`,
  `l1Obj_comp_perm`, `l1Obj_eq_lMeasure_of_isOrderAssignment`, `isLeast_l1Obj`.
- **Non-vacuity benchmark**: `isOrderAssignment_fin3_benchmark`.

## Source correspondence

Formalized from Victor Blanco, Miguel A. Pozo, Justo Puerto, Alberto Torrejon,
*Linear, nested, and quadratic ordered measures: Computation and incorporation into optimization
problems* (`arXiv:2503.18097`), inside `namespace Papers.«arxiv-2503.18097»`:
- Section 3.1 (`\label{form:L_1}`, `\label{cons:L_1_0}`–`\label{cons:L_1_4}`): `l1Obj`,
  `l1Obj_eq_lMeasure_of_isOrderAssignment`, `isLeast_l1Obj`.
- Section 4 (`\mathcal{O}(x)`): `IsOrderAssignment`, permutation-matrix characterization, and
  canonical `sortingAssignmentMatrix`.
-/

@[expose] public section

namespace Papers.arxiv_2503_18097

/-! ### 1. Order-Assignment Polytope `IsOrderAssignment` -/

section OrderAssignment

/-- Feasibility predicate for the order-assignment set `\mathcal{O}(x)`
(`\label{cons:L_1_1}`–`\label{cons:L_1_4}`): `z` has binary entries, every column and row sums to
`1`, and column dot products `∑ i, z i k * x i` are nondecreasing in `k`. -/
def IsOrderAssignment {n : ℕ} (x : Fin n → ℝ) (z : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i k, Optimization.IsBinary (z i k)) ∧
    (∀ k, ∑ i : Fin n, z i k = 1) ∧
    (∀ i, ∑ k : Fin n, z i k = 1) ∧
    ∀ k : Fin n, ∀ hk : k.val + 1 < n,
      (∑ i : Fin n, z i k * x i) ≤ ∑ i : Fin n, z i ⟨k.val + 1, hk⟩ * x i

theorem isOrderAssignment_def {n : ℕ} (x : Fin n → ℝ) (z : Matrix (Fin n) (Fin n) ℝ) :
    IsOrderAssignment x z =
      ((∀ i k, Optimization.IsBinary (z i k)) ∧
        (∀ k, ∑ i : Fin n, z i k = 1) ∧
        (∀ i, ∑ k : Fin n, z i k = 1) ∧
        ∀ k : Fin n, ∀ hk : k.val + 1 < n,
          (∑ i : Fin n, z i k * x i) ≤ ∑ i : Fin n, z i ⟨k.val + 1, hk⟩ * x i) :=
  rfl

@[simp, grind =]
theorem isOrderAssignment_iff {n : ℕ} (x : Fin n → ℝ) (z : Matrix (Fin n) (Fin n) ℝ) :
    IsOrderAssignment x z ↔
      (∀ i k, Optimization.IsBinary (z i k)) ∧
        (∀ k, ∑ i : Fin n, z i k = 1) ∧
        (∀ i, ∑ k : Fin n, z i k = 1) ∧
        ∀ k : Fin n, ∀ hk : k.val + 1 < n,
          (∑ i : Fin n, z i k * x i) ≤ ∑ i : Fin n, z i ⟨k.val + 1, hk⟩ * x i :=
  Iff.rfl

/-- Every entry of a feasible order assignment matrix is binary. -/
theorem IsOrderAssignment.isBinary {n : ℕ} {x : Fin n → ℝ} {z : Matrix (Fin n) (Fin n) ℝ}
    (h : IsOrderAssignment x z) (i k : Fin n) : Optimization.IsBinary (z i k) :=
  h.1 i k

/-- Every column of a feasible order assignment matrix sums to `1`. -/
theorem IsOrderAssignment.sum_col {n : ℕ} {x : Fin n → ℝ} {z : Matrix (Fin n) (Fin n) ℝ}
    (h : IsOrderAssignment x z) (k : Fin n) : ∑ i : Fin n, z i k = 1 :=
  h.2.1 k

/-- Every row of a feasible order assignment matrix sums to `1`. -/
theorem IsOrderAssignment.sum_row {n : ℕ} {x : Fin n → ℝ} {z : Matrix (Fin n) (Fin n) ℝ}
    (h : IsOrderAssignment x z) (i : Fin n) : ∑ k : Fin n, z i k = 1 :=
  h.2.2.1 i

/-- Consecutive assigned values in a feasible order assignment are nondecreasing. -/
theorem IsOrderAssignment.step_le {n : ℕ} {x : Fin n → ℝ} {z : Matrix (Fin n) (Fin n) ℝ}
    (h : IsOrderAssignment x z) (k : Fin n) (hk : k.val + 1 < n) :
    (∑ i : Fin n, z i k * x i) ≤ ∑ i : Fin n, z i ⟨k.val + 1, hk⟩ * x i :=
  h.2.2.2 k hk

end OrderAssignment

/-! ### 2. Permutation-Matrix Characterization and Order-Statistic Invariance -/

section PermutationCharacterization

private lemma existsUnique_eq_one_of_isBinary_sum_eq_one {n : ℕ} {f : Fin n → ℝ}
    (hf : ∀ j, Optimization.IsBinary (f j)) (hsum : ∑ j : Fin n, f j = 1) :
    ∃! j : Fin n, f j = 1 := by
  have hex : ∃ j : Fin n, f j = 1 := by
    by_contra hne
    push Not at hne
    have hzero : ∀ j : Fin n, f j = 0 := fun j ↦ (hf j).eq_zero_of_ne_one (hne j)
    simp [hzero] at hsum
  obtain ⟨j₀, hj₀⟩ := hex
  refine ⟨j₀, hj₀, fun j hj ↦ ?_⟩
  by_contra hne
  have hle : f j ≤ ∑ i ∈ Finset.univ.erase j₀, f i :=
    Finset.single_le_sum (fun i _ ↦ (hf i).nonneg) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
  have hsplit : f j₀ + ∑ i ∈ Finset.univ.erase j₀, f i = ∑ i : Fin n, f i :=
    Finset.add_sum_erase Finset.univ f (Finset.mem_univ j₀)
  linarith

private lemma permMatrix_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i k : Fin n) :
    (σ.permMatrix ℝ) i k = if σ i = k then 1 else 0 := by
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply, eq_comm]

private lemma inv_permMatrix_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i k : Fin n) :
    (σ⁻¹.permMatrix ℝ) i k = if i = σ k then 1 else 0 := by
  rw [permMatrix_apply]
  have hiff : σ⁻¹ i = k ↔ i = σ k := by
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  simp only [hiff]

private lemma sum_inv_permMatrix_mul {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ)
    (k : Fin n) :
    ∑ i : Fin n, (σ⁻¹.permMatrix ℝ) i k * x i = x (σ k) := by
  simp only [inv_permMatrix_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

private lemma monotone_iff_step_le {n : ℕ} (f : Fin n → ℝ) :
    Monotone f ↔ ∀ k : Fin n, ∀ hk : k.val + 1 < n, f k ≤ f ⟨k.val + 1, hk⟩ := by
  cases n with
  | zero => exact ⟨fun _ k ↦ k.elim0, fun _ ↦ Subsingleton.monotone f⟩
  | succ m =>
    rw [Fin.monotone_iff_le_succ]
    refine ⟨fun h k hk ↦ ?_, fun h k ↦ ?_⟩
    · have hkm : k.val < m := by omega
      simpa [Fin.castSucc, Fin.succ] using h ⟨k.val, hkm⟩
    · simpa [Fin.castSucc, Fin.succ] using h k.castSucc (by simp [k.isLt])

/-- Any binary matrix with all column sums and row sums equal to `1` is `σ.permMatrix ℝ` for a
unique permutation `σ : Equiv.Perm (Fin n)`. -/
theorem existsUnique_permMatrix_of_isBinary_sum_eq_one {n : ℕ}
    {z : Matrix (Fin n) (Fin n) ℝ}
    (hbin : ∀ i k, Optimization.IsBinary (z i k))
    (hcol : ∀ k, ∑ i : Fin n, z i k = 1)
    (hrow : ∀ i, ∑ k : Fin n, z i k = 1) :
    ∃! σ : Equiv.Perm (Fin n), z = σ.permMatrix ℝ := by
  classical
  have hrowU : ∀ i : Fin n, ∃! k : Fin n, z i k = 1 :=
    fun i ↦ existsUnique_eq_one_of_isBinary_sum_eq_one (fun k ↦ hbin i k) (hrow i)
  have hcolU : ∀ k : Fin n, ∃! i : Fin n, z i k = 1 :=
    fun k ↦ existsUnique_eq_one_of_isBinary_sum_eq_one (fun i ↦ hbin i k) (hcol k)
  choose f hf hfU using hrowU
  choose g hg hgU using hcolU
  let σ : Equiv.Perm (Fin n) :=
    ⟨f, g, fun i ↦ (hgU (f i) i (hf i)).symm, fun k ↦ (hfU (g k) k (hg k)).symm⟩
  refine ⟨σ, ?_, fun τ hτ ↦ ?_⟩
  · ext i k
    rw [permMatrix_apply]
    split_ifs with hik
    · rw [← hik]; exact hf i
    · exact (hbin i k).eq_zero_of_ne_one fun h1 ↦ hik (hfU i k h1).symm
  · ext1 i
    have h1 : (τ.permMatrix ℝ) i (σ i) = 1 := by rw [← hτ]; exact hf i
    rw [permMatrix_apply] at h1
    split_ifs at h1 with h
    · exact h
    · norm_num at h1

/-- The inverse permutation matrix `σ⁻¹.permMatrix ℝ` is an order assignment for `x` if and only
if `x ∘ σ` is monotone. -/
theorem isOrderAssignment_inv_permMatrix_iff {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    IsOrderAssignment x (σ⁻¹.permMatrix ℝ) ↔ Monotone (x ∘ σ) := by
  have hbin : ∀ i k, Optimization.IsBinary ((σ⁻¹.permMatrix ℝ) i k) := fun i k ↦ by
    rw [inv_permMatrix_apply]
    exact Optimization.isBinary_ite _
  have hcol : ∀ k, ∑ i : Fin n, (σ⁻¹.permMatrix ℝ) i k = 1 := fun k ↦ by
    simp only [inv_permMatrix_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hrow : ∀ i, ∑ k : Fin n, (σ⁻¹.permMatrix ℝ) i k = 1 := fun i ↦ by
    simp only [permMatrix_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [isOrderAssignment_iff]
  refine ⟨fun ⟨_, _, _, hstep⟩ ↦ (monotone_iff_step_le (x ∘ σ)).mpr fun k hk ↦ ?_,
    fun hmono ↦ ⟨hbin, hcol, hrow, fun k hk ↦ ?_⟩⟩
  · simpa only [sum_inv_permMatrix_mul, Function.comp_apply] using hstep k hk
  · simp only [sum_inv_permMatrix_mul]
    exact (monotone_iff_step_le (x ∘ σ)).mp hmono k hk

/-- Permutation-matrix characterization of `IsOrderAssignment`: `z` is a feasible order assignment
for `x` if and only if `z = σ⁻¹.permMatrix ℝ` for some permutation `σ` sorting `x` (`Monotone
(x ∘ σ)`). -/
theorem isOrderAssignment_iff_exists_perm {n : ℕ} (x : Fin n → ℝ)
    (z : Matrix (Fin n) (Fin n) ℝ) :
    IsOrderAssignment x z ↔
      ∃ σ : Equiv.Perm (Fin n), z = σ⁻¹.permMatrix ℝ ∧ Monotone (x ∘ σ) := by
  constructor
  · intro hz
    obtain ⟨τ, hτ, -⟩ :=
      existsUnique_permMatrix_of_isBinary_sum_eq_one hz.isBinary hz.sum_col hz.sum_row
    refine ⟨τ⁻¹, by simpa only [inv_inv] using hτ, ?_⟩
    rw [← isOrderAssignment_inv_permMatrix_iff, inv_inv, ← hτ]
    exact hz
  · rintro ⟨σ, rfl, hmono⟩
    exact (isOrderAssignment_inv_permMatrix_iff x σ).mpr hmono

/-- Every feasible order assignment `z` for `x` recovers the exact `k`-th order statistic
`TauCeti.orderStatistic k x` in column `k`. -/
theorem sum_mul_eq_orderStatistic_of_isOrderAssignment {n : ℕ} {x : Fin n → ℝ}
    {z : Matrix (Fin n) (Fin n) ℝ} (hz : IsOrderAssignment x z) (k : Fin n) :
    ∑ i : Fin n, z i k * x i = TauCeti.orderStatistic k x := by
  obtain ⟨σ, rfl, hmono⟩ := (isOrderAssignment_iff_exists_perm x z).mp hz
  rw [sum_inv_permMatrix_mul, TauCeti.orderStatistic_def]
  exact congrFun (Tuple.comp_sort_eq_comp_iff_monotone.mpr hmono) k

/-- Canonical order-assignment matrix induced by `Tuple.sort x`. -/
noncomputable def sortingAssignmentMatrix {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (Tuple.sort x)⁻¹.permMatrix ℝ

theorem sortingAssignmentMatrix_def {n : ℕ} (x : Fin n → ℝ) :
    sortingAssignmentMatrix x = (Tuple.sort x)⁻¹.permMatrix ℝ :=
  rfl

@[simp, grind =]
theorem sortingAssignmentMatrix_apply {n : ℕ} (x : Fin n → ℝ) (i k : Fin n) :
    sortingAssignmentMatrix x i k = if i = Tuple.sort x k then 1 else 0 := by
  rw [sortingAssignmentMatrix_def, inv_permMatrix_apply]

/-- The canonical sorting assignment matrix satisfies `IsOrderAssignment x`. -/
theorem isOrderAssignment_sortingMatrix {n : ℕ} (x : Fin n → ℝ) :
    IsOrderAssignment x (sortingAssignmentMatrix x) := by
  rw [sortingAssignmentMatrix_def, isOrderAssignment_inv_permMatrix_iff]
  exact Tuple.monotone_sort x

/-- The order-assignment feasible set `IsOrderAssignment x` is nonempty for every `x`. -/
theorem exists_isOrderAssignment {n : ℕ} (x : Fin n → ℝ) : ∃ z, IsOrderAssignment x z :=
  ⟨sortingAssignmentMatrix x, isOrderAssignment_sortingMatrix x⟩

/-- Order-assignment feasibility is invariant under simultaneous coordinate permutation of `x` and
left multiplication of `z` by `τ.permMatrix ℝ`. -/
theorem isOrderAssignment_comp_perm {n : ℕ} (x : Fin n → ℝ) (z : Matrix (Fin n) (Fin n) ℝ)
    (τ : Equiv.Perm (Fin n)) :
    IsOrderAssignment (x ∘ τ) (τ.permMatrix ℝ * z) ↔ IsOrderAssignment x z := by
  have hmul : τ.permMatrix ℝ * z = z.submatrix τ id := PEquiv.toMatrix_toPEquiv_mul τ z
  have hbin : (∀ i k : Fin n, Optimization.IsBinary (z (τ i) k)) ↔
      ∀ i k : Fin n, Optimization.IsBinary (z i k) :=
    ⟨fun h i k ↦ by simpa using h (τ⁻¹ i) k, fun h i k ↦ h (τ i) k⟩
  have hrow : (∀ i : Fin n, ∑ k : Fin n, z (τ i) k = 1) ↔
      ∀ i : Fin n, ∑ k : Fin n, z i k = 1 :=
    ⟨fun h i ↦ by simpa using h (τ⁻¹ i), fun h i ↦ h (τ i)⟩
  have hsum1 : ∀ k : Fin n, ∑ i : Fin n, z (τ i) k = ∑ i : Fin n, z i k :=
    fun k ↦ τ.sum_comp Finset.univ (fun i ↦ z i k) (by simp)
  have hsum2 : ∀ k : Fin n, ∑ i : Fin n, z (τ i) k * x (τ i) = ∑ i : Fin n, z i k * x i :=
    fun k ↦ τ.sum_comp Finset.univ (fun i ↦ z i k * x i) (by simp)
  rw [hmul, isOrderAssignment_iff, isOrderAssignment_iff]
  simp only [Matrix.submatrix_apply, id_eq, Function.comp_apply, hsum1, hsum2]
  exact and_congr hbin (and_congr Iff.rfl (and_congr hrow Iff.rfl))

end PermutationCharacterization

/-! ### 3. Assignment-Based Linear Ordered Measure Formulation (`\label{form:L_1}`) -/

section L1Formulation

/-- Objective function of the assignment-based integer linear programming formulation for `lMeasure`
(`\label{cons:L_1_0}`): `∑ i, ∑ k, lam k * z i k * x i`. -/
def l1Obj {n : ℕ} (x lam : Fin n → ℝ) (z : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ k : Fin n, lam k * z i k * x i

theorem l1Obj_def {n : ℕ} (x lam : Fin n → ℝ) (z : Matrix (Fin n) (Fin n) ℝ) :
    l1Obj x lam z = ∑ i : Fin n, ∑ k : Fin n, lam k * z i k * x i :=
  rfl

/-- Regroups `l1Obj x lam z` by column sums `∑ k, lam k * ∑ i, z i k * x i`. -/
theorem l1Obj_eq_sum_col {n : ℕ} (x lam : Fin n → ℝ) (z : Matrix (Fin n) (Fin n) ℝ) :
    l1Obj x lam z = ∑ k : Fin n, lam k * ∑ i : Fin n, z i k * x i := by
  rw [l1Obj_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]

/-- `l1Obj` is invariant under simultaneous coordinate permutation of `x` and left multiplication
of `z` by `τ.permMatrix ℝ`. -/
theorem l1Obj_comp_perm {n : ℕ} (x lam : Fin n → ℝ) (z : Matrix (Fin n) (Fin n) ℝ)
    (τ : Equiv.Perm (Fin n)) :
    l1Obj (x ∘ τ) lam (τ.permMatrix ℝ * z) = l1Obj x lam z := by
  rw [l1Obj_eq_sum_col, l1Obj_eq_sum_col, PEquiv.toMatrix_toPEquiv_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.submatrix_apply, id_eq, Function.comp_apply]
  rw [τ.sum_comp Finset.univ (fun i ↦ z i k * x i) (by simp)]

/-- Every feasible order assignment `z` satisfying `IsOrderAssignment x z` evaluates `l1Obj` to
`lMeasure x lam`. -/
theorem l1Obj_eq_lMeasure_of_isOrderAssignment {n : ℕ} {x lam : Fin n → ℝ}
    {z : Matrix (Fin n) (Fin n) ℝ} (hz : IsOrderAssignment x z) :
    l1Obj x lam z = lMeasure x lam := by
  rw [l1Obj_eq_sum_col, lMeasure_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sum_mul_eq_orderStatistic_of_isOrderAssignment hz k]

/-- Assignment-based integer linear programming characterization of `lMeasure x lam`
(`\label{form:L_1}`). -/
theorem isLeast_l1Obj {n : ℕ} (x lam : Fin n → ℝ) :
    IsLeast {r | ∃ z, IsOrderAssignment x z ∧ r = l1Obj x lam z} (lMeasure x lam) := by
  refine ⟨⟨sortingAssignmentMatrix x, isOrderAssignment_sortingMatrix x, ?_⟩, ?_⟩
  · exact (l1Obj_eq_lMeasure_of_isOrderAssignment (isOrderAssignment_sortingMatrix x)).symm
  · rintro r ⟨z, hz, rfl⟩
    exact (l1Obj_eq_lMeasure_of_isOrderAssignment hz).ge

end L1Formulation

/-! ### 4. Non-Vacuity Benchmark on `Fin 3` -/

section Benchmark

/-- Concrete `Fin 3` benchmark on `![3, 1, 4]`: exhibits the explicit `3 × 3` sorting assignment
matrix `z` with `IsOrderAssignment (![3, 1, 4]) z` and `l1Obj (![3, 1, 4]) ![2, -1, 5] z = 19`,
together with a negative witness showing the identity matrix is infeasible. -/
theorem isOrderAssignment_fin3_benchmark :
    let x : Fin 3 → ℝ := ![3, 1, 4]
    let z : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]
    IsOrderAssignment x z ∧ l1Obj x ![2, -1, 5] z = 19 ∧
      ¬ IsOrderAssignment x (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  intro x z
  refine ⟨?_, ?_, ?_⟩
  · rw [isOrderAssignment_iff]
    refine ⟨fun i k ↦ ?_, fun k ↦ ?_, fun i ↦ ?_, fun k hk ↦ ?_⟩
    · fin_cases i <;> fin_cases k <;> simp [z]
    · fin_cases k <;> simp [z, Fin.sum_univ_three]
    · fin_cases i <;> simp [z, Fin.sum_univ_three]
    · fin_cases k
      · simp only [Fin.sum_univ_three, z, x, Matrix.of_apply]
        norm_num
      · simp only [Fin.sum_univ_three, z, x, Matrix.of_apply]
        norm_num
      · dsimp at hk; omega
  · rw [l1Obj_def]
    simp only [Fin.sum_univ_three, z, x, Matrix.of_apply]
    norm_num
  · intro h
    have hstep := h.step_le 0 (by omega)
    simp only [Fin.sum_univ_three, Matrix.one_apply, x] at hstep
    norm_num at hstep

end Benchmark

end Papers.arxiv_2503_18097
