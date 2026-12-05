module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kovalyov,
   "Multidimensional moment problem and diagonal Schur algorithm",
   arXiv:2501.05853 (2025-01-10), https://arxiv.org/abs/2501.05853.
   Original paper copyright (c) 2025 Ivan Kovalyov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hankel Determinants, Normal Indices, Orthogonal Polynomials, and Regularity

This module develops the algebraic theory of univariate Hankel and shifted Hankel matrices,
normal indices (`\nu`-indices and `\mu`-indices), Sylvester-Kronecker interlacing, bordered
Hankel orthogonal polynomials, and regularity criteria for truncated and infinite Stieltjes
moment sequences in Lean with standard Lean axioms.

## Main declarations (inside `namespace Papers.«arxiv-2501.05853»`)

* `hankelMatrix`, `shiftedHankelMatrix`, `hankelDet`, `shiftedHankelDet`: Hankel and shifted
  Hankel matrices and determinants attached to a sequence `s : ℕ → R`.
* `IsNormalIndex`, `IsNuIndex`, `IsMuIndex`, `normalIndexSet`, `nuIndexSet`, `muIndexSet`,
  `normalIndicesUpTo`, `nuIndicesUpTo`, `muIndicesUpTo`: normal indices and their `\nu` and
  `\mu` subsets.
* `det_eq_of_lt_antidiag_zero`, `hankelDet_eq_of_forall_lt_eq_zero`, `firstNormalIndex_iff`,
  `isNuIndex_of_firstNormalIndex`: anti-triangular determinant formula and characterization of
  the first normal index.
* `shiftedHankelDet_pred_ne_zero_or_shiftedHankelDet_ne_zero`,
  `isNormalIndex_iff_isNuIndex_or_isMuIndex`,
  `shiftedHankelDet_ne_zero_iff_shiftedHankelDet_pred_ne_zero`, `interlacing_even`,
  `interlacing_odd`: Sylvester decomposition, consecutive normal index transition, and strict
  interlacing `0 < \nu_1 \le \mu_1 < \nu_2 \le \dots`.
* `hankelBorderedMatrix`, `hankelOrthoPoly`, `IsRegularEvenUpTo`, `IsRegularOddUpTo`,
  `IsRegularSeq`, `IsPosDefStieltjesSeq`, `isRegularEvenUpTo_tfae`, `isRegularSeq_tfae`,
  `isRegularOddUpTo_iff`, `erratum_def14_diracZero_counterexample`,
  `IsPosDefStieltjesSeq.isRegularSeq`: bordered Hankel orthogonal polynomials, regularity
  equivalences, and concrete Stieltjes moment witnesses.

## Source correspondence

* `\eqref{3p.2.4}`: `hankelMatrix`, `hankelDet`, `IsNormalIndex`, `normalIndexSet`,
  `normalIndicesUpTo`.
* `\eqref{eq:3pN=mu+nu}`--`\eqref{eq:3p.mu}`: `shiftedHankelMatrix`, `shiftedHankelDet`,
  `IsNuIndex`, `IsMuIndex`, `nuIndexSet`, `muIndexSet`, `nuIndicesUpTo`, `muIndicesUpTo`,
  `shiftedHankelDet_pred_ne_zero_or_shiftedHankelDet_ne_zero`,
  `isNormalIndex_iff_isNuIndex_or_isMuIndex`, `normalIndexSet_eq_nuIndexSet_union_muIndexSet`,
  `normalIndicesUpTo_eq_nuIndicesUpTo_union_muIndicesUpTo`.
* `\eqref{eq:3p.nu<mu}`: `det_eq_of_lt_antidiag_zero`, `hankelDet_eq_of_forall_lt_eq_zero`,
  `firstNormalIndex_iff`, `isNuIndex_of_firstNormalIndex`,
  `shiftedHankelDet_ne_zero_iff_shiftedHankelDet_pred_ne_zero`, `interlacing_even`,
  `interlacing_odd`.
* `\eqref{14.int.th_3}`: `hankelBorderedMatrix`, `hankelOrthoPoly`, `hankelOrthoPoly_monic`,
  `hankelOrthoPoly_natDegree`, `hankelOrthoPoly_orthog`, `hankelOrthoPoly_eval_zero`,
  `hankelOrthoPoly_eval_zero_ne_zero_iff`.
* `\label{def:3p.4.3}`: `IsRegularEvenUpTo`, `IsRegularOddUpTo`, `IsRegularSeq`,
  `IsPosDefStieltjesSeq`, `isRegularEvenUpTo_tfae`, `isRegularSeq_tfae`,
  `isRegularOddUpTo_iff`, `erratum_def14_diracZero_counterexample`,
  `IsPosDefStieltjesSeq.isRegularSeq`, `diracZeroAddOne_witness_upTo_two`,
  `isPosDefStieltjesSeq_two_pow_sq`.

## Formalization notes

In Definition 1.4 (`def:3p.4.3`), conditions (1) `P_{n_j}(0) \neq 0`, (2) `D_{n_j - 1}^+ \neq 0`,
(3) `D_{n_j}^+ \neq 0` for all `j \le N`, and (4) `\nu_j = \mu_j` are stated as unconditionally
equivalent for any finite truncated sequence. This full four-way equivalence holds in the even
truncated configuration (`IsMuIndex s M`, proved in `isRegularEvenUpTo_tfae`) and for sequences
with infinitely many normal indices (`isRegularSeq_tfae`). In the odd truncated configuration
(`IsNuIndex s M`), condition (2) is equivalent to `\nu_j = \mu_j` on `normalIndicesUpTo s (M - 1)`
(`isRegularOddUpTo_iff`), whereas at a terminal `\nu`-index where `D_M^+ = 0` (illustrated by the
Dirac mass at `0` at `M = 1` in `erratum_def14_diracZero_counterexample`), condition (2) holds
while conditions (1) and (3) do not.
-/

public section

namespace Papers.arxiv_2501_05853

open scoped Matrix Polynomial

/-! ### 1. Hankel and Shifted Hankel Matrices and Determinants -/

section MatrixDefs

variable {R : Type*}

/-- The `n × n` Hankel matrix `(s (i + j))_{0 ≤ i, j < n}` attached to `s : ℕ → R`. -/
def hankelMatrix (s : ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ s (i.1 + j.1)

theorem hankelMatrix_def (s : ℕ → R) (n : ℕ) :
    hankelMatrix s n = Matrix.of fun i j ↦ s (i.1 + j.1) := by rfl

@[simp, grind =]
theorem hankelMatrix_apply (s : ℕ → R) (n : ℕ) (i j : Fin n) :
    hankelMatrix s n i j = s (i.1 + j.1) := by rfl

/-- Every Hankel matrix equals its transpose. -/
@[simp]
theorem transpose_hankelMatrix (s : ℕ → R) (n : ℕ) :
    (hankelMatrix s n)ᵀ = hankelMatrix s n := by ext i j; simp [Nat.add_comm]

/-- Every Hankel matrix is symmetric. -/
theorem isSymm_hankelMatrix (s : ℕ → R) (n : ℕ) :
    (hankelMatrix s n).IsSymm := transpose_hankelMatrix s n

/-- The `n × n` shifted Hankel matrix `(s (i + j + 1))_{0 ≤ i, j < n}` attached to `s : ℕ → R`. -/
def shiftedHankelMatrix (s : ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ s (i.1 + j.1 + 1)

theorem shiftedHankelMatrix_def (s : ℕ → R) (n : ℕ) :
    shiftedHankelMatrix s n = Matrix.of fun i j ↦ s (i.1 + j.1 + 1) := by rfl

@[simp, grind =]
theorem shiftedHankelMatrix_apply (s : ℕ → R) (n : ℕ) (i j : Fin n) :
    shiftedHankelMatrix s n i j = s (i.1 + j.1 + 1) := by rfl

/-- The shifted Hankel matrix of `s` is the Hankel matrix of `k ↦ s (k + 1)`. -/
theorem shiftedHankelMatrix_eq_hankelMatrix_shift (s : ℕ → R) (n : ℕ) :
    shiftedHankelMatrix s n = hankelMatrix (fun k ↦ s (k + 1)) n := by rfl

/-- Every shifted Hankel matrix equals its transpose. -/
@[simp]
theorem transpose_shiftedHankelMatrix (s : ℕ → R) (n : ℕ) :
    (shiftedHankelMatrix s n)ᵀ = shiftedHankelMatrix s n := by ext i j; simp [Nat.add_comm]

/-- Every shifted Hankel matrix is symmetric. -/
theorem isSymm_shiftedHankelMatrix (s : ℕ → R) (n : ℕ) :
    (shiftedHankelMatrix s n).IsSymm := transpose_shiftedHankelMatrix s n

/-- For `1 ≤ n`, `hankelMatrix s n` depends only on `s k` for `k ≤ 2 * n - 2`. -/
theorem hankelMatrix_congr {s₁ s₂ : ℕ → R} {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ k ≤ 2 * n - 2, s₁ k = s₂ k) :
    hankelMatrix s₁ n = hankelMatrix s₂ n := by ext i j; exact h (i.1 + j.1) (by omega)

/-- For `1 ≤ n`, `shiftedHankelMatrix s n` depends only on `s k` for `k ≤ 2 * n - 1`. -/
theorem shiftedHankelMatrix_congr {s₁ s₂ : ℕ → R} {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ k ≤ 2 * n - 1, s₁ k = s₂ k) :
    shiftedHankelMatrix s₁ n = shiftedHankelMatrix s₂ n := by
  ext i j; exact h (i.1 + j.1 + 1) (by omega)

end MatrixDefs

section CommRing

variable {R : Type*} [CommRing R]

/-- The `n`-th Hankel determinant `D_n = \det(s_{i+j})_{i,j=0}^{n-1}`. -/
def hankelDet (s : ℕ → R) (n : ℕ) : R := (hankelMatrix s n).det

theorem hankelDet_def (s : ℕ → R) (n : ℕ) : hankelDet s n = (hankelMatrix s n).det := by rfl

/-- The `n`-th shifted Hankel determinant `D_n^+ = \det(s_{i+j+1})_{i,j=0}^{n-1}`. -/
def shiftedHankelDet (s : ℕ → R) (n : ℕ) : R := (shiftedHankelMatrix s n).det

theorem shiftedHankelDet_def (s : ℕ → R) (n : ℕ) :
    shiftedHankelDet s n = (shiftedHankelMatrix s n).det := by rfl

/-- The shifted Hankel determinant of `s` is the Hankel determinant of `k ↦ s (k + 1)`. -/
theorem shiftedHankelDet_eq_hankelDet_shift (s : ℕ → R) (n : ℕ) :
    shiftedHankelDet s n = hankelDet (fun k ↦ s (k + 1)) n := by rfl

@[simp] theorem hankelDet_zero (s : ℕ → R) : hankelDet s 0 = 1 := by
  rw [hankelDet_def]; exact Matrix.det_fin_zero
@[simp] theorem shiftedHankelDet_zero (s : ℕ → R) : shiftedHankelDet s 0 = 1 := by
  rw [shiftedHankelDet_def]; exact Matrix.det_fin_zero
@[simp] theorem hankelDet_one (s : ℕ → R) : hankelDet s 1 = s 0 := by simp [hankelDet_def]
@[simp] theorem shiftedHankelDet_one (s : ℕ → R) : shiftedHankelDet s 1 = s 1 := by
  simp [shiftedHankelDet_def]
@[simp] theorem hankelDet_two (s : ℕ → R) : hankelDet s 2 = s 0 * s 2 - s 1 ^ 2 := by
  rw [hankelDet_def, Matrix.det_fin_two]
  simp only [hankelMatrix_apply, Fin.val_zero, Fin.val_one]; ring
@[simp] theorem shiftedHankelDet_two (s : ℕ → R) : shiftedHankelDet s 2 = s 1 * s 3 - s 2 ^ 2 := by
  rw [shiftedHankelDet_def, Matrix.det_fin_two]
  simp only [shiftedHankelMatrix_apply, Fin.val_zero, Fin.val_one]; ring

/-- For `1 ≤ n`, `hankelDet s n` depends only on `s k` for `k ≤ 2 * n - 2`. -/
theorem hankelDet_congr {s₁ s₂ : ℕ → R} {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ k ≤ 2 * n - 2, s₁ k = s₂ k) :
    hankelDet s₁ n = hankelDet s₂ n := congrArg Matrix.det (hankelMatrix_congr hn h)

/-- For `1 ≤ n`, `shiftedHankelDet s n` depends only on `s k` for `k ≤ 2 * n - 1`. -/
theorem shiftedHankelDet_congr {s₁ s₂ : ℕ → R} {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ k ≤ 2 * n - 1, s₁ k = s₂ k) :
    shiftedHankelDet s₁ n = shiftedHankelDet s₂ n :=
  congrArg Matrix.det (shiftedHankelMatrix_congr hn h)

/-! ### 2. Normal Indices, `\nu`-Indices, and `\mu`-Indices -/

/-- A positive integer `n ≥ 1` is a normal index of `s` if `D_n = hankelDet s n ≠ 0`. -/
def IsNormalIndex (s : ℕ → R) (n : ℕ) : Prop := 1 ≤ n ∧ hankelDet s n ≠ 0
theorem isNormalIndex_def (s : ℕ → R) (n : ℕ) :
    IsNormalIndex s n = (1 ≤ n ∧ hankelDet s n ≠ 0) := by rfl
@[simp, grind =] theorem isNormalIndex_iff {s : ℕ → R} {n : ℕ} :
    IsNormalIndex s n ↔ 1 ≤ n ∧ hankelDet s n ≠ 0 := by rfl
theorem IsNormalIndex.one_le {s : ℕ → R} {n : ℕ} (h : IsNormalIndex s n) : 1 ≤ n := h.1
theorem IsNormalIndex.pos {s : ℕ → R} {n : ℕ} (h : IsNormalIndex s n) : 0 < n := h.1
theorem IsNormalIndex.hankelDet_ne_zero {s : ℕ → R} {n : ℕ} (h : IsNormalIndex s n) :
    hankelDet s n ≠ 0 := h.2

/-- A positive integer `n ≥ 1` is a `\nu`-index of `s` if `D_n ≠ 0` and `D_{n-1}^+ ≠ 0`. -/
def IsNuIndex (s : ℕ → R) (n : ℕ) : Prop :=
  1 ≤ n ∧ hankelDet s n ≠ 0 ∧ shiftedHankelDet s (n - 1) ≠ 0
theorem isNuIndex_def (s : ℕ → R) (n : ℕ) :
    IsNuIndex s n = (1 ≤ n ∧ hankelDet s n ≠ 0 ∧ shiftedHankelDet s (n - 1) ≠ 0) := by rfl
@[simp, grind =] theorem isNuIndex_iff {s : ℕ → R} {n : ℕ} :
    IsNuIndex s n ↔ 1 ≤ n ∧ hankelDet s n ≠ 0 ∧ shiftedHankelDet s (n - 1) ≠ 0 := by rfl
theorem IsNuIndex.isNormalIndex {s : ℕ → R} {n : ℕ} (h : IsNuIndex s n) : IsNormalIndex s n :=
  ⟨h.1, h.2.1⟩
theorem IsNuIndex.one_le {s : ℕ → R} {n : ℕ} (h : IsNuIndex s n) : 1 ≤ n := h.1
theorem IsNuIndex.hankelDet_ne_zero {s : ℕ → R} {n : ℕ} (h : IsNuIndex s n) :
    hankelDet s n ≠ 0 := h.2.1
theorem IsNuIndex.shiftedHankelDet_pred_ne_zero {s : ℕ → R} {n : ℕ} (h : IsNuIndex s n) :
    shiftedHankelDet s (n - 1) ≠ 0 := h.2.2

/-- A positive integer `n ≥ 1` is a `\mu`-index of `s` if `D_n ≠ 0` and `D_n^+ ≠ 0`. -/
def IsMuIndex (s : ℕ → R) (n : ℕ) : Prop :=
  1 ≤ n ∧ hankelDet s n ≠ 0 ∧ shiftedHankelDet s n ≠ 0
theorem isMuIndex_def (s : ℕ → R) (n : ℕ) :
    IsMuIndex s n = (1 ≤ n ∧ hankelDet s n ≠ 0 ∧ shiftedHankelDet s n ≠ 0) := by rfl
@[simp, grind =] theorem isMuIndex_iff {s : ℕ → R} {n : ℕ} :
    IsMuIndex s n ↔ 1 ≤ n ∧ hankelDet s n ≠ 0 ∧ shiftedHankelDet s n ≠ 0 := by rfl
theorem IsMuIndex.isNormalIndex {s : ℕ → R} {n : ℕ} (h : IsMuIndex s n) : IsNormalIndex s n :=
  ⟨h.1, h.2.1⟩
theorem IsMuIndex.one_le {s : ℕ → R} {n : ℕ} (h : IsMuIndex s n) : 1 ≤ n := h.1
theorem IsMuIndex.hankelDet_ne_zero {s : ℕ → R} {n : ℕ} (h : IsMuIndex s n) :
    hankelDet s n ≠ 0 := h.2.1
theorem IsMuIndex.shiftedHankelDet_ne_zero {s : ℕ → R} {n : ℕ} (h : IsMuIndex s n) :
    shiftedHankelDet s n ≠ 0 := h.2.2

/-- The set `\mathcal{N}(s) ⊆ ℕ` of all normal indices of `s`. -/
def normalIndexSet (s : ℕ → R) : Set ℕ := {n | IsNormalIndex s n}
theorem normalIndexSet_def (s : ℕ → R) : normalIndexSet s = {n | IsNormalIndex s n} := by rfl
@[simp, grind =] theorem mem_normalIndexSet_iff {s : ℕ → R} {n : ℕ} :
    n ∈ normalIndexSet s ↔ IsNormalIndex s n := by rfl

/-- The set of all `\nu`-indices of `s`. -/
def nuIndexSet (s : ℕ → R) : Set ℕ := {n | IsNuIndex s n}
theorem nuIndexSet_def (s : ℕ → R) : nuIndexSet s = {n | IsNuIndex s n} := by rfl
@[simp, grind =] theorem mem_nuIndexSet_iff {s : ℕ → R} {n : ℕ} :
    n ∈ nuIndexSet s ↔ IsNuIndex s n := by rfl

/-- The set of all `\mu`-indices of `s`. -/
def muIndexSet (s : ℕ → R) : Set ℕ := {n | IsMuIndex s n}
theorem muIndexSet_def (s : ℕ → R) : muIndexSet s = {n | IsMuIndex s n} := by rfl
@[simp, grind =] theorem mem_muIndexSet_iff {s : ℕ → R} {n : ℕ} :
    n ∈ muIndexSet s ↔ IsMuIndex s n := by rfl

/-- The finite set of normal indices of `s` in `{1, ..., M}`. -/
noncomputable def normalIndicesUpTo (s : ℕ → R) (M : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (IsNormalIndex s) (fun n ↦ Classical.propDecidable (IsNormalIndex s n))
    (Finset.Icc 1 M)

theorem normalIndicesUpTo_def (s : ℕ → R) (M : ℕ) :
    normalIndicesUpTo s M =
      @Finset.filter ℕ (IsNormalIndex s) (fun n ↦ Classical.propDecidable (IsNormalIndex s n))
        (Finset.Icc 1 M) := by rfl

@[simp, grind =]
theorem mem_normalIndicesUpTo_iff {s : ℕ → R} {M n : ℕ} :
    n ∈ normalIndicesUpTo s M ↔ IsNormalIndex s n ∧ n ≤ M := by
  rw [normalIndicesUpTo_def, @Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨_, hle⟩, hn⟩ ↦ ⟨hn, hle⟩, fun ⟨hn, hle⟩ ↦ ⟨⟨hn.1, hle⟩, hn⟩⟩

@[simp]
theorem normalIndicesUpTo_zero (s : ℕ → R) : normalIndicesUpTo s 0 = ∅ := by
  ext n; simp only [mem_normalIndicesUpTo_iff, isNormalIndex_iff, Finset.notMem_empty, iff_false]
  omega

/-- The finite set of `\nu`-indices of `s` in `{1, ..., M}`. -/
noncomputable def nuIndicesUpTo (s : ℕ → R) (M : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (IsNuIndex s) (fun n ↦ Classical.propDecidable (IsNuIndex s n))
    (Finset.Icc 1 M)

theorem nuIndicesUpTo_def (s : ℕ → R) (M : ℕ) :
    nuIndicesUpTo s M =
      @Finset.filter ℕ (IsNuIndex s) (fun n ↦ Classical.propDecidable (IsNuIndex s n))
        (Finset.Icc 1 M) := by rfl

@[simp, grind =]
theorem mem_nuIndicesUpTo_iff {s : ℕ → R} {M n : ℕ} :
    n ∈ nuIndicesUpTo s M ↔ IsNuIndex s n ∧ n ≤ M := by
  rw [nuIndicesUpTo_def, @Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨_, hle⟩, hn⟩ ↦ ⟨hn, hle⟩, fun ⟨hn, hle⟩ ↦ ⟨⟨hn.1, hle⟩, hn⟩⟩

@[simp]
theorem nuIndicesUpTo_zero (s : ℕ → R) : nuIndicesUpTo s 0 = ∅ := by
  ext n; simp only [mem_nuIndicesUpTo_iff, isNuIndex_iff, Finset.notMem_empty, iff_false]; omega

/-- The finite set of `\mu`-indices of `s` in `{1, ..., M}`. -/
noncomputable def muIndicesUpTo (s : ℕ → R) (M : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (IsMuIndex s) (fun n ↦ Classical.propDecidable (IsMuIndex s n))
    (Finset.Icc 1 M)

theorem muIndicesUpTo_def (s : ℕ → R) (M : ℕ) :
    muIndicesUpTo s M =
      @Finset.filter ℕ (IsMuIndex s) (fun n ↦ Classical.propDecidable (IsMuIndex s n))
        (Finset.Icc 1 M) := by rfl

@[simp, grind =]
theorem mem_muIndicesUpTo_iff {s : ℕ → R} {M n : ℕ} :
    n ∈ muIndicesUpTo s M ↔ IsMuIndex s n ∧ n ≤ M := by
  rw [muIndicesUpTo_def, @Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨_, hle⟩, hn⟩ ↦ ⟨hn, hle⟩, fun ⟨hn, hle⟩ ↦ ⟨⟨hn.1, hle⟩, hn⟩⟩

@[simp]
theorem muIndicesUpTo_zero (s : ℕ → R) : muIndicesUpTo s 0 = ∅ := by
  ext n; simp only [mem_muIndicesUpTo_iff, isMuIndex_iff, Finset.notMem_empty, iff_false]; omega

/-! ### 3. Anti-Triangular Hankel Lemma and First Normal Index -/

private lemma sign_revPerm (n : ℕ) :
    Equiv.Perm.sign (@Fin.revPerm n) = (-1 : ℤˣ) ^ (n * (n - 1) / 2) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Iio]
  have hinner : ∀ j : Fin n,
      (∏ i ∈ Finset.Iio j, (if Fin.revPerm i < Fin.revPerm j then (1 : ℤˣ) else -1)) =
        (-1 : ℤˣ) ^ (j : ℕ) := by
    intro j
    have hcond : ∀ i ∈ Finset.Iio j,
        (if Fin.revPerm i < Fin.revPerm j then (1 : ℤˣ) else -1) = -1 := by
      intro i hi
      rw [Finset.mem_Iio] at hi
      simp only [Fin.revPerm_apply, Fin.rev_lt_rev, not_lt_of_gt hi, ↓reduceIte]
    rw [Finset.prod_congr rfl hcond, Finset.prod_const, Fin.card_Iio]
  simp_rw [hinner, Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun k ↦ k),
    Finset.sum_range_id]

/-- An `n × n` matrix over a commutative ring that vanishes strictly above the main anti-diagonal
`i + j = n - 1` and equals `c` along `i + j = n - 1` has determinant
`(-1) ^ (n * (n - 1) / 2) * c ^ n`. -/
theorem det_eq_of_lt_antidiag_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) R} {c : R}
    (hlt : ∀ i j : Fin n, i.1 + j.1 < n - 1 → A i j = 0)
    (heq : ∀ i j : Fin n, i.1 + j.1 = n - 1 → A i j = c) :
    A.det = (-1) ^ (n * (n - 1) / 2) * c ^ n := by
  let B : Matrix (Fin n) (Fin n) R := A.submatrix id Fin.revPerm
  have hAB : B.submatrix id Fin.revPerm = A := by ext i j; simp [B]
  have hB_lower : B.IsLowerTriangular := fun i j hij ↦ by
    have hj := j.isLt; have hij_val : i.1 < j.1 := hij
    exact hlt i j.rev (by rw [Fin.val_rev]; omega)
  have hB_diag : ∀ i : Fin n, B i i = c := fun i ↦ by
    have hi := i.isLt
    exact heq i i.rev (by rw [Fin.val_rev]; omega)
  have hB_det : B.det = c ^ n := by
    rw [Matrix.det_of_isLowerTriangular B hB_lower]; simp [hB_diag]
  calc
    A.det = (B.submatrix id Fin.revPerm).det := by rw [hAB]
    _ = (Equiv.Perm.sign (@Fin.revPerm n) : ℤ) * B.det := Matrix.det_permute' Fin.revPerm B
    _ = (-1) ^ (n * (n - 1) / 2) * c ^ n := by rw [sign_revPerm, hB_det]; push_cast; rfl

/-- If `s j = 0` for all `j < n - 1`, then
`hankelDet s n = (-1) ^ (n * (n - 1) / 2) * s (n - 1) ^ n`. -/
theorem hankelDet_eq_of_forall_lt_eq_zero {s : ℕ → R} {n : ℕ}
    (h : ∀ j < n - 1, s j = 0) :
    hankelDet s n = (-1) ^ (n * (n - 1) / 2) * s (n - 1) ^ n := by
  rw [hankelDet_def]
  exact det_eq_of_lt_antidiag_zero (fun i j hij ↦ h (i.1 + j.1) hij) (fun _ _ hij ↦ congrArg s hij)

/-- The `(n + 1) × (n + 1)` bordered Hankel polynomial matrix whose top `n` rows are
`Polynomial.C (s (i + j))` and bottom row `n` is `Polynomial.X ^ j`. -/
noncomputable def hankelBorderedMatrix (s : ℕ → R) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R[X] :=
  Matrix.of fun i j ↦ if i.1 < n then Polynomial.C (s (i.1 + j.1)) else Polynomial.X ^ j.1

theorem hankelBorderedMatrix_def (s : ℕ → R) (n : ℕ) :
    hankelBorderedMatrix s n =
      Matrix.of fun i j ↦
        if i.1 < n then Polynomial.C (s (i.1 + j.1)) else Polynomial.X ^ j.1 := by rfl

theorem hankelBorderedMatrix_apply (s : ℕ → R) (n : ℕ) (i j : Fin (n + 1)) :
    hankelBorderedMatrix s n i j =
      if i.1 < n then Polynomial.C (s (i.1 + j.1)) else Polynomial.X ^ j.1 := by rfl

@[simp, grind =]
theorem hankelBorderedMatrix_castSucc (s : ℕ → R) (n : ℕ) (i : Fin n) (j : Fin (n + 1)) :
    hankelBorderedMatrix s n i.castSucc j = Polynomial.C (s (i.1 + j.1)) := by
  simp [hankelBorderedMatrix_def, i.isLt]

@[simp, grind =]
theorem hankelBorderedMatrix_last (s : ℕ → R) (n : ℕ) (j : Fin (n + 1)) :
    hankelBorderedMatrix s n (Fin.last n) j = Polynomial.X ^ j.1 := by
  simp [hankelBorderedMatrix_def]

end CommRing

section Field

variable {K : Type*} [Field K]

/-- Over a field, `n₁ ≥ 1` is the first normal index of `s` if and only if `s j = 0` for all
`j < n₁ - 1` and `s (n₁ - 1) ≠ 0`. -/
theorem firstNormalIndex_iff {s : ℕ → K} {n₁ : ℕ} (hn₁ : 1 ≤ n₁) :
    (hankelDet s n₁ ≠ 0 ∧ ∀ k, 1 ≤ k → k < n₁ → hankelDet s k = 0) ↔
      (∀ j < n₁ - 1, s j = 0) ∧ s (n₁ - 1) ≠ 0 := by
  constructor
  · rintro ⟨hDn₁, hmin⟩
    have hzero : ∀ j < n₁ - 1, s j = 0 := by
      intro j
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        intro hj
        have hk0 : hankelDet s (j + 1) = 0 := hmin (j + 1) (by omega) (by omega)
        rw [hankelDet_eq_of_forall_lt_eq_zero (fun i hi ↦ ih i (by omega) (by omega)),
          Nat.add_sub_cancel] at hk0
        rcases mul_eq_zero.mp hk0 with hsign | hpow
        · exact False.elim (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) hsign)
        · exact eq_zero_of_pow_eq_zero hpow
    refine ⟨hzero, fun hs0 ↦ hDn₁ ?_⟩
    rw [hankelDet_eq_of_forall_lt_eq_zero hzero, hs0, zero_pow (by omega), mul_zero]
  · rintro ⟨hzero, hsne⟩
    refine ⟨?_, fun k hk1 hklt ↦ ?_⟩
    · rw [hankelDet_eq_of_forall_lt_eq_zero hzero]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ hsne)
    · rw [hankelDet_eq_of_forall_lt_eq_zero (fun j hj ↦ hzero j (by omega)),
        hzero (k - 1) (by omega), zero_pow (by omega), mul_zero]

/-- The first normal index `n₁` of any sequence over a field is a `\nu`-index. -/
theorem isNuIndex_of_firstNormalIndex {s : ℕ → K} {n₁ : ℕ} (hn₁ : 1 ≤ n₁)
    (hD : hankelDet s n₁ ≠ 0) (hmin : ∀ k, 1 ≤ k → k < n₁ → hankelDet s k = 0) :
    IsNuIndex s n₁ := by
  refine ⟨hn₁, hD, ?_⟩
  obtain rfl | hn2 : n₁ = 1 ∨ 2 ≤ n₁ := by omega
  · simp
  · obtain ⟨hzero, hsne⟩ := (firstNormalIndex_iff hn₁).mp ⟨hD, hmin⟩
    rw [shiftedHankelDet_eq_hankelDet_shift,
      hankelDet_eq_of_forall_lt_eq_zero (fun j hj ↦ hzero (j + 1) (by omega)),
      show n₁ - 1 - 1 + 1 = n₁ - 1 by omega]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ hsne)

/-! ### 4. Sylvester-Kronecker Decomposition and Interlacing -/

/-- If `1 ≤ n` and `hankelDet s n ≠ 0` over a field, then at least one of
`shiftedHankelDet s (n - 1)` and `shiftedHankelDet s n` is nonzero. -/
theorem shiftedHankelDet_pred_ne_zero_or_shiftedHankelDet_ne_zero
    {s : ℕ → K} {n : ℕ} (hn : 1 ≤ n) (hD : hankelDet s n ≠ 0) :
    shiftedHankelDet s (n - 1) ≠ 0 ∨ shiftedHankelDet s n ≠ 0 := by
  obtain rfl | ⟨m, rfl⟩ : n = 1 ∨ ∃ m, n = m + 2 := by
    rcases le_iff_eq_or_lt.mp hn with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨n - 2, by omega⟩
  · simp
  · by_contra! hboth
    rcases hboth with ⟨h1, h2⟩
    rw [show m + 2 - 1 = m + 1 by omega] at h1
    rw [shiftedHankelDet_def] at h1 h2
    rw [hankelDet_def] at hD
    obtain ⟨u, hu_ne, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h1
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h2
    let H := hankelMatrix s (m + 2)
    let u' : Fin (m + 2) → K := Fin.cons 0 u
    have hu'_ne : u' ≠ 0 := fun h0 ↦ hu_ne (funext fun k ↦ by simpa [u'] using congr_fun h0 k.succ)
    have hHu'_cast : ∀ r : Fin (m + 1), (H *ᵥ u') r.castSucc = 0 := by
      intro r
      have hr := congr_fun hu0 r
      simp only [Matrix.mulVec, dotProduct, shiftedHankelMatrix_apply, Pi.zero_apply] at hr
      simp only [H, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_succ]
      simp only [u', Fin.cons_zero, mul_zero, zero_add, Fin.cons_succ, hankelMatrix_apply,
        Fin.val_castSucc, Fin.val_succ]
      have hidx : ∀ x : Fin (m + 1), r.1 + (x.1 + 1) = r.1 + x.1 + 1 := fun _ ↦ by omega
      simp_rw [hidx]; exact hr
    have hHu'_last : (H *ᵥ u') (Fin.last (m + 1)) ≠ 0 := fun hlast ↦
      hu'_ne (Matrix.eq_zero_of_mulVec_eq_zero hD (funext (Fin.lastCases hlast hHu'_cast)))
    have hHv_succ : ∀ i : Fin (m + 1), (H *ᵥ v) i.succ = 0 := by
      intro i
      have hi := congr_fun hv0 i.castSucc
      simp only [H, Matrix.mulVec, dotProduct, hankelMatrix_apply, Fin.val_succ]
      have hidx : ∀ j : Fin (m + 2), i.1 + 1 + j.1 = i.1 + j.1 + 1 := fun _ ↦ by omega
      simp_rw [hidx]
      simpa only [Matrix.mulVec, dotProduct, shiftedHankelMatrix_apply, Fin.val_castSucc,
        Pi.zero_apply] using hi
    have hdot1 : u' ⬝ᵥ (H *ᵥ v) = 0 := by
      simp only [dotProduct]; rw [Fin.sum_univ_succ]; simp [u', hHv_succ]
    have hdot2 : u' ⬝ᵥ (H *ᵥ v) = (H *ᵥ u') (Fin.last (m + 1)) * v (Fin.last (m + 1)) := by
      calc
        u' ⬝ᵥ (H *ᵥ v) = (u' ᵥ* H) ⬝ᵥ v := Matrix.dotProduct_mulVec u' H v
        _ = (Hᵀ *ᵥ u') ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
        _ = (H *ᵥ u') ⬝ᵥ v := by rw [transpose_hankelMatrix]
        _ = (H *ᵥ u') (Fin.last (m + 1)) * v (Fin.last (m + 1)) := by
          simp only [dotProduct]; rw [Fin.sum_univ_castSucc]; simp [hHu'_cast]
    have hv_last : v (Fin.last (m + 1)) = 0 :=
      (mul_eq_zero.mp (hdot2.symm.trans hdot1)).resolve_left hHu'_last
    let v' : Fin (m + 2) → K := Fin.cons 0 (fun j : Fin (m + 1) ↦ v j.castSucc)
    have hHv' : H *ᵥ v' = 0 := by
      ext i
      have hi := congr_fun hv0 i
      simp only [Matrix.mulVec, dotProduct, shiftedHankelMatrix_apply, Pi.zero_apply] at hi
      rw [Fin.sum_univ_castSucc, hv_last, mul_zero, add_zero] at hi
      simp only [H, Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [Fin.sum_univ_succ]
      simp only [v', Fin.cons_zero, mul_zero, zero_add, Fin.cons_succ, hankelMatrix_apply,
        Fin.val_succ]
      have hidx : ∀ x : Fin (m + 1), i.1 + (x.1 + 1) = i.1 + (x.castSucc).1 + 1 :=
        fun _ ↦ by simp [Nat.add_assoc]
      simp_rw [hidx]; exact hi
    have hv'0 : v' = 0 := Matrix.eq_zero_of_mulVec_eq_zero hD hHv'
    exact hv_ne (funext (Fin.lastCases hv_last fun k ↦ by simpa [v'] using congr_fun hv'0 k.succ))

/-- Over a field, `n` is a normal index of `s` if and only if it is a `\nu`-index or a
`\mu`-index. -/
theorem isNormalIndex_iff_isNuIndex_or_isMuIndex {s : ℕ → K} {n : ℕ} :
    IsNormalIndex s n ↔ IsNuIndex s n ∨ IsMuIndex s n := by
  refine ⟨fun ⟨hn, hD⟩ ↦ ?_, fun h ↦ h.elim IsNuIndex.isNormalIndex IsMuIndex.isNormalIndex⟩
  rcases shiftedHankelDet_pred_ne_zero_or_shiftedHankelDet_ne_zero hn hD with hnu | hmu
  · exact Or.inl ⟨hn, hD, hnu⟩
  · exact Or.inr ⟨hn, hD, hmu⟩

/-- The normal index set `\mathcal{N}(s)` decomposes as `nuIndexSet s ∪ muIndexSet s`. -/
theorem normalIndexSet_eq_nuIndexSet_union_muIndexSet (s : ℕ → K) :
    normalIndexSet s = nuIndexSet s ∪ muIndexSet s := by
  ext n
  simp only [Set.mem_union, mem_normalIndexSet_iff, mem_nuIndexSet_iff, mem_muIndexSet_iff,
    isNormalIndex_iff_isNuIndex_or_isMuIndex]

/-- Truncated normal indices up to `M` decompose as `nuIndicesUpTo s M ∪ muIndicesUpTo s M`. -/
theorem normalIndicesUpTo_eq_nuIndicesUpTo_union_muIndicesUpTo (s : ℕ → K) (M : ℕ) :
    normalIndicesUpTo s M = nuIndicesUpTo s M ∪ muIndicesUpTo s M := by
  ext n
  simp only [mem_normalIndicesUpTo_iff, Finset.mem_union, mem_nuIndicesUpTo_iff,
    mem_muIndicesUpTo_iff, isNormalIndex_iff_isNuIndex_or_isMuIndex]
  tauto

private noncomputable def elimMatrix {a : ℕ} (c : Fin a → K) (t : ℕ) :
    Matrix (Fin (a + t)) (Fin (a + t)) K :=
  Matrix.of fun row col ↦
    if col.1 < a then if row = col then 1 else 0
    else (if row = col then 1 else 0) - ∑ j : Fin a, if row.1 = col.1 - a + j.1 then c j else 0

private lemma det_elimMatrix {a : ℕ} (c : Fin a → K) (t : ℕ) : (elimMatrix c t).det = 1 := by
  have hupper : (elimMatrix c t).IsUpperTriangular := by
    intro row col hlt
    have hne : row ≠ col := ne_of_gt hlt
    have hlt_val : col.1 < row.1 := hlt
    simp only [elimMatrix, Matrix.of_apply, hne, ↓reduceIte]
    split_ifs with hcol
    · rfl
    · rw [Finset.sum_eq_zero fun j _ ↦ by have := j.isLt; exact ite_eq_right (by omega), sub_zero]
  rw [Matrix.det_of_isUpperTriangular hupper]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp only [elimMatrix, Matrix.of_apply, ↓reduceIte]
  split_ifs with hi
  · rfl
  · rw [Finset.sum_eq_zero fun j _ ↦ by have := j.isLt; exact ite_eq_right (by omega), sub_zero]

private lemma shiftedHankelOffset_det_eq_of_residual_zero {s : ℕ → K} {a t δ : ℕ} (ht : 1 ≤ t)
    (c : Fin a → K)
    (hres0 : ∀ m < a + t - 1 + δ, (s (m + a) - ∑ j : Fin a, c j * s (m + j.1)) = 0) :
    (Matrix.of fun i j : Fin (a + t) ↦ s (i.1 + j.1 + δ)).det =
      (Matrix.of fun i j : Fin a ↦ s (i.1 + j.1 + δ)).det *
        ((-1) ^ (t * (t - 1) / 2) *
          (s (a + t - 1 + δ + a) - ∑ j : Fin a, c j * s (a + t - 1 + δ + j.1)) ^ t) := by
  let r : ℕ → K := fun m ↦ s (m + a) - ∑ j : Fin a, c j * s (m + j.1)
  let M : Matrix (Fin (a + t)) (Fin (a + t)) K := Matrix.of fun i j ↦ s (i.1 + j.1 + δ)
  let U := elimMatrix c t
  have hMU_left : ∀ (row : Fin (a + t)) (j : Fin a),
      (M * U) row (Fin.castAdd t j) = s (row.1 + j.1 + δ) := by
    intro row j; rw [Matrix.mul_apply]
    have hcol : ∀ k : Fin (a + t),
        U k (Fin.castAdd t j) = if k = Fin.castAdd t j then 1 else 0 :=
      fun k ↦ by simp [U, elimMatrix, j.isLt]
    simp [hcol, M]
  have hMU_right : ∀ (row : Fin (a + t)) (q : Fin t),
      (M * U) row (Fin.natAdd a q) = r (row.1 + q.1 + δ) := by
    intro row q; rw [Matrix.mul_apply]
    have hnotlt : ¬ (Fin.natAdd a q).1 < a := by simp
    have hsub : (Fin.natAdd a q).1 - a = q.1 := by simp
    have hcol : ∀ k : Fin (a + t),
        M row k * U k (Fin.natAdd a q) =
          (if k = Fin.natAdd a q then M row k else 0) -
            ∑ j : Fin a, if k.1 = q.1 + j.1 then c j * M row k else 0 := by
      intro k
      simp only [U, elimMatrix, Matrix.of_apply, hnotlt, ↓reduceIte, hsub, mul_sub, Finset.mul_sum]
      congr 1
      · split_ifs <;> ring
      · refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
    simp_rw [hcol]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
      Finset.sum_comm]
    have hinner : ∀ j : Fin a,
        (∑ x : Fin (a + t), if x.1 = q.1 + j.1 then c j * M row x else 0) =
          c j * s (row.1 + q.1 + δ + j.1) := by
      intro j
      have hq := q.isLt; have hj := j.isLt
      let idx : Fin (a + t) := ⟨q.1 + j.1, by omega⟩
      have hiff : ∀ x : Fin (a + t), (x.1 = q.1 + j.1) ↔ x = idx :=
        fun x ↦ ⟨fun hx ↦ Fin.ext hx, fun hx ↦ congrArg Fin.val hx⟩
      simp_rw [hiff]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ idx)]
      simp only [M, Matrix.of_apply, idx]; congr 2; omega
    simp_rw [hinner]
    simp only [M, Matrix.of_apply, Fin.val_natAdd, r]; congr 2; omega
  have hdetM : M.det = (M * U).det := by rw [Matrix.det_mul, det_elimMatrix, mul_one]
  let A₁₁ : Matrix (Fin a) (Fin a) K := Matrix.of fun i j ↦ s (i.1 + j.1 + δ)
  let A₂₁ : Matrix (Fin t) (Fin a) K := Matrix.of fun p j ↦ s ((a + p.1) + j.1 + δ)
  let A₂₂ : Matrix (Fin t) (Fin t) K := Matrix.of fun p q ↦ r (a + p.1 + q.1 + δ)
  have hblocks : (M * U).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks A₁₁ 0 A₂₁ A₂₂ := by
    ext x y
    rcases x with i | p <;> rcases y with j | q
    · simpa [A₁₁, finSumFinEquiv_apply_left] using hMU_left (Fin.castAdd t i) j
    · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      rw [hMU_right]; have := i.isLt; have := q.isLt; exact hres0 (i.1 + q.1 + δ) (by omega)
    · simpa [A₂₁, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] using
        hMU_left (Fin.natAdd a p) j
    · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₂₂,
        A₂₂, Matrix.of_apply]
      rw [hMU_right]; simp only [Fin.val_natAdd]
  have hdetA₂₂ : A₂₂.det = (-1) ^ (t * (t - 1) / 2) * r (a + t - 1 + δ) ^ t :=
    det_eq_of_lt_antidiag_zero (fun p q hpq ↦ hres0 (a + p.1 + q.1 + δ) (by omega))
      (fun p q hpq ↦ by simp only [A₂₂, Matrix.of_apply]; congr 1; omega)
  rw [hdetM, ← Matrix.det_submatrix_equiv_self finSumFinEquiv (M * U), hblocks,
    Matrix.det_fromBlocks_zero₁₂, hdetA₂₂]

/-- **Consecutive normal index transition**: if `a < b` are consecutive normal indices (with
`hankelDet s a ≠ 0`, `hankelDet s b ≠ 0`, and `hankelDet s k = 0` for `a < k < b`), then
`shiftedHankelDet s a ≠ 0 ↔ shiftedHankelDet s (b - 1) ≠ 0`. -/
theorem shiftedHankelDet_ne_zero_iff_shiftedHankelDet_pred_ne_zero
    {s : ℕ → K} {a b : ℕ} (hab : a < b) (ha : hankelDet s a ≠ 0) (hb : hankelDet s b ≠ 0)
    (hmid : ∀ k, a < k → k < b → hankelDet s k = 0) :
    shiftedHankelDet s a ≠ 0 ↔ shiftedHankelDet s (b - 1) ≠ 0 := by
  obtain rfl | hge : b = a + 1 ∨ a + 2 ≤ b := by omega
  · simp
  · let d := b - a
    have hd : 2 ≤ d := by omega
    have hba : b = a + d := by omega
    have ha_mat : (hankelMatrix s a).det ≠ 0 := by rwa [← hankelDet_def]
    let c : Fin a → K := (hankelMatrix s a)⁻¹ *ᵥ fun i : Fin a ↦ s (i.1 + a)
    have hc_mul : hankelMatrix s a *ᵥ c = fun i : Fin a ↦ s (i.1 + a) := by
      dsimp only [c]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ ha_mat), Matrix.one_mulVec]
    let r : ℕ → K := fun m ↦ s (m + a) - ∑ j : Fin a, c j * s (m + j.1)
    have hr_lt_a : ∀ m < a, r m = 0 := by
      intro m hm
      have hi := congr_fun hc_mul ⟨m, hm⟩
      simp only [Matrix.mulVec, dotProduct, hankelMatrix_apply] at hi
      dsimp only [r]
      rw [Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, hi, sub_self]
    have hr_lt_b : ∀ m < a + d - 1, r m = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm
        by_cases hma : m < a
        · exact hr_lt_a m hma
        · let t := m - a + 1
          have ht1 : 1 ≤ t := by omega
          have hk0 : hankelDet s (a + t) = 0 := hmid (a + t) (by omega) (by omega)
          have hdet := shiftedHankelOffset_det_eq_of_residual_zero (s := s) (a := a) (t := t)
            (δ := 0) ht1 c (fun u hu ↦ ih u (by omega) (by omega))
          simp only [Nat.add_zero] at hdet
          rw [← hankelMatrix_def s (a + t), ← hankelDet_def, ← hankelMatrix_def s a,
            ← hankelDet_def] at hdet
          change hankelDet s (a + t) =
            hankelDet s a * ((-1) ^ (t * (t - 1) / 2) * r (a + t - 1) ^ t) at hdet
          rw [hk0, show a + t - 1 = m by omega] at hdet
          rcases mul_eq_zero.mp hdet.symm with ha0 | hrhs
          · exact False.elim (ha ha0)
          · rcases mul_eq_zero.mp hrhs with hsign | hpow
            · exact False.elim (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) hsign)
            · exact eq_zero_of_pow_eq_zero hpow
    have hdet_b := shiftedHankelOffset_det_eq_of_residual_zero (s := s) (a := a) (t := d)
      (δ := 0) (by omega) c (by simpa using hr_lt_b)
    simp only [Nat.add_zero] at hdet_b
    rw [← hankelMatrix_def s (a + d), ← hankelDet_def, ← hankelMatrix_def s a,
      ← hankelDet_def] at hdet_b
    change hankelDet s (a + d) =
      hankelDet s a * ((-1) ^ (d * (d - 1) / 2) * r (a + d - 1) ^ d) at hdet_b
    rw [← hba] at hdet_b
    have hrb_ne : r (b - 1) ≠ 0 := fun hr0 ↦
      hb (by rw [hr0, zero_pow (by omega), mul_zero, mul_zero] at hdet_b; exact hdet_b)
    have hdet_shift := shiftedHankelOffset_det_eq_of_residual_zero (s := s) (a := a) (t := d - 1)
      (δ := 1) (by omega) c (fun u hu ↦ hr_lt_b u (by omega))
    rw [← shiftedHankelMatrix_def s (a + (d - 1)), ← shiftedHankelDet_def,
      ← shiftedHankelMatrix_def s a, ← shiftedHankelDet_def] at hdet_shift
    change shiftedHankelDet s (a + (d - 1)) =
      shiftedHankelDet s a *
        ((-1) ^ ((d - 1) * (d - 1 - 1) / 2) * r (a + (d - 1) - 1 + 1) ^ (d - 1)) at hdet_shift
    rw [show a + (d - 1) = b - 1 by omega, show b - 1 - 1 + 1 = b - 1 by omega] at hdet_shift
    have hfac_ne : (-1 : K) ^ ((d - 1) * (d - 1 - 1) / 2) * r (b - 1) ^ (d - 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ hrb_ne)
    rw [hdet_shift]
    exact ⟨fun hsa ↦ mul_ne_zero hsa hfac_ne, fun hprod hsa0 ↦ hprod (by rw [hsa0, zero_mul])⟩

private lemma orderEmbOfFin_insert_gt {S : Finset ℕ} {M k : ℕ}
    (hgt : ∀ x ∈ S, x < M) (hk : S.card = k) (hins : (insert M S).card = k + 1) :
    (∀ j : Fin k, (insert M S).orderEmbOfFin hins j.castSucc = S.orderEmbOfFin hk j) ∧
      (insert M S).orderEmbOfFin hins (Fin.last k) = M := by
  let f : Fin (k + 1) → ℕ := Fin.snoc (S.orderEmbOfFin hk) M
  have hf_mem : ∀ x : Fin (k + 1), f x ∈ insert M S :=
    Fin.lastCases (by simp [f]) fun j ↦ by
      simp only [f, Fin.snoc_castSucc]
      exact Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem S hk j)
  have hf_mono : StrictMono f := by
    intro x y hxy; revert x
    refine Fin.lastCases ?_ ?_ y
    · exact Fin.lastCases (fun hlt ↦ False.elim (lt_irrefl _ hlt)) fun i _ ↦ by
        simp only [f, Fin.snoc_castSucc, Fin.snoc_last]
        exact hgt _ (Finset.orderEmbOfFin_mem S hk i)
    · intro j
      exact Fin.lastCases (fun hlt ↦ False.elim (not_lt_of_ge (Fin.le_last j.castSucc) hlt))
        fun i hlt ↦ by
          simp only [f, Fin.snoc_castSucc]
          exact (S.orderEmbOfFin hk).strictMono (Fin.castSucc_lt_castSucc_iff.mp hlt)
  have heq : f = (insert M S).orderEmbOfFin hins :=
    Finset.orderEmbOfFin_unique hins hf_mem hf_mono
  exact ⟨fun j ↦ by simpa [f] using (congr_fun heq j.castSucc).symm,
    by simpa [f] using (congr_fun heq (Fin.last k)).symm⟩

private lemma orderEmb_eq_congr {T S : Finset ℕ} {cT cS : ℕ}
    (hTS : T = S) (hcT : T.card = cT) (hcS : S.card = cS) (j : Fin cT) (hj : j.1 < cS) :
    T.orderEmbOfFin hcT j = S.orderEmbOfFin hcS ⟨j.1, hj⟩ := by
  subst hTS; subst hcT; subst hcS; rfl

private lemma orderEmb_eq_insert_lt {T S : Finset ℕ} {M cT cS : ℕ}
    (hT : T = insert M S) (hgt : ∀ x ∈ S, x < M)
    (hcT : T.card = cT) (hcS : S.card = cS) (j : Fin cT) (hj : j.1 < cS) :
    T.orderEmbOfFin hcT j = S.orderEmbOfFin hcS ⟨j.1, hj⟩ := by
  subst hT; subst hcT; subst hcS
  have hc : (insert M S).card = S.card + 1 :=
    Finset.card_insert_of_notMem fun hm ↦ lt_irrefl M (hgt M hm)
  rw [orderEmb_eq_congr rfl rfl hc j (by omega)]
  exact (orderEmbOfFin_insert_gt hgt rfl hc).1 ⟨j.1, hj⟩

private lemma orderEmb_eq_insert_self {T S : Finset ℕ} {M cT : ℕ}
    (hT : T = insert M S) (hgt : ∀ x ∈ S, x < M)
    (hcT : T.card = cT) (j : Fin cT) (hj : j.1 = S.card) :
    T.orderEmbOfFin hcT j = M := by
  subst hT; subst hcT
  have hc : (insert M S).card = S.card + 1 :=
    Finset.card_insert_of_notMem fun hm ↦ lt_irrefl M (hgt M hm)
  have hj_lt : j.1 < S.card + 1 := by omega
  rw [orderEmb_eq_congr rfl rfl hc j hj_lt]
  have hfin : (⟨j.1, hj_lt⟩ : Fin (S.card + 1)) = Fin.last S.card := Fin.ext hj
  rw [hfin]
  exact (orderEmbOfFin_insert_gt hgt rfl hc).2

private lemma indicesUpTo_eq_of_forall_gt_not_normal {s : ℕ → K} {a b : ℕ} (hab : a ≤ b)
    (hnone : ∀ k, a < k → k ≤ b → ¬ IsNormalIndex s k) :
    normalIndicesUpTo s b = normalIndicesUpTo s a ∧
      nuIndicesUpTo s b = nuIndicesUpTo s a ∧
      muIndicesUpTo s b = muIndicesUpTo s a := by
  refine ⟨?_, ?_, ?_⟩ <;> ext n
  · simp only [mem_normalIndicesUpTo_iff]
    exact ⟨fun ⟨hn, hnb⟩ ↦ ⟨hn, le_of_not_gt fun hgt ↦ hnone n hgt hnb hn⟩,
      fun ⟨hn, hna⟩ ↦ ⟨hn, hna.trans hab⟩⟩
  · simp only [mem_nuIndicesUpTo_iff]
    exact ⟨fun ⟨hn, hnb⟩ ↦ ⟨hn, le_of_not_gt fun hgt ↦ hnone n hgt hnb hn.isNormalIndex⟩,
      fun ⟨hn, hna⟩ ↦ ⟨hn, hna.trans hab⟩⟩
  · simp only [mem_muIndicesUpTo_iff]
    exact ⟨fun ⟨hn, hnb⟩ ↦ ⟨hn, le_of_not_gt fun hgt ↦ hnone n hgt hnb hn.isNormalIndex⟩,
      fun ⟨hn, hna⟩ ↦ ⟨hn, hna.trans hab⟩⟩

private lemma prevNormalIndex_or_first {s : ℕ → K} {M : ℕ} (hM : IsNormalIndex s M) :
    ((∀ k, 1 ≤ k → k < M → hankelDet s k = 0) ∧
      normalIndicesUpTo s (M - 1) = ∅ ∧
      nuIndicesUpTo s (M - 1) = ∅ ∧
      muIndicesUpTo s (M - 1) = ∅) ∨
    ∃ a < M, IsNormalIndex s a ∧
      (shiftedHankelDet s a ≠ 0 ↔ shiftedHankelDet s (M - 1) ≠ 0) ∧
      normalIndicesUpTo s (M - 1) = normalIndicesUpTo s a ∧
      nuIndicesUpTo s (M - 1) = nuIndicesUpTo s a ∧
      muIndicesUpTo s (M - 1) = muIndicesUpTo s a := by
  have hM1 := hM.one_le
  by_cases hprev : (normalIndicesUpTo s (M - 1)).Nonempty
  · right
    let a := (normalIndicesUpTo s (M - 1)).max' hprev
    obtain ⟨ha_norm, ha_le⟩ := mem_normalIndicesUpTo_iff.mp (Finset.max'_mem _ hprev)
    have ha_lt : a < M := by omega
    have hnone : ∀ k, a < k → k ≤ M - 1 → ¬ IsNormalIndex s k := fun k hka hkle hkn ↦
      not_le_of_gt hka (Finset.le_max' _ k (mem_normalIndicesUpTo_iff.mpr ⟨hkn, hkle⟩))
    have hmid : ∀ k, a < k → k < M → hankelDet s k = 0 := fun k hka hkM ↦ by
      by_contra hk0; exact hnone k hka (by omega) ⟨by omega, hk0⟩
    exact ⟨a, ha_lt, ha_norm,
      shiftedHankelDet_ne_zero_iff_shiftedHankelDet_pred_ne_zero ha_lt ha_norm.hankelDet_ne_zero
        hM.hankelDet_ne_zero hmid,
      indicesUpTo_eq_of_forall_gt_not_normal ha_le hnone⟩
  · left
    rw [Finset.not_nonempty_iff_eq_empty] at hprev
    have hmin : ∀ k, 1 ≤ k → k < M → hankelDet s k = 0 := fun k hk1 hkM ↦ by
      by_contra hk0
      have hk_mem : k ∈ normalIndicesUpTo s (M - 1) :=
        mem_normalIndicesUpTo_iff.mpr ⟨⟨hk1, hk0⟩, by omega⟩
      rw [hprev] at hk_mem; exact Finset.notMem_empty k hk_mem
    have hnone0 : ∀ k, 0 < k → k ≤ M - 1 → ¬ IsNormalIndex s k :=
      fun k hk1 _ hkn ↦ hkn.hankelDet_ne_zero (hmin k hk1 (by omega))
    obtain ⟨_, hnu0, hmu0⟩ := indicesUpTo_eq_of_forall_gt_not_normal (Nat.zero_le (M - 1)) hnone0
    simp only [nuIndicesUpTo_zero, muIndicesUpTo_zero] at hnu0 hmu0
    exact ⟨hmin, hprev, hnu0, hmu0⟩

private lemma nuIndicesUpTo_step {s : ℕ → K} {M : ℕ} (h1 : 1 ≤ M) :
    (IsNuIndex s M → nuIndicesUpTo s M = insert M (nuIndicesUpTo s (M - 1))) ∧
      (¬ IsNuIndex s M → nuIndicesUpTo s M = nuIndicesUpTo s (M - 1)) := by
  constructor <;> intro hM <;> ext n <;> simp only [mem_nuIndicesUpTo_iff, Finset.mem_insert]
  · exact ⟨fun ⟨hn, hle⟩ ↦ (eq_or_lt_of_le hle).elim Or.inl fun _ ↦ Or.inr ⟨hn, by omega⟩,
      fun h ↦ h.elim (fun hEq ↦ hEq.symm ▸ ⟨hM, le_rfl⟩) fun ⟨hn, _⟩ ↦ ⟨hn, by omega⟩⟩
  · exact ⟨fun ⟨hn, hle⟩ ↦ ⟨hn, (eq_or_lt_of_le hle).elim (fun hEq ↦ False.elim (hM (hEq ▸ hn)))
      fun _ ↦ by omega⟩, fun ⟨hn, _⟩ ↦ ⟨hn, by omega⟩⟩

private lemma muIndicesUpTo_step {s : ℕ → K} {M : ℕ} (h1 : 1 ≤ M) :
    (IsMuIndex s M → muIndicesUpTo s M = insert M (muIndicesUpTo s (M - 1))) ∧
      (¬ IsMuIndex s M → muIndicesUpTo s M = muIndicesUpTo s (M - 1)) := by
  constructor <;> intro hM <;> ext n <;> simp only [mem_muIndicesUpTo_iff, Finset.mem_insert]
  · exact ⟨fun ⟨hn, hle⟩ ↦ (eq_or_lt_of_le hle).elim Or.inl fun _ ↦ Or.inr ⟨hn, by omega⟩,
      fun h ↦ h.elim (fun hEq ↦ hEq.symm ▸ ⟨hM, le_rfl⟩) fun ⟨hn, _⟩ ↦ ⟨hn, by omega⟩⟩
  · exact ⟨fun ⟨hn, hle⟩ ↦ ⟨hn, (eq_or_lt_of_le hle).elim (fun hEq ↦ False.elim (hM (hEq ▸ hn)))
      fun _ ↦ by omega⟩, fun ⟨hn, _⟩ ↦ ⟨hn, by omega⟩⟩

private def EvenInterlacingAt (s : ℕ → K) (M : ℕ) : Prop :=
  IsMuIndex s M →
    let N := (nuIndicesUpTo s M).card
    ∃ (hN : 1 ≤ N) (hcard : (muIndicesUpTo s M).card = N),
      let ν := (nuIndicesUpTo s M).orderEmbOfFin rfl
      let μ := (muIndicesUpTo s M).orderEmbOfFin hcard
      0 < ν ⟨0, hN⟩ ∧
        (∀ j : Fin N, ν j ≤ μ j) ∧
        (∀ j : Fin (N - 1),
          μ (j.castSucc.cast (Nat.sub_add_cancel hN)) <
            ν (j.succ.cast (Nat.sub_add_cancel hN)))

private def OddInterlacingAt (s : ℕ → K) (M : ℕ) : Prop :=
  IsNuIndex s M →
    let N := (nuIndicesUpTo s M).card
    normalIndicesUpTo s M = nuIndicesUpTo s M ∪ muIndicesUpTo s (M - 1) ∧
      ∃ (hN : 1 ≤ N) (hcard : (muIndicesUpTo s (M - 1)).card = N - 1),
        let ν := (nuIndicesUpTo s M).orderEmbOfFin rfl
        let μ := (muIndicesUpTo s (M - 1)).orderEmbOfFin hcard
        ν ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ = M ∧
          0 < ν ⟨0, hN⟩ ∧
          (∀ j : Fin (N - 1),
            ν (j.castSucc.cast (Nat.sub_add_cancel hN)) ≤ μ j ∧
              μ j < ν (j.succ.cast (Nat.sub_add_cancel hN)))

private lemma orderEmbOfFin_nuIndicesUpTo_zero_pos {s : ℕ → K} {M N : ℕ}
    (hcard : (nuIndicesUpTo s M).card = N) (hN : 1 ≤ N) :
    0 < (nuIndicesUpTo s M).orderEmbOfFin hcard ⟨0, hN⟩ :=
  (mem_nuIndicesUpTo_iff.mp (Finset.orderEmbOfFin_mem _ hcard ⟨0, hN⟩)).1.one_le

private lemma orderEmbOfFin_nuIndicesUpTo_last_eq {s : ℕ → K} {M N : ℕ} (hM : IsNuIndex s M)
    (hcard : (nuIndicesUpTo s M).card = N) (hN : 1 ≤ N) :
    (nuIndicesUpTo s M).orderEmbOfFin hcard ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ = M := by
  rw [Finset.orderEmbOfFin_last hcard hN]
  exact le_antisymm (Finset.max'_le _ _ _ fun _ hx ↦ (mem_nuIndicesUpTo_iff.mp hx).2)
    (Finset.le_max' _ M (mem_nuIndicesUpTo_iff.mpr ⟨hM, le_rfl⟩))

private lemma normalIndicesUpTo_eq_of_isNuIndex_aux {s : ℕ → K} {M : ℕ} (hM : IsNuIndex s M) :
    normalIndicesUpTo s M = nuIndicesUpTo s M ∪ muIndicesUpTo s (M - 1) := by
  have h1 := hM.one_le
  ext n
  simp only [mem_normalIndicesUpTo_iff, Finset.mem_union, mem_nuIndicesUpTo_iff,
    mem_muIndicesUpTo_iff]
  refine ⟨fun ⟨hn, hle⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨hn, hle⟩ ↦ ⟨hn.isNormalIndex, hle⟩)
    fun ⟨hn, _⟩ ↦ ⟨hn.isNormalIndex, by omega⟩⟩
  obtain rfl | hlt := eq_or_lt_of_le hle
  · exact Or.inl ⟨hM, le_rfl⟩
  · exact (isNormalIndex_iff_isNuIndex_or_isMuIndex.mp hn).imp (fun hnu ↦ ⟨hnu, hle⟩)
      fun hmu ↦ ⟨hmu, by omega⟩

private lemma even_and_odd_interlacing_at (s : ℕ → K) (M : ℕ) :
    EvenInterlacingAt s M ∧ OddInterlacingAt s M := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    constructor
    · intro hM
      rcases prevNormalIndex_or_first hM.isNormalIndex with
        ⟨hmin, _, hnu0, hmu0⟩ | ⟨a, ha_lt, ha_norm, htrans, _, hnu_prev, hmu_prev⟩
      · have hM_nu : IsNuIndex s M :=
          isNuIndex_of_firstNormalIndex hM.one_le hM.hankelDet_ne_zero hmin
        have hnu_s : nuIndicesUpTo s M = {M} := by
          rw [(nuIndicesUpTo_step hM.one_le).1 hM_nu, hnu0]; rfl
        have hmu_s : muIndicesUpTo s M = {M} := by
          rw [(muIndicesUpTo_step hM.one_le).1 hM, hmu0]; rfl
        have hcard1 : (nuIndicesUpTo s M).card = 1 := by rw [hnu_s, Finset.card_singleton]
        have hN : 1 ≤ (nuIndicesUpTo s M).card := by omega
        have hcard_mu : (muIndicesUpTo s M).card = (nuIndicesUpTo s M).card := by rw [hnu_s, hmu_s]
        refine ⟨hN, hcard_mu, orderEmbOfFin_nuIndicesUpTo_zero_pos rfl hN, fun j ↦ ?_,
          fun j ↦ False.elim (by have := j.isLt; omega)⟩
        rw [orderEmb_eq_congr (hnu_s.trans hmu_s.symm) rfl hcard_mu j j.isLt]
      · by_cases hM_nu : IsNuIndex s M
        · have ha_mu : IsMuIndex s a :=
            ⟨ha_norm.one_le, ha_norm.hankelDet_ne_zero,
              htrans.mpr hM_nu.shiftedHankelDet_pred_ne_zero⟩
          obtain ⟨hNa, hcard_a, _, hle_a, hlt_a⟩ := (ih a ha_lt).1 ha_mu
          let Na := (nuIndicesUpTo s a).card
          have hnu_gt : ∀ x ∈ nuIndicesUpTo s a, x < M :=
            fun x hx ↦ (mem_nuIndicesUpTo_iff.mp hx).2.trans_lt ha_lt
          have hmu_gt : ∀ x ∈ muIndicesUpTo s a, x < M :=
            fun x hx ↦ (mem_muIndicesUpTo_iff.mp hx).2.trans_lt ha_lt
          have hnu_eq : nuIndicesUpTo s M = insert M (nuIndicesUpTo s a) := by
            rw [(nuIndicesUpTo_step hM.one_le).1 hM_nu, hnu_prev]
          have hmu_eq : muIndicesUpTo s M = insert M (muIndicesUpTo s a) := by
            rw [(muIndicesUpTo_step hM.one_le).1 hM, hmu_prev]
          have hcard_nu_M : (nuIndicesUpTo s M).card = Na + 1 := by
            rw [hnu_eq, Finset.card_insert_of_notMem fun hm ↦ lt_irrefl M (hnu_gt M hm)]
          have hcard_mu_M : (muIndicesUpTo s M).card = (nuIndicesUpTo s M).card := by
            rw [hmu_eq, Finset.card_insert_of_notMem fun hm ↦ lt_irrefl M (hmu_gt M hm),
              hcard_a, hcard_nu_M]
          have hN : 1 ≤ (nuIndicesUpTo s M).card := by omega
          refine ⟨hN, hcard_mu_M, orderEmbOfFin_nuIndicesUpTo_zero_pos rfl hN,
            fun j ↦ ?_, fun j ↦ ?_⟩
          · obtain hj_a | hj_eq : j.1 < Na ∨ j.1 = Na := by have := j.isLt; omega
            · rw [orderEmb_eq_insert_lt hnu_eq hnu_gt rfl rfl j hj_a,
                orderEmb_eq_insert_lt hmu_eq hmu_gt hcard_mu_M hcard_a j hj_a]
              exact hle_a ⟨j.1, hj_a⟩
            · rw [orderEmb_eq_insert_self hnu_eq hnu_gt rfl j hj_eq,
                orderEmb_eq_insert_self hmu_eq hmu_gt hcard_mu_M j (by rw [hcard_a]; exact hj_eq)]
          · have hj_lt : j.1 < Na := by have := j.isLt; omega
            let j_cs := j.castSucc.cast (Nat.sub_add_cancel hN)
            let j_su := j.succ.cast (Nat.sub_add_cancel hN)
            have hj_cs_lt : j_cs.1 < Na := by simp [j_cs, hj_lt]
            rw [orderEmb_eq_insert_lt hmu_eq hmu_gt hcard_mu_M hcard_a j_cs hj_cs_lt]
            obtain hj_next | hj_last : j.1 + 1 < Na ∨ j.1 + 1 = Na := by omega
            · have hj_su_lt : j_su.1 < Na := by simp [j_su, hj_next]
              rw [orderEmb_eq_insert_lt hnu_eq hnu_gt rfl rfl j_su hj_su_lt]
              let i : Fin (Na - 1) := ⟨j.1, by omega⟩
              have h1 : (⟨j_cs.1, hj_cs_lt⟩ : Fin Na) =
                  i.castSucc.cast (Nat.sub_add_cancel hNa) := Fin.ext (by simp [j_cs, i])
              have h2 : (⟨j_su.1, hj_su_lt⟩ : Fin Na) =
                  i.succ.cast (Nat.sub_add_cancel hNa) := Fin.ext (by simp [j_su, i])
              rw [h1, h2]
              exact hlt_a i
            · rw [orderEmb_eq_insert_self hnu_eq hnu_gt rfl j_su (by simp [j_su, hj_last]; rfl)]
              exact hmu_gt _ (Finset.orderEmbOfFin_mem _ hcard_a _)
        · have ha_not_mu : ¬ IsMuIndex s a := fun hamu ↦
            hM_nu ⟨hM.one_le, hM.hankelDet_ne_zero, htrans.mp hamu.shiftedHankelDet_ne_zero⟩
          have ha_nu : IsNuIndex s a :=
            (isNormalIndex_iff_isNuIndex_or_isMuIndex.mp ha_norm).resolve_right ha_not_mu
          obtain ⟨_, hNa, hcard_a, _, _, hlt_a⟩ := (ih a ha_lt).2 ha_nu
          let Na := (nuIndicesUpTo s a).card
          have hnu_eq : nuIndicesUpTo s M = nuIndicesUpTo s a := by
            rw [(nuIndicesUpTo_step hM.one_le).2 hM_nu, hnu_prev]
          have hmu_eq : muIndicesUpTo s M = insert M (muIndicesUpTo s (a - 1)) := by
            rw [(muIndicesUpTo_step hM.one_le).1 hM, hmu_prev,
              (muIndicesUpTo_step ha_norm.one_le).2 ha_not_mu]
          have hmu_gt : ∀ x ∈ muIndicesUpTo s (a - 1), x < M :=
            fun x hx ↦ (mem_muIndicesUpTo_iff.mp hx).2.trans_lt (by omega)
          have hcard_nu_M : (nuIndicesUpTo s M).card = Na := congrArg Finset.card hnu_eq
          have hN : 1 ≤ (nuIndicesUpTo s M).card := hcard_nu_M.symm ▸ hNa
          have hcard_mu_M : (muIndicesUpTo s M).card = (nuIndicesUpTo s M).card := by
            rw [hmu_eq, Finset.card_insert_of_notMem fun hm ↦ lt_irrefl M (hmu_gt M hm),
              hcard_a, hcard_nu_M]; omega
          refine ⟨hN, hcard_mu_M, orderEmbOfFin_nuIndicesUpTo_zero_pos rfl hN,
            fun j ↦ ?_, fun j ↦ ?_⟩
          · obtain hj_lt | hj_eq : j.1 < Na - 1 ∨ j.1 = Na - 1 := by have := j.isLt; omega
            · have hj_na : j.1 < Na := by omega
              rw [orderEmb_eq_congr hnu_eq rfl rfl j hj_na,
                orderEmb_eq_insert_lt hmu_eq hmu_gt hcard_mu_M hcard_a j hj_lt]
              have hcast : (⟨j.1, hj_na⟩ : Fin Na) =
                  (⟨j.1, hj_lt⟩ : Fin (Na - 1)).castSucc.cast (Nat.sub_add_cancel hNa) :=
                Fin.ext (by simp)
              rw [hcast]
              exact (hlt_a ⟨j.1, hj_lt⟩).1
            · rw [orderEmb_eq_insert_self hmu_eq hmu_gt hcard_mu_M j (by rw [hcard_a]; exact hj_eq)]
              exact (mem_nuIndicesUpTo_iff.mp (Finset.orderEmbOfFin_mem _ rfl j)).2
          · have hj_lt : j.1 < Na - 1 := by have := j.isLt; omega
            let j_cs := j.castSucc.cast (Nat.sub_add_cancel hN)
            let j_su := j.succ.cast (Nat.sub_add_cancel hN)
            have hj_cs_lt : j_cs.1 < Na - 1 := by simp [j_cs, hj_lt]
            have hj_su_lt : j_su.1 < Na := by simp [j_su]; omega
            rw [orderEmb_eq_insert_lt hmu_eq hmu_gt hcard_mu_M hcard_a j_cs hj_cs_lt,
              orderEmb_eq_congr hnu_eq rfl rfl j_su hj_su_lt]
            let i : Fin (Na - 1) := ⟨j.1, hj_lt⟩
            have h1 : (⟨j_cs.1, hj_cs_lt⟩ : Fin (Na - 1)) = i := Fin.ext (by simp [j_cs, i])
            have h2 : (⟨j_su.1, hj_su_lt⟩ : Fin Na) =
                i.succ.cast (Nat.sub_add_cancel hNa) := Fin.ext (by simp [j_su, i])
            rw [h1, h2]
            exact (hlt_a i).2
    · intro hM
      refine ⟨normalIndicesUpTo_eq_of_isNuIndex_aux hM, ?_⟩
      rcases prevNormalIndex_or_first hM.isNormalIndex with
        ⟨_, _, hnu0, hmu0⟩ | ⟨a, ha_lt, ha_norm, htrans, _, hnu_prev, hmu_prev⟩
      · have hnu_s : nuIndicesUpTo s M = {M} := by
          rw [(nuIndicesUpTo_step hM.one_le).1 hM, hnu0]; rfl
        have hcard1 : (nuIndicesUpTo s M).card = 1 := by rw [hnu_s, Finset.card_singleton]
        have hN : 1 ≤ (nuIndicesUpTo s M).card := by omega
        have hcard_mu : (muIndicesUpTo s (M - 1)).card = (nuIndicesUpTo s M).card - 1 := by
          rw [hmu0, hcard1]; rfl
        exact ⟨hN, hcard_mu, orderEmbOfFin_nuIndicesUpTo_last_eq hM rfl hN,
          orderEmbOfFin_nuIndicesUpTo_zero_pos rfl hN,
          fun j ↦ False.elim (by have := j.isLt; omega)⟩
      · have ha_mu : IsMuIndex s a :=
          ⟨ha_norm.one_le, ha_norm.hankelDet_ne_zero,
            htrans.mpr hM.shiftedHankelDet_pred_ne_zero⟩
        obtain ⟨hNa, hcard_a, _, hle_a, hlt_a⟩ := (ih a ha_lt).1 ha_mu
        let Na := (nuIndicesUpTo s a).card
        have hnu_gt : ∀ x ∈ nuIndicesUpTo s a, x < M :=
          fun x hx ↦ (mem_nuIndicesUpTo_iff.mp hx).2.trans_lt ha_lt
        have hnu_eq : nuIndicesUpTo s M = insert M (nuIndicesUpTo s a) := by
          rw [(nuIndicesUpTo_step hM.one_le).1 hM, hnu_prev]
        have hcard_nu_M : (nuIndicesUpTo s M).card = Na + 1 := by
          rw [hnu_eq, Finset.card_insert_of_notMem fun hm ↦ lt_irrefl M (hnu_gt M hm)]
        have hN : 1 ≤ (nuIndicesUpTo s M).card := by omega
        have hcard_mu : (muIndicesUpTo s (M - 1)).card = (nuIndicesUpTo s M).card - 1 := by
          rw [hmu_prev, hcard_a, hcard_nu_M]; omega
        refine ⟨hN, hcard_mu, orderEmbOfFin_nuIndicesUpTo_last_eq hM rfl hN,
          orderEmbOfFin_nuIndicesUpTo_zero_pos rfl hN, fun j ↦ ?_⟩
        have hj_lt : j.1 < Na := by have := j.isLt; omega
        let j_cs := j.castSucc.cast (Nat.sub_add_cancel hN)
        let j_su := j.succ.cast (Nat.sub_add_cancel hN)
        have hj_cs_lt : j_cs.1 < Na := by simp [j_cs, hj_lt]
        rw [orderEmb_eq_congr hmu_prev hcard_mu hcard_a j hj_lt,
          orderEmb_eq_insert_lt hnu_eq hnu_gt rfl rfl j_cs hj_cs_lt]
        have hcs_eq : (⟨j_cs.1, hj_cs_lt⟩ : Fin Na) = ⟨j.1, hj_lt⟩ := Fin.ext (by simp [j_cs])
        rw [hcs_eq]
        refine ⟨hle_a ⟨j.1, hj_lt⟩, ?_⟩
        obtain hj_next | hj_last : j.1 + 1 < Na ∨ j.1 + 1 = Na := by omega
        · have hj_su_lt : j_su.1 < Na := by simp [j_su, hj_next]
          rw [orderEmb_eq_insert_lt hnu_eq hnu_gt rfl rfl j_su hj_su_lt]
          let i : Fin (Na - 1) := ⟨j.1, by omega⟩
          have h1 : (⟨j.1, hj_lt⟩ : Fin Na) =
              i.castSucc.cast (Nat.sub_add_cancel hNa) := Fin.ext (by simp [i])
          have h2 : (⟨j_su.1, hj_su_lt⟩ : Fin Na) =
              i.succ.cast (Nat.sub_add_cancel hNa) := Fin.ext (by simp [j_su, i])
          rw [h1, h2]
          exact hlt_a i
        · rw [orderEmb_eq_insert_self hnu_eq hnu_gt rfl j_su (by simp [j_su, hj_last]; rfl)]
          exact (mem_muIndicesUpTo_iff.mp (Finset.orderEmbOfFin_mem _ hcard_a _)).2.trans_lt ha_lt

/-- **Even strict interlacing**: if `IsMuIndex s M`, then `N := (nuIndicesUpTo s M).card` satisfies
`1 ≤ N`, `(muIndicesUpTo s M).card = N`, and the increasing enumerations `\nu` and `\mu` satisfy
`0 < \nu_0`, `\nu_j ≤ \mu_j` for all `j`, and `\mu_j < \nu_{j+1}` for all `j < N - 1`. -/
theorem interlacing_even {s : ℕ → K} {M : ℕ} (hM : IsMuIndex s M) :
    let N := (nuIndicesUpTo s M).card
    ∃ (hN : 1 ≤ N) (hcard : (muIndicesUpTo s M).card = N),
      let ν := (nuIndicesUpTo s M).orderEmbOfFin rfl
      let μ := (muIndicesUpTo s M).orderEmbOfFin hcard
      0 < ν ⟨0, hN⟩ ∧
        (∀ j : Fin N, ν j ≤ μ j) ∧
        (∀ j : Fin (N - 1),
          μ (j.castSucc.cast (Nat.sub_add_cancel hN)) <
            ν (j.succ.cast (Nat.sub_add_cancel hN))) :=
  (even_and_odd_interlacing_at s M).1 hM

/-- **Odd strict interlacing**: if `IsNuIndex s M`, then `N := (nuIndicesUpTo s M).card` satisfies
`1 ≤ N`, `(muIndicesUpTo s (M - 1)).card = N - 1`,
`normalIndicesUpTo s M = nuIndicesUpTo s M ∪ muIndicesUpTo s (M - 1)`, `\nu_{N-1} = M`, `0 < \nu_0`,
and `\nu_j ≤ \mu_j < \nu_{j+1}` for all `j < N - 1`. -/
theorem interlacing_odd {s : ℕ → K} {M : ℕ} (hM : IsNuIndex s M) :
    let N := (nuIndicesUpTo s M).card
    normalIndicesUpTo s M = nuIndicesUpTo s M ∪ muIndicesUpTo s (M - 1) ∧
      ∃ (hN : 1 ≤ N) (hcard : (muIndicesUpTo s (M - 1)).card = N - 1),
        let ν := (nuIndicesUpTo s M).orderEmbOfFin rfl
        let μ := (muIndicesUpTo s (M - 1)).orderEmbOfFin hcard
        ν ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ = M ∧
          0 < ν ⟨0, hN⟩ ∧
          (∀ j : Fin (N - 1),
            ν (j.castSucc.cast (Nat.sub_add_cancel hN)) ≤ μ j ∧
              μ j < ν (j.succ.cast (Nat.sub_add_cancel hN))) :=
  (even_and_odd_interlacing_at s M).2 hM

/-! ### 5. Bordered Hankel Orthogonal Polynomial and Regularity -/

/-- The normalized bordered Hankel orthogonal polynomial
`P_n(z) = D_n^{-1} \det(hankelBorderedMatrix s n)` over a field `K`. -/
noncomputable def hankelOrthoPoly (s : ℕ → K) (n : ℕ) : K[X] :=
  Polynomial.C (hankelDet s n)⁻¹ * (hankelBorderedMatrix s n).det

theorem hankelOrthoPoly_def (s : ℕ → K) (n : ℕ) :
    hankelOrthoPoly s n = Polynomial.C (hankelDet s n)⁻¹ * (hankelBorderedMatrix s n).det := by rfl

private lemma det_hankelBorderedMatrix_eq_sum_monomial (s : ℕ → K) (n : ℕ) :
    (hankelBorderedMatrix s n).det =
      ∑ j : Fin (n + 1),
        Polynomial.monomial j.1
          ((-1 : K) ^ (n + j.1) *
            (Matrix.of fun r c : Fin n ↦ s (r.1 + (j.succAbove c).1)).det) := by
  rw [Matrix.det_succ_row (hankelBorderedMatrix s n) (Fin.last n)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.val_last, hankelBorderedMatrix_last, Fin.succAbove_last]
  let Mj : Matrix (Fin n) (Fin n) K := Matrix.of fun r c ↦ s (r.1 + (j.succAbove c).1)
  have hsub : (hankelBorderedMatrix s n).submatrix Fin.castSucc j.succAbove =
      (Polynomial.C : K →+* K[X]).mapMatrix Mj := by ext r c; simp [Mj]
  rw [hsub, ← RingHom.map_det, show (-1 : K[X]) ^ (n + j.1) = Polynomial.C ((-1 : K) ^ (n + j.1))
    by simp, mul_right_comm, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]

private lemma coeff_det_hankelBorderedMatrix_of_gt {s : ℕ → K} {n k : ℕ} (hk : n < k) :
    (hankelBorderedMatrix s n).det.coeff k = 0 := by
  rw [det_hankelBorderedMatrix_eq_sum_monomial, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj := j.isLt
  rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right (by omega)]

private lemma coeff_det_hankelBorderedMatrix_fin (s : ℕ → K) (n : ℕ) (j : Fin (n + 1)) :
    (hankelBorderedMatrix s n).det.coeff j.1 =
      (-1 : K) ^ (n + j.1) *
        (Matrix.of fun r c : Fin n ↦ s (r.1 + (j.succAbove c).1)).det := by
  rw [det_hankelBorderedMatrix_eq_sum_monomial, Polynomial.finsetSum_coeff]
  have hiff : ∀ x : Fin (n + 1), (x.1 = j.1) ↔ x = j :=
    fun x ↦ ⟨fun hx ↦ Fin.ext hx, fun hx ↦ congrArg Fin.val hx⟩
  simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply, hiff]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j)]

private lemma coeff_hankelOrthoPoly_self {s : ℕ → K} {n : ℕ} (hD : hankelDet s n ≠ 0) :
    (hankelOrthoPoly s n).coeff n = 1 := by
  rw [hankelOrthoPoly_def, Polynomial.coeff_C_mul]
  have hlast := coeff_det_hankelBorderedMatrix_fin s n (Fin.last n)
  simp only [Fin.val_last, Fin.succAbove_last, Fin.val_castSucc] at hlast
  rw [← hankelMatrix_def, ← hankelDet_def,
    show (-1 : K) ^ (n + n) = 1 by rw [← two_mul, pow_mul]; norm_num, one_mul] at hlast
  rw [hlast, inv_mul_cancel₀ hD]

/-- When `hankelDet s n ≠ 0`, `hankelOrthoPoly s n` has exact `natDegree` equal to `n`. -/
theorem hankelOrthoPoly_natDegree {s : ℕ → K} {n : ℕ} (hD : hankelDet s n ≠ 0) :
    (hankelOrthoPoly s n).natDegree = n := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_
    (by rw [coeff_hankelOrthoPoly_self hD]; exact one_ne_zero)
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [hankelOrthoPoly_def, Polynomial.coeff_C_mul, coeff_det_hankelBorderedMatrix_of_gt hk,
    mul_zero]

/-- When `hankelDet s n ≠ 0`, `hankelOrthoPoly s n` is monic. -/
theorem hankelOrthoPoly_monic {s : ℕ → K} {n : ℕ} (hD : hankelDet s n ≠ 0) :
    (hankelOrthoPoly s n).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hankelOrthoPoly_natDegree hD,
    coeff_hankelOrthoPoly_self hD]

/-- Moment orthogonality of `hankelOrthoPoly s n`: for every `i < n`,
`∑ j ∈ Finset.range (n + 1), (hankelOrthoPoly s n).coeff j * s (i + j) = 0`. -/
theorem hankelOrthoPoly_orthog (s : ℕ → K) (n : ℕ) {i : ℕ} (hi : i < n) :
    ∑ j ∈ Finset.range (n + 1), (hankelOrthoPoly s n).coeff j * s (i + j) = 0 := by
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun r c ↦ if r = Fin.last n then s (i + c.1) else s (r.1 + c.1)
  let i₀ : Fin n := ⟨i, hi⟩
  have hA_det0 : A.det = 0 :=
    Matrix.det_zero_of_row_eq (Fin.castSucc_ne_last i₀).symm (funext fun c ↦ by simp [A, i₀])
  have hA_exp : A.det =
      ∑ j : Fin (n + 1), (hankelBorderedMatrix s n).det.coeff j.1 * s (i + j.1) := by
    rw [Matrix.det_succ_row A (Fin.last n)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.val_last, coeff_det_hankelBorderedMatrix_fin, Fin.succAbove_last]
    have hlast_row : A (Fin.last n) j = s (i + j.1) := by simp [A]
    have hsub : A.submatrix Fin.castSucc j.succAbove =
        Matrix.of fun r c : Fin n ↦ s (r.1 + (j.succAbove c).1) := by
      ext r c; simp [A]
    rw [hlast_row, hsub]; ring
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hankelOrthoPoly_def, Polynomial.coeff_C_mul, mul_assoc, ← Finset.mul_sum, ← hA_exp,
    hA_det0, mul_zero]

/-- Constant-term evaluation of `hankelOrthoPoly s n`:
`(hankelOrthoPoly s n).eval 0 = (-1) ^ n * shiftedHankelDet s n / hankelDet s n`. -/
theorem hankelOrthoPoly_eval_zero (s : ℕ → K) (n : ℕ) :
    (hankelOrthoPoly s n).eval 0 = (-1) ^ n * shiftedHankelDet s n / hankelDet s n := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, hankelOrthoPoly_def, Polynomial.coeff_C_mul]
  have hzero := coeff_det_hankelBorderedMatrix_fin s n 0
  simp only [Fin.val_zero, Nat.add_zero, Fin.succAbove_zero, Fin.val_succ] at hzero
  have hmat : (Matrix.of fun r c : Fin n ↦ s (r.1 + (c.1 + 1))) = shiftedHankelMatrix s n := by
    ext r c; simp [Nat.add_assoc]
  rw [hmat, ← shiftedHankelDet_def] at hzero
  rw [hzero, div_eq_mul_inv, mul_comm]

/-- When `hankelDet s n ≠ 0`, `(hankelOrthoPoly s n).eval 0 ≠ 0 ↔ shiftedHankelDet s n ≠ 0`. -/
theorem hankelOrthoPoly_eval_zero_ne_zero_iff {s : ℕ → K} {n : ℕ} (hD : hankelDet s n ≠ 0) :
    (hankelOrthoPoly s n).eval 0 ≠ 0 ↔ shiftedHankelDet s n ≠ 0 := by
  rw [hankelOrthoPoly_eval_zero, div_ne_zero_iff, and_iff_left hD, mul_ne_zero_iff,
    and_iff_right (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero))]

/-- Even truncated regularity up to `M`: every normal index `n ≤ M` satisfies
`shiftedHankelDet s n ≠ 0`. -/
def IsRegularEvenUpTo (s : ℕ → K) (M : ℕ) : Prop :=
  ∀ n ∈ normalIndicesUpTo s M, shiftedHankelDet s n ≠ 0
theorem isRegularEvenUpTo_def (s : ℕ → K) (M : ℕ) :
    IsRegularEvenUpTo s M = ∀ n ∈ normalIndicesUpTo s M, shiftedHankelDet s n ≠ 0 := by rfl
@[simp, grind =] theorem isRegularEvenUpTo_iff {s : ℕ → K} {M : ℕ} :
    IsRegularEvenUpTo s M ↔ ∀ n ∈ normalIndicesUpTo s M, shiftedHankelDet s n ≠ 0 := by rfl

/-- Odd truncated regularity up to `M`: every normal index `n ≤ M` satisfies
`shiftedHankelDet s (n - 1) ≠ 0`. -/
def IsRegularOddUpTo (s : ℕ → K) (M : ℕ) : Prop :=
  ∀ n ∈ normalIndicesUpTo s M, shiftedHankelDet s (n - 1) ≠ 0
theorem isRegularOddUpTo_def (s : ℕ → K) (M : ℕ) :
    IsRegularOddUpTo s M = ∀ n ∈ normalIndicesUpTo s M, shiftedHankelDet s (n - 1) ≠ 0 := by rfl
@[simp, grind =] theorem isRegularOddUpTo_iff_forall {s : ℕ → K} {M : ℕ} :
    IsRegularOddUpTo s M ↔ ∀ n ∈ normalIndicesUpTo s M, shiftedHankelDet s (n - 1) ≠ 0 := by rfl

/-- Full infinite regularity of a sequence `s : ℕ → K`: infinitely many normal indices exist and
every normal index satisfies `shiftedHankelDet s n ≠ 0`. -/
def IsRegularSeq (s : ℕ → K) : Prop :=
  (normalIndexSet s).Infinite ∧ ∀ n, IsNormalIndex s n → shiftedHankelDet s n ≠ 0
theorem isRegularSeq_def (s : ℕ → K) :
    IsRegularSeq s =
      ((normalIndexSet s).Infinite ∧ ∀ n, IsNormalIndex s n → shiftedHankelDet s n ≠ 0) := by rfl
@[simp, grind =] theorem isRegularSeq_iff {s : ℕ → K} :
    IsRegularSeq s ↔
      (normalIndexSet s).Infinite ∧ ∀ n, IsNormalIndex s n → shiftedHankelDet s n ≠ 0 := by rfl

private lemma shiftedHankelDet_pred_ne_zero_of_prev_mu {s : ℕ → K} {n : ℕ}
    (hn : IsNormalIndex s n)
    (hprev : ∀ a, IsNormalIndex s a → a < n → shiftedHankelDet s a ≠ 0) :
    shiftedHankelDet s (n - 1) ≠ 0 := by
  rcases prevNormalIndex_or_first hn with ⟨hmin, _, _, _⟩ | ⟨a, ha_lt, ha_norm, htrans, _, _, _⟩
  · exact (isNuIndex_of_firstNormalIndex hn.one_le hn.hankelDet_ne_zero hmin).2.2
  · exact htrans.mp (hprev a ha_norm ha_lt)

private lemma shiftedHankelDet_ne_zero_of_exists_gt_pred {s : ℕ → K} {n M : ℕ}
    (hn : IsNormalIndex s n) (hM : IsNormalIndex s M) (hnM : n < M)
    (hpred : ∀ b, IsNormalIndex s b → b ≤ M → shiftedHankelDet s (b - 1) ≠ 0) :
    shiftedHankelDet s n ≠ 0 := by
  classical
  let S := (normalIndicesUpTo s M).filter (fun k ↦ n < k)
  have hS_ne : S.Nonempty :=
    ⟨M, Finset.mem_filter.mpr ⟨mem_normalIndicesUpTo_iff.mpr ⟨hM, le_rfl⟩, hnM⟩⟩
  let b := S.min' hS_ne
  obtain ⟨hb_mem, hnb⟩ := Finset.mem_filter.mp (Finset.min'_mem S hS_ne)
  obtain ⟨hb_norm, hb_le⟩ := mem_normalIndicesUpTo_iff.mp hb_mem
  have hmid : ∀ k, n < k → k < b → hankelDet s k = 0 := fun k hnk hkb ↦ by
    by_contra hk0
    exact not_le_of_gt hkb (Finset.min'_le S k (Finset.mem_filter.mpr
      ⟨mem_normalIndicesUpTo_iff.mpr ⟨⟨by omega, hk0⟩, hkb.le.trans hb_le⟩, hnk⟩))
  exact (shiftedHankelDet_ne_zero_iff_shiftedHankelDet_pred_ne_zero hnb hn.hankelDet_ne_zero
    hb_norm.hankelDet_ne_zero hmid).mpr (hpred b hb_norm hb_le)

/-- **Even truncated regularity equivalences**: when `IsMuIndex s M`, all four regularity
conditions on `normalIndicesUpTo s M` are equivalent. -/
theorem isRegularEvenUpTo_tfae {s : ℕ → K} {M : ℕ} (hM : IsMuIndex s M) :
    List.TFAE
      [ ∀ n ∈ normalIndicesUpTo s M, (hankelOrthoPoly s n).eval 0 ≠ 0,
        ∀ n ∈ normalIndicesUpTo s M, shiftedHankelDet s (n - 1) ≠ 0,
        ∀ n ∈ normalIndicesUpTo s M, shiftedHankelDet s n ≠ 0,
        nuIndicesUpTo s M = muIndicesUpTo s M ] := by
  tfae_have 1 ↔ 3 :=
    ⟨fun h n hn ↦ (hankelOrthoPoly_eval_zero_ne_zero_iff
      (mem_normalIndicesUpTo_iff.mp hn).1.hankelDet_ne_zero).mp (h n hn),
     fun h n hn ↦ (hankelOrthoPoly_eval_zero_ne_zero_iff
      (mem_normalIndicesUpTo_iff.mp hn).1.hankelDet_ne_zero).mpr (h n hn)⟩
  tfae_have 3 → 2 := fun h3 n hn ↦ by
    obtain ⟨hn_norm, hn_le⟩ := mem_normalIndicesUpTo_iff.mp hn
    exact shiftedHankelDet_pred_ne_zero_of_prev_mu hn_norm fun a ha ha_lt ↦
      h3 a (mem_normalIndicesUpTo_iff.mpr ⟨ha, ha_lt.le.trans hn_le⟩)
  tfae_have 2 → 3 := fun h2 n hn ↦ by
    obtain ⟨hn_norm, hn_le⟩ := mem_normalIndicesUpTo_iff.mp hn
    refine (eq_or_lt_of_le hn_le).elim (fun hEq ↦ hEq ▸ hM.shiftedHankelDet_ne_zero) fun hlt ↦ ?_
    exact shiftedHankelDet_ne_zero_of_exists_gt_pred hn_norm hM.isNormalIndex hlt
      fun b hb hb_le ↦ h2 b (mem_normalIndicesUpTo_iff.mpr ⟨hb, hb_le⟩)
  tfae_have 3 → 4 := fun h3 ↦ by
    ext n; simp only [mem_nuIndicesUpTo_iff, mem_muIndicesUpTo_iff]
    refine ⟨fun ⟨hnu, hle⟩ ↦ ⟨⟨hnu.one_le, hnu.hankelDet_ne_zero,
      h3 n (mem_normalIndicesUpTo_iff.mpr ⟨hnu.isNormalIndex, hle⟩)⟩, hle⟩,
      fun ⟨hmu, hle⟩ ↦ ⟨⟨hmu.one_le, hmu.hankelDet_ne_zero,
        shiftedHankelDet_pred_ne_zero_of_prev_mu hmu.isNormalIndex fun a ha ha_lt ↦
          h3 a (mem_normalIndicesUpTo_iff.mpr ⟨ha, ha_lt.le.trans hle⟩)⟩, hle⟩⟩
  tfae_have 4 → 3 := fun h4 n hn ↦ by
    have hunion := normalIndicesUpTo_eq_nuIndicesUpTo_union_muIndicesUpTo s M
    rw [h4, Finset.union_idempotent] at hunion; rw [hunion] at hn
    exact (mem_muIndicesUpTo_iff.mp hn).1.shiftedHankelDet_ne_zero
  tfae_finish

/-- **Full infinite regularity equivalences**: for any sequence `s : ℕ → K` with infinitely many
normal indices, all four regularity conditions on `normalIndexSet s` are equivalent. -/
theorem isRegularSeq_tfae {s : ℕ → K} (hinf : (normalIndexSet s).Infinite) :
    List.TFAE
      [ ∀ n ∈ normalIndexSet s, (hankelOrthoPoly s n).eval 0 ≠ 0,
        ∀ n ∈ normalIndexSet s, shiftedHankelDet s (n - 1) ≠ 0,
        ∀ n ∈ normalIndexSet s, shiftedHankelDet s n ≠ 0,
        nuIndexSet s = muIndexSet s ] := by
  tfae_have 1 ↔ 3 :=
    ⟨fun h n hn ↦ (hankelOrthoPoly_eval_zero_ne_zero_iff hn.hankelDet_ne_zero).mp (h n hn),
     fun h n hn ↦ (hankelOrthoPoly_eval_zero_ne_zero_iff hn.hankelDet_ne_zero).mpr (h n hn)⟩
  tfae_have 3 → 2 := fun h3 _ hn ↦
    shiftedHankelDet_pred_ne_zero_of_prev_mu hn fun a ha _ ↦ h3 a ha
  tfae_have 2 → 3 := fun h2 n hn ↦ by
    obtain ⟨M, hM, hn_lt⟩ := hinf.exists_gt n
    exact shiftedHankelDet_ne_zero_of_exists_gt_pred hn hM hn_lt fun b hb _ ↦ h2 b hb
  tfae_have 3 → 4 := fun h3 ↦ by
    ext n; simp only [mem_nuIndexSet_iff, mem_muIndexSet_iff]
    exact ⟨fun hnu ↦ ⟨hnu.one_le, hnu.hankelDet_ne_zero, h3 n hnu.isNormalIndex⟩,
      fun hmu ↦ ⟨hmu.one_le, hmu.hankelDet_ne_zero,
        shiftedHankelDet_pred_ne_zero_of_prev_mu hmu.isNormalIndex fun a ha _ ↦ h3 a ha⟩⟩
  tfae_have 4 → 3 := fun h4 n hn ↦ by
    have hunion := normalIndexSet_eq_nuIndexSet_union_muIndexSet s
    rw [h4, Set.union_self] at hunion
    have hn_mu : n ∈ muIndexSet s := by rwa [← hunion]
    exact hn_mu.shiftedHankelDet_ne_zero
  tfae_finish

/-- **Odd truncated regularity characterization**: when `IsNuIndex s M`, `IsRegularOddUpTo s M`
holds if and only if `nuIndicesUpTo s (M - 1) = muIndicesUpTo s (M - 1)`. -/
theorem isRegularOddUpTo_iff {s : ℕ → K} {M : ℕ} (hM : IsNuIndex s M) :
    IsRegularOddUpTo s M ↔ nuIndicesUpTo s (M - 1) = muIndicesUpTo s (M - 1) := by
  have h1 := hM.one_le
  have hnorm_M : normalIndicesUpTo s M = insert M (normalIndicesUpTo s (M - 1)) := by
    ext n; simp only [mem_normalIndicesUpTo_iff, Finset.mem_insert]
    exact ⟨fun ⟨hn, hle⟩ ↦ (eq_or_lt_of_le hle).elim Or.inl fun _ ↦ Or.inr ⟨hn, by omega⟩,
      fun h ↦ h.elim (fun hEq ↦ hEq.symm ▸ ⟨hM.isNormalIndex, le_rfl⟩)
        fun ⟨hn, _⟩ ↦ ⟨hn, by omega⟩⟩
  rcases prevNormalIndex_or_first hM.isNormalIndex with
    ⟨_, hnorm0, hnu0, hmu0⟩ | ⟨a, _, ha_norm, htrans, hnorm_prev, hnu_prev, hmu_prev⟩
  · rw [isRegularOddUpTo_iff_forall, hnorm_M, hnorm0, hnu0, hmu0]
    simp [hM.shiftedHankelDet_pred_ne_zero]
  · have ha_mu : IsMuIndex s a :=
      ⟨ha_norm.one_le, ha_norm.hankelDet_ne_zero, htrans.mpr hM.shiftedHankelDet_pred_ne_zero⟩
    have htfae : (∀ n ∈ normalIndicesUpTo s a, shiftedHankelDet s (n - 1) ≠ 0) ↔
        nuIndicesUpTo s a = muIndicesUpTo s a :=
      (isRegularEvenUpTo_tfae ha_mu).out 2 4
    rw [isRegularOddUpTo_iff_forall, hnorm_M, hnorm_prev, hnu_prev, hmu_prev, ← htfae]
    exact ⟨fun h n hn ↦ h n (Finset.mem_insert_of_mem hn),
      fun h n hn ↦ (Finset.mem_insert.mp hn).elim
        (fun hEq ↦ hEq.symm ▸ hM.shiftedHankelDet_pred_ne_zero) (h n)⟩

end Field

/-! ### 6. Positive-Definite Stieltjes Sequences, Counterexample, and Concrete Witnesses -/

section RealStieltjes

/-- For the moment sequence `s = (1, 0, 0, ...)` of the Dirac mass `\delta_0` at `M = 1`,
`normalIndicesUpTo s 1 = {1}` and `shiftedHankelDet s (n - 1) ≠ 0` holds for every normal index,
whereas `(hankelOrthoPoly s n).eval 0 ≠ 0` and `shiftedHankelDet s n ≠ 0` fail at `n = 1`. -/
theorem erratum_def14_diracZero_counterexample :
    let s : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 0
    normalIndicesUpTo s 1 = {1} ∧
      (∀ n ∈ normalIndicesUpTo s 1, shiftedHankelDet s (n - 1) ≠ 0) ∧
      ¬ (∀ n ∈ normalIndicesUpTo s 1, (hankelOrthoPoly s n).eval 0 ≠ 0) ∧
      ¬ (∀ n ∈ normalIndicesUpTo s 1, shiftedHankelDet s n ≠ 0) := by
  intro s
  have hnorm : normalIndicesUpTo s 1 = {1} := by
    ext n; simp only [mem_normalIndicesUpTo_iff, isNormalIndex_iff, Finset.mem_singleton]
    exact ⟨fun ⟨⟨_, _⟩, _⟩ ↦ by omega, fun h ↦ by subst h; simp [s]⟩
  refine ⟨hnorm, by rw [hnorm]; simp, fun h1 ↦ ?_, fun h3 ↦ ?_⟩
  · have hev := h1 1 (by rw [hnorm]; simp)
    rw [hankelOrthoPoly_eval_zero] at hev; simp [s] at hev
  · have hsh := h3 1 (by rw [hnorm]; simp)
    simp [s] at hsh

/-- A real sequence `s : ℕ → ℝ` is a positive-definite Stieltjes moment sequence if every order
`n ≥ 1` has `0 < hankelDet s n` and `0 < shiftedHankelDet s n`. -/
def IsPosDefStieltjesSeq (s : ℕ → ℝ) : Prop :=
  ∀ n, 1 ≤ n → 0 < hankelDet s n ∧ 0 < shiftedHankelDet s n

theorem isPosDefStieltjesSeq_def (s : ℕ → ℝ) :
    IsPosDefStieltjesSeq s = ∀ n, 1 ≤ n → 0 < hankelDet s n ∧ 0 < shiftedHankelDet s n := by rfl

@[simp, grind =]
theorem isPosDefStieltjesSeq_iff {s : ℕ → ℝ} :
    IsPosDefStieltjesSeq s ↔ ∀ n, 1 ≤ n → 0 < hankelDet s n ∧ 0 < shiftedHankelDet s n := by rfl

/-- Every `n ≥ 1` is a normal index of a positive-definite Stieltjes sequence. -/
theorem IsPosDefStieltjesSeq.isNormalIndex {s : ℕ → ℝ} (hs : IsPosDefStieltjesSeq s)
    {n : ℕ} (hn : 1 ≤ n) : IsNormalIndex s n :=
  ⟨hn, (hs n hn).1.ne'⟩

/-- The normal index set of a positive-definite Stieltjes sequence is `{n | 1 ≤ n}`. -/
theorem IsPosDefStieltjesSeq.normalIndexSet_eq {s : ℕ → ℝ} (hs : IsPosDefStieltjesSeq s) :
    normalIndexSet s = {n | 1 ≤ n} := by
  ext n; simp only [mem_normalIndexSet_iff, Set.mem_ofPred_eq]
  exact ⟨IsNormalIndex.one_le, hs.isNormalIndex⟩

/-- The `\nu`-index set of a positive-definite Stieltjes sequence is `{n | 1 ≤ n}`. -/
theorem IsPosDefStieltjesSeq.nuIndexSet_eq {s : ℕ → ℝ} (hs : IsPosDefStieltjesSeq s) :
    nuIndexSet s = {n | 1 ≤ n} := by
  ext n; simp only [mem_nuIndexSet_iff, Set.mem_ofPred_eq]
  refine ⟨IsNuIndex.one_le, fun hn ↦ ⟨hn, (hs n hn).1.ne', ?_⟩⟩
  obtain rfl | hn2 : n = 1 ∨ 2 ≤ n := by omega
  · simp
  · exact (hs (n - 1) (by omega)).2.ne'

/-- The `\mu`-index set of a positive-definite Stieltjes sequence is `{n | 1 ≤ n}`. -/
theorem IsPosDefStieltjesSeq.muIndexSet_eq {s : ℕ → ℝ} (hs : IsPosDefStieltjesSeq s) :
    muIndexSet s = {n | 1 ≤ n} := by
  ext n; simp only [mem_muIndexSet_iff, Set.mem_ofPred_eq]
  exact ⟨IsMuIndex.one_le, fun hn ↦ ⟨hn, (hs n hn).1.ne', (hs n hn).2.ne'⟩⟩

/-- Every positive-definite Stieltjes sequence is regular (`IsRegularSeq`) with
`normalIndexSet s = nuIndexSet s = muIndexSet s = {n | 1 ≤ n}`. -/
theorem IsPosDefStieltjesSeq.isRegularSeq {s : ℕ → ℝ} (hs : IsPosDefStieltjesSeq s) :
    (∀ n ≥ 1, IsNormalIndex s n) ∧
      nuIndexSet s = {n | 1 ≤ n} ∧
      muIndexSet s = {n | 1 ≤ n} ∧
      IsRegularSeq s := by
  refine ⟨fun _ hn ↦ hs.isNormalIndex hn, hs.nuIndexSet_eq, hs.muIndexSet_eq, ?_⟩
  rw [isRegularSeq_iff, hs.normalIndexSet_eq]
  exact ⟨Set.Ici_infinite 1, fun n hn ↦ (hs n hn.one_le).2.ne'⟩

/-- Concrete non-vacuity witness up to `M = 2` given by the moments
`s = fun n ↦ if n = 0 then (2 : ℝ) else 1` of the Stieltjes measure `\delta_0 + \delta_1`. -/
theorem diracZeroAddOne_witness_upTo_two :
    let s : ℕ → ℝ := fun n ↦ if n = 0 then 2 else 1
    0 < hankelDet s 1 ∧ 0 < shiftedHankelDet s 1 ∧ 0 < hankelDet s 2 ∧
      IsMuIndex s 1 ∧ IsNuIndex s 2 ∧
      normalIndicesUpTo s 2 = {1, 2} ∧
      nuIndicesUpTo s 2 = {1, 2} ∧
      muIndicesUpTo s 1 = {1} ∧
      IsRegularEvenUpTo s 1 ∧ IsRegularOddUpTo s 2 := by
  intro s
  have hD1 : hankelDet s 1 = 2 := by simp [s]
  have hS1 : shiftedHankelDet s 1 = 1 := by simp [s]
  have hD2 : hankelDet s 2 = 1 := by simp [s]; norm_num
  have hmu1 : IsMuIndex s 1 := by simp [isMuIndex_iff, hD1, hS1]
  have hnu2 : IsNuIndex s 2 := by simp [isNuIndex_iff, hD2, hS1]
  have hnu1 : IsNuIndex s 1 := by simp [isNuIndex_iff, hD1]
  have hnorm2 : normalIndicesUpTo s 2 = {1, 2} := by
    ext n; simp only [mem_normalIndicesUpTo_iff, isNormalIndex_iff, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun ⟨⟨_, _⟩, _⟩ ↦ by omega, fun h ↦ by rcases h with rfl | rfl <;> simp [hD1, hD2]⟩
  have hnu_set2 : nuIndicesUpTo s 2 = {1, 2} := by
    ext n; simp only [mem_nuIndicesUpTo_iff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hn, _⟩ ↦ by have := hn.one_le; omega,
      fun h ↦ by rcases h with rfl | rfl; exacts [⟨hnu1, by omega⟩, ⟨hnu2, le_rfl⟩]⟩
  have hmu_set1 : muIndicesUpTo s 1 = {1} := by
    ext n; simp only [mem_muIndicesUpTo_iff, Finset.mem_singleton]
    exact ⟨fun ⟨hn, _⟩ ↦ by have := hn.one_le; omega, fun h ↦ h.symm ▸ ⟨hmu1, le_rfl⟩⟩
  have hnu_set1 : nuIndicesUpTo s 1 = {1} := by
    ext n; simp only [mem_nuIndicesUpTo_iff, Finset.mem_singleton]
    exact ⟨fun ⟨hn, _⟩ ↦ by have := hn.one_le; omega, fun h ↦ h.symm ▸ ⟨hnu1, le_rfl⟩⟩
  refine ⟨by linarith, by linarith, by linarith, hmu1, hnu2, hnorm2, hnu_set2, hmu_set1, ?_, ?_⟩
  · rw [isRegularEvenUpTo_iff]
    intro n hn
    obtain ⟨hn_norm, hn1⟩ := mem_normalIndicesUpTo_iff.mp hn
    have hn_eq : n = 1 := by have := hn_norm.one_le; omega
    subst hn_eq; linarith
  · rw [isRegularOddUpTo_iff hnu2, show (2 : ℕ) - 1 = 1 by rfl, hnu_set1, hmu_set1]

/-- Concrete infinite non-vacuity witness: `s k = (2 : ℝ) ^ (k ^ 2)` is a positive-definite
Stieltjes sequence (`0 < hankelDet s n` and `0 < shiftedHankelDet s n` for all `n ≥ 1`). -/
theorem isPosDefStieltjesSeq_two_pow_sq :
    IsPosDefStieltjesSeq (fun k : ℕ ↦ (2 : ℝ) ^ (k ^ 2)) := by
  intro n _
  let v : Fin n → ℝ := fun i ↦ (4 : ℝ) ^ i.1
  have hv_det : 0 < (Matrix.vandermonde v).det := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
    rw [Finset.mem_Ioi] at hj
    exact sub_pos.mpr (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 4) hj)
  have h4 : ∀ a b : ℕ, ((4 : ℝ) ^ a) ^ b = (2 : ℝ) ^ (2 * a * b) := fun a b ↦ by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_assoc]
  constructor
  · let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ (2 : ℝ) ^ (i.1 ^ 2)
    have hH : hankelMatrix (fun k : ℕ ↦ (2 : ℝ) ^ (k ^ 2)) n = D * Matrix.vandermonde v * D := by
      ext i j
      simp only [hankelMatrix_apply, D, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.vandermonde_apply, v, h4, ← pow_add]
      congr 1; ring
    have hD_pos : 0 < D.det := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_pos fun _ _ ↦ pow_pos (by norm_num : (0 : ℝ) < 2) _
    rw [hankelDet_def, hH, Matrix.det_mul, Matrix.det_mul]
    exact mul_pos (mul_pos hD_pos hv_det) hD_pos
  · let D₁ : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.diagonal fun i ↦ (2 : ℝ) ^ (i.1 ^ 2 + 2 * i.1 + 1)
    let D₂ : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.diagonal fun j ↦ (2 : ℝ) ^ (j.1 ^ 2 + 2 * j.1)
    have hS : shiftedHankelMatrix (fun k : ℕ ↦ (2 : ℝ) ^ (k ^ 2)) n =
        D₁ * Matrix.vandermonde v * D₂ := by
      ext i j
      simp only [shiftedHankelMatrix_apply, D₁, D₂, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.vandermonde_apply, v, h4, ← pow_add]
      congr 1; ring
    have hD₁_pos : 0 < D₁.det := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_pos fun _ _ ↦ pow_pos (by norm_num : (0 : ℝ) < 2) _
    have hD₂_pos : 0 < D₂.det := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_pos fun _ _ ↦ pow_pos (by norm_num : (0 : ℝ) < 2) _
    rw [shiftedHankelDet_def, hS, Matrix.det_mul, Matrix.det_mul]
    exact mul_pos (mul_pos hD₁_pos hv_det) hD₂_pos

end RealStieltjes

end Papers.arxiv_2501_05853
