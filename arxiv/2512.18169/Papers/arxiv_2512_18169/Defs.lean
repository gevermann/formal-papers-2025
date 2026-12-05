module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenichi Takemura, "Alternating Power
   Difference and Matrix Symmetry: Closed-Form Formulas for the First Appearance Degree $m_1$",
   arXiv:2512.18169 (v1), https://arxiv.org/abs/2512.18169. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ENat.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.BigOperators.Fin

/-!
# Foundational Definitions for Alternating Power Difference (APD)

This module formalizes the core definitions and basic characterizations of Kenichi Takemura,
*Alternating Power Difference and Matrix Symmetry: Closed-Form Formulas for the First Appearance
Degree $m_1$* (`arXiv:2512.18169v1`), Sections 3, 4, and 13.

## Main declarations

* `Papers.arxiv_2512_18169.triangular`: the $k$-th triangular number $T_k = k(k+1)/2$.
* `Papers.arxiv_2512_18169.apd`: the $m$-th Alternating Power Difference
  $\mathrm{APD}_m(f) = \sum_{\sigma \in S_n} \mathrm{sgn}(\sigma) f(\sigma)^m$.
* `Papers.arxiv_2512_18169.firstAppearanceDegree`: the first appearance degree $m_1(f) \in
  \mathbb{N} \cup \{\infty\}$, defined as the least $m \ge 1$ with $\mathrm{APD}_m(f) \neq 0$.
* `Papers.arxiv_2512_18169.matrixPermFunc`: the permutation trace function
  $f_A(\sigma) = \mathrm{tr}(A P_\sigma) = \sum_i A_{i, \sigma(i)}$.
* `Papers.arxiv_2512_18169.matrixApd`, `Papers.arxiv_2512_18169.matrixFirstAppearanceDegree`:
  shorthands $\mathrm{APD}_m(A)$ and $m_1(A)$ for $f_A$.
* `Papers.arxiv_2512_18169.IsPteSolution`, `Papers.arxiv_2512_18169.IsMultisetPteSolution`:
  proper-set and multiset Prouhet--Tarry--Escott equal-power-sum relations.
-/

public section

namespace Papers.arxiv_2512_18169

open Equiv Finset Matrix

/-! ### 1. Triangular numbers -/

/-- The $k$-th triangular number $T_k = k(k + 1) / 2$. -/
@[expose] def triangular (k : ℕ) : ℕ :=
  k * (k + 1) / 2

/-- Definitional unfolding of `triangular`. -/
theorem triangular_def (k : ℕ) : triangular k = k * (k + 1) / 2 := rfl

@[simp]
theorem triangular_zero : triangular 0 = 0 := rfl

@[simp]
theorem triangular_one : triangular 1 = 1 := rfl

/-- Doubled triangular-number identity $2 T_k = k(k + 1)$. -/
theorem two_mul_triangular (k : ℕ) : 2 * triangular k = k * (k + 1) := by
  rw [triangular_def]
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd

/-- Step recurrence $T_{k + 1} = T_k + (k + 1)$. -/
theorem triangular_succ (k : ℕ) : triangular (k + 1) = triangular k + (k + 1) := by
  have h1 := two_mul_triangular (k + 1)
  have h2 := two_mul_triangular k
  have h3 : 2 * (triangular k + (k + 1)) = 2 * triangular k + 2 * (k + 1) := by ring
  have h4 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
  omega

/-- Sum of `0, 1, ..., n - 1` equals $T_{n - 1}$. -/
theorem sum_range_eq_triangular (n : ℕ) : ∑ i ∈ Finset.range n, i = triangular (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · simp
    · rw [Finset.sum_range_succ, ih, Nat.add_sub_cancel, Nat.add_sub_cancel, triangular_succ]

/-- Sum of indices in `Fin n` equals $T_{n - 1}$. -/
theorem sum_univ_fin_eq_triangular (n : ℕ) : ∑ i : Fin n, (i : ℕ) = triangular (n - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) n, sum_range_eq_triangular]

/-! ### 2. Alternating Power Difference (APD) and First Appearance Degree $m_1(f)$ -/

section Apd

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The $m$-th **Alternating Power Difference** of `f : Equiv.Perm (Fin n) → R`, defined as
$\mathrm{APD}_m(f) = \sum_{\sigma \in S_n} \mathrm{sgn}(\sigma) f(\sigma)^m$. -/
@[expose] def apd (m : ℕ) (f : Equiv.Perm (Fin n) → R) : R :=
  ∑ σ : Equiv.Perm (Fin n), (Perm.sign σ : R) * f σ ^ m

/-- Definitional unfolding of `apd`. -/
theorem apd_def (m : ℕ) (f : Equiv.Perm (Fin n) → R) :
    apd m f = ∑ σ : Equiv.Perm (Fin n), (Perm.sign σ : R) * f σ ^ m := by rfl

/-- The **First Appearance Degree** $m_1(f) \in \mathbb{N} \cup \{\infty\}$ of a function
`f : Equiv.Perm (Fin n) → R`, defined as the smallest $m \ge 1$ such that
$\mathrm{APD}_m(f) \neq 0$, or `⊤` if $\mathrm{APD}_m(f) = 0$ for all $m \ge 1$. -/
noncomputable def firstAppearanceDegree (f : Equiv.Perm (Fin n) → R) : WithTop ℕ := by
  classical
  exact if h : ∃ m : ℕ, 1 ≤ m ∧ apd m f ≠ 0 then
    (Nat.find h : WithTop ℕ)
  else
    ⊤

/-- `firstAppearanceDegree f = m` iff `1 ≤ m`, `apd m f ≠ 0`, and `apd k f = 0` for all
`1 ≤ k < m`. -/
theorem firstAppearanceDegree_eq_coe_iff (f : Equiv.Perm (Fin n) → R) (m : ℕ) :
    firstAppearanceDegree f = (m : WithTop ℕ) ↔
      1 ≤ m ∧ apd m f ≠ 0 ∧ ∀ k : ℕ, 1 ≤ k → k < m → apd k f = 0 := by
  classical
  unfold firstAppearanceDegree
  split_ifs with h
  · rw [Nat.cast_inj]
    constructor
    · rintro rfl
      refine ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun k hk1 hkm ↦ ?_⟩
      by_contra hne
      exact Nat.find_min h hkm ⟨hk1, hne⟩
    · rintro ⟨hm1, hmne, hmin⟩
      exact le_antisymm (Nat.find_min' h ⟨hm1, hmne⟩) (by
        by_contra hlt
        push Not at hlt
        exact (Nat.find_spec h).2 (hmin _ (Nat.find_spec h).1 hlt))
  · push Not at h
    constructor
    · intro heq
      exact absurd heq.symm (WithTop.natCast_ne_top _)
    · rintro ⟨hm1, hmne, _⟩
      exact absurd (h m hm1) hmne

/-- `firstAppearanceDegree f = ⊤` iff `apd m f = 0` for all `1 ≤ m`. -/
theorem firstAppearanceDegree_eq_top_iff (f : Equiv.Perm (Fin n) → R) :
    firstAppearanceDegree f = ⊤ ↔ ∀ m : ℕ, 1 ≤ m → apd m f = 0 := by
  classical
  unfold firstAppearanceDegree
  split_ifs with h
  · constructor
    · intro htop
      exact absurd htop (WithTop.natCast_ne_top _)
    · intro hall
      rcases h with ⟨m, hm1, hmne⟩
      exact absurd (hall m hm1) hmne
  · push Not at h
    exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-! ### 3. Matrix trace-permutation functions -/

/-- The function $f_A(\sigma) = \mathrm{tr}(A P_\sigma)$ on $S_n$ associated with an
$n \times n$ matrix $A$, where $P_\sigma = (\sigma^{-1}).\mathrm{permMatrix}\; R$ is the
permutation matrix with $(k, i)$-entry $\delta_{k, \sigma(i)}$. -/
@[expose] def matrixPermFunc (A : Matrix (Fin n) (Fin n) R) (σ : Equiv.Perm (Fin n)) : R :=
  Matrix.trace (A * (σ⁻¹).permMatrix R)

/-- Definitional unfolding of `matrixPermFunc`. -/
theorem matrixPermFunc_def (A : Matrix (Fin n) (Fin n) R) (σ : Equiv.Perm (Fin n)) :
    matrixPermFunc A σ = Matrix.trace (A * (σ⁻¹).permMatrix R) := rfl

/-- Explicit diagonal-sum formula $f_A(\sigma) = \sum_{i=1}^n A_{i, \sigma(i)}$. -/
@[simp, grind =]
theorem matrixPermFunc_eq_sum (A : Matrix (Fin n) (Fin n) R) (σ : Equiv.Perm (Fin n)) :
    matrixPermFunc A σ = ∑ i : Fin n, A i (σ i) := by
  rw [matrixPermFunc_def, Matrix.trace]
  simp only [Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  · intro k _ hk
    have h0 : ((σ⁻¹).permMatrix R) k i = 0 := by
      simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Option.mem_def, Option.some.injEq]
      refine ite_eq_right_iff.mpr fun hinv ↦ False.elim (hk ?_)
      rw [← hinv]
      exact (σ.apply_symm_apply k).symm
    rw [h0, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ (σ i)) hi

/-- Shorthand $\mathrm{APD}_m(A) := \mathrm{APD}_m(f_A)$ for a square matrix $A$. -/
@[expose] def matrixApd (m : ℕ) (A : Matrix (Fin n) (Fin n) R) : R :=
  apd m (matrixPermFunc A)

/-- Definitional unfolding of `matrixApd`. -/
theorem matrixApd_def (m : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    matrixApd m A = apd m (matrixPermFunc A) := rfl

/-- Shorthand $m_1(A) := m_1(f_A)$ for a square matrix $A$. -/
noncomputable def matrixFirstAppearanceDegree (A : Matrix (Fin n) (Fin n) R) : WithTop ℕ :=
  firstAppearanceDegree (matrixPermFunc A)

/-- Definitional unfolding of `matrixFirstAppearanceDegree`. -/
theorem matrixFirstAppearanceDegree_def (A : Matrix (Fin n) (Fin n) R) :
    matrixFirstAppearanceDegree A = firstAppearanceDegree (matrixPermFunc A) := by rfl

/-- Characterization of `matrixFirstAppearanceDegree A = m`. -/
theorem matrixFirstAppearanceDegree_eq_coe_iff (A : Matrix (Fin n) (Fin n) R) (m : ℕ) :
    matrixFirstAppearanceDegree A = (m : WithTop ℕ) ↔
      1 ≤ m ∧ matrixApd m A ≠ 0 ∧ ∀ k : ℕ, 1 ≤ k → k < m → matrixApd k A = 0 := by
  rw [matrixFirstAppearanceDegree_def, firstAppearanceDegree_eq_coe_iff]
  rfl

/-- Characterization of `matrixFirstAppearanceDegree A = ⊤`. -/
theorem matrixFirstAppearanceDegree_eq_top_iff (A : Matrix (Fin n) (Fin n) R) :
    matrixFirstAppearanceDegree A = ⊤ ↔ ∀ m : ℕ, 1 ≤ m → matrixApd m A = 0 := by
  rw [matrixFirstAppearanceDegree_def, firstAppearanceDegree_eq_top_iff]
  rfl

end Apd

/-! ### 4. Prouhet--Tarry--Escott (PTE) problem -/

/-- The **Prouhet--Tarry--Escott (PTE) problem** relation $A \stackrel{k}{=} B$ for two disjoint
sets of $\ell$ integers with equal power sums up to degree $k$. -/
def IsPteSolution (k l : ℕ) (A B : Finset ℤ) : Prop :=
  A.card = l ∧ B.card = l ∧ Disjoint A B ∧
    ∀ r : ℕ, 1 ≤ r → r ≤ k → ∑ a ∈ A, a ^ r = ∑ b ∈ B, b ^ r

/-- Definitional unfolding of `IsPteSolution`. -/
theorem isPteSolution_def (k l : ℕ) (A B : Finset ℤ) :
    IsPteSolution k l A B =
      (A.card = l ∧ B.card = l ∧ Disjoint A B ∧
        ∀ r : ℕ, 1 ≤ r → r ≤ k → ∑ a ∈ A, a ^ r = ∑ b ∈ B, b ^ r) := by rfl

/-- Characterization of `IsPteSolution`. -/
@[simp, grind =]
theorem isPteSolution_iff (k l : ℕ) (A B : Finset ℤ) :
    IsPteSolution k l A B ↔
      A.card = l ∧ B.card = l ∧ Disjoint A B ∧
        ∀ r : ℕ, 1 ≤ r → r ≤ k → ∑ a ∈ A, a ^ r = ∑ b ∈ B, b ^ r := by rfl

/-- Concrete non-vacuity witness for `IsPteSolution`: $A = \{0, 4, 5\}$ and $B = \{1, 2, 6\}$
form an ideal Prouhet--Tarry--Escott solution of degree $k = 2$ and size $\ell = 3$. -/
theorem isPteSolution_example_deg_two :
    IsPteSolution 2 3 ({0, 4, 5} : Finset ℤ) ({1, 2, 6} : Finset ℤ) := by
  rw [isPteSolution_iff]
  refine ⟨by decide, by decide, by decide, fun r hr1 hr2 ↦ ?_⟩
  have hr : r = 1 ∨ r = 2 := by omega
  rcases hr with rfl | rfl <;> decide

/-- The **multiset Prouhet--Tarry--Escott (PTE) relation** $M \stackrel{k}{=} N$ for two
multisets of equal cardinality with equal power sums up to degree $k$. -/
def IsMultisetPteSolution (k : ℕ) {R : Type*} [CommRing R] (M N : Multiset R) : Prop :=
  M.card = N.card ∧ ∀ r : ℕ, 1 ≤ r → r ≤ k → (M.map (· ^ r)).sum = (N.map (· ^ r)).sum

/-- Definitional unfolding of `IsMultisetPteSolution`. -/
theorem isMultisetPteSolution_def (k : ℕ) {R : Type*} [CommRing R] (M N : Multiset R) :
    IsMultisetPteSolution k M N =
      (M.card = N.card ∧
        ∀ r : ℕ, 1 ≤ r → r ≤ k → (M.map (· ^ r)).sum = (N.map (· ^ r)).sum) := by rfl

/-- Characterization of `IsMultisetPteSolution`. -/
@[simp, grind =]
theorem isMultisetPteSolution_iff (k : ℕ) {R : Type*} [CommRing R] (M N : Multiset R) :
    IsMultisetPteSolution k M N ↔
      M.card = N.card ∧ ∀ r : ℕ, 1 ≤ r → r ≤ k → (M.map (· ^ r)).sum = (N.map (· ^ r)).sum := by
  rfl

end Papers.arxiv_2512_18169
