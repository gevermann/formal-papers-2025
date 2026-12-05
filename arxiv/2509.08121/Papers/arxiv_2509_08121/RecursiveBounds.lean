module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditi Laddha, Madhusudhan Reddy Pittu, "An
   Algorithmic Upper Bound for Permanents via a Permanental Schur Inequality", arXiv:2509.08121
   (v1), https://arxiv.org/abs/2509.08121. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Interval.Finset.Fin
public import Papers.arxiv_2509_08121.PermanentProcess

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recursive Upper Bounds and Structured Matrix Permanents

This module formalizes the expanded recurrences of the Permanent Process, the recursive matrix
comparison framework for upper bounding permanents, the approximate diagonal dominance bound for
structured non-negative matrices, and the exact analysis of the exponential-decay matrix family
from Aditi Laddha and Madhusudhan Reddy Pittu, *"An Algorithmic Upper Bound for Permanents via a
Permanental Schur Inequality"* (`arXiv:2509.08121v1`).

## Main declarations

* `Papers.«arxiv-2509.08121».permProcessIter_eq_add_sum`,
  `Papers.«arxiv-2509.08121».permProcessIter_min_eq_add_sum`,
  `Papers.«arxiv-2509.08121».permProcess_apply_eq_add_sum`: expanded summation formulas for
  `permProcessIter A t` and `permProcess A`.
* `Papers.«arxiv-2509.08121».permProcess_le_of_recursion`,
  `Papers.«arxiv-2509.08121».permProcess_le_of_recursion_eq`,
  `Papers.«arxiv-2509.08121».permanent_le_prod_diag_of_recursion`,
  `Papers.«arxiv-2509.08121».permanent_le_prod_diag_of_recursion_eq`: recursive entrywise and
  diagonal-product permanent upper bounds.
* `Papers.«arxiv-2509.08121».solveRecursiveMatrix`,
  `Papers.«arxiv-2509.08121».solveRecursiveMatrix_le_one_add_mul`,
  `Papers.«arxiv-2509.08121».permanent_le_one_add_eps_pow_prod_diag`,
  `Papers.«arxiv-2509.08121».expMatrix_two_three_application_witness`: canonical recursive upper
  bound matrix, approximate diagonal dominance permanent bound, and strictly positive witness.
* `Papers.«arxiv-2509.08121».expMatrix`,
  `Papers.«arxiv-2509.08121».expMatrix_permProcess_apply`,
  `Papers.«arxiv-2509.08121».expMatrix_permanent_le_prod_diag`,
  `Papers.«arxiv-2509.08121».expMatrix_permanent_le_pow`,
  `Papers.«arxiv-2509.08121».expMatrix_permanent_lt_of_sqrt_two_lt`,
  `Papers.«arxiv-2509.08121».expMatrix_permanent_lt_exp_one`,
  `Papers.«arxiv-2509.08121».expMatrix_row_sum_ge`,
  `Papers.«arxiv-2509.08121».expMatrix_prod_row_sums_ge`,
  `Papers.«arxiv-2509.08121».expMatrix_prod_row_sums_sqrt_ge`,
  `Papers.«arxiv-2509.08121».tendsto_one_add_inv_mul_sqrt_add_pow_atTop`,
  `Papers.«arxiv-2509.08121».tendsto_one_add_inv_sqrt_pow_atTop`,
  `Papers.«arxiv-2509.08121».tendsto_expMatrix_prod_row_sums_const_sqrt_atTop`: closed-form
  Permanent Process entries, permanent upper bounds, and asymptotic row-sum product divergence for
  `(A_n)_{i,j} = c^{-|i - j|}`.
* `Papers.«arxiv-2509.08121».permProcess_expanded_literal_counterexample`,
  `Papers.«arxiv-2509.08121».recursion_literal_unsatisfiable`,
  `Papers.«arxiv-2509.08121».application_literal_counterexample`,
  `Papers.«arxiv-2509.08121».expMatrix_claim_literal_counterexample`,
  `Papers.«arxiv-2509.08121».expMatrix_bound_literal_counterexample`: concrete counterexamples for
  index-bound and parameter-threshold discrepancies in the source statements.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.08121v1`):

* `\label{eqn:permanent-process-expanded}`, `\label{eqn:permanent-process-expanded-special}`,
  `\label{eqn:permanent-process-expanded-upperbound-dp}` (`main.tex:657–678`):
  `permProcessIter_eq_add_sum`, `permProcessIter_min_eq_add_sum`, `permProcess_apply_eq_add_sum`.
* `\label{thm:perm-upperbound-recursion}`, `\label{eqn:perm-upperbound-recursion}`,
  `\label{cor: permanent-diag-prod-ub}` (`main.tex:680–716`): `permProcess_le_of_recursion`,
  `permProcess_le_of_recursion_eq`, `permanent_le_prod_diag_of_recursion`,
  `permanent_le_prod_diag_of_recursion_eq`.
* `\label{eqn:a-to-b}`, `\label{thm:application}` (`main.tex:98–107, 722–749`):
  `solveRecursiveMatrix`, `solveRecursiveMatrix_nonneg`, `permProcess_le_solveRecursiveMatrix`,
  `permanent_le_prod_diag_solveRecursiveMatrix`, `solveRecursiveMatrix_le_one_add_mul`,
  `permanent_le_one_add_eps_pow_prod_diag`.
* `\label{claim:exp-matrix}` and exponential-decay bounds (`main.tex:766–788, 1070–1097`):
  `expMatrix`, `expMatrix_permProcess_apply`, `expMatrix_permanent_le_prod_diag`,
  `expMatrix_permanent_le_pow`, `expMatrix_permanent_lt_of_sqrt_two_lt`,
  `expMatrix_permanent_lt_exp_one`, `expMatrix_row_sum_ge`, `expMatrix_prod_row_sums_ge`,
  `expMatrix_prod_row_sums_sqrt_ge`, `tendsto_one_add_inv_mul_sqrt_add_pow_atTop`,
  `tendsto_one_add_inv_sqrt_pow_atTop`, `tendsto_expMatrix_prod_row_sums_const_sqrt_atTop`.

## Formalization notes

1. *Strict upper summation limit `s < min(i, j)` (`Finset.Iio (min i j)`).* In
   `\label{eqn:permanent-process-expanded}`, `\label{eqn:permanent-process-expanded-special}`,
   `\label{eqn:permanent-process-expanded-upperbound-dp}`, `\label{eqn:perm-upperbound-recursion}`,
   `\label{thm:perm-upperbound-recursion}`, `\label{cor: permanent-diag-prod-ub}`,
   `\label{eqn:a-to-b}`, and `\label{thm:application}` (`main.tex:101, 659, 666, 677, 685, 725`),
   displayed upper summation limits are written inclusively as `\min(t, j)` or `\min(i, j)` rather
   than strictly below `\min(i, j)` (as stated in prose at `main.tex:668` and `\label{eq:claim-eq}`
   at `main.tex:1075`): see `permProcess_expanded_literal_counterexample`,
   `recursion_literal_unsatisfiable`, and `application_literal_counterexample`. Strict positivity
   `∀ i, 0 < A i i` is also stated explicitly where `A s s` appears in denominators.
2. *Exponential-decay coefficients and threshold (`main.tex:771–785`).* In
   `\label{claim:exp-matrix}` (`main.tex:774`) and `main.tex:780`, the displayed final power of
   `2` is `2^{\min(i,j)-1}` (and `2^{n-1}`) rather than `2^{\min(i,j)-2}` (and `2^{n-2}`, matching
   the Appendix at `main.tex:1095`), and `main.tex:780` writes `=` where
   `\label{thm:perm_process-invar}` gives `≤` (`expMatrix_claim_literal_counterexample`). Moreover,
   `\mathrm{per}(A_n) < (1 + 1/(c_n^2 - 2))^n` at `main.tex:784` requires `c_n > \sqrt{2}` (and
   `n \ge 1`) rather than solely `c_n > 1` (`expMatrix_bound_literal_counterexample`).
-/

public section

namespace Papers.arxiv_2509_08121

open scoped Matrix

/-! ### 1. Expanded Permanent Process Recurrences -/

section ExpandedRecurrence

/-- Expanded summation formula for step `t` of `permProcessIter`: entry `(i, j)` equals `A i j`
plus the sum of elimination updates across all pivot indices `s` with `s.1 < t` and
`s < min i j`. -/
theorem permProcessIter_eq_add_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) (i j : Fin n) :
    permProcessIter A t i j =
      A i j + ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ s.1 < t ∧ s < min i j),
        (permProcessIter A s.1 i s * permProcessIter A s.1 s j) / permProcessIter A s.1 s s := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [permProcessIter_succ]
    by_cases h : t < n ∧ t < i.1 ∧ t < j.1
    · rcases h with ⟨htn, hi, hj⟩
      let s₀ : Fin n := ⟨t, htn⟩
      have hs₀_lt : s₀ < min i j := lt_min (Fin.mk_lt_of_lt_val hi) (Fin.mk_lt_of_lt_val hj)
      have hfilt : Finset.univ.filter (fun s : Fin n ↦ s.1 < t + 1 ∧ s < min i j) =
          insert s₀ (Finset.univ.filter (fun s : Fin n ↦ s.1 < t ∧ s < min i j)) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        refine ⟨fun ⟨hlt, hsmin⟩ ↦ ?_, ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hst | hseq
          · exact Or.inr ⟨hst, hsmin⟩
          · exact Or.inl (Fin.ext hseq)
        · rintro (rfl | ⟨hst, hsmin⟩)
          · exact ⟨Nat.lt_succ_self t, hs₀_lt⟩
          · exact ⟨Nat.lt_succ_of_lt hst, hsmin⟩
      have hs₀_not : s₀ ∉ Finset.univ.filter (fun s : Fin n ↦ s.1 < t ∧ s < min i j) := by
        simp [s₀]
      rw [permProcessStep_apply_of_gt htn (permProcessIter A t) hi hj, ih, hfilt,
        Finset.sum_insert hs₀_not]
      dsimp [s₀]; ring
    · have hstep : permProcessStep t (permProcessIter A t) i j = permProcessIter A t i j := by
        by_cases htn : t < n
        · rw [permProcessStep_apply_of_lt htn]
          have hnot : ¬ (t < i.1 ∧ t < j.1) := fun hij ↦ h ⟨htn, hij⟩
          simp [hnot]
        · rw [permProcessStep_of_le (Nat.not_lt.mp htn)]
      have hfilt : Finset.univ.filter (fun s : Fin n ↦ s.1 < t + 1 ∧ s < min i j) =
          Finset.univ.filter (fun s : Fin n ↦ s.1 < t ∧ s < min i j) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hlt, hsmin⟩ ↦ ⟨?_, hsmin⟩, fun ⟨hlt, hsmin⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hsmin⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hst | hseq
        · exact hst
        · have hsval : s.1 < min i.1 j.1 := Fin.lt_def.mp hsmin
          exact False.elim
            (h ⟨hseq ▸ s.2, (Nat.lt_min.mp (hseq ▸ hsval)).1, (Nat.lt_min.mp (hseq ▸ hsval)).2⟩)
      rw [hstep, ih, hfilt]

/-- Expanded summation formula for `permProcessIter` at the stabilization time `min i.1 j.1`. -/
theorem permProcessIter_min_eq_add_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    permProcessIter A (min i.1 j.1) i j =
      A i j + ∑ s ∈ Finset.Iio (min i j),
        (permProcessIter A s.1 i s * permProcessIter A s.1 s j) / permProcessIter A s.1 s s := by
  rw [permProcessIter_eq_add_sum]
  congr 2; ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
  exact ⟨fun ⟨_, hs⟩ ↦ hs, fun hs ↦ ⟨Fin.lt_def.mp hs, hs⟩⟩

/-- Self-contained dynamic-programming recurrence for the stabilized output matrix `permProcess A`:
every entry `(i, j)` equals `A i j` plus the sum over `s < min i j` of
`(permProcess A i s * permProcess A s j) / permProcess A s s`. -/
theorem permProcess_apply_eq_add_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    permProcess A i j =
      A i j + ∑ s ∈ Finset.Iio (min i j),
        (permProcess A i s * permProcess A s j) / permProcess A s s := by
  rw [permProcess_apply_eq_permProcessIter_min, permProcessIter_min_eq_add_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [permProcessIter_apply_of_min_le A (Nat.min_le_right i.1 s.1),
    permProcessIter_apply_of_min_le A (Nat.min_le_left s.1 j.1), permProcessIter_self_diag_eq]

end ExpandedRecurrence

/-! ### 2. Recursive Upper Bound Framework -/

section RecursiveUpperBound

/-- **Recursive entrywise upper bound for the Permanent Process.** If `A` is entrywise non-negative
with strictly positive diagonal entries and `B` is an entrywise non-negative matrix satisfying
`A i j + ∑ s ∈ Finset.Iio (min i j), (B i s * B s j) / A s s ≤ B i j` for all `i, j`, then
`permProcess A i j ≤ B i j` for all `i, j`. -/
theorem permProcess_le_of_recursion {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hdiag : ∀ i, 0 < A i i) (hB : ∀ i j, 0 ≤ B i j)
    (hrec : ∀ i j : Fin n, A i j + ∑ s ∈ Finset.Iio (min i j), (B i s * B s j) / A s s ≤ B i j)
    (i j : Fin n) :
    permProcess A i j ≤ B i j := by
  suffices hall : ∀ t : ℕ, ∀ r c : Fin n, min r.1 c.1 = t → permProcess A r c ≤ B r c from
    hall (min i.1 j.1) i j rfl
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro r c hrc
    rw [permProcess_apply_eq_add_sum]
    refine (add_le_add le_rfl (Finset.sum_le_sum fun s hs ↦ ?_)).trans (hrec r c)
    have h1 : s.1 < min r.1 c.1 := Fin.lt_def.mp (Finset.mem_Iio.mp hs)
    have hslt : s.1 < t := by omega
    have ih_rs : permProcess A r s ≤ B r s := ih s.1 hslt r s (Nat.min_eq_right (by omega))
    have ih_sc : permProcess A s c ≤ B s c := ih s.1 hslt s c (Nat.min_eq_left (by omega))
    have hnum_nn : 0 ≤ permProcess A r s * permProcess A s c :=
      mul_nonneg (permProcess_nonneg hA r s) (permProcess_nonneg hA s c)
    exact (div_le_div_of_nonneg_left hnum_nn (hdiag s) (le_permProcess_of_nonneg hA s s)).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul ih_rs ih_sc (permProcess_nonneg hA s c) (hB r s)) (hdiag s).le)

/-- Equality specialization of `permProcess_le_of_recursion`: if `B` satisfies the recursive
equation `A i j + ∑ s ∈ Finset.Iio (min i j), (B i s * B s j) / A s s = B i j`, then
`permProcess A i j ≤ B i j` for all `i, j`. -/
theorem permProcess_le_of_recursion_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hdiag : ∀ i, 0 < A i i) (hB : ∀ i j, 0 ≤ B i j)
    (hrec : ∀ i j : Fin n, A i j + ∑ s ∈ Finset.Iio (min i j), (B i s * B s j) / A s s = B i j)
    (i j : Fin n) :
    permProcess A i j ≤ B i j :=
  permProcess_le_of_recursion hA hdiag hB (fun r c ↦ (hrec r c).le) i j

/-- **Recursive diagonal-product permanent upper bound.** Under the hypotheses of
`permProcess_le_of_recursion`, the permanent of `A` is bounded above by `∏ i, B i i`. -/
theorem permanent_le_prod_diag_of_recursion {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hdiag : ∀ i, 0 < A i i) (hB : ∀ i j, 0 ≤ B i j)
    (hrec : ∀ i j : Fin n, A i j + ∑ s ∈ Finset.Iio (min i j), (B i s * B s j) / A s s ≤ B i j) :
    A.permanent ≤ ∏ i : Fin n, B i i := by
  refine (permanent_le_prod_diag_permProcess_nonneg A hA hdiag).trans ?_
  gcongr with i
  · intro j _; exact permProcess_nonneg hA j j
  · exact permProcess_le_of_recursion hA hdiag hB hrec i i

/-- Equality specialization of `permanent_le_prod_diag_of_recursion`: if `B` satisfies
`A i j + ∑ s ∈ Finset.Iio (min i j), (B i s * B s j) / A s s = B i j` for all `i, j`, then
`A.permanent ≤ ∏ i, B i i`. -/
theorem permanent_le_prod_diag_of_recursion_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hdiag : ∀ i, 0 < A i i) (hB : ∀ i j, 0 ≤ B i j)
    (hrec : ∀ i j : Fin n, A i j + ∑ s ∈ Finset.Iio (min i j), (B i s * B s j) / A s s = B i j) :
    A.permanent ≤ ∏ i : Fin n, B i i :=
  permanent_le_prod_diag_of_recursion hA hdiag hB (fun r c ↦ (hrec r c).le)

end RecursiveUpperBound

/-! ### 3. Structured Matrices and Approximate Diagonal Dominance -/

section StructuredMatrices

private noncomputable def solveRecursiveEntry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : ℝ :=
  A i j + ∑ s ∈ (Finset.Iio (min i j)).attach,
    (solveRecursiveEntry A i s.1 * solveRecursiveEntry A s.1 j) / A s.1 s.1
termination_by min i.1 j.1
decreasing_by
  all_goals
    have hs : s.1.1 < min i.1 j.1 := Fin.lt_def.mp (Finset.mem_Iio.mp s.2)
    omega

/-- Canonical matrix `B` solving the upper-bound recurrence
`B i j = A i j + ∑ s ∈ Finset.Iio (min i j), (B i s * B s j) / A s s` by well-founded recursion on
`min i.1 j.1`. -/
noncomputable def solveRecursiveMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (solveRecursiveEntry A)

/-- Entrywise recursive equation for `solveRecursiveMatrix`. -/
theorem solveRecursiveMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    solveRecursiveMatrix A i j =
      A i j + ∑ s ∈ Finset.Iio (min i j),
        (solveRecursiveMatrix A i s * solveRecursiveMatrix A s j) / A s s := by
  simp only [solveRecursiveMatrix, Matrix.of_apply]
  rw [solveRecursiveEntry]
  exact congrArg (A i j + ·) <| Finset.sum_attach (Finset.Iio (min i j)) fun s ↦
    (solveRecursiveEntry A i s * solveRecursiveEntry A s j) / A s s

/-- Unapplied fixed-point equation for `solveRecursiveMatrix`. -/
theorem solveRecursiveMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    solveRecursiveMatrix A =
      Matrix.of fun i j ↦
        A i j + ∑ s ∈ Finset.Iio (min i j),
          (solveRecursiveMatrix A i s * solveRecursiveMatrix A s j) / A s s := by
  ext i j; exact solveRecursiveMatrix_apply A i j

/-- First-row base case for `solveRecursiveMatrix`. -/
@[simp]
theorem solveRecursiveMatrix_zero_left {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (j : Fin (n + 1)) :
    solveRecursiveMatrix A 0 j = A 0 j := by
  rw [solveRecursiveMatrix_apply, min_eq_left (Fin.zero_le j)]
  have h0 : Finset.Iio (0 : Fin (n + 1)) = ∅ := by ext x; simp
  rw [h0, Finset.sum_empty, add_zero]

/-- First-column base case for `solveRecursiveMatrix`. -/
@[simp]
theorem solveRecursiveMatrix_zero_right {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) :
    solveRecursiveMatrix A i 0 = A i 0 := by
  rw [solveRecursiveMatrix_apply, min_eq_right (Fin.zero_le i)]
  have h0 : Finset.Iio (0 : Fin (n + 1)) = ∅ := by ext x; simp
  rw [h0, Finset.sum_empty, add_zero]

/-- For an entrywise non-negative matrix `A` with strictly positive diagonal entries, every entry
of `solveRecursiveMatrix A` is non-negative. -/
theorem solveRecursiveMatrix_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hdiag : ∀ i, 0 < A i i) (i j : Fin n) :
    0 ≤ solveRecursiveMatrix A i j := by
  suffices hall : ∀ t : ℕ, ∀ r c : Fin n, min r.1 c.1 = t → 0 ≤ solveRecursiveMatrix A r c from
    hall (min i.1 j.1) i j rfl
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro r c hrc
    rw [solveRecursiveMatrix_apply]
    refine add_nonneg (hA r c) (Finset.sum_nonneg fun s hs ↦ ?_)
    have h1 : s.1 < min r.1 c.1 := Fin.lt_def.mp (Finset.mem_Iio.mp hs)
    have hslt : s.1 < t := by omega
    exact div_nonneg
      (mul_nonneg (ih s.1 hslt r s (Nat.min_eq_right (by omega)))
        (ih s.1 hslt s c (Nat.min_eq_left (by omega))))
      (hdiag s).le

/-- Entrywise bound `permProcess A i j ≤ solveRecursiveMatrix A i j` for any entrywise
non-negative matrix `A` with strictly positive diagonal entries. -/
theorem permProcess_le_solveRecursiveMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hdiag : ∀ i, 0 < A i i) (i j : Fin n) :
    permProcess A i j ≤ solveRecursiveMatrix A i j :=
  permProcess_le_of_recursion_eq hA hdiag (solveRecursiveMatrix_nonneg hA hdiag)
    (fun r c ↦ (solveRecursiveMatrix_apply A r c).symm) i j

/-- Permanent upper bound `A.permanent ≤ ∏ i, solveRecursiveMatrix A i i` for any entrywise
non-negative matrix `A` with strictly positive diagonal entries. -/
theorem permanent_le_prod_diag_solveRecursiveMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hdiag : ∀ i, 0 < A i i) :
    A.permanent ≤ ∏ i : Fin n, solveRecursiveMatrix A i i :=
  permanent_le_prod_diag_of_recursion_eq hA hdiag (solveRecursiveMatrix_nonneg hA hdiag)
    (fun r c ↦ (solveRecursiveMatrix_apply A r c).symm)

/-- Under the approximate diagonal dominance condition
`((1 + ε) ^ 2 / ε) * ∑ s ∈ Finset.Iio (min i j), (A i s * A s j) / A s s ≤ A i j`, the recursive
upper-bound matrix satisfies `solveRecursiveMatrix A i j ≤ (1 + ε) * A i j` entrywise. -/
theorem solveRecursiveMatrix_le_one_add_mul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hdiag : ∀ i, 0 < A i i) (hε : 0 < ε)
    (hdom : ∀ i j : Fin n,
      ((1 + ε) ^ 2 / ε) * ∑ s ∈ Finset.Iio (min i j), (A i s * A s j) / A s s ≤ A i j)
    (i j : Fin n) :
    solveRecursiveMatrix A i j ≤ (1 + ε) * A i j := by
  suffices hall :
      ∀ t : ℕ, ∀ r c : Fin n, min r.1 c.1 = t → solveRecursiveMatrix A r c ≤ (1 + ε) * A r c from
    hall (min i.1 j.1) i j rfl
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro r c hrc
    rw [solveRecursiveMatrix_apply]
    have hsum : (∑ s ∈ Finset.Iio (min r c),
          (solveRecursiveMatrix A r s * solveRecursiveMatrix A s c) / A s s) ≤
        (1 + ε) ^ 2 * ∑ s ∈ Finset.Iio (min r c), (A r s * A s c) / A s s := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have h1 : s.1 < min r.1 c.1 := Fin.lt_def.mp (Finset.mem_Iio.mp hs)
      have hslt : s.1 < t := by omega
      have hmul : solveRecursiveMatrix A r s * solveRecursiveMatrix A s c ≤
          (1 + ε) ^ 2 * (A r s * A s c) := by
        calc
          solveRecursiveMatrix A r s * solveRecursiveMatrix A s c ≤
              ((1 + ε) * A r s) * ((1 + ε) * A s c) :=
            mul_le_mul (ih s.1 hslt r s (Nat.min_eq_right (by omega)))
              (ih s.1 hslt s c (Nat.min_eq_left (by omega)))
              (solveRecursiveMatrix_nonneg hA hdiag s c) (mul_nonneg (by positivity) (hA r s))
          _ = (1 + ε) ^ 2 * (A r s * A s c) := by ring
      exact (div_le_div_of_nonneg_right hmul (hdiag s).le).trans_eq (mul_div_assoc _ _ _)
    have hdom_mul :
        (1 + ε) ^ 2 * (∑ s ∈ Finset.Iio (min r c), (A r s * A s c) / A s s) ≤ ε * A r c := by
      have h := mul_le_mul_of_nonneg_left (hdom r c) hε.le
      have hcancel :
          ε * (((1 + ε) ^ 2 / ε) * ∑ s ∈ Finset.Iio (min r c), (A r s * A s c) / A s s) =
            (1 + ε) ^ 2 * ∑ s ∈ Finset.Iio (min r c), (A r s * A s c) / A s s := by
        field_simp [hε.ne']
      linarith
    linarith

/-- **Permanent upper bound for structured matrices under approximate diagonal dominance.** If `A`
is entrywise non-negative with strictly positive diagonal entries and satisfies
`((1 + ε) ^ 2 / ε) * ∑ s ∈ Finset.Iio (min i j), (A i s * A s j) / A s s ≤ A i j` for some
`ε > 0`, then `A.permanent ≤ (1 + ε) ^ n * ∏ i, A i i`. -/
theorem permanent_le_one_add_eps_pow_prod_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hdiag : ∀ i, 0 < A i i) (hε : 0 < ε)
    (hdom : ∀ i j : Fin n,
      ((1 + ε) ^ 2 / ε) * ∑ s ∈ Finset.Iio (min i j), (A i s * A s j) / A s s ≤ A i j) :
    A.permanent ≤ (1 + ε) ^ n * ∏ i : Fin n, A i i := by
  calc
    A.permanent ≤ ∏ i : Fin n, solveRecursiveMatrix A i i :=
      permanent_le_prod_diag_solveRecursiveMatrix hA hdiag
    _ ≤ ∏ i : Fin n, ((1 + ε) * A i i) := by
      gcongr with i
      · intro j _; exact solveRecursiveMatrix_nonneg hA hdiag j j
      · exact solveRecursiveMatrix_le_one_add_mul hA hdiag hε hdom i i
    _ = (1 + ε) ^ n * ∏ i : Fin n, A i i := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end StructuredMatrices

/-! ### 4. Exponential-Decay Matrix Family -/

section ExponentialDecayExample

/-- Symmetric `n × n` exponential-decay matrix `(A_n)_{i, j} = c ^ (- |i - j|)` on `Fin n`. -/
noncomputable def expMatrix (n : ℕ) (c : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ c ^ (- |(i.1 : ℤ) - (j.1 : ℤ)|)

/-- Unapplied definitional equation for `expMatrix`. -/
theorem expMatrix_def (n : ℕ) (c : ℝ) :
    expMatrix n c = Matrix.of fun i j ↦ c ^ (- |(i.1 : ℤ) - (j.1 : ℤ)|) := by rfl

/-- Entrywise evaluation of `expMatrix`. -/
@[simp]
theorem expMatrix_apply (n : ℕ) (c : ℝ) (i j : Fin n) :
    expMatrix n c i j = c ^ (- |(i.1 : ℤ) - (j.1 : ℤ)|) := by rfl

/-- Every diagonal entry of `expMatrix n c` is `1`. -/
theorem expMatrix_diag (n : ℕ) (c : ℝ) (i : Fin n) : expMatrix n c i i = 1 := by simp

/-- For `0 ≤ c`, `expMatrix n c` is entrywise non-negative. -/
theorem expMatrix_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (i j : Fin n) :
    0 ≤ expMatrix n c i j :=
  zpow_nonneg hc _

/-- For `0 < c`, `expMatrix n c` has strictly positive entries everywhere. -/
theorem expMatrix_pos {n : ℕ} {c : ℝ} (hc : 0 < c) (i j : Fin n) :
    0 < expMatrix n c i j :=
  zpow_pos hc _

/-- `expMatrix n c` is symmetric for every `n` and `c`. -/
theorem expMatrix_isSymm (n : ℕ) (c : ℝ) : (expMatrix n c).IsSymm := by
  ext i j; simp [abs_sub_comm]

private noncomputable def expFactor (c : ℝ) (m : ℕ) : ℝ :=
  1 + ∑ ℓ ∈ Finset.range m, (2 : ℝ) ^ ℓ * c ^ (- (2 * ((ℓ : ℤ) + 1)))

private lemma expFactor_summand_nonneg (c : ℝ) (ℓ : ℕ) :
    0 ≤ (2 : ℝ) ^ ℓ * c ^ (- (2 * ((ℓ : ℤ) + 1))) := by
  have heven : c ^ (- (2 * ((ℓ : ℤ) + 1))) = (c ^ (- ((ℓ : ℤ) + 1))) ^ 2 := by
    rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
  rw [heven]; positivity

private lemma expFactor_pos (c : ℝ) (m : ℕ) : 0 < expFactor c m := by
  dsimp [expFactor]
  linarith [Finset.sum_nonneg fun ℓ (_ : ℓ ∈ Finset.range m) ↦ expFactor_summand_nonneg c ℓ]

private lemma expFactor_rec {c : ℝ} (hc : c ≠ 0) (m : ℕ) :
    1 + ∑ s ∈ Finset.range m, c ^ (- (2 * ((m : ℤ) - (s : ℤ)))) * expFactor c s =
      expFactor c m := by
  induction m with
  | zero => simp [expFactor]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hsplit : (∑ s ∈ Finset.range m,
          c ^ (- (2 * (((m + 1 : ℕ) : ℤ) - (s : ℤ)))) * expFactor c s) =
        c ^ (-2 : ℤ) * ∑ s ∈ Finset.range m, c ^ (- (2 * ((m : ℤ) - (s : ℤ)))) * expFactor c s := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← mul_assoc, ← zpow_add₀ hc]; congr 2; push_cast; ring
    have hlast : c ^ (- (2 * (((m + 1 : ℕ) : ℤ) - (m : ℤ)))) = c ^ (-2 : ℤ) := by
      congr 1; push_cast; ring
    have hprev : ∑ s ∈ Finset.range m, c ^ (- (2 * ((m : ℤ) - (s : ℤ)))) * expFactor c s =
        expFactor c m - 1 := by linarith
    have hstep : expFactor c (m + 1) = 1 + c ^ (-2 : ℤ) * (2 * expFactor c m - 1) := by
      dsimp [expFactor]; rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.cast_zero, zero_add, mul_one, one_mul]
      have hmul : (∑ k ∈ Finset.range m,
            (2 : ℝ) ^ (k + 1) * c ^ (- (2 * (((k + 1 : ℕ) : ℤ) + 1)))) =
          c ^ (-2 : ℤ) *
            (2 * ∑ k ∈ Finset.range m, (2 : ℝ) ^ k * c ^ (- (2 * ((k : ℤ) + 1)))) := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hpow : c ^ (- (2 * (((k + 1 : ℕ) : ℤ) + 1))) =
            c ^ (-2 : ℤ) * c ^ (- (2 * ((k : ℤ) + 1))) := by
          rw [← zpow_add₀ hc]; congr 1; push_cast; ring
        rw [pow_succ, hpow]; ring
      rw [hmul]; ring
    rw [hsplit, hlast, hprev, hstep]; ring

private lemma expMatrix_permProcess_of_le {n t : ℕ} {c : ℝ} (hc : c ≠ 0)
    (ih : ∀ r q : Fin n, min r.1 q.1 < t →
      permProcess (expMatrix n c) r q = expMatrix n c r q * expFactor c (min r.1 q.1))
    {i j : Fin n} (hji : j ≤ i) (ht : j.1 = t) :
    permProcess (expMatrix n c) i j = expMatrix n c i j * expFactor c j.1 := by
  rw [permProcess_apply_eq_add_sum, min_eq_right hji]
  have hsum_eq : (∑ s ∈ Finset.Iio j,
        (permProcess (expMatrix n c) i s * permProcess (expMatrix n c) s j) /
          permProcess (expMatrix n c) s s) =
      expMatrix n c i j *
        ∑ s ∈ Finset.range j.1, c ^ (- (2 * ((j.1 : ℤ) - (s : ℤ)))) * expFactor c s := by
    have h1 : (∑ s ∈ Finset.Iio j,
          (permProcess (expMatrix n c) i s * permProcess (expMatrix n c) s j) /
            permProcess (expMatrix n c) s s) =
        ∑ s ∈ Finset.Iio j,
          expMatrix n c i j * (c ^ (- (2 * ((j.1 : ℤ) - (s : ℤ)))) * expFactor c s.1) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsj : s.1 < j.1 := Fin.lt_def.mp (Finset.mem_Iio.mp hs)
      have hsi : s.1 < i.1 := lt_of_lt_of_le hsj hji
      rw [ih i s (by omega), ih s j (by omega), ih s s (by omega),
        Nat.min_eq_right hsi.le, Nat.min_eq_left hsj.le, Nat.min_self, expMatrix_diag, one_mul]
      have hf_ne : expFactor c s.1 ≠ 0 := (expFactor_pos c s.1).ne'
      have hprod : expMatrix n c i s * expMatrix n c s j =
          expMatrix n c i j * c ^ (- (2 * ((j.1 : ℤ) - (s.1 : ℤ)))) := by
        simp only [expMatrix_apply, ← zpow_add₀ hc]; congr 1
        rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ (i.1 : ℤ) - (s.1 : ℤ)),
          abs_sub_comm (s.1 : ℤ) (j.1 : ℤ),
          abs_of_nonneg (by omega : (0 : ℤ) ≤ (j.1 : ℤ) - (s.1 : ℤ)),
          abs_of_nonneg (by omega : (0 : ℤ) ≤ (i.1 : ℤ) - (j.1 : ℤ))]; ring
      have hcancel : (expMatrix n c i s * expFactor c s.1 * (expMatrix n c s j * expFactor c s.1)) /
            expFactor c s.1 = (expMatrix n c i s * expMatrix n c s j) * expFactor c s.1 := by
        field_simp [hf_ne]
      rw [hcancel, hprod, mul_assoc]
    rw [h1, ← Finset.mul_sum]; congr 1
    exact Finset.sum_bij (fun (s : Fin n) _ ↦ s.1)
      (fun s hs ↦ Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hs)))
      (fun _ _ _ _ hval ↦ Fin.ext hval)
      (fun k hk ↦ ⟨⟨k, lt_trans (Finset.mem_range.mp hk) j.2⟩,
        Finset.mem_Iio.mpr (Fin.mk_lt_of_lt_val (Finset.mem_range.mp hk)), rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_eq, ← mul_one_add, expFactor_rec hc j.1]

/-- **Closed-form Permanent Process output on the exponential-decay matrix.** For any nonzero
`c : ℝ` and all `i, j : Fin n`, `permProcess (expMatrix n c) i j` equals `expMatrix n c i j`
multiplied by `1 + ∑ ℓ ∈ Finset.range (min i.1 j.1), 2 ^ ℓ * c ^ (-(2 * (ℓ + 1)))`. -/
theorem expMatrix_permProcess_apply {n : ℕ} {c : ℝ} (hc : c ≠ 0) (i j : Fin n) :
    permProcess (expMatrix n c) i j =
      expMatrix n c i j *
        (1 + ∑ ℓ ∈ Finset.range (min i.1 j.1), (2 : ℝ) ^ ℓ * c ^ (- (2 * ((ℓ : ℤ) + 1)))) := by
  change permProcess (expMatrix n c) i j = expMatrix n c i j * expFactor c (min i.1 j.1)
  suffices hall : ∀ t : ℕ, ∀ r q : Fin n, min r.1 q.1 = t →
      permProcess (expMatrix n c) r q = expMatrix n c r q * expFactor c (min r.1 q.1) from
    hall (min i.1 j.1) i j rfl
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro r q hrq
    have ih' : ∀ r' q' : Fin n, min r'.1 q'.1 < t →
        permProcess (expMatrix n c) r' q' = expMatrix n c r' q' * expFactor c (min r'.1 q'.1) :=
      fun r' q' hlt ↦ ih (min r'.1 q'.1) hlt r' q' rfl
    rcases le_total q r with hqr | hrq_le
    · have hmin : min r.1 q.1 = q.1 := Nat.min_eq_right hqr
      rw [hmin] at hrq ⊢; exact expMatrix_permProcess_of_le hc ih' hqr hrq
    · have hmin : min r.1 q.1 = r.1 := Nat.min_eq_left hrq_le
      have hsymm_proc : permProcess (expMatrix n c) r q = permProcess (expMatrix n c) q r := by
        simpa using congrFun (congrFun (permProcess_isSymm (expMatrix_isSymm n c)).eq q) r
      have hsymm_mat : expMatrix n c r q = expMatrix n c q r := by
        simpa using congrFun (congrFun (expMatrix_isSymm n c).eq q) r
      rw [hsymm_proc, hsymm_mat, hmin]; rw [hmin] at hrq
      exact expMatrix_permProcess_of_le hc ih' hrq_le hrq

/-- Diagonal-product permanent upper bound for `expMatrix n c` when `0 < c`. -/
theorem expMatrix_permanent_le_prod_diag {n : ℕ} {c : ℝ} (hc : 0 < c) :
    (expMatrix n c).permanent ≤
      ∏ i : Fin n, (1 + ∑ ℓ ∈ Finset.range i.1, (2 : ℝ) ^ ℓ * c ^ (- (2 * ((ℓ : ℤ) + 1)))) := by
  refine (permanent_le_prod_diag_permProcess_nonneg (expMatrix n c) (expMatrix_nonneg hc.le)
    fun i ↦ by simp).trans_eq <| Finset.prod_congr rfl fun i _ ↦ ?_
  rw [expMatrix_permProcess_apply hc.ne' i i, expMatrix_diag, one_mul, Nat.min_self]

/-- Power upper bound for `(expMatrix n c).permanent` when `0 < c`. -/
theorem expMatrix_permanent_le_pow {n : ℕ} {c : ℝ} (hc : 0 < c) :
    (expMatrix n c).permanent ≤
      (1 + ∑ ℓ ∈ Finset.range (n - 1), (2 : ℝ) ^ ℓ * c ^ (- (2 * ((ℓ : ℤ) + 1)))) ^ n := by
  refine (expMatrix_permanent_le_prod_diag hc).trans ?_
  refine (?_ : _ ≤ ∏ _i : Fin n,
      (1 + ∑ ℓ ∈ Finset.range (n - 1), (2 : ℝ) ^ ℓ * c ^ (- (2 * ((ℓ : ℤ) + 1))))).trans_eq ?_
  · gcongr with i; omega
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Geometric-series permanent upper bound `(expMatrix n c).permanent < (1 + 1 / (c ^ 2 - 2)) ^ n`
when `1 ≤ n` and `Real.sqrt 2 < c`. -/
theorem expMatrix_permanent_lt_of_sqrt_two_lt {n : ℕ} {c : ℝ}
    (hn : 1 ≤ n) (hc : Real.sqrt 2 < c) :
    (expMatrix n c).permanent < (1 + 1 / (c ^ 2 - 2)) ^ n := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hc_pos : 0 < c := hsqrt_pos.trans hc
  have htwo_lt_sq : 2 < c ^ 2 := by
    simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using
      pow_lt_pow_left₀ hc hsqrt_pos.le (by norm_num : 2 ≠ 0)
  have hc2_pos : 0 < c ^ 2 := by linarith
  have hsub_pos : 0 < c ^ 2 - 2 := by linarith
  let r : ℝ := 2 / c ^ 2
  have hr_pos : 0 < r := div_pos zero_lt_two hc2_pos
  have hr_lt_one : r < 1 := (div_lt_one hc2_pos).mpr htwo_lt_sq
  have hgeom : (∑ ℓ ∈ Finset.range (n - 1), (2 : ℝ) ^ ℓ * c ^ (- (2 * ((ℓ : ℤ) + 1)))) <
      1 / (c ^ 2 - 2) := by
    have hrewrite : (∑ ℓ ∈ Finset.range (n - 1), (2 : ℝ) ^ ℓ * c ^ (- (2 * ((ℓ : ℤ) + 1)))) =
        (1 / c ^ 2) * ∑ ℓ ∈ Finset.range (n - 1), r ^ ℓ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have h1 : - (2 * ((ℓ : ℤ) + 1)) = (-2 : ℤ) * (((ℓ + 1 : ℕ) : ℤ)) := by push_cast; ring
      have hc2_inv : c ^ (-2 : ℤ) = 1 / c ^ 2 := by rw [zpow_neg, zpow_ofNat, one_div]
      rw [h1, zpow_mul, zpow_natCast, pow_succ', hc2_inv]; dsimp [r]; rw [div_pow]; ring
    have hgeom_id : ∀ m : ℕ, (1 - r) * (∑ ℓ ∈ Finset.range m, r ^ ℓ) = 1 - r ^ m := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
    have h1r_pos : 0 < 1 - r := by linarith
    have hsum_lt : (∑ ℓ ∈ Finset.range (n - 1), r ^ ℓ) < 1 / (1 - r) := by
      rw [lt_div_iff₀ h1r_pos, mul_comm, hgeom_id]; linarith [pow_pos hr_pos (n - 1)]
    rw [hrewrite]
    refine (mul_lt_mul_of_pos_left hsum_lt (div_pos zero_lt_one hc2_pos)).trans_eq ?_
    dsimp [r]; have hneg : 1 - 2 / c ^ 2 ≠ 0 := h1r_pos.ne'
    field_simp [hc2_pos.ne', hsub_pos.ne', hneg]
  have hbase_nn : 0 ≤ 1 + ∑ ℓ ∈ Finset.range (n - 1), (2 : ℝ) ^ ℓ * c ^ (- (2 * ((ℓ : ℤ) + 1))) :=
    (expFactor_pos c (n - 1)).le
  exact (expMatrix_permanent_le_pow hc_pos).trans_lt <|
    pow_lt_pow_left₀ ((add_lt_add_iff_left 1).mpr hgeom) hbase_nn (Nat.ne_of_gt hn)

/-- Uniform `Real.exp 1` permanent bound: for `1 ≤ n`, `0 < c`, and `2 + (n : ℝ) ≤ c ^ 2`,
`(expMatrix n c).permanent < Real.exp 1`. -/
theorem expMatrix_permanent_lt_exp_one {n : ℕ} {c : ℝ}
    (hn : 1 ≤ n) (hc : 0 < c) (hcn : 2 + (n : ℝ) ≤ c ^ 2) :
    (expMatrix n c).permanent < Real.exp 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_lt : Real.sqrt 2 < c := by rw [Real.sqrt_lt' hc]; linarith
  have hlt := expMatrix_permanent_lt_of_sqrt_two_lt hn hsqrt_lt
  have hsub : (n : ℝ) ≤ c ^ 2 - 2 := by linarith
  have hsub_pos : 0 < c ^ 2 - 2 := lt_of_lt_of_le hn_pos hsub
  have hdiv : 1 / (c ^ 2 - 2) ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn_pos hsub
  have hpow_le : (1 + 1 / (c ^ 2 - 2)) ^ n ≤ (1 + 1 / (n : ℝ)) ^ n :=
    pow_le_pow_left₀ (by positivity) (by linarith) n
  have hexp_le : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
    calc
      (1 + 1 / (n : ℝ)) ^ n ≤ (Real.exp (1 / (n : ℝ))) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (n : ℝ))]) n
      _ = Real.exp ((n : ℝ) * (1 / (n : ℝ))) := (Real.exp_nat_mul (1 / (n : ℝ)) n).symm
      _ = Real.exp 1 := by rw [mul_one_div_cancel hn_pos.ne']
  exact hlt.trans_le (hpow_le.trans hexp_le)

/-- Concrete non-vacuity witness for `permanent_le_one_add_eps_pow_prod_diag` on the strictly
positive `2 × 2` matrix `expMatrix 2 3` with `ε = 1`. -/
theorem expMatrix_two_three_application_witness :
    (∀ i j : Fin 2, 0 < expMatrix 2 3 i j) ∧
      (∀ i j : Fin 2,
        ((1 + (1 : ℝ)) ^ 2 / (1 : ℝ)) *
          (∑ s ∈ Finset.Iio (min i j),
            (expMatrix 2 3 i s * expMatrix 2 3 s j) / expMatrix 2 3 s s) ≤
          expMatrix 2 3 i j) ∧
      (expMatrix 2 3).permanent ≤ (1 + (1 : ℝ)) ^ 2 * ∏ i : Fin 2, expMatrix 2 3 i i := by
  have hpos : ∀ i j : Fin 2, 0 < expMatrix 2 3 i j := expMatrix_pos (by norm_num)
  have hdom : ∀ i j : Fin 2,
      ((1 + (1 : ℝ)) ^ 2 / (1 : ℝ)) *
        (∑ s ∈ Finset.Iio (min i j),
          (expMatrix 2 3 i s * expMatrix 2 3 s j) / expMatrix 2 3 s s) ≤
        expMatrix 2 3 i j := by
    have h00 : Finset.Iio (min (0 : Fin 2) 0) = ∅ := by ext s; simp
    have h01 : Finset.Iio (min (0 : Fin 2) 1) = ∅ := by ext s; simp
    have h10 : Finset.Iio (min (1 : Fin 2) 0) = ∅ := by ext s; simp
    have h11 : Finset.Iio (min (1 : Fin 2) 1) = {0} := by ext s; fin_cases s <;> simp
    simp only [Fin.forall_fin_two]
    exact ⟨⟨by rw [h00]; norm_num, by rw [h01]; norm_num⟩,
      ⟨by rw [h10]; norm_num, by rw [h11, Finset.sum_singleton]; norm_num⟩⟩
  exact ⟨hpos, hdom, permanent_le_one_add_eps_pow_prod_diag
    (fun i j ↦ (hpos i j).le) (fun i ↦ hpos i i) zero_lt_one hdom⟩

/-- For `2 ≤ n` and `0 < c`, every row sum of `expMatrix n c` is at least `1 + c⁻¹`. -/
theorem expMatrix_row_sum_ge {n : ℕ} {c : ℝ} (hn : 2 ≤ n) (hc : 0 < c) (i : Fin n) :
    1 + c⁻¹ ≤ ∑ j : Fin n, expMatrix n c i j := by
  let j₀ : Fin n := if hi0 : i.1 = 0 then ⟨1, by omega⟩ else ⟨i.1 - 1, by omega⟩
  have hj₀_ne : j₀ ≠ i := by
    by_cases hi0 : i.1 = 0
    · simp [j₀, hi0, Fin.ext_iff]
    · simp [j₀, hi0, Fin.ext_iff]; omega
  have habs : |(i.1 : ℤ) - (j₀.1 : ℤ)| = 1 := by
    by_cases hi0 : i.1 = 0
    · simp [j₀, hi0]
    · simp only [j₀, hi0, ↓reduceDIte]
      have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero hi0
      rw [Nat.cast_sub hi1]
      norm_num
  have hj₀_val : expMatrix n c i j₀ = c⁻¹ := by
    rw [expMatrix_apply, habs, zpow_neg_one]
  have hsub : ∑ j ∈ ({i, j₀} : Finset (Fin n)), expMatrix n c i j ≤
      ∑ j : Fin n, expMatrix n c i j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun j _ _ ↦ expMatrix_nonneg hc.le i j
  rw [Finset.sum_pair hj₀_ne.symm, expMatrix_diag, hj₀_val] at hsub
  exact hsub

/-- For `2 ≤ n` and `0 < c`, the product of row sums of `expMatrix n c` is at least
`(1 + c⁻¹) ^ n`. -/
theorem expMatrix_prod_row_sums_ge {n : ℕ} {c : ℝ} (hn : 2 ≤ n) (hc : 0 < c) :
    (1 + c⁻¹) ^ n ≤ ∏ i : Fin n, ∑ j : Fin n, expMatrix n c i j := by
  have h1 : 0 ≤ 1 + c⁻¹ := by positivity
  calc
    (1 + c⁻¹) ^ n = ∏ _i : Fin n, (1 + c⁻¹) := by simp [Finset.prod_const]
    _ ≤ ∏ i : Fin n, ∑ j : Fin n, expMatrix n c i j :=
      Finset.prod_le_prod₀ (fun _ _ ↦ h1) fun i _ ↦ expMatrix_row_sum_ge hn hc i

/-- Specialization of `expMatrix_prod_row_sums_ge` at `c = Real.sqrt n` for `2 ≤ n`. -/
theorem expMatrix_prod_row_sums_sqrt_ge {n : ℕ} (hn : 2 ≤ n) :
    (1 + (Real.sqrt n)⁻¹) ^ n ≤ ∏ i : Fin n, ∑ j : Fin n, expMatrix n (Real.sqrt n) i j :=
  expMatrix_prod_row_sums_ge hn (Real.sqrt_pos.mpr (by positivity))

/-- General asymptotic lower bound: for any `C > 0` and shift `k : ℕ`,
`(1 + (C * Real.sqrt (n + k))⁻¹) ^ n → ∞` as `n → ∞`. -/
theorem tendsto_one_add_inv_mul_sqrt_add_pow_atTop {C : ℝ} (hC : 0 < C) (k : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ (1 + (C * Real.sqrt (n + k))⁻¹) ^ n)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  let M : ℝ := max b 0 * (C * Real.sqrt 2)
  refine ⟨max (max k 2) (Nat.ceil M ^ 2 + 1), fun n hn ↦ ?_⟩
  have hnk : k ≤ n := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hn
  have hn2 : 2 ≤ n := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hn
  have hnceil : Nat.ceil M ^ 2 + 1 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_n_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hden_pos : 0 < C * Real.sqrt (n + k) := mul_pos hC (Real.sqrt_pos.mpr (by positivity))
  have hbern : 1 + (n : ℝ) * (C * Real.sqrt (n + k))⁻¹ ≤
      (1 + (C * Real.sqrt (n + k))⁻¹) ^ n :=
    one_add_mul_le_pow (by linarith [inv_nonneg.mpr hden_pos.le]) n
  have hadd_le : (n : ℝ) + k ≤ 2 * (n : ℝ) := by
    have : (k : ℝ) ≤ n := Nat.cast_le.mpr hnk
    linarith
  have hsqrt_add_le : Real.sqrt (n + k) ≤ Real.sqrt 2 * Real.sqrt n := by
    calc
      Real.sqrt (n + k) ≤ Real.sqrt (2 * (n : ℝ)) := Real.sqrt_le_sqrt hadd_le
      _ = Real.sqrt 2 * Real.sqrt n := Real.sqrt_mul (by norm_num) _
  have hCsqrt_pos : 0 < C * Real.sqrt 2 := mul_pos hC (Real.sqrt_pos.mpr zero_lt_two)
  have hden_le : C * Real.sqrt (n + k) ≤ (C * Real.sqrt 2) * Real.sqrt n := by
    calc
      C * Real.sqrt (n + k) ≤ C * (Real.sqrt 2 * Real.sqrt n) :=
        mul_le_mul_of_nonneg_left hsqrt_add_le hC.le
      _ = (C * Real.sqrt 2) * Real.sqrt n := by ring
  have hdiv_ge : Real.sqrt n / (C * Real.sqrt 2) ≤ (n : ℝ) * (C * Real.sqrt (n + k))⁻¹ := by
    have hnsq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn_pos.le).symm
    have h1 : (C * Real.sqrt (n + k))⁻¹ ≥ ((C * Real.sqrt 2) * Real.sqrt n)⁻¹ :=
      inv_anti₀ hden_pos hden_le
    calc
      Real.sqrt n / (C * Real.sqrt 2)
          = (Real.sqrt n * Real.sqrt n) * ((C * Real.sqrt 2) * Real.sqrt n)⁻¹ := by
            field_simp [hsqrt_n_pos.ne', hCsqrt_pos.ne']
      _ ≤ (n : ℝ) * (C * Real.sqrt (n + k))⁻¹ := by
            rw [← hnsq]
            exact mul_le_mul_of_nonneg_left h1 hn_pos.le
  have hM_le : M ≤ Real.sqrt n := by
    have hceil_le : M ≤ Nat.ceil M := Nat.le_ceil M
    have hsq_le : (Nat.ceil M : ℝ) ^ 2 ≤ n := by exact_mod_cast (by omega : Nat.ceil M ^ 2 ≤ n)
    have hsqrt_ceil : (Nat.ceil M : ℝ) ≤ Real.sqrt n := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
      exact Real.sqrt_le_sqrt hsq_le
    exact hceil_le.trans hsqrt_ceil
  have hb_le : b ≤ Real.sqrt n / (C * Real.sqrt 2) := by
    rw [le_div_iff₀ hCsqrt_pos]
    exact (mul_le_mul_of_nonneg_right (le_max_left b 0) hCsqrt_pos.le).trans hM_le
  linarith

/-- As `n → ∞`, `(1 + (Real.sqrt n)⁻¹) ^ n` diverges to `+∞`. -/
theorem tendsto_one_add_inv_sqrt_pow_atTop :
    Filter.Tendsto (fun n : ℕ ↦ (1 + (Real.sqrt n)⁻¹) ^ n) Filter.atTop Filter.atTop := by
  simpa using tendsto_one_add_inv_mul_sqrt_add_pow_atTop zero_lt_one 0

/-- For any `C > 0` and `k : ℕ`, the product of row sums of `expMatrix n (C * Real.sqrt (n + k))`
diverges to `+∞` as `n → ∞` (in particular at `C = 1, k = 0` for `Real.sqrt n`, and at `C = 1,
k = 2` where `expMatrix_permanent_lt_exp_one` gives `(expMatrix n (Real.sqrt (n + 2))).permanent
< Real.exp 1`). -/
theorem tendsto_expMatrix_prod_row_sums_const_sqrt_atTop {C : ℝ} (hC : 0 < C) (k : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦
        ∏ i : Fin n, ∑ j : Fin n, expMatrix n (C * Real.sqrt (n + k)) i j)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ :=
    Filter.tendsto_atTop_atTop.mp (tendsto_one_add_inv_mul_sqrt_add_pow_atTop hC k) b
  refine ⟨max N 2, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_right N 2).trans hn
  have hc_pos : 0 < C * Real.sqrt (n + k) := mul_pos hC (Real.sqrt_pos.mpr (by positivity))
  exact (hN n ((le_max_left N 2).trans hn)).trans (expMatrix_prod_row_sums_ge hn2 hc_pos)

end ExponentialDecayExample

/-! ### 5. Counterexamples to Literal Unrepaired Source Statements -/

section SourceDiscrepancyCounterexamples

private lemma permanent_fin_succ {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    M.permanent =
      ∑ p : Fin (n + 1),
        M p 0 * (M.submatrix (fun i : Fin n ↦ Equiv.swap 0 p i.succ) Fin.succ).permanent := by
  rw [Matrix.permanent, ← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.permanent, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Fin.prod_univ_succ]
  simp [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ]

private lemma permanent_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.permanent = M 0 0 * M 1 1 + M 1 0 * M 0 1 := by
  rw [permanent_fin_succ, Fin.sum_univ_two,
    Matrix.permanent_eq_elem_of_subsingleton _ 0, Matrix.permanent_eq_elem_of_subsingleton _ 0]
  have hs1 : Equiv.swap (0 : Fin 2) 1 1 = 0 := by decide
  simp [hs1]

private lemma permanent_fin_three (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.permanent =
      M 0 0 * (M 1 1 * M 2 2 + M 2 1 * M 1 2) +
        M 1 0 * (M 0 1 * M 2 2 + M 2 1 * M 0 2) +
        M 2 0 * (M 0 1 * M 1 2 + M 1 1 * M 0 2) := by
  rw [permanent_fin_succ, Fin.sum_univ_three, permanent_fin_two, permanent_fin_two,
    permanent_fin_two]
  have h11 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
  have h12 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have h21 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have h22 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
  simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Equiv.swap_self, Equiv.refl_apply, h11, h12, h21, h22]
  ring

/-- On the strictly positive `2 × 2` all-ones matrix `J₂`, `permProcess J₂ 1 1 = 2`, whereas the
inclusive sum over `Finset.Iic (min 1 1)` evaluates to `4`. -/
theorem permProcess_expanded_literal_counterexample :
    let J₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    (∀ i j, 0 < J₂ i j) ∧
      permProcess J₂ 1 1 = 2 ∧
      J₂ 1 1 +
          (∑ s ∈ Finset.Iic (min (1 : Fin 2) 1),
            (permProcessIter J₂ s.1 1 s * permProcessIter J₂ s.1 s 1) /
              permProcessIter J₂ s.1 s s) = 4 := by
  intro J₂
  have hiter1 : permProcessIter J₂ 1 1 1 = 2 := by
    rw [permProcessIter_succ, permProcessIter_zero, permProcessStep_apply_of_gt (by omega) J₂
      (by decide) (by decide)]
    norm_num [J₂]
  have hiic : Finset.Iic (min (1 : Fin 2) 1) = ({0, 1} : Finset (Fin 2)) := by
    ext s; fin_cases s <;> simp
  refine ⟨fun _ _ ↦ by simp [J₂],
    by rw [permProcess_apply_eq_permProcessIter_min]; simpa using hiter1, ?_⟩
  rw [hiic, Finset.sum_pair (by decide)]
  simp only [Fin.val_zero, Fin.val_one, permProcessIter_zero, hiter1]
  norm_num [J₂]

/-- For every `n : ℕ` and any matrices `A, B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ` with
`0 < A 0 0`, the inclusive `(0, 0)` inequality
`A 0 0 + ∑ s ∈ Finset.Iic (min 0 0), (B 0 s * B s 0) / A s s ≤ B 0 0` never holds. -/
theorem recursion_literal_unsatisfiable (n : ℕ)
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hA00 : 0 < A 0 0) :
    ¬ (A 0 0 + (∑ s ∈ Finset.Iic (min (0 : Fin (n + 1)) 0), (B 0 s * B s 0) / A s s) ≤ B 0 0) := by
  have hiic : Finset.Iic (min (0 : Fin (n + 1)) 0) = {0} := by ext s; simp
  rw [hiic, Finset.sum_singleton]
  intro hle
  have hmul : A 0 0 * (A 0 0 + (B 0 0 * B 0 0) / A 0 0) ≤ A 0 0 * B 0 0 :=
    mul_le_mul_of_nonneg_left hle hA00.le
  have hexpand : A 0 0 * (A 0 0 + (B 0 0 * B 0 0) / A 0 0) = A 0 0 ^ 2 + B 0 0 ^ 2 := by
    field_simp [hA00.ne']
  nlinarith [sq_nonneg (B 0 0 - A 0 0 / 2), sq_pos_of_pos hA00]

/-- The `2 × 2` identity matrix `I₂` is entrywise non-negative with strictly positive diagonal
entries, yet violates the inclusive `(0, 0)` approximate diagonal dominance inequality over
`Finset.Iic (min 0 0)` for every `ε > 0`. -/
theorem application_literal_counterexample {ε : ℝ} (hε : 0 < ε) :
    let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    (∀ i j, 0 ≤ I₂ i j) ∧
      (∀ i, 0 < I₂ i i) ∧
      ¬ (((1 + ε) ^ 2 / ε) *
          (∑ s ∈ Finset.Iic (min (0 : Fin 2) 0), (I₂ 0 s * I₂ s 0) / I₂ s s) ≤ I₂ 0 0) := by
  intro I₂
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [I₂],
    fun i ↦ by fin_cases i <;> simp [I₂], ?_⟩
  have hiic : Finset.Iic (min (0 : Fin 2) 0) = {0} := by ext s; fin_cases s <;> simp
  have hI00 : I₂ 0 0 = 1 := rfl
  rw [hiic, Finset.sum_singleton, hI00]
  intro hle
  have hmul : ε * (((1 + ε) ^ 2 / ε) * ((1 * 1) / 1)) ≤ ε * 1 :=
    mul_le_mul_of_nonneg_left hle hε.le
  have hcancel : ε * (((1 + ε) ^ 2 / ε) * ((1 * 1) / 1)) = (1 + ε) ^ 2 := by
    field_simp [hε.ne']
  nlinarith

/-- On `expMatrix` with `c = 2`, at `n = 2` we have `permProcess (expMatrix 2 2) 1 1 = 5 / 4`
whereas `expMatrix 2 2 1 1 * (1 + 2 ^ (2 - 1) * 2 ^ (- (2 * 2) + 2)) = 3 / 2`, and at `n = 3` we
have `(expMatrix 3 2).permanent = 27 / 16` whereas
`∏ i, permProcess (expMatrix 3 2) i i = 55 / 32`. -/
theorem expMatrix_claim_literal_counterexample :
    permProcess (expMatrix 2 2) 1 1 = 5 / 4 ∧
      expMatrix 2 2 1 1 * (1 + (2 : ℝ) ^ (2 - 1) * (2 : ℝ) ^ (- (2 * 2) + 2 : ℤ)) = 3 / 2 ∧
      (expMatrix 3 2).permanent = 27 / 16 ∧
      (∏ i : Fin 3, permProcess (expMatrix 3 2) i i) = 55 / 32 := by
  refine ⟨by rw [expMatrix_permProcess_apply (by norm_num) 1 1]; norm_num, by norm_num,
    by rw [permanent_fin_three]; norm_num, ?_⟩
  rw [Fin.prod_univ_three, expMatrix_permProcess_apply (by norm_num) 0 0,
    expMatrix_permProcess_apply (by norm_num) 1 1, expMatrix_permProcess_apply (by norm_num) 2 2]
  norm_num [Finset.sum_range_succ]

/-- At `n = 2` and `c = 6 / 5 > 1`, `(expMatrix 2 (6 / 5)).permanent = 61 / 36` whereas
`(1 + 1 / ((6 / 5) ^ 2 - 2)) ^ 2 = 121 / 196`, refuting
`(expMatrix n c).permanent < (1 + 1 / (c ^ 2 - 2)) ^ n` when `1 < c ≤ Real.sqrt 2`. -/
theorem expMatrix_bound_literal_counterexample :
    (1 : ℝ) < 6 / 5 ∧
      (expMatrix 2 (6 / 5)).permanent = 61 / 36 ∧
      (1 + 1 / ((6 / 5 : ℝ) ^ 2 - 2)) ^ 2 = 121 / 196 ∧
      ¬ ((expMatrix 2 (6 / 5)).permanent < (1 + 1 / ((6 / 5 : ℝ) ^ 2 - 2)) ^ 2) := by
  have hperm : (expMatrix 2 (6 / 5)).permanent = 61 / 36 := by
    rw [permanent_fin_two]; norm_num
  have hrhs : (1 + 1 / ((6 / 5 : ℝ) ^ 2 - 2)) ^ 2 = 121 / 196 := by norm_num
  refine ⟨by norm_num, hperm, hrhs, ?_⟩
  rw [hperm, hrhs]; norm_num

end SourceDiscrepancyCounterexamples

end Papers.arxiv_2509_08121
