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

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2509_08121.PermanentProcess
public import Papers.arxiv_2509_08121.CycleCovers

import PaperLib.LinearAlgebra.Permanent.BlockDiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Numerical Stability of the Permanent Process

This module formalizes the real entry-magnitude boundedness analysis of the *Permanent Process*
from Section 5 of Aditi Laddha and Madhusudhan Reddy Pittu, *"An Algorithmic Upper Bound for
Permanents via a Permanental Schur Inequality"* (`arXiv:2509.08121v1`).

For an `n × n` real matrix `A` with unit diagonal entries and entries in `[0, M]` (`1 ≤ M`), the
iterates `permProcessIter A (t - 1)` satisfy the real entrywise magnitude bound
`permProcessIter A (t - 1) i j ≤ boundFn M n 1 t = n! * M ^ (n + 1) * (M + 1) ^ (t - 1)`
(motivating the informal prose remarks on polynomial representation-size / bit-length boundedness
in `main.tex:93, 794`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2509.08121».gammaFn`, `Papers.«arxiv-2509.08121».gFn`,
  `Papers.«arxiv-2509.08121».boundFn`: the bound functions `γ_n = n! * M ^ n`,
  `g(k, t) = M ^ k * (M + 1) ^ (t - 1)`, and `B(n, k, t) = γ_n * g(k, t)`, together with positivity,
  monotonicity, and the step recurrence `boundFn_add_succ`.
* `Papers.«arxiv-2509.08121».permanent_le_gammaFn`,
  `Papers.«arxiv-2509.08121».one_le_permanent_of_diag_eq_one`,
  `Papers.«arxiv-2509.08121».permanent_submatrix_insert_div_le_gammaFn`,
  `Papers.«arxiv-2509.08121».permanent_submatrix_erase_div_le_gammaFn`: submatrix permanent ratio
  bounds in terms of `gammaFn`.
* `Papers.«arxiv-2509.08121».cycleSum_permProcessIter_div_le_boundFn_gen`,
  `Papers.«arxiv-2509.08121».cycleSum_permProcessIter_div_le_boundFn_ge`,
  `Papers.«arxiv-2509.08121».cycleSum_permProcessIter_div_le_boundFn`: inductive upper bound on the
  ratio of the full-cycle sum on `S` to the permanent on `S \ {i₀}` along the Permanent Process.
* `Papers.«arxiv-2509.08121».permProcessIter_apply_le_boundFn_succ`,
  `Papers.«arxiv-2509.08121».permProcessIter_apply_le_boundFn`,
  `Papers.«arxiv-2509.08121».permProcessIter_apply_le_boundFn_all`,
  `Papers.«arxiv-2509.08121».permProcess_apply_le_boundFn`,
  `Papers.«arxiv-2509.08121».permProcess_apply_le_boundFn_witness`: entrywise upper bounds on all
  iterates and the final output matrix of the Permanent Process, plus a $2 \times 2$ witness.

## Source correspondence

Corresponds to Section `\label{sec:boundedness}` of `main.tex`
(`arXiv:2509.08121v1`, lines 793–980):

* Bound function definition (`main.tex:795–800`): `gammaFn`, `gFn`, `boundFn`, `boundFn_add_succ`.
* `\label{obs:perm_ratio_bound}` (`main.tex:828–837`): `permanent_le_gammaFn`,
  `one_le_permanent_of_diag_eq_one`, `permanent_submatrix_insert_div_le_gammaFn`,
  `permanent_submatrix_erase_div_le_gammaFn`.
* `\label{lem:cycles_bound}` (`main.tex:842–979`):
  `cycleSum_permProcessIter_div_le_boundFn_gen`, `cycleSum_permProcessIter_div_le_boundFn_ge`,
  `cycleSum_permProcessIter_div_le_boundFn`.
* `\label{thm:boundedness}` (`main.tex:801–825`): `permProcessIter_apply_le_boundFn_succ`,
  `permProcessIter_apply_le_boundFn`, `permProcessIter_apply_le_boundFn_all`,
  `permProcess_apply_le_boundFn`.

## Implementation notes

In `cycleSum_permProcessIter_div_le_boundFn_gen`, the inductive diagonal hypothesis is
generalized from `∀ r, A r r = 1` to `∀ r, r.1 < s ∨ r ∈ S.erase i₀ → A r r = 1` (with
`∀ r ∈ S, s ≤ r.1`) so that the off-diagonal column-swap reduction `A.submatrix id (Equiv.swap i j)`
in `\label{thm:boundedness}` applies directly without requiring unit entry at `(i, i)` after
swapping columns `i` and `j`.
-/

public section

namespace Papers.arxiv_2509_08121

open scoped Matrix

/-! ### 1. Bound Functions `gammaFn`, `gFn`, and `boundFn` -/

section BoundFunctions

/-- Factorial-power base factor `γ_n(M) = n! * M ^ n` in the numerical stability bound. -/
noncomputable def gammaFn (n : ℕ) (M : ℝ) : ℝ :=
  (n.factorial : ℝ) * M ^ n

/-- Definitional equation for `gammaFn`. -/
theorem gammaFn_def (n : ℕ) (M : ℝ) : gammaFn n M = (n.factorial : ℝ) * M ^ n := by rfl

/-- `gammaFn n M` is non-negative whenever `0 ≤ M`. -/
theorem gammaFn_nonneg {M : ℝ} (hM : 0 ≤ M) (n : ℕ) : 0 ≤ gammaFn n M :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM n)

/-- `gammaFn n M` is strictly positive whenever `0 < M`. -/
theorem gammaFn_pos {M : ℝ} (hM : 0 < M) (n : ℕ) : 0 < gammaFn n M :=
  mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (pow_pos hM n)

/-- `gammaFn` is monotone in `n` whenever `1 ≤ M`. -/
theorem gammaFn_mono_n {M : ℝ} (hM : 1 ≤ M) {k n : ℕ} (hkn : k ≤ n) :
    gammaFn k M ≤ gammaFn n M :=
  mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le hkn)) (pow_le_pow_right₀ hM hkn)
    (pow_nonneg (zero_le_one.trans hM) k) (Nat.cast_nonneg _)

/-- Auxiliary growth factor `g(k, t) = M ^ k * (M + 1) ^ (t - 1)` in the stability bound. -/
noncomputable def gFn (k t : ℕ) (M : ℝ) : ℝ :=
  M ^ k * (M + 1) ^ (t - 1)

/-- Definitional equation for `gFn`. -/
theorem gFn_def (k t : ℕ) (M : ℝ) : gFn k t M = M ^ k * (M + 1) ^ (t - 1) := by rfl

/-- `gFn k t M` is non-negative whenever `0 ≤ M`. -/
theorem gFn_nonneg {M : ℝ} (hM : 0 ≤ M) (k t : ℕ) : 0 ≤ gFn k t M :=
  mul_nonneg (pow_nonneg hM k) (pow_nonneg (by linarith) (t - 1))

/-- `gFn k t M` is strictly positive whenever `0 < M`. -/
theorem gFn_pos {M : ℝ} (hM : 0 < M) (k t : ℕ) : 0 < gFn k t M :=
  mul_pos (pow_pos hM k) (pow_pos (by linarith) (t - 1))

/-- Combined bound function `B(n, k, t) = γ_n(M) * g(k, t)` controlling cycle-sum ratios and matrix
entries at step `t` of the Permanent Process. -/
noncomputable def boundFn (M : ℝ) (n k t : ℕ) : ℝ :=
  gammaFn n M * gFn k t M

/-- Definitional equation for `boundFn`. -/
theorem boundFn_def (M : ℝ) (n k t : ℕ) : boundFn M n k t = gammaFn n M * gFn k t M := by rfl

/-- At `t = 1`, `boundFn M n k 1` simplifies to `n! * M ^ n * M ^ k`. -/
@[simp]
theorem boundFn_one_right (M : ℝ) (n k : ℕ) :
    boundFn M n k 1 = (n.factorial : ℝ) * M ^ n * M ^ k := by
  simp [boundFn_def, gammaFn_def, gFn_def]

/-- At `k = 1`, `boundFn M n 1 t` equals `n! * M ^ (n + 1) * (M + 1) ^ (t - 1)`. -/
theorem boundFn_apply_one (M : ℝ) (n t : ℕ) :
    boundFn M n 1 t = (n.factorial : ℝ) * M ^ (n + 1) * (M + 1) ^ (t - 1) := by
  rw [boundFn_def, gammaFn_def, gFn_def]; ring

/-- `boundFn M n k t` is non-negative whenever `0 ≤ M`. -/
theorem boundFn_nonneg {M : ℝ} (hM : 0 ≤ M) (n k t : ℕ) : 0 ≤ boundFn M n k t :=
  mul_nonneg (gammaFn_nonneg hM n) (gFn_nonneg hM k t)

/-- `boundFn M n k t` is strictly positive whenever `0 < M`. -/
theorem boundFn_pos {M : ℝ} (hM : 0 < M) (n k t : ℕ) : 0 < boundFn M n k t :=
  mul_pos (gammaFn_pos hM n) (gFn_pos hM k t)

/-- `boundFn M n k t` is monotone in `k` whenever `1 ≤ M`. -/
theorem boundFn_mono_k {M : ℝ} (hM : 1 ≤ M) (n : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (t : ℕ) :
    boundFn M n k₁ t ≤ boundFn M n k₂ t := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  rw [boundFn_def, boundFn_def, gFn_def, gFn_def]
  refine mul_le_mul_of_nonneg_left ?_ (gammaFn_nonneg hM0 n)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM hk) (pow_nonneg (by linarith) _)

/-- `boundFn M n k t` is monotone in `t` whenever `0 ≤ M`. -/
theorem boundFn_mono_t {M : ℝ} (hM : 0 ≤ M) (n k : ℕ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    boundFn M n k t₁ ≤ boundFn M n k t₂ := by
  rw [boundFn_def, boundFn_def, gFn_def, gFn_def]
  refine mul_le_mul_of_nonneg_left ?_ (gammaFn_nonneg hM n)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith) (Nat.sub_le_sub_right ht 1)) (pow_nonneg hM k)

/-- Step identity `B(n, k, t) + B(n, k + 1, t) = B(n, k, t + 1)` for `1 ≤ t`. -/
theorem boundFn_add_succ (M : ℝ) (n k : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    boundFn M n k t + boundFn M n (k + 1) t = boundFn M n k (t + 1) := by
  have hsub : t + 1 - 1 = (t - 1) + 1 := by omega
  rw [boundFn_def, boundFn_def, boundFn_def, gFn_def, gFn_def, gFn_def, hsub, pow_succ, pow_succ]
  ring

end BoundFunctions

/-! ### 2. Submatrix Permanent Ratio Bounds -/

section PermanentRatio

/-- If a `k × k` real matrix `M_sub` has entries in `[0, M]`, then `M_sub.permanent ≤ gammaFn k M`.
-/
theorem permanent_le_gammaFn {α : Type*} [Fintype α] [DecidableEq α]
    {M_sub : Matrix α α ℝ} {M : ℝ} {k : ℕ} (hk : Fintype.card α = k)
    (hB : ∀ r c, 0 ≤ M_sub r c ∧ M_sub r c ≤ M) :
    M_sub.permanent ≤ gammaFn k M := by
  subst hk
  rw [Matrix.permanent, gammaFn_def]
  calc
    ∑ σ : Equiv.Perm α, ∏ i : α, M_sub (σ i) i
        ≤ ∑ _ : Equiv.Perm α, ∏ _ : α, M :=
          Finset.sum_le_sum fun σ _ ↦
            Finset.prod_le_prod₀ (fun i _ ↦ (hB (σ i) i).1) (fun i _ ↦ (hB (σ i) i).2)
    _ = ((Fintype.card α).factorial : ℝ) * M ^ Fintype.card α := by
          simp [Finset.prod_const, Finset.sum_const, Fintype.card_perm]

/-- Any entrywise non-negative square matrix with unit diagonal has permanent at least `1`. -/
theorem one_le_permanent_of_diag_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {M_sub : Matrix α α ℝ} (hnonneg : ∀ r c, 0 ≤ M_sub r c) (hdiag : ∀ r, M_sub r r = 1) :
    1 ≤ M_sub.permanent := by
  calc
    (1 : ℝ) = ∏ r : α, M_sub r r := by simp [hdiag]
    _ ≤ M_sub.permanent := prod_diag_le_permanent_of_nonneg hnonneg

/-- **Permanent Ratio Observation**: for an `n × n` matrix `A` with unit diagonal and entries in
`[0, M]` (`1 ≤ M`), any `S ⊆ Fin n`, and `i, j ∉ S`, the ratio of `per(A(S + i, S + j))` to
`per(A(S, S))` is at most `gammaFn (S.card + 1) M`. -/
theorem permanent_submatrix_insert_div_le_gammaFn {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {M : ℝ} (hM : 1 ≤ M)
    (hdiag : ∀ r, A r r = 1) (hA : ∀ r c, 0 ≤ A r c ∧ A r c ≤ M)
    (S : Finset (Fin n)) {i j : Fin n} (hi : i ∉ S) (hj : j ∉ S) :
    (A.submatrix ((insert i S).orderEmbOfFin (Finset.card_insert_of_notMem hi))
        ((insert j S).orderEmbOfFin (Finset.card_insert_of_notMem hj))).permanent /
      (A.submatrix (Subtype.val : S → Fin n) Subtype.val).permanent ≤
      gammaFn (S.card + 1) M := by
  have hden : 1 ≤ (A.submatrix (Subtype.val : S → Fin n) Subtype.val).permanent :=
    one_le_permanent_of_diag_eq_one (fun r c ↦ (hA r.1 c.1).1) (fun r ↦ hdiag r.1)
  have hnum := permanent_le_gammaFn (M_sub := A.submatrix
      ((insert i S).orderEmbOfFin (Finset.card_insert_of_notMem hi))
      ((insert j S).orderEmbOfFin (Finset.card_insert_of_notMem hj)))
    (Fintype.card_fin (S.card + 1)) fun r c ↦ hA _ _
  rw [div_le_iff₀ (zero_lt_one.trans_le hden)]
  exact (hnum.trans_eq (mul_one _).symm).trans
    (mul_le_mul_of_nonneg_left hden (gammaFn_nonneg (zero_le_one.trans hM) (S.card + 1)))

/-- Principal-erase form of the permanent ratio bound: for `i₀ ∈ S`, entries in `[0, M]`, and unit
diagonal on `S.erase i₀`, `per(A(S, S)) / per(A(S \ {i₀}, S \ {i₀})) ≤ gammaFn S.card M`. -/
theorem permanent_submatrix_erase_div_le_gammaFn {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {M : ℝ}
    (S : Finset (Fin n)) {i₀ : Fin n} (hi₀ : i₀ ∈ S)
    (hA : ∀ r c, 0 ≤ A r c ∧ A r c ≤ M) (hdiag : ∀ r ∈ S.erase i₀, A r r = 1) :
    (A.submatrix (Subtype.val : S → Fin n) Subtype.val).permanent /
      (A.submatrix (Subtype.val : ↥(S.erase i₀) → Fin n) Subtype.val).permanent ≤
      gammaFn S.card M := by
  have hM0 : 0 ≤ M := (hA i₀ i₀).1.trans (hA i₀ i₀).2
  have hcard : S.card = (S.erase i₀).card + 1 := (Finset.card_erase_add_one hi₀).symm
  have hden : 1 ≤ (A.submatrix (Subtype.val : ↥(S.erase i₀) → Fin n) Subtype.val).permanent :=
    one_le_permanent_of_diag_eq_one (fun r c ↦ (hA r.1 c.1).1) (fun r ↦ hdiag r.1 r.2)
  have hnum : (A.submatrix (Subtype.val : S → Fin n) Subtype.val).permanent ≤
      gammaFn ((S.erase i₀).card + 1) M :=
    permanent_le_gammaFn ((Fintype.card_coe S).trans hcard) fun r c ↦ hA r.1 c.1
  rw [hcard, div_le_iff₀ (zero_lt_one.trans_le hden)]
  exact (hnum.trans_eq (mul_one _).symm).trans
    (mul_le_mul_of_nonneg_left hden (gammaFn_nonneg hM0 _))

end PermanentRatio

/-! ### 3. Inductive Cycle-Sum Ratio Bound -/

section CycleRatioBound

private lemma permanent_smul_matrix {α : Type*} [Fintype α] [DecidableEq α]
    (c : ℝ) (N : Matrix α α ℝ) :
    (Matrix.of fun i j : α ↦ c * N i j).permanent = c ^ Fintype.card α * N.permanent := by
  rw [Matrix.permanent, Matrix.permanent, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Matrix.of_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

private lemma one_le_permProcessIter_submatrix_permanent {n : ℕ} (s : ℕ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ r c, 0 ≤ A r c)
    {T : Finset (Fin n)} (hdiag : ∀ r ∈ T, A r r = 1) :
    1 ≤ ((permProcessIter A s).submatrix (Subtype.val : ↥T → Fin n) Subtype.val).permanent := by
  calc
    (1 : ℝ) ≤ ∏ r : ↥T, (permProcessIter A s) r.1 r.1 :=
      Finset.one_le_prod₀ fun r _ ↦ by
        rw [← hdiag r.1 r.2]; exact le_permProcessIter_of_nonneg hA s r.1 r.1
    _ ≤ ((permProcessIter A s).submatrix (Subtype.val : ↥T → Fin n) Subtype.val).permanent :=
      prod_diag_le_permanent_of_nonneg fun (r c : ↥T) ↦ permProcessIter_nonneg hA s r.1 c.1

private def subtypeNeEquivErase {α : Type*} [DecidableEq α] (S : Finset α)
    {i₀ : α} (hi₀ : i₀ ∈ S) : {x : ↥S // x ≠ ⟨i₀, hi₀⟩} ≃ ↥(S.erase i₀) where
  toFun x := ⟨x.1.1, Finset.mem_erase.mpr ⟨fun h ↦ x.2 (Subtype.ext h), x.1.2⟩⟩
  invFun y := ⟨⟨y.1, Finset.mem_of_mem_erase y.2⟩,
    fun h ↦ (Finset.ne_of_mem_erase y.2) (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def optionFinsetEquivInsert {α : Type*} [DecidableEq α] {p : α} {T : Finset α}
    (hp : p ∉ T) : Option ↥T ≃ ↥(insert p T) where
  toFun
    | none => ⟨p, Finset.mem_insert_self p T⟩
    | some x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩
  invFun y := if hy : y.1 = p then none else some ⟨y.1, (Finset.mem_insert.mp y.2).resolve_left hy⟩
  left_inv
    | none => by simp
    | some x => by
      have hne : x.1 ≠ p := fun h ↦ hp (h ▸ x.2)
      simp [hne]
  right_inv y := by
    by_cases hy : y.1 = p
    · exact Subtype.ext (by simp [hy])
    · exact Subtype.ext (by simp [hy])

private def optionNeEquivInsertErase {α : Type*} [DecidableEq α] {p i₀ : α} {S : Finset α}
    (hp : p ∉ S) (hi₀ : i₀ ∈ S) :
    Option {x : ↥S // x ≠ ⟨i₀, hi₀⟩} ≃ ↥((insert p S).erase i₀) :=
  have hp_ne : p ≠ i₀ := fun h ↦ hp (h ▸ hi₀)
  have hp_er : p ∉ S.erase i₀ := fun h ↦ hp (Finset.mem_of_mem_erase h)
  have hins : insert p (S.erase i₀) = (insert p S).erase i₀ :=
    (Finset.erase_insert_of_ne hp_ne).symm
  ((Equiv.optionCongr (subtypeNeEquivErase S hi₀)).trans (optionFinsetEquivInsert hp_er)).trans
    { toFun := fun y ↦ ⟨y.1, hins ▸ y.2⟩
      invFun := fun y ↦ ⟨y.1, hins.symm ▸ y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private def finsetSubtypeMapEquiv {α : Type*} {S : Finset α} (X : Finset ↥S) :
    ↥X ≃ ↥(X.map ⟨Subtype.val, Subtype.val_injective⟩) where
  toFun x := ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
  invFun y :=
    have hS : y.1 ∈ S := by
      rcases Finset.mem_map.mp y.2 with ⟨x, _, hEq⟩
      exact hEq ▸ x.2
    ⟨⟨y.1, hS⟩, by
      rcases Finset.mem_map.mp y.2 with ⟨x, hx, hEq⟩
      exact (Subtype.ext hEq : x = ⟨y.1, hS⟩) ▸ hx⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma cycleSum_option_subset_le {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ)
    {p i₀ : Fin n} {S : Finset (Fin n)} (hp : p ∉ S) (hi₀ : i₀ ∈ S)
    {C : ℝ} (X : Finset ↥S) (hiX : ⟨i₀, hi₀⟩ ∈ X)
    (hIH : let X' := X.map ⟨Subtype.val, Subtype.val_injective⟩
      cycleSum (B.submatrix (Subtype.val : ↥(insert p X') → Fin n) Subtype.val) ≤
        C * (B.submatrix
          (Subtype.val : ↥((insert p X').erase i₀) → Fin n) Subtype.val).permanent) :
    let M_opt : Matrix (Option ↥S) (Option ↥S) ℝ :=
      B.submatrix (Option.elim' p Subtype.val) (Option.elim' p Subtype.val)
    cycleSum (M_opt.submatrix (Option.map Subtype.val : Option ↥X → Option ↥S)
        (Option.map Subtype.val)) ≤
      C * (M_opt.submatrix (Option.map (fun x : {x : ↥X // x.1 ≠ ⟨i₀, hi₀⟩} ↦ x.1.1))
        (Option.map (fun x : {x : ↥X // x.1 ≠ ⟨i₀, hi₀⟩} ↦ x.1.1))).permanent := by
  intro M_opt
  let X' : Finset (Fin n) := X.map ⟨Subtype.val, Subtype.val_injective⟩
  have hpX' : p ∉ X' := fun hm ↦ by
    rcases Finset.mem_map.mp hm with ⟨x, _, hEq⟩; exact hp (hEq ▸ x.2)
  have hi₀X' : i₀ ∈ X' := Finset.mem_map.mpr ⟨⟨i₀, hi₀⟩, hiX, rfl⟩
  let eC : Option ↥X ≃ ↥(insert p X') :=
    (Equiv.optionCongr (finsetSubtypeMapEquiv X)).trans (optionFinsetEquivInsert hpX')
  have hC_eq : M_opt.submatrix (Option.map Subtype.val : Option ↥X → Option ↥S)
      (Option.map Subtype.val) =
      (B.submatrix (Subtype.val : ↥(insert p X') → Fin n) Subtype.val).submatrix eC eC := by
    ext o₁ o₂; cases o₁ <;> cases o₂ <;> rfl
  let eNe : {x : ↥X // x.1 ≠ ⟨i₀, hi₀⟩} ≃ {y : ↥X' // y ≠ ⟨i₀, hi₀X'⟩} :=
    { toFun := fun x ↦ ⟨finsetSubtypeMapEquiv X x.1, fun h ↦ by
        have hv : x.1.1.1 = i₀ := congrArg Subtype.val h
        exact x.2 (Subtype.ext hv)⟩
      invFun := fun y ↦ ⟨(finsetSubtypeMapEquiv X).symm y.1, fun h ↦ by
        have hv : y.1.1 = i₀ := congrArg Subtype.val h
        exact y.2 (Subtype.ext hv)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eP : Option {x : ↥X // x.1 ≠ ⟨i₀, hi₀⟩} ≃ ↥((insert p X').erase i₀) :=
    (Equiv.optionCongr eNe).trans (optionNeEquivInsertErase hpX' hi₀X')
  have hP_eq : M_opt.submatrix (Option.map (fun x : {x : ↥X // x.1 ≠ ⟨i₀, hi₀⟩} ↦ x.1.1))
      (Option.map (fun x : {x : ↥X // x.1 ≠ ⟨i₀, hi₀⟩} ↦ x.1.1)) =
      (B.submatrix (Subtype.val : ↥((insert p X').erase i₀) → Fin n)
        Subtype.val).submatrix eP eP := by
    ext o₁ o₂; cases o₁ <;> cases o₂ <;> rfl
  rw [hC_eq, cycleSum_submatrix_equiv, hP_eq, Matrix.permanent_submatrix_equiv_block_diagonal]
  exact hIH

private lemma cycleSum_option_schurRatio_step {n s : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA0 : ∀ r c, 0 ≤ A r c) {M : ℝ} (hM : 1 ≤ M)
    (S : Finset (Fin n)) {p i₀ : Fin n} (hp_eq : p.1 = s) (hp_not : p ∉ S) (hi₀ : i₀ ∈ S)
    (hS : ∀ r ∈ S, s + 1 ≤ r.1)
    (hdiag : ∀ r : Fin n, r.1 < s + 1 ∨ r ∈ S.erase i₀ → A r r = 1)
    (ih_mul : ∀ (T : Finset (Fin n)), i₀ ∈ T →
      (∀ r ∈ T, s ≤ r.1) → (∀ r : Fin n, r.1 < s ∨ r ∈ T.erase i₀ → A r r = 1) →
      cycleSum ((permProcessIter A s).submatrix (Subtype.val : ↥T → Fin n) Subtype.val) ≤
        boundFn M n T.card (s + 1) *
          ((permProcessIter A s).submatrix
            (Subtype.val : ↥(T.erase i₀) → Fin n) Subtype.val).permanent) :
    let B := permProcessIter A s
    let i₀_S : ↥S := ⟨i₀, hi₀⟩
    let M_opt : Matrix (Option ↥S) (Option ↥S) ℝ :=
      B.submatrix (Option.elim' p Subtype.val) (Option.elim' p Subtype.val)
    ∑ σ ∈ Finset.univ.filter Equiv.Perm.IsFullCycle,
        ∏ i : ↥S, (M_opt none none * M_opt (some i) (some (σ i)) +
          M_opt (some i) none * M_opt none (some (σ i))) ≤
      (boundFn M n S.card (s + 1) + boundFn M n (S.card + 1) (s + 1)) *
        (M_opt none none * (Matrix.of fun i j : {x : ↥S // x ≠ i₀_S} ↦
          M_opt none none * M_opt (some i.1) (some j.1) +
            M_opt (some i.1) none * M_opt none (some j.1)).permanent) := by
  intro B i₀_S M_opt
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hB_nn : ∀ r c, 0 ≤ B r c := fun r c ↦ permProcessIter_nonneg hA0 s r c
  have hp_diag : A p p = 1 := hdiag p (Or.inl (by omega))
  let C_even := boundFn M n S.card (s + 1)
  let C_odd := boundFn M n (S.card + 1) (s + 1)
  have h0 : cycleSum (M_opt.submatrix some some) ≤
      C_even * (M_opt.submatrix (some ∘ (Subtype.val : {x : ↥S // x ≠ i₀_S} → ↥S))
        (some ∘ Subtype.val)).permanent := by
    have hsub : M_opt.submatrix (some ∘ (Subtype.val : {x : ↥S // x ≠ i₀_S} → ↥S))
        (some ∘ Subtype.val) =
        (B.submatrix (Subtype.val : ↥(S.erase i₀) → Fin n) Subtype.val).submatrix
          (subtypeNeEquivErase S hi₀) (subtypeNeEquivErase S hi₀) := rfl
    rw [hsub, Matrix.permanent_submatrix_equiv_block_diagonal]
    exact ih_mul S hi₀ (fun r hr ↦ Nat.le_of_succ_le (hS r hr)) fun r hr ↦
      hdiag r (hr.imp (fun h ↦ by omega) id)
  have h1 : cycleSum M_opt ≤
      C_odd * (M_opt.submatrix (Option.map (Subtype.val : {x : ↥S // x ≠ i₀_S} → ↥S))
        (Option.map Subtype.val)).permanent := by
    let e₁ := optionFinsetEquivInsert hp_not
    let e₁' := optionNeEquivInsertErase hp_not hi₀
    have hM1 : M_opt =
        (B.submatrix (Subtype.val : ↥(insert p S) → Fin n) Subtype.val).submatrix e₁ e₁ := by
      ext o₁ o₂; cases o₁ <;> cases o₂ <;> rfl
    have hP1 : M_opt.submatrix (Option.map (Subtype.val : {x : ↥S // x ≠ i₀_S} → ↥S))
        (Option.map Subtype.val) =
        (B.submatrix (Subtype.val : ↥((insert p S).erase i₀) → Fin n) Subtype.val).submatrix
          e₁' e₁' := by ext o₁ o₂; cases o₁ <;> cases o₂ <;> rfl
    rw [hP1, Matrix.permanent_submatrix_equiv_block_diagonal, hM1, cycleSum_submatrix_equiv]
    have hcard1 : (insert p S).card = S.card + 1 := Finset.card_insert_of_notMem hp_not
    simpa only [C_odd, hcard1] using ih_mul (insert p S) (Finset.mem_insert_of_mem hi₀)
      (fun r hr ↦ by
        rcases Finset.mem_insert.mp hr with rfl | hrS
        · exact hp_eq.ge
        · exact Nat.le_of_succ_le (hS r hrS))
      (fun r hr ↦ by
        rcases hr with hlt | hmem
        · exact hdiag r (Or.inl (by omega))
        · rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hmem) with rfl | hrS
          · exact hp_diag
          · exact hdiag r (Or.inr (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hmem, hrS⟩)))
  have h2e : ∀ X : Finset ↥S, i₀_S ∈ X → X.card < Fintype.card ↥S →
      cycleSum (M_opt.submatrix (Option.map Subtype.val : Option ↥X → Option ↥S)
        (Option.map Subtype.val)) ≤
        C_even * (M_opt.submatrix (Option.map (fun x : {x : ↥X // x.1 ≠ i₀_S} ↦ x.1.1))
          (Option.map (fun x : {x : ↥X // x.1 ≠ i₀_S} ↦ x.1.1))).permanent := by
    intro X hiX hXlt
    let X' : Finset (Fin n) := X.map ⟨Subtype.val, Subtype.val_injective⟩
    have hpX' : p ∉ X' := fun hm ↦ by
      rcases Finset.mem_map.mp hm with ⟨x, _, hEq⟩; exact hp_not (hEq ▸ x.2)
    have hi₀X' : i₀ ∈ X' := Finset.mem_map.mpr ⟨i₀_S, hiX, rfl⟩
    have hcardT : (insert p X').card ≤ S.card := by
      rw [Finset.card_insert_of_notMem hpX', Finset.card_map]
      rw [Fintype.card_coe] at hXlt; omega
    refine cycleSum_option_subset_le B hp_not hi₀ X hiX ?_
    have hTd : ∀ r ∈ (insert p X').erase i₀, A r r = 1 := fun r hr ↦ by
      rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hr) with rfl | hrX'
      · exact hp_diag
      · rcases Finset.mem_map.mp hrX' with ⟨x, _, rfl⟩
        exact hdiag x.1 (Or.inr (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hr, x.2⟩))
    have hT := ih_mul (insert p X') (Finset.mem_insert_of_mem hi₀X')
      (fun r hr ↦ by
        rcases Finset.mem_insert.mp hr with rfl | hrX'
        · exact hp_eq.ge
        · rcases Finset.mem_map.mp hrX' with ⟨x, _, rfl⟩
          exact Nat.le_of_succ_le (hS x.1 x.2))
      (fun r hr ↦ hr.elim (fun hlt ↦ hdiag r (Or.inl (by omega))) (hTd r))
    have hperm_nn : 0 ≤ (B.submatrix
        (Subtype.val : ↥((insert p X').erase i₀) → Fin n) Subtype.val).permanent :=
      zero_le_one.trans (one_le_permProcessIter_submatrix_permanent s hA0 hTd)
    exact hT.trans (mul_le_mul_of_nonneg_right (boundFn_mono_k hM n hcardT (s + 1)) hperm_nn)
  have h2o : ∀ X : Finset ↥S, i₀_S ∈ X → X.card < Fintype.card ↥S →
      cycleSum (M_opt.submatrix (Option.map Subtype.val : Option ↥X → Option ↥S)
        (Option.map Subtype.val)) ≤
        C_odd * (M_opt.submatrix (Option.map (fun x : {x : ↥X // x.1 ≠ i₀_S} ↦ x.1.1))
          (Option.map (fun x : {x : ↥X // x.1 ≠ i₀_S} ↦ x.1.1))).permanent := fun X hiX hXlt ↦ by
    have hperm_nn : 0 ≤ (M_opt.submatrix (Option.map (fun x : {x : ↥X // x.1 ≠ i₀_S} ↦ x.1.1))
        (Option.map (fun x : {x : ↥X // x.1 ≠ i₀_S} ↦ x.1.1))).permanent := by
      rw [Matrix.permanent]
      exact Finset.sum_nonneg fun σ _ ↦ Finset.prod_nonneg fun i _ ↦ hB_nn _ _
    exact (h2e X hiX hXlt).trans
      (mul_le_mul_of_nonneg_right (boundFn_mono_k hM n (Nat.le_succ S.card) (s + 1)) hperm_nn)
  exact cycleSum_schurRatio_le i₀_S M_opt (fun _ _ ↦ hB_nn _ _)
    (boundFn_nonneg hM0 n S.card (s + 1)) (boundFn_nonneg hM0 n (S.card + 1) (s + 1)) h0 h1 h2e h2o

/-- **Generalized Cycle-Sum Ratio Bound**: after `s` steps of the Permanent Process on an `n × n`
matrix `A` with entries in `[0, M]` (`1 ≤ M`), for any `S ⊆ Fin n` with `i₀ ∈ S`,
`∀ r ∈ S, s ≤ r.1`, and `∀ r, r.1 < s ∨ r ∈ S.erase i₀ → A r r = 1`, the ratio of `cycleSum` on `S`
to the permanent on `S.erase i₀` is at most `boundFn M n S.card (s + 1)`. -/
theorem cycleSum_permProcessIter_div_le_boundFn_gen {n : ℕ} (s : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) {M : ℝ} (hM : 1 ≤ M)
    (hA : ∀ r c, 0 ≤ A r c ∧ A r c ≤ M)
    (S : Finset (Fin n)) {i₀ : Fin n} (hi₀ : i₀ ∈ S)
    (hS : ∀ r ∈ S, s ≤ r.1)
    (hdiag : ∀ r : Fin n, r.1 < s ∨ r ∈ S.erase i₀ → A r r = 1) :
    cycleSum ((permProcessIter A s).submatrix (Subtype.val : S → Fin n) Subtype.val) /
      ((permProcessIter A s).submatrix (Subtype.val : ↥(S.erase i₀) → Fin n) Subtype.val).permanent
      ≤ boundFn M n S.card (s + 1) := by
  have hA0 : ∀ r c, 0 ≤ A r c := fun r c ↦ (hA r c).1
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  induction s generalizing S with
  | zero =>
    rw [permProcessIter_zero]
    have hden : 1 ≤ (A.submatrix (Subtype.val : ↥(S.erase i₀) → Fin n) Subtype.val).permanent :=
      one_le_permanent_of_diag_eq_one (fun r c ↦ hA0 r.1 c.1) (fun r ↦ hdiag r.1 (Or.inr r.2))
    have h1 : cycleSum (A.submatrix (Subtype.val : S → Fin n) Subtype.val) /
        (A.submatrix (Subtype.val : ↥(S.erase i₀) → Fin n) Subtype.val).permanent ≤
        (A.submatrix (Subtype.val : S → Fin n) Subtype.val).permanent /
          (A.submatrix (Subtype.val : ↥(S.erase i₀) → Fin n) Subtype.val).permanent :=
      div_le_div_of_nonneg_right (cycleSum_le_permanent fun r c ↦ hA0 r.1 c.1)
        (zero_le_one.trans hden)
    have h2 := permanent_submatrix_erase_div_le_gammaFn A S hi₀ hA fun r hr ↦ hdiag r (Or.inr hr)
    have hcard_le : S.card ≤ n := by simpa using S.card_le_univ
    have h3 : gammaFn S.card M ≤ boundFn M n S.card 1 := by
      calc
        gammaFn S.card M ≤ gammaFn n M * 1 := by rw [mul_one]; exact gammaFn_mono_n hM hcard_le
        _ ≤ gammaFn n M * M ^ S.card :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hM) (gammaFn_nonneg hM0 n)
        _ = boundFn M n S.card 1 := by rw [boundFn_one_right, gammaFn_def]
    exact (h1.trans h2).trans h3
  | succ s ih =>
    have hsn : s < n := by have := hS i₀ hi₀; omega
    let p : Fin n := ⟨s, hsn⟩
    have hp_not : p ∉ S := fun hp ↦ by have := hS p hp; dsimp [p] at this; omega
    let B := permProcessIter A s
    let B' := permProcessIter A (s + 1)
    have hp_diag : A p p = 1 := hdiag p (Or.inl (by dsimp [p]; omega))
    have hBpp_pos : 0 < B p p :=
      zero_lt_one.trans_le (hp_diag ▸ le_permProcessIter_of_nonneg hA0 s p p)
    let i₀_S : ↥S := ⟨i₀, hi₀⟩
    let M_opt : Matrix (Option ↥S) (Option ↥S) ℝ :=
      B.submatrix (Option.elim' p Subtype.val) (Option.elim' p Subtype.val)
    have hschur := cycleSum_option_schurRatio_step A hA0 hM S rfl hp_not hi₀ hS hdiag
      fun T hiT hTs hTd ↦ (div_le_iff₀ (zero_lt_one.trans_le
        (one_le_permProcessIter_submatrix_permanent s hA0 fun r hr ↦ hTd r (Or.inr hr)))).mp
        (ih T hiT hTs hTd)
    have hstep_entry : ∀ u v : ↥S,
        M_opt none none * M_opt (some u) (some v) + M_opt (some u) none * M_opt none (some v) =
          B p p * B' u.1 v.1 := fun u v ↦ by
      have hu : s < u.1.1 := by have := hS u.1 u.2; omega
      have hv : s < v.1.1 := by have := hS v.1 v.2; omega
      have hupd : B' u.1 v.1 = B u.1 v.1 + (B u.1 p * B p v.1) / B p p := by
        change permProcessIter A (s + 1) u.1 v.1 = _
        rw [permProcessIter_succ, permProcessStep_apply_of_gt hsn _ hu hv]
      change B p p * B u.1 v.1 + B u.1 p * B p v.1 = B p p * B' u.1 v.1
      rw [hupd, mul_add, mul_div_cancel₀ _ hBpp_pos.ne']
    have hlhs : (∑ σ ∈ Finset.univ.filter Equiv.Perm.IsFullCycle,
          ∏ i : ↥S, (M_opt none none * M_opt (some i) (some (σ i)) +
            M_opt (some i) none * M_opt none (some (σ i)))) =
        B p p ^ S.card * cycleSum (B'.submatrix (Subtype.val : ↥S → Fin n) Subtype.val) := by
      simp_rw [hstep_entry, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_coe]
      rw [← Finset.mul_sum, cycleSum_def]; rfl
    have hrhs : (boundFn M n S.card (s + 1) + boundFn M n (S.card + 1) (s + 1)) *
          (M_opt none none * (Matrix.of fun i j : {x : ↥S // x ≠ i₀_S} ↦
            M_opt none none * M_opt (some i.1) (some j.1) +
              M_opt (some i.1) none * M_opt none (some j.1)).permanent) =
        B p p ^ S.card * (boundFn M n S.card (s + 2) *
          (B'.submatrix (Subtype.val : ↥(S.erase i₀) → Fin n) Subtype.val).permanent) := by
      let N_sub : Matrix {x : ↥S // x ≠ i₀_S} {x : ↥S // x ≠ i₀_S} ℝ :=
        B'.submatrix (fun x ↦ x.1.1) (fun x ↦ x.1.1)
      have hmat : (Matrix.of fun i j : {x : ↥S // x ≠ i₀_S} ↦
          M_opt none none * M_opt (some i.1) (some j.1) +
            M_opt (some i.1) none * M_opt none (some j.1)) =
          Matrix.of fun i j ↦ B p p * N_sub i j := by
        ext i j; exact hstep_entry i.1 j.1
      have hcard_ne : Fintype.card {x : ↥S // x ≠ i₀_S} = (S.erase i₀).card :=
        (Fintype.card_congr (subtypeNeEquivErase S hi₀)).trans (Fintype.card_coe _)
      have hpe : N_sub.permanent =
          (B'.submatrix (Subtype.val : ↥(S.erase i₀) → Fin n) Subtype.val).permanent := by
        have heq : N_sub =
            (B'.submatrix (Subtype.val : ↥(S.erase i₀) → Fin n) Subtype.val).submatrix
              (subtypeNeEquivErase S hi₀) (subtypeNeEquivErase S hi₀) := rfl
        rw [heq, Matrix.permanent_submatrix_equiv_block_diagonal]
      have hpow : B p p * B p p ^ (S.erase i₀).card = B p p ^ S.card := by
        rw [← pow_succ', Finset.card_erase_add_one hi₀]
      have hM00 : M_opt none none = B p p := rfl
      rw [hmat, permanent_smul_matrix (B p p) N_sub, hcard_ne, hpe, hM00,
        boundFn_add_succ M n S.card (Nat.succ_pos s), ← mul_assoc (B p p), hpow]
      ring
    dsimp only at hschur
    rw [hlhs, hrhs] at hschur
    have hmul := le_of_mul_le_mul_left hschur (pow_pos hBpp_pos S.card)
    have hden' : 0 < (B'.submatrix (Subtype.val : ↥(S.erase i₀) → Fin n) Subtype.val).permanent :=
      zero_lt_one.trans_le
        (one_le_permProcessIter_submatrix_permanent (s + 1) hA0 fun r hr ↦ hdiag r (Or.inr hr))
    exact (div_le_iff₀ hden').mpr hmul

/-- Specialization of `cycleSum_permProcessIter_div_le_boundFn_gen` when `A` has unit diagonal
everywhere and `∀ r ∈ S, s ≤ r.1`. -/
theorem cycleSum_permProcessIter_div_le_boundFn_ge {n : ℕ} (s : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) {M : ℝ} (hM : 1 ≤ M)
    (hdiag : ∀ r, A r r = 1) (hA : ∀ r c, 0 ≤ A r c ∧ A r c ≤ M)
    (S : Finset (Fin n)) {i₀ : Fin n} (hi₀ : i₀ ∈ S) (hS : ∀ r ∈ S, s ≤ r.1) :
    cycleSum ((permProcessIter A s).submatrix (Subtype.val : S → Fin n) Subtype.val) /
      ((permProcessIter A s).submatrix (Subtype.val : ↥(S.erase i₀) → Fin n) Subtype.val).permanent
      ≤ boundFn M n S.card (s + 1) :=
  cycleSum_permProcessIter_div_le_boundFn_gen s A hM hA S hi₀ hS fun r _ ↦ hdiag r

/-- **Cycle-Sum Ratio Bound** (`A^{(t)} = permProcessIter A (t - 1)` for `1 ≤ t`): for an `n × n`
matrix `A` with unit diagonal and entries in `[0, M]` (`1 ≤ M`), any `S ⊆ Fin n` with
`∀ r ∈ S, t ≤ r.1` (corresponding to `S ⊆ {t + 1, ..., n}` in 1-indexed notation), and `i₀ ∈ S`,
the ratio of the full-cycle sum on `S` to the permanent on `S.erase i₀` is at most
`boundFn M n S.card t`. -/
theorem cycleSum_permProcessIter_div_le_boundFn {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {M : ℝ} (hM : 1 ≤ M)
    (hdiag : ∀ r, A r r = 1) (hA : ∀ r c, 0 ≤ A r c ∧ A r c ≤ M)
    {t : ℕ} (ht : 1 ≤ t) (S : Finset (Fin n)) {i₀ : Fin n} (hi₀ : i₀ ∈ S)
    (hS : ∀ r ∈ S, t ≤ r.1) :
    cycleSum ((permProcessIter A (t - 1)).submatrix (Subtype.val : S → Fin n) Subtype.val) /
      ((permProcessIter A (t - 1)).submatrix
        (Subtype.val : ↥(S.erase i₀) → Fin n) Subtype.val).permanent ≤
      boundFn M n S.card t := by
  have h := cycleSum_permProcessIter_div_le_boundFn_ge (t - 1) A hM hdiag hA S hi₀
    fun r hr ↦ Nat.sub_le_of_le_add (le_trans (hS r hr) (Nat.le_succ _))
  rwa [Nat.sub_add_cancel ht] at h

end CycleRatioBound

/-! ### 4. Entry Boundedness of the Permanent Process -/

section EntryBoundedness

private lemma cycleSum_pair_eq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {p i : Fin n} (hne : p ≠ i) :
    cycleSum (B.submatrix (Subtype.val : ↥({p, i} : Finset (Fin n)) → Fin n) Subtype.val) =
      B i p * B p i := by
  let S : Finset (Fin n) := {p, i}
  let p' : ↥S := ⟨p, by simp [S]⟩
  let i' : ↥S := ⟨i, by simp [S]⟩
  have hne' : p' ≠ i' := fun h ↦ hne (congrArg Subtype.val h)
  have hmem : ∀ x : ↥S, x = p' ∨ x = i' := fun ⟨r, hr⟩ ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
  let τ : Equiv.Perm ↥S := Equiv.swap p' i'
  have hτ : Equiv.Perm.IsFullCycle τ :=
    Equiv.Perm.isFullCycle_iff_forall_exists_pow_apply_eq.mpr fun x y ↦ by
      rcases hmem x with rfl | rfl <;> rcases hmem y with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, by simp [τ]⟩
      · exact ⟨1, by simp [τ]⟩
      · exact ⟨0, rfl⟩
  have hflt : Finset.univ.filter (Equiv.Perm.IsFullCycle (α := ↥S)) = {τ} := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hσ ↦ Equiv.ext fun x ↦ ?_, fun hEq ↦ hEq ▸ hτ⟩
    have hsp : σ p' = i' := (hmem (σ p')).resolve_left fun hp0 ↦ by
      have hfix : ∀ k : ℕ, (σ ^ k) p' = p' := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ihk => rw [pow_succ', Equiv.Perm.mul_apply, ihk, hp0]
      obtain ⟨k, hk⟩ := Equiv.Perm.isFullCycle_iff_forall_exists_pow_apply_eq.mp hσ p' i'
      exact hne' (hfix k ▸ hk)
    have hsi : σ i' = p' :=
      (hmem (σ i')).resolve_right fun hi0 ↦ hne' (σ.injective (hsp.trans hi0.symm))
    rcases hmem x with rfl | rfl <;> simp [τ, hsp, hsi]
  have huniv : (Finset.univ : Finset ↥S) = {p', i'} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hmem x
  change cycleSum (B.submatrix (Subtype.val : ↥S → Fin n) Subtype.val) = B i p * B p i
  rw [cycleSum_def, hflt, Finset.sum_singleton, huniv, Finset.prod_pair hne']
  simp [τ, p', i', mul_comm]

private lemma pivot_update_le_boundFn_two {n s : ℕ}
    (M_in : Matrix (Fin n) (Fin n) ℝ) {M : ℝ} (hM : 1 ≤ M)
    (hM_in : ∀ r c, 0 ≤ M_in r c ∧ M_in r c ≤ M)
    (p i : Fin n) (hp : p.1 = s) (hi : s + 1 ≤ i.1)
    (hdiag : ∀ r : Fin n, r.1 < s + 1 → M_in r r = 1) :
    (permProcessIter M_in s i p * permProcessIter M_in s p i) /
      permProcessIter M_in s p p ≤ boundFn M n 2 (s + 1) := by
  have hne : p ≠ i := fun h ↦ by have := congrArg Fin.val h; omega
  let S : Finset (Fin n) := {p, i}
  have herase : S.erase i = {p} := by
    ext r; simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hri, h⟩ ↦ h.resolve_right hri, ?_⟩
    rintro rfl; exact ⟨hne, Or.inl rfl⟩
  have hgen := cycleSum_permProcessIter_div_le_boundFn_gen s M_in hM hM_in S (by simp [S] : i ∈ S)
    (fun r hr ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> omega)
    (fun r hr ↦ hr.elim (fun _ ↦ hdiag r (by omega)) fun hmem ↦ by
      have hrp : r = p := Finset.mem_singleton.mp (herase ▸ hmem)
      rw [hrp]; exact hdiag p (by omega))
  have hsub : Subsingleton ↥(S.erase i) := ⟨fun a b ↦ Subtype.ext (by
    have ha : a.1 = p := Finset.mem_singleton.mp (herase ▸ a.2)
    have hb : b.1 = p := Finset.mem_singleton.mp (herase ▸ b.2)
    exact ha.trans hb.symm)⟩
  have hden_eq : ((permProcessIter M_in s).submatrix
      (Subtype.val : ↥(S.erase i) → Fin n) Subtype.val).permanent = permProcessIter M_in s p p :=
    Matrix.permanent_eq_elem_of_subsingleton _ (⟨p, by simp [herase]⟩ : ↥(S.erase i))
  rwa [Finset.card_pair hne, hden_eq, cycleSum_pair_eq (permProcessIter M_in s) hne] at hgen

/-- **Entry Boundedness (0-indexed iterate form)**: for an `n × n` matrix `A` with unit diagonal and
entries in `[0, M]` (`1 ≤ M`), every entry `(i, j)` with `s ≤ min i.1 j.1` satisfies
`permProcessIter A s i j ≤ boundFn M n 1 (s + 1)`. -/
theorem permProcessIter_apply_le_boundFn_succ {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {M : ℝ} (hM : 1 ≤ M)
    (hdiag : ∀ r, A r r = 1) (hA : ∀ r c, 0 ≤ A r c ∧ A r c ≤ M)
    {s : ℕ} {i j : Fin n} (hij : s ≤ min i.1 j.1) :
    permProcessIter A s i j ≤ boundFn M n 1 (s + 1) := by
  induction s with
  | zero =>
    rw [permProcessIter_zero, boundFn_apply_one]
    simp only [Nat.sub_self, pow_zero, mul_one]
    have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos n)
    have hpow : M ≤ M ^ (n + 1) := by simpa using pow_le_pow_right₀ hM (by omega : 1 ≤ n + 1)
    calc
      A i j ≤ 1 * M := by rw [one_mul]; exact (hA i j).2
      _ ≤ (n.factorial : ℝ) * M ^ (n + 1) :=
        mul_le_mul hfac hpow (zero_le_one.trans hM) (Nat.cast_nonneg _)
  | succ s ih =>
    have hi : s + 1 ≤ i.1 := hij.trans (Nat.min_le_left _ _)
    have hj : s + 1 ≤ j.1 := hij.trans (Nat.min_le_right _ _)
    have hsn : s < n := by omega
    let p : Fin n := ⟨s, hsn⟩
    rw [permProcessIter_succ, permProcessStep_apply_of_gt hsn _ (by omega) (by omega)]
    have h1 : permProcessIter A s i j ≤ boundFn M n 1 (s + 1) := ih (Nat.le_of_succ_le hij)
    have h2 : (permProcessIter A s i p * permProcessIter A s p j) / permProcessIter A s p p ≤
        boundFn M n 2 (s + 1) := by
      by_cases heq : i = j
      · subst heq
        exact pivot_update_le_boundFn_two A hM hA p i rfl hi (fun r _ ↦ hdiag r)
      · let A' : Matrix (Fin n) (Fin n) ℝ := A.submatrix id (Equiv.swap i j)
        have hfix : ∀ q : Fin n, q.1 < s + 1 → Equiv.swap i j q = q := fun q hq ↦
          Equiv.swap_apply_of_ne_of_ne (fun h ↦ by subst h; omega) (fun h ↦ by subst h; omega)
        have hcol : permProcessIter A' s = (permProcessIter A s).submatrix id (Equiv.swap i j) :=
          permProcessIter_submatrix_col_equiv A (Equiv.swap i j) fun q hq ↦
            hfix q (Nat.lt_succ_of_lt hq)
        have hp_fix : Equiv.swap i j p = p := hfix p (by dsimp [p]; omega)
        have hterm : (permProcessIter A s i p * permProcessIter A s p j) / permProcessIter A s p p =
            (permProcessIter A' s i p * permProcessIter A' s p i) / permProcessIter A' s p p := by
          rw [hcol]; simp [Matrix.submatrix_apply, hp_fix, Equiv.swap_apply_left]
        rw [hterm]
        exact pivot_update_le_boundFn_two A' hM (fun r c ↦ hA r (Equiv.swap i j c)) p i rfl hi
          fun r hr ↦ by change A r (Equiv.swap i j r) = 1; rw [hfix r hr, hdiag r]
    calc
      permProcessIter A s i j +
          (permProcessIter A s i p * permProcessIter A s p j) / permProcessIter A s p p
          ≤ boundFn M n 1 (s + 1) + boundFn M n 2 (s + 1) := add_le_add h1 h2
      _ = boundFn M n 1 (s + 2) := boundFn_add_succ M n 1 (Nat.succ_pos s)

/-- **Entry Boundedness (1-indexed step form)**: for an `n × n` matrix `A` with unit diagonal and
entries in `[0, M]` (`1 ≤ M`), and any `1 ≤ t` with `t - 1 ≤ min i.1 j.1` (corresponding to
`t ≤ min(i, j)` in 1-indexed notation), entry `(i, j)` of `A^{(t)} = permProcessIter A (t - 1)` is
at most `boundFn M n 1 t = n! * M ^ (n + 1) * (M + 1) ^ (t - 1)`. -/
theorem permProcessIter_apply_le_boundFn {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {M : ℝ} (hM : 1 ≤ M)
    (hdiag : ∀ r, A r r = 1) (hA : ∀ r c, 0 ≤ A r c ∧ A r c ≤ M)
    {t : ℕ} (ht : 1 ≤ t) {i j : Fin n} (hij : t - 1 ≤ min i.1 j.1) :
    permProcessIter A (t - 1) i j ≤ boundFn M n 1 t := by
  have h := permProcessIter_apply_le_boundFn_succ A hM hdiag hA hij
  rwa [Nat.sub_add_cancel ht] at h

/-- Global iterate boundedness: for `1 ≤ t`, *every* entry `(i, j)` of `permProcessIter A (t - 1)`
(without restricting `t - 1 ≤ min i.1 j.1`) is bounded by `boundFn M n 1 t`. -/
theorem permProcessIter_apply_le_boundFn_all {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {M : ℝ} (hM : 1 ≤ M)
    (hdiag : ∀ r, A r r = 1) (hA : ∀ r c, 0 ≤ A r c ∧ A r c ≤ M)
    {t : ℕ} (ht : 1 ≤ t) (i j : Fin n) :
    permProcessIter A (t - 1) i j ≤ boundFn M n 1 t := by
  by_cases hij : t - 1 ≤ min i.1 j.1
  · exact permProcessIter_apply_le_boundFn A hM hdiag hA ht hij
  · push Not at hij
    rw [permProcessIter_apply_eq_of_le A le_rfl hij.le]
    exact (permProcessIter_apply_le_boundFn_succ A hM hdiag hA le_rfl).trans
      (boundFn_mono_t (zero_le_one.trans hM) n 1 (by omega))

/-- **Final Entry Boundedness**: for `1 ≤ M`, unit diagonal, and entries in `[0, M]`, every entry
`(i, j)` of the final output matrix `permProcess A` is bounded by `boundFn M n 1 n`. -/
theorem permProcess_apply_le_boundFn {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {M : ℝ} (hM : 1 ≤ M)
    (hdiag : ∀ r, A r r = 1) (hA : ∀ r c, 0 ≤ A r c ∧ A r c ≤ M)
    (i j : Fin n) :
    permProcess A i j ≤ boundFn M n 1 n := by
  rw [permProcess_eq_permProcessIter_sub_one]
  exact permProcessIter_apply_le_boundFn_all A hM hdiag hA
    (Nat.succ_le_of_lt ((Nat.zero_le i.1).trans_lt i.isLt)) i j

/-- Concrete non-vacuity witness for `permProcess_apply_le_boundFn` on a `2 × 2` non-negative
unit-diagonal matrix with upper bound `M = 2`. -/
theorem permProcess_apply_le_boundFn_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else 2
    (1 : ℝ) ≤ 2 ∧
      (∀ r, A r r = 1) ∧
      (∀ r c, 0 ≤ A r c ∧ A r c ≤ 2) ∧
      permProcess A 1 1 = 5 ∧
      boundFn 2 2 1 2 = 48 ∧
      (∀ i j, permProcess A i j ≤ boundFn 2 2 1 2) := by
  intro A
  have hdiag : ∀ r, A r r = 1 := fun r ↦ by simp [A]
  have hA : ∀ r c, 0 ≤ A r c ∧ A r c ≤ 2 := fun r c ↦ by
    fin_cases r <;> fin_cases c <;> simp [A]
  have hproc11 : permProcess A 1 1 = 5 := by
    rw [permProcess_apply_eq_permProcessIter_min]
    simp only [min_self, Fin.val_one]
    rw [permProcessIter_succ, permProcessIter_zero,
      permProcessStep_apply_of_gt (by omega) A (by decide) (by decide)]
    norm_num [A]
  have hbound : boundFn 2 2 1 2 = 48 := by
    rw [boundFn_apply_one]
    norm_num [Nat.factorial]
  refine ⟨by norm_num, hdiag, hA, hproc11, hbound,
    fun i j ↦ permProcess_apply_le_boundFn A (by norm_num) hdiag hA i j⟩

end EntryBoundedness

end Papers.arxiv_2509_08121
