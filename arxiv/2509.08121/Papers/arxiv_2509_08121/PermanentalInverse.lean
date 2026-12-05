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

public import PaperLib.Algebra.Semiring.SupertropicalMatrix
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.RowCol

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Permanental Inverse, Entrywise Lower Bounds, and Rank-One Border Update

This module formalizes the permanental inverse of a square matrix and its foundational algebraic
and order-theoretic properties from Aditi Laddha and Madhusudhan Reddy Pittu, *"An Algorithmic
Upper Bound for Permanents via a Permanental Schur Inequality"* (`arXiv:2509.08121v1`).

## Main declarations

* `Papers.«arxiv-2509.08121».permInv`, `permInv_def`, `permInv_apply`, `permInv_fin_succ_apply`,
  `permInv_nonneg`: the permanental inverse
  $B^* = (\mathrm{per}\, B)^{-1} \cdot \mathrm{permAdj}(B)$ over a field, its submatrix minor
  formula on `Fin (d + 1)`, and entrywise non-negativity for non-negative matrices with positive
  permanent.
* `permInv_mul_diag`, `mul_permInv_diag`: unit diagonal identities `(permInv B * B) i i = 1` and
  `(B * permInv B) i i = 1` whenever `B.permanent ≠ 0`.
* `one_le_permInv_mul`, `one_le_mul_permInv`: entrywise matrix inequalities `1 ≤ permInv B * B`
  and `1 ≤ B * permInv B` for entrywise non-negative real matrices with positive permanent.
* `permanent_le_permanent_of_entrywise_le`, `one_le_permanent_permInv_mul`,
  `one_le_permanent_mul_permInv`: entrywise monotonicity of `Matrix.permanent` on non-negative
  matrices and the resulting lower bounds `1 ≤ (permInv B * B).permanent` and
  `1 ≤ (B * permInv B).permanent`.
* `permInv_witness_fin_two`: concrete $2 \times 2$ non-negative witness showing that
  `permInv B * B ≠ B * permInv B` in general.
* `permanent_rankOneBorder_eq_cleared`, `permanent_rankOneBorder_eq`: exact rank-one border
  expansion formula for the permanent of a matrix bordered by a column vector, a row vector, and
  a scalar corner entry.

## Source correspondence

Corresponds to `main.tex`:

* Section `\label{sec:perm-inv}` (Permanental Inverse definition): `permInv`, `permInv_def`,
  `permInv_apply`, `permInv_fin_succ_apply`, `permInv_nonneg`.
* `\label{claim:perm-inverse-basic}`: `permInv_mul_diag`, `mul_permInv_diag`,
  `one_le_permInv_mul`, `one_le_mul_permInv`.
* Section 3.1.3 Example and `\label{eqn:perm-perm-inv-prod}` special cases:
  `permInv_witness_fin_two`, `permanent_le_permanent_of_entrywise_le`,
  `one_le_permanent_permInv_mul`, `one_le_permanent_mul_permInv`.
* `\label{obs:rank-1-perm-update}` (Rank-1 Update Formula): `permanent_rankOneBorder_eq_cleared`,
  `permanent_rankOneBorder_eq`.
-/

public section

namespace Papers.arxiv_2509_08121

open scoped Matrix

/-! ### 1. Definition and Basic Properties of the Permanental Inverse -/

section Definition

variable {d : ℕ} {R : Type*} [Field R]

/-- The permanental inverse $B^* = (\mathrm{per}\, B)^{-1} \cdot \mathrm{permAdj}(B)$ of a
square matrix `B` over a field `R`. -/
def permInv (B : Matrix (Fin d) (Fin d) R) : Matrix (Fin d) (Fin d) R :=
  (B.permanent)⁻¹ • B.permAdj

/-- Definitional unfolding of `permInv`. -/
theorem permInv_def (B : Matrix (Fin d) (Fin d) R) :
    permInv B = (B.permanent)⁻¹ • B.permAdj := by rfl

/-- Entrywise evaluation of `permInv B` at `(i, j)`. -/
@[simp, grind =]
theorem permInv_apply (B : Matrix (Fin d) (Fin d) R) (i j : Fin d) :
    permInv B i j = (B.permanent)⁻¹ * B.permAdj i j := by rfl

/-- On `Fin (d + 1)`, the `(i, j)`-entry of `permInv B` is the permanent of the submatrix obtained
by deleting row `j` and column `i`, divided by `B.permanent`. -/
theorem permInv_fin_succ_apply (B : Matrix (Fin (d + 1)) (Fin (d + 1)) R) (i j : Fin (d + 1)) :
    permInv B i j = (B.submatrix j.succAbove i.succAbove).permanent / B.permanent := by
  rw [permInv_apply, Matrix.permAdj_fin_succ_apply, inv_mul_eq_div]

/-- Every diagonal entry of `permInv B * B` equals `1` when `B.permanent ≠ 0`. -/
theorem permInv_mul_diag (B : Matrix (Fin d) (Fin d) R) (hB : B.permanent ≠ 0) (i : Fin d) :
    (permInv B * B) i i = 1 := by
  rw [permInv_def, Matrix.smul_mul, Matrix.smul_apply, Matrix.permAdj_mul_diag, smul_eq_mul,
    inv_mul_cancel₀ hB]

/-- Every diagonal entry of `B * permInv B` equals `1` when `B.permanent ≠ 0`. -/
theorem mul_permInv_diag (B : Matrix (Fin d) (Fin d) R) (hB : B.permanent ≠ 0) (i : Fin d) :
    (B * permInv B) i i = 1 := by
  rw [permInv_def, Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_permAdj_diag, smul_eq_mul,
    inv_mul_cancel₀ hB]

end Definition

/-! ### 2. Non-Negativity and Entrywise Lower Bounds -/

section Inequalities

/-- The permanent of an entrywise non-negative square matrix is non-negative. -/
theorem permanent_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix n n R} (hA : ∀ i j, 0 ≤ A i j) :
    0 ≤ A.permanent := by
  rw [Matrix.permanent]
  exact Finset.sum_nonneg fun σ _ ↦ Finset.prod_nonneg fun i _ ↦ hA (σ i) i

/-- The permanent adjoint of an entrywise non-negative square matrix is entrywise non-negative. -/
theorem permAdj_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix n n R} (hA : ∀ i j, 0 ≤ A i j) :
    ∀ i j, 0 ≤ A.permAdj i j := by
  intro i j
  rw [Matrix.permAdj_apply]
  refine permanent_nonneg fun r s ↦ ?_
  by_cases hr : r = j
  · subst hr
    rw [Matrix.updateRow_self]
    by_cases hs : s = i
    · subst hs; simp [zero_le_one]
    · simp [hs]
  · rw [Matrix.updateRow_ne hr]
    exact hA r s

/-- The permanental inverse of an entrywise non-negative matrix with positive permanent is
entrywise non-negative. -/
theorem permInv_nonneg {d : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (B : Matrix (Fin d) (Fin d) R) (hB : ∀ i j, 0 ≤ B i j) (hpos : 0 < B.permanent) :
    ∀ i j, 0 ≤ permInv B i j := by
  intro i j
  rw [permInv_apply]
  exact mul_nonneg (inv_nonneg.mpr hpos.le) (permAdj_nonneg hB i j)

/-- Entrywise lower bound `1 ≤ permInv B * B` for a non-negative real matrix `B` with positive
permanent. -/
theorem one_le_permInv_mul {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ i j, 0 ≤ B i j) (hpos : 0 < B.permanent) :
    ∀ i j, (1 : Matrix (Fin d) (Fin d) ℝ) i j ≤ (permInv B * B) i j := by
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, permInv_mul_diag B hpos.ne' i]
  · rw [Matrix.one_apply_ne hij, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (permInv_nonneg B hB hpos i k) (hB k j)

/-- Entrywise lower bound `1 ≤ B * permInv B` for a non-negative real matrix `B` with positive
permanent. -/
theorem one_le_mul_permInv {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ i j, 0 ≤ B i j) (hpos : 0 < B.permanent) :
    ∀ i j, (1 : Matrix (Fin d) (Fin d) ℝ) i j ≤ (B * permInv B) i j := by
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, mul_permInv_diag B hpos.ne' i]
  · rw [Matrix.one_apply_ne hij, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hB i k) (permInv_nonneg B hB hpos k j)

/-- Monotonicity of `Matrix.permanent` under entrywise inequalities on non-negative matrices. -/
theorem permanent_le_permanent_of_entrywise_le {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {A C : Matrix n n R} (hA : ∀ i j, 0 ≤ A i j) (hAC : ∀ i j, A i j ≤ C i j) :
    A.permanent ≤ C.permanent := by
  simp only [Matrix.permanent]
  exact Finset.sum_le_sum fun σ _ ↦
    Finset.prod_le_prod₀ (fun i _ ↦ hA (σ i) i) (fun i _ ↦ hAC (σ i) i)

/-- Lower bound `1 ≤ (permInv B * B).permanent` for a non-negative real matrix `B` with positive
permanent. -/
theorem one_le_permanent_permInv_mul {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ i j, 0 ≤ B i j) (hpos : 0 < B.permanent) :
    1 ≤ (permInv B * B).permanent := by
  have h1 : ∀ i j : Fin d, 0 ≤ (1 : Matrix (Fin d) (Fin d) ℝ) i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hle := permanent_le_permanent_of_entrywise_le h1 (one_le_permInv_mul B hB hpos)
  rwa [Matrix.permanent_one] at hle

/-- Lower bound `1 ≤ (B * permInv B).permanent` for a non-negative real matrix `B` with positive
permanent. -/
theorem one_le_permanent_mul_permInv {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ i j, 0 ≤ B i j) (hpos : 0 < B.permanent) :
    1 ≤ (B * permInv B).permanent := by
  have h1 : ∀ i j : Fin d, 0 ≤ (1 : Matrix (Fin d) (Fin d) ℝ) i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hle := permanent_le_permanent_of_entrywise_le h1 (one_le_mul_permInv B hB hpos)
  rwa [Matrix.permanent_one] at hle

end Inequalities

/-! ### 3. Concrete Two-by-Two Non-Commutativity Witness -/

section Witness

/-- Concrete $2 \times 2$ non-negative witness demonstrating `permInv B * B ≠ B * permInv B`: the
matrix with rows `(1, 2)` and `(3, 4)` has permanent `10 > 0`, non-negative entries, and
distinct left and right products with its permanental inverse. -/
theorem permInv_witness_fin_two :
    let B : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 1
        | 0, 1 => 2
        | 1, 0 => 3
        | 1, 1 => 4
    B.permanent = 10 ∧ 0 < B.permanent ∧ (∀ i j, 0 ≤ B i j) ∧
      permInv B * B ≠ B * permInv B := by
  intro B
  have hperm : B.permanent = 10 := by
    rw [Matrix.permanent,
      show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
      Finset.sum_pair (by decide)]
    simp only [B, Fin.prod_univ_two, Matrix.of_apply, Equiv.Perm.one_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    norm_num
  have hpos : 0 < B.permanent := by rw [hperm]; norm_num
  have hnonneg : ∀ i j, 0 ≤ B i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [B]
  refine ⟨hperm, hpos, hnonneg, ?_⟩
  intro heq
  have h01 := Matrix.ext_iff.mpr heq 0 1
  have hs0 : (0 : Fin 2).succAbove 0 = 1 := rfl
  have hs1 : (1 : Fin 2).succAbove 0 = 0 := rfl
  simp only [Matrix.mul_apply, Fin.sum_univ_two, permInv_fin_succ_apply,
    Matrix.permanent_unique, Matrix.submatrix_apply, Fin.default_eq_zero,
    hs0, hs1, hperm] at h01
  simp only [B, Matrix.of_apply] at h01
  norm_num at h01

end Witness

/-! ### 4. Rank-One Border Update Formula -/

section RankOneUpdate

private def restrictPermLeft {d : ℕ} (σ : Equiv.Perm (Fin d ⊕ Fin 1))
    (hσ : σ (Sum.inr 0) = Sum.inr 0) : Equiv.Perm (Fin d) where
  toFun k := Sum.elim id (fun _ ↦ k) (σ (Sum.inl k))
  invFun k := Sum.elim id (fun _ ↦ k) (σ⁻¹ (Sum.inl k))
  left_inv k := by
    dsimp only
    rcases h : σ (Sum.inl k) with m | z
    · simp only [Sum.elim_inl, id_eq]
      have h' : σ⁻¹ (Sum.inl m) = Sum.inl k := σ.symm_apply_eq.mpr h.symm
      rw [h']
      rfl
    · exfalso
      obtain rfl := Fin.eq_zero z
      exact absurd (σ.injective (h.trans hσ.symm)) (by simp)
  right_inv k := by
    dsimp only
    have hσ' : σ⁻¹ (Sum.inr 0) = Sum.inr 0 := σ.symm_apply_eq.mpr hσ.symm
    rcases h : σ⁻¹ (Sum.inl k) with m | z
    · simp only [Sum.elim_inl, id_eq]
      have h' : σ (Sum.inl m) = Sum.inl k := (σ.symm_apply_eq.mp h).symm
      rw [h']
      rfl
    · exfalso
      obtain rfl := Fin.eq_zero z
      exact absurd (σ⁻¹.injective (h.trans hσ'.symm)) (by simp)

private lemma restrictPermLeft_apply_inl {d : ℕ} (σ : Equiv.Perm (Fin d ⊕ Fin 1))
    (hσ : σ (Sum.inr 0) = Sum.inr 0) (k : Fin d) :
    Sum.inl (restrictPermLeft σ hσ k) = σ (Sum.inl k) := by
  dsimp [restrictPermLeft]
  rcases h : σ (Sum.inl k) with m | z
  · simp
  · exfalso
    obtain rfl := Fin.eq_zero z
    exact absurd (σ.injective (h.trans hσ.symm)) (by simp)

private lemma sumCongr_restrictPermLeft {d : ℕ} (σ : Equiv.Perm (Fin d ⊕ Fin 1))
    (hσ : σ (Sum.inr 0) = Sum.inr 0) :
    Equiv.sumCongr (restrictPermLeft σ hσ) (Equiv.refl (Fin 1)) = σ := by
  ext x
  rcases x with k | z
  · simp [restrictPermLeft_apply_inl]
  · obtain rfl := Fin.eq_zero z
    simp [hσ]

private lemma restrictPermLeft_sumCongr {d : ℕ} (τ : Equiv.Perm (Fin d))
    (h : (Equiv.sumCongr τ (Equiv.refl (Fin 1))) (Sum.inr 0) = Sum.inr 0) :
    restrictPermLeft (Equiv.sumCongr τ (Equiv.refl (Fin 1))) h = τ := by
  ext k
  rfl

private def borderPerm {d : ℕ} (i : Fin d) (τ : Equiv.Perm (Fin d)) :
    Equiv.Perm (Fin d ⊕ Fin 1) :=
  (Equiv.sumCongr τ (Equiv.refl (Fin 1))).trans (Equiv.swap (Sum.inl (τ i)) (Sum.inr 0))

private lemma borderPerm_apply_inr {d : ℕ} (i : Fin d) (τ : Equiv.Perm (Fin d)) :
    borderPerm i τ (Sum.inr 0) = Sum.inl (τ i) := by
  simp [borderPerm]

private lemma borderPerm_apply_inl_self {d : ℕ} (i : Fin d) (τ : Equiv.Perm (Fin d)) :
    borderPerm i τ (Sum.inl i) = Sum.inr 0 := by
  simp [borderPerm]

private lemma borderPerm_apply_inl_ne {d : ℕ} (i : Fin d) (τ : Equiv.Perm (Fin d))
    {k : Fin d} (hki : k ≠ i) :
    borderPerm i τ (Sum.inl k) = Sum.inl (τ k) := by
  simp only [borderPerm, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl]
  exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hki (τ.injective (Sum.inl.inj h))) (by simp)

private lemma exists_inl_symm_inr {d : ℕ} (σ : Equiv.Perm (Fin d ⊕ Fin 1))
    (hσ : σ (Sum.inr 0) ≠ Sum.inr 0) :
    ∃ i : Fin d, σ⁻¹ (Sum.inr 0) = Sum.inl i := by
  rcases h : σ⁻¹ (Sum.inr 0) with i | z
  · exact ⟨i, rfl⟩
  · exfalso
    obtain rfl := Fin.eq_zero z
    have happ : σ (σ⁻¹ (Sum.inr 0)) = Sum.inr 0 := σ.apply_symm_apply (Sum.inr 0)
    rw [h] at happ
    exact hσ happ

private noncomputable def unborderIdx {d : ℕ} (σ : Equiv.Perm (Fin d ⊕ Fin 1))
    (hσ : σ (Sum.inr 0) ≠ Sum.inr 0) : Fin d :=
  Classical.choose (exists_inl_symm_inr σ hσ)

private lemma unborderIdx_spec {d : ℕ} (σ : Equiv.Perm (Fin d ⊕ Fin 1))
    (hσ : σ (Sum.inr 0) ≠ Sum.inr 0) :
    σ⁻¹ (Sum.inr 0) = Sum.inl (unborderIdx σ hσ) :=
  Classical.choose_spec (exists_inl_symm_inr σ hσ)

private lemma exists_inl_inr {d : ℕ} (σ : Equiv.Perm (Fin d ⊕ Fin 1))
    (hσ : σ (Sum.inr 0) ≠ Sum.inr 0) :
    ∃ j : Fin d, σ (Sum.inr 0) = Sum.inl j := by
  rcases h : σ (Sum.inr 0) with j | z
  · exact ⟨j, rfl⟩
  · exfalso
    obtain rfl := Fin.eq_zero z
    exact hσ h

private noncomputable def unborderVal {d : ℕ} (σ : Equiv.Perm (Fin d ⊕ Fin 1))
    (hσ : σ (Sum.inr 0) ≠ Sum.inr 0) : Fin d :=
  Classical.choose (exists_inl_inr σ hσ)

private lemma unborderVal_spec {d : ℕ} (σ : Equiv.Perm (Fin d ⊕ Fin 1))
    (hσ : σ (Sum.inr 0) ≠ Sum.inr 0) :
    σ (Sum.inr 0) = Sum.inl (unborderVal σ hσ) :=
  Classical.choose_spec (exists_inl_inr σ hσ)

private lemma unborder_aux_fix {d : ℕ} (σ : Equiv.Perm (Fin d ⊕ Fin 1))
    (hσ : σ (Sum.inr 0) ≠ Sum.inr 0) :
    (σ.trans (Equiv.swap (Sum.inl (unborderVal σ hσ)) (Sum.inr 0))) (Sum.inr 0) =
      Sum.inr 0 := by
  simp [unborderVal_spec σ hσ]

private noncomputable def unborderPerm {d : ℕ} (σ : Equiv.Perm (Fin d ⊕ Fin 1))
    (hσ : σ (Sum.inr 0) ≠ Sum.inr 0) : Equiv.Perm (Fin d) :=
  restrictPermLeft (σ.trans (Equiv.swap (Sum.inl (unborderVal σ hσ)) (Sum.inr 0)))
    (unborder_aux_fix σ hσ)

private lemma unborderPerm_apply_idx {d : ℕ} (σ : Equiv.Perm (Fin d ⊕ Fin 1))
    (hσ : σ (Sum.inr 0) ≠ Sum.inr 0) :
    unborderPerm σ hσ (unborderIdx σ hσ) = unborderVal σ hσ := by
  apply Sum.inl.inj
  rw [unborderPerm, restrictPermLeft_apply_inl]
  have hinv : σ (Sum.inl (unborderIdx σ hσ)) = Sum.inr 0 := by
    rw [← unborderIdx_spec σ hσ]
    exact σ.apply_symm_apply (Sum.inr 0)
  simp [hinv]

private lemma borderPerm_unborder {d : ℕ} (σ : Equiv.Perm (Fin d ⊕ Fin 1))
    (hσ : σ (Sum.inr 0) ≠ Sum.inr 0) :
    borderPerm (unborderIdx σ hσ) (unborderPerm σ hσ) = σ := by
  rw [borderPerm, unborderPerm_apply_idx, unborderPerm, sumCongr_restrictPermLeft]
  ext x
  simp

private lemma unborderIdx_borderPerm {d : ℕ} (i : Fin d) (τ : Equiv.Perm (Fin d))
    (h : borderPerm i τ (Sum.inr 0) ≠ Sum.inr 0) :
    unborderIdx (borderPerm i τ) h = i := by
  apply Sum.inl.inj
  rw [← unborderIdx_spec]
  exact (borderPerm i τ).symm_apply_eq.mpr (borderPerm_apply_inl_self i τ).symm

private lemma unborderVal_borderPerm {d : ℕ} (i : Fin d) (τ : Equiv.Perm (Fin d))
    (h : borderPerm i τ (Sum.inr 0) ≠ Sum.inr 0) :
    unborderVal (borderPerm i τ) h = τ i := by
  apply Sum.inl.inj
  rw [← unborderVal_spec, borderPerm_apply_inr]

private lemma unborderPerm_borderPerm {d : ℕ} (i : Fin d) (τ : Equiv.Perm (Fin d))
    (h : borderPerm i τ (Sum.inr 0) ≠ Sum.inr 0) :
    unborderPerm (borderPerm i τ) h = τ := by
  have h1 : (borderPerm i τ).trans (Equiv.swap (Sum.inl (unborderVal (borderPerm i τ) h))
      (Sum.inr 0)) = Equiv.sumCongr τ (Equiv.refl (Fin 1)) := by
    rw [unborderVal_borderPerm, borderPerm]
    ext x
    simp
  refine Equiv.Perm.ext fun k ↦ @Sum.inl.inj (Fin d) (Fin 1) _ _ ?_
  rw [unborderPerm, restrictPermLeft_apply_inl, h1]
  rfl

private lemma sum_perm_fix_inr_eq {d : ℕ} {R : Type*} [CommSemiring R]
    (B : Matrix (Fin d) (Fin d) R) (x y : Fin d → R) (w : R) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d ⊕ Fin 1) ↦ σ (Sum.inr 0) = Sum.inr 0),
      ∏ (z : Fin d ⊕ Fin 1),
        (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) y)
          (Matrix.replicateRow (Fin 1) x) (Matrix.of fun _ _ ↦ w)) (σ z) z =
      w * B.permanent := by
  let M := Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) y)
    (Matrix.replicateRow (Fin 1) x) (Matrix.of fun _ _ ↦ w)
  have hbij : ∑ τ : Equiv.Perm (Fin d), ∏ (z : Fin d ⊕ Fin 1),
      M ((Equiv.sumCongr τ (Equiv.refl (Fin 1))) z) z =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d ⊕ Fin 1) ↦
        σ (Sum.inr 0) = Sum.inr 0), ∏ (z : Fin d ⊕ Fin 1), M (σ z) z := by
    refine Finset.sum_bij'
      (fun τ _ ↦ Equiv.sumCongr τ (Equiv.refl (Fin 1)))
      (fun σ hσ ↦ restrictPermLeft σ (Finset.mem_filter.mp hσ).2)
      (fun τ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun τ _ ↦ restrictPermLeft_sumCongr τ _)
      (fun σ hσ ↦ sumCongr_restrictPermLeft σ (Finset.mem_filter.mp hσ).2)
      (fun _ _ ↦ rfl)
  rw [← hbij, Matrix.permanent, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Fintype.prod_sum_type, Fin.prod_univ_one]
  simp [M, mul_comm]

private lemma sum_perm_move_inr_eq {d : ℕ} {R : Type*} [CommSemiring R]
    (B : Matrix (Fin d) (Fin d) R) (x y : Fin d → R) (w : R) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d ⊕ Fin 1) ↦ σ (Sum.inr 0) ≠ Sum.inr 0),
      ∏ (z : Fin d ⊕ Fin 1),
        (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) y)
          (Matrix.replicateRow (Fin 1) x) (Matrix.of fun _ _ ↦ w)) (σ z) z =
      dotProduct x (B.permAdj *ᵥ y) := by
  let M := Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) y)
    (Matrix.replicateRow (Fin 1) x) (Matrix.of fun _ _ ↦ w)
  have hbij : ∑ p : Fin d × Equiv.Perm (Fin d),
      ∏ (z : Fin d ⊕ Fin 1), M (borderPerm p.1 p.2 z) z =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d ⊕ Fin 1) ↦
        σ (Sum.inr 0) ≠ Sum.inr 0), ∏ (z : Fin d ⊕ Fin 1), M (σ z) z := by
    refine Finset.sum_bij'
      (fun p _ ↦ borderPerm p.1 p.2)
      (fun σ hσ ↦ (unborderIdx σ (Finset.mem_filter.mp hσ).2,
        unborderPerm σ (Finset.mem_filter.mp hσ).2))
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [borderPerm_apply_inr]; simp⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p _ ↦ Prod.ext
        (unborderIdx_borderPerm p.1 p.2 (by rw [borderPerm_apply_inr]; simp))
        (unborderPerm_borderPerm p.1 p.2 (by rw [borderPerm_apply_inr]; simp)))
      (fun σ hσ ↦ borderPerm_unborder σ (Finset.mem_filter.mp hσ).2)
      (fun _ _ ↦ rfl)
  rw [← hbij, Fintype.sum_prod_type]
  have hterm (i : Fin d) (τ : Equiv.Perm (Fin d)) :
      ∏ (z : Fin d ⊕ Fin 1), M (borderPerm i τ z) z =
        x i * (∏ k ∈ Finset.univ.erase i, B (τ k) k) * y (τ i) := by
    rw [Fintype.prod_sum_type, Fin.prod_univ_one, borderPerm_apply_inr]
    simp only [M, Matrix.fromBlocks_apply₁₂, Matrix.replicateCol_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), borderPerm_apply_inl_self]
    simp only [Matrix.fromBlocks_apply₂₁, Matrix.replicateRow_apply]
    have hprod : ∏ k ∈ Finset.univ.erase i, M (borderPerm i τ (Sum.inl k)) (Sum.inl k) =
        ∏ k ∈ Finset.univ.erase i, B (τ k) k :=
      Finset.prod_congr rfl fun k hk ↦ by
        rw [borderPerm_apply_inl_ne i τ (Finset.ne_of_mem_erase hk)]
        rfl
    rw [hprod]
  simp_rw [hterm]
  have hfib (i : Fin d) :
      ∑ τ : Equiv.Perm (Fin d), x i * (∏ k ∈ Finset.univ.erase i, B (τ k) k) * y (τ i) =
        ∑ j : Fin d, x i * (B.permAdj i j * y j) := by
    rw [← Finset.sum_fiberwise Finset.univ (fun τ : Equiv.Perm (Fin d) ↦ τ i)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcongr : ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin d) ↦ τ i = j),
        x i * (∏ k ∈ Finset.univ.erase i, B (τ k) k) * y (τ i) =
        ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin d) ↦ τ i = j),
          x i * ((∏ k ∈ Finset.univ.erase i, B (τ k) k) * y j) :=
      Finset.sum_congr rfl fun τ hτ ↦ by
        rw [(Finset.mem_filter.mp hτ).2, mul_assoc]
    rw [hcongr, ← Finset.mul_sum, ← Finset.sum_mul]
    congr 2
    have hadj : B.permAdj i j = (Bᵀ).permAdj j i := by
      rw [Matrix.permAdj_transpose, Matrix.transpose_apply]
    rw [hadj, Matrix.permAdj_apply_eq_sum_filter]
    rfl
  simp_rw [hfib, ← Finset.mul_sum]
  rfl

/-- Rank-one border update formula (cleared denominators): for any `d × d` matrix `B` over a
commutative semiring, vectors `x, y`, and scalar `w`, the permanent of `B` bordered by column `y`,
row `x`, and corner entry `w` equals `w * per(B) + x ⬝ᵥ (permAdj B *ᵥ y)`. -/
theorem permanent_rankOneBorder_eq_cleared {d : ℕ} {R : Type*} [CommSemiring R]
    (B : Matrix (Fin d) (Fin d) R) (x y : Fin d → R) (w : R) :
    (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) y)
      (Matrix.replicateRow (Fin 1) x) (Matrix.of fun _ _ ↦ w)).permanent =
      w * B.permanent + dotProduct x (B.permAdj *ᵥ y) := by
  rw [Matrix.permanent, ← Finset.sum_filter_add_sum_filter_not
    Finset.univ (fun σ : Equiv.Perm (Fin d ⊕ Fin 1) ↦ σ (Sum.inr 0) = Sum.inr 0)]
  rw [sum_perm_fix_inr_eq, sum_perm_move_inr_eq]

/-- Rank-one border update formula: for a square matrix `B` with `B.permanent ≠ 0`, the permanent
of `B` bordered by column `y`, row `x`, and scalar `w` equals
`B.permanent * (w + x ⬝ᵥ (permInv B *ᵥ y))`. -/
theorem permanent_rankOneBorder_eq {d : ℕ} {R : Type*} [Field R]
    (B : Matrix (Fin d) (Fin d) R) (x y : Fin d → R) (w : R) (hB : B.permanent ≠ 0) :
    (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) y)
      (Matrix.replicateRow (Fin 1) x) (Matrix.of fun _ _ ↦ w)).permanent =
      B.permanent * (w + dotProduct x ((permInv B) *ᵥ y)) := by
  rw [permanent_rankOneBorder_eq_cleared, permInv_def, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, mul_add, mul_comm B.permanent w, mul_inv_cancel_left₀ hB]

end RankOneUpdate

end Papers.arxiv_2509_08121
