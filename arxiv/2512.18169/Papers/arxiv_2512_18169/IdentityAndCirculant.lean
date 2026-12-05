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

public import PaperLib.Combinatorics.HadamardMatrix.BackCirculant
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Papers.arxiv_2512_18169.UniversalMatrixApd

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Option
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Identity Matrix and Standard Circulant Matrix APD Formulas

This module formalizes Sections 5 and 6 of Kenichi Takemura, *Alternating Power Difference and
Matrix Symmetry: Closed-Form Formulas for the First Appearance Degree $m_1$*
(`arXiv:2512.18169v1`), proving unconditionally all four conjectured closed-form formulas for the
identity matrix $I_n$ and the standard circulant matrix $C_n$, as well as verifying the numerical
tables for $2 \le n \le 10$.

## Main declarations

* `Papers.arxiv_2512_18169.fixCount`: the fixed-point count function $\mathrm{fix}(\sigma)$ on
  $S_n$, shown equal to $f_{I_n}(\sigma)$ (`fixCount_eq_matrixPermFunc_one`).
* `Papers.arxiv_2512_18169.matrixApd_pred_one`, `Papers.arxiv_2512_18169.apd_pred_fixCount`:
  exact evaluation $\mathrm{APD}_{n-1}(I_n) = \mathrm{APD}_{n-1}(\mathrm{fix}) = n!$ for $n \ge 1$.
* `Papers.arxiv_2512_18169.matrixFirstAppearanceDegree_one`,
  `Papers.arxiv_2512_18169.firstAppearanceDegree_fixCount`: proof that $m_1(I_n) =
  m_1(\mathrm{fix}) = n - 1$ for all $n \ge 2$.
* `Papers.arxiv_2512_18169.stdCirculantMatrix`: the $n \times n$ standard circulant matrix
  $C_n$ with $(i, j)$-entry $((j + i - 2) \bmod n) + 1$ (in 1-based indexing), defined via
  canonical `Matrix.backCirculant`.
* `Papers.arxiv_2512_18169.matrixApd_pred_stdCirculantMatrix`: exact evaluation
  $\mathrm{APD}_{n-1}(C_n) = (-1)^{T_{n-1}} n^{n-2} \mathrm{APD}_{n-1}(\mathrm{fix}) =
  (-1)^{T_{n-1}} n^{n-2} n!$ for $n \ge 2$.
* `Papers.arxiv_2512_18169.matrixFirstAppearanceDegree_stdCirculantMatrix`: proof that
  $m_1(C_n) = m_1(\mathrm{fix}) = n - 1$ for all $n \ge 2$.
* `Papers.arxiv_2512_18169.table_identity_apd`,
  `Papers.arxiv_2512_18169.table_circulant_apd`: exact verification for $2 \le n \le 10$.

## Source correspondence

* Section 5 (`\label{def:identity-matrix}`, Conjectures 1 & 2): `fixCount`,
  `fixCount_eq_matrixPermFunc_one`, `matrixApd_pred_one`, `apd_pred_fixCount`,
  `matrixFirstAppearanceDegree_one`, `firstAppearanceDegree_fixCount`, `table_identity_apd`.
* Section 6 (`\label{def:standard-circulant-matrix}`, Conjectures 3 & 4): `stdCirculantMatrix`,
  `matrixApd_pred_stdCirculantMatrix`, `matrixFirstAppearanceDegree_stdCirculantMatrix`,
  `matrixFirstAppearanceDegree_stdCirculantMatrix_eq_fixCount`, `table_circulant_apd`.
-/

public section

namespace Papers.arxiv_2512_18169

open Equiv Finset Matrix

/-! ### 1. Identity Matrix $I_n$ and Fixed-Point Function $\mathrm{fix}$ -/

/-- The fixed-point count function $\mathrm{fix}(\sigma) = \#\{i \mid \sigma(i) = i\}$ on $S_n$. -/
noncomputable def fixCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℤ :=
  ((Function.fixedPoints σ).ncard : ℤ)

/-- Definitional unfolding of `fixCount`. -/
theorem fixCount_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    fixCount σ = ((Function.fixedPoints σ).ncard : ℤ) := by rfl

private lemma fixedPoints_inv_eq {α : Type*} (σ : Equiv.Perm α) :
    Function.fixedPoints (σ⁻¹ : Equiv.Perm α) = Function.fixedPoints (σ : Equiv.Perm α) := by
  ext x
  simp only [Function.mem_fixedPoints_iff, Equiv.Perm.inv_eq_iff_eq]
  exact eq_comm

/-- The fixed-point count function coincides with the trace-permutation function $f_{I_n}$
associated with the identity matrix $I_n$. -/
theorem fixCount_eq_matrixPermFunc_one {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    fixCount σ = matrixPermFunc (1 : Matrix (Fin n) (Fin n) ℤ) σ := by
  rw [fixCount_def, matrixPermFunc_def, one_mul, Matrix.trace_permutation, fixedPoints_inv_eq]

private theorem det_one_updateRow {n : ℕ} {R : Type*} [CommRing R] (u : Fin n) :
    ((1 : Matrix (Fin n) (Fin n) R).updateRow u 1).det = 1 := by
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp [Matrix.updateRow_apply]
  · intro σ _ hσ
    have hex : ∃ j : Fin n, σ j ≠ u ∧ σ j ≠ j := by
      have hne1 : ∃ j : Fin n, σ j ≠ j := by
        by_contra hall
        push Not at hall
        exact hσ (Equiv.ext hall)
      rcases hne1 with ⟨j, hj⟩
      by_cases hju : σ j = u
      · refine ⟨u, ?_, ?_⟩
        · intro hu
          exact hj (σ.injective (by rw [hju, hu, ← hju]))
        · intro hu
          exact hj (σ.injective (by rw [hju, hu, ← hju]))
      · exact ⟨j, hju, hj⟩
    rcases hex with ⟨j, hju, hj⟩
    have hzero : ((1 : Matrix (Fin n) (Fin n) R).updateRow u 1) (σ j) j = 0 := by
      rw [Matrix.updateRow_ne hju, Matrix.one_apply_ne hj]
    have hprod0 :
        (∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) R).updateRow u 1) (σ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hzero
    rw [hprod0, smul_zero]
  · intro h1
    exact absurd (Finset.mem_univ (1 : Equiv.Perm (Fin n))) h1

/-- For $n \ge 1$, the $(n-1)$-th Alternating Power Difference of the identity matrix $I_n$
equals $n!$. -/
theorem matrixApd_pred_one {n : ℕ} {R : Type*} [CommRing R] (hn : 1 ≤ n) :
    matrixApd (n - 1) (1 : Matrix (Fin n) (Fin n) R) = (n.factorial : R) := by
  rw [matrixApd_pred_eq_factorial_mul_sum_det hn]
  simp only [det_one_updateRow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  rw [← Nat.cast_mul, mul_comm, Nat.mul_factorial_pred (Nat.ne_of_gt hn)]

/-- For $n \ge 1$, $\mathrm{APD}_{n-1}(\mathrm{fix}) = n!$. -/
theorem apd_pred_fixCount {n : ℕ} (hn : 1 ≤ n) :
    apd (n - 1) (fixCount (n := n)) = (n.factorial : ℤ) := by
  have hfun : (fixCount (n := n)) = matrixPermFunc (1 : Matrix (Fin n) (Fin n) ℤ) := by
    ext σ
    exact fixCount_eq_matrixPermFunc_one σ
  rw [hfun, ← matrixApd_def]
  exact matrixApd_pred_one hn

/-- For all $n \ge 2$, the first appearance degree of the identity matrix $I_n$ is
$m_1(I_n) = n - 1$. -/
theorem matrixFirstAppearanceDegree_one {n : ℕ} {R : Type*} [CommRing R] [CharZero R]
    (hn : 2 ≤ n) :
    matrixFirstAppearanceDegree (1 : Matrix (Fin n) (Fin n) R) = ((n - 1 : ℕ) : WithTop ℕ) := by
  rw [matrixFirstAppearanceDegree_eq_coe_iff]
  refine ⟨by omega, ?_, fun k _ hkm ↦ matrixApd_eq_zero_of_lt (by omega) _⟩
  rw [matrixApd_pred_one (by omega)]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

/-- For all $n \ge 2$, the first appearance degree of the fixed-point function $\mathrm{fix}$ is
$m_1(\mathrm{fix}) = n - 1$. -/
theorem firstAppearanceDegree_fixCount {n : ℕ} (hn : 2 ≤ n) :
    firstAppearanceDegree (fixCount (n := n)) = ((n - 1 : ℕ) : WithTop ℕ) := by
  have hfun : (fixCount (n := n)) = matrixPermFunc (1 : Matrix (Fin n) (Fin n) ℤ) := by
    ext σ
    exact fixCount_eq_matrixPermFunc_one σ
  rw [hfun, ← matrixFirstAppearanceDegree_def]
  exact matrixFirstAppearanceDegree_one hn

/-- Exact verification of first appearance degrees $m_1(I_n) = n - 1$ and integer values
$\mathrm{APD}_{n-1}(I_n) = n!$ for $2 \le n \le 10$. -/
theorem table_identity_apd :
    (∀ n, 2 ≤ n → n ≤ 10 →
      matrixFirstAppearanceDegree (1 : Matrix (Fin n) (Fin n) ℤ) = ((n - 1 : ℕ) : WithTop ℕ)) ∧
    matrixApd 1 (1 : Matrix (Fin 2) (Fin 2) ℤ) = 2 ∧
    matrixApd 2 (1 : Matrix (Fin 3) (Fin 3) ℤ) = 6 ∧
    matrixApd 3 (1 : Matrix (Fin 4) (Fin 4) ℤ) = 24 ∧
    matrixApd 4 (1 : Matrix (Fin 5) (Fin 5) ℤ) = 120 ∧
    matrixApd 5 (1 : Matrix (Fin 6) (Fin 6) ℤ) = 720 ∧
    matrixApd 6 (1 : Matrix (Fin 7) (Fin 7) ℤ) = 5040 ∧
    matrixApd 7 (1 : Matrix (Fin 8) (Fin 8) ℤ) = 40320 ∧
    matrixApd 8 (1 : Matrix (Fin 9) (Fin 9) ℤ) = 362880 ∧
    matrixApd 9 (1 : Matrix (Fin 10) (Fin 10) ℤ) = 3628800 := by
  refine ⟨fun n hn _ ↦ matrixFirstAppearanceDegree_one hn, ?_⟩
  rw [show (1 : ℕ) = 2 - 1 from rfl, show (2 : ℕ) = 3 - 1 from rfl,
    show (3 : ℕ) = 4 - 1 from rfl, show (4 : ℕ) = 5 - 1 from rfl,
    show (5 : ℕ) = 6 - 1 from rfl, show (6 : ℕ) = 7 - 1 from rfl,
    show (7 : ℕ) = 8 - 1 from rfl, show (8 : ℕ) = 9 - 1 from rfl,
    show (9 : ℕ) = 10 - 1 from rfl, matrixApd_pred_one (by decide : 1 ≤ 2),
    matrixApd_pred_one (by decide : 1 ≤ 3), matrixApd_pred_one (by decide : 1 ≤ 4),
    matrixApd_pred_one (by decide : 1 ≤ 5), matrixApd_pred_one (by decide : 1 ≤ 6),
    matrixApd_pred_one (by decide : 1 ≤ 7), matrixApd_pred_one (by decide : 1 ≤ 8),
    matrixApd_pred_one (by decide : 1 ≤ 9), matrixApd_pred_one (by decide : 1 ≤ 10)]
  decide

/-! ### 2. Standard Circulant Matrix $C_n$ -/

/-- The $n$-th order **standard circulant matrix** $C_n$ with $(i, j)$-entry
$((j + i - 2) \bmod n) + 1$ in 1-based indexing, defined via canonical
`Matrix.backCirculant`. -/
public abbrev stdCirculantMatrix (R : Type*) [NatCast R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.backCirculant (fun k : Fin n ↦ ((k.1 + 1 : ℕ) : R))

/-- Definitional unfolding of `stdCirculantMatrix`. -/
theorem stdCirculantMatrix_def (R : Type*) [NatCast R] (n : ℕ) :
    stdCirculantMatrix R n = Matrix.backCirculant (fun k : Fin n ↦ ((k.1 + 1 : ℕ) : R)) := by
  rfl

/-- Entrywise modular formula for the standard circulant matrix $C_n$. -/
theorem stdCirculantMatrix_apply (R : Type*) [NatCast R] (n : ℕ) (i j : Fin n) :
    stdCirculantMatrix R n i j = (((j.1 + i.1) % n + 1 : ℕ) : R) := by
  rw [stdCirculantMatrix_def, Matrix.backCirculant_apply]
  congr 2
  rw [Fin.val_add, Nat.add_comm]

/-- Equivalence between the back-circulant representation $C_n$ and the column-negated
forward circulant matrix `Matrix.circulant` (since $i - (-j) = i + j$ in `Fin n`). -/
theorem stdCirculantMatrix_eq_circulant_submatrix_neg (R : Type*) [NatCast R] (n : ℕ) :
    stdCirculantMatrix R n =
      (Matrix.circulant (fun k : Fin n ↦ ((k.1 + 1 : ℕ) : R))).submatrix id Neg.neg := by
  ext i j
  rcases n with _ | m
  · exact Fin.elim0 i
  · rw [stdCirculantMatrix_def, Matrix.backCirculant_apply, Matrix.submatrix_apply, id_eq,
      Matrix.circulant_apply, sub_neg_eq_add]

/-- The standard circulant matrix $C_n$ is back-circulant. -/
theorem isBackCirculant_stdCirculantMatrix (R : Type*) [NatCast R] (n : ℕ) :
    Matrix.IsBackCirculant (stdCirculantMatrix R n) :=
  Matrix.isBackCirculant_backCirculant _

/-- The standard circulant matrix $C_n$ is symmetric. -/
theorem isSymm_stdCirculantMatrix (R : Type*) [NatCast R] (n : ℕ) :
    (stdCirculantMatrix R n).IsSymm :=
  Matrix.isSymm_backCirculant _

private def circulantCarryMatrix (R : Type*) [Zero R] [One R] (n : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if n ≤ i.1 + j.1 then 1 else 0

private lemma stdCirculantMatrix_add_carry {n : ℕ} {R : Type*} [CommRing R] (i j : Fin n) :
    stdCirculantMatrix R n i j + (n : R) * circulantCarryMatrix R n i j =
      ((j.1 + i.1 + 1 : ℕ) : R) := by
  simp only [stdCirculantMatrix_apply, circulantCarryMatrix, Matrix.of_apply]
  have hi : i.1 < n := i.2
  have hj : j.1 < n := j.2
  split_ifs with hle
  · have hmod : (j.1 + i.1) % n = j.1 + i.1 - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have hnat : (j.1 + i.1 - n + 1) + n = j.1 + i.1 + 1 := by omega
    have hcast : (((j.1 + i.1 - n + 1 : ℕ) : R) + (n : R)) =
        (((j.1 + i.1 - n + 1) + n : ℕ) : R) := by push_cast; ring
    rw [mul_one, hcast, hnat]
  · have hmod : (j.1 + i.1) % n = j.1 + i.1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod, mul_zero, add_zero]

private lemma matrixPermFunc_stdCirculantMatrix_eq_sub {n : ℕ} {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin n)) :
    matrixPermFunc (stdCirculantMatrix R n) σ =
      ((n ^ 2 : ℕ) : R) - (n : R) * matrixPermFunc (circulantCarryMatrix R n) σ := by
  rw [eq_sub_iff_add_eq]
  simp only [matrixPermFunc_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    stdCirculantMatrix_add_carry]
  have hsum :
      ∑ i : Fin n, (((σ i).1 + i.1 + 1 : ℕ) : R) =
        (((∑ i : Fin n, (σ i).1) + (∑ i : Fin n, i.1) + n : ℕ) : R) := by
    push_cast
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  rw [hsum]
  congr 1
  have hperm : ∑ i : Fin n, (σ i).1 = ∑ i : Fin n, i.1 :=
    Equiv.sum_comp σ (fun i : Fin n ↦ i.1)
  rw [hperm, sum_univ_fin_eq_triangular]
  have htri := two_mul_triangular (n - 1)
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel] at htri ⊢
    have hsq : (m + 1) ^ 2 = m * (m + 1) + (m + 1) := by ring
    omega

private lemma det_circulantCarryMatrix_updateRow_ne_zero {n : ℕ} {R : Type*} [CommRing R]
    {u : Fin n} (hu : u ≠ ⟨0, Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 u)⟩) :
    ((circulantCarryMatrix R n).updateRow u 1).det = 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 u)
  refine Matrix.det_eq_zero_of_row_eq_zero ⟨0, hn⟩ fun j ↦ ?_
  rw [Matrix.updateRow_ne hu.symm]
  simp [circulantCarryMatrix]

private noncomputable def reverseTailPerm (n : ℕ) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.Perm.extendDomain (Fin.revPerm : Equiv.Perm (Fin n))
    (Equiv.ofInjective Fin.succ (Fin.succ_injective n))

private lemma reverseTailPerm_zero (n : ℕ) : reverseTailPerm n 0 = 0 := by
  refine Equiv.Perm.extendDomain_apply_not_subtype _ _ ?_
  rintro ⟨k, hk⟩
  exact Fin.succ_ne_zero k hk

private lemma reverseTailPerm_succ (n : ℕ) (k : Fin n) :
    reverseTailPerm n k.succ = (Fin.revPerm k).succ :=
  Equiv.Perm.extendDomain_apply_image _ _ k

private lemma sign_reverseTailPerm (n : ℕ) :
    Perm.sign (reverseTailPerm n) = (-1) ^ triangular (n - 1) := by
  have htri : n * (n - 1) / 2 = triangular (n - 1) := by
    rw [triangular_def]
    cases n with
    | zero => simp
    | succ k => simp [Nat.mul_comm]
  rw [reverseTailPerm, Equiv.Perm.sign_extendDomain, Fin.sign_revPerm, Nat.choose_two_right, htri]

private lemma det_circulantCarryMatrix_updateRow_zero {n : ℕ} {R : Type*} [CommRing R]
    (hn : 2 ≤ n) :
    ((circulantCarryMatrix R n).updateRow ⟨0, by omega⟩ 1).det =
      ((-1 : ℤ) ^ triangular (n - 2) : R) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hsub : m.succ - 2 = m - 1 := rfl
  rw [hsub, Matrix.det_apply, Finset.sum_eq_single (reverseTailPerm m)]
  · change Perm.sign (reverseTailPerm m) •
        ∏ i : Fin (m + 1),
          ((circulantCarryMatrix R (m + 1)).updateRow 0 1) (reverseTailPerm m i) i =
      ((-1 : ℤ) ^ triangular (m - 1) : R)
    have hprod :
        ∏ i : Fin (m + 1),
          ((circulantCarryMatrix R (m + 1)).updateRow 0 1) (reverseTailPerm m i) i = 1 := by
      rw [Fin.prod_univ_succ]
      simp only [reverseTailPerm_zero, Matrix.updateRow_self, Pi.one_apply, one_mul]
      refine Finset.prod_eq_one fun k _ ↦ ?_
      rw [reverseTailPerm_succ, Matrix.updateRow_ne (Fin.succ_ne_zero _)]
      simp only [circulantCarryMatrix, Matrix.of_apply, Fin.val_succ, Fin.revPerm_apply,
        Fin.val_rev, ite_eq_left_iff, not_le]
      intro hlt
      omega
    rw [hprod, Units.smul_def, zsmul_eq_mul, mul_one, sign_reverseTailPerm]
    push_cast
    rfl
  · intro σ _ hσ
    change Perm.sign σ •
        ∏ i : Fin (m + 1),
          ((circulantCarryMatrix R (m + 1)).updateRow 0 1) (σ i) i = 0
    by_cases hall : ∀ k : Fin m, m + 1 ≤ (k.succ).1 + (σ k.succ).1
    · exfalso
      apply hσ
      have hsucc_eq : ∀ r : ℕ, r < m → ∀ (k : Fin m), k.1 = r →
          (σ k.succ).1 = m - r := by
        intro r
        induction r using Nat.strong_induction_on with
        | ind r ih =>
          intro hrm k hkr
          have hge : m + 1 ≤ (k.succ).1 + (σ k.succ).1 := hall k
          have hlt : (σ k.succ).1 < m + 1 := (σ k.succ).2
          have hne_prev : ∀ s < r, (σ k.succ).1 ≠ m - s := by
            intro s hsr heq
            have hsm : s < m := lt_trans hsr hrm
            let ks : Fin m := ⟨s, hsm⟩
            have hks_eq : (σ ks.succ).1 = m - s := ih s hsr hsm ks rfl
            have hinj : k.succ = ks.succ := σ.injective (Fin.ext (heq.trans hks_eq.symm))
            have hk_eq : k = ks := Fin.succ_injective m hinj
            have : r = s := by rw [← hkr, hk_eq]
            omega
          by_contra hne_mr
          have hgt_mr : m - r < (σ k.succ).1 := by
            simp only [Fin.val_succ] at hge
            omega
          have hs_lt : m - (σ k.succ).1 < r := by omega
          exact hne_prev (m - (σ k.succ).1) hs_lt (by omega)
      have hsucc_val : ∀ k : Fin m, σ k.succ = reverseTailPerm m k.succ := by
        intro k
        rw [reverseTailPerm_succ]
        ext
        simp only [Fin.val_succ, Fin.revPerm_apply, Fin.val_rev]
        have := hsucc_eq k.1 k.2 k rfl
        omega
      have hzero_val : σ 0 = 0 := by
        by_contra hne0
        obtain ⟨k, hk⟩ := Fin.eq_succ_of_ne_zero hne0
        have hinj : σ 0 = σ (Fin.revPerm k).succ := by
          rw [hk, hsucc_val (Fin.revPerm k), reverseTailPerm_succ, Fin.revPerm_apply,
            Fin.revPerm_apply, Fin.rev_rev]
        exact Fin.succ_ne_zero (Fin.revPerm k) (σ.injective hinj).symm
      ext i
      refine Fin.cases ?_ (fun k ↦ congr_arg Fin.val (hsucc_val k)) i
      exact congr_arg Fin.val (hzero_val.trans (reverseTailPerm_zero m).symm)
    · push Not at hall
      rcases hall with ⟨k, hk⟩
      by_cases h0 : σ k.succ = 0
      · have hσ0 : σ 0 ≠ 0 := by
          intro hσ0
          exact Fin.succ_ne_zero k (σ.injective (h0.trans hσ0.symm))
        have hzero :
            ((circulantCarryMatrix R (m + 1)).updateRow 0 1) (σ 0) 0 = 0 := by
          rw [Matrix.updateRow_ne hσ0]
          simp only [circulantCarryMatrix, Matrix.of_apply, Fin.val_zero, add_zero,
            ite_eq_right_iff]
          intro hge
          have hlt := (σ 0).2
          omega
        have hprod0 :
            (∏ i : Fin (m + 1),
              ((circulantCarryMatrix R (m + 1)).updateRow 0 1) (σ i) i) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (m + 1))) hzero
        rw [hprod0, smul_zero]
      · have hzero :
            ((circulantCarryMatrix R (m + 1)).updateRow 0 1) (σ k.succ) k.succ = 0 := by
          rw [Matrix.updateRow_ne h0]
          simp only [circulantCarryMatrix, Matrix.of_apply, ite_eq_right_iff]
          intro hge
          omega
        have hprod0 :
            (∏ i : Fin (m + 1),
              ((circulantCarryMatrix R (m + 1)).updateRow 0 1) (σ i) i) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k.succ) hzero
        rw [hprod0, smul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- For all $n \ge 2$, the $(n-1)$-th Alternating Power Difference of the standard circulant
matrix $C_n$ is given by
$\mathrm{APD}_{n-1}(C_n) = (-1)^{T_{n-1}} n^{n-2} \mathrm{APD}_{n-1}(\mathrm{fix}) =
(-1)^{T_{n-1}} n^{n-2} n!$. -/
theorem matrixApd_pred_stdCirculantMatrix {n : ℕ} {R : Type*} [CommRing R] (hn : 2 ≤ n) :
    matrixApd (n - 1) (stdCirculantMatrix R n) =
      ((-1 : ℤ) ^ triangular (n - 1) : R) * ((n : R) ^ (n - 2)) *
        matrixApd (n - 1) (1 : Matrix (Fin n) (Fin n) R) := by
  have hfun : matrixPermFunc (stdCirculantMatrix R n) =
      fun σ ↦ ((n ^ 2 : ℕ) : R) - (n : R) * matrixPermFunc (circulantCarryMatrix R n) σ := by
    ext σ
    exact matrixPermFunc_stdCirculantMatrix_eq_sub σ
  rw [matrixApd_def, hfun, apd_const_sub_mul_of_vanish hn _ _
    (fun k _ hkm ↦ matrixApd_eq_zero_of_lt (by omega) _)]
  have hcarry :
      apd (n - 1) (matrixPermFunc (circulantCarryMatrix R n)) =
        ((n - 1).factorial : R) * ((-1 : ℤ) ^ triangular (n - 2) : R) := by
    change matrixApd (n - 1) (circulantCarryMatrix R n) = _
    rw [matrixApd_pred_eq_factorial_mul_sum_det (by omega)]
    congr 1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Fin.sum_univ_succ]
    have h0 : ((circulantCarryMatrix R m.succ).updateRow 0 1).det =
        ((-1 : ℤ) ^ triangular (m.succ - 2) : R) :=
      det_circulantCarryMatrix_updateRow_zero hn
    rw [h0]
    have hrest : ∑ i : Fin m, ((circulantCarryMatrix R (m + 1)).updateRow i.succ 1).det = 0 :=
      Finset.sum_eq_zero fun i _ ↦ det_circulantCarryMatrix_updateRow_ne_zero (Fin.succ_ne_zero i)
    rw [hrest, add_zero]
  rw [hcarry, matrixApd_pred_one (by omega)]
  have htri : triangular (n - 1) = triangular (n - 2) + (n - 1) := by
    have h := triangular_succ (n - 2)
    have heq : n - 2 + 1 = n - 1 := by omega
    rw [heq] at h
    exact h
  have hpow_n : (n : R) ^ (n - 1) = (n : R) ^ (n - 2) * (n : R) := by
    have heq : n - 1 = (n - 2) + 1 := by omega
    rw [heq, pow_succ]
  have hfac : ((n - 1).factorial : R) * (n : R) = (n.factorial : R) := by
    rw [← Nat.cast_mul, mul_comm, Nat.mul_factorial_pred (Nat.ne_of_gt (by omega : 0 < n))]
  have hsign : (-(n : R)) ^ (n - 1) = ((-1 : ℤ) ^ (n - 1) : R) * (n : R) ^ (n - 1) := by
    rw [neg_eq_neg_one_mul, mul_pow]
    push_cast
    rfl
  rw [hsign, htri, pow_add, hpow_n]
  push_cast
  calc
    ((-1 : R) ^ (n - 1) * ((n : R) ^ (n - 2) * (n : R))) *
        (((n - 1).factorial : R) * (-1 : R) ^ triangular (n - 2))
      = ((-1 : R) ^ triangular (n - 2) * (-1 : R) ^ (n - 1)) * (n : R) ^ (n - 2) *
          (((n - 1).factorial : R) * (n : R)) := by ring
    _ = ((-1 : R) ^ triangular (n - 2) * (-1 : R) ^ (n - 1)) * (n : R) ^ (n - 2) *
          (n.factorial : R) := by rw [hfac]

/-- Closed-form specialization over `ℤ` for $\mathrm{APD}_{n-1}(C_n)$ in terms of
$\mathrm{APD}_{n-1}(\mathrm{fix})$. -/
theorem apd_pred_stdCirculantMatrix_eq_fixCount {n : ℕ} (hn : 2 ≤ n) :
    matrixApd (n - 1) (stdCirculantMatrix ℤ n) =
      (-1 : ℤ) ^ triangular (n - 1) * (n : ℤ) ^ (n - 2) * apd (n - 1) (fixCount (n := n)) := by
  rw [matrixApd_pred_stdCirculantMatrix hn, apd_pred_fixCount (by omega),
    matrixApd_pred_one (by omega)]
  simp

/-- For all $n \ge 2$, the first appearance degree of the standard circulant matrix $C_n$
coincides with $m_1(\mathrm{fix}) = n - 1$. -/
theorem matrixFirstAppearanceDegree_stdCirculantMatrix {n : ℕ} {R : Type*} [CommRing R]
    [CharZero R] (hn : 2 ≤ n) :
    matrixFirstAppearanceDegree (stdCirculantMatrix R n) = ((n - 1 : ℕ) : WithTop ℕ) := by
  rw [matrixFirstAppearanceDegree_eq_coe_iff]
  refine ⟨by omega, ?_, fun k _ hkm ↦ matrixApd_eq_zero_of_lt (by omega) _⟩
  rw [matrixApd_pred_stdCirculantMatrix hn, matrixApd_pred_one (by omega)]
  have hnat : ((n : R) ^ (n - 2)) * (n.factorial : R) =
      (((n ^ (n - 2) * n.factorial : ℕ)) : R) := by push_cast; ring
  rw [mul_assoc, hnat]
  have hpos : (((n ^ (n - 2) * n.factorial : ℕ)) : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (Nat.factorial_ne_zero n))
  rcases Nat.even_or_odd (triangular (n - 1)) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h1 : ((-1 : ℤ) ^ triangular (n - 1) : R) = 1 := by
      rw [hk, ← two_mul, pow_mul]
      norm_num
    rw [h1, one_mul]
    exact hpos
  · have hm1 : ((-1 : ℤ) ^ triangular (n - 1) : R) = -1 := by
      rw [hk, pow_add, pow_mul]
      norm_num
    rw [hm1, neg_one_mul, neg_ne_zero]
    exact hpos

/-- For all $n \ge 2$, the first appearance degree of the standard circulant matrix $C_n$
coincides with that of the fixed-point function $\mathrm{fix}$. -/
theorem matrixFirstAppearanceDegree_stdCirculantMatrix_eq_fixCount {n : ℕ} (hn : 2 ≤ n) :
    matrixFirstAppearanceDegree (stdCirculantMatrix ℤ n) =
      firstAppearanceDegree (fixCount (n := n)) := by
  rw [matrixFirstAppearanceDegree_stdCirculantMatrix hn, firstAppearanceDegree_fixCount hn]

/-- Exact verification of first appearance degrees $m_1(C_n) = n - 1$ and integer values
$\mathrm{APD}_{n-1}(C_n)$ for $2 \le n \le 10$. -/
theorem table_circulant_apd :
    (∀ n, 2 ≤ n → n ≤ 10 →
      matrixFirstAppearanceDegree (stdCirculantMatrix ℤ n) = ((n - 1 : ℕ) : WithTop ℕ)) ∧
    matrixApd 1 (stdCirculantMatrix ℤ 2) = -2 ∧
    matrixApd 2 (stdCirculantMatrix ℤ 3) = -18 ∧
    matrixApd 3 (stdCirculantMatrix ℤ 4) = 384 ∧
    matrixApd 4 (stdCirculantMatrix ℤ 5) = 15000 ∧
    matrixApd 5 (stdCirculantMatrix ℤ 6) = -933120 ∧
    matrixApd 6 (stdCirculantMatrix ℤ 7) = -84707280 ∧
    matrixApd 7 (stdCirculantMatrix ℤ 8) = 10569646080 ∧
    matrixApd 8 (stdCirculantMatrix ℤ 9) = 1735643790720 ∧
    matrixApd 9 (stdCirculantMatrix ℤ 10) = -362880000000000 := by
  refine ⟨fun n hn _ ↦ matrixFirstAppearanceDegree_stdCirculantMatrix hn, ?_⟩
  rw [show (1 : ℕ) = 2 - 1 from rfl, show (2 : ℕ) = 3 - 1 from rfl,
    show (3 : ℕ) = 4 - 1 from rfl, show (4 : ℕ) = 5 - 1 from rfl,
    show (5 : ℕ) = 6 - 1 from rfl, show (6 : ℕ) = 7 - 1 from rfl,
    show (7 : ℕ) = 8 - 1 from rfl, show (8 : ℕ) = 9 - 1 from rfl,
    show (9 : ℕ) = 10 - 1 from rfl,
    matrixApd_pred_stdCirculantMatrix (by decide : 2 ≤ 2),
    matrixApd_pred_stdCirculantMatrix (by decide : 2 ≤ 3),
    matrixApd_pred_stdCirculantMatrix (by decide : 2 ≤ 4),
    matrixApd_pred_stdCirculantMatrix (by decide : 2 ≤ 5),
    matrixApd_pred_stdCirculantMatrix (by decide : 2 ≤ 6),
    matrixApd_pred_stdCirculantMatrix (by decide : 2 ≤ 7),
    matrixApd_pred_stdCirculantMatrix (by decide : 2 ≤ 8),
    matrixApd_pred_stdCirculantMatrix (by decide : 2 ≤ 9),
    matrixApd_pred_stdCirculantMatrix (by decide : 2 ≤ 10),
    matrixApd_pred_one (by decide : 1 ≤ 2),
    matrixApd_pred_one (by decide : 1 ≤ 3),
    matrixApd_pred_one (by decide : 1 ≤ 4),
    matrixApd_pred_one (by decide : 1 ≤ 5),
    matrixApd_pred_one (by decide : 1 ≤ 6),
    matrixApd_pred_one (by decide : 1 ≤ 7),
    matrixApd_pred_one (by decide : 1 ≤ 8),
    matrixApd_pred_one (by decide : 1 ≤ 9),
    matrixApd_pred_one (by decide : 1 ≤ 10)]
  decide

end Papers.arxiv_2512_18169
