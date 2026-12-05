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

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import Papers.arxiv_2512_18169.Defs

import Mathlib.LinearAlgebra.Lagrange

/-!
# Cauchy Determinant and Explicit Integer Inverse of the Hilbert Matrix

This module formalizes Section 8.3 (Theorem 1 `\label{eq:hilbert-det}`) and Section 8.3.1 of
Kenichi Takemura, *Alternating Power Difference and Matrix Symmetry: Closed-Form Formulas for
the First Appearance Degree $m_1$* (`arXiv:2512.18169v1`), proving Cauchy's factorial determinant
formula and the explicit integer inverse matrix $H_n^{-1}$ for the $n$-th order Hilbert matrix
$H_n$ over any field $K$ of characteristic zero under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_18169.det_hilbertMatrix_eq_prod_Icc`: Cauchy's closed-form determinant
  $\det(H_n) = \bigl(\prod_{k=1}^{n-1} (k!)^4\bigr) / \bigl(\prod_{k=1}^{2n-1} k!\bigr)$.
* `Papers.arxiv_2512_18169.hilbertInvMatrix`,
  `Papers.arxiv_2512_18169.hilbertInvMatrix_def`,
  `Papers.arxiv_2512_18169.hilbertInvMatrix_apply`,
  `Papers.arxiv_2512_18169.hilbertInvMatrix_transpose`,
  `Papers.arxiv_2512_18169.hilbertMatrix_mul_hilbertInvMatrix`,
  `Papers.arxiv_2512_18169.hilbertInvMatrix_mul_hilbertMatrix`,
  `Papers.arxiv_2512_18169.hilbertMatrix_inv`: explicit formula for the inverse Hilbert matrix
  $(H_n^{-1})_{i, j} = (-1)^{i+j} (i+j-1) \binom{n+i-1}{n-j} \binom{n+j-1}{n-i}
  \binom{i+j-2}{i-1}^2$ (in 1-based indexing), its symmetry, and two-sided inverse proofs.
-/

public section

namespace Papers.arxiv_2512_18169

open Finset Matrix Polynomial

/-! ### 1. Cauchy factorial determinant formula -/

private lemma prod_range_factorial_eq_prod_Icc (m : ℕ) :
    ∏ k ∈ Finset.range m, k.factorial = ∏ k ∈ Finset.Icc 1 (m - 1), k.factorial := by
  rcases m with _ | d
  · simp
  · have hsplit : Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot : (0 : ℕ) ∉ Finset.Icc 1 d := by
      simp
    rw [Nat.add_sub_cancel, hsplit, Finset.prod_insert hnot, Nat.factorial_zero, one_mul]

private lemma prod_fin_factorial_eq_prod_Icc (n : ℕ) :
    ∏ i : Fin n, i.1.factorial = ∏ k ∈ Finset.Icc 1 (n - 1), k.factorial := by
  rw [Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ k.factorial) n, prod_range_factorial_eq_prod_Icc]

private lemma prod_fin_factorial_mul_add_eq_prod_Icc (n : ℕ) :
    (∏ i : Fin n, i.1.factorial) * (∏ i : Fin n, (n + i.1).factorial) =
      ∏ k ∈ Finset.Icc 1 (2 * n - 1), k.factorial := by
  rw [Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ k.factorial) n,
    Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ (n + k).factorial) n,
    ← Finset.prod_range_add (fun k : ℕ ↦ k.factorial) n n, ← two_mul,
    prod_range_factorial_eq_prod_Icc]

/-- Cauchy's closed-form determinant formula for the $n$-th order Hilbert matrix over any field
$K$ of characteristic zero:
$\det(H_n) = \bigl(\prod_{k=1}^{n-1} (k!)^4\bigr) / \bigl(\prod_{k=1}^{2n-1} k!\bigr)$. -/
theorem det_hilbertMatrix_eq_prod_Icc (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (Matrix.hilbertMatrix K n).det =
      (∏ k ∈ Finset.Icc 1 (n - 1), (k.factorial : K) ^ 4) /
        (∏ k ∈ Finset.Icc 1 (2 * n - 1), (k.factorial : K)) := by
  rw [Matrix.det_hilbertMatrix, Finset.prod_div_distrib]
  have hfac_ne : (∏ i : Fin n, (i.1.factorial : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hden_ne : (∏ k ∈ Finset.Icc 1 (2 * n - 1), (k.factorial : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_eq_div_iff
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    hden_ne]
  apply mul_left_cancel₀ hfac_ne
  have hnum :
      (∏ i : Fin n, (i.1.factorial : K)) * (∏ i : Fin n, (i.1.factorial : K) ^ 3) =
        ∏ k ∈ Finset.Icc 1 (n - 1), (k.factorial : K) ^ 4 := by
    rw [← Finset.prod_mul_distrib]
    have hpow4 : (∏ i : Fin n, (i.1.factorial : K) * (i.1.factorial : K) ^ 3) =
        (∏ i : Fin n, (i.1.factorial : K)) ^ 4 := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ ↦ by ring
    have hbase :
        (∏ i : Fin n, (i.1.factorial : K)) =
          ∏ k ∈ Finset.Icc 1 (n - 1), (k.factorial : K) := by
      exact_mod_cast prod_fin_factorial_eq_prod_Icc n
    rw [hpow4, hbase, Finset.prod_pow]
  have hden :
      (∏ i : Fin n, (i.1.factorial : K)) * (∏ i : Fin n, ((n + i.1).factorial : K)) =
        ∏ k ∈ Finset.Icc 1 (2 * n - 1), (k.factorial : K) := by
    exact_mod_cast prod_fin_factorial_mul_add_eq_prod_Icc n
  rw [← mul_assoc, hnum, mul_left_comm, ← hden]

/-! ### 2. Explicit inverse matrix $H_n^{-1}$ -/

/-- The explicit integer inverse matrix $H_n^{-1}$ of the $n$-th order Hilbert matrix, with
$(i, j)$-entry $(-1)^{i+j} (i+j-1) \binom{n+i-1}{n-j} \binom{n+j-1}{n-i} \binom{i+j-2}{i-1}^2$
in 1-based indexing. -/
def hilbertInvMatrix (R : Type*) [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    ((-1 : ℤ) ^ (i.1 + j.1) : R) * ((i.1 + j.1 + 1 : ℕ) : R) *
      (((n + i.1).choose (n - 1 - j.1) : ℕ) : R) *
      (((n + j.1).choose (n - 1 - i.1) : ℕ) : R) *
      ((((i.1 + j.1).choose i.1 : ℕ) : R) ^ 2)

/-- Definitional unfolding of `hilbertInvMatrix`. -/
theorem hilbertInvMatrix_def (R : Type*) [CommRing R] (n : ℕ) :
    hilbertInvMatrix R n = Matrix.of fun i j : Fin n ↦
      ((-1 : ℤ) ^ (i.1 + j.1) : R) * ((i.1 + j.1 + 1 : ℕ) : R) *
        (((n + i.1).choose (n - 1 - j.1) : ℕ) : R) *
        (((n + j.1).choose (n - 1 - i.1) : ℕ) : R) *
        ((((i.1 + j.1).choose i.1 : ℕ) : R) ^ 2) := by rfl

@[simp, grind =]
theorem hilbertInvMatrix_apply (R : Type*) [CommRing R] (n : ℕ) (i j : Fin n) :
    hilbertInvMatrix R n i j =
      ((-1 : ℤ) ^ (i.1 + j.1) : R) * ((i.1 + j.1 + 1 : ℕ) : R) *
        (((n + i.1).choose (n - 1 - j.1) : ℕ) : R) *
        (((n + j.1).choose (n - 1 - i.1) : ℕ) : R) *
        ((((i.1 + j.1).choose i.1 : ℕ) : R) ^ 2) := by rfl

@[simp]
theorem hilbertInvMatrix_transpose (R : Type*) [CommRing R] (n : ℕ) :
    (hilbertInvMatrix R n)ᵀ = hilbertInvMatrix R n := by
  ext i j
  simp only [Matrix.transpose_apply, hilbertInvMatrix_apply]
  rw [add_comm j.1 i.1, ← Nat.choose_symm_add]
  ring

private def hilbertNode (n : ℕ) (i : Fin n) : ℚ := -((i.1 + 1 : ℕ) : ℚ)

private lemma hilbertNode_injOn (n : ℕ) :
    Set.InjOn (hilbertNode n) (Finset.univ : Finset (Fin n)) := by
  intro a _ b _ h
  dsimp only [hilbertNode] at h
  have h1 : ((a.1 + 1 : ℕ) : ℚ) = ((b.1 + 1 : ℕ) : ℚ) := neg_inj.mp h
  have h2 : a.1 + 1 = b.1 + 1 := Nat.cast_injective h1
  exact Fin.ext (by omega)

private lemma natCast_ne_hilbertNode {n : ℕ} (m : ℕ) (i : Fin n) :
    (m : ℚ) ≠ hilbertNode n i := by
  dsimp only [hilbertNode]
  have hpos : (0 : ℚ) < ((i.1 + 1 : ℕ) : ℚ) := by positivity
  have hnonneg : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
  linarith

private lemma prod_erase_sub_nat_eq_factorial (n : ℕ) (j : Fin n) :
    (∏ k ∈ Finset.univ.erase j, ((j.1 : ℚ) - (k.1 : ℚ))) =
      ((-1 : ℚ) ^ (n - 1 - j.1)) * ((j.1.factorial * (n - 1 - j.1).factorial : ℕ) : ℚ) := by
  have hsplit : Finset.univ.erase j =
      (Finset.univ.filter (fun k : Fin n ↦ k < j)) ∪
        (Finset.univ.filter (fun k : Fin n ↦ j < k)) := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint (Finset.univ.filter (fun k : Fin n ↦ k < j))
      (Finset.univ.filter (fun k : Fin n ↦ j < k)) :=
    Finset.disjoint_left.mpr fun _ hk1 hk2 ↦
      lt_asymm (Finset.mem_filter.mp hk1).2 (Finset.mem_filter.mp hk2).2
  rw [hsplit, Finset.prod_union hdisj]
  have hleft :
      (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j), ((j.1 : ℚ) - (k.1 : ℚ))) =
        (j.1.factorial : ℚ) := by
    have hbij :
        (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j), ((j.1 : ℚ) - (k.1 : ℚ))) =
          ∏ r ∈ Finset.range j.1, ((r + 1 : ℕ) : ℚ) := by
      refine Finset.prod_bij (fun (k : Fin n) _ ↦ j.1 - 1 - k.1) ?_ ?_ ?_ ?_
      · intro k hk
        have hlt : k.1 < j.1 := (Finset.mem_filter.mp hk).2
        exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ h
        have h1 : k₁.1 < j.1 := (Finset.mem_filter.mp hk₁).2
        have h2 : k₂.1 < j.1 := (Finset.mem_filter.mp hk₂).2
        exact Fin.ext (by omega)
      · intro r hr
        rw [Finset.mem_range] at hr
        refine ⟨⟨j.1 - 1 - r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · change j.1 - 1 - r < j.1
          omega
        · dsimp only
          omega
      · intro k hk
        have hlt : k.1 < j.1 := (Finset.mem_filter.mp hk).2
        have hnat : j.1 - 1 - k.1 + 1 = j.1 - k.1 := by omega
        rw [hnat, Nat.cast_sub (le_of_lt hlt)]
    rw [hbij]
    exact_mod_cast Finset.prod_range_add_one_eq_factorial j.1
  have hright :
      (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ j < k), ((j.1 : ℚ) - (k.1 : ℚ))) =
        ((-1 : ℚ) ^ (n - 1 - j.1)) * ((n - 1 - j.1).factorial : ℚ) := by
    have hbij :
        (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ j < k), ((j.1 : ℚ) - (k.1 : ℚ))) =
          ∏ r ∈ Finset.range (n - 1 - j.1), ((-1 : ℚ) * ((r + 1 : ℕ) : ℚ)) := by
      refine Finset.prod_bij (fun (k : Fin n) _ ↦ k.1 - j.1 - 1) ?_ ?_ ?_ ?_
      · intro k hk
        have hlt : j.1 < k.1 := (Finset.mem_filter.mp hk).2
        exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ h
        have h1 : j.1 < k₁.1 := (Finset.mem_filter.mp hk₁).2
        have h2 : j.1 < k₂.1 := (Finset.mem_filter.mp hk₂).2
        exact Fin.ext (by omega)
      · intro r hr
        rw [Finset.mem_range] at hr
        refine ⟨⟨j.1 + 1 + r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · change j.1 < j.1 + 1 + r
          omega
        · dsimp only
          omega
      · intro k hk
        have hlt : j.1 < k.1 := (Finset.mem_filter.mp hk).2
        have hnat : k.1 - j.1 - 1 + 1 = k.1 - j.1 := by omega
        rw [hnat, Nat.cast_sub (le_of_lt hlt)]
        ring
    rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    exact_mod_cast Finset.prod_range_add_one_eq_factorial (n - 1 - j.1)
  rw [hleft, hright]
  push_cast
  ring

private lemma nodalWeight_hilbertNode_eq {n : ℕ} (i : Fin n) :
    Lagrange.nodalWeight Finset.univ (hilbertNode n) i =
      ((-1 : ℚ) ^ i.1) * (((i.1.factorial * (n - 1 - i.1).factorial : ℕ) : ℚ))⁻¹ := by
  rw [Lagrange.nodalWeight_eq_eval_nodal_erase_inv, Lagrange.eval_nodal]
  have hprod :
      (∏ k ∈ Finset.univ.erase i, (hilbertNode n i - hilbertNode n k)) =
        ((-1 : ℚ) ^ i.1) * ((i.1.factorial * (n - 1 - i.1).factorial : ℕ) : ℚ) := by
    have h1 :
        (∏ k ∈ Finset.univ.erase i, (hilbertNode n i - hilbertNode n k)) =
          ((-1 : ℚ) ^ (n - 1)) * ∏ k ∈ Finset.univ.erase i, ((i.1 : ℚ) - (k.1 : ℚ)) := by
      have h2 :
          (∏ k ∈ Finset.univ.erase i, (hilbertNode n i - hilbertNode n k)) =
            ∏ k ∈ Finset.univ.erase i, ((-1 : ℚ) * ((i.1 : ℚ) - (k.1 : ℚ))) :=
        Finset.prod_congr rfl fun k _ ↦ by dsimp only [hilbertNode]; push_cast; ring
      rw [h2, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [h1, prod_erase_sub_nat_eq_factorial]
    have hsign : ((-1 : ℚ) ^ (n - 1)) * ((-1 : ℚ) ^ (n - 1 - i.1)) = (-1 : ℚ) ^ i.1 := by
      have hsum : (n - 1) + (n - 1 - i.1) = 2 * (n - 1 - i.1) + i.1 := by omega
      rw [← pow_add, hsum, pow_add, pow_mul]
      norm_num
    calc
      ((-1 : ℚ) ^ (n - 1)) *
          (((-1 : ℚ) ^ (n - 1 - i.1)) * ((i.1.factorial * (n - 1 - i.1).factorial : ℕ) : ℚ))
        = (((-1 : ℚ) ^ (n - 1)) * ((-1 : ℚ) ^ (n - 1 - i.1))) *
            ((i.1.factorial * (n - 1 - i.1).factorial : ℕ) : ℚ) := by ring
      _ = (-1 : ℚ) ^ i.1 * ((i.1.factorial * (n - 1 - i.1).factorial : ℕ) : ℚ) := by rw [hsign]
  have hinv_sign : ((-1 : ℚ) ^ i.1)⁻¹ = (-1 : ℚ) ^ i.1 := by
    rw [← inv_pow]
    norm_num
  rw [hprod, mul_inv, hinv_sign]

private lemma prod_fin_add_succ_eq_factorial_div (n m : ℕ) :
    (∏ k : Fin n, ((m + k.1 + 1 : ℕ) : ℚ)) =
      (((m + n).factorial : ℚ) / (m.factorial : ℚ)) := by
  have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [eq_div_iff hm_ne, mul_comm]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← mul_assoc, ih]
    have hnat : (m + n).factorial * (m + n + 1) = (m + (n + 1)).factorial := by
      have heq : m + (n + 1) = (m + n) + 1 := by omega
      rw [heq, Nat.factorial_succ, mul_comm]
    exact_mod_cast hnat

private lemma hilbertInvMatrix_rat_entry_eq_ratio (n : ℕ) (i j : Fin n) :
    hilbertInvMatrix ℚ n i j =
      ((-1 : ℚ) ^ (i.1 + j.1)) *
        (((n + i.1).factorial * (n + j.1).factorial : ℕ) : ℚ) /
        (((i.1 + j.1 + 1) * (i.1.factorial ^ 2 * j.1.factorial ^ 2 *
          ((n - 1 - i.1).factorial * (n - 1 - j.1).factorial)) : ℕ) : ℚ) := by
  rw [hilbertInvMatrix_apply]
  have hden_ne :
      (((i.1 + j.1 + 1) * (i.1.factorial ^ 2 * j.1.factorial ^ 2 *
        ((n - 1 - i.1).factorial * (n - 1 - j.1).factorial)) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega)
      (Nat.mul_ne_zero
        (Nat.mul_ne_zero (pow_ne_zero 2 (Nat.factorial_ne_zero _))
          (pow_ne_zero 2 (Nat.factorial_ne_zero _)))
        (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))))
  rw [eq_div_iff hden_ne]
  have hchoose1 := Nat.choose_mul_factorial_mul_factorial (by omega : n - 1 - j.1 ≤ n + i.1)
  have hchoose2 := Nat.choose_mul_factorial_mul_factorial (by omega : n - 1 - i.1 ≤ n + j.1)
  have hchoose3 := Nat.choose_mul_factorial_mul_factorial (by omega : i.1 ≤ i.1 + j.1)
  rw [show n + i.1 - (n - 1 - j.1) = i.1 + j.1 + 1 by omega] at hchoose1
  rw [show n + j.1 - (n - 1 - i.1) = i.1 + j.1 + 1 by omega] at hchoose2
  rw [show i.1 + j.1 - i.1 = j.1 by omega] at hchoose3
  have hnat_id :
      (i.1 + j.1 + 1) * (n + i.1).choose (n - 1 - j.1) * (n + j.1).choose (n - 1 - i.1) *
        ((i.1 + j.1).choose i.1) ^ 2 *
        ((i.1 + j.1 + 1) * (i.1.factorial ^ 2 * j.1.factorial ^ 2 *
          ((n - 1 - i.1).factorial * (n - 1 - j.1).factorial))) =
      (n + i.1).factorial * (n + j.1).factorial := by
    rw [← hchoose1, ← hchoose2, Nat.factorial_succ (i.1 + j.1), ← hchoose3]
    ring
  rw [show ((-1 : ℤ) ^ (i.1 + j.1) : ℚ) = (-1 : ℚ) ^ (i.1 + j.1) by push_cast; rfl,
    mul_assoc ((-1 : ℚ) ^ (i.1 + j.1)), mul_assoc ((-1 : ℚ) ^ (i.1 + j.1)),
    mul_assoc ((-1 : ℚ) ^ (i.1 + j.1)), mul_assoc ((-1 : ℚ) ^ (i.1 + j.1))]
  congr 1
  exact_mod_cast hnat_id

private theorem hilbertMatrix_mul_hilbertInvMatrix_rat (n : ℕ) :
    Matrix.hilbertMatrix ℚ n * hilbertInvMatrix ℚ n = 1 := by
  ext m j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j)
  let N : ℚ[X] := Lagrange.nodal (Finset.univ.erase j) (fun k : Fin n ↦ (k.1 : ℚ))
  have hN_deg : N.degree < (Finset.univ : Finset (Fin n)).card := by
    rw [Lagrange.degree_nodal, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin]
    exact Nat.cast_lt.mpr (by omega)
  have hinterp :
      N.eval (m.1 : ℚ) =
        (Lagrange.nodal Finset.univ (hilbertNode n)).eval (m.1 : ℚ) *
          ∑ i : Fin n,
            Lagrange.nodalWeight Finset.univ (hilbertNode n) i *
              ((m.1 : ℚ) - hilbertNode n i)⁻¹ * N.eval (hilbertNode n i) := by
    conv_lhs => rw [Lagrange.eq_interpolate (hilbertNode_injOn n) hN_deg]
    exact Lagrange.eval_interpolate_not_at_node _ fun i _ ↦ natCast_ne_hilbertNode m.1 i
  have hnodal_m :
      (Lagrange.nodal Finset.univ (hilbertNode n)).eval (m.1 : ℚ) =
        ((m.1 + n).factorial : ℚ) / (m.1.factorial : ℚ) := by
    rw [Lagrange.eval_nodal, ← prod_fin_add_succ_eq_factorial_div n m.1]
    exact Finset.prod_congr rfl fun k _ ↦ by dsimp only [hilbertNode]; push_cast; ring
  have hN_m : N.eval (m.1 : ℚ) =
      if m = j then
        ((-1 : ℚ) ^ (n - 1 - j.1)) * ((j.1.factorial * (n - 1 - j.1).factorial : ℕ) : ℚ)
      else 0 := by
    dsimp only [N]
    rw [Lagrange.eval_nodal]
    split_ifs with hmj
    · subst hmj
      exact prod_erase_sub_nat_eq_factorial n m
    · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmj, Finset.mem_univ m⟩) (sub_self _)
  have hN_vi : ∀ i : Fin n,
      N.eval (hilbertNode n i) =
        ((-1 : ℚ) ^ (n - 1)) * (((n + i.1).factorial : ℚ) /
          (((i.1 + j.1 + 1 : ℕ) : ℚ) * (i.1.factorial : ℚ))) := by
    intro i
    dsimp only [N, hilbertNode]
    rw [Lagrange.eval_nodal]
    have hprod_all :
        (∏ k : Fin n, (-((i.1 + 1 : ℕ) : ℚ) - (k.1 : ℚ))) =
          ((-1 : ℚ) ^ n) * (((n + i.1).factorial : ℚ) / (i.1.factorial : ℚ)) := by
      have h1 :
          (∏ k : Fin n, (-((i.1 + 1 : ℕ) : ℚ) - (k.1 : ℚ))) =
            ∏ k : Fin n, ((-1 : ℚ) * ((i.1 + k.1 + 1 : ℕ) : ℚ)) :=
        Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring
      rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        prod_fin_add_succ_eq_factorial_div, add_comm n i.1]
    have hmul_j :
        (∏ k ∈ Finset.univ.erase j, (-((i.1 + 1 : ℕ) : ℚ) - (k.1 : ℚ))) *
          (-((i.1 + j.1 + 1 : ℕ) : ℚ)) =
        ∏ k : Fin n, (-((i.1 + 1 : ℕ) : ℚ) - (k.1 : ℚ)) := by
      have hterm_j : -((i.1 + 1 : ℕ) : ℚ) - (j.1 : ℚ) = -((i.1 + j.1 + 1 : ℕ) : ℚ) := by
        push_cast; ring
      rw [← hterm_j, mul_comm]
      exact Finset.mul_prod_erase Finset.univ
        (fun k : Fin n ↦ -((i.1 + 1 : ℕ) : ℚ) - (k.1 : ℚ)) (Finset.mem_univ j)
    have hterm_ne : -((i.1 + j.1 + 1 : ℕ) : ℚ) ≠ 0 :=
      neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
    rw [(eq_div_iff hterm_ne).mpr (hmul_j.trans hprod_all)]
    have hpow : (-1 : ℚ) ^ n = (-1 : ℚ) ^ (n - 1) * (-1 : ℚ) := by
      rw [← pow_succ, show (n - 1) + 1 = n by omega]
    rw [hpow]
    have hij_ne : ((i.1 + j.1 + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hifac_ne : (i.1.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  have hH_entry : ∀ i : Fin n,
      ((m.1 : ℚ) - hilbertNode n i)⁻¹ = Matrix.hilbertMatrix ℚ n m i := fun i ↦ by
    rw [Matrix.hilbertMatrix_apply]; congr 1; dsimp only [hilbertNode]; push_cast; ring
  rw [hN_m, hnodal_m] at hinterp
  simp_rw [hH_entry, hN_vi] at hinterp
  let A_m : ℚ := (-1 : ℚ) ^ (n - 1) * (((m.1 + n).factorial : ℚ) / (m.1.factorial : ℚ))
  have hAm_ne : A_m ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num))
      (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  let B_j : ℚ :=
    (-1 : ℚ) ^ j.1 *
      (((n + j.1).factorial : ℚ) / ((j.1.factorial ^ 2 * (n - 1 - j.1).factorial : ℕ) : ℚ))
  have hterm_eq : ∀ i : Fin n,
      B_j * ((((m.1 + n).factorial : ℚ) / (m.1.factorial : ℚ)) *
        (Lagrange.nodalWeight Finset.univ (hilbertNode n) i * Matrix.hilbertMatrix ℚ n m i *
          ((-1 : ℚ) ^ (n - 1) * (((n + i.1).factorial : ℚ) /
            (((i.1 + j.1 + 1 : ℕ) : ℚ) * (i.1.factorial : ℚ)))))) =
      A_m * (Matrix.hilbertMatrix ℚ n m i * hilbertInvMatrix ℚ n i j) := by
    intro i
    rw [nodalWeight_hilbertNode_eq i, hilbertInvMatrix_rat_entry_eq_ratio n i j]
    dsimp only [A_m, B_j]
    rw [pow_add (-1 : ℚ) i.1 j.1]
    push_cast
    have hij1 : ((i.1 : ℚ) + (j.1 : ℚ) + 1) ≠ 0 := by
      rw [show (i.1 : ℚ) + (j.1 : ℚ) + 1 = ((i.1 + j.1 + 1 : ℕ) : ℚ) by push_cast; ring]
      exact Nat.cast_ne_zero.mpr (by omega)
    have hfi : (i.1.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfj : (j.1.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfm : (m.1.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfni : ((n - 1 - i.1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfnj : ((n - 1 - j.1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  apply mul_left_cancel₀ hAm_ne
  rw [Finset.mul_sum, ← Finset.sum_congr rfl (fun i _ ↦ hterm_eq i), ← Finset.mul_sum,
    ← Finset.mul_sum, ← hinterp]
  split_ifs with hmj
  · subst hmj
    rw [mul_one]
    dsimp only [A_m, B_j]
    have hsign : (-1 : ℚ) ^ m.1 * (-1 : ℚ) ^ (n - 1 - m.1) = (-1 : ℚ) ^ (n - 1) := by
      rw [← pow_add, show m.1 + (n - 1 - m.1) = n - 1 by omega]
    have hfm : (m.1.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfnm : ((n - 1 - m.1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [add_comm m.1 n, ← hsign]
    push_cast
    field_simp
  · rw [mul_zero, mul_zero]

/-- Over any field $K$ of characteristic zero, $H_n \cdot H_n^{-1} = I_n$. -/
theorem hilbertMatrix_mul_hilbertInvMatrix (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    Matrix.hilbertMatrix K n * hilbertInvMatrix K n = 1 := by
  let φ : ℚ →+* K := Rat.castHom K
  have hH : φ.mapMatrix (Matrix.hilbertMatrix ℚ n) = Matrix.hilbertMatrix K n := by
    ext i j; simp [Matrix.hilbertMatrix_apply]
  have hInv : φ.mapMatrix (hilbertInvMatrix ℚ n) = hilbertInvMatrix K n := by
    ext i j; simp [hilbertInvMatrix_apply]
  rw [← hH, ← hInv, ← map_mul, hilbertMatrix_mul_hilbertInvMatrix_rat, map_one]

/-- Over any field $K$ of characteristic zero, $H_n^{-1} \cdot H_n = I_n$. -/
theorem hilbertInvMatrix_mul_hilbertMatrix (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    hilbertInvMatrix K n * Matrix.hilbertMatrix K n = 1 := by
  rw [← hilbertInvMatrix_transpose K n, ← Matrix.hilbertMatrix_transpose n,
    ← Matrix.transpose_mul, hilbertMatrix_mul_hilbertInvMatrix, Matrix.transpose_one]

/-- Over any field $K$ of characteristic zero, the inverse of the $n$-th order Hilbert matrix is
given by the explicit integer matrix `hilbertInvMatrix K n`. -/
theorem hilbertMatrix_inv (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (Matrix.hilbertMatrix K n)⁻¹ = hilbertInvMatrix K n := by
  have hmul := hilbertMatrix_mul_hilbertInvMatrix K n
  calc
    (Matrix.hilbertMatrix K n)⁻¹ = (Matrix.hilbertMatrix K n)⁻¹ * 1 := (mul_one _).symm
    _ = (Matrix.hilbertMatrix K n)⁻¹ * (Matrix.hilbertMatrix K n * hilbertInvMatrix K n) := by
          rw [hmul]
    _ = hilbertInvMatrix K n :=
          Matrix.nonsing_inv_mul_cancel_left (Matrix.hilbertMatrix K n) (hilbertInvMatrix K n)
            (Matrix.isUnit_det_of_right_inverse hmul)

end Papers.arxiv_2512_18169
