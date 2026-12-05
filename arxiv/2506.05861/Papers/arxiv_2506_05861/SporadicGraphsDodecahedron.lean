module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystal Guo, Gordon F. Royle, "Cubic graphs
   with no eigenvalues in the interval (-2,0)", arXiv:2506.05861 (v1),
   https://arxiv.org/abs/2506.05861v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.Platonic
public import Papers.arxiv_2506_05861.CirculantFamily

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Adjacency Spectrum of the Dodecahedron Graph (`arXiv:2506.05861v1`)

This module computes the exact real adjacency characteristic polynomial of the dodecahedron graph
`SimpleGraph.dodecahedronGraph` (`G(10, 2)` on `Fin 20`) by reindexing its vertex set to
`Fin 10 × Fin 2` so that its adjacency matrix becomes a `10 × 10` block-circulant matrix with
`2 × 2` blocks, and applying `det_of_isBlockCirculant`. It concludes
`NoEigenvaluesInOpenNegTwoZero SimpleGraph.dodecahedronGraph` and records explicit root multiplicity
counts for `1` (`5`) and `3` (`1`) witnessing the typographic erratum in `easypart.tex:10`.

## Main declarations

- `Papers.«arxiv-2506.05861».charpoly_adjMatrix_dodecahedronGraph`: exact real adjacency
  characteristic polynomial `(X - 3) * (X ^ 2 - 5) ^ 3 * (X - 1) ^ 5 * X ^ 4 * (X + 2) ^ 4`.
- `Papers.«arxiv-2506.05861».noEigenvaluesInOpenNegTwoZero_dodecahedronGraph`: avoidance of
  `(-2, 0)`.
- `Papers.«arxiv-2506.05861».roots_count_one_dodecahedronGraph`,
  `Papers.«arxiv-2506.05861».roots_count_three_dodecahedronGraph`: root multiplicity witnesses for
  the `easypart.tex:10` erratum.

## Source correspondence

- `easypart.tex` (`10, 13`): spectrum of the dodecahedron graph `D` and avoidance of `(-2, 0)`.
-/

@[expose] public section

open scoped BigOperators Finset Matrix Polynomial

namespace Papers.arxiv_2506_05861

section Dodecahedron

private def dodBlockEquiv : Fin 10 × Fin 2 ≃ Fin 20 where
  toFun p := ⟨p.1.val + 10 * p.2.val, by omega⟩
  invFun j :=
    if h : j.val < 10 then (⟨j.val, h⟩, 0)
    else (⟨j.val - 10, by omega⟩, 1)
  left_inv p := by
    rcases p with ⟨i, a⟩
    fin_cases a
    · simp
    · simp [show ¬ (i.val + 10 < 10) by omega]
  right_inv j := by
    by_cases h : j.val < 10 <;> simp [h, Fin.ext_iff]
    omega

private lemma fin10_add_one_iff (p q : Fin 10) : (p.val + 1) % 10 = q.val ↔ q - p = 1 := by
  constructor
  · intro h
    have hpq : p + 1 = q := Fin.ext (by simpa [Fin.val_add] using h)
    rw [← hpq, add_sub_cancel_left]
  · intro h
    have hpq : p + 1 = q := by rw [← sub_add_cancel q p, h, add_comm]
    simpa [Fin.val_add] using congrArg Fin.val hpq

private lemma fin10_sub_one_iff (p q : Fin 10) : (q.val + 1) % 10 = p.val ↔ q - p = 9 := by
  rw [fin10_add_one_iff q p, show (9 : Fin 10) = -1 by decide]
  constructor <;> intro h
  · rw [← neg_sub p q, h]
  · rw [← neg_sub q p, h, neg_neg]

private lemma fin10_add_two_iff (p q : Fin 10) : (p.val + 2) % 10 = q.val ↔ q - p = 2 := by
  constructor
  · intro h
    have hpq : p + 2 = q := Fin.ext (by simpa [Fin.val_add] using h)
    rw [← hpq, add_sub_cancel_left]
  · intro h
    have hpq : p + 2 = q := by rw [← sub_add_cancel q p, h, add_comm]
    simpa [Fin.val_add] using congrArg Fin.val hpq

private lemma fin10_sub_two_iff (p q : Fin 10) : (q.val + 2) % 10 = p.val ↔ q - p = 8 := by
  rw [fin10_add_two_iff q p, show (8 : Fin 10) = -2 by decide]
  constructor <;> intro h
  · rw [← neg_sub p q, h]
  · rw [← neg_sub q p, h, neg_neg]

private lemma dod_adj_equiv_iff (p q : Fin 10) (a c : Fin 2) :
    SimpleGraph.dodecahedronGraph.Adj (dodBlockEquiv (p, a)) (dodBlockEquiv (q, c)) ↔
      (a = 0 ∧ c = 0 ∧ (q - p = 1 ∨ q - p = 9)) ∨
      (a = 0 ∧ c = 1 ∧ q - p = 0) ∨
      (a = 1 ∧ c = 0 ∧ q - p = 0) ∨
      (a = 1 ∧ c = 1 ∧ (q - p = 2 ∨ q - p = 8)) := by
  fin_cases a <;> fin_cases c
  · have h00 : SimpleGraph.dodecahedronGraph.Adj (dodBlockEquiv (p, 0)) (dodBlockEquiv (q, 0)) ↔
        q - p = 1 ∨ q - p = 9 := by
      rw [SimpleGraph.dodecahedronGraph_adj, SimpleGraph.dodDirAdj_eq_true,
        SimpleGraph.dodDirAdj_eq_true]
      simp only [dodBlockEquiv, Equiv.coe_fn_mk, Fin.val_zero, mul_zero, add_zero, Fin.isLt,
        true_and, show ¬ 10 ≤ p.val by omega, show ¬ 10 ≤ q.val by omega, false_and, or_false]
      rw [fin10_add_one_iff, fin10_sub_one_iff]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h
        refine ⟨fun hpq ↦ ?_, h⟩
        have h0 : q - p = 0 := sub_eq_zero.mpr (Fin.ext (by
          have := congrArg Fin.val hpq
          dsimp at this
          omega))
        rcases h with h1 | h1 <;> rw [h0] at h1 <;> revert h1 <;> decide
    simpa using h00
  · have h01 : SimpleGraph.dodecahedronGraph.Adj (dodBlockEquiv (p, 0)) (dodBlockEquiv (q, 1)) ↔
        q - p = 0 := by
      rw [SimpleGraph.dodecahedronGraph_adj, SimpleGraph.dodDirAdj_eq_true,
        SimpleGraph.dodDirAdj_eq_true]
      simp only [dodBlockEquiv, Equiv.coe_fn_mk, Fin.val_zero, mul_zero, add_zero, Fin.val_one,
        mul_one, Fin.isLt, show ¬ q.val + 10 < 10 by omega, show ¬ 10 ≤ p.val by omega,
        show 10 ≤ q.val + 10 by omega, true_and, false_and, or_false, false_or, ne_eq,
        Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨_, h⟩; exact sub_eq_zero.mpr (Fin.ext h.symm)
      · intro h
        have hpq : p = q := (eq_of_sub_eq_zero h).symm
        refine ⟨fun heq ↦ ?_, congrArg Fin.val hpq⟩
        have := congrArg Fin.val heq
        dsimp at this
        omega
    simpa using h01
  · have h10 : SimpleGraph.dodecahedronGraph.Adj (dodBlockEquiv (p, 1)) (dodBlockEquiv (q, 0)) ↔
        q - p = 0 := by
      rw [SimpleGraph.dodecahedronGraph_adj, SimpleGraph.dodDirAdj_eq_true,
        SimpleGraph.dodDirAdj_eq_true]
      simp only [dodBlockEquiv, Equiv.coe_fn_mk, Fin.val_one, mul_one, Fin.val_zero, mul_zero,
        add_zero, Fin.isLt, show ¬ p.val + 10 < 10 by omega, show 10 ≤ p.val + 10 by omega,
        show ¬ 10 ≤ q.val by omega, true_and, false_and, or_false, false_or, ne_eq,
        Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨_, h⟩; exact sub_eq_zero.mpr (Fin.ext h)
      · intro h
        have hpq : q = p := eq_of_sub_eq_zero h
        refine ⟨fun heq ↦ ?_, congrArg Fin.val hpq⟩
        have := congrArg Fin.val heq
        dsimp at this
        omega
    simpa using h10
  · have h11 : SimpleGraph.dodecahedronGraph.Adj (dodBlockEquiv (p, 1)) (dodBlockEquiv (q, 1)) ↔
        q - p = 2 ∨ q - p = 8 := by
      rw [SimpleGraph.dodecahedronGraph_adj, SimpleGraph.dodDirAdj_eq_true,
        SimpleGraph.dodDirAdj_eq_true]
      simp only [dodBlockEquiv, Equiv.coe_fn_mk, Fin.val_one, mul_one,
        show ¬ p.val + 10 < 10 by omega, show ¬ q.val + 10 < 10 by omega,
        show 10 ≤ p.val + 10 by omega, show 10 ≤ q.val + 10 by omega, Nat.add_sub_cancel,
        true_and, false_and, false_or]
      rw [fin10_add_two_iff, fin10_sub_two_iff]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h
        refine ⟨fun hpq ↦ ?_, h⟩
        have h0 : q - p = 0 := sub_eq_zero.mpr (Fin.ext (by
          have := congrArg Fin.val hpq
          dsimp at this
          omega))
        rcases h with h2 | h2 <;> rw [h0] at h2 <;> revert h2 <;> decide
    simpa using h11

private lemma dod_isBlockCirculant (x : ℂ) :
    Matrix.IsBlockCirculant
      (Matrix.scalar (Fin 10 × Fin 2) x -
        Matrix.reindex dodBlockEquiv.symm dodBlockEquiv.symm
          (SimpleGraph.dodecahedronGraph.adjMatrix ℂ)) := by
  intro p q k a c
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm, SimpleGraph.adjMatrix_apply, Prod.mk.injEq,
    add_right_cancel_iff, dod_adj_equiv_iff, add_sub_add_right_eq_sub]

private lemma fin10_sum_eq {α : Type*} [AddCommMonoid α] (f : Fin 10 → α) :
    (∑ r : Fin 10, f r) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue, ← add_assoc]
  rfl

private lemma fin10_prod_eq {α : Type*} [CommMonoid α] (f : Fin 10 → α) :
    (∏ k : Fin 10, f k) =
      f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 * f 9 := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Fin.isValue, ← mul_assoc]
  rfl

private lemma exp_add_exp_neg_eq_two_cos (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I) =
      2 * (Real.cos θ : ℂ) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
  ring

private lemma dod_block_det (x : ℝ) (k : Fin 10) :
    let M : Matrix (Fin 10 × Fin 2) (Fin 10 × Fin 2) ℂ :=
      Matrix.scalar (Fin 10 × Fin 2) (x : ℂ) -
        Matrix.reindex dodBlockEquiv.symm dodBlockEquiv.symm
          (SimpleGraph.dodecahedronGraph.adjMatrix ℂ)
    (∑ r : Fin 10,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / 10) • row0Block M r).det =
      (((x - 2 * Real.cos (2 * Real.pi * (k : ℝ) / 10)) *
        (x - 2 * Real.cos (4 * Real.pi * (k : ℝ) / 10)) - 1 : ℝ) : ℂ) := by
  intro M
  have hexp9 :
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((9 : Fin 10) : ℂ) / 10) =
        Complex.exp (-(((2 * Real.pi * (k : ℝ) / 10 : ℝ) : ℂ) * Complex.I)) := by
    have hmul :
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((9 : Fin 10) : ℂ) / 10) *
          Complex.exp (((2 * Real.pi * (k : ℝ) / 10 : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      have h9 : (((9 : Fin 10) : ℕ) : ℂ) = 9 := by
        rw [show ((9 : Fin 10) : ℕ) = 9 by rfl]
        norm_num
      have harg :
          2 * Real.pi * Complex.I * (k : ℂ) * ((9 : Fin 10) : ℂ) / 10 +
            ((2 * Real.pi * (k : ℝ) / 10 : ℝ) : ℂ) * Complex.I =
            (k : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [h9]
        push_cast
        ring
      rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
    exact eq_inv_of_mul_eq_one_left hmul |>.trans (Complex.exp_neg _).symm
  have hexp8 :
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((8 : Fin 10) : ℂ) / 10) =
        Complex.exp (-(((4 * Real.pi * (k : ℝ) / 10 : ℝ) : ℂ) * Complex.I)) := by
    have hmul :
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((8 : Fin 10) : ℂ) / 10) *
          Complex.exp (((4 * Real.pi * (k : ℝ) / 10 : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      have h8 : (((8 : Fin 10) : ℕ) : ℂ) = 8 := by
        rw [show ((8 : Fin 10) : ℕ) = 8 by rfl]
        norm_num
      have harg :
          2 * Real.pi * Complex.I * (k : ℂ) * ((8 : Fin 10) : ℂ) / 10 +
            ((4 * Real.pi * (k : ℝ) / 10 : ℝ) : ℂ) * Complex.I =
            (k : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [h8]
        push_cast
        ring
      rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
    exact eq_inv_of_mul_eq_one_left hmul |>.trans (Complex.exp_neg _).symm
  have hM (r : Fin 10) (a c : Fin 2) :
      row0Block M r a c =
        (if r = 0 ∧ a = c then (x : ℂ) else 0) -
          if (a = 0 ∧ c = 0 ∧ (r = 1 ∨ r = 9)) ∨
             (a = 0 ∧ c = 1 ∧ r = 0) ∨
             (a = 1 ∧ c = 0 ∧ r = 0) ∨
             (a = 1 ∧ c = 1 ∧ (r = 2 ∨ r = 8)) then 1 else 0 := by
    simp only [M, row0Block_apply, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, SimpleGraph.adjMatrix_apply,
      Prod.mk.injEq, eq_comm (a := (0 : Fin 10)), dod_adj_equiv_iff, sub_zero]
  have h00 :
      (∑ r : Fin 10,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / 10) • row0Block M r) 0 0 =
        (x : ℂ) - 2 * (Real.cos (2 * Real.pi * (k : ℝ) / 10) : ℂ) := by
    have hsum :
        (∑ r : Fin 10,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / 10) • row0Block M r) 0 0 =
          (x : ℂ) - (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 10) +
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * 9 / 10)) := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hM]
      rw [fin10_sum_eq]
      norm_num [Fin.ext_iff]
      ring
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 10) =
        Complex.exp (((2 * Real.pi * (k : ℝ) / 10 : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    have h9 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * 9 / 10) =
        Complex.exp (-(((2 * Real.pi * (k : ℝ) / 10 : ℝ) : ℂ) * Complex.I)) := by
      simpa [show (((9 : Fin 10) : ℕ) : ℂ) = 9 by
        rw [show ((9 : Fin 10) : ℕ) = 9 by rfl]; norm_num] using hexp9
    rw [hsum, h1, h9, ← neg_mul, exp_add_exp_neg_eq_two_cos]
  have h01 :
      (∑ r : Fin 10,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / 10) • row0Block M r) 0 1 =
        -1 := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hM]
    rw [fin10_sum_eq]
    norm_num [Fin.ext_iff]
  have h10 :
      (∑ r : Fin 10,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / 10) • row0Block M r) 1 0 =
        -1 := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hM]
    rw [fin10_sum_eq]
    norm_num [Fin.ext_iff]
  have h11 :
      (∑ r : Fin 10,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / 10) • row0Block M r) 1 1 =
        (x : ℂ) - 2 * (Real.cos (4 * Real.pi * (k : ℝ) / 10) : ℂ) := by
    have hsum :
        (∑ r : Fin 10,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / 10) • row0Block M r) 1 1 =
          (x : ℂ) - (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * 2 / 10) +
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * 8 / 10)) := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hM]
      rw [fin10_sum_eq]
      norm_num [Fin.ext_iff]
      ring
    have h2 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * 2 / 10) =
        Complex.exp (((4 * Real.pi * (k : ℝ) / 10 : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    have h8 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * 8 / 10) =
        Complex.exp (-(((4 * Real.pi * (k : ℝ) / 10 : ℝ) : ℂ) * Complex.I)) := by
      simpa [show (((8 : Fin 10) : ℕ) : ℂ) = 8 by
        rw [show ((8 : Fin 10) : ℕ) = 8 by rfl]; norm_num] using hexp8
    rw [hsum, h2, h8, ← neg_mul, exp_add_exp_neg_eq_two_cos]
  rw [Matrix.det_fin_two, h00, h01, h10, h11]
  push_cast
  ring

private lemma cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  linear_combination (1 / 8 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

private lemma cos_three_pi_div_five : Real.cos (3 * Real.pi / 5) = (1 - Real.sqrt 5) / 4 := by
  rw [show 3 * Real.pi / 5 = Real.pi - 2 * Real.pi / 5 by ring, Real.cos_pi_sub,
    cos_two_pi_div_five]
  ring

private lemma cos_four_pi_div_five : Real.cos (4 * Real.pi / 5) = -(1 + Real.sqrt 5) / 4 := by
  rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub, Real.cos_pi_div_five]
  ring

private lemma cos_six_pi_div_five : Real.cos (6 * Real.pi / 5) = -(1 + Real.sqrt 5) / 4 := by
  rw [show 6 * Real.pi / 5 = Real.pi / 5 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_five]
  ring

private lemma cos_eight_pi_div_five : Real.cos (8 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  rw [show 8 * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring, Real.cos_two_pi_sub,
    cos_two_pi_div_five]

private lemma prod_dod_factors_eq (x : ℝ) :
    (∏ k : Fin 10,
      ((x - 2 * Real.cos (2 * Real.pi * (k : ℝ) / 10)) *
        (x - 2 * Real.cos (4 * Real.pi * (k : ℝ) / 10)) - 1)) =
      (x - 3) * (x ^ 2 - 5) ^ 3 * (x - 1) ^ 5 * x ^ 4 * (x + 2) ^ 4 := by
  rw [fin10_prod_eq]
  have h0c : ((0 : Fin 10) : ℝ) = 0 := by
    rw [show ((0 : Fin 10) : ℕ) = 0 by rfl]; norm_num
  have h1c : ((1 : Fin 10) : ℝ) = 1 := by
    rw [show ((1 : Fin 10) : ℕ) = 1 by rfl]; norm_num
  have h2c : ((2 : Fin 10) : ℝ) = 2 := by
    rw [show ((2 : Fin 10) : ℕ) = 2 by rfl]; norm_num
  have h3c : ((3 : Fin 10) : ℝ) = 3 := by
    rw [show ((3 : Fin 10) : ℕ) = 3 by rfl]; norm_num
  have h4c : ((4 : Fin 10) : ℝ) = 4 := by
    rw [show ((4 : Fin 10) : ℕ) = 4 by rfl]; norm_num
  have h5c : ((5 : Fin 10) : ℝ) = 5 := by
    rw [show ((5 : Fin 10) : ℕ) = 5 by rfl]; norm_num
  have h6c : ((6 : Fin 10) : ℝ) = 6 := by
    rw [show ((6 : Fin 10) : ℕ) = 6 by rfl]; norm_num
  have h7c : ((7 : Fin 10) : ℝ) = 7 := by
    rw [show ((7 : Fin 10) : ℕ) = 7 by rfl]; norm_num
  have h8c : ((8 : Fin 10) : ℝ) = 8 := by
    rw [show ((8 : Fin 10) : ℕ) = 8 by rfl]; norm_num
  have h9c : ((9 : Fin 10) : ℝ) = 9 := by
    rw [show ((9 : Fin 10) : ℕ) = 9 by rfl]; norm_num
  simp only [h0c, h1c, h2c, h3c, h4c, h5c, h6c, h7c, h8c, h9c, mul_zero, zero_div, Real.cos_zero]
  have h1 : Real.cos (2 * Real.pi * 1 / 10) = (1 + Real.sqrt 5) / 4 := by
    rw [show 2 * Real.pi * 1 / 10 = Real.pi / 5 by ring, Real.cos_pi_div_five]
  have h1' : Real.cos (4 * Real.pi * 1 / 10) = (Real.sqrt 5 - 1) / 4 := by
    rw [show 4 * Real.pi * 1 / 10 = 2 * Real.pi / 5 by ring, cos_two_pi_div_five]
  have h2 : Real.cos (2 * Real.pi * 2 / 10) = (Real.sqrt 5 - 1) / 4 := by
    rw [show 2 * Real.pi * 2 / 10 = 2 * Real.pi / 5 by ring, cos_two_pi_div_five]
  have h2' : Real.cos (4 * Real.pi * 2 / 10) = -(1 + Real.sqrt 5) / 4 := by
    rw [show 4 * Real.pi * 2 / 10 = 4 * Real.pi / 5 by ring, cos_four_pi_div_five]
  have h3 : Real.cos (2 * Real.pi * 3 / 10) = (1 - Real.sqrt 5) / 4 := by
    rw [show 2 * Real.pi * 3 / 10 = 3 * Real.pi / 5 by ring, cos_three_pi_div_five]
  have h3' : Real.cos (4 * Real.pi * 3 / 10) = -(1 + Real.sqrt 5) / 4 := by
    rw [show 4 * Real.pi * 3 / 10 = 6 * Real.pi / 5 by ring, cos_six_pi_div_five]
  have h4 : Real.cos (2 * Real.pi * 4 / 10) = -(1 + Real.sqrt 5) / 4 := by
    rw [show 2 * Real.pi * 4 / 10 = 4 * Real.pi / 5 by ring, cos_four_pi_div_five]
  have h4' : Real.cos (4 * Real.pi * 4 / 10) = (Real.sqrt 5 - 1) / 4 := by
    rw [show 4 * Real.pi * 4 / 10 = 8 * Real.pi / 5 by ring, cos_eight_pi_div_five]
  have h5 : Real.cos (2 * Real.pi * 5 / 10) = -1 := by
    rw [show 2 * Real.pi * 5 / 10 = Real.pi by ring, Real.cos_pi]
  have h5' : Real.cos (4 * Real.pi * 5 / 10) = 1 := by
    rw [show 4 * Real.pi * 5 / 10 = 2 * Real.pi by ring, Real.cos_two_pi]
  have h6 : Real.cos (2 * Real.pi * 6 / 10) = -(1 + Real.sqrt 5) / 4 := by
    rw [show 2 * Real.pi * 6 / 10 = 6 * Real.pi / 5 by ring, cos_six_pi_div_five]
  have h6' : Real.cos (4 * Real.pi * 6 / 10) = (Real.sqrt 5 - 1) / 4 := by
    rw [show 4 * Real.pi * 6 / 10 = 2 * Real.pi / 5 + 2 * Real.pi by ring,
      Real.cos_add_two_pi, cos_two_pi_div_five]
  have h7 : Real.cos (2 * Real.pi * 7 / 10) = (1 - Real.sqrt 5) / 4 := by
    rw [show 2 * Real.pi * 7 / 10 = 2 * Real.pi - 3 * Real.pi / 5 by ring,
      Real.cos_two_pi_sub, cos_three_pi_div_five]
  have h7' : Real.cos (4 * Real.pi * 7 / 10) = -(1 + Real.sqrt 5) / 4 := by
    rw [show 4 * Real.pi * 7 / 10 = 4 * Real.pi / 5 + 2 * Real.pi by ring,
      Real.cos_add_two_pi, cos_four_pi_div_five]
  have h8 : Real.cos (2 * Real.pi * 8 / 10) = (Real.sqrt 5 - 1) / 4 := by
    rw [show 2 * Real.pi * 8 / 10 = 8 * Real.pi / 5 by ring, cos_eight_pi_div_five]
  have h8' : Real.cos (4 * Real.pi * 8 / 10) = -(1 + Real.sqrt 5) / 4 := by
    rw [show 4 * Real.pi * 8 / 10 = 6 * Real.pi / 5 + 2 * Real.pi by ring,
      Real.cos_add_two_pi, cos_six_pi_div_five]
  have h9 : Real.cos (2 * Real.pi * 9 / 10) = (1 + Real.sqrt 5) / 4 := by
    rw [show 2 * Real.pi * 9 / 10 = 2 * Real.pi - Real.pi / 5 by ring,
      Real.cos_two_pi_sub, Real.cos_pi_div_five]
  have h9' : Real.cos (4 * Real.pi * 9 / 10) = (Real.sqrt 5 - 1) / 4 := by
    rw [show 4 * Real.pi * 9 / 10 = (2 : ℕ) * (2 * Real.pi) - 2 * Real.pi / 5 by norm_num; ring,
      Real.cos_nat_mul_two_pi_sub, cos_two_pi_div_five]
  rw [h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6', h7, h7', h8, h8', h9, h9']
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hf0 : (x - 2 * 1) * (x - 2 * 1) - 1 = (x - 3) * (x - 1) := by ring
  have hf5 : (x - 2 * (-1)) * (x - 2 * 1) - 1 = x ^ 2 - 5 := by ring
  have hf1 :
      (x - 2 * ((1 + Real.sqrt 5) / 4)) * (x - 2 * ((Real.sqrt 5 - 1) / 4)) - 1 =
        x ^ 2 - Real.sqrt 5 * x := by
    linear_combination (1 / 4 : ℝ) * hsq
  have hf2 :
      (x - 2 * ((Real.sqrt 5 - 1) / 4)) * (x - 2 * (-(1 + Real.sqrt 5) / 4)) - 1 =
        (x - 1) * (x + 2) := by
    linear_combination -(1 / 4 : ℝ) * hsq
  have hf3 :
      (x - 2 * ((1 - Real.sqrt 5) / 4)) * (x - 2 * (-(1 + Real.sqrt 5) / 4)) - 1 =
        x ^ 2 + Real.sqrt 5 * x := by
    linear_combination (1 / 4 : ℝ) * hsq
  have hf4 :
      (x - 2 * (-(1 + Real.sqrt 5) / 4)) * (x - 2 * ((Real.sqrt 5 - 1) / 4)) - 1 =
        (x - 1) * (x + 2) := by
    linear_combination -(1 / 4 : ℝ) * hsq
  have hf13 : (x ^ 2 - Real.sqrt 5 * x) * (x ^ 2 + Real.sqrt 5 * x) = x ^ 2 * (x ^ 2 - 5) := by
    linear_combination -(x ^ 2) * hsq
  rw [hf0, hf1, hf2, hf3, hf4, hf5]
  calc
    (x - 3) * (x - 1) * (x ^ 2 - Real.sqrt 5 * x) * ((x - 1) * (x + 2)) *
        (x ^ 2 + Real.sqrt 5 * x) * ((x - 1) * (x + 2)) * (x ^ 2 - 5) *
        ((x - 1) * (x + 2)) * (x ^ 2 + Real.sqrt 5 * x) * ((x - 1) * (x + 2)) *
        (x ^ 2 - Real.sqrt 5 * x)
        = (x - 3) * (x - 1) ^ 5 * (x + 2) ^ 4 * (x ^ 2 - 5) *
            ((x ^ 2 - Real.sqrt 5 * x) * (x ^ 2 + Real.sqrt 5 * x)) *
            ((x ^ 2 - Real.sqrt 5 * x) * (x ^ 2 + Real.sqrt 5 * x)) := by ring
    _ = (x - 3) * (x - 1) ^ 5 * (x + 2) ^ 4 * (x ^ 2 - 5) *
          (x ^ 2 * (x ^ 2 - 5)) * (x ^ 2 * (x ^ 2 - 5)) := by rw [hf13]
    _ = (x - 3) * (x ^ 2 - 5) ^ 3 * (x - 1) ^ 5 * x ^ 4 * (x + 2) ^ 4 := by ring

/-- Exact real adjacency characteristic polynomial of the dodecahedron graph:
`(X - 3) * (X ^ 2 - 5) ^ 3 * (X - 1) ^ 5 * X ^ 4 * (X + 2) ^ 4`. -/
theorem charpoly_adjMatrix_dodecahedronGraph :
    (SimpleGraph.dodecahedronGraph.adjMatrix ℝ).charpoly =
      (Polynomial.X - 3) * (Polynomial.X ^ 2 - 5) ^ 3 * (Polynomial.X - 1) ^ 5 *
        Polynomial.X ^ 4 * (Polynomial.X + 2) ^ 4 := by
  refine Polynomial.funext fun x ↦ Complex.ofReal_inj.mp ?_
  let M : Matrix (Fin 10 × Fin 2) (Fin 10 × Fin 2) ℂ :=
    Matrix.scalar (Fin 10 × Fin 2) (x : ℂ) -
      Matrix.reindex dodBlockEquiv.symm dodBlockEquiv.symm
        (SimpleGraph.dodecahedronGraph.adjMatrix ℂ)
  have hlhs :
      Complex.ofReal ((SimpleGraph.dodecahedronGraph.adjMatrix ℝ).charpoly.eval x) = M.det := by
    have hmap :
        (Matrix.scalar (Fin 20) x - SimpleGraph.dodecahedronGraph.adjMatrix ℝ).map
          Complex.ofRealHom =
          Matrix.scalar (Fin 20) (x : ℂ) - SimpleGraph.dodecahedronGraph.adjMatrix ℂ := by
      ext i j
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
        SimpleGraph.adjMatrix_apply]
      split_ifs <;> simp
    rw [Matrix.eval_charpoly]
    change Complex.ofRealHom
      ((Matrix.scalar (Fin 20) x - SimpleGraph.dodecahedronGraph.adjMatrix ℝ).det) = M.det
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap]
    have hre : M = Matrix.reindex dodBlockEquiv.symm dodBlockEquiv.symm
        (Matrix.scalar (Fin 20) (x : ℂ) - SimpleGraph.dodecahedronGraph.adjMatrix ℂ) := by
      ext ⟨p, a⟩ ⟨q, c⟩
      simp [M, Matrix.scalar_apply, Matrix.diagonal_apply]
    rw [hre, Matrix.det_reindex_self]
  have hdet : M.det =
      (((x - 3) * (x ^ 2 - 5) ^ 3 * (x - 1) ^ 5 * x ^ 4 * (x + 2) ^ 4 : ℝ) : ℂ) := by
    rw [det_of_isBlockCirculant (dod_isBlockCirculant (x : ℂ))]
    simp_rw [Nat.cast_ofNat]
    rw [Finset.prod_congr rfl (fun k _ ↦ dod_block_det x k)]
    rw [← Complex.ofReal_prod, prod_dod_factors_eq x]
  rw [hlhs, hdet]
  push_cast
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
  push_cast
  ring

/-- The dodecahedron graph has no adjacency eigenvalues in `(-2, 0)`. -/
theorem noEigenvaluesInOpenNegTwoZero_dodecahedronGraph :
    NoEigenvaluesInOpenNegTwoZero SimpleGraph.dodecahedronGraph := by
  rw [noEigenvaluesInOpenNegTwoZero_iff_forall_eval_charpoly_ne_zero]
  intro x ⟨hm2, h0⟩
  rw [charpoly_adjMatrix_dodecahedronGraph]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
  have hx2 : x ^ 2 - 5 ≠ 0 := by nlinarith
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero 3 hx2))
    (pow_ne_zero 5 (by linarith))) (pow_ne_zero 4 h0.ne)) (pow_ne_zero 4 (by linarith))
  linarith

private lemma roots_charpoly_dodecahedronGraph :
    (SimpleGraph.dodecahedronGraph.adjMatrix ℝ).charpoly.roots =
      Multiset.replicate 1 3 + Multiset.replicate 3 (Real.sqrt 5) +
        Multiset.replicate 3 (-Real.sqrt 5) + Multiset.replicate 5 1 +
        Multiset.replicate 4 0 + Multiset.replicate 4 (-2) := by
  have hsq5 : (Polynomial.X ^ 2 - 5 : ℝ[X]) =
      (Polynomial.X - Polynomial.C (Real.sqrt 5)) *
        (Polynomial.X - Polynomial.C (-Real.sqrt 5)) := by
    have h := congrArg Polynomial.C (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5))
    rw [map_pow, map_ofNat] at h
    calc
      (Polynomial.X ^ 2 - 5 : ℝ[X]) = Polynomial.X ^ 2 - Polynomial.C (Real.sqrt 5) ^ 2 := by
        rw [h]
      _ = (Polynomial.X - Polynomial.C (Real.sqrt 5)) *
          (Polynomial.X + Polynomial.C (Real.sqrt 5)) := by ring
      _ = (Polynomial.X - Polynomial.C (Real.sqrt 5)) *
          (Polynomial.X - Polynomial.C (-Real.sqrt 5)) := by rw [map_neg]; ring
  rw [charpoly_adjMatrix_dodecahedronGraph, hsq5, mul_pow]
  have hpoly :
      (Polynomial.X - (3 : ℝ[X])) *
          ((Polynomial.X - Polynomial.C (Real.sqrt 5)) ^ 3 *
            (Polynomial.X - Polynomial.C (-Real.sqrt 5)) ^ 3) *
          (Polynomial.X - 1) ^ 5 * Polynomial.X ^ 4 * (Polynomial.X + 2) ^ 4 =
        (Polynomial.X - Polynomial.C (3 : ℝ)) *
          (Polynomial.X - Polynomial.C (Real.sqrt 5)) ^ 3 *
          (Polynomial.X - Polynomial.C (-Real.sqrt 5)) ^ 3 *
          (Polynomial.X - Polynomial.C (1 : ℝ)) ^ 5 *
          (Polynomial.X - Polynomial.C (0 : ℝ)) ^ 4 *
          (Polynomial.X - Polynomial.C (-2 : ℝ)) ^ 4 := by
    simp only [map_ofNat, map_one, map_zero, map_neg, sub_zero, sub_neg_eq_add]
    ring
  rw [hpoly]
  have hne : ∀ a : ℝ, ∀ k : ℕ, (Polynomial.X - Polynomial.C a) ^ k ≠ 0 := fun a k ↦
    ((Polynomial.monic_X_sub_C a).pow k).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero 3) (hne (Real.sqrt 5) 3))
      (hne (-Real.sqrt 5) 3)) (hne 1 5)) (hne 0 4)) (hne (-2) 4)),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero 3) (hne (Real.sqrt 5) 3))
      (hne (-Real.sqrt 5) 3)) (hne 1 5)) (hne 0 4)),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero 3) (hne (Real.sqrt 5) 3))
      (hne (-Real.sqrt 5) 3)) (hne 1 5)),
    Polynomial.roots_mul (mul_ne_zero
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero 3) (hne (Real.sqrt 5) 3))
      (hne (-Real.sqrt 5) 3)),
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 3) (hne (Real.sqrt 5) 3)),
    Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Polynomial.roots_pow, Polynomial.roots_X_sub_C]
  simp [Multiset.nsmul_singleton]

/-- Erratum witness (`easypart.tex:10`, `arXiv:2506.05861v1`): `1` is an adjacency eigenvalue of
`dodecahedronGraph` with multiplicity `5` (omitted in `easypart.tex:10`). -/
theorem roots_count_one_dodecahedronGraph :
    (SimpleGraph.dodecahedronGraph.adjMatrix ℝ).charpoly.roots.count 1 = 5 := by
  have hs5_ne1 : Real.sqrt 5 ≠ 1 := fun h ↦ by
    have := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (by norm_num)] at this
    norm_num at this
  have hns5_ne1 : -Real.sqrt 5 ≠ 1 := by
    have : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    linarith
  rw [roots_charpoly_dodecahedronGraph]
  simp only [Multiset.count_add, Multiset.count_replicate, hs5_ne1, hns5_ne1, ↓reduceIte]
  norm_num

/-- Erratum witness (`easypart.tex:10`, `arXiv:2506.05861v1`): `3` is a simple adjacency eigenvalue
of `dodecahedronGraph` with multiplicity `1` (listed twice in `easypart.tex:10`). -/
theorem roots_count_three_dodecahedronGraph :
    (SimpleGraph.dodecahedronGraph.adjMatrix ℝ).charpoly.roots.count 3 = 1 := by
  have hs5_ne3 : Real.sqrt 5 ≠ 3 := fun h ↦ by
    have := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (by norm_num)] at this
    norm_num at this
  have hns5_ne3 : -Real.sqrt 5 ≠ 3 := by
    have : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    linarith
  rw [roots_charpoly_dodecahedronGraph]
  simp only [Multiset.count_add, Multiset.count_replicate, hs5_ne3, hns5_ne3, ↓reduceIte]
  norm_num

end Dodecahedron

end Papers.arxiv_2506_05861
