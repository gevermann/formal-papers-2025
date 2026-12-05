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

public import PaperLib.LinearAlgebra.Matrix.TwistedCirculant
public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2506_05861.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Block-Circulant Determinants and the Cubic Family `X(n)` (`arXiv:2506.05861v1`)

This module formalizes the block-circulant determinant formula (`thm:blockcirc`), the exact
characteristic polynomial of the `6n`-vertex cubic family `X(n)` (`cubicFamilyGraph n` for
`1 ≤ n`), and the spectral gap theorem (`thm:notmax`) showing that for `2 ≤ n`, `X(n)` has no
eigenvalues in `(-2, 0)`, `(-3, (-1 - √17) / 2)`, or `((-1 + √17) / 2, 2)`.

## Main declarations

- `Papers.«arxiv-2506.05861».row0Block`, `Papers.«arxiv-2506.05861».det_blockDiagLeft`,
  `Papers.«arxiv-2506.05861».det_of_isBlockCirculant`: complex block-circulant determinant formula
  via conjugation by `Matrix.posDFTMatrix n ⊗ₖ 1` and `Matrix.blockDiagLeft`.
- `Papers.«arxiv-2506.05861».charpoly_adjMatrix_cubicFamilyGraph`: exact characteristic
  polynomial of `cubicFamilyGraph n` (`1 ≤ n`).
- `Papers.«arxiv-2506.05861».adjEigenvalues_notMem_intervals_cubicFamilyGraph`,
  `Papers.«arxiv-2506.05861».noEigenvaluesInOpenNegTwoZero_cubicFamilyGraph`: avoidance of all
  three open intervals (`2 ≤ n`) and `NoEigenvaluesInOpenNegTwoZero (cubicFamilyGraph n)`.

## Source correspondence

- `easypart.tex` (`15-23`, `\label{thm:blockcirc}`): `row0Block`, `det_blockDiagLeft`,
  `det_of_isBlockCirculant`.
- `easypart.tex` (`25-96`, `\label{eq:det}`): `charpoly_adjMatrix_cubicFamilyGraph`.
- `easypart.tex` (`100-106`, `\label{thm:notmax}`):
  `adjEigenvalues_notMem_intervals_cubicFamilyGraph`,
  `noEigenvaluesInOpenNegTwoZero_cubicFamilyGraph`.

-/

@[expose] public section

open scoped BigOperators Finset Kronecker Matrix Polynomial

namespace Papers.arxiv_2506_05861

/-! ### 1. Complex Block-Circulant Determinant Formula (`thm:blockcirc`) -/

section BlockCirculantDet

/-- The `r`-th block of the `0`-th block row of a block matrix `M` on `Fin n × α` and `Fin n × β`,
given by `(row0Block M r) a c = M (0, a) (r, c)`. -/
def row0Block {n : ℕ} [NeZero n] {α β R : Type*} (M : Matrix (Fin n × α) (Fin n × β) R)
    (r : Fin n) : Matrix α β R :=
  Matrix.of fun a c ↦ M (0, a) (r, c)

/-- Definitional expansion of `row0Block`. -/
theorem row0Block_def {n : ℕ} [NeZero n] {α β R : Type*}
    (M : Matrix (Fin n × α) (Fin n × β) R) (r : Fin n) :
    row0Block M r = Matrix.of fun a c ↦ M (0, a) (r, c) := rfl

/-- Entrywise formula for `row0Block`. -/
@[simp, grind =]
theorem row0Block_apply {n : ℕ} [NeZero n] {α β R : Type*}
    (M : Matrix (Fin n × α) (Fin n × β) R) (r : Fin n) (a : α) (c : β) :
    row0Block M r a c = M (0, a) (r, c) := rfl

/-- Determinant of a left-indexed block-diagonal matrix `Matrix.blockDiagLeft B`. -/
theorem det_blockDiagLeft {ι J R : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    [DecidableEq J] [CommRing R] (B : ι → Matrix J J R) :
    (Matrix.blockDiagLeft B).det = ∏ i : ι, (B i).det := by
  have hre : Matrix.blockDiagLeft B =
      (Matrix.blockDiagonal B).reindex (Equiv.prodComm J ι) (Equiv.prodComm J ι) := by
    ext ⟨i, a⟩ ⟨j, c⟩
    simp only [Matrix.blockDiagLeft_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply]
  rw [hre, Matrix.det_reindex_self, Matrix.det_blockDiagonal]

private lemma posDFTMatrix_add_apply {n : ℕ} [NeZero n] (p r l : Fin n) :
    Matrix.posDFTMatrix n (p + r) l =
      Matrix.posDFTMatrix n p l *
        Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) / (n : ℂ)) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [Matrix.posDFTMatrix_apply, Matrix.posDFTMatrix_apply,
    mul_assoc ((Real.sqrt n : ℂ)⁻¹), ← Complex.exp_add]
  congr 1
  let q : ℕ := (p.val + r.val) / n
  have hdiv : q * n + (p + r).val = p.val + r.val := by
    simpa [q, Fin.val_add, mul_comm n q] using Nat.div_add_mod (p.val + r.val) n
  have hdivC : (q : ℂ) * (n : ℂ) + ((p + r : Fin n) : ℂ) = (p : ℂ) + (r : ℂ) := by
    exact_mod_cast hdiv
  have hexp : Complex.exp (2 * Real.pi * Complex.I * ((p + r : Fin n) : ℂ) * (l : ℂ) / (n : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * (l : ℂ) / (n : ℂ) +
          2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) / (n : ℂ) -
        ((q * l.val : ℕ) : ℂ) * (2 * Real.pi * Complex.I)) := by
    congr 1
    push_cast
    field_simp [hn0]
    rw [← hdivC]
    ring
  rw [hexp, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg,
    Complex.exp_nat_mul_two_pi_mul_I, inv_one, mul_one]

private lemma conjTranspose_kronecker_one {n : ℕ} {α : Type*} [DecidableEq α]
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (A ⊗ₖ (1 : Matrix α α ℂ))ᴴ = Aᴴ ⊗ₖ (1 : Matrix α α ℂ) := by
  ext ⟨i, a⟩ ⟨j, c⟩
  simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, star_mul']
  by_cases hca : c = a
  · subst hca; simp
  · have hac : a ≠ c := fun h ↦ hca h.symm
    simp [hca, hac]

private lemma isBlockCirculant_eq_row0Block {n : ℕ} [NeZero n] {α : Type*}
    {M : Matrix (Fin n × α) (Fin n × α) ℂ} (hM : Matrix.IsBlockCirculant M)
    (p q : Fin n) (a c : α) :
    M (p, a) (q, c) = row0Block M (q - p) a c := by
  simpa [row0Block_apply] using hM 0 (q - p) p a c

/-- **Block-circulant determinant theorem (`thm:blockcirc`)**: the determinant of a complex
block-circulant matrix `M : Matrix (Fin n × α) (Fin n × α) ℂ` (`[NeZero n]`) equals the product
over `k : Fin n` of the determinants of the DFT-weighted block sums
`∑ r : Fin n, exp(2πi k r / n) • row0Block M r`. -/
theorem det_of_isBlockCirculant {n : ℕ} [NeZero n] {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix (Fin n × α) (Fin n × α) ℂ} (hM : Matrix.IsBlockCirculant M) :
    M.det = ∏ k : Fin n,
      (∑ r : Fin n,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (n : ℂ)) •
          row0Block M r).det := by
  let U : Matrix (Fin n × α) (Fin n × α) ℂ := Matrix.posDFTMatrix n ⊗ₖ (1 : Matrix α α ℂ)
  let B : Fin n → Matrix α α ℂ := fun k ↦
    ∑ r : Fin n,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (n : ℂ)) • row0Block M r
  have hUU : Uᴴ * U = 1 := by
    calc
      Uᴴ * U = ((Matrix.posDFTMatrix n)ᴴ ⊗ₖ (1 : Matrix α α ℂ)) *
          (Matrix.posDFTMatrix n ⊗ₖ (1 : Matrix α α ℂ)) := by
            rw [conjTranspose_kronecker_one]
      _ = ((Matrix.posDFTMatrix n)ᴴ * Matrix.posDFTMatrix n) ⊗ₖ
          ((1 : Matrix α α ℂ) * (1 : Matrix α α ℂ)) := by
            rw [← Matrix.mul_kronecker_mul]
      _ = (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix α α ℂ) := by
            rw [Matrix.posDFTMatrix_conjTranspose_mul_self, Matrix.one_mul]
      _ = 1 := Matrix.one_kronecker_one
  have hconj : Uᴴ * M * U = Matrix.blockDiagLeft B := by
    ext ⟨k, a⟩ ⟨l, c⟩
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hMU : ∀ p : Fin n, ∀ d : α,
        (M * U) (p, d) (l, c) =
          ∑ q : Fin n, M (p, d) (q, c) * Matrix.posDFTMatrix n q l := fun p d ↦ by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_eq_single c]
      · simp [U, Matrix.kroneckerMap_apply]
      · intro b _ hb
        simp [U, Matrix.kroneckerMap_apply, hb]
      · exact fun hc ↦ absurd (Finset.mem_univ c) hc
    have hUconj : (∑ x : Fin n × α, Uᴴ (k, a) x * (M * U) x (l, c)) =
        ∑ p : Fin n, (Matrix.posDFTMatrix n)ᴴ k p * (M * U) (p, a) (l, c) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · simp [U, Matrix.kroneckerMap_apply]
      · intro d _ hd
        simp [U, Matrix.kroneckerMap_apply, hd]
      · exact fun ha ↦ absurd (Finset.mem_univ a) ha
    rw [hUconj]
    simp_rw [hMU]
    have hshift (p : Fin n) :
        (∑ q : Fin n, M (p, a) (q, c) * Matrix.posDFTMatrix n q l) =
          ∑ r : Fin n,
            row0Block M r a c * Matrix.posDFTMatrix n p l *
              Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) / (n : ℂ)) := by
      refine (Fintype.sum_equiv (Equiv.addLeft p) _ _ fun r ↦ ?_).symm
      rw [Equiv.coe_addLeft, isBlockCirculant_eq_row0Block hM p (p + r) a c, add_sub_cancel_left,
        posDFTMatrix_add_apply, mul_assoc]
    simp_rw [hshift, Finset.mul_sum]
    rw [Finset.sum_comm]
    have horth (r : Fin n) :
        (∑ p : Fin n, (Matrix.posDFTMatrix n)ᴴ k p *
          (row0Block M r a c * Matrix.posDFTMatrix n p l *
            Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) / (n : ℂ)))) =
          ((Matrix.posDFTMatrix n)ᴴ * Matrix.posDFTMatrix n) k l *
            (Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) / (n : ℂ)) *
              row0Block M r a c) := by
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    simp_rw [horth, Matrix.posDFTMatrix_conjTranspose_mul_self, Matrix.blockDiagLeft_apply]
    by_cases hkl : k = l
    · subst hkl
      simp only [Matrix.one_apply_eq, one_mul, ↓reduceIte, B, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul]
    · simp only [Matrix.one_apply_ne hkl, zero_mul, Finset.sum_const_zero, hkl, ↓reduceIte]
  have hdet : (Matrix.blockDiagLeft B).det = M.det := by
    rw [← hconj, Matrix.det_mul, Matrix.det_mul]
    calc
      (Uᴴ.det * M.det) * U.det = (Uᴴ.det * U.det) * M.det := by ring
      _ = (Uᴴ * U).det * M.det := by rw [← Matrix.det_mul]
      _ = M.det := by rw [hUU, Matrix.det_one, one_mul]
  rw [← hdet, det_blockDiagLeft]

end BlockCirculantDet

/-! ### 2. Exact Characteristic Polynomial of `cubicFamilyGraph n` -/

section CubicFamilyCharpoly

private noncomputable def cubicBlockMatrix (x ω : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of
    ![![x, -1, -1, 0, -ω⁻¹, 0],
     ![-1, x, 0, -1, 0, -ω⁻¹],
     ![-1, 0, x, 0, -1, -1],
     ![0, -1, 0, x, -1, -1],
     ![-ω, 0, -1, -1, x, 0],
     ![0, -ω, -1, -1, 0, x]]

private def splitEvenOddEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6 where
  toFun
    | .inl i => ⟨2 * i.val, by omega⟩
    | .inr i => ⟨2 * i.val + 1, by omega⟩
  invFun j :=
    if h : j.val % 2 = 0 then .inl ⟨j.val / 2, by omega⟩
    else .inr ⟨j.val / 2, by omega⟩
  left_inv x := by rcases x with i | i <;> fin_cases i <;> decide
  right_inv j := by fin_cases j <;> decide

private lemma det_cubicBlockMatrix (x ω : ℂ) (hω : ω ≠ 0) :
    (cubicBlockMatrix x ω).det =
      x * (x - 1) * (x + 2) * (x ^ 3 - x ^ 2 - 6 * x + 4 - 2 * (ω + ω⁻¹)) := by
  let E₀ : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![x, -1, -ω⁻¹], ![-1, x, -1], ![-ω, -1, x]]
  let E₁ : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![-1, 0, 0], ![0, 0, -1], ![0, -1, 0]]
  have hre : (cubicBlockMatrix x ω).reindex splitEvenOddEquiv.symm splitEvenOddEquiv.symm =
      Matrix.fromBlocks E₀ E₁ E₁ E₀ := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [cubicBlockMatrix, E₀, E₁, splitEvenOddEquiv]
  let S : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ := Matrix.fromBlocks 1 1 1 (-1)
  let Sinv : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ := (1 / 2 : ℂ) • S
  have hSinvS : Sinv * S = 1 := by
    have hS2 : S * S =
        Matrix.fromBlocks ((2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) 0 0
          ((2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
      simp only [S, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_neg, neg_neg]
      congr 1 <;> ext i j <;> simp [Matrix.one_apply] <;> split_ifs <;> norm_num
    rw [Matrix.smul_mul, hS2]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  have hdiag : Sinv * Matrix.fromBlocks E₀ E₁ E₁ E₀ * S =
      Matrix.fromBlocks (E₀ + E₁) 0 0 (E₀ - E₁) := by
    have hmul : S * Matrix.fromBlocks E₀ E₁ E₁ E₀ * S =
        Matrix.fromBlocks ((2 : ℂ) • (E₀ + E₁)) 0 0 ((2 : ℂ) • (E₀ - E₁)) := by
      simp only [S, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
        Matrix.neg_mul]
      congr 1 <;> ext i j <;> simp <;> ring
    rw [Matrix.smul_mul, Matrix.smul_mul, hmul]
    ext (i | i) (j | j) <;> simp
    ring
  have hdet_eq : (cubicBlockMatrix x ω).det = (E₀ + E₁).det * (E₀ - E₁).det := by
    have h1 : (cubicBlockMatrix x ω).det = (Matrix.fromBlocks E₀ E₁ E₁ E₀).det := by
      rw [← hre, Matrix.det_reindex_self]
    have h2 : (Matrix.fromBlocks (E₀ + E₁) 0 0 (E₀ - E₁)).det =
        (Matrix.fromBlocks E₀ E₁ E₁ E₀).det := by
      rw [← hdiag, Matrix.det_mul, Matrix.det_mul]
      calc
        (Sinv.det * (Matrix.fromBlocks E₀ E₁ E₁ E₀).det) * S.det =
            (Sinv.det * S.det) * (Matrix.fromBlocks E₀ E₁ E₁ E₀).det := by ring
        _ = (Sinv * S).det * (Matrix.fromBlocks E₀ E₁ E₁ E₀).det := by rw [← Matrix.det_mul]
        _ = (Matrix.fromBlocks E₀ E₁ E₁ E₀).det := by rw [hSinvS, Matrix.det_one, one_mul]
    rw [h1, ← h2, Matrix.det_fromBlocks_zero₁₂]
  have hplus : (E₀ + E₁).det = x ^ 3 - x ^ 2 - 6 * x + 4 - 2 * (ω + ω⁻¹) := by
    rw [Matrix.det_fin_three]
    simp only [E₀, E₁, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hω]
    ring
  have hminus : (E₀ - E₁).det = x * (x - 1) * (x + 2) := by
    rw [Matrix.det_fin_three]
    simp only [E₀, E₁, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hω]
    ring
  rw [hdet_eq, hplus, hminus]
  ring

private lemma fin_neg_one_val_add_one (n : ℕ) [NeZero n] :
    ((-1 : Fin n) : ℕ) + 1 = n := by
  rcases eq_or_ne n 1 with rfl | hn1
  · simp
  · have hpos : 1 ≤ n := NeZero.pos n
    have hlt : 1 < n := lt_of_le_of_ne hpos (Ne.symm hn1)
    have hneg : ((-1 : Fin n) : ℕ) = n - 1 := by
      simp [Fin.val_neg', Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    omega

private def localGadgetAdj (a b : Fin 6) : Bool :=
  (a == 0 && (b == 1 || b == 2)) ||
  (a == 1 && (b == 0 || b == 3)) ||
  (a == 2 && (b == 0 || b == 4 || b == 5)) ||
  (a == 3 && (b == 1 || b == 4 || b == 5)) ||
  (a == 4 && (b == 2 || b == 3)) ||
  (a == 5 && (b == 2 || b == 3))

private lemma localGadgetAdj_eq_true (a b : Fin 6) :
    localGadgetAdj a b = true ↔
      (a = 0 ∧ (b = 1 ∨ b = 2)) ∨
      (a = 1 ∧ (b = 0 ∨ b = 3)) ∨
      (a = 2 ∧ (b = 0 ∨ b = 4 ∨ b = 5)) ∨
      (a = 3 ∧ (b = 1 ∨ b = 4 ∨ b = 5)) ∨
      (a = 4 ∧ (b = 2 ∨ b = 3)) ∨
      (a = 5 ∧ (b = 2 ∨ b = 3)) := by
  revert a b
  decide

private lemma cubicFamilyGraph_adj_zero_iff {n : ℕ} [NeZero n] (a b : Fin 6) (r : Fin n) :
    (cubicFamilyGraph n).Adj (0, a) (r, b) ↔
      (r = 0 ∧ localGadgetAdj a b = true) ∨
      (r = 1 ∧ ((a = 4 ∧ b = 0) ∨ (a = 5 ∧ b = 1))) ∨
      (r = -1 ∧ ((b = 4 ∧ a = 0) ∨ (b = 5 ∧ a = 1))) := by
  have hr1 : (0 + 1) % n = r.val ↔ r = 1 := by
    have h1 : ((1 : Fin n) : ℕ) = 1 % n := by simp
    rw [zero_add, ← h1]
    exact ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by subst h; rfl⟩
  have hrneg : (r.val + 1) % n = 0 ↔ r = -1 := by
    have hneg : ((-1 : Fin n).val + 1) % n = 0 := by
      rw [fin_neg_one_val_add_one, Nat.mod_self]
    constructor
    · intro h
      exact add_right_cancel (Fin.ext (by simp [Fin.val_add, h]) : r + 1 = (-1 : Fin n) + 1)
    · intro h
      subst h
      exact hneg
  rw [cubicFamilyGraph_adj]
  simp only [Fin.val_zero, hr1, hrneg, eq_comm (a := (0 : Fin n)), localGadgetAdj_eq_true]

private lemma sum_exp_mul_adj_zero {n : ℕ} [NeZero n] (k : Fin n) (a b : Fin 6) :
    (∑ r : Fin n,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (n : ℂ)) *
        (cubicFamilyGraph n).adjMatrix ℂ (0, a) (r, b)) =
      (if localGadgetAdj a b = true then (1 : ℂ) else 0) +
      (if (a = 4 ∧ b = 0) ∨ (a = 5 ∧ b = 1) then
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) else 0) +
      (if (b = 4 ∧ a = 0) ∨ (b = 5 ∧ a = 1) then
        (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)))⁻¹ else 0) := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hω_one :
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((1 : Fin n) : ℂ) / (n : ℂ)) = ω := by
    rcases eq_or_ne n 1 with rfl | hn1
    · have hk0 : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt)
      subst hk0
      simp [ω]
    · have h1lt : 1 < n := lt_of_le_of_ne (NeZero.pos n) (Ne.symm hn1)
      simp [ω, Nat.mod_eq_of_lt h1lt]
  have hω_neg :
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((-1 : Fin n) : ℂ) / (n : ℂ)) = ω⁻¹ := by
    have hval : (((-1 : Fin n) : ℕ) : ℂ) + 1 = (n : ℂ) := by
      exact_mod_cast fin_neg_one_val_add_one n
    have hexp_mul :
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((-1 : Fin n) : ℂ) / (n : ℂ)) * ω =
          1 := by
      rw [← Complex.exp_add]
      have harg :
          2 * Real.pi * Complex.I * (k : ℂ) * ((-1 : Fin n) : ℂ) / (n : ℂ) +
            2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ) =
            (k : ℂ) * (2 * Real.pi * Complex.I) := by
        calc
          2 * Real.pi * Complex.I * (k : ℂ) * ((-1 : Fin n) : ℂ) / (n : ℂ) +
              2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)
              = 2 * Real.pi * Complex.I * (k : ℂ) * ((((-1 : Fin n) : ℕ) : ℂ) + 1) / (n : ℂ) := by
                ring
          _ = 2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (n : ℂ) := by rw [hval]
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hn0]
      rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
    exact eq_inv_of_mul_eq_one_left hexp_mul
  have hdisj :
      ¬ (localGadgetAdj a b = true ∧ ((a = 4 ∧ b = 0) ∨ (a = 5 ∧ b = 1))) ∧
      ¬ (localGadgetAdj a b = true ∧ ((b = 4 ∧ a = 0) ∨ (b = 5 ∧ a = 1))) ∧
      ¬ (((a = 4 ∧ b = 0) ∨ (a = 5 ∧ b = 1)) ∧ ((b = 4 ∧ a = 0) ∨ (b = 5 ∧ a = 1))) := by
    revert a b
    decide
  have hsplit (r : Fin n) :
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (n : ℂ)) *
          (cubicFamilyGraph n).adjMatrix ℂ (0, a) (r, b) =
        (if r = 0 ∧ localGadgetAdj a b = true then
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (n : ℂ)) else 0) +
        (if r = 1 ∧ ((a = 4 ∧ b = 0) ∨ (a = 5 ∧ b = 1)) then
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (n : ℂ)) else 0) +
        (if r = -1 ∧ ((b = 4 ∧ a = 0) ∨ (b = 5 ∧ a = 1)) then
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (n : ℂ)) else 0) := by
    simp only [SimpleGraph.adjMatrix_apply, cubicFamilyGraph_adj_zero_iff]
    by_cases h1 : localGadgetAdj a b = true
    · have h2 : ¬ ((a = 4 ∧ b = 0) ∨ (a = 5 ∧ b = 1)) := fun h ↦ hdisj.1 ⟨h1, h⟩
      have h3 : ¬ ((b = 4 ∧ a = 0) ∨ (b = 5 ∧ a = 1)) := fun h ↦ hdisj.2.1 ⟨h1, h⟩
      by_cases hr : r = 0 <;> simp [h1, h2, h3, hr]
    · by_cases h2 : (a = 4 ∧ b = 0) ∨ (a = 5 ∧ b = 1)
      · have h3 : ¬ ((b = 4 ∧ a = 0) ∨ (b = 5 ∧ a = 1)) := fun h ↦ hdisj.2.2 ⟨h2, h⟩
        by_cases hr : r = 1 <;> simp [h1, h2, h3, hr]
      · by_cases h3 : (b = 4 ∧ a = 0) ∨ (b = 5 ∧ a = 1)
        · by_cases hr : r = -1 <;> simp [h1, h2, h3, hr]
        · simp [h1, h2, h3]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hs0 : (∑ r : Fin n, if r = 0 ∧ localGadgetAdj a b = true then
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (n : ℂ)) else 0) =
      if localGadgetAdj a b = true then 1 else 0 := by
    rw [Finset.sum_eq_single (0 : Fin n)]
    · by_cases h : localGadgetAdj a b = true <;> simp [h]
    · intro r _ hr
      simp [hr]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hs1 : (∑ r : Fin n, if r = 1 ∧ ((a = 4 ∧ b = 0) ∨ (a = 5 ∧ b = 1)) then
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (n : ℂ)) else 0) =
      if (a = 4 ∧ b = 0) ∨ (a = 5 ∧ b = 1) then ω else 0 := by
    rw [Finset.sum_eq_single (1 : Fin n)]
    · by_cases h : (a = 4 ∧ b = 0) ∨ (a = 5 ∧ b = 1)
      · simp only [h, and_true, ↓reduceIte]
        exact hω_one
      · simp [h]
    · intro r _ hr
      simp [hr]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hs2 : (∑ r : Fin n, if r = -1 ∧ ((b = 4 ∧ a = 0) ∨ (b = 5 ∧ a = 1)) then
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (n : ℂ)) else 0) =
      if (b = 4 ∧ a = 0) ∨ (b = 5 ∧ a = 1) then ω⁻¹ else 0 := by
    rw [Finset.sum_eq_single (-1 : Fin n)]
    · by_cases h : (b = 4 ∧ a = 0) ∨ (b = 5 ∧ a = 1) <;> simp [h, hω_neg]
    · intro r _ hr
      simp [hr]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [hs0, hs1, hs2]

private lemma cubicFamily_row0_sum_eq {n : ℕ} [NeZero n] (x : ℂ) (k : Fin n) :
    (∑ r : Fin n,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (n : ℂ)) •
        row0Block (Matrix.scalar (Fin n × Fin 6) x - (cubicFamilyGraph n).adjMatrix ℂ) r) =
      cubicBlockMatrix x (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, row0Block_apply, Matrix.sub_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply, mul_sub]
  rw [Finset.sum_sub_distrib]
  have hdiag : (∑ r : Fin n,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (n : ℂ)) *
        if (0, a) = (r, b) then x else 0) = if a = b then x else 0 := by
    rw [Finset.sum_eq_single (0 : Fin n)]
    · by_cases hab : a = b <;> simp [hab]
    · intro r _ hr
      have hne : (0, a) ≠ (r, b) := fun h ↦ hr (congrArg Prod.fst h).symm
      simp [hne]
    · exact fun h0 ↦ absurd (Finset.mem_univ 0) h0
  rw [hdiag, sum_exp_mul_adj_zero]
  fin_cases a <;> fin_cases b <;>
    simp [cubicBlockMatrix, localGadgetAdj]

/-- Exact characteristic polynomial of `cubicFamilyGraph n` (`easypart.tex:65-96`) for `1 ≤ n`. -/
theorem charpoly_adjMatrix_cubicFamilyGraph {n : ℕ} (hn : 1 ≤ n) :
    ((cubicFamilyGraph n).adjMatrix ℝ).charpoly =
      Polynomial.X ^ n * (Polynomial.X - 1) ^ n * (Polynomial.X + 2) ^ n *
        ∏ j : Fin n,
          (Polynomial.X ^ 3 - Polynomial.X ^ 2 - 6 * Polynomial.X +
            Polynomial.C (4 * (1 - Real.cos (2 * Real.pi * (j : ℝ) / n)))) := by
  have : NeZero n := ⟨by omega⟩
  let rhs : ℝ[X] :=
    Polynomial.X ^ n * (Polynomial.X - 1) ^ n * (Polynomial.X + 2) ^ n *
      ∏ j : Fin n,
        (Polynomial.X ^ 3 - Polynomial.X ^ 2 - 6 * Polynomial.X +
          Polynomial.C (4 * (1 - Real.cos (2 * Real.pi * (j : ℝ) / n))))
  refine Polynomial.funext fun x ↦ Complex.ofReal_inj.mp ?_
  have hlhs : Complex.ofReal (((cubicFamilyGraph n).adjMatrix ℝ).charpoly.eval x) =
      (Matrix.scalar (Fin n × Fin 6) (x : ℂ) - (cubicFamilyGraph n).adjMatrix ℂ).det := by
    have hmap : (Matrix.scalar (Fin n × Fin 6) x - (cubicFamilyGraph n).adjMatrix ℝ).map
        Complex.ofRealHom =
        Matrix.scalar (Fin n × Fin 6) (x : ℂ) - (cubicFamilyGraph n).adjMatrix ℂ := by
      ext p q
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
        SimpleGraph.adjMatrix_apply]
      split_ifs <;> simp
    rw [Matrix.eval_charpoly]
    change Complex.ofRealHom ((Matrix.scalar (Fin n × Fin 6) x -
      (cubicFamilyGraph n).adjMatrix ℝ).det) = _
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap]
  have hdet :
      (Matrix.scalar (Fin n × Fin 6) (x : ℂ) - (cubicFamilyGraph n).adjMatrix ℂ).det =
        ∏ k : Fin n,
          ((x : ℂ) * ((x : ℂ) - 1) * ((x : ℂ) + 2) *
            ((x : ℂ) ^ 3 - (x : ℂ) ^ 2 - 6 * (x : ℂ) +
              4 * (1 - (Real.cos (2 * Real.pi * (k : ℝ) / n) : ℂ)))) := by
    have hcirc :
        Matrix.IsBlockCirculant
          (Matrix.scalar (Fin n × Fin 6) (x : ℂ) - (cubicFamilyGraph n).adjMatrix ℂ) := by
      have hsc : Matrix.IsBlockCirculant (Matrix.scalar (Fin n × Fin 6) (x : ℂ)) := by
        intro i j k a c
        simp [Matrix.scalar_apply, Matrix.diagonal_apply]
      exact hsc.sub (isBlockCirculant_adjMatrix_cubicFamilyGraph n ℂ)
    rw [det_of_isBlockCirculant hcirc]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [cubicFamily_row0_sum_eq (x : ℂ) k,
      det_cubicBlockMatrix (x : ℂ) _ (Complex.exp_ne_zero _)]
    have hcos :
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) +
            (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)))⁻¹ =
          2 * (Real.cos (2 * Real.pi * (k : ℝ) / n) : ℂ) := by
      let θ : ℂ := 2 * Real.pi * (k : ℂ) / (n : ℂ)
      have hθ : ((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) = θ := by
        dsimp [θ]
        push_cast
        ring
      have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) =
          Complex.exp (θ * Complex.I) := by
        congr 1; dsimp [θ]; ring
      have hexp2 : (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)))⁻¹ =
          Complex.exp (-(θ * Complex.I)) := by
        rw [← Complex.exp_neg]
        congr 1; dsimp [θ]; ring
      rw [hexp2, hexp1, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
        Complex.sin_neg, Complex.ofReal_cos, hθ]
      ring
    rw [hcos]
    ring
  have hrhs : Complex.ofReal (rhs.eval x) =
      ∏ k : Fin n,
        ((x : ℂ) * ((x : ℂ) - 1) * ((x : ℂ) + 2) *
          ((x : ℂ) ^ 3 - (x : ℂ) ^ 2 - 6 * (x : ℂ) +
            4 * (1 - (Real.cos (2 * Real.pi * (k : ℝ) / n) : ℂ)))) := by
    simp only [rhs, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_add, Polynomial.eval_ofNat,
      Polynomial.eval_prod, Polynomial.eval_C, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_ofNat,
      Complex.ofReal_prod]
    have hprod_const (z : ℂ) : z ^ n = ∏ _k : Fin n, z := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod_const (x : ℂ), hprod_const ((x : ℂ) - 1), hprod_const ((x : ℂ) + 2),
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rw [hlhs, hdet, hrhs]

end CubicFamilyCharpoly

/-! ### 3. Spectral Gap Theorem for `X(n)` (`thm:notmax`) -/

section NotMaxIntervals

private lemma sqrt_seventeen_bounds : (4 : ℝ) < Real.sqrt 17 ∧ Real.sqrt 17 < 5 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma cubic_alpha_ne_zero_of_mem_intervals {x α : ℝ} (hα0 : 0 ≤ α) (hα8 : α ≤ 8)
    (hx : x ∈ Set.Ioo (-2 : ℝ) 0 ∨
      x ∈ Set.Ioo (-3 : ℝ) ((-1 - Real.sqrt 17) / 2) ∨
      x ∈ Set.Ioo ((-1 + Real.sqrt 17) / 2) 2) :
    x ^ 3 - x ^ 2 - 6 * x + α ≠ 0 := by
  have hquad_pos {t : ℝ} (ht : t < (-1 - Real.sqrt 17) / 2 ∨ (-1 + Real.sqrt 17) / 2 < t) :
      0 < t ^ 2 + t - 4 := by
    have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    have hfact : t ^ 2 + t - 4 =
        (t - (-1 - Real.sqrt 17) / 2) * (t - (-1 + Real.sqrt 17) / 2) := by
      linear_combination (1 / 4 : ℝ) * hsq
    have hlt_roots : (-1 - Real.sqrt 17) / 2 < (-1 + Real.sqrt 17) / 2 := by
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 17)]
    rw [hfact]
    rcases ht with ht1 | ht2
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact mul_pos (by linarith) (by linarith)
  rcases hx with ⟨hm2, h0⟩ | ⟨_, hx1⟩ | ⟨hx2, hlt2⟩
  · have hcubic : 0 < x ^ 3 - x ^ 2 - 6 * x := by
      have hfact : x ^ 3 - x ^ 2 - 6 * x = (-x) * (3 - x) * (x + 2) := by ring
      rw [hfact]
      exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    linarith
  · have h17 := sqrt_seventeen_bounds.1
    have hlt2 : x < 2 := by linarith
    have hq : 0 < x ^ 2 + x - 4 := hquad_pos (Or.inl hx1)
    have hcubic8 : x ^ 3 - x ^ 2 - 6 * x + 8 < 0 := by
      have hfact : x ^ 3 - x ^ 2 - 6 * x + 8 = (x - 2) * (x ^ 2 + x - 4) := by ring
      rw [hfact]
      exact mul_neg_of_neg_of_pos (by linarith) hq
    linarith
  · have hq : 0 < x ^ 2 + x - 4 := hquad_pos (Or.inr hx2)
    have hcubic8 : x ^ 3 - x ^ 2 - 6 * x + 8 < 0 := by
      have hfact : x ^ 3 - x ^ 2 - 6 * x + 8 = (x - 2) * (x ^ 2 + x - 4) := by ring
      rw [hfact]
      exact mul_neg_of_neg_of_pos (by linarith) hq
    linarith

/-- **Three-interval avoidance (`thm:notmax`)**: for `2 ≤ n`, no real adjacency eigenvalue of
`cubicFamilyGraph n` lies in `(-2, 0)`, `(-3, (-1 - √17) / 2)`, or `((-1 + √17) / 2, 2)`. -/
theorem adjEigenvalues_notMem_intervals_cubicFamilyGraph {n : ℕ} (hn : 2 ≤ n)
    (i : Fin (Fintype.card (Fin n × Fin 6))) :
    (cubicFamilyGraph n).adjEigenvalues i ∉ Set.Ioo (-2 : ℝ) 0 ∧
      (cubicFamilyGraph n).adjEigenvalues i ∉ Set.Ioo (-3 : ℝ) ((-1 - Real.sqrt 17) / 2) ∧
      (cubicFamilyGraph n).adjEigenvalues i ∉ Set.Ioo ((-1 + Real.sqrt 17) / 2) 2 := by
  let x : ℝ := (cubicFamilyGraph n).adjEigenvalues i
  have hroot : ((cubicFamilyGraph n).adjMatrix ℝ).charpoly.eval x = 0 :=
    (cubicFamilyGraph n).eval_charpoly_adjMatrix_adjEigenvalues i
  rw [charpoly_adjMatrix_cubicFamilyGraph (by omega)] at hroot
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_prod,
    Polynomial.eval_C, mul_eq_zero, pow_eq_zero_iff (by omega : n ≠ 0),
    Finset.prod_eq_zero_iff] at hroot
  have h17 := sqrt_seventeen_bounds
  have hnot_eq (h : x = 0 ∨ x = 1 ∨ x = -2) :
      x ∉ Set.Ioo (-2 : ℝ) 0 ∧
        x ∉ Set.Ioo (-3 : ℝ) ((-1 - Real.sqrt 17) / 2) ∧
        x ∉ Set.Ioo ((-1 + Real.sqrt 17) / 2) 2 := by
    rcases h with hx0 | hx1 | hxm2 <;>
      refine ⟨fun ⟨_, _⟩ ↦ by linarith, fun ⟨_, _⟩ ↦ by linarith, fun ⟨_, _⟩ ↦ by linarith⟩
  have hnot_cubic (hx : x ∈ Set.Ioo (-2 : ℝ) 0 ∨
      x ∈ Set.Ioo (-3 : ℝ) ((-1 - Real.sqrt 17) / 2) ∨
      x ∈ Set.Ioo ((-1 + Real.sqrt 17) / 2) 2) : False := by
    rcases hroot with ((h0 | h1) | hm2) | ⟨j, _, hj⟩
    · rcases hx with h | h | h
      · exact (hnot_eq (Or.inl h0)).1 h
      · exact (hnot_eq (Or.inl h0)).2.1 h
      · exact (hnot_eq (Or.inl h0)).2.2 h
    · have h1' : x = 1 := by linarith
      rcases hx with h | h | h
      · exact (hnot_eq (Or.inr (Or.inl h1'))).1 h
      · exact (hnot_eq (Or.inr (Or.inl h1'))).2.1 h
      · exact (hnot_eq (Or.inr (Or.inl h1'))).2.2 h
    · have hm2' : x = -2 := by linarith
      rcases hx with h | h | h
      · exact (hnot_eq (Or.inr (Or.inr hm2'))).1 h
      · exact (hnot_eq (Or.inr (Or.inr hm2'))).2.1 h
      · exact (hnot_eq (Or.inr (Or.inr hm2'))).2.2 h
    · have hcos1 : -1 ≤ Real.cos (2 * Real.pi * (j : ℝ) / n) := Real.neg_one_le_cos _
      have hcos2 : Real.cos (2 * Real.pi * (j : ℝ) / n) ≤ 1 := Real.cos_le_one _
      exact cubic_alpha_ne_zero_of_mem_intervals (by linarith) (by linarith) hx hj
  exact ⟨fun h ↦ hnot_cubic (Or.inl h),
    fun h ↦ hnot_cubic (Or.inr (Or.inl h)),
    fun h ↦ hnot_cubic (Or.inr (Or.inr h))⟩

/-- For `2 ≤ n`, `cubicFamilyGraph n` has no adjacency eigenvalues in `(-2, 0)`. -/
theorem noEigenvaluesInOpenNegTwoZero_cubicFamilyGraph {n : ℕ} (hn : 2 ≤ n) :
    NoEigenvaluesInOpenNegTwoZero (cubicFamilyGraph n) :=
  fun i ↦ (adjEigenvalues_notMem_intervals_cubicFamilyGraph hn i).1

end NotMaxIntervals

end Papers.arxiv_2506_05861
