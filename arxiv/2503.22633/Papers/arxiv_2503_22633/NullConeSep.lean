module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim van den Berg, Matthias Christandl,
   Vladimir Lysikov, Harold Nieuwboer, Michael Walter, Jeroen Zuiddam, "The moment polytope of
   matrix multiplication is not maximal", arXiv:2503.22633, https://arxiv.org/abs/2503.22633.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2503_22633.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Basic
import Papers.arxiv_2503_22633.ZariskiEucl

/-!
# Polynomial Evaluation and LDU Separation on `SL`-Orbits

This module defines `evalPoly3` and `IsSLInvariantPoly3`, proves `L * D * U` density in
`SL_n(ℂ)`, and constructs a polynomial separating `0` from `SL · T` whenever
`IsSLSemistable3 T` using `ZariskiEucl.mem_closure_of_mem_zeroLocus_ker_frac`.
-/

public section

namespace Papers.arxiv_2503_22633

open Filter Metric Topology
open scoped Matrix

/-- Evaluation of a complex polynomial in tensor coordinates at a 3-tensor `T`. -/
@[expose] noncomputable def evalPoly3 {a b c : ℕ}
    (P : MvPolynomial (Fin a × Fin b × Fin c) ℂ) (T : Tensor3 a b c) : ℂ :=
  MvPolynomial.eval (fun p => T p.1 p.2.1 p.2.2) P

theorem evalPoly3_eq {a b c : ℕ}
    (P : MvPolynomial (Fin a × Fin b × Fin c) ℂ) (T : Tensor3 a b c) :
    evalPoly3 P T = MvPolynomial.eval (fun p => T p.1 p.2.1 p.2.2) P := by rfl

/-- A polynomial on `Tensor3 a b c` is `SL`-invariant if `P(g · T) = P(T)` for all
`g ∈ SL_a × SL_b × SL_c` and `T`. -/
@[expose] def IsSLInvariantPoly3 {a b c : ℕ}
    (P : MvPolynomial (Fin a × Fin b × Fin c) ℂ) : Prop :=
  ∀ (g : SL3 a b c) (T : Tensor3 a b c), evalPoly3 P (slAction3 g T) = evalPoly3 P T

theorem continuous_evalPoly3 {a b c : ℕ}
    (P : MvPolynomial (Fin a × Fin b × Fin c) ℂ) :
    Continuous (fun T : Tensor3 a b c => evalPoly3 P T) := by
  unfold evalPoly3
  induction P using MvPolynomial.induction_on with
  | C r => simpa only [MvPolynomial.eval_C] using continuous_const
  | add p q hp hq =>
      simp only [map_add]
      fun_prop
  | mul_X p i hp =>
      have hi : Continuous (fun T : Tensor3 a b c => T i.1 i.2.1 i.2.2) := by fun_prop
      simp only [map_mul, MvPolynomial.eval_X]
      fun_prop

theorem evalPoly3_smul_homogeneous {a b c d : ℕ}
    {P : MvPolynomial (Fin a × Fin b × Fin c) ℂ} (hP : P.IsHomogeneous d)
    (z : ℂ) (T : Tensor3 a b c) :
    evalPoly3 P (z • T) = z ^ d * evalPoly3 P T := by
  unfold evalPoly3
  have h : (fun p : Fin a × Fin b × Fin c => (z • T) p.1 p.2.1 p.2.2) =
      z • (fun p : Fin a × Fin b × Fin c => T p.1 p.2.1 p.2.2) := by
    ext p; simp
  rw [h]
  exact hP.eval_smul z (fun p => T p.1 p.2.1 p.2.2)

theorem evalPoly3_zero_of_isHomogeneous {a b c d : ℕ}
    {P : MvPolynomial (Fin a × Fin b × Fin c) ℂ} (hd : 0 < d) (hP : P.IsHomogeneous d) :
    evalPoly3 P (0 : Tensor3 a b c) = 0 := by
  have h := evalPoly3_smul_homogeneous hP 0 (0 : Tensor3 a b c)
  rw [zero_smul, zero_pow (Nat.ne_of_gt hd), zero_mul] at h
  exact h

/-! ### LDU Factorization and Density of Rational Parametrization in `SL_n(ℂ)` -/

private def lowerUnitMat (n : ℕ) (z : Fin n → Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if j < i then z i j else if i = j then 1 else 0

private def upperUnitMat (n : ℕ) (z : Fin n → Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if i < j then z i j else if i = j then 1 else 0

private def diagDenVal (n : ℕ) (z : Fin n → Fin n → ℂ) : ℂ :=
  ∏ i : Fin n, if (i : ℕ) + 1 < n then z i i else 1

private noncomputable def diagSLMat (n : ℕ) (z : Fin n → Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i => if (i : ℕ) + 1 < n then z i i else (diagDenVal n z)⁻¹

private noncomputable def lduMat (n : ℕ) (z : Fin n → Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  lowerUnitMat n z * diagSLMat n z * upperUnitMat n z

private theorem det_lowerUnitMat (n : ℕ) (z : Fin n → Fin n → ℂ) :
    (lowerUnitMat n z).det = 1 := by
  have htri : (lowerUnitMat n z).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    simp only [lowerUnitMat, not_lt.mpr (le_of_lt hij'), ↓reduceIte, ne_of_lt hij']
  rw [Matrix.det_of_isLowerTriangular _ htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [lowerUnitMat]

private theorem det_upperUnitMat (n : ℕ) (z : Fin n → Fin n → ℂ) :
    (upperUnitMat n z).det = 1 := by
  have htri : (upperUnitMat n z).IsUpperTriangular := by
    intro i j hij
    have hij' : j < i := hij
    simp only [upperUnitMat, not_lt.mpr (le_of_lt hij'), ↓reduceIte, ne_of_gt hij']
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [upperUnitMat]

private theorem det_lduMat {n : ℕ} {z : Fin n → Fin n → ℂ} (hz : diagDenVal n z ≠ 0) :
    (lduMat n z).det = 1 := by
  rw [lduMat, Matrix.det_mul, Matrix.det_mul, det_lowerUnitMat, det_upperUnitMat, one_mul, mul_one]
  rw [diagSLMat, Matrix.det_diagonal]
  rcases n with _ | m
  · simp
  · have hlast : ¬ ((Fin.last m : ℕ) + 1 < m + 1) := by simp
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : Fin (m + 1) => i = Fin.last m)]
    have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i = Fin.last m),
        if (i : ℕ) + 1 < m + 1 then z i i else (diagDenVal (m + 1) z)⁻¹) =
        (diagDenVal (m + 1) z)⁻¹ := by
      have hfil : Finset.univ.filter (fun i : Fin (m + 1) => i = Fin.last m) = {Fin.last m} := by
        ext i; simp
      simp only [hfil, Finset.prod_singleton, hlast, ↓reduceIte]
    have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => ¬ i = Fin.last m),
        if (i : ℕ) + 1 < m + 1 then z i i else (diagDenVal (m + 1) z)⁻¹) =
        diagDenVal (m + 1) z := by
      unfold diagDenVal
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun i : Fin (m + 1) => i = Fin.last m)
        (fun i : Fin (m + 1) => if (i : ℕ) + 1 < m + 1 then z i i else 1)]
      have hfil : Finset.univ.filter (fun i : Fin (m + 1) => i = Fin.last m) = {Fin.last m} := by
        ext i; simp
      simp only [hfil, Finset.prod_singleton, hlast, ↓reduceIte, one_mul]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ Fin.last m := (Finset.mem_filter.mp hi).2
      have hlt : (i : ℕ) + 1 < m + 1 := Nat.succ_lt_succ (lt_of_le_of_ne (Fin.is_le i)
        fun h => hne (Fin.ext h))
      simp [hlt]
    rw [h1, h2, inv_mul_cancel₀ hz]

private theorem exists_ldu_of_leadingMinors_ne_zero :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ),
      (∀ (k : ℕ) (hk : k ≤ n),
        (M.submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0) →
      ∃ (L D U : Matrix (Fin n) (Fin n) ℂ),
        (∀ i j, i < j → L i j = 0) ∧ (∀ i, L i i = 1) ∧
        (∀ i j, j < i → U i j = 0) ∧ (∀ i, U i i = 1) ∧
        (∃ d : Fin n → ℂ, D = Matrix.diagonal d ∧ ∀ i, d i ≠ 0) ∧
        M = L * D * U
  | 0, M, _ =>
    ⟨1, 1, 1,
      fun i _ _ => absurd i.isLt (Nat.not_lt_zero _),
      fun i => absurd i.isLt (Nat.not_lt_zero _),
      fun i _ _ => absurd i.isLt (Nat.not_lt_zero _),
      fun i => absurd i.isLt (Nat.not_lt_zero _),
      ⟨fun i => absurd i.isLt (Nat.not_lt_zero _),
        by ext i; exact absurd i.isLt (Nat.not_lt_zero _),
        fun i => absurd i.isLt (Nat.not_lt_zero _)⟩,
      by ext i; exact absurd i.isLt (Nat.not_lt_zero _)⟩
  | m + 1, M, hmin => by
    let M₀ : Matrix (Fin m) (Fin m) ℂ := M.submatrix Fin.castSucc Fin.castSucc
    have hmin₀ : ∀ (k : ℕ) (hk : k ≤ m),
        (M₀.submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0 := by
      intro k hk
      have hk' : k ≤ m + 1 := Nat.le_succ_of_le hk
      have hsub : M₀.submatrix (Fin.castLE hk) (Fin.castLE hk) =
          M.submatrix (Fin.castLE hk') (Fin.castLE hk') := by
        ext i j; rfl
      rw [hsub]
      exact hmin k hk'
    rcases exists_ldu_of_leadingMinors_ne_zero M₀ hmin₀ with
      ⟨L₀, D₀, U₀, hL₀_zero, hL₀_diag, hU₀_zero, hU₀_diag, ⟨d₀, rfl, hd₀_ne⟩, hM₀_eq⟩
    have hL₀_tri : L₀.IsLowerTriangular := fun i j hij => hL₀_zero i j hij
    have hU₀_tri : U₀.IsUpperTriangular := fun i j hij => hU₀_zero i j hij
    have hL₀_det : L₀.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular _ hL₀_tri]
      exact Finset.prod_eq_one fun i _ => hL₀_diag i
    have hU₀_det : U₀.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hU₀_tri]
      exact Finset.prod_eq_one fun i _ => hU₀_diag i
    have hD₀_det : (Matrix.diagonal d₀).det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => hd₀_ne i
    let LD₀ : Matrix (Fin m) (Fin m) ℂ := L₀ * Matrix.diagonal d₀
    let DU₀ : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal d₀ * U₀
    have hLD₀_det : LD₀.det ≠ 0 := by
      rw [Matrix.det_mul, hL₀_det, one_mul]; exact hD₀_det
    have hDU₀_det : DU₀.det ≠ 0 := by
      rw [Matrix.det_mul, hU₀_det, mul_one]; exact hD₀_det
    have hLD₀_unit : IsUnit LD₀.det := hLD₀_det.isUnit
    have hDU₀_unit : IsUnit (DU₀ᵀ).det := by rw [Matrix.det_transpose]; exact hDU₀_det.isUnit
    let col_m : Fin m → ℂ := fun i => M i.castSucc (Fin.last m)
    let row_m : Fin m → ℂ := fun j => M (Fin.last m) j.castSucc
    let u : Fin m → ℂ := LD₀⁻¹ *ᵥ col_m
    let l : Fin m → ℂ := (DU₀ᵀ)⁻¹ *ᵥ row_m
    let s : ℂ := M (Fin.last m) (Fin.last m) - ∑ k : Fin m, l k * d₀ k * u k
    let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun i j =>
      Fin.lastCases
        (Fin.lastCases 1 l j)
        (fun i' => Fin.lastCases 0 (fun j' => L₀ i' j') j) i
    let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun i j =>
      Fin.lastCases
        (Fin.lastCases 1 (fun _ => 0) j)
        (fun i' => Fin.lastCases (u i') (fun j' => U₀ i' j') j) i
    let d : Fin (m + 1) → ℂ := Fin.snoc d₀ s
    have hsplitFin : ∀ k : Fin (m + 1), (∃ k' : Fin m, k = k'.castSucc) ∨ k = Fin.last m := by
      intro k
      by_cases hk : (k : ℕ) < m
      · exact Or.inl ⟨⟨k.1, hk⟩, Fin.ext rfl⟩
      · exact Or.inr (Fin.ext (by simp [Fin.val_last]; omega))
    have hL_zero : ∀ i j : Fin (m + 1), i < j → L i j = 0 := by
      intro i j hij
      rcases hsplitFin i with ⟨i', rfl⟩ | rfl <;> rcases hsplitFin j with ⟨j', rfl⟩ | rfl
      · simp only [L, Fin.lastCases_castSucc]
        exact hL₀_zero i' j' (Fin.castSucc_lt_castSucc_iff.mp hij)
      · simp [L]
      · exact absurd hij (not_lt_of_ge (Fin.le_last j'.castSucc))
      · exact absurd hij (lt_irrefl _)
    have hL_diag : ∀ i : Fin (m + 1), L i i = 1 := by
      intro i
      rcases hsplitFin i with ⟨i', rfl⟩ | rfl
      · simp only [L, Fin.lastCases_castSucc]; exact hL₀_diag i'
      · simp [L]
    have hU_zero : ∀ i j : Fin (m + 1), j < i → U i j = 0 := by
      intro i j hij
      rcases hsplitFin i with ⟨i', rfl⟩ | rfl <;> rcases hsplitFin j with ⟨j', rfl⟩ | rfl
      · simp only [U, Fin.lastCases_castSucc]
        exact hU₀_zero i' j' (Fin.castSucc_lt_castSucc_iff.mp hij)
      · exact absurd hij (not_lt_of_ge (Fin.le_last i'.castSucc))
      · simp [U]
      · exact absurd hij (lt_irrefl _)
    have hU_diag : ∀ i : Fin (m + 1), U i i = 1 := by
      intro i
      rcases hsplitFin i with ⟨i', rfl⟩ | rfl
      · simp only [U, Fin.lastCases_castSucc]; exact hU₀_diag i'
      · simp [U]
    have hmul : M = L * Matrix.diagonal d * U := by
      ext i j
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp_rw [Matrix.diagonal_mul]
      rw [Fin.sum_univ_castSucc]
      rcases hsplitFin i with ⟨i', rfl⟩ | rfl <;> rcases hsplitFin j with ⟨j', rfl⟩ | rfl
      · simp only [L, U, d, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.snoc_castSucc,
          Fin.snoc_last, mul_zero, add_zero]
        have hentry := congr_fun (congr_fun hM₀_eq i') j'
        rw [Matrix.mul_assoc, Matrix.mul_apply] at hentry
        simp_rw [Matrix.diagonal_mul] at hentry
        exact hentry
      · simp only [L, U, d, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.snoc_castSucc,
          Fin.snoc_last, zero_mul, add_zero, mul_one]
        have hcol : (LD₀ *ᵥ u) i' = col_m i' := by
          simp only [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hLD₀_unit, Matrix.one_mulVec]
        simpa [LD₀, Matrix.mulVec, dotProduct, Matrix.mul_diagonal, mul_assoc,
          col_m] using hcol.symm
      · simp only [L, U, d, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.snoc_last,
          Fin.snoc_castSucc, mul_zero, add_zero]
        have hrow : (DU₀ᵀ *ᵥ l) j' = row_m j' := by
          simp only [l, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDU₀_unit, Matrix.one_mulVec]
        simpa [DU₀, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.diagonal_mul,
          mul_assoc, mul_comm, mul_left_comm, row_m] using hrow.symm
      · simp only [L, U, d, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.snoc_last,
          Fin.snoc_castSucc, one_mul, mul_one]
        simp only [s, mul_assoc]
        ring
    have hs_ne : s ≠ 0 := by
      intro hs0
      have hdetM : M.det = 0 := by
        rw [hmul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
        have h0 : (∏ k : Fin (m + 1), d k) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (Fin.last m)) (by simp [d, hs0])
        simp [h0]
      exact hmin (m + 1) le_rfl (by simpa [Matrix.submatrix_id_id] using hdetM)
    have hd_ne : ∀ i : Fin (m + 1), d i ≠ 0 :=
      Fin.lastCases (by simpa [d] using hs_ne) (fun i' => by simpa [d] using hd₀_ne i')
    exact ⟨L, Matrix.diagonal d, U, hL_zero, hL_diag,
      hU_zero, hU_diag, ⟨d, rfl, hd_ne⟩, hmul⟩

private theorem lduMat_surjective_of_leadingMinors_ne_zero {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (hM_det : M.det = 1)
    (hmin : ∀ (k : ℕ) (hk : k ≤ n),
      (M.submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0) :
    ∃ z : Fin n → Fin n → ℂ, diagDenVal n z ≠ 0 ∧ lduMat n z = M := by
  rcases exists_ldu_of_leadingMinors_ne_zero M hmin with
    ⟨L, D, U, hL_zero, hL_diag, hU_zero, hU_diag, ⟨d, rfl, hd_ne⟩, hfac⟩
  let z : Fin n → Fin n → ℂ := fun i j =>
    if j < i then L i j else if i < j then U i j else d i
  have hL : lowerUnitMat n z = L := by
    ext i j
    simp only [lowerUnitMat, z]
    split_ifs with h1 h2
    · rfl
    · subst h2; exact (hL_diag i).symm
    · exact (hL_zero i j (lt_of_le_of_ne (not_lt.mp h1) h2)).symm
  have hU : upperUnitMat n z = U := by
    ext i j
    simp only [upperUnitMat, z]
    by_cases hij : i < j
    · have hji : ¬ j < i := not_lt.mpr (le_of_lt hij)
      simp [hij, hji]
    · by_cases heq : i = j
      · subst heq; simp [(hU_diag i).symm]
      · have hji : j < i := lt_of_le_of_ne (not_lt.mp hij) (Ne.symm heq)
        simp [hij, heq, (hU_zero i j hji).symm]
  have hprod_d : ∏ i : Fin n, d i = 1 := by
    have hL_det : L.det = 1 := by
      rw [← hL]; exact det_lowerUnitMat n z
    have hU_det : U.det = 1 := by
      rw [← hU]; exact det_upperUnitMat n z
    have hD_det : M.det = ∏ i : Fin n, d i := by
      rw [hfac, Matrix.det_mul, Matrix.det_mul, hL_det, hU_det, one_mul, mul_one,
        Matrix.det_diagonal]
    exact hD_det.symm.trans hM_det
  have hz_den : diagDenVal n z ≠ 0 := by
    unfold diagDenVal
    rw [Finset.prod_ne_zero_iff]
    intro i _
    split_ifs with hi
    · simp only [z, lt_self_iff_false, ↓reduceIte]
      exact hd_ne i
    · exact one_ne_zero
  have hD : diagSLMat n z = Matrix.diagonal d := by
    ext i j
    simp only [diagSLMat, Matrix.diagonal_apply]
    split_ifs with hij hlt
    · subst hij
      simp only [z, lt_self_iff_false, ↓reduceIte]
    · subst hij
      rcases n with _ | m
      · exact absurd i.isLt (Nat.not_lt_zero _)
      · have hi_last : i = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
        subst hi_last
        have hden : diagDenVal (m + 1) z * d (Fin.last m) = 1 := by
          rw [← hprod_d]
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
            (fun j : Fin (m + 1) => j = Fin.last m) d]
          have hfil : Finset.univ.filter (fun j : Fin (m + 1) => j = Fin.last m) =
              {Fin.last m} := by ext j; simp
          rw [hfil, Finset.prod_singleton, mul_comm]
          congr 1
          unfold diagDenVal
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
            (fun j : Fin (m + 1) => j = Fin.last m)
            (fun j : Fin (m + 1) => if (j : ℕ) + 1 < m + 1 then z j j else 1)]
          have hnot_lt : ¬ ((Fin.last m : ℕ) + 1 < m + 1) := by simp
          rw [hfil, Finset.prod_singleton]
          simp only [hnot_lt, ↓reduceIte, one_mul]
          refine Finset.prod_congr rfl fun j hj => ?_
          have hne : j ≠ Fin.last m := (Finset.mem_filter.mp hj).2
          have hj_lt : (j : ℕ) + 1 < m + 1 := Nat.succ_lt_succ (lt_of_le_of_ne
            (Nat.lt_succ_iff.mp j.isLt) fun h => hne (Fin.ext (by simpa [Fin.val_last] using h)))
          simp [hj_lt, z]
        exact inv_eq_of_mul_eq_one_right hden
    · rfl
  refine ⟨z, hz_den, ?_⟩
  rw [lduMat, hL, hD, hU, ← hfac]

private theorem dense_lduMat_in_SL (n : ℕ) :
    ∀ g : Matrix.SpecialLinearGroup (Fin n) ℂ,
      g.1 ∈ closure {M : Matrix (Fin n) (Fin n) ℂ |
        ∃ z : Fin n → Fin n → ℂ, diagDenVal n z ≠ 0 ∧ M = lduMat n z} := by
  intro g
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine subset_closure ⟨fun i _ => absurd i.isLt (Nat.not_lt_zero _), by simp [diagDenVal], ?_⟩
    ext i; exact absurd i.isLt (Nat.not_lt_zero _)
  let leadPoly (k : ℕ) (hk : k ≤ n) : Polynomial ℂ :=
    (Matrix.of fun i j : Fin k =>
      Polynomial.C (g.1 (Fin.castLE hk i) (Fin.castLE hk j)) +
      if i = j then Polynomial.X else 0).det
  have hlead_ne : ∀ (k : ℕ) (hk : k ≤ n), leadPoly k hk ≠ 0 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp [leadPoly]
    · let F : ℝ → Matrix (Fin k) (Fin k) ℂ := fun t =>
        Matrix.of fun i j : Fin k => (t : ℂ) * g.1 (Fin.castLE hk i) (Fin.castLE hk j) +
          if i = j then (1 : ℂ) else 0
      have hF_cont : Continuous F := continuous_matrix fun i j => by dsimp [F]; fun_prop
      have hF0 : F 0 = 1 := by ext i j; simp [F, Matrix.one_apply]
      have hlim : Tendsto (fun R : ℝ => (F R⁻¹).det) atTop (𝓝 (1 : ℂ)) := by
        have h0 := ((Continuous.matrix_det hF_cont).tendsto 0).comp tendsto_inv_atTop_zero
        rwa [Function.comp_def, hF0, Matrix.det_one] at h0
      have hev := hlim.eventually_ne one_ne_zero
      rcases (hev.and (eventually_gt_atTop (0 : ℝ))).exists with ⟨R, hdet_ne, hR_pos⟩
      have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR_pos)
      have heval : (leadPoly k hk).eval (R : ℂ) = (R : ℂ) ^ k * (F R⁻¹).det := by
        dsimp only [leadPoly]
        let Mpoly : Matrix (Fin k) (Fin k) (Polynomial ℂ) := Matrix.of fun i j : Fin k =>
          Polynomial.C (g.1 (Fin.castLE hk i) (Fin.castLE hk j)) +
          if i = j then Polynomial.X else 0
        calc
          Polynomial.eval (R : ℂ) Mpoly.det
              = ((Polynomial.evalRingHom (R : ℂ)).mapMatrix Mpoly).det :=
                RingHom.map_det (Polynomial.evalRingHom (R : ℂ)) Mpoly
          _ = ((R : ℂ) • F R⁻¹).det := by
                congr 1; ext i j
                simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Mpoly, Matrix.of_apply,
                  Polynomial.coe_evalRingHom, F, Matrix.smul_apply, smul_eq_mul]
                rw [Polynomial.eval_add, Polynomial.eval_C, apply_ite (Polynomial.eval (R : ℂ)),
                  Polynomial.eval_X, Polynomial.eval_zero]
                have hRr : (R : ℂ) * ((R⁻¹ : ℝ) : ℂ) = 1 := by
                  push_cast; exact mul_inv_cancel₀ hRc
                rw [mul_add, ← mul_assoc, hRr, one_mul]
                split_ifs <;> simp
          _ = (R : ℂ) ^ k * (F R⁻¹).det := by
                rw [Matrix.det_smul, Fintype.card_fin]
      intro hp0
      rw [hp0, Polynomial.eval_zero] at heval
      exact mul_ne_zero (pow_ne_zero k hRc) hdet_ne heval.symm
  let Q : Polynomial ℂ := ∏ k : Fin (n + 1), leadPoly k.1 (Nat.lt_succ_iff.mp k.2)
  have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hlead_ne k.1 _
  let lastRow : Fin n := ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩
  have hseq_lim : ∀ t : ℂ, t ∉ Q.roots.toFinset →
      let A := g.1 + t • (1 : Matrix (Fin n) (Fin n) ℂ)
      A.det ≠ 0 ∧ ∀ (k : ℕ) (hk : k ≤ n),
        ((A.updateRow lastRow ((A.det)⁻¹ • A lastRow)).submatrix
          (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0 := by
    intro t ht A
    have htQ : Q.eval t ≠ 0 := by
      intro h0
      exact ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr h0))
    have hlead_t : ∀ (k : ℕ) (hk : k ≤ n),
        (A.submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0 := by
      intro k hk
      have hfactor : leadPoly k hk ∣ Q :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)))
      have hne : (leadPoly k hk).eval t ≠ 0 := fun h0 => htQ (by
        rcases hfactor with ⟨R, hR⟩
        rw [hR, Polynomial.eval_mul, h0, zero_mul])
      have heval : (leadPoly k hk).eval t =
          (A.submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by
        dsimp only [leadPoly]
        let Mpoly : Matrix (Fin k) (Fin k) (Polynomial ℂ) := Matrix.of fun i j : Fin k =>
          Polynomial.C (g.1 (Fin.castLE hk i) (Fin.castLE hk j)) +
          if i = j then Polynomial.X else 0
        calc
          Polynomial.eval t Mpoly.det
              = ((Polynomial.evalRingHom t).mapMatrix Mpoly).det :=
                RingHom.map_det (Polynomial.evalRingHom t) Mpoly
          _ = (A.submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by
                congr 1; ext i j
                simp [RingHom.mapMatrix_apply, Mpoly, Polynomial.coe_evalRingHom,
                  apply_ite (Polynomial.eval t), A, Matrix.one_apply, Fin.ext_iff]
      rwa [← heval]
    have hAdet : A.det ≠ 0 := by
      simpa [Matrix.submatrix_id_id] using hlead_t n le_rfl
    refine ⟨hAdet, fun k hk => ?_⟩
    by_cases hkn : k = n
    · subst hkn
      have hdet_one : (A.updateRow lastRow ((A.det)⁻¹ • A lastRow)).det = 1 := by
        rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, inv_mul_cancel₀ hAdet]
      simp [Matrix.submatrix_id_id, hdet_one]
    · have hsub_eq : (A.updateRow lastRow ((A.det)⁻¹ • A lastRow)).submatrix
          (Fin.castLE hk) (Fin.castLE hk) = A.submatrix (Fin.castLE hk) (Fin.castLE hk) := by
        ext i j
        have hne_last : Fin.castLE hk i ≠ lastRow := fun h => by
          have := congrArg Fin.val h
          dsimp only [Fin.castLE, lastRow] at this
          omega
        simp [Matrix.updateRow_apply, hne_last]
      rw [hsub_eq]
      exact hlead_t k hk
  let G : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => g.1 + (t : ℂ) • 1
  have hG_cont : Continuous G := continuous_matrix fun i j => by dsimp [G]; fun_prop
  have hG0 : G 0 = g.1 := by simp [G]
  let Bfun : ℝ → Fin n → Fin n → ℂ := fun t i j =>
    ((G t).updateRow lastRow (((G t).det)⁻¹ • (G t) lastRow)) i j
  have hBm_contAt : ContinuousAt Bfun 0 := by
    rw [continuousAt_pi]
    intro i
    rw [continuousAt_pi]
    intro j
    by_cases hi : i = lastRow
    · subst hi
      have hdet_ne : (g.1).det ≠ 0 := by rw [g.2]; exact one_ne_zero
      have hinv : ContinuousAt (fun t : ℝ => ((G t).det)⁻¹) 0 :=
        ((Continuous.matrix_det hG_cont).continuousAt).inv₀ (by rw [hG0]; exact hdet_ne)
      have hAi : ContinuousAt (fun t : ℝ => G t lastRow j) 0 :=
        (hG_cont.matrix_elem lastRow j).continuousAt
      exact (hinv.mul hAi).congr (Eventually.of_forall fun t => by
        simp [Bfun, Matrix.updateRow_apply])
    · have hAi : ContinuousAt (fun t : ℝ => G t i j) 0 := (hG_cont.matrix_elem i j).continuousAt
      simpa [Bfun, Matrix.updateRow_apply, hi] using hAi
  have hBm_lim : Tendsto (fun t : ℝ => Matrix.of (Bfun t)) (𝓝 0) (𝓝 g.1) := by
    have h0 : Matrix.of (Bfun 0) = g.1 := by
      ext i j
      simp only [Matrix.of_apply, Bfun, hG0, Matrix.updateRow_apply]
      split_ifs with hi
      · rw [hi, show g.1.det = 1 from g.2, inv_one, one_smul]
      · rfl
    rw [← h0]
    exact hBm_contAt.tendsto
  let S_real : Finset ℝ :=
    (Q.roots.toFinset.preimage Complex.ofReal
      (fun x _ y _ h => Complex.ofReal_injective h)).erase 0
  have h0_not : (0 : ℝ) ∉ S_real := Finset.notMem_erase 0 _
  have hopen_nhds : ((S_real : Set ℝ)ᶜ) ∈ 𝓝 (0 : ℝ) :=
    (Finset.isClosed S_real).isOpen_compl.mem_nhds h0_not
  rcases Metric.mem_nhds_iff.mp hopen_nhds with ⟨r₀, hr₀_pos, hr₀_sub⟩
  let seq_t (m : ℕ) : ℝ := r₀ / (m + 2 : ℝ)
  have hseq_t_lim : Tendsto seq_t atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hseq_B_lim : Tendsto (fun m : ℕ => Matrix.of (Bfun (seq_t m))) atTop (𝓝 g.1) :=
    hBm_lim.comp hseq_t_lim
  refine mem_closure_of_tendsto hseq_B_lim (Eventually.of_forall fun m => ?_)
  have htm_pos : 0 < seq_t m := div_pos hr₀_pos (by positivity)
  have htm_lt : seq_t m < r₀ := div_lt_self hr₀_pos (by linarith)
  have htm_not_S : seq_t m ∉ S_real := by
    have hball : seq_t m ∈ Metric.ball (0 : ℝ) r₀ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (le_of_lt htm_pos)]
      exact htm_lt
    exact hr₀_sub hball
  have htm_not_root : (seq_t m : ℂ) ∉ Q.roots.toFinset := by
    intro hmem
    exact htm_not_S (Finset.mem_erase.mpr ⟨ne_of_gt htm_pos,
      Finset.mem_preimage.mpr hmem⟩)
  let A := g.1 + (seq_t m : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
  let B := A.updateRow lastRow ((A.det)⁻¹ • A lastRow)
  rcases hseq_lim (seq_t m : ℂ) htm_not_root with ⟨hAdet, hBmin⟩
  have hBdet : B.det = 1 := by
    rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, inv_mul_cancel₀ hAdet]
  rcases lduMat_surjective_of_leadingMinors_ne_zero B hBdet hBmin with ⟨z, hz_den, hz_eq⟩
  exact ⟨z, hz_den, hz_eq.symm⟩

/-! ### Polynomial Separation from `0 ∉ closure (SL · T)` -/

private noncomputable def lowerPoly {N : ℕ} (n : ℕ) (inj : Fin n × Fin n → Fin N) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin N) ℂ) :=
  fun i j => if j < i then MvPolynomial.X (inj (i, j)) else if i = j then 1 else 0

private noncomputable def upperPoly {N : ℕ} (n : ℕ) (inj : Fin n × Fin n → Fin N) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin N) ℂ) :=
  fun i j => if i < j then MvPolynomial.X (inj (i, j)) else if i = j then 1 else 0

private noncomputable def diagDenPoly {N : ℕ} (n : ℕ) (inj : Fin n × Fin n → Fin N) :
    MvPolynomial (Fin N) ℂ :=
  ∏ i : Fin n, if (i : ℕ) + 1 < n then MvPolynomial.X (inj (i, i)) else 1

private noncomputable def diagNumPoly {N : ℕ} (n : ℕ) (inj : Fin n × Fin n → Fin N) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin N) ℂ) :=
  Matrix.diagonal fun i =>
    if (i : ℕ) + 1 < n then
      MvPolynomial.X (inj (i, i)) * diagDenPoly n inj
    else 1

private theorem eval_diagDenPoly_ones {N : ℕ} (n : ℕ) (inj : Fin n × Fin n → Fin N) :
    MvPolynomial.eval (fun _ => (1 : ℂ)) (diagDenPoly n inj) = 1 := by
  simp only [diagDenPoly, map_prod,
    apply_ite (MvPolynomial.eval (fun _ : Fin N => (1 : ℂ))),
    MvPolynomial.eval_X, map_one]
  exact Finset.prod_eq_one fun i _ => by split_ifs <;> rfl

private theorem eval_lduPoly {N : ℕ} (n : ℕ) (inj : Fin n × Fin n → Fin N)
    (z : Fin N → ℂ) (zm : Fin n → Fin n → ℂ)
    (hzm : ∀ p, z (inj p) = zm p.1 p.2) (hz_ne : diagDenVal n zm ≠ 0) :
    MvPolynomial.eval z (diagDenPoly n inj) = diagDenVal n zm ∧
    ∀ i j : Fin n,
      MvPolynomial.eval z ((lowerPoly n inj * diagNumPoly n inj * upperPoly n inj) i j) =
        diagDenVal n zm * lduMat n zm i j := by
  have hden : MvPolynomial.eval z (diagDenPoly n inj) = diagDenVal n zm := by
    simp only [diagDenPoly, diagDenVal, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp [hzm]
  refine ⟨hden, fun i j => ?_⟩
  have hlow : ∀ r s, MvPolynomial.eval z (lowerPoly n inj r s) = lowerUnitMat n zm r s := by
    intro r s
    simp only [lowerPoly, lowerUnitMat]
    split_ifs <;> simp [hzm]
  have hup : ∀ r s, MvPolynomial.eval z (upperPoly n inj r s) = upperUnitMat n zm r s := by
    intro r s
    simp only [upperPoly, upperUnitMat]
    split_ifs <;> simp [hzm]
  have hdiag : ∀ r s, MvPolynomial.eval z (diagNumPoly n inj r s) =
      diagDenVal n zm * diagSLMat n zm r s := by
    intro r s
    simp only [diagNumPoly, diagSLMat, Matrix.diagonal_apply]
    split_ifs with hrs hlt
    · subst hrs
      rw [map_mul, MvPolynomial.eval_X, hzm, hden]
      ring
    · subst hrs
      rw [map_one, mul_inv_cancel₀ hz_ne]
    · simp
  simp only [Matrix.mul_apply, map_sum, map_mul, hlow, hup, hdiag, lduMat]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem exists_sl_poly_of_isSLSemistable3 {a b c : ℕ}
    {T : Tensor3 a b c} (hT : IsSLSemistable3 T) :
    ∃ P : MvPolynomial (Fin a × Fin b × Fin c) ℂ,
      evalPoly3 P 0 = 0 ∧ ∀ S ∈ slOrbit3 T, evalPoly3 P S = 1 := by
  let VIdx := (Fin a × Fin a) ⊕ (Fin b × Fin b) ⊕ (Fin c × Fin c)
  let eV : VIdx ≃ Fin (Fintype.card VIdx) := Fintype.equivFin VIdx
  let DIdx := Fin a × Fin b × Fin c
  let eD : DIdx ≃ Fin (Fintype.card DIdx) := Fintype.equivFin DIdx
  let R₀ := MvPolynomial (Fin (Fintype.card VIdx)) ℂ
  let inj1 : Fin a × Fin a → Fin (Fintype.card VIdx) := fun p => eV (Sum.inl p)
  let inj2 : Fin b × Fin b → Fin (Fintype.card VIdx) := fun p => eV (Sum.inr (Sum.inl p))
  let inj3 : Fin c × Fin c → Fin (Fintype.card VIdx) := fun p => eV (Sum.inr (Sum.inr p))
  let q : R₀ := diagDenPoly a inj1 * diagDenPoly b inj2 * diagDenPoly c inj3
  have hq_ne : q ≠ 0 := by
    intro h0
    have h1 : MvPolynomial.eval (fun _ => (1 : ℂ)) q = 0 := by rw [h0]; simp
    simp only [q, map_mul, eval_diagDenPoly_ones] at h1
    norm_num at h1
  let M₁Poly := lowerPoly a inj1 * diagNumPoly a inj1 * upperPoly a inj1
  let M₂Poly := lowerPoly b inj2 * diagNumPoly b inj2 * upperPoly b inj2
  let M₃Poly := lowerPoly c inj3 * diagNumPoly c inj3 * upperPoly c inj3
  let Φ : Fin (Fintype.card DIdx) → R₀ := fun idx =>
    let p := eD.symm idx
    ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c,
      M₁Poly p.1 i * M₂Poly p.2.1 j * M₃Poly p.2.2 k * MvPolynomial.C (T i j k)
  let mkZ (z₁ : Fin a → Fin a → ℂ) (z₂ : Fin b → Fin b → ℂ) (z₃ : Fin c → Fin c → ℂ) :
      Fin (Fintype.card VIdx) → ℂ := fun idx =>
    match eV.symm idx with
    | Sum.inl p => z₁ p.1 p.2
    | Sum.inr (Sum.inl p) => z₂ p.1 p.2
    | Sum.inr (Sum.inr p) => z₃ p.1 p.2
  let zExtract1 (z : Fin (Fintype.card VIdx) → ℂ) : Fin a → Fin a → ℂ :=
    fun i j => z (inj1 (i, j))
  let zExtract2 (z : Fin (Fintype.card VIdx) → ℂ) : Fin b → Fin b → ℂ :=
    fun i j => z (inj2 (i, j))
  let zExtract3 (z : Fin (Fintype.card VIdx) → ℂ) : Fin c → Fin c → ℂ :=
    fun i j => z (inj3 (i, j))
  let toTensor : (Fin (Fintype.card DIdx) → ℂ) → Tensor3 a b c :=
    fun x i j k => x (eD (i, j, k))
  let fromTensor : Tensor3 a b c → (Fin (Fintype.card DIdx) → ℂ) :=
    fun S idx => S (eD.symm idx).1 (eD.symm idx).2.1 (eD.symm idx).2.2
  have hcont_toTensor : Continuous toTensor := by
    unfold toTensor
    fun_prop
  have heval_rat : ∀ (z : Fin (Fintype.card VIdx) → ℂ) (hz : MvPolynomial.eval z q ≠ 0),
      diagDenVal a (zExtract1 z) ≠ 0 ∧ diagDenVal b (zExtract2 z) ≠ 0 ∧
        diagDenVal c (zExtract3 z) ≠ 0 ∧
      toTensor (fun idx => MvPolynomial.eval z (Φ idx) / MvPolynomial.eval z q) =
        map3 (lduMat a (zExtract1 z)) (lduMat b (zExtract2 z)) (lduMat c (zExtract3 z)) T := by
    intro z hz
    have hq_split : MvPolynomial.eval z q =
        diagDenVal a (zExtract1 z) * diagDenVal b (zExtract2 z) * diagDenVal c (zExtract3 z) := by
      simp only [q, map_mul, diagDenVal, diagDenPoly, map_prod]
      congr 1
      · congr 1
        · refine Finset.prod_congr rfl fun i _ => ?_; split_ifs <;> simp [zExtract1]
        · refine Finset.prod_congr rfl fun i _ => ?_; split_ifs <;> simp [zExtract2]
      · refine Finset.prod_congr rfl fun i _ => ?_; split_ifs <;> simp [zExtract3]
    rw [hq_split] at hz
    have ha_ne : diagDenVal a (zExtract1 z) ≠ 0 := fun h0 => hz (by simp [h0])
    have hb_ne : diagDenVal b (zExtract2 z) ≠ 0 := fun h0 => hz (by simp [h0])
    have hc_ne : diagDenVal c (zExtract3 z) ≠ 0 := fun h0 => hz (by simp [h0])
    refine ⟨ha_ne, hb_ne, hc_ne, ?_⟩
    have h1 := (eval_lduPoly a inj1 z (zExtract1 z) (fun _ => rfl) ha_ne).2
    have h2 := (eval_lduPoly b inj2 z (zExtract2 z) (fun _ => rfl) hb_ne).2
    have h3 := (eval_lduPoly c inj3 z (zExtract3 z) (fun _ => rfl) hc_ne).2
    ext i' j' k'
    simp only [toTensor, Φ, Equiv.symm_apply_apply, map_sum, map_mul, MvPolynomial.eval_C,
      map3_apply, hq_split]
    have hnum :
        (∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c,
          MvPolynomial.eval z (M₁Poly i' i) * MvPolynomial.eval z (M₂Poly j' j) *
            MvPolynomial.eval z (M₃Poly k' k) * T i j k) =
        (diagDenVal a (zExtract1 z) * diagDenVal b (zExtract2 z) * diagDenVal c (zExtract3 z)) *
          ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c,
            lduMat a (zExtract1 z) i' i * lduMat b (zExtract2 z) j' j *
              lduMat c (zExtract3 z) k' k * T i j k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h1 i' i, h2 j' j, h3 k' k]
      ring
    rw [hnum, mul_div_cancel_left₀ _ hz]
  let RatIm : Set (Fin (Fintype.card DIdx) → ℂ) :=
    {x | ∃ z : Fin (Fintype.card VIdx) → ℂ, MvPolynomial.eval z q ≠ 0 ∧
      x = fun idx => MvPolynomial.eval z (Φ idx) / MvPolynomial.eval z q}
  have hRatIm_sub : toTensor '' RatIm ⊆ slOrbit3 T := by
    rintro _ ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    rcases heval_rat z hz with ⟨ha_ne, hb_ne, hc_ne, heq⟩
    rw [heq]
    exact ⟨(⟨lduMat a (zExtract1 z), det_lduMat ha_ne⟩,
            ⟨lduMat b (zExtract2 z), det_lduMat hb_ne⟩,
            ⟨lduMat c (zExtract3 z), det_lduMat hc_ne⟩), rfl⟩
  have hSL_sub : slOrbit3 T ⊆ closure (toTensor '' RatIm) := by
    rintro _ ⟨g, rfl⟩
    let S₁ : Set (Matrix (Fin a) (Fin a) ℂ) :=
      {M | ∃ z₁, diagDenVal a z₁ ≠ 0 ∧ M = lduMat a z₁}
    let S₂ : Set (Matrix (Fin b) (Fin b) ℂ) :=
      {M | ∃ z₂, diagDenVal b z₂ ≠ 0 ∧ M = lduMat b z₂}
    let S₃ : Set (Matrix (Fin c) (Fin c) ℂ) :=
      {M | ∃ z₃, diagDenVal c z₃ ≠ 0 ∧ M = lduMat c z₃}
    have hg_mem : (g.1.1, g.2.1.1, g.2.2.1) ∈ closure (S₁ ×ˢ S₂ ×ˢ S₃) := by
      have h1 : g.1.1 ∈ closure S₁ := dense_lduMat_in_SL a g.1
      have h2 : g.2.1.1 ∈ closure S₂ := dense_lduMat_in_SL b g.2.1
      have h3 : g.2.2.1 ∈ closure S₃ := dense_lduMat_in_SL c g.2.2
      rw [closure_prod_eq, closure_prod_eq]
      exact ⟨h1, h2, h3⟩
    have hcont_m : Continuous (fun m : Matrix (Fin a) (Fin a) ℂ × Matrix (Fin b) (Fin b) ℂ ×
        Matrix (Fin c) (Fin c) ℂ => map3 m.1 m.2.1 m.2.2 T) :=
      continuous_map3_left T
    have himg := image_closure_subset_closure_image hcont_m ⟨_, hg_mem, rfl⟩
    refine closure_mono ?_ himg
    rintro _ ⟨⟨M₁, M₂, M₃⟩, ⟨⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, rfl⟩, ⟨z₃, hz₃, rfl⟩⟩, rfl⟩
    let z := mkZ z₁ z₂ z₃
    have hz1 : zExtract1 z = z₁ := by ext i j; simp [zExtract1, inj1, z, mkZ]
    have hz2 : zExtract2 z = z₂ := by ext i j; simp [zExtract2, inj2, z, mkZ]
    have hz3 : zExtract3 z = z₃ := by ext i j; simp [zExtract3, inj3, z, mkZ]
    have hqz : MvPolynomial.eval z q ≠ 0 := by
      have hq_split : MvPolynomial.eval z q =
          diagDenVal a z₁ * diagDenVal b z₂ * diagDenVal c z₃ := by
        simp only [q, map_mul, diagDenVal, diagDenPoly, map_prod]
        congr 1
        · congr 1
          · refine Finset.prod_congr rfl fun i _ => ?_; split_ifs <;> simp [inj1, z, mkZ]
          · refine Finset.prod_congr rfl fun i _ => ?_; split_ifs <;> simp [inj2, z, mkZ]
        · refine Finset.prod_congr rfl fun i _ => ?_; split_ifs <;> simp [inj3, z, mkZ]
      rw [hq_split]
      exact mul_ne_zero (mul_ne_zero hz₁ hz₂) hz₃
    rcases heval_rat z hqz with ⟨_, _, _, hten⟩
    rw [hz1, hz2, hz3] at hten
    exact ⟨_, ⟨z, hqz, rfl⟩, hten⟩
  have hzero_not_cl : (0 : Fin (Fintype.card DIdx) → ℂ) ∉ closure RatIm := by
    intro h0
    have himg := image_closure_subset_closure_image hcont_toTensor ⟨0, h0, rfl⟩
    have hzero_eq : toTensor 0 = 0 := rfl
    rw [hzero_eq] at himg
    exact hT ((closure_mono hRatIm_sub) himg)
  have hnot_vanish : ∃ P' : MvPolynomial (Fin (Fintype.card DIdx)) ℂ,
      (∀ z, MvPolynomial.eval z q ≠ 0 →
        MvPolynomial.eval (fun idx => MvPolynomial.eval z (Φ idx) / MvPolynomial.eval z q) P' = 0) ∧
      MvPolynomial.eval 0 P' ≠ 0 := by
    by_contra h
    push Not at h
    have hcl := mem_closure_of_mem_zeroLocus_ker_frac Φ (fun _ => 1) q hq_ne 0
      (by simpa using h)
    simp only [pow_one] at hcl
    exact hzero_not_cl hcl
  rcases hnot_vanish with ⟨P', hP'_vanish, hP'_0⟩
  let P_D : MvPolynomial (Fin (Fintype.card DIdx)) ℂ :=
    1 - MvPolynomial.C (MvPolynomial.eval 0 P')⁻¹ * P'
  let P : MvPolynomial DIdx ℂ := MvPolynomial.rename eD.symm P_D
  refine ⟨P, ?_, fun S hS => ?_⟩
  · have hren : evalPoly3 P 0 = MvPolynomial.eval 0 P_D := by
      simp [P, evalPoly3]
    rw [hren]
    simp only [P_D, map_sub, map_one, map_mul, MvPolynomial.eval_C]
    rw [inv_mul_cancel₀ hP'_0, sub_self]
  · have hP'_eq0 : MvPolynomial.eval (fromTensor S) P' = 0 := by
      have hS_cl : S ∈ closure (toTensor '' RatIm) := hSL_sub hS
      have hev_eq : MvPolynomial.eval (fromTensor S) P' =
          evalPoly3 (MvPolynomial.rename eD.symm P') S := by
        rw [evalPoly3, MvPolynomial.eval_rename]
        rfl
      have hcont : Continuous (fun R : Tensor3 a b c =>
          evalPoly3 (MvPolynomial.rename eD.symm P') R) :=
        continuous_evalPoly3 _
      have hvan_im : toTensor '' RatIm ⊆
          {R : Tensor3 a b c | evalPoly3 (MvPolynomial.rename eD.symm P') R = 0} := by
        rintro _ ⟨x, ⟨z, hz, rfl⟩, rfl⟩
        simp only [Set.mem_ofPred_eq, evalPoly3, MvPolynomial.eval_rename]
        have hcomp : (fun p : DIdx =>
            toTensor (fun idx => MvPolynomial.eval z (Φ idx) / MvPolynomial.eval z q)
              p.1 p.2.1 p.2.2) ∘ eD.symm =
            fun idx => MvPolynomial.eval z (Φ idx) / MvPolynomial.eval z q := by
          ext idx; simp [toTensor]
        rw [hcomp]
        exact hP'_vanish z hz
      have hcl_z : evalPoly3 (MvPolynomial.rename eD.symm P') S = 0 :=
        (closure_minimal hvan_im (isClosed_eq hcont continuous_const)) hS_cl
      exact hev_eq.trans hcl_z
    have hren : evalPoly3 P S = MvPolynomial.eval (fromTensor S) P_D := by
      dsimp only [P]
      rw [evalPoly3, MvPolynomial.eval_rename]
      rfl
    rw [hren]
    simp [P_D, hP'_eq0]


end Papers.arxiv_2503_22633
