module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Labriet, Lucia Morey, Luc Vinet,
   "Algebraic interpretation of discrete families of matrix valued orthogonal polynomials",
   arXiv:2510.25948 (v2), https://arxiv.org/abs/2510.25948. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Papers.arxiv_2510_25948.TridiagonalOperators

import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# General Matrix-Valued Orthogonal Polynomials and Gauge Covariance

Formalization of the MVOP construction, three-term recurrence, orthogonality, difference equation,
and diagonal gauge covariance in Section 3 (*Algebraic interpretation for MVOPs*, lines 398–494)
of Labriet–Morey–Vinet, *Algebraic interpretation of discrete families of matrix valued
orthogonal polynomials* (`arXiv:2510.25948v2`):

1. Matrix-valued polynomials `mvopPoly A B : ℕ → Polynomial (Matrix (Fin n) (Fin n) ℂ)`, three-term
   recurrence `mvopPoly_recurrence`, uniqueness `mvopPoly_unique`, and degree/leading-coefficient
   regularity `mvopPoly_natDegree_and_leadingCoeff`.
2. Spectral parameter `spectralTheta`, weight `mvopWeight`, transition formula
   `recurrence_eq_mvopPoly_eval`, Parseval identities (`matInner_parseval_fin`,
   `matInner_parseval_hilbertBasis`), finite and countable MVOP orthogonality
   (`mvopPoly_orthogonality_fin`, `mvopPoly_orthogonality_nat`), and the repaired difference
   equation (`mvopPoly_diff_eq_of_dual_tridiag`, `mvopPoly_diff_eq_fin`).
3. Diagonal gauge covariance (Remark, `lines 476–494`): `gauge_covariance_of_diagonal_change`,
   repaired weight orthogonality `gauge_orthogonality_repaired`, and the counterexample
   `exists_gauge_inv_weight_counterexample` refuting `W'(j) = P_0 W(j) P_0⁻¹`.
-/

@[expose] public section

namespace Papers.arxiv_2510_25948

open Matrix Polynomial
open scoped ComplexConjugate InnerProductSpace Matrix.Module

/-! ### 1. Matrix-Valued Polynomials, Recurrence, and Orthogonality -/

section GeneralMVOPSection

/-- Matrix-valued orthogonal polynomials `Π_k` built recursively over `Matrix (Fin n) (Fin n) ℂ`
from three-term recurrence coefficients `A, B : ℕ → Matrix (Fin n) (Fin n) ℂ`:
`A_{k+1}^ᴴ Π_{k+1}(X) + B_k Π_k(X) + A_k Π_{k-1}(X) = Π_k(X) X` with `Π_0 = 1`. -/
noncomputable def mvopPoly {n : ℕ} (A B : ℕ → Matrix (Fin n) (Fin n) ℂ) :
    ℕ → Polynomial (Matrix (Fin n) (Fin n) ℂ)
  | 0 => 1
  | 1 => C (Ring.inverse (A 1)ᴴ) * (X - C (B 0))
  | k + 2 => C (Ring.inverse (A (k + 2))ᴴ) *
      (mvopPoly A B (k + 1) * X - C (B (k + 1)) * mvopPoly A B (k + 1) -
        C (A (k + 1)) * mvopPoly A B k)

@[simp]
theorem mvopPoly_zero {n : ℕ} (A B : ℕ → Matrix (Fin n) (Fin n) ℂ) :
    mvopPoly A B 0 = 1 :=
  rfl

/-- Degree-one step of the matrix-polynomial recurrence for `mvopPoly A B`. -/
theorem mvopPoly_one {n : ℕ} (A B : ℕ → Matrix (Fin n) (Fin n) ℂ) :
    mvopPoly A B 1 = C (Ring.inverse (A 1)ᴴ) * (X - C (B 0)) := rfl

/-- Recursive step of `mvopPoly A B` for degree `k + 2`. -/
theorem mvopPoly_succ_succ {n : ℕ} (A B : ℕ → Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    mvopPoly A B (k + 2) = C (Ring.inverse (A (k + 2))ᴴ) *
      (mvopPoly A B (k + 1) * X - C (B (k + 1)) * mvopPoly A B (k + 1) -
        C (A (k + 1)) * mvopPoly A B k) := rfl

private lemma isUnit_conjTranspose {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : IsUnit M) :
    IsUnit Mᴴ := by
  rcases hM with ⟨u, hu⟩
  refine ⟨⟨(u : Matrix (Fin n) (Fin n) ℂ)ᴴ,
      ((u⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)ᴴ, ?_, ?_⟩, ?_⟩
  · rw [← conjTranspose_mul, Units.inv_mul, conjTranspose_one]
  · rw [← conjTranspose_mul, Units.mul_inv, conjTranspose_one]
  · simp [hu]

/-- Three-term recurrence in `Polynomial (Matrix (Fin n) (Fin n) ℂ)` for `mvopPoly A B`. -/
theorem mvopPoly_recurrence {n : ℕ} (A B : ℕ → Matrix (Fin n) (Fin n) ℂ) (k : ℕ)
    (hA : IsUnit (A (k + 1))) :
    C (A (k + 1))ᴴ * mvopPoly A B (k + 1) + C (B k) * mvopPoly A B k +
      (if 0 < k then C (A k) * mvopPoly A B (k - 1) else 0) = mvopPoly A B k * X := by
  have hAh : IsUnit (A (k + 1))ᴴ := isUnit_conjTranspose hA
  cases k with
  | zero =>
    rw [mvopPoly_one, mvopPoly_zero]
    simp only [lt_self_iff_false, ↓reduceIte, add_zero, ← mul_assoc, ← C_mul,
      Ring.mul_inverse_cancel _ hAh, C_1, one_mul, mul_one]
    abel
  | succ m =>
    rw [mvopPoly_succ_succ]
    simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, ← mul_assoc, ← C_mul,
      Ring.mul_inverse_cancel _ hAh, C_1, one_mul]
    abel

/-- Polynomial uniqueness (`lines 451–456`): any sequence `Q : ℕ → (M_n(ℂ))[X]` with `Q 0 = 1`
satisfying the same three-term recurrence agrees identically with `mvopPoly A B` as polynomials
whenever `A 1, …, A K` are invertible. -/
theorem mvopPoly_unique {n : ℕ} (A B : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (Q : ℕ → Polynomial (Matrix (Fin n) (Fin n) ℂ)) (K : ℕ)
    (hA : ∀ m, 1 ≤ m → m ≤ K → IsUnit (A m)) (hQ0 : Q 0 = 1)
    (hrec : ∀ k, k < K →
      C (A (k + 1))ᴴ * Q (k + 1) + C (B k) * Q k +
        (if 0 < k then C (A k) * Q (k - 1) else 0) = Q k * X) :
    ∀ k ≤ K, Q k = mvopPoly A B k := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact hQ0
    | succ m =>
      have hAh : IsUnit (A (m + 1))ᴴ := isUnit_conjTranspose (hA (m + 1) (by omega) hk)
      have hrecQ := hrec m (by omega)
      have hrecP := mvopPoly_recurrence A B m (hA (m + 1) (by omega) hk)
      have ihm : Q m = mvopPoly A B m := ih m (Nat.lt_succ_self m) (by omega)
      have heq_mul : C (A (m + 1))ᴴ * Q (m + 1) = C (A (m + 1))ᴴ * mvopPoly A B (m + 1) := by
        cases m with
        | zero =>
          simp only [lt_self_iff_false, ↓reduceIte, add_zero] at hrecQ hrecP
          rw [ihm] at hrecQ
          exact add_right_cancel (hrecQ.trans hrecP.symm)
        | succ r =>
          have ihr : Q r = mvopPoly A B r := ih r (by omega) (by omega)
          simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel] at hrecQ hrecP
          rw [ihm, ihr] at hrecQ
          exact add_right_cancel (add_right_cancel (hrecQ.trans hrecP.symm))
      have hL := congrArg (C (Ring.inverse (A (m + 1))ᴴ) * ·) heq_mul
      simpa [← mul_assoc, ← C_mul, Ring.inverse_mul_cancel _ hAh] using hL

/-- Exact degree and invertibility of leading coefficients of `mvopPoly A B k` (`lines 451–456`). -/
theorem mvopPoly_natDegree_and_leadingCoeff {n : ℕ} [NeZero n]
    (A B : ℕ → Matrix (Fin n) (Fin n) ℂ) (k : ℕ) (hA : ∀ m, 1 ≤ m → m ≤ k → IsUnit (A m)) :
    (mvopPoly A B k).natDegree = k ∧ IsUnit (mvopPoly A B k).leadingCoeff := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      rw [mvopPoly_zero]
      exact ⟨natDegree_one, by simp⟩
    | succ m =>
      obtain ⟨ihd, ihl⟩ := ih m (Nat.lt_succ_self m) fun r hr1 hr2 ↦ hA r hr1 (by omega)
      have hAh : IsUnit (A (m + 1))ᴴ := isUnit_conjTranspose (hA (m + 1) (by omega) (le_refl _))
      have hinv : IsUnit (Ring.inverse (A (m + 1))ᴴ) := IsUnit.ringInverse hAh
      have hpm0 : mvopPoly A B m ≠ 0 := fun h ↦ by
        rw [h, leadingCoeff_zero] at ihl; exact not_isUnit_zero ihl
      have hlc_ne : (mvopPoly A B m).leadingCoeff *
          (X : Polynomial (Matrix (Fin n) (Fin n) ℂ)).leadingCoeff ≠ 0 := by
        rw [leadingCoeff_X, mul_one]; exact ihl.ne_zero
      have hdegPX : (mvopPoly A B m * X).natDegree = m + 1 := by
        rw [natDegree_mul' hlc_ne, ihd, natDegree_X]
      have hlcPX : (mvopPoly A B m * X).leadingCoeff = (mvopPoly A B m).leadingCoeff := by
        rw [leadingCoeff_mul' hlc_ne, leadingCoeff_X, mul_one]
      have hPX0 : mvopPoly A B m * X ≠ 0 := fun h ↦ by
        have := congrArg leadingCoeff h; rw [hlcPX, leadingCoeff_zero] at this
        exact ihl.ne_zero this
      have hdegB : (C (B m) * mvopPoly A B m).degree < (mvopPoly A B m * X).degree := by
        rw [degree_eq_natDegree hPX0, hdegPX]
        calc (C (B m) * mvopPoly A B m).degree ≤ (C (B m)).degree + (mvopPoly A B m).degree :=
            degree_mul_le _ _
          _ ≤ 0 + (m : WithBot ℕ) := add_le_add degree_C_le
              (by rw [degree_eq_natDegree hpm0, ihd])
          _ < ((m + 1 : ℕ) : WithBot ℕ) := by
            rw [zero_add]; exact Nat.cast_lt.mpr (Nat.lt_succ_self m)
      have hdegA : (if 0 < m then C (A m) * mvopPoly A B (m - 1) else 0).degree <
          (mvopPoly A B m * X).degree := by
        rw [degree_eq_natDegree hPX0, hdegPX]
        split_ifs with hm
        · obtain ⟨ihd', _⟩ := ih (m - 1) (by omega) fun r hr1 hr2 ↦ hA r hr1 (by omega)
          calc (C (A m) * mvopPoly A B (m - 1)).degree
              ≤ (C (A m)).degree + (mvopPoly A B (m - 1)).degree := degree_mul_le _ _
            _ ≤ 0 + ((mvopPoly A B (m - 1)).natDegree : WithBot ℕ) :=
                add_le_add degree_C_le degree_le_natDegree
            _ = ((m - 1 : ℕ) : WithBot ℕ) := by rw [zero_add, ihd']
            _ < ((m + 1 : ℕ) : WithBot ℕ) := Nat.cast_lt.mpr (by omega)
        · rw [degree_zero]; exact WithBot.bot_lt_coe _
      have hpoly : mvopPoly A B (m + 1) = C (Ring.inverse (A (m + 1))ᴴ) *
          (mvopPoly A B m * X - (C (B m) * mvopPoly A B m +
            if 0 < m then C (A m) * mvopPoly A B (m - 1) else 0)) := by
        cases m with
        | zero => simp [mvopPoly_one, mvopPoly_zero, mul_sub]
        | succ r =>
          simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
          change mvopPoly A B (r + 2) = C (Ring.inverse (A (r + 2))ᴴ) *
            (mvopPoly A B (r + 1) * X -
              (C (B (r + 1)) * mvopPoly A B (r + 1) + C (A (r + 1)) * mvopPoly A B r))
          rw [mvopPoly_succ_succ, sub_sub]
      have hdeg_tail : (C (B m) * mvopPoly A B m +
          if 0 < m then C (A m) * mvopPoly A B (m - 1) else 0).degree <
          (mvopPoly A B m * X).degree :=
        lt_of_le_of_lt (degree_add_le _ _) (max_lt hdegB hdegA)
      have hdeg_sub : (mvopPoly A B m * X - (C (B m) * mvopPoly A B m +
          if 0 < m then C (A m) * mvopPoly A B (m - 1) else 0)).natDegree = m + 1 := by
        rw [natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hdeg_tail), hdegPX]
      have hlc_sub : (mvopPoly A B m * X - (C (B m) * mvopPoly A B m +
          if 0 < m then C (A m) * mvopPoly A B (m - 1) else 0)).leadingCoeff =
          (mvopPoly A B m).leadingCoeff := by
        rw [leadingCoeff_sub_of_degree_lt hdeg_tail, hlcPX]
      have hne0 : (C (Ring.inverse (A (m + 1))ᴴ)).leadingCoeff *
          (mvopPoly A B m * X - (C (B m) * mvopPoly A B m +
            if 0 < m then C (A m) * mvopPoly A B (m - 1) else 0)).leadingCoeff ≠ 0 := by
        simpa [hlc_sub, leadingCoeff_C] using (hinv.mul ihl).ne_zero
      rw [hpoly]
      exact ⟨by rw [natDegree_mul' hne0, natDegree_C, zero_add, hdeg_sub],
        by rw [leadingCoeff_mul' hne0, leadingCoeff_C, hlc_sub]; exact hinv.mul ihl⟩

/-- Matrix eigenvalues of a self-adjoint operator on an orthonormal $M_n(\mathbb{C})$-family
are Hermitian: `α j = (α j)^ᴴ`. -/
theorem eigenvalue_isHermitian_of_isMatSelfAdjoint {n : ℕ} {M ι : Type*} [AddCommGroup M]
    [Module (Matrix (Fin n) (Fin n) ℂ) M] [MatrixInner n M] [IsHermitianMatrixModule n M]
    {P : M →ₗ[Matrix (Fin n) (Fin n) ℂ] M} (hP : IsMatSelfAdjoint (n := n) P)
    {φ : ι → M} (hφ : IsMatOrthonormal (n := n) φ) {α : ι → Matrix (Fin n) (Fin n) ℂ}
    (heig : ∀ j, P (φ j) = α j • φ j) (j : ι) :
    α j = (α j)ᴴ := by
  have h := hP (φ j) (φ j)
  rw [heig j, smul_matInner, matInner_smul_right, hφ.2 j] at h
  simpa using h

/-- Spectral parameter `θ_j = (e_0, φ_j) α_j^ᴴ (e_0, φ_j)⁻¹` (`line 403`). -/
noncomputable def spectralTheta {n : ℕ} {M : Type*} [MatrixInner n M]
    (e0 φj : M) (αj : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  matInner (n := n) e0 φj * αjᴴ * Ring.inverse (matInner (n := n) e0 φj)

/-- Equational definition of `spectralTheta`. -/
theorem spectralTheta_def {n : ℕ} {M : Type*} [MatrixInner n M]
    (e0 φj : M) (αj : Matrix (Fin n) (Fin n) ℂ) :
    spectralTheta e0 φj αj =
      matInner (n := n) e0 φj * αjᴴ * Ring.inverse (matInner (n := n) e0 φj) := rfl

/-- Matrix orthogonality weight `W(j) = (e_0, φ_j) (e_0, φ_j)^ᴴ` (`line 460`). -/
noncomputable def mvopWeight {n : ℕ} {M : Type*} [MatrixInner n M] (e0 φj : M) :
    Matrix (Fin n) (Fin n) ℂ :=
  matInner (n := n) e0 φj * (matInner (n := n) e0 φj)ᴴ

/-- Equational definition of `mvopWeight`. -/
theorem mvopWeight_def {n : ℕ} {M : Type*} [MatrixInner n M] (e0 φj : M) :
    mvopWeight e0 φj = matInner (n := n) e0 φj * (matInner (n := n) e0 φj)ᴴ := rfl

/-- Transition relation `\eqref{eq:transition-coef-general}` for any matrix sequence `M` solving
`A_{k+1}^ᴴ M(k+1) + B_k M(k) + A_k M(k-1) = M(k) α^ᴴ` with invertible `M(0)` and `A_k`. -/
theorem recurrence_eq_mvopPoly_eval {n : ℕ} (A B : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (M : ℕ → Matrix (Fin n) (Fin n) ℂ) (α : Matrix (Fin n) (Fin n) ℂ) (K : ℕ)
    (hA : ∀ m, 1 ≤ m → m ≤ K → IsUnit (A m)) (hM0 : IsUnit (M 0))
    (hrec : ∀ k, k < K →
      (A (k + 1))ᴴ * M (k + 1) + B k * M k + (if 0 < k then A k * M (k - 1) else 0) =
        M k * αᴴ) :
    let θ := M 0 * αᴴ * Ring.inverse (M 0)
    ∀ k ≤ K, M k = (mvopPoly A B k).eval θ * M 0 := by
  intro θ k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hm : m < K := by omega
      have ih_m := ih m (Nat.lt_succ_self m) (by omega)
      have hAm1 : IsUnit (A (m + 1))ᴴ := isUnit_conjTranspose (hA (m + 1) (by omega) hk)
      have hPoly := congrArg (eval θ) (mvopPoly_recurrence A B m (hA (m + 1) (by omega) hk))
      simp only [eval_add, eval_C_mul, eval_mul_X] at hPoly
      have hif : (if 0 < m then C (A m) * mvopPoly A B (m - 1) else 0).eval θ =
          if 0 < m then A m * (mvopPoly A B (m - 1)).eval θ else 0 := by
        split_ifs <;> simp
      have hR := hrec m hm
      have hRHS : M m * αᴴ = (mvopPoly A B m).eval θ * θ * M 0 := by
        calc M m * αᴴ = (mvopPoly A B m).eval θ * (M 0 * αᴴ) := by rw [ih_m, mul_assoc]
          _ = (mvopPoly A B m).eval θ * (M 0 * αᴴ * (Ring.inverse (M 0) * M 0)) := by
              rw [Ring.inverse_mul_cancel _ hM0, mul_one]
          _ = (mvopPoly A B m).eval θ * θ * M 0 := by simp only [θ, mul_assoc]
      have hTail : (if 0 < m then A m * M (m - 1) else 0) =
          (if 0 < m then A m * (mvopPoly A B (m - 1)).eval θ else 0) * M 0 := by
        split_ifs with hm0
        · rw [ih (m - 1) (by omega) (by omega), mul_assoc]
        · simp
      have hmul : (A (m + 1))ᴴ * M (m + 1) =
          (A (m + 1))ᴴ * ((mvopPoly A B (m + 1)).eval θ * M 0) := by
        calc (A (m + 1))ᴴ * M (m + 1)
            = M m * αᴴ - B m * M m - (if 0 < m then A m * M (m - 1) else 0) := by
                rw [← hR]; abel
          _ = ((mvopPoly A B m).eval θ * θ - B m * (mvopPoly A B m).eval θ -
                (if 0 < m then A m * (mvopPoly A B (m - 1)).eval θ else 0)) * M 0 := by
                rw [hRHS, ih_m, hTail]; noncomm_ring
          _ = ((A (m + 1))ᴴ * (mvopPoly A B (m + 1)).eval θ) * M 0 := by
                have hP' : (mvopPoly A B m).eval θ * θ - B m * (mvopPoly A B m).eval θ -
                    (if 0 < m then A m * (mvopPoly A B (m - 1)).eval θ else 0) =
                    (A (m + 1))ᴴ * (mvopPoly A B (m + 1)).eval θ := by
                  rw [← hif, ← hPoly]; abel
                rw [hP']
          _ = (A (m + 1))ᴴ * ((mvopPoly A B (m + 1)).eval θ * M 0) := mul_assoc _ _ _
      have hinv := congrArg (Ring.inverse (A (m + 1))ᴴ * ·) hmul
      simpa [← mul_assoc, Ring.inverse_mul_cancel _ hAm1] using hinv

/-- Tridiagonal self-adjoint operator + eigenbasis produces the recurrence relation required by
`recurrence_eq_mvopPoly_eval`. -/
theorem matInner_tridiagonalNat_recurrence {n : ℕ} {M : Type*} [AddCommGroup M]
    [Module (Matrix (Fin n) (Fin n) ℂ) M] [MatrixInner n M] [IsHermitianMatrixModule n M]
    {P : M →ₗ[Matrix (Fin n) (Fin n) ℂ] M} (hP : IsMatSelfAdjoint (n := n) P)
    {e : ℕ → M} {A B : ℕ → Matrix (Fin n) (Fin n) ℂ} (htrid : IsMatTridiagonalNat P e A B)
    {φj : M} {αj : Matrix (Fin n) (Fin n) ℂ} (heig : P φj = αj • φj) (k : ℕ) :
    (A (k + 1))ᴴ * matInner (n := n) (e (k + 1)) φj + B k * matInner (n := n) (e k) φj +
      (if 0 < k then A k * matInner (n := n) (e (k - 1)) φj else 0) =
      matInner (n := n) (e k) φj * αjᴴ := by
  have h1 := hP (e k) φj
  rw [htrid k, heig, add_matInner, add_matInner, smul_matInner, smul_matInner,
    matInner_smul_right] at h1
  have hif : matInner (n := n) (if 0 < k then A k • e (k - 1) else 0) φj =
      if 0 < k then A k * matInner (n := n) (e (k - 1)) φj else 0 := by
    split_ifs <;> simp
  rwa [hif] at h1

/-- Finite-rank transition relation `(e k, φ j) = (mvopPoly A B k).eval (θ j) * (e 0, φ j)`. -/
theorem matInner_eq_mvopPoly_eval_fin {n N : ℕ} {M : Type*} [AddCommGroup M]
    [Module (Matrix (Fin n) (Fin n) ℂ) M] [MatrixInner n M] [IsHermitianMatrixModule n M]
    {P : M →ₗ[Matrix (Fin n) (Fin n) ℂ] M} (hP : IsMatSelfAdjoint (n := n) P)
    {e : Fin (N + 1) → M} {A B : Fin (N + 1) → Matrix (Fin n) (Fin n) ℂ}
    (htrid : IsMatTridiagonalFin P e A B) (hA : ∀ k : Fin (N + 1), 1 ≤ k.1 → IsUnit (A k))
    {φj : M} {αj : Matrix (Fin n) (Fin n) ℂ} (heig : P φj = αj • φj)
    (h0 : IsUnit (matInner (n := n) (e 0) φj)) :
    let ANat : ℕ → Matrix (Fin n) (Fin n) ℂ :=
      fun k ↦ if hk : k ≤ N then A ⟨k, by omega⟩ else 1
    let BNat : ℕ → Matrix (Fin n) (Fin n) ℂ :=
      fun k ↦ if hk : k ≤ N then B ⟨k, by omega⟩ else 0
    ∀ k : Fin (N + 1),
      matInner (n := n) (e k) φj =
        (mvopPoly ANat BNat k.1).eval (spectralTheta (e 0) φj αj) *
          matInner (n := n) (e 0) φj := by
  intro ANat BNat k
  let MNat : ℕ → Matrix (Fin n) (Fin n) ℂ :=
    fun r ↦ if hr : r ≤ N then matInner (n := n) (e ⟨r, by omega⟩) φj else 0
  have hrec := recurrence_eq_mvopPoly_eval ANat BNat MNat αj N
    (fun m hm1 hmN ↦ by simp only [ANat, hmN, ↓reduceDIte]; exact hA ⟨m, by omega⟩ hm1)
    (by simpa [MNat] using h0)
    (fun r hr ↦ by
      have hrN : r ≤ N := by omega
      have hr1N : r + 1 ≤ N := by omega
      have hadj := hP (e ⟨r, by omega⟩) φj
      rw [htrid ⟨r, by omega⟩, heig, add_matInner, add_matInner, smul_matInner,
        matInner_smul_right] at hadj
      have hr1Fin : (⟨r, by omega⟩ : Fin (N + 1)).1 + 1 ≤ N := hr1N
      simp only [hr1Fin, ↓reduceDIte] at hadj
      have h2 : matInner (n := n) (if hr0 : 0 < r then
          A ⟨r, by omega⟩ • e ⟨r - 1, by omega⟩ else 0) φj =
          if 0 < r then ANat r * MNat (r - 1) else 0 := by
        split_ifs with hr0
        · simp [ANat, MNat, hrN, show r - 1 ≤ N by omega]
        · simp
      rw [h2] at hadj
      simp only [ANat, BNat, MNat, hrN, hr1N, ↓reduceDIte, smul_matInner] at hadj ⊢
      exact hadj)
  have hkN : k.1 ≤ N := Nat.lt_succ_iff.mp k.2
  simpa [MNat, hkN, spectralTheta] using hrec k.1 hkN

/-- Parseval expansion of `e k` in an orthonormal basis `φ` (`line 471`). -/
theorem matInner_parseval_fin {n r : ℕ} {M : Type*} [AddCommGroup M]
    [Module (Matrix (Fin n) (Fin n) ℂ) M] [MatrixInner n M] [IsHermitianMatrixModule n M]
    (e φ : Module.Basis (Fin r) (Matrix (Fin n) (Fin n) ℂ) M)
    (he : IsMatOrthonormal (n := n) e) (hφ : IsMatOrthonormal (n := n) φ) (k l : Fin r) :
    (∑ j : Fin r, matInner (n := n) (e k) (φ j) * (matInner (n := n) (e l) (φ j))ᴴ) =
      if k = l then 1 else 0 := by
  have hrepr : ∀ m : M, m = ∑ j : Fin r, matInner (n := n) m (φ j) • φ j := by
    intro m
    have hm := φ.linearCombination_repr m
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hm
    have hc : ∀ j : Fin r, φ.repr m j = matInner (n := n) m (φ j) := by
      intro j
      have hinner : matInner (n := n) (∑ i : Fin r, φ.repr m i • φ i) (φ j) = φ.repr m j := by
        rw [matInner_sum_left, Finset.sum_eq_single j]
        · rw [smul_matInner, hφ.2 j, mul_one]
        · intro i _ hij; rw [smul_matInner, hφ.1 hij, mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [← hinner, hm]
    conv_lhs => rw [← hm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hc j]
  have he' := (isMatOrthonormal_iff (n := n) e).mp he
  calc
    (∑ j : Fin r, matInner (n := n) (e k) (φ j) * (matInner (n := n) (e l) (φ j))ᴴ)
        = matInner (n := n) (e k) (∑ j : Fin r, matInner (n := n) (e l) (φ j) • φ j) := by
          rw [matInner_sum_right]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [matInner_smul_right]
    _ = matInner (n := n) (e k) (e l) := by rw [← hrepr (e l)]
    _ = if k = l then 1 else 0 := he' k l

/-- Finite-rank orthogonality relation (`\eqref{eq:orth-krawtchouk-nxn}` abstract form, `line 458`):
`∑ j, Π_k(θ_j) W(j) Π_l(θ_j)^ᴴ = δ_{k, l} I_n`. -/
theorem mvopPoly_orthogonality_fin {n N : ℕ} {M : Type*} [AddCommGroup M]
    [Module (Matrix (Fin n) (Fin n) ℂ) M] [MatrixInner n M] [IsHermitianMatrixModule n M]
    (e φ : Module.Basis (Fin (N + 1)) (Matrix (Fin n) (Fin n) ℂ) M)
    (he : IsMatOrthonormal (n := n) e) (hφ : IsMatOrthonormal (n := n) φ)
    {P : M →ₗ[Matrix (Fin n) (Fin n) ℂ] M} (hP : IsMatSelfAdjoint (n := n) P)
    {A B : Fin (N + 1) → Matrix (Fin n) (Fin n) ℂ} (htrid : IsMatTridiagonalFin P e A B)
    (hA : ∀ k : Fin (N + 1), 1 ≤ k.1 → IsUnit (A k))
    {α : Fin (N + 1) → Matrix (Fin n) (Fin n) ℂ} (heig : ∀ j, P (φ j) = α j • φ j)
    (h0 : ∀ j, IsUnit (matInner (n := n) (e 0) (φ j))) (k l : Fin (N + 1)) :
    let ANat : ℕ → Matrix (Fin n) (Fin n) ℂ :=
      fun m ↦ if hm : m ≤ N then A ⟨m, by omega⟩ else 1
    let BNat : ℕ → Matrix (Fin n) (Fin n) ℂ :=
      fun m ↦ if hm : m ≤ N then B ⟨m, by omega⟩ else 0
    (∑ j : Fin (N + 1), (mvopPoly ANat BNat k.1).eval (spectralTheta (e 0) (φ j) (α j)) *
        mvopWeight (n := n) (e 0) (φ j) *
        ((mvopPoly ANat BNat l.1).eval (spectralTheta (e 0) (φ j) (α j)))ᴴ) =
      if k = l then 1 else 0 := by
  intro ANat BNat
  have htr := fun (m j : Fin (N + 1)) ↦
    matInner_eq_mvopPoly_eval_fin hP htrid hA (heig j) (h0 j) m
  have hparseval := matInner_parseval_fin e φ he hφ k l
  rw [← hparseval]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [htr k j, htr l j, conjTranspose_mul, mvopWeight]
  noncomm_ring

/-- Countable Hilbert-space Parseval orthogonality on `Fin n → V` from `HilbertBasis ℕ ℂ V`
(`line 471` infinite-rank analogue used in Section 6). -/
theorem matInner_parseval_hilbertBasis {n : ℕ} [NeZero n] {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (e φ : HilbertBasis ℕ ℂ V) (k l : ℕ) :
    let eMod : ℕ → Fin n → V := fun m i ↦ e (n * m + i.1)
    let φMod : ℕ → Fin n → V := fun j i ↦ φ (n * j + i.1)
    HasSum (fun j : ℕ ↦
        matInner (n := n) (eMod k) (φMod j) * (matInner (n := n) (eMod l) (φMod j))ᴴ)
      (if k = l then 1 else 0) := by
  intro eMod φMod
  refine Pi.hasSum.mpr fun r ↦ Pi.hasSum.mpr fun c ↦ ?_
  have hpi : HasSum (fun p : ℕ × Fin n ↦
        ⟪eMod l c, φMod p.1 p.2⟫_ℂ * ⟪φMod p.1 p.2, eMod k r⟫_ℂ)
      ⟪eMod l c, eMod k r⟫_ℂ :=
    (natBlockEquiv n).hasSum_iff.mpr (φ.hasSum_inner_mul_inner (eMod l c) (eMod k r))
  have hblock : HasSum (fun j : ℕ ↦ ∑ s : Fin n,
        ⟪eMod l c, φMod j s⟫_ℂ * ⟪φMod j s, eMod k r⟫_ℂ) ⟪eMod l c, eMod k r⟫_ℂ :=
    hpi.prod_fiberwise fun _ ↦ hasSum_fintype _
  have heq_term : ∀ j : ℕ,
      (matInner (n := n) (eMod k) (φMod j) * (matInner (n := n) (eMod l) (φMod j))ᴴ) r c =
        ∑ s : Fin n, ⟪eMod l c, φMod j s⟫_ℂ * ⟪φMod j s, eMod k r⟫_ℂ := by
    intro j
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [matInner_fun_apply, conjTranspose_apply, matInner_fun_apply,
      RCLike.star_def, inner_conj_symm, mul_comm]
  have htarget :
      ⟪eMod l c, eMod k r⟫_ℂ = ((if k = l then (1 : Matrix (Fin n) (Fin n) ℂ) else 0) r c) := by
    have horth := orthonormal_iff_ite.mp e.orthonormal (n * l + c.1) (n * k + r.1)
    by_cases hkl : k = l
    · subst hkl
      by_cases hrc : r = c
      · subst hrc; simpa [eMod] using horth
      · have hne' : c.1 ≠ r.1 := Fin.val_ne_of_ne (Ne.symm hrc)
        simpa [eMod, hne', hrc] using horth
    · have hne : n * l + c.1 ≠ n * k + r.1 := by
        intro h
        apply hkl
        have := congrArg (natBlockEquiv n).symm h
        have ha : natBlockEquiv n (l, c) = n * l + c.1 := rfl
        have hb : natBlockEquiv n (k, r) = n * k + r.1 := rfl
        rw [← ha, ← hb, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
        exact (Prod.mk.inj this).1.symm
      simpa [eMod, hkl, hne] using horth
  simpa only [heq_term, htarget] using hblock

/-- Countable MVOP orthogonality relation `HasSum (fun j ↦ Π_k(θ_j) W(j) Π_l(θ_j)^ᴴ) (δ_{k,l} I_n)`
derived from Hilbert-basis Parseval identity and the transition formula. -/
theorem mvopPoly_orthogonality_nat {n : ℕ} [NeZero n] {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (e φ : HilbertBasis ℕ ℂ V) {A B : ℕ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ m, 1 ≤ m → IsUnit (A m)) {α : ℕ → Matrix (Fin n) (Fin n) ℂ}
    (h0 : ∀ j : ℕ, IsUnit (matInner (n := n)
      (fun i : Fin n ↦ e (n * 0 + i.1)) (fun i : Fin n ↦ φ (n * j + i.1))))
    (hrec : ∀ j k : ℕ,
      (A (k + 1))ᴴ * matInner (n := n)
          (fun i : Fin n ↦ e (n * (k + 1) + i.1)) (fun i : Fin n ↦ φ (n * j + i.1)) +
        B k * matInner (n := n)
          (fun i : Fin n ↦ e (n * k + i.1)) (fun i : Fin n ↦ φ (n * j + i.1)) +
        (if 0 < k then A k * matInner (n := n)
          (fun i : Fin n ↦ e (n * (k - 1) + i.1)) (fun i : Fin n ↦ φ (n * j + i.1)) else 0) =
        matInner (n := n)
          (fun i : Fin n ↦ e (n * k + i.1)) (fun i : Fin n ↦ φ (n * j + i.1)) * (α j)ᴴ)
    (k l : ℕ) :
    let eMod : ℕ → Fin n → V := fun m i ↦ e (n * m + i.1)
    let φMod : ℕ → Fin n → V := fun j i ↦ φ (n * j + i.1)
    HasSum (fun j : ℕ ↦ (mvopPoly A B k).eval (spectralTheta (eMod 0) (φMod j) (α j)) *
        mvopWeight (n := n) (eMod 0) (φMod j) *
        ((mvopPoly A B l).eval (spectralTheta (eMod 0) (φMod j) (α j)))ᴴ)
      (if k = l then 1 else 0) := by
  intro eMod φMod
  have htr : ∀ j m : ℕ, matInner (n := n) (eMod m) (φMod j) =
      (mvopPoly A B m).eval (spectralTheta (eMod 0) (φMod j) (α j)) *
        matInner (n := n) (eMod 0) (φMod j) := by
    intro j m
    exact recurrence_eq_mvopPoly_eval A B (fun r ↦ matInner (n := n) (eMod r) (φMod j))
      (α j) m (fun r hr1 _ ↦ hA r hr1) (h0 j) (fun r _ ↦ hrec j r) m (le_refl m)
  have hp := matInner_parseval_hilbertBasis (n := n) e φ k l
  refine hp.congr_fun fun j ↦ ?_
  rw [htr j k, htr j l, conjTranspose_mul, mvopWeight]
  noncomm_ring

/-- Repaired general difference equation (`lines 744–746`, `849–851`, `994–996`, `1083–1085`):
given `Λ_k M(k, j) = M(k, j+1) C_{j+1} + M(k, j) D_j + M(k, j-1) C_j^ᴴ` and
`M(k, j) = Π_k(θ_j) M(0, j)` with `IsUnit (M(0, j))`, dividing on the right by `M(0, j)` yields
the exact conjugated transition factors `M(0, j+1) C_{j+1} M(0, j)⁻¹`, `M(0, j) D_j M(0, j)⁻¹`, and
`M(0, j-1) C_j^ᴴ M(0, j)⁻¹`. -/
theorem mvopPoly_diff_eq_of_dual_tridiag {n : ℕ}
    (P_k : ℕ → Matrix (Fin n) (Fin n) ℂ) (M0 : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (M : ℕ → Matrix (Fin n) (Fin n) ℂ) (C D : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (Λk : Matrix (Fin n) (Fin n) ℂ) (j : ℕ) (hM0 : IsUnit (M0 j))
    (hfactor : ∀ r, M r = P_k r * M0 r)
    (hdual : Λk * M j = M (j + 1) * C (j + 1) + M j * D j +
      (if 0 < j then M (j - 1) * (C j)ᴴ else 0)) :
    Λk * P_k j =
      P_k (j + 1) * (M0 (j + 1) * C (j + 1) * Ring.inverse (M0 j)) +
      P_k j * (M0 j * D j * Ring.inverse (M0 j)) +
      (if 0 < j then P_k (j - 1) * (M0 (j - 1) * (C j)ᴴ * Ring.inverse (M0 j)) else 0) := by
  have h := congrArg (· * Ring.inverse (M0 j)) hdual
  rw [hfactor j, hfactor (j + 1)] at h
  have h1 : Λk * (P_k j * M0 j) * Ring.inverse (M0 j) = Λk * P_k j := by
    rw [← mul_assoc (Λk) (P_k j), mul_assoc (Λk * P_k j), Ring.mul_inverse_cancel _ hM0, mul_one]
  have h2 : (if 0 < j then M (j - 1) * (C j)ᴴ else 0) * Ring.inverse (M0 j) =
      if 0 < j then P_k (j - 1) * (M0 (j - 1) * (C j)ᴴ * Ring.inverse (M0 j)) else 0 := by
    split_ifs
    · rw [hfactor (j - 1)]; simp [mul_assoc]
    · simp
  rw [h1, add_mul, add_mul, h2] at h
  simpa only [mul_assoc] using h

/-- Operator-level finite-rank difference equation derived from a self-adjoint operator `H` that
is diagonal on `e` and tridiagonal on `φ`. -/
theorem mvopPoly_diff_eq_fin {n N : ℕ} {M : Type*} [AddCommGroup M]
    [Module (Matrix (Fin n) (Fin n) ℂ) M] [MatrixInner n M] [IsHermitianMatrixModule n M]
    {H : M →ₗ[Matrix (Fin n) (Fin n) ℂ] M} (hH : IsMatSelfAdjoint (n := n) H)
    (e φ : Fin (N + 1) → M) (hφ : IsMatOrthonormal (n := n) φ)
    {Λ C D : Fin (N + 1) → Matrix (Fin n) (Fin n) ℂ}
    (heigH : ∀ k, H (e k) = Λ k • e k) (htridH : IsMatTridiagonalFin H φ C D)
    (P_k : Fin (N + 1) → Fin (N + 1) → Matrix (Fin n) (Fin n) ℂ)
    (hfactor : ∀ k r, matInner (n := n) (e k) (φ r) = P_k k r * matInner (n := n) (e 0) (φ r))
    (k j : Fin (N + 1)) (h0 : IsUnit (matInner (n := n) (e 0) (φ j))) :
    Λ k * P_k k j =
      (if hj : j.1 + 1 ≤ N then
        P_k k ⟨j.1 + 1, by omega⟩ *
          (matInner (n := n) (e 0) (φ ⟨j.1 + 1, by omega⟩) * C ⟨j.1 + 1, by omega⟩ *
            Ring.inverse (matInner (n := n) (e 0) (φ j)))
      else 0) +
      P_k k j * (matInner (n := n) (e 0) (φ j) * D j *
        Ring.inverse (matInner (n := n) (e 0) (φ j))) +
      (if hj0 : 0 < j.1 then
        P_k k ⟨j.1 - 1, by omega⟩ *
          (matInner (n := n) (e 0) (φ ⟨j.1 - 1, by omega⟩) * (C j)ᴴ *
            Ring.inverse (matInner (n := n) (e 0) (φ j)))
      else 0) := by
  have hφ' := (isMatOrthonormal_iff (n := n) φ).mp hφ
  have hD : D j = (D j)ᴴ := by
    have hjj := hH (φ j) (φ j)
    rw [htridH j] at hjj
    simp only [add_matInner, matInner_add_right, smul_matInner, matInner_smul_right] at hjj
    have k1 : matInner (n := n) (if hj : j.1 + 1 ≤ N then (C ⟨j.1 + 1, by omega⟩)ᴴ •
        φ ⟨j.1 + 1, by omega⟩ else 0) (φ j) = 0 := by
      split_ifs with hj
      · rw [smul_matInner, hφ' _ j]
        simp [show (⟨j.1 + 1, by omega⟩ : Fin (N + 1)) ≠ j by simp [Fin.ext_iff]]
      · simp
    have k2 : matInner (n := n) (if hj0 : 0 < j.1 then C j • φ ⟨j.1 - 1, by omega⟩ else 0)
        (φ j) = 0 := by
      split_ifs with hj0
      · have hne : (⟨j.1 - 1, by omega⟩ : Fin (N + 1)) ≠ j := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        rw [smul_matInner, hφ' _ j]
        simp [hne]
      · simp
    have r1 : matInner (n := n) (φ j) (if hj : j.1 + 1 ≤ N then (C ⟨j.1 + 1, by omega⟩)ᴴ •
        φ ⟨j.1 + 1, by omega⟩ else 0) = 0 := by
      have := congrArg conjTranspose k1; rw [← matInner_conjTranspose] at this; simpa using this
    have r2 : matInner (n := n) (φ j) (if hj0 : 0 < j.1 then C j • φ ⟨j.1 - 1, by omega⟩
        else 0) = 0 := by
      have := congrArg conjTranspose k2; rw [← matInner_conjTranspose] at this; simpa using this
    rw [k1, k2, r1, r2, hφ' j j] at hjj
    simpa using hjj
  have hadj := hH (e k) (φ j)
  rw [heigH k, htridH j, smul_matInner, matInner_add_right, matInner_add_right] at hadj
  have t1 : matInner (n := n) (e k) (if hj : j.1 + 1 ≤ N then (C ⟨j.1 + 1, by omega⟩)ᴴ •
      φ ⟨j.1 + 1, by omega⟩ else 0) =
      if hj : j.1 + 1 ≤ N then matInner (n := n) (e k) (φ ⟨j.1 + 1, by omega⟩) *
        C ⟨j.1 + 1, by omega⟩ else 0 := by
    split_ifs with hj
    · rw [matInner_smul_right, conjTranspose_conjTranspose]
    · simp
  have t2 : matInner (n := n) (e k) (D j • φ j) = matInner (n := n) (e k) (φ j) * D j := by
    rw [matInner_smul_right, ← hD]
  have t3 : matInner (n := n) (e k) (if hj0 : 0 < j.1 then C j • φ ⟨j.1 - 1, by omega⟩ else 0) =
      if hj0 : 0 < j.1 then matInner (n := n) (e k) (φ ⟨j.1 - 1, by omega⟩) * (C j)ᴴ else 0 := by
    split_ifs with hj0
    · rw [matInner_smul_right]
    · simp
  rw [t1, t2, t3] at hadj
  have hmul := congrArg (· * Ring.inverse (matInner (n := n) (e 0) (φ j))) hadj
  rw [hfactor k j, ← mul_assoc (Λ k) (P_k k j), mul_assoc (Λ k * P_k k j),
    Ring.mul_inverse_cancel _ h0, mul_one] at hmul
  have r1 : (if hj : j.1 + 1 ≤ N then
      matInner (n := n) (e k) (φ ⟨j.1 + 1, by omega⟩) * C ⟨j.1 + 1, by omega⟩ else 0) *
      Ring.inverse (matInner (n := n) (e 0) (φ j)) =
      if hj : j.1 + 1 ≤ N then
        P_k k ⟨j.1 + 1, by omega⟩ *
          (matInner (n := n) (e 0) (φ ⟨j.1 + 1, by omega⟩) * C ⟨j.1 + 1, by omega⟩ *
            Ring.inverse (matInner (n := n) (e 0) (φ j))) else 0 := by
    split_ifs with hj
    · rw [hfactor k ⟨j.1 + 1, by omega⟩]; noncomm_ring
    · simp
  have r3 : (if hj0 : 0 < j.1 then
      matInner (n := n) (e k) (φ ⟨j.1 - 1, by omega⟩) * (C j)ᴴ else 0) *
      Ring.inverse (matInner (n := n) (e 0) (φ j)) =
      if hj0 : 0 < j.1 then
        P_k k ⟨j.1 - 1, by omega⟩ *
          (matInner (n := n) (e 0) (φ ⟨j.1 - 1, by omega⟩) * (C j)ᴴ *
            Ring.inverse (matInner (n := n) (e 0) (φ j))) else 0 := by
    split_ifs with hj0
    · rw [hfactor k ⟨j.1 - 1, by omega⟩]; noncomm_ring
    · simp
  rw [add_mul, add_mul, r1, r3] at hmul
  simpa only [mul_assoc] using hmul

end GeneralMVOPSection

/-! ### 2. Diagonal Gauge Covariance and Erratum Counterexample (`lines 476–494`) -/

section GaugeRemark

/-- Gauge remark (`lines 476–494`) and repaired weight formula `W'(j) = P_0 W(j) P_0^ᴴ`:
under `f_k = P_k e_k` and `Ψ_j = Q_j φ_j` with `P_k, Q_j ∈ GL_n(ℂ)`:
1. `H(f_k) = (P_k Λ_k P_k⁻¹) f_k` and `P(Ψ_j) = (Q_j α_j Q_j⁻¹) Ψ_j`.
2. `(f_0, Ψ_j)` is invertible iff `(e_0, φ_j)` is invertible.
3. `θ'_j = P_0 θ_j P_0⁻¹` and `(f_k, Ψ_j) (f_0, Ψ_j)⁻¹ = P_k (e_k, φ_j) (e_0, φ_j)⁻¹ P_0⁻¹`. -/
theorem gauge_covariance_of_diagonal_change {n r : ℕ} {M : Type*} [AddCommGroup M]
    [Module (Matrix (Fin n) (Fin n) ℂ) M] [MatrixInner n M] [IsHermitianMatrixModule n M]
    (H P : M →ₗ[Matrix (Fin n) (Fin n) ℂ] M)
    (e φ : Fin r → M) (Λ α : Fin r → Matrix (Fin n) (Fin n) ℂ)
    (he : ∀ i, H (e i) = Λ i • e i) (hφ : ∀ j, P (φ j) = α j • φ j)
    (Pmat Qmat : Fin r → (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hr : 0 < r) :
    let zeroIdx : Fin r := ⟨0, hr⟩
    let f : Fin r → M := fun i ↦ (Pmat i : Matrix (Fin n) (Fin n) ℂ) • e i
    let Ψ : Fin r → M := fun j ↦ (Qmat j : Matrix (Fin n) (Fin n) ℂ) • φ j
    let Λ' : Fin r → Matrix (Fin n) (Fin n) ℂ :=
      fun i ↦ (Pmat i : Matrix (Fin n) (Fin n) ℂ) * Λ i *
        ((Pmat i)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    let α' : Fin r → Matrix (Fin n) (Fin n) ℂ :=
      fun j ↦ (Qmat j : Matrix (Fin n) (Fin n) ℂ) * α j *
        ((Qmat j)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (∀ i, H (f i) = Λ' i • f i) ∧
    (∀ j, P (Ψ j) = α' j • Ψ j) ∧
    (∀ j, IsUnit (matInner (n := n) (f zeroIdx) (Ψ j)) ↔
      IsUnit (matInner (n := n) (e zeroIdx) (φ j))) ∧
    (∀ j, IsUnit (matInner (n := n) (e zeroIdx) (φ j)) →
      spectralTheta (n := n) (f zeroIdx) (Ψ j) (α' j) =
        (Pmat zeroIdx : Matrix (Fin n) (Fin n) ℂ) *
          spectralTheta (n := n) (e zeroIdx) (φ j) (α j) *
          ((Pmat zeroIdx)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ)) ∧
    (∀ k j, IsUnit (matInner (n := n) (e zeroIdx) (φ j)) →
      matInner (n := n) (f k) (Ψ j) * Ring.inverse (matInner (n := n) (f zeroIdx) (Ψ j)) =
        (Pmat k : Matrix (Fin n) (Fin n) ℂ) *
          (matInner (n := n) (e k) (φ j) * Ring.inverse (matInner (n := n) (e zeroIdx) (φ j))) *
          ((Pmat zeroIdx)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ)) := by
  intro zeroIdx f Ψ Λ' α'
  have hinv_fn : ∀ j, IsUnit (matInner (n := n) (e zeroIdx) (φ j)) →
      Ring.inverse (matInner (n := n) (f zeroIdx) (Ψ j)) =
        Ring.inverse ((Qmat j : Matrix (Fin n) (Fin n) ℂ))ᴴ *
          Ring.inverse (matInner (n := n) (e zeroIdx) (φ j)) *
          ((Pmat zeroIdx)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) := by
    intro j hj
    have hmat : matInner (n := n) (f zeroIdx) (Ψ j) =
        (Pmat zeroIdx : Matrix (Fin n) (Fin n) ℂ) * matInner (n := n) (e zeroIdx) (φ j) *
          ((Qmat j : Matrix (Fin n) (Fin n) ℂ))ᴴ := by
      simp [f, Ψ, smul_matInner, matInner_smul_right, mul_assoc]
    have hPQ : IsUnit ((Pmat zeroIdx : Matrix (Fin n) (Fin n) ℂ) *
        matInner (n := n) (e zeroIdx) (φ j)) := (Pmat zeroIdx).isUnit.mul hj
    rw [hmat, Ring.inverse_mul (Or.inl hPQ), Ring.inverse_mul (Or.inl (Pmat zeroIdx).isUnit),
      Ring.inverse_unit, mul_assoc]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_, fun k j hj ↦ ?_⟩
  · simp [f, Λ', he i, smul_smul, mul_assoc]
  · simp [Ψ, α', hφ j, smul_smul, mul_assoc]
  · have hmat : matInner (n := n) (f zeroIdx) (Ψ j) =
        (Pmat zeroIdx : Matrix (Fin n) (Fin n) ℂ) * matInner (n := n) (e zeroIdx) (φ j) *
          ((Qmat j : Matrix (Fin n) (Fin n) ℂ))ᴴ := by
      simp [f, Ψ, smul_matInner, matInner_smul_right, mul_assoc]
    rw [hmat]
    have hP_unit : IsUnit (Pmat zeroIdx : Matrix (Fin n) (Fin n) ℂ) := Units.isUnit _
    have hQ_unit : IsUnit ((Qmat j : Matrix (Fin n) (Fin n) ℂ))ᴴ :=
      isUnit_conjTranspose (Units.isUnit _)
    exact ⟨fun h ↦ hP_unit.mul_left_iff.mp (hQ_unit.mul_right_iff.mp h),
      fun h ↦ (hP_unit.mul h).mul hQ_unit⟩
  · have hQh : IsUnit ((Qmat j : Matrix (Fin n) (Fin n) ℂ))ᴴ :=
      isUnit_conjTranspose (Units.isUnit _)
    let Qh : (Matrix (Fin n) (Fin n) ℂ)ˣ := hQh.unit
    have h1 : (Qh : Matrix (Fin n) (Fin n) ℂ) = ((Qmat j : Matrix (Fin n) (Fin n) ℂ))ᴴ := rfl
    have hQinv : (((Qmat j)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)ᴴ =
        (Qh⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) := by
      apply (Units.mul_left_inj Qh).mp
      calc (((Qmat j)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)ᴴ *
            (Qh : Matrix (Fin n) (Fin n) ℂ)
          = ((Qmat j * (Qmat j)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
            rw [h1, ← conjTranspose_mul]; rfl
        _ = 1 := by simp
        _ = ((Qh⁻¹ * Qh : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) := by simp
    have hmat : matInner (n := n) (f zeroIdx) (Ψ j) =
        (Pmat zeroIdx : Matrix (Fin n) (Fin n) ℂ) * matInner (n := n) (e zeroIdx) (φ j) *
          (Qh : Matrix (Fin n) (Fin n) ℂ) := by
      simp [f, Ψ, Qh, smul_matInner, matInner_smul_right, mul_assoc]
    have hinv_mat : Ring.inverse (matInner (n := n) (f zeroIdx) (Ψ j)) =
        (Qh⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) * Ring.inverse (matInner (n := n) (e zeroIdx) (φ j)) *
          ((Pmat zeroIdx)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) := by
      simpa [Qh, Ring.inverse_unit] using hinv_fn j hj
    have hα' : (α' j)ᴴ = (Qh⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) * (α j)ᴴ *
        (Qh : Matrix (Fin n) (Fin n) ℂ) := by
      simp only [α', conjTranspose_mul, hQinv, ← h1, mul_assoc]
    rw [spectralTheta, hinv_mat, hmat, hα', spectralTheta]
    calc (Pmat zeroIdx : Matrix (Fin n) (Fin n) ℂ) * matInner (n := n) (e zeroIdx) (φ j) *
          (Qh : Matrix (Fin n) (Fin n) ℂ) *
          ((Qh⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) * (α j)ᴴ * (Qh : Matrix (Fin n) (Fin n) ℂ)) *
          ((Qh⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) *
            Ring.inverse (matInner (n := n) (e zeroIdx) (φ j)) *
            ((Pmat zeroIdx)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ))
        = (Pmat zeroIdx : Matrix (Fin n) (Fin n) ℂ) * matInner (n := n) (e zeroIdx) (φ j) *
            ((Qh : Matrix (Fin n) (Fin n) ℂ) * (Qh⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ)) * (α j)ᴴ *
            ((Qh : Matrix (Fin n) (Fin n) ℂ) * (Qh⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ)) *
            Ring.inverse (matInner (n := n) (e zeroIdx) (φ j)) *
            ((Pmat zeroIdx)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) := by noncomm_ring
      _ = (Pmat zeroIdx : Matrix (Fin n) (Fin n) ℂ) *
            (matInner (n := n) (e zeroIdx) (φ j) * (α j)ᴴ *
              Ring.inverse (matInner (n := n) (e zeroIdx) (φ j))) *
            ((Pmat zeroIdx)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) := by
          simp only [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]; noncomm_ring
  · have hQh : IsUnit ((Qmat j : Matrix (Fin n) (Fin n) ℂ))ᴴ :=
      isUnit_conjTranspose (Units.isUnit _)
    have hmatk : matInner (n := n) (f k) (Ψ j) =
        (Pmat k : Matrix (Fin n) (Fin n) ℂ) * matInner (n := n) (e k) (φ j) *
          ((Qmat j : Matrix (Fin n) (Fin n) ℂ))ᴴ := by
      simp [f, Ψ, smul_matInner, matInner_smul_right, mul_assoc]
    rw [hmatk, hinv_fn j hj]
    calc
      (Pmat k : Matrix (Fin n) (Fin n) ℂ) * matInner (n := n) (e k) (φ j) *
          ((Qmat j : Matrix (Fin n) (Fin n) ℂ))ᴴ *
          (Ring.inverse ((Qmat j : Matrix (Fin n) (Fin n) ℂ))ᴴ *
            Ring.inverse (matInner (n := n) (e zeroIdx) (φ j)) *
            ((Pmat zeroIdx)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ))
        = (Pmat k : Matrix (Fin n) (Fin n) ℂ) * matInner (n := n) (e k) (φ j) *
            (((Qmat j : Matrix (Fin n) (Fin n) ℂ))ᴴ *
              Ring.inverse ((Qmat j : Matrix (Fin n) (Fin n) ℂ))ᴴ) *
            Ring.inverse (matInner (n := n) (e zeroIdx) (φ j)) *
            ((Pmat zeroIdx)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) := by noncomm_ring
      _ = (Pmat k : Matrix (Fin n) (Fin n) ℂ) *
            (matInner (n := n) (e k) (φ j) *
              Ring.inverse (matInner (n := n) (e zeroIdx) (φ j))) *
            ((Pmat zeroIdx)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) := by
          rw [Ring.mul_inverse_cancel _ hQh, mul_one]; noncomm_ring

/-- Repaired gauge weight orthogonality (`lines 491–493`): if `Π_k` satisfy the unweighted
orthogonality `∑ j, Π_k(θ_j) W(j) Π_m(θ_j)^ᴴ = δ_{k,m} I_n` and `Π'_k(j) = P_k Π_k(θ_j) P_0⁻¹`,
then for `W'(j) = P_0 W(j) P_0^ᴴ`, `∑ j, Π'_k(j) W'(j) Π'_m(j)^ᴴ = δ_{k,m} P_k P_m^ᴴ`. -/
theorem gauge_orthogonality_repaired {n : ℕ} {ι : Type*} [Fintype ι]
    (polyEval : ι → ℕ → Matrix (Fin n) (Fin n) ℂ) (W₀ : ι → Matrix (Fin n) (Fin n) ℂ)
    (Pmat : ℕ → (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (horth : ∀ k m : ℕ, (∑ j : ι, polyEval j k * W₀ j * (polyEval j m)ᴴ) = if k = m then 1 else 0)
    (k m : ℕ) :
    let poly' : ι → ℕ → Matrix (Fin n) (Fin n) ℂ := fun j r ↦
      (Pmat r : Matrix (Fin n) (Fin n) ℂ) * polyEval j r *
        ((Pmat 0)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    let W' : ι → Matrix (Fin n) (Fin n) ℂ :=
      fun j ↦ (Pmat 0 : Matrix (Fin n) (Fin n) ℂ) * W₀ j * (Pmat 0 : Matrix (Fin n) (Fin n) ℂ)ᴴ
    (∑ j : ι, poly' j k * W' j * (poly' j m)ᴴ) =
      if k = m then (Pmat k : Matrix (Fin n) (Fin n) ℂ) * (Pmat m : Matrix (Fin n) (Fin n) ℂ)ᴴ
      else 0 := by
  intro poly' W'
  have hterm : ∀ j : ι, poly' j k * W' j * (poly' j m)ᴴ =
      (Pmat k : Matrix (Fin n) (Fin n) ℂ) * (polyEval j k * W₀ j * (polyEval j m)ᴴ) *
        (Pmat m : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    intro j
    have hP0adj : (Pmat 0 : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        (((Pmat 0)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
      rw [← conjTranspose_mul, Units.inv_mul, conjTranspose_one]
    have h0 : (((Pmat 0)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) *
        (Pmat 0 : Matrix (Fin n) (Fin n) ℂ) = 1 := Units.inv_mul _
    dsimp only [poly', W']
    simp only [conjTranspose_mul, mul_assoc]
    rw [← mul_assoc (((Pmat 0)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ),
      h0, one_mul, ← mul_assoc (Pmat 0 : Matrix (Fin n) (Fin n) ℂ)ᴴ, hP0adj, one_mul]
  rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), ← Finset.sum_mul, ← Finset.mul_sum, horth k m]
  split_ifs with hkm <;> simp

/-- Erratum counterexample for Gauge Remark `line 493` (`W'(j) = P_0 W(j) P_0⁻¹`): on
`Fin 1 → ℂ` with the standard orthonormal basis `e_0 = φ_0 = 1`, taking `P_0 = 2 • 1` gives
`P_0 W(0) P_0⁻¹ = 1` whereas `P_0 P_0^ᴴ = 4 • 1 ≠ 1`. -/
theorem exists_gauge_inv_weight_counterexample :
    ∃ (P₀ : (Matrix (Fin 1) (Fin 1) ℂ)ˣ) (W₀ : Matrix (Fin 1) (Fin 1) ℂ),
      W₀ = 1 ∧
      (P₀ : Matrix (Fin 1) (Fin 1) ℂ) * W₀ *
          ((P₀⁻¹ : (Matrix (Fin 1) (Fin 1) ℂ)ˣ) : Matrix (Fin 1) (Fin 1) ℂ) ≠
        (P₀ : Matrix (Fin 1) (Fin 1) ℂ) * (P₀ : Matrix (Fin 1) (Fin 1) ℂ)ᴴ := by
  let P₀ : (Matrix (Fin 1) (Fin 1) ℂ)ˣ :=
    ⟨(2 : ℂ) • 1, (1 / 2 : ℂ) • 1, by ext i j; simp, by ext i j; simp⟩
  refine ⟨P₀, 1, rfl, fun h ↦ ?_⟩
  rw [mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one] at h
  have hP0 : (P₀ : Matrix (Fin 1) (Fin 1) ℂ) = (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := rfl
  rw [hP0, conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, mul_one] at h
  have h00 := congr_fun (congr_fun h 0) 0
  norm_num [Matrix.one_apply_eq, Matrix.smul_apply] at h00

end GaugeRemark

end Papers.arxiv_2510_25948
