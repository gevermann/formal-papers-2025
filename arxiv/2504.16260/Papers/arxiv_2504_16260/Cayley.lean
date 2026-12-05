/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Müller, "On Euler's magic matrices
   of sizes $3$ and $8$", arXiv:2504.16260, https://arxiv.org/abs/2504.16260, DOI:
   https://doi.org/10.4064/aa250422-2-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Orthogonal Scaling and Cayley Parametrization

This module formalizes Lemma 2.1 (`lem:ortho`) and Proposition 2.2 (`prop:cayley`) from Section 2
of Peter Müller, *On Euler's magic matrices of sizes $3$ and $8$* (`arXiv:2504.16260v2`),
including complete proofs of the real skew-symmetric invertibility criterion, the involutive
Cayley transform, Hsu's diagonal sign lemma, and the rational specialization used for $3 \times 3$
matrices.

## Main declarations

- `exists_sq_and_orthogonal_of_mul_transpose_self`: for odd $n$ and a field $K$, any matrix
  $M \in K^{n \times n}$ with $M M^T = \gamma I_n$ ($\gamma \neq 0$) has $\gamma = \lambda^2$
  for $\lambda = \det M / \gamma^k$ and $\lambda^{-1} M \in O(n, K)$ (`lem:ortho`).
- `isUnit_one_add_of_skew_real`: $I_n + S$ is invertible for every real skew-symmetric matrix
  $S \in \mathbb{R}^{n \times n}$ ($S^T = -S$).
- `cayleyTransform`: the Cayley transform $(I_n - X)(I_n + X)^{-1}$, together with its
  involution property and bijection between skew-symmetric matrices and orthogonal matrices
  without eigenvalue $-1$.
- `exists_sign_diagonal_isUnit_add`: for every $M \in K^{n \times n}$ over a field $K$ with
  $2 \neq 0$, there exists a diagonal matrix $D$ with entries in $\{-1, 1\}$ such that
  $M + D$ is invertible.
- `exists_sign_diagonal_skew_cayley`: every orthogonal matrix $M \in \mathbb{R}^{n \times n}$
  satisfies $D M = (I_n - S)(I_n + S)^{-1}$ for some diagonal sign matrix $D$ and skew-symmetric
  $S \in \mathbb{R}^{n \times n}$ (`prop:cayley`), with rational $S$ whenever $M$ is rational.

## Source correspondence

- `lem:ortho` (`euler_magic_matrices_v2.tex`, lines 236–247):
  `exists_sq_and_orthogonal_of_mul_transpose_self`.
- `prop:cayley` (`euler_magic_matrices_v2.tex`, lines 250–279):
  `isUnit_one_add_of_skew_real`, `cayleyTransform`, `exists_sign_diagonal_isUnit_add`,
  `exists_sign_diagonal_skew_cayley`, `exists_sign_diagonal_skew_cayley_rat`.
-/

@[expose] public section

namespace Papers.arxiv_2504_16260

open Matrix

/-- **Lemma 2.1 (`lem:ortho`)**: Let $K$ be a field, $n$ be odd, and $M \in K^{n \times n}$ with
$M M^T = \gamma I_n$ for $\gamma \neq 0$. Then $\gamma = \lambda^2$ for $\lambda \in K^\times$
(explicitly $\lambda = \det M / \gamma^k$ where $n = 2k + 1$), and $\lambda^{-1} M$ is
orthogonal. -/
theorem exists_sq_and_orthogonal_of_mul_transpose_self
    {n : ℕ} (hn : Odd n) {K : Type*} [Field K]
    {M : Matrix (Fin n) (Fin n) K} {γ : K}
    (hγ : γ ≠ 0) (hmul : M * Mᵀ = γ • (1 : Matrix (Fin n) (Fin n) K)) :
    ∃ lam : K, lam ≠ 0 ∧ γ = lam ^ 2 ∧
      lam⁻¹ • M ∈ Matrix.orthogonalGroup (Fin n) K := by
  rcases hn with ⟨k, rfl⟩
  have hdet : M.det ^ 2 = γ ^ (2 * k + 1) := by
    calc
      M.det ^ 2 = M.det * Mᵀ.det := by rw [sq, det_transpose]
      _ = (M * Mᵀ).det := (det_mul M Mᵀ).symm
      _ = (γ • (1 : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) K)).det := by rw [hmul]
      _ = γ ^ (2 * k + 1) * (1 : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) K).det := by
            rw [det_smul, Fintype.card_fin]
      _ = γ ^ (2 * k + 1) := by rw [det_one, mul_one]
  have hMdet : M.det ≠ 0 := by
    intro h0
    rw [h0] at hdet
    exact pow_ne_zero (2 * k + 1) hγ (by simpa using hdet.symm)
  set lam : K := M.det / γ ^ k
  have hlam : lam ≠ 0 := div_ne_zero hMdet (pow_ne_zero k hγ)
  have hγeq : γ = lam ^ 2 := by
    dsimp [lam]
    rw [div_pow, hdet]
    have hgk : γ ^ k ≠ 0 := pow_ne_zero k hγ
    field_simp
    rw [← pow_mul, ← pow_succ']
    congr 1
    omega
  refine ⟨lam, hlam, hγeq, ?_⟩
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul,
    hmul, smul_smul, smul_smul, hγeq]
  have hcoeff : lam⁻¹ * lam⁻¹ * lam ^ 2 = 1 := by
    field_simp
  rw [hcoeff, one_smul]

/-- For every real skew-symmetric matrix $S \in \mathbb{R}^{n \times n}$ ($S^T = -S$), the matrix
$I_n + S$ is invertible. -/
theorem isUnit_one_add_of_skew_real {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : Sᵀ = -S) :
    IsUnit (1 + S) := by
  have hker : ∀ v : Fin n → ℝ, (1 + S) *ᵥ v = 0 → v = 0 := by
    intro v hv
    have hquad : v ⬝ᵥ (S *ᵥ v) = 0 := by
      have hsym : v ⬝ᵥ (S *ᵥ v) = -(v ⬝ᵥ (S *ᵥ v)) := by
        calc
          v ⬝ᵥ (S *ᵥ v) = (v ᵥ* S) ⬝ᵥ v := Matrix.dotProduct_mulVec v S v
          _ = (Sᵀ *ᵥ v) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
          _ = ((-S) *ᵥ v) ⬝ᵥ v := by rw [hS]
          _ = (-(S *ᵥ v)) ⬝ᵥ v := by rw [Matrix.neg_mulVec]
          _ = -(v ⬝ᵥ (S *ᵥ v)) := by
                rw [neg_dotProduct, dotProduct_comm]
      linarith
    have h0 : v ⬝ᵥ ((1 + S) *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, hquad, add_zero] at h0
    dsimp [dotProduct] at h0
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (v i)] at h0
    ext i
    exact mul_self_eq_zero.mp (h0 i (Finset.mem_univ i))
  have hdet : (1 + S).det ≠ 0 := by
    intro h0
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr h0 with ⟨v, hv0, hv⟩
    exact hv0 (hker v hv)
  rw [Matrix.isUnit_iff_isUnit_det]
  exact Ne.isUnit hdet

/-- The Cayley transform $(I_n - X)(I_n + X)^{-1}$ of a square matrix $X$. -/
noncomputable def cayleyTransform {n : ℕ} {K : Type*} [Field K]
    (X : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  (1 - X) * (1 + X)⁻¹

/-- Unfolding lemma for `cayleyTransform`. -/
lemma cayleyTransform_def {n : ℕ} {K : Type*} [Field K]
    (X : Matrix (Fin n) (Fin n) K) :
    cayleyTransform X = (1 - X) * (1 + X)⁻¹ :=
  rfl

section CayleyProperties

variable {n : ℕ} {K : Type*} [Field K]

/-- When $I_n + X$ is invertible, $I_n - X$ commutes with $(I_n + X)^{-1}$. -/
theorem one_sub_mul_one_add_inv_comm {X : Matrix (Fin n) (Fin n) K} (hX : IsUnit (1 + X)) :
    (1 - X) * (1 + X)⁻¹ = (1 + X)⁻¹ * (1 - X) := by
  let _ : Invertible (1 + X) := hX.invertible
  rw [← invOf_eq_nonsing_inv]
  have hcomm : (1 + X) * (1 - X) = (1 - X) * (1 + X) := by
    simp only [mul_sub, sub_mul, mul_add, add_mul, Matrix.one_mul, Matrix.mul_one]
    abel
  calc
    (1 - X) * ⅟(1 + X)
      = ⅟(1 + X) * ((1 + X) * (1 - X)) * ⅟(1 + X) := by
          rw [← Matrix.mul_assoc, invOf_mul_self, Matrix.one_mul]
    _ = ⅟(1 + X) * ((1 - X) * (1 + X)) * ⅟(1 + X) := by rw [hcomm]
    _ = ⅟(1 + X) * (1 - X) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_invOf_self, Matrix.mul_one]

/-- Identity $I_n + \mathrm{cayleyTransform}(X) = 2 (I_n + X)^{-1}$ when $I_n + X$ is invertible. -/
theorem one_add_cayleyTransform {X : Matrix (Fin n) (Fin n) K} (hX : IsUnit (1 + X)) :
    1 + cayleyTransform X = (2 : K) • (1 + X)⁻¹ := by
  let _ : Invertible (1 + X) := hX.invertible
  dsimp [cayleyTransform]
  rw [← invOf_eq_nonsing_inv]
  calc
    1 + (1 - X) * ⅟(1 + X)
      = (1 + X) * ⅟(1 + X) + (1 - X) * ⅟(1 + X) := by rw [mul_invOf_self]
    _ = ((1 + X) + (1 - X)) * ⅟(1 + X) := (add_mul (1 + X) (1 - X) (⅟(1 + X))).symm
    _ = (2 : K) • ⅟(1 + X) := by
          have htwo : (1 + X) + (1 - X) = (2 : K) • (1 : Matrix (Fin n) (Fin n) K) := by
            ext i j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
          rw [htwo, Matrix.smul_mul, Matrix.one_mul]

/-- Identity $I_n - \mathrm{cayleyTransform}(X) = 2 X (I_n + X)^{-1}$ when $I_n + X$ is
invertible. -/
theorem one_sub_cayleyTransform {X : Matrix (Fin n) (Fin n) K} (hX : IsUnit (1 + X)) :
    1 - cayleyTransform X = (2 : K) • (X * (1 + X)⁻¹) := by
  let _ : Invertible (1 + X) := hX.invertible
  dsimp [cayleyTransform]
  rw [← invOf_eq_nonsing_inv]
  calc
    1 - (1 - X) * ⅟(1 + X)
      = (1 + X) * ⅟(1 + X) - (1 - X) * ⅟(1 + X) := by rw [mul_invOf_self]
    _ = ((1 + X) - (1 - X)) * ⅟(1 + X) := (sub_mul (1 + X) (1 - X) (⅟(1 + X))).symm
    _ = (2 : K) • (X * ⅟(1 + X)) := by
          have htwo : (1 + X) - (1 - X) = (2 : K) • X := by
            ext i j
            simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            ring
          rw [htwo, Matrix.smul_mul]

/-- The Cayley transform is involutive whenever $I_n + X$ is invertible and $2 \neq 0$. -/
theorem cayleyTransform_involutive (h2 : (2 : K) ≠ 0)
    {X : Matrix (Fin n) (Fin n) K} (hX : IsUnit (1 + X)) :
    cayleyTransform (cayleyTransform X) = X := by
  let _ : Invertible (1 + X) := hX.invertible
  have hsub := one_sub_cayleyTransform hX
  have hadd := one_add_cayleyTransform hX
  calc
    cayleyTransform (cayleyTransform X)
      = (1 - cayleyTransform X) * (1 + cayleyTransform X)⁻¹ := rfl
    _ = ((2 : K) • (X * (1 + X)⁻¹)) * ((2 : K) • (1 + X)⁻¹)⁻¹ := by rw [hsub, hadd]
    _ = ((2 : K) • (X * ⅟(1 + X))) * ((2 : K) • ⅟(1 + X))⁻¹ := by
          rw [← invOf_eq_nonsing_inv]
    _ = X := by
          have hinv : ((2 : K) • ⅟(1 + X))⁻¹ = (2 : K)⁻¹ • (1 + X) := by
            apply inv_eq_left_inv
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ h2, one_smul,
              mul_invOf_self]
          rw [hinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ h2, one_smul,
            Matrix.mul_assoc, invOf_mul_self, Matrix.mul_one]

/-- The Cayley transform of an orthogonal matrix $U$ with $I_n + U$ invertible is skew-symmetric. -/
theorem cayleyTransform_skew_of_orthogonal
    {U : Matrix (Fin n) (Fin n) K} (hU : U ∈ Matrix.orthogonalGroup (Fin n) K)
    (h1U : IsUnit (1 + U)) :
    (cayleyTransform U)ᵀ = -cayleyTransform U := by
  rw [Matrix.mem_orthogonalGroup_iff] at hU
  have hU' : Uᵀ * U = 1 := mul_eq_one_comm.mp hU
  let _ : Invertible (1 + U) := h1U.invertible
  have h1UT : IsUnit (1 + Uᵀ) := by
    rw [Matrix.isUnit_iff_isUnit_det] at h1U ⊢
    rw [← Matrix.transpose_one, ← Matrix.transpose_add, Matrix.det_transpose]
    exact h1U
  let _ : Invertible (1 + Uᵀ) := h1UT.invertible
  dsimp [cayleyTransform]
  rw [one_sub_mul_one_add_inv_comm h1U, Matrix.transpose_mul, Matrix.transpose_sub,
    Matrix.transpose_one, ← invOf_eq_nonsing_inv]
  have hinvT : (⅟(1 + U))ᵀ = ⅟(1 + Uᵀ) := by
    symm
    apply invOf_eq_left_inv
    calc
      (⅟(1 + U))ᵀ * (1 + Uᵀ) = ((1 + U) * ⅟(1 + U))ᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_one]
      _ = 1 := by rw [mul_invOf_self, Matrix.transpose_one]
  have hcommT : (1 - Uᵀ) * ⅟(1 + Uᵀ) = ⅟(1 + Uᵀ) * (1 - Uᵀ) := by
    simpa [invOf_eq_nonsing_inv] using one_sub_mul_one_add_inv_comm h1UT
  rw [hinvT, hcommT]
  have hmid : (1 - Uᵀ) * (1 + U) = -(1 + Uᵀ) * (1 - U) := by
    calc
      (1 - Uᵀ) * (1 + U) = 1 + U - Uᵀ - Uᵀ * U := by noncomm_ring
      _ = 1 + U - Uᵀ - 1 := by rw [hU']
      _ = -1 + U - Uᵀ + 1 := by abel
      _ = -1 + U - Uᵀ + Uᵀ * U := by rw [hU']
      _ = -(1 + Uᵀ) * (1 - U) := by noncomm_ring
  calc
    ⅟(1 + Uᵀ) * (1 - Uᵀ)
      = ⅟(1 + Uᵀ) * ((1 - Uᵀ) * ((1 + U) * ⅟(1 + U))) := by rw [mul_invOf_self, Matrix.mul_one]
    _ = ⅟(1 + Uᵀ) * ((1 - Uᵀ) * (1 + U)) * ⅟(1 + U) := by noncomm_ring
    _ = ⅟(1 + Uᵀ) * (-(1 + Uᵀ) * (1 - U)) * ⅟(1 + U) := by rw [hmid]
    _ = -((⅟(1 + Uᵀ) * (1 + Uᵀ)) * ((1 - U) * ⅟(1 + U))) := by noncomm_ring
    _ = -((1 - U) * ⅟(1 + U)) := by rw [invOf_mul_self, Matrix.one_mul]
    _ = -(⅟(1 + U) * (1 - U)) := by
          have hc := one_sub_mul_one_add_inv_comm h1U
          rw [← invOf_eq_nonsing_inv] at hc
          rw [hc]

end CayleyProperties

/-- **Hsu's diagonal sign lemma** (`hsu:matrices`, Lemma 1): over any field $K$ with $2 \neq 0$,
every square matrix $M \in K^{n \times n}$ admits a diagonal sign matrix $D$ ($d_i \in \{-1, 1\}$)
such that $M + D$ is invertible. -/
theorem exists_sign_diagonal_isUnit_add {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) K),
      ∃ d : Fin n → K, (∀ i, d i = 1 ∨ d i = -1) ∧ IsUnit (M + diagonal d)
  | 0, _ => by
      refine ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_eq_one_of_card_eq_zero (Fintype.card_fin 0)]
      exact isUnit_one
  | n + 1, M => by
      let M₀ : Matrix (Fin n) (Fin n) K := M.submatrix Fin.castSucc Fin.castSucc
      rcases exists_sign_diagonal_isUnit_add h2 n M₀ with ⟨d₀, hd₀, hA⟩
      let A : Matrix (Fin n) (Fin n) K := M₀ + diagonal d₀
      let _ : Invertible A := hA.invertible
      let B : Matrix (Fin n) (Fin 1) K := Matrix.of fun i _ ↦ M i.castSucc (Fin.last n)
      let C : Matrix (Fin 1) (Fin n) K := Matrix.of fun _ j ↦ M (Fin.last n) j.castSucc
      let s : K := M (Fin.last n) (Fin.last n) - (C * ⅟A * B) 0 0
      have hchoice : ∃ x : K, (x = 1 ∨ x = -1) ∧ s + x ≠ 0 := by
        by_cases h1 : s + 1 = 0
        · refine ⟨-1, Or.inr rfl, ?_⟩
          intro h2'
          apply h2
          linear_combination h1 - h2'
        · exact ⟨1, Or.inl rfl, h1⟩
      rcases hchoice with ⟨x, hx, hsx⟩
      refine ⟨Fin.snoc d₀ x, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa using hx
        · intro j
          simpa using hd₀ j
      · rw [Matrix.isUnit_iff_isUnit_det]
        let D1 : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ ↦ M (Fin.last n) (Fin.last n) + x
        have hcast : ∀ i : Fin n, finSumFinEquiv (Sum.inl i) = i.castSucc := fun i ↦ Fin.ext rfl
        have hlast : finSumFinEquiv (Sum.inr (0 : Fin 1)) = Fin.last n := Fin.ext rfl
        have hblock :
            (M + diagonal (Fin.snoc d₀ x)).submatrix finSumFinEquiv finSumFinEquiv =
              Matrix.fromBlocks A B C D1 := by
          ext i j
          rcases i with i | i <;> rcases j with j | j
          · simp [A, M₀, diagonal_apply, hcast]
          · fin_cases j
            simp [B, hcast, hlast, Fin.castSucc_ne_last]
          · fin_cases i
            simp [C, hcast, hlast, (Fin.castSucc_ne_last j).symm]
          · fin_cases i
            fin_cases j
            simp [D1, hlast]
        have hdet :
            (M + diagonal (Fin.snoc d₀ x)).det = A.det * (s + x) := by
          calc
            (M + diagonal (Fin.snoc d₀ x)).det
              = ((M + diagonal (Fin.snoc d₀ x)).submatrix finSumFinEquiv finSumFinEquiv).det :=
                  (Matrix.det_submatrix_equiv_self finSumFinEquiv _).symm
            _ = (Matrix.fromBlocks A B C D1).det := by rw [hblock]
            _ = A.det * (D1 - C * ⅟A * B).det := Matrix.det_fromBlocks₁₁ A B C D1
            _ = A.det * (s + x) := by
                  rw [Matrix.det_unique (D1 - C * ⅟A * B)]
                  simp only [D1, s, Matrix.sub_apply, Matrix.of_apply, Fin.default_eq_zero]
                  ring
        rw [hdet]
        have hAdet : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero
        exact Ne.isUnit (mul_ne_zero hAdet hsx)

/-- **Proposition 2.2 (`prop:cayley`)**: For every real orthogonal matrix
$M \in O(n, \mathbb{R})$, there exist a diagonal matrix $D$ with diagonal entries in $\{-1, 1\}$
and a skew-symmetric matrix $S \in \mathbb{R}^{n \times n}$ ($S^T = -S$) such that
$D M = (I_n - S)(I_n + S)^{-1}$. -/
theorem exists_sign_diagonal_skew_cayley {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ (d : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ),
      (∀ i, d i = 1 ∨ d i = -1) ∧
      Sᵀ = -S ∧
      diagonal d * M = cayleyTransform S := by
  rcases exists_sign_diagonal_isUnit_add (two_ne_zero (α := ℝ)) n M with ⟨d, hd, hMD⟩
  have hdsq : ∀ i, d i ^ 2 = 1 := fun i ↦ by
    rcases hd i with h | h <;> simp [h]
  have hdd : diagonal d * diagonal d = 1 := by
    ext i j
    simp only [diagonal_mul_diagonal, diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h
      simpa [sq] using hdsq i
    · rfl
  have hDorth : diagonal d ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, diagonal_transpose]
    exact hdd
  have hDMorth : diagonal d * M ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    Submonoid.mul_mem _ hDorth hM
  have h1DM : IsUnit (1 + diagonal d * M) := by
    have heq : 1 + diagonal d * M = diagonal d * (M + diagonal d) := by
      rw [mul_add, hdd, add_comm]
    rw [heq]
    have hDunit : IsUnit (diagonal d) := ⟨⟨diagonal d, diagonal d, hdd, hdd⟩, rfl⟩
    exact hDunit.mul hMD
  refine ⟨d, cayleyTransform (diagonal d * M), hd,
    cayleyTransform_skew_of_orthogonal hDMorth h1DM, ?_⟩
  exact (cayleyTransform_involutive (two_ne_zero (α := ℝ)) h1DM).symm

/-- Rational specialization of Proposition 2.2: if $M \in O(n, \mathbb{Q})$, then there exist a
rational diagonal sign matrix $D$ ($d_i \in \{-1, 1\}$) and a rational skew-symmetric matrix
$S \in \mathbb{Q}^{n \times n}$ such that $D M = (I_n - S)(I_n + S)^{-1}$. -/
theorem exists_sign_diagonal_skew_cayley_rat {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℚ} (hM : M ∈ Matrix.orthogonalGroup (Fin n) ℚ) :
    ∃ (d : Fin n → ℚ) (S : Matrix (Fin n) (Fin n) ℚ),
      (∀ i, d i = 1 ∨ d i = -1) ∧
      Sᵀ = -S ∧
      diagonal d * M = cayleyTransform S := by
  let f : ℚ →+* ℝ := Rat.castHom ℝ
  let MR : Matrix (Fin n) (Fin n) ℝ := M.map f
  have hMR : MR ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff] at hM ⊢
    ext i j
    have hij := congr_arg f (congr_fun (congr_fun hM i) j)
    simpa [MR, Matrix.mul_apply, Matrix.one_apply, map_sum, map_mul, apply_ite] using hij
  rcases exists_sign_diagonal_skew_cayley hMR with ⟨dR, SR, hdR, hSR, hDM⟩
  have hdQ_ex : ∀ i, ∃ q : ℚ, (q = 1 ∨ q = -1) ∧ f q = dR i := by
    intro i
    rcases hdR i with h | h
    · exact ⟨1, Or.inl rfl, by simp [f, h]⟩
    · exact ⟨-1, Or.inr rfl, by simp [f, h]⟩
  choose d hdQ hdmap using hdQ_ex
  have hdsq : ∀ i, d i ^ 2 = 1 := fun i ↦ by
    rcases hdQ i with h | h <;> simp [h]
  have hdd : diagonal d * diagonal d = 1 := by
    ext i j
    simp only [diagonal_mul_diagonal, diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h
      simpa [sq] using hdsq i
    · rfl
  have hDorth : diagonal d ∈ Matrix.orthogonalGroup (Fin n) ℚ := by
    rw [Matrix.mem_orthogonalGroup_iff, diagonal_transpose]
    exact hdd
  have hDMorth : diagonal d * M ∈ Matrix.orthogonalGroup (Fin n) ℚ :=
    Submonoid.mul_mem _ hDorth hM
  have hmapDM : (diagonal d * M).map f = diagonal dR * MR := by
    ext i j
    simp [MR, Matrix.mul_apply, diagonal_apply, map_mul, hdmap]
  have h1DMR : IsUnit (1 + diagonal dR * MR) := by
    have hSRunit := isUnit_one_add_of_skew_real hSR
    let _ : Invertible (1 + SR) := hSRunit.invertible
    have hadd := one_add_cayleyTransform hSRunit
    rw [← invOf_eq_nonsing_inv] at hadd
    rw [hDM, hadd]
    refine ⟨⟨(2 : ℝ) • ⅟(1 + SR), (2 : ℝ)⁻¹ • (1 + SR), ?_, ?_⟩, rfl⟩
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_inv_cancel₀ (two_ne_zero (α := ℝ)), one_smul, invOf_mul_self]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        inv_mul_cancel₀ (two_ne_zero (α := ℝ)), one_smul, mul_invOf_self]
  have h1DM : IsUnit (1 + diagonal d * M) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply Ne.isUnit
    intro h0
    have hmap1 : RingHom.mapMatrix f (1 + diagonal d * M) = 1 + diagonal dR * MR := by
      ext i j
      have hij := congr_fun (congr_fun hmapDM i) j
      simpa [RingHom.mapMatrix_apply, Matrix.one_apply, apply_ite] using hij
    have h0R : (1 + diagonal dR * MR).det = 0 := by
      rw [← hmap1, ← RingHom.map_det, h0, map_zero]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp h1DMR).ne_zero h0R
  refine ⟨d, cayleyTransform (diagonal d * M), hdQ,
    cayleyTransform_skew_of_orthogonal hDMorth h1DM, ?_⟩
  exact (cayleyTransform_involutive (two_ne_zero (α := ℚ)) h1DM).symm

end Papers.arxiv_2504_16260
