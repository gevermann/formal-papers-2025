module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajeet Kumar, Rakesh Kumar, Subhamoy Maitra,
   Uddipto Mandal, "On Construction of Approximate Real Mutually Unbiased Bases for an infinite
   class of dimensions $d \not\equiv 0 \bmod 4$", arXiv:2507.07028,
   https://arxiv.org/abs/2507.07028. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07028.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Orthogonal Schur Reduction and General `ε`-Hadamard Construction (`arXiv:2507.07028`, Section 3.1)

This module formalizes Section 3.1 of Ajeet Kumar, Rakesh Kumar, Subhamoy Maitra, and
Uddipto Mandal, *On Construction of Approximate Real Mutually Unbiased Bases for an infinite
class of dimensions $d \not\equiv 0 \bmod 4$* (`arXiv:2507.07028`):

## Main results

- `orthogonal_schur_add_of_isUnit`, `orthogonal_schur_sub_of_isUnit` (Lemma `ch6:Lem:Reduc`):
  for a block orthogonal matrix `N = fromBlocks U V W D`, if `1 + U` is invertible then
  `Y₁ = D - W * (1 + U)⁻¹ * V` is orthogonal, and if `1 - U` is invertible then
  `Y₂ = D + W * (1 - U)⁻¹ * V` is orthogonal.
- `not_both_schur_invertible_counterexample`: counterexample showing `IsUnit (1 + U)` does not
  imply `IsUnit (1 - U)` (clarifying the "either ... both" phrasing in Lemma `ch6:Lem:Reduc`).
- `isUnit_one_add_inv_smul_of_sq`, `inv_one_add_inv_smul_of_sq`,
  `inv_one_add_inv_smul_of_sq_factored` (Lemma `ch6:lemma:inverse`, part 1): closed-form inverse
  of `1 + α⁻¹ • X` when `X ^ 2 = κ • 1 + γ • X`.
- `isUnit_one_add_inv_smul_of_cube`, `inv_one_add_inv_smul_of_cube`,
  `inv_one_add_inv_smul_of_cube_factored` (Lemma `ch6:lemma:inverse`, part 2): closed-form inverse
  of `1 + α⁻¹ • X` when `X ^ 3 = κ • 1 + γ • X + ϑ • X ^ 2`.
- `lemma_inverse_sq_factored_vanishing_witness`, `lemma_inverse_cube_factored_vanishing_witness`:
  witnesses where the characteristic denominator is nonzero while the auxiliary denominator
  `α + γ` or `α * (α + ϑ) - γ` of the factored form vanishes.
- `hadamardReductionY₁`, `hadamardReductionY₂`, `epsHadamard_reduction_Y₁`,
  `epsHadamard_reduction_Y₂` (Theorem `ch6:th:ReducH`): for any `4n × 4n` real Hadamard matrix
  and `t < √n`, both Schur-reduced matrices `Y₁, Y₂` of order `k = 4n - t` are orthogonal
  `ε`-Hadamard matrices satisfying the entry bounds
  `(1 / √(4n)) * (1 - t / (√(4n) - t)) ≤ |Y i j| ≤ (1 / √(4n)) * (1 + t / (√(4n) - t))`,
  with `hadamardDeviation Y < 1` and `hadamardDeviation Y ≤ t / √k + (2 * t ^ 2 + t / 2) / k`.
-/

public section

namespace Papers.arxiv_2507_07028

open scoped Matrix

/-! ### Lemma `ch6:Lem:Reduc`: Orthogonal Block Schur Reduction -/

section LemmaReduc

variable {R α β : Type*} [CommRing R] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- **Lemma `ch6:Lem:Reduc` (plus branch)**: if a block matrix `fromBlocks U V W D` is orthogonal
and `1 + U` is nonsingular (`IsUnit (1 + U)`), then `Y₁ = D - W * (1 + U)⁻¹ * V` is orthogonal. -/
theorem orthogonal_schur_add_of_isUnit {U : Matrix α α R} {V : Matrix α β R}
    {W : Matrix β α R} {D : Matrix β β R}
    (hN : Matrix.fromBlocks U V W D ∈ Matrix.orthogonalGroup (α ⊕ β) R)
    (hU : IsUnit (1 + U)) :
    D - W * (1 + U)⁻¹ * V ∈ Matrix.orthogonalGroup β R := by
  have hNNt : Matrix.fromBlocks U V W D * (Matrix.fromBlocks U V W D)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).mp hN
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one] at hNNt
  have h11 : U * Uᵀ + V * Vᵀ = 1 := by
    ext i j
    simpa using congr_fun (congr_fun hNNt (.inl i)) (.inl j)
  have h12 : U * Wᵀ + V * Dᵀ = 0 := by
    ext i j
    simpa using congr_fun (congr_fun hNNt (.inl i)) (.inr j)
  have h21 : W * Uᵀ + D * Vᵀ = 0 := by
    ext i j
    simpa using congr_fun (congr_fun hNNt (.inr i)) (.inl j)
  have h22 : W * Wᵀ + D * Dᵀ = 1 := by
    ext i j
    simpa using congr_fun (congr_fun hNNt (.inr i)) (.inr j)
  have hdet : IsUnit (1 + U).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have hdetT : IsUnit (1 + Uᵀ).det := by
    have htr : (1 + U)ᵀ = 1 + Uᵀ := by simp
    rw [← htr, Matrix.det_transpose]
    exact hdet
  have hmulL : (1 + U)⁻¹ * (1 + U) = 1 := Matrix.nonsing_inv_mul _ hdet
  have hmulRT : (1 + Uᵀ) * (1 + Uᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdetT
  have hinvT : ((1 + U)⁻¹)ᵀ = (1 + Uᵀ)⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    have htr : (1 + Uᵀ) * ((1 + U)⁻¹)ᵀ = ((1 + U)⁻¹ * (1 + U))ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_one]
    rw [htr, hmulL, Matrix.transpose_one]
  set A : Matrix α α R := (1 + U)⁻¹
  set AT : Matrix α α R := (1 + Uᵀ)⁻¹
  have hDD : D * Dᵀ = 1 - W * Wᵀ := eq_sub_of_add_eq' h22
  have hDV : D * Vᵀ = -(W * Uᵀ) := eq_neg_of_add_eq_zero_right h21
  have hVD : V * Dᵀ = -(U * Wᵀ) := eq_neg_of_add_eq_zero_right h12
  have hVV : V * Vᵀ = 1 - U * Uᵀ := eq_sub_of_add_eq' h11
  have hbracket :
      (1 : Matrix α α R) - Uᵀ * AT - A * U - A * (1 - U * Uᵀ) * AT = 0 := by
    have h1 : (1 : Matrix α α R) = A * ((1 + U) * (1 + Uᵀ)) * AT := by
      rw [← Matrix.mul_assoc, hmulL, Matrix.one_mul, hmulRT]
    have h2 : Uᵀ * AT = A * ((1 + U) * Uᵀ) * AT := by
      rw [← Matrix.mul_assoc, hmulL, Matrix.one_mul]
    have h3 : A * U = A * (U * (1 + Uᵀ)) * AT := by
      rw [Matrix.mul_assoc A, Matrix.mul_assoc U, hmulRT, Matrix.mul_one]
    have hpoly :
        (1 + U) * (1 + Uᵀ) - (1 + U) * Uᵀ - U * (1 + Uᵀ) - (1 - U * Uᵀ) =
          (0 : Matrix α α R) := by
      simp only [add_mul, mul_add, one_mul, mul_one]
      abel
    calc (1 : Matrix α α R) - Uᵀ * AT - A * U - A * (1 - U * Uᵀ) * AT
        = A * ((1 + U) * (1 + Uᵀ)) * AT - A * ((1 + U) * Uᵀ) * AT -
            A * (U * (1 + Uᵀ)) * AT - A * (1 - U * Uᵀ) * AT := by
          nth_rw 1 [h1]
          rw [h2, h3]
      _ = A * ((1 + U) * (1 + Uᵀ) - (1 + U) * Uᵀ - U * (1 + Uᵀ) - (1 - U * Uᵀ)) * AT := by
          simp only [mul_sub, sub_mul]
      _ = 0 := by rw [hpoly, Matrix.mul_zero, Matrix.zero_mul]
  rw [Matrix.mem_orthogonalGroup_iff]
  have hYt : (D - W * A * V)ᵀ = Dᵀ - Vᵀ * AT * Wᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hinvT, Matrix.mul_assoc]
  rw [hYt]
  have hfactor :
      (1 - W * Wᵀ) - (-(W * Uᵀ)) * AT * Wᵀ - W * A * (-(U * Wᵀ)) +
          W * A * (1 - U * Uᵀ) * AT * Wᵀ =
        1 - W * ((1 : Matrix α α R) - Uᵀ * AT - A * U - A * (1 - U * Uᵀ) * AT) * Wᵀ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add,
      Matrix.mul_one, Matrix.mul_assoc]
    abel
  calc (D - W * A * V) * (Dᵀ - Vᵀ * AT * Wᵀ)
      = D * Dᵀ - D * (Vᵀ * AT * Wᵀ) - W * A * V * Dᵀ + W * A * V * (Vᵀ * AT * Wᵀ) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub]
        abel
    _ = (1 - W * Wᵀ) - (D * Vᵀ) * AT * Wᵀ - W * A * (V * Dᵀ) +
          W * A * (V * Vᵀ) * AT * Wᵀ := by
        rw [hDD]
        simp only [Matrix.mul_assoc]
    _ = 1 - W * ((1 : Matrix α α R) - Uᵀ * AT - A * U - A * (1 - U * Uᵀ) * AT) * Wᵀ := by
        rw [hDV, hVD, hVV]
        exact hfactor
    _ = 1 := by rw [hbracket, Matrix.mul_zero, Matrix.zero_mul, sub_zero]

/-- **Lemma `ch6:Lem:Reduc` (minus branch)**: if a block matrix `fromBlocks U V W D` is orthogonal
and `1 - U` is nonsingular (`IsUnit (1 - U)`), then `Y₂ = D + W * (1 - U)⁻¹ * V` is orthogonal. -/
theorem orthogonal_schur_sub_of_isUnit {U : Matrix α α R} {V : Matrix α β R}
    {W : Matrix β α R} {D : Matrix β β R}
    (hN : Matrix.fromBlocks U V W D ∈ Matrix.orthogonalGroup (α ⊕ β) R)
    (hU : IsUnit (1 - U)) :
    D + W * (1 - U)⁻¹ * V ∈ Matrix.orthogonalGroup β R := by
  have hN' : Matrix.fromBlocks (-U) (-V) W D ∈ Matrix.orthogonalGroup (α ⊕ β) R := by
    have hNNt := (Matrix.mem_orthogonalGroup_iff _ _).mp hN
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one] at hNNt
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      ← Matrix.fromBlocks_one]
    have h11 : U * Uᵀ + V * Vᵀ = 1 := by
      ext i j; simpa using congr_fun (congr_fun hNNt (.inl i)) (.inl j)
    have h12 : U * Wᵀ + V * Dᵀ = 0 := by
      ext i j; simpa using congr_fun (congr_fun hNNt (.inl i)) (.inr j)
    have h21 : W * Uᵀ + D * Vᵀ = 0 := by
      ext i j; simpa using congr_fun (congr_fun hNNt (.inr i)) (.inl j)
    have h22 : W * Wᵀ + D * Dᵀ = 1 := by
      ext i j; simpa using congr_fun (congr_fun hNNt (.inr i)) (.inr j)
    simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, h11, h22]
    have h12' : -(U * Wᵀ) + -(V * Dᵀ) = 0 := by rw [← neg_add, h12, neg_zero]
    have h21' : -(W * Uᵀ) + -(D * Vᵀ) = 0 := by rw [← neg_add, h21, neg_zero]
    rw [h12', h21']
  have hU' : IsUnit (1 + (-U)) := by simpa [sub_eq_add_neg] using hU
  have horth := orthogonal_schur_add_of_isUnit hN' hU'
  simpa [sub_eq_add_neg, Matrix.mul_neg] using horth

/-- Counterexample clarifying Lemma `ch6:Lem:Reduc`: for the orthogonal block matrix `I₂` with
`U = [1]`, `1 + U` is nonsingular while `1 - U = 0` is singular. -/
theorem not_both_schur_invertible_counterexample :
    let U : Matrix (Fin 1) (Fin 1) ℝ := 1
    let V : Matrix (Fin 1) (Fin 1) ℝ := 0
    let W : Matrix (Fin 1) (Fin 1) ℝ := 0
    let D : Matrix (Fin 1) (Fin 1) ℝ := 1
    Matrix.fromBlocks U V W D ∈ Matrix.orthogonalGroup (Fin 1 ⊕ Fin 1) ℝ ∧
      IsUnit (1 + U) ∧ ¬ IsUnit (1 - U) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.fromBlocks_one]
    exact one_mem _
  · rw [Matrix.isUnit_iff_isUnit_det]
    have h : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1).det = 2 := by
      simp; norm_num
    rw [h]
    exact isUnit_iff_ne_zero.mpr two_ne_zero
  · rw [sub_self, Matrix.isUnit_iff_isUnit_det]
    simp

end LemmaReduc

/-! ### Lemma `ch6:lemma:inverse`: Closed-Form Inverses for Quadratic and Cubic Matrices -/

section LemmaInverse

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem matrix_isUnit_of_mul_eq_one {A B : Matrix n n ℝ} (h : A * B = 1) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h0
  have h1 : A.det * B.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

/-- **Lemma `ch6:lemma:inverse`, part 1 (unfactored form)**: if `X ^ 2 = κ • 1 + γ • X`,
`α ≠ 0`, and `α ^ 2 + γ * α - κ ≠ 0`, then `1 + α⁻¹ • X` is invertible with right inverse
`(α / (α ^ 2 + γ * α - κ)) • ((α + γ) • 1 - X)`. -/
theorem mul_inv_formula_of_sq {κ γ α : ℝ} {X : Matrix n n ℝ}
    (hX : X ^ 2 = κ • (1 : Matrix n n ℝ) + γ • X)
    (hα : α ≠ 0) (hd : α ^ 2 + γ * α - κ ≠ 0) :
    (1 + α⁻¹ • X) * ((α / (α ^ 2 + γ * α - κ)) • ((α + γ) • (1 : Matrix n n ℝ) - X)) = 1 := by
  have hprod : (α • (1 : Matrix n n ℝ) + X) * ((α + γ) • (1 : Matrix n n ℝ) - X) =
      (α ^ 2 + γ * α - κ) • (1 : Matrix n n ℝ) := by
    calc (α • (1 : Matrix n n ℝ) + X) * ((α + γ) • (1 : Matrix n n ℝ) - X)
        = (α * (α + γ)) • (1 : Matrix n n ℝ) + γ • X - X ^ 2 := by
          simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, pow_two]
          ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul]
          ring
      _ = (α * (α + γ)) • (1 : Matrix n n ℝ) + γ • X - (κ • 1 + γ • X) := by rw [hX]
      _ = (α ^ 2 + γ * α - κ) • (1 : Matrix n n ℝ) := by
          ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul]
          ring
  have hscale : (1 + α⁻¹ • X) = α⁻¹ • (α • (1 : Matrix n n ℝ) + X) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hα, one_smul]
  rw [hscale, smul_mul_assoc, mul_smul_comm, hprod, smul_smul, smul_smul]
  have hc : α⁻¹ * (α / (α ^ 2 + γ * α - κ)) * (α ^ 2 + γ * α - κ) = 1 := by
    rw [mul_assoc, div_mul_cancel₀ _ hd, inv_mul_cancel₀ hα]
  rw [hc, one_smul]

/-- **Lemma `ch6:lemma:inverse`, part 1 (invertibility)**. -/
theorem isUnit_one_add_inv_smul_of_sq {κ γ α : ℝ} {X : Matrix n n ℝ}
    (hX : X ^ 2 = κ • (1 : Matrix n n ℝ) + γ • X)
    (hα : α ≠ 0) (hd : α ^ 2 + γ * α - κ ≠ 0) :
    IsUnit (1 + α⁻¹ • X) :=
  matrix_isUnit_of_mul_eq_one (mul_inv_formula_of_sq hX hα hd)

/-- **Lemma `ch6:lemma:inverse`, part 1 (explicit inverse, unfactored form)**: avoids any
spurious division by `α + γ`. -/
theorem inv_one_add_inv_smul_of_sq {κ γ α : ℝ} {X : Matrix n n ℝ}
    (hX : X ^ 2 = κ • (1 : Matrix n n ℝ) + γ • X)
    (hα : α ≠ 0) (hd : α ^ 2 + γ * α - κ ≠ 0) :
    (1 + α⁻¹ • X)⁻¹ =
      (α / (α ^ 2 + γ * α - κ)) • ((α + γ) • (1 : Matrix n n ℝ) - X) :=
  Matrix.inv_eq_right_inv (mul_inv_formula_of_sq hX hα hd)

/-- **Lemma `ch6:lemma:inverse`, part 1 (factored form)**: matches the displayed expression in
Lemma `ch6:lemma:inverse`(1) under the side condition `α + γ ≠ 0`. -/
theorem inv_one_add_inv_smul_of_sq_factored {κ γ α : ℝ} {X : Matrix n n ℝ}
    (hX : X ^ 2 = κ • (1 : Matrix n n ℝ) + γ • X)
    (hα : α ≠ 0) (hd : α ^ 2 + γ * α - κ ≠ 0) (hαγ : α + γ ≠ 0) :
    (1 + α⁻¹ • X)⁻¹ =
      (α * (α + γ) / (α ^ 2 + γ * α - κ)) • ((1 : Matrix n n ℝ) - (α + γ)⁻¹ • X) := by
  rw [inv_one_add_inv_smul_of_sq hX hα hd]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
  field_simp

/-- Witness showing the auxiliary denominator `α + γ` in the factored form of
Lemma `ch6:lemma:inverse`(1) can vanish while `α ≠ 0` and `α ^ 2 + γ * α - κ ≠ 0`, causing
the factored RHS (under totalized division) to disagree with the true inverse. -/
theorem lemma_inverse_sq_factored_vanishing_witness :
    let X : Matrix (Fin 1) (Fin 1) ℝ := (Real.sqrt 2 - 1) • 1
    let κ : ℝ := 1
    let γ : ℝ := -2
    let α : ℝ := 2
    X ^ 2 = κ • 1 + γ • X ∧ α ≠ 0 ∧ α ^ 2 + γ * α - κ ≠ 0 ∧ α + γ = 0 ∧
      (1 + α⁻¹ • X)⁻¹ ≠
        (α * (α + γ) / (α ^ 2 + γ * α - κ)) • ((1 : Matrix (Fin 1) (Fin 1) ℝ) -
          (α + γ)⁻¹ • X) := by
  intro X κ γ α
  have hX : X ^ 2 = κ • 1 + γ • X := by
    ext i j
    fin_cases i; fin_cases j
    simp only [X, κ, γ, pow_two, Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, Fintype.sum_unique, Fin.default_eq_zero, Fin.isValue, Fin.mk_zero,
      ↓reduceIte, smul_eq_mul, mul_one]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hα : α ≠ 0 := by norm_num [α]
  have hd : α ^ 2 + γ * α - κ ≠ 0 := by norm_num [α, γ, κ]
  have hαγ : α + γ = 0 := by norm_num [α, γ]
  refine ⟨hX, hα, hd, hαγ, ?_⟩
  rw [inv_one_add_inv_smul_of_sq hX hα hd, hαγ]
  intro heq
  have h00 := congr_fun (congr_fun heq 0) 0
  simp only [X, α, γ, κ, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, ↓reduceIte,
    smul_eq_mul, mul_one, mul_zero, zero_div, zero_mul, zero_sub] at h00
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  nlinarith

/-- **Lemma `ch6:lemma:inverse`, part 2 (unfactored form)**: if
`X ^ 3 = κ • 1 + γ • X + ϑ • X ^ 2`, `α ≠ 0`, and `α ^ 3 + ϑ * α ^ 2 - γ * α + κ ≠ 0`, then
`(1 + α⁻¹ • X) * ((α / (α ^ 3 + ϑ * α ^ 2 - γ * α + κ)) •
  ((α * (α + ϑ) - γ) • 1 - (α + ϑ) • X + X ^ 2)) = 1`. -/
theorem mul_inv_formula_of_cube {κ γ ϑ α : ℝ} {X : Matrix n n ℝ}
    (hX : X ^ 3 = κ • (1 : Matrix n n ℝ) + γ • X + ϑ • X ^ 2)
    (hα : α ≠ 0) (hd : α ^ 3 + ϑ * α ^ 2 - γ * α + κ ≠ 0) :
    (1 + α⁻¹ • X) *
      ((α / (α ^ 3 + ϑ * α ^ 2 - γ * α + κ)) •
        ((α * (α + ϑ) - γ) • (1 : Matrix n n ℝ) - (α + ϑ) • X + X ^ 2)) = 1 := by
  have hprod :
      (α • (1 : Matrix n n ℝ) + X) *
        ((α * (α + ϑ) - γ) • (1 : Matrix n n ℝ) - (α + ϑ) • X + X ^ 2) =
      (α ^ 3 + ϑ * α ^ 2 - γ * α + κ) • (1 : Matrix n n ℝ) := by
    have hX3 : X * X ^ 2 = X ^ 3 := by rw [← pow_succ']
    have hX2 : X * X = X ^ 2 := by rw [pow_two]
    calc (α • (1 : Matrix n n ℝ) + X) *
            ((α * (α + ϑ) - γ) • (1 : Matrix n n ℝ) - (α + ϑ) • X + X ^ 2)
        = (α * (α * (α + ϑ) - γ)) • (1 : Matrix n n ℝ) - γ • X - ϑ • X ^ 2 + X ^ 3 := by
          simp only [add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
            hX2, hX3]
          ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul]
          ring
      _ = (α * (α * (α + ϑ) - γ)) • (1 : Matrix n n ℝ) - γ • X - ϑ • X ^ 2 +
            (κ • 1 + γ • X + ϑ • X ^ 2) := by rw [hX]
      _ = (α ^ 3 + ϑ * α ^ 2 - γ * α + κ) • (1 : Matrix n n ℝ) := by
          ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul]
          ring
  have hscale : (1 + α⁻¹ • X) = α⁻¹ • (α • (1 : Matrix n n ℝ) + X) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hα, one_smul]
  rw [hscale, smul_mul_assoc, mul_smul_comm, hprod, smul_smul, smul_smul]
  have hc : α⁻¹ * (α / (α ^ 3 + ϑ * α ^ 2 - γ * α + κ)) *
      (α ^ 3 + ϑ * α ^ 2 - γ * α + κ) = 1 := by
    rw [mul_assoc, div_mul_cancel₀ _ hd, inv_mul_cancel₀ hα]
  rw [hc, one_smul]

/-- **Lemma `ch6:lemma:inverse`, part 2 (invertibility)**. -/
theorem isUnit_one_add_inv_smul_of_cube {κ γ ϑ α : ℝ} {X : Matrix n n ℝ}
    (hX : X ^ 3 = κ • (1 : Matrix n n ℝ) + γ • X + ϑ • X ^ 2)
    (hα : α ≠ 0) (hd : α ^ 3 + ϑ * α ^ 2 - γ * α + κ ≠ 0) :
    IsUnit (1 + α⁻¹ • X) :=
  matrix_isUnit_of_mul_eq_one (mul_inv_formula_of_cube hX hα hd)

/-- **Lemma `ch6:lemma:inverse`, part 2 (explicit inverse, unfactored form)**: avoids any
spurious division by `α * (α + ϑ) - γ`. -/
theorem inv_one_add_inv_smul_of_cube {κ γ ϑ α : ℝ} {X : Matrix n n ℝ}
    (hX : X ^ 3 = κ • (1 : Matrix n n ℝ) + γ • X + ϑ • X ^ 2)
    (hα : α ≠ 0) (hd : α ^ 3 + ϑ * α ^ 2 - γ * α + κ ≠ 0) :
    (1 + α⁻¹ • X)⁻¹ =
      (α / (α ^ 3 + ϑ * α ^ 2 - γ * α + κ)) •
        ((α * (α + ϑ) - γ) • (1 : Matrix n n ℝ) - (α + ϑ) • X + X ^ 2) :=
  Matrix.inv_eq_right_inv (mul_inv_formula_of_cube hX hα hd)

/-- **Lemma `ch6:lemma:inverse`, part 2 (factored form)**: matches the displayed expression in
Lemma `ch6:lemma:inverse`(2) under the side condition `α * (α + ϑ) - γ ≠ 0`. -/
theorem inv_one_add_inv_smul_of_cube_factored {κ γ ϑ α : ℝ} {X : Matrix n n ℝ}
    (hX : X ^ 3 = κ • (1 : Matrix n n ℝ) + γ • X + ϑ • X ^ 2)
    (hα : α ≠ 0) (hd : α ^ 3 + ϑ * α ^ 2 - γ * α + κ ≠ 0)
    (hd' : α * (α + ϑ) - γ ≠ 0) :
    (1 + α⁻¹ • X)⁻¹ =
      (α * (α * (α + ϑ) - γ) / (α ^ 3 + ϑ * α ^ 2 - γ * α + κ)) •
        ((1 : Matrix n n ℝ) - ((α + ϑ) / (α * (α + ϑ) - γ)) • X +
          (α * (α + ϑ) - γ)⁻¹ • X ^ 2) := by
  rw [inv_one_add_inv_smul_of_cube hX hα hd]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
  field_simp

/-- Witness showing the auxiliary denominator `α * (α + ϑ) - γ` in the factored form of
Lemma `ch6:lemma:inverse`(2) can vanish while `α ≠ 0` and `α ^ 3 + ϑ * α ^ 2 - γ * α + κ ≠ 0`,
causing the factored RHS (under totalized division) to disagree with the true inverse. -/
theorem lemma_inverse_cube_factored_vanishing_witness :
    let X : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        if (i, j) = (0, 2) ∨ (i, j) = (1, 0) ∨ (i, j) = (1, 2) ∨ (i, j) = (2, 1) then 1 else 0
    let κ : ℝ := 1
    let γ : ℝ := 1
    let ϑ : ℝ := 0
    let α : ℝ := 1
    X ^ 3 = κ • 1 + γ • X + ϑ • X ^ 2 ∧ α ≠ 0 ∧ α ^ 3 + ϑ * α ^ 2 - γ * α + κ ≠ 0 ∧
      α * (α + ϑ) - γ = 0 ∧
      (1 + α⁻¹ • X)⁻¹ ≠
        (α * (α * (α + ϑ) - γ) / (α ^ 3 + ϑ * α ^ 2 - γ * α + κ)) •
          ((1 : Matrix (Fin 3) (Fin 3) ℝ) -
            ((α + ϑ) / (α * (α + ϑ) - γ)) • X + (α * (α + ϑ) - γ)⁻¹ • X ^ 2) := by
  intro X κ γ ϑ α
  have hX : X ^ 3 = κ • 1 + γ • X + ϑ • X ^ 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, κ, γ, ϑ, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
  have hα : α ≠ 0 := by norm_num [α]
  have hd : α ^ 3 + ϑ * α ^ 2 - γ * α + κ ≠ 0 := by norm_num [α, γ, ϑ, κ]
  have hd' : α * (α + ϑ) - γ = 0 := by norm_num [α, γ, ϑ]
  refine ⟨hX, hα, hd, hd', ?_⟩
  rw [inv_one_add_inv_smul_of_cube hX hα hd, hd']
  intro heq
  have h01 := congr_fun (congr_fun heq 0) 1
  simp [X, α, γ, ϑ, κ, pow_two, Matrix.mul_apply] at h01

end LemmaInverse

/-! ### Theorem `ch6:th:ReducH`: General `ε`-Hadamard Matrix Reduction for `t < √n` -/

section TheoremReducH

/-- Equivalence splitting `Fin (4 * n)` into the leading `t` indices and remaining `4 * n - t`
indices when `t ≤ 4 * n`. -/
def splitBlockEquiv {n t : ℕ} (ht : t ≤ 4 * n) : Fin t ⊕ Fin (4 * n - t) ≃ Fin (4 * n) :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ht))

@[simp]
theorem splitBlockEquiv_inl_val {n t : ℕ} (ht : t ≤ 4 * n) (i : Fin t) :
    (splitBlockEquiv ht (.inl i) : Fin (4 * n)).val = i.val := by
  simp [splitBlockEquiv]

@[simp]
theorem splitBlockEquiv_inr_val {n t : ℕ} (ht : t ≤ 4 * n) (j : Fin (4 * n - t)) :
    (splitBlockEquiv ht (.inr j) : Fin (4 * n)).val = t + j.val := by
  simp [splitBlockEquiv]

/-- Top-left `t × t` unscaled block `U` of an integer matrix `H` of size `4 * n`. -/
def blockU {n t : ℕ} (ht : t ≤ 4 * n) (H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ) :
    Matrix (Fin t) (Fin t) ℝ :=
  Matrix.of fun i j ↦ (H (splitBlockEquiv ht (.inl i)) (splitBlockEquiv ht (.inl j)) : ℝ)

@[simp]
theorem blockU_apply {n t : ℕ} (ht : t ≤ 4 * n) (H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ)
    (i j : Fin t) :
    blockU ht H i j = (H (splitBlockEquiv ht (.inl i)) (splitBlockEquiv ht (.inl j)) : ℝ) := by
  rfl

/-- Top-right `t × (4n - t)` unscaled block `V` of `H`. -/
def blockV {n t : ℕ} (ht : t ≤ 4 * n) (H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ) :
    Matrix (Fin t) (Fin (4 * n - t)) ℝ :=
  Matrix.of fun i j ↦ (H (splitBlockEquiv ht (.inl i)) (splitBlockEquiv ht (.inr j)) : ℝ)

@[simp]
theorem blockV_apply {n t : ℕ} (ht : t ≤ 4 * n) (H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ)
    (i : Fin t) (j : Fin (4 * n - t)) :
    blockV ht H i j = (H (splitBlockEquiv ht (.inl i)) (splitBlockEquiv ht (.inr j)) : ℝ) := by
  rfl

/-- Bottom-left `(4n - t) × t` unscaled block `W` of `H`. -/
def blockW {n t : ℕ} (ht : t ≤ 4 * n) (H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ) :
    Matrix (Fin (4 * n - t)) (Fin t) ℝ :=
  Matrix.of fun i j ↦ (H (splitBlockEquiv ht (.inr i)) (splitBlockEquiv ht (.inl j)) : ℝ)

@[simp]
theorem blockW_apply {n t : ℕ} (ht : t ≤ 4 * n) (H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ)
    (i : Fin (4 * n - t)) (j : Fin t) :
    blockW ht H i j = (H (splitBlockEquiv ht (.inr i)) (splitBlockEquiv ht (.inl j)) : ℝ) := by
  rfl

/-- Bottom-right `(4n - t) × (4n - t)` unscaled block `D` of `H`. -/
def blockD {n t : ℕ} (ht : t ≤ 4 * n) (H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ) :
    Matrix (Fin (4 * n - t)) (Fin (4 * n - t)) ℝ :=
  Matrix.of fun i j ↦ (H (splitBlockEquiv ht (.inr i)) (splitBlockEquiv ht (.inr j)) : ℝ)

@[simp]
theorem blockD_apply {n t : ℕ} (ht : t ≤ 4 * n) (H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ)
    (i j : Fin (4 * n - t)) :
    blockD ht H i j = (H (splitBlockEquiv ht (.inr i)) (splitBlockEquiv ht (.inr j)) : ℝ) := by
  rfl

/-- The scaled block partition of a `4n × 4n` Hadamard matrix is orthogonal on
`Fin t ⊕ Fin (4 * n - t)`. -/
theorem scaled_fromBlocks_mem_orthogonalGroup {n t : ℕ} (hn : 0 < n) (ht : t ≤ 4 * n)
    {H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ} (hH : H.IsHadamard) :
    let s : ℝ := Real.sqrt (4 * n : ℕ)
    Matrix.fromBlocks (s⁻¹ • blockU ht H) (s⁻¹ • blockV ht H)
      (s⁻¹ • blockW ht H) (s⁻¹ • blockD ht H) ∈
      Matrix.orthogonalGroup (Fin t ⊕ Fin (4 * n - t)) ℝ := by
  intro s
  have h4n : 0 < 4 * n := by omega
  have hO := (isEpsHadamard_zero_of_isHadamard h4n hH).mem_orthogonalGroup
  have hsub : Matrix.fromBlocks (s⁻¹ • blockU ht H) (s⁻¹ • blockV ht H)
      (s⁻¹ • blockW ht H) (s⁻¹ • blockD ht H) =
      ((Real.sqrt (4 * n : ℕ))⁻¹ • H.map (Int.cast : ℤ → ℝ)).submatrix
        (splitBlockEquiv ht) (splitBlockEquiv ht) := by
    ext x y
    cases x <;> cases y <;> simp [s, blockU, blockV, blockW, blockD]
  rw [hsub]
  exact Matrix.submatrix_equiv_mem_unitary.mpr hO

/-- Reduced matrix `Y₁ = D̃ - W̃ * (1 + Ũ)⁻¹ * Ṽ` of order `4n - t` (Theorem `ch6:th:ReducH`). -/
noncomputable def hadamardReductionY₁ {n t : ℕ} (ht : t ≤ 4 * n)
    (H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ) :
    Matrix (Fin (4 * n - t)) (Fin (4 * n - t)) ℝ :=
  let s : ℝ := Real.sqrt (4 * n : ℕ)
  s⁻¹ • blockD ht H -
    (s⁻¹ • blockW ht H) * (1 + s⁻¹ • blockU ht H)⁻¹ * (s⁻¹ • blockV ht H)

/-- Expansion of `hadamardReductionY₁` in terms of the scaled blocks `U, V, W, D`. -/
theorem hadamardReductionY₁_eq {n t : ℕ} (ht : t ≤ 4 * n)
    (H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ) :
    hadamardReductionY₁ ht H =
      (Real.sqrt (4 * n : ℕ))⁻¹ • blockD ht H -
        ((Real.sqrt (4 * n : ℕ))⁻¹ • blockW ht H) *
          (1 + (Real.sqrt (4 * n : ℕ))⁻¹ • blockU ht H)⁻¹ *
          ((Real.sqrt (4 * n : ℕ))⁻¹ • blockV ht H) := by
  rfl

/-- Reduced matrix `Y₂ = D̃ + W̃ * (1 - Ũ)⁻¹ * Ṽ` of order `4n - t` (Theorem `ch6:th:ReducH`). -/
noncomputable def hadamardReductionY₂ {n t : ℕ} (ht : t ≤ 4 * n)
    (H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ) :
    Matrix (Fin (4 * n - t)) (Fin (4 * n - t)) ℝ :=
  let s : ℝ := Real.sqrt (4 * n : ℕ)
  s⁻¹ • blockD ht H +
    (s⁻¹ • blockW ht H) * (1 - s⁻¹ • blockU ht H)⁻¹ * (s⁻¹ • blockV ht H)

/-- Expansion of `hadamardReductionY₂` in terms of the scaled blocks `U, V, W, D`. -/
theorem hadamardReductionY₂_eq {n t : ℕ} (ht : t ≤ 4 * n)
    (H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ) :
    hadamardReductionY₂ ht H =
      (Real.sqrt (4 * n : ℕ))⁻¹ • blockD ht H +
        ((Real.sqrt (4 * n : ℕ))⁻¹ • blockW ht H) *
          (1 - (Real.sqrt (4 * n : ℕ))⁻¹ • blockU ht H)⁻¹ *
          ((Real.sqrt (4 * n : ℕ))⁻¹ • blockV ht H) := by
  rfl

private theorem abs_pow_le_of_abs_le {t : ℕ} {A : Matrix (Fin t) (Fin t) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hA : ∀ i j, |A i j| ≤ c) :
    ∀ r : ℕ, ∀ i j : Fin t, |(A ^ (r + 1)) i j| ≤ (t : ℝ) ^ r * c ^ (r + 1) := by
  intro r
  induction r with
  | zero =>
    intro i j
    simpa using hA i j
  | succ r ih =>
    intro i j
    rw [pow_succ]
    calc |(A ^ (r + 1) * A) i j|
        = |∑ x : Fin t, (A ^ (r + 1)) i x * A x j| := by rw [Matrix.mul_apply]
      _ ≤ ∑ x : Fin t, |(A ^ (r + 1)) i x * A x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : Fin t, ((t : ℝ) ^ r * c ^ (r + 1)) * c := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (ih i x) (hA x j) (abs_nonneg _) (by positivity)
      _ = (t : ℝ) ^ (r + 1) * c ^ (r + 1 + 1) := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          ring

private theorem abs_mul_pow_mul_le {t k : ℕ} {A : Matrix (Fin t) (Fin t) ℝ}
    {W : Matrix (Fin k) (Fin t) ℝ} {V : Matrix (Fin t) (Fin k) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hA : ∀ i j, |A i j| ≤ c)
    (hW : ∀ i j, |W i j| ≤ c) (hV : ∀ i j, |V i j| ≤ c)
    (r : ℕ) (i j : Fin k) :
    |(W * A ^ r * V) i j| ≤ c * ((t : ℝ) * c) ^ (r + 1) := by
  cases r with
  | zero =>
    rw [pow_zero, Matrix.mul_one, pow_one]
    calc |(W * V) i j| = |∑ x : Fin t, W i x * V x j| := by rw [Matrix.mul_apply]
      _ ≤ ∑ x : Fin t, |W i x * V x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : Fin t, c * c := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (hW i x) (hV x j) (abs_nonneg _) hc
      _ = c * ((t : ℝ) * c) := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          ring
  | succ r =>
    have hpow := abs_pow_le_of_abs_le hc hA r
    calc |(W * A ^ (r + 1) * V) i j|
        = |∑ x : Fin t, (∑ y : Fin t, W i y * (A ^ (r + 1)) y x) * V x j| := by
          simp only [Matrix.mul_apply]
      _ ≤ ∑ x : Fin t, |(∑ y : Fin t, W i y * (A ^ (r + 1)) y x) * V x j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : Fin t, ((t : ℝ) * (c * ((t : ℝ) ^ r * c ^ (r + 1)))) * c := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul ?_ (hV x j) (abs_nonneg _) (by positivity)
          calc |∑ y : Fin t, W i y * (A ^ (r + 1)) y x|
              ≤ ∑ y : Fin t, |W i y * (A ^ (r + 1)) y x| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _y : Fin t, c * ((t : ℝ) ^ r * c ^ (r + 1)) := by
                refine Finset.sum_le_sum fun y _ ↦ ?_
                rw [abs_mul]
                exact mul_le_mul (hW i y) (hpow y x) (abs_nonneg _) hc
            _ = (t : ℝ) * (c * ((t : ℝ) ^ r * c ^ (r + 1))) := by
                simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = c * ((t : ℝ) * c) ^ (r + 1 + 1) := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_pow]
          ring

/-- Neumann-series invertibility and bilinear entry bound for `(1 - A)⁻¹` whenever every entry of
`A`, `W`, `V` has absolute value at most `c` and `t * c < 1`. -/
private theorem neumann_isUnit_and_bound {t k : ℕ} {A : Matrix (Fin t) (Fin t) ℝ}
    {W : Matrix (Fin k) (Fin t) ℝ} {V : Matrix (Fin t) (Fin k) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (htc : (t : ℝ) * c < 1)
    (hA : ∀ i j, |A i j| ≤ c) (hW : ∀ i j, |W i j| ≤ c) (hV : ∀ i j, |V i j| ≤ c) :
    IsUnit (1 - A) ∧
      ∀ i j : Fin k, |(W * (1 - A)⁻¹ * V) i j| ≤ c * ((t : ℝ) * c / (1 - (t : ℝ) * c)) := by
  have htc0 : 0 ≤ (t : ℝ) * c := by positivity
  have hgeom : Summable fun r : ℕ ↦ ((t : ℝ) * c) ^ r :=
    summable_geometric_of_lt_one htc0 htc
  have hpow_summ : ∀ a b : Fin t, Summable fun r : ℕ ↦ (A ^ r) a b := by
    intro a b
    rw [← summable_nat_add_iff 1]
    refine Summable.of_norm_bounded (g := fun r ↦ c * ((t : ℝ) * c) ^ r)
      (hgeom.mul_left c) fun r ↦ ?_
    rw [Real.norm_eq_abs]
    calc |(A ^ (r + 1)) a b| ≤ (t : ℝ) ^ r * c ^ (r + 1) := abs_pow_le_of_abs_le hc hA r a b
      _ = c * ((t : ℝ) * c) ^ r := by rw [mul_pow]; ring
  let S : Matrix (Fin t) (Fin t) ℝ := Matrix.of fun a b ↦ ∑' r : ℕ, (A ^ r) a b
  have hmul : (1 - A) * S = 1 := by
    ext a b
    rw [Matrix.mul_apply]
    have hterm : ∀ x : Fin t,
        (1 - A) a x * S x b = ∑' r : ℕ, (1 - A) a x * (A ^ r) x b := fun x ↦ by
      simp only [S, Matrix.of_apply, tsum_mul_left]
    simp_rw [hterm]
    rw [← Summable.tsum_finsetSum (fun x _ ↦ (hpow_summ x b).mul_left ((1 - A) a x))]
    have htele : ∀ r : ℕ,
        (∑ x : Fin t, (1 - A) a x * (A ^ r) x b) = (A ^ r) a b - (A ^ (r + 1)) a b := fun r ↦ by
      rw [← Matrix.mul_apply, sub_mul, Matrix.one_mul, ← pow_succ', Matrix.sub_apply]
    simp_rw [htele]
    have hsum1 : Summable fun r : ℕ ↦ (A ^ (r + 1)) a b :=
      (summable_nat_add_iff 1).mpr (hpow_summ a b)
    rw [Summable.tsum_sub (hpow_summ a b) hsum1,
      Summable.tsum_eq_zero_add (hpow_summ a b), pow_zero]
    ring
  have hunit : IsUnit (1 - A) := matrix_isUnit_of_mul_eq_one hmul
  have hinv : (1 - A)⁻¹ = S := Matrix.inv_eq_right_inv hmul
  refine ⟨hunit, fun i j ↦ ?_⟩
  rw [hinv]
  have hWav : (W * S * V) i j = ∑' r : ℕ, (W * A ^ r * V) i j := by
    have hstep1 : ∀ x : Fin t, (W * S) i x = ∑' r : ℕ, (W * A ^ r) i x := fun x ↦ by
      rw [Matrix.mul_apply]
      have h1 : ∀ y : Fin t, W i y * S y x = ∑' r : ℕ, W i y * (A ^ r) y x := fun y ↦ by
        simp only [S, Matrix.of_apply, tsum_mul_left]
      simp_rw [h1]
      rw [← Summable.tsum_finsetSum (fun y _ ↦ (hpow_summ y x).mul_left (W i y))]
      congr 1
    have hsumW : ∀ x : Fin t, Summable fun r : ℕ ↦ (W * A ^ r) i x := fun x ↦ by
      have heq : (fun r : ℕ ↦ (W * A ^ r) i x) =
          fun r ↦ ∑ y : Fin t, W i y * (A ^ r) y x := by
        ext r; rw [Matrix.mul_apply]
      rw [heq]
      exact summable_sum fun y _ ↦ (hpow_summ y x).mul_left (W i y)
    rw [Matrix.mul_apply]
    have h2 : ∀ x : Fin t, (W * S) i x * V x j = ∑' r : ℕ, (W * A ^ r) i x * V x j :=
      fun x ↦ by rw [hstep1 x, tsum_mul_right]
    simp_rw [h2]
    rw [← Summable.tsum_finsetSum (fun x _ ↦ (hsumW x).mul_right (V x j))]
    congr 1
  rw [hWav]
  have hmaj_sum : Summable fun r : ℕ ↦ c * ((t : ℝ) * c) ^ (r + 1) := by
    have heq : (fun r : ℕ ↦ c * ((t : ℝ) * c) ^ (r + 1)) =
        fun r ↦ (c * ((t : ℝ) * c)) * ((t : ℝ) * c) ^ r := by
      ext r; rw [pow_succ]; ring
    rw [heq]
    exact hgeom.mul_left _
  have habs_summ : Summable fun r : ℕ ↦ |(W * A ^ r * V) i j| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun r ↦ abs_mul_pow_mul_le hc hA hW hV r i j) hmaj_sum
  have htsum_eq : (∑' r : ℕ, c * ((t : ℝ) * c) ^ (r + 1)) =
      c * ((t : ℝ) * c / (1 - (t : ℝ) * c)) := by
    have heq : (fun r : ℕ ↦ c * ((t : ℝ) * c) ^ (r + 1)) =
        fun r ↦ (c * ((t : ℝ) * c)) * ((t : ℝ) * c) ^ r := by
      ext r; rw [pow_succ]; ring
    rw [heq, tsum_mul_left, (hasSum_geometric_of_lt_one htc0 htc).tsum_eq]
    ring
  have hnorm_le : |∑' r : ℕ, (W * A ^ r * V) i j| ≤ ∑' r : ℕ, |(W * A ^ r * V) i j| := by
    have h := norm_tsum_le_tsum_norm (f := fun r : ℕ ↦ (W * A ^ r * V) i j)
      (by simpa only [Real.norm_eq_abs] using habs_summ)
    simpa only [Real.norm_eq_abs] using h
  calc |∑' r : ℕ, (W * A ^ r * V) i j|
      ≤ ∑' r : ℕ, |(W * A ^ r * V) i j| := hnorm_le
    _ ≤ ∑' r : ℕ, c * ((t : ℝ) * c) ^ (r + 1) :=
        Summable.tsum_le_tsum (fun r ↦ abs_mul_pow_mul_le hc hA hW hV r i j)
          habs_summ hmaj_sum
    _ = c * ((t : ℝ) * c / (1 - (t : ℝ) * c)) := htsum_eq

/-- Helper identity `√(4 * n) = 2 * √n`. -/
theorem sqrt_four_mul (n : ℕ) : Real.sqrt (4 * n : ℕ) = 2 * Real.sqrt n := by
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

private theorem nat_lt_four_mul_of_lt_sqrt {n t : ℕ} (hn : 0 < n) (ht : (t : ℝ) < Real.sqrt n) :
    t < 4 * n := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hsqle : Real.sqrt n ≤ (n : ℝ) := by
    have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (by linarith)
    nlinarith
  have hlt : (t : ℝ) < (4 * n : ℕ) := by
    push_cast
    linarith
  exact_mod_cast hlt

private theorem entry_deviation_bounds_of_lt_sqrt {n t : ℕ} (hn : 0 < n)
    (ht : (t : ℝ) < Real.sqrt n) {y : ℝ}
    (hlo : (1 / Real.sqrt (4 * n : ℕ)) * (1 - (t : ℝ) / (Real.sqrt (4 * n : ℕ) - t)) ≤ |y|)
    (hhi : |y| ≤ (1 / Real.sqrt (4 * n : ℕ)) * (1 + (t : ℝ) / (Real.sqrt (4 * n : ℕ) - t))) :
    let k : ℕ := 4 * n - t
    |Real.sqrt k * |y| - 1| < 1 ∧
      |Real.sqrt k * |y| - 1| ≤
        (t : ℝ) / Real.sqrt k + (2 * (t : ℝ) ^ 2 + (t : ℝ) / 2) / k := by
  intro k
  set s : ℝ := Real.sqrt (4 * n : ℕ)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hs_eq : s = 2 * Real.sqrt n := sqrt_four_mul n
  have hs_pos : 0 < s := by linarith
  have h2t_lt_s : 2 * (t : ℝ) < s := by linarith
  have ht_lt_s : (t : ℝ) < s := by linarith [Nat.cast_nonneg (α := ℝ) t]
  have hst_pos : 0 < s - t := by linarith
  have ht_lt_4n : t < 4 * n := nat_lt_four_mul_of_lt_sqrt hn ht
  have hk_real : (k : ℝ) = (4 * n : ℕ) - (t : ℝ) := by
    simp only [k, Nat.cast_sub ht_lt_4n.le]
  have hk_pos_nat : 0 < k := Nat.sub_pos_of_lt ht_lt_4n
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos_nat
  have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hsk_le_s : Real.sqrt k ≤ s := by
    apply Real.sqrt_le_sqrt
    have : k ≤ 4 * n := Nat.sub_le _ _
    exact_mod_cast this
  have hs_sq : s ^ 2 = (4 * n : ℕ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hsk_sq : (Real.sqrt k) ^ 2 = k := Real.sq_sqrt hk_pos.le
  have hupper_strict : Real.sqrt k * |y| - 1 < 1 := by
    have h1 : Real.sqrt k * |y| ≤ Real.sqrt k / (s - t) := by
      have hcomb : (1 / s) * (1 + (t : ℝ) / (s - t)) = 1 / (s - t) := by
        field_simp [hs_pos.ne', hst_pos.ne']
        ring
      calc Real.sqrt k * |y| ≤ Real.sqrt k * ((1 / s) * (1 + (t : ℝ) / (s - t))) :=
            mul_le_mul_of_nonneg_left hhi hsk_pos.le
        _ = Real.sqrt k * (1 / (s - t)) := by rw [hcomb]
        _ = Real.sqrt k / (s - t) := by ring
    have h2 : Real.sqrt k / (s - t) < 2 := by
      rw [div_lt_iff₀ hst_pos]
      linarith
    linarith
  have hlower_strict : 0 < Real.sqrt k * |y| := by
    have hpos_y : 0 < |y| := by
      have h1 : 0 < (1 / s) * (1 - (t : ℝ) / (s - t)) := by
        have hcomb : 1 - (t : ℝ) / (s - t) = (s - 2 * t) / (s - t) := by
          field_simp [hst_pos.ne']
          ring
        rw [hcomb]
        exact mul_pos (one_div_pos.mpr hs_pos) (div_pos (by linarith) hst_pos)
      linarith
    exact mul_pos hsk_pos hpos_y
  have habs_lt_one : |Real.sqrt k * |y| - 1| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have hsk_half : Real.sqrt k / 2 < s - t := by linarith
  have hdiff_t : (t : ℝ) / (s - t) - (t : ℝ) / Real.sqrt k ≤ 2 * (t : ℝ) ^ 2 / k := by
    have hnum : (t : ℝ) * (Real.sqrt k - (s - t)) ≤ (t : ℝ) ^ 2 := by
      have hle : Real.sqrt k - (s - t) ≤ (t : ℝ) := by linarith
      calc (t : ℝ) * (Real.sqrt k - (s - t)) ≤ (t : ℝ) * (t : ℝ) :=
            mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
        _ = (t : ℝ) ^ 2 := (sq _).symm
    calc (t : ℝ) / (s - t) - (t : ℝ) / Real.sqrt k
        = (t : ℝ) * (Real.sqrt k - (s - t)) / ((s - t) * Real.sqrt k) := by
          field_simp [hst_pos.ne', hsk_pos.ne']
      _ ≤ (t : ℝ) ^ 2 / ((s - t) * Real.sqrt k) :=
          div_le_div_of_nonneg_right hnum (mul_pos hst_pos hsk_pos).le
      _ ≤ (t : ℝ) ^ 2 / ((Real.sqrt k / 2) * Real.sqrt k) := by
          apply div_le_div_of_nonneg_left (sq_nonneg _)
            (mul_pos (half_pos hsk_pos) hsk_pos)
          exact mul_le_mul_of_nonneg_right hsk_half.le hsk_pos.le
      _ = 2 * (t : ℝ) ^ 2 / k := by
          have hden : (Real.sqrt k / 2) * Real.sqrt k = (k : ℝ) / 2 := by
            rw [div_mul_eq_mul_div, ← sq, hsk_sq]
          rw [hden]
          field_simp [hk_pos.ne']
  have hdiff_s : 1 - Real.sqrt k / s ≤ (t : ℝ) / (2 * k) := by
    have hs_sub : s - Real.sqrt k = (t : ℝ) / (s + Real.sqrt k) := by
      have hdiff_sq : (s - Real.sqrt k) * (s + Real.sqrt k) = (t : ℝ) := by
        calc (s - Real.sqrt k) * (s + Real.sqrt k) = s ^ 2 - (Real.sqrt k) ^ 2 := by ring
          _ = (t : ℝ) := by rw [hs_sq, hsk_sq, hk_real]; ring
      have hsum_pos : 0 < s + Real.sqrt k := by linarith
      exact eq_div_of_mul_eq hsum_pos.ne' hdiff_sq
    calc 1 - Real.sqrt k / s = (s - Real.sqrt k) / s := by field_simp [hs_pos.ne']
      _ = (t : ℝ) / (s * (s + Real.sqrt k)) := by rw [hs_sub, div_div, mul_comm s]
      _ ≤ (t : ℝ) / (Real.sqrt k * (Real.sqrt k + Real.sqrt k)) := by
          apply div_le_div_of_nonneg_left (Nat.cast_nonneg _)
            (mul_pos hsk_pos (by linarith))
          exact mul_le_mul hsk_le_s (by linarith) (by linarith) hs_pos.le
      _ = (t : ℝ) / (2 * k) := by
          have hden : Real.sqrt k * (Real.sqrt k + Real.sqrt k) = 2 * (k : ℝ) := by
            rw [← two_mul, mul_left_comm, ← sq, hsk_sq]
          rw [hden]
  have hadd : (2 * (t : ℝ) ^ 2 + (t : ℝ) / 2) / k =
      2 * (t : ℝ) ^ 2 / k + (t : ℝ) / (2 * k) := by
    field_simp [hk_pos.ne']
  have hratio : Real.sqrt k / s ≤ 1 := (div_le_one hs_pos).mpr hsk_le_s
  have htdiv_nn : 0 ≤ (t : ℝ) / (s - t) := by positivity
  have hbound_up : Real.sqrt k * |y| - 1 ≤
      (t : ℝ) / Real.sqrt k + (2 * (t : ℝ) ^ 2 + (t : ℝ) / 2) / k := by
    have h2 : Real.sqrt k * |y| ≤ (Real.sqrt k / s) * (1 + (t : ℝ) / (s - t)) := by
      calc Real.sqrt k * |y| ≤ Real.sqrt k * ((1 / s) * (1 + (t : ℝ) / (s - t))) :=
            mul_le_mul_of_nonneg_left hhi hsk_pos.le
        _ = (Real.sqrt k / s) * (1 + (t : ℝ) / (s - t)) := by ring
    have h3 : (Real.sqrt k / s) * (1 + (t : ℝ) / (s - t)) ≤ 1 * (1 + (t : ℝ) / (s - t)) :=
      mul_le_mul_of_nonneg_right hratio (by linarith)
    have htnonneg : 0 ≤ (t : ℝ) / (2 * k) := by positivity
    linarith
  have hbound_lo : 1 - Real.sqrt k * |y| ≤
      (t : ℝ) / Real.sqrt k + (2 * (t : ℝ) ^ 2 + (t : ℝ) / 2) / k := by
    have h1 : (Real.sqrt k / s) * (1 - (t : ℝ) / (s - t)) ≤ Real.sqrt k * |y| := by
      calc (Real.sqrt k / s) * (1 - (t : ℝ) / (s - t))
          = Real.sqrt k * ((1 / s) * (1 - (t : ℝ) / (s - t))) := by ring
        _ ≤ Real.sqrt k * |y| := mul_le_mul_of_nonneg_left hlo hsk_pos.le
    have hmul : (Real.sqrt k / s) * ((t : ℝ) / (s - t)) ≤ 1 * ((t : ℝ) / (s - t)) :=
      mul_le_mul_of_nonneg_right hratio htdiv_nn
    linarith
  refine ⟨habs_lt_one, ?_⟩
  rw [abs_le]
  constructor <;> linarith

/-- **Theorem `ch6:th:ReducH` (`Y₁` branch)**: given any `4n × 4n` real Hadamard matrix `H`
(`n ≥ 1`) and `t < √n`, the Schur-reduced matrix `Y₁ = hadamardReductionY₁ ht H` of order
`k = 4n - t` is orthogonal, satisfies the two-sided entry bounds
`(1 / √(4n)) * (1 - t / (√(4n) - t)) ≤ |Y₁ i j| ≤ (1 / √(4n)) * (1 + t / (√(4n) - t))`,
and is an `ε`-Hadamard matrix with `hadamardDeviation Y₁ < 1` and
`hadamardDeviation Y₁ ≤ t / √k + (2 * t ^ 2 + t / 2) / k`. -/
theorem epsHadamard_reduction_Y₁ {n t : ℕ} (hn : 0 < n) (ht : (t : ℝ) < Real.sqrt n)
    (htle : t ≤ 4 * n) {H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ} (hH : H.IsHadamard) :
    let Y := hadamardReductionY₁ htle H
    let k := 4 * n - t
    Y ∈ Matrix.orthogonalGroup (Fin k) ℝ ∧
      (∀ i j : Fin k,
        (1 / Real.sqrt (4 * n : ℕ)) * (1 - (t : ℝ) / (Real.sqrt (4 * n : ℕ) - t)) ≤ |Y i j| ∧
        |Y i j| ≤ (1 / Real.sqrt (4 * n : ℕ)) * (1 + (t : ℝ) / (Real.sqrt (4 * n : ℕ) - t))) ∧
      IsEpsHadamard Y (hadamardDeviation Y) ∧
      hadamardDeviation Y < 1 ∧
      hadamardDeviation Y ≤ (t : ℝ) / Real.sqrt k + (2 * (t : ℝ) ^ 2 + (t : ℝ) / 2) / k := by
  intro Y k
  set s : ℝ := Real.sqrt (4 * n : ℕ)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs_eq : s = 2 * Real.sqrt n := sqrt_four_mul n
  have hs_pos : 0 < s := by linarith [Real.sqrt_pos.mpr hnpos]
  have hts_lt : (t : ℝ) * s⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hs_pos]
    linarith [Real.sqrt_pos.mpr hnpos, Nat.cast_nonneg (α := ℝ) t]
  have hpm : ∀ a b, |(H a b : ℝ)| = 1 := fun a b ↦ by
    rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem a b) with h1 | h1 <;>
      simp [h1]
  have hA : ∀ i j, |(-(s⁻¹ • blockU htle H)) i j| ≤ s⁻¹ := fun i j ↦ by
    simp [blockU, abs_mul, abs_inv, abs_of_pos hs_pos, hpm]
  have hW : ∀ i j, |(s⁻¹ • blockW htle H) i j| ≤ s⁻¹ := fun i j ↦ by
    simp [blockW, abs_mul, abs_inv, abs_of_pos hs_pos, hpm]
  have hV : ∀ i j, |(s⁻¹ • blockV htle H) i j| ≤ s⁻¹ := fun i j ↦ by
    simp [blockV, abs_mul, abs_inv, abs_of_pos hs_pos, hpm]
  have hD : ∀ i j, |(s⁻¹ • blockD htle H) i j| = s⁻¹ := fun i j ↦ by
    simp [blockD, abs_mul, abs_inv, abs_of_pos hs_pos, hpm]
  have hneu := neumann_isUnit_and_bound (inv_nonneg.mpr hs_pos.le) hts_lt hA hW hV
  have hsub_eq : (1 : Matrix (Fin t) (Fin t) ℝ) - (-(s⁻¹ • blockU htle H)) =
      1 + s⁻¹ • blockU htle H := sub_neg_eq_add _ _
  rw [hsub_eq] at hneu
  have horth : Y ∈ Matrix.orthogonalGroup (Fin k) ℝ :=
    orthogonal_schur_add_of_isUnit (scaled_fromBlocks_mem_orthogonalGroup hn htle hH) hneu.1
  have hentry : ∀ i j : Fin k,
      (1 / s) * (1 - (t : ℝ) / (s - t)) ≤ |Y i j| ∧
      |Y i j| ≤ (1 / s) * (1 + (t : ℝ) / (s - t)) := by
    intro i j
    have hpert := hneu.2 i j
    have hfrac : s⁻¹ * ((t : ℝ) * s⁻¹ / (1 - (t : ℝ) * s⁻¹)) =
        (1 / s) * ((t : ℝ) / (s - t)) := by
      have hst : s - (t : ℝ) ≠ 0 := by
        linarith [Nat.cast_nonneg (α := ℝ) t, Real.sqrt_pos.mpr hnpos]
      field_simp [hs_pos.ne', hst]
    rw [hfrac] at hpert
    have hYij : Y i j = (s⁻¹ • blockD htle H) i j -
        ((s⁻¹ • blockW htle H) * (1 + s⁻¹ • blockU htle H)⁻¹ * (s⁻¹ • blockV htle H)) i j := rfl
    have htri_hi : |Y i j| ≤ |(s⁻¹ • blockD htle H) i j| +
        |((s⁻¹ • blockW htle H) * (1 + s⁻¹ • blockU htle H)⁻¹ * (s⁻¹ • blockV htle H)) i j| := by
      rw [hYij]; exact abs_sub _ _
    have htri_lo : |(s⁻¹ • blockD htle H) i j| -
        |((s⁻¹ • blockW htle H) * (1 + s⁻¹ • blockU htle H)⁻¹ * (s⁻¹ • blockV htle H)) i j| ≤
        |Y i j| := by
      rw [hYij]; exact abs_sub_abs_le_abs_sub _ _
    rw [hD i j] at htri_hi htri_lo
    constructor <;> linarith [one_div s]
  have hk_pos : 0 < k := Nat.sub_pos_of_lt (nat_lt_four_mul_of_lt_sqrt hn ht)
  have hdev_lt : hadamardDeviation Y < 1 := by
    rw [hadamardDeviation_lt_iff hk_pos]
    intro i j
    exact (entry_deviation_bounds_of_lt_sqrt hn ht (hentry i j).1 (hentry i j).2).1
  have hdev_le : hadamardDeviation Y ≤
      (t : ℝ) / Real.sqrt k + (2 * (t : ℝ) ^ 2 + (t : ℝ) / 2) / k := by
    rw [hadamardDeviation_le_iff hk_pos]
    intro i j
    exact (entry_deviation_bounds_of_lt_sqrt hn ht (hentry i j).1 (hentry i j).2).2
  exact ⟨horth, hentry, isEpsHadamard_hadamardDeviation horth, hdev_lt, hdev_le⟩

/-- **Theorem `ch6:th:ReducH` (`Y₂` branch)**: given any `4n × 4n` real Hadamard matrix `H`
(`n ≥ 1`) and `t < √n`, the Schur-reduced matrix `Y₂ = hadamardReductionY₂ ht H` of order
`k = 4n - t` is orthogonal, satisfies the same two-sided entry bounds, and is an `ε`-Hadamard
matrix with `hadamardDeviation Y₂ < 1` and
`hadamardDeviation Y₂ ≤ t / √k + (2 * t ^ 2 + t / 2) / k`. -/
theorem epsHadamard_reduction_Y₂ {n t : ℕ} (hn : 0 < n) (ht : (t : ℝ) < Real.sqrt n)
    (htle : t ≤ 4 * n) {H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ} (hH : H.IsHadamard) :
    let Y := hadamardReductionY₂ htle H
    let k := 4 * n - t
    Y ∈ Matrix.orthogonalGroup (Fin k) ℝ ∧
      (∀ i j : Fin k,
        (1 / Real.sqrt (4 * n : ℕ)) * (1 - (t : ℝ) / (Real.sqrt (4 * n : ℕ) - t)) ≤ |Y i j| ∧
        |Y i j| ≤ (1 / Real.sqrt (4 * n : ℕ)) * (1 + (t : ℝ) / (Real.sqrt (4 * n : ℕ) - t))) ∧
      IsEpsHadamard Y (hadamardDeviation Y) ∧
      hadamardDeviation Y < 1 ∧
      hadamardDeviation Y ≤ (t : ℝ) / Real.sqrt k + (2 * (t : ℝ) ^ 2 + (t : ℝ) / 2) / k := by
  intro Y k
  set s : ℝ := Real.sqrt (4 * n : ℕ)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs_eq : s = 2 * Real.sqrt n := sqrt_four_mul n
  have hs_pos : 0 < s := by linarith [Real.sqrt_pos.mpr hnpos]
  have hts_lt : (t : ℝ) * s⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hs_pos]
    linarith [Real.sqrt_pos.mpr hnpos, Nat.cast_nonneg (α := ℝ) t]
  have hpm : ∀ a b, |(H a b : ℝ)| = 1 := fun a b ↦ by
    rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem a b) with h1 | h1 <;>
      simp [h1]
  have hA : ∀ i j, |(s⁻¹ • blockU htle H) i j| ≤ s⁻¹ := fun i j ↦ by
    simp [blockU, abs_mul, abs_inv, abs_of_pos hs_pos, hpm]
  have hW : ∀ i j, |(s⁻¹ • blockW htle H) i j| ≤ s⁻¹ := fun i j ↦ by
    simp [blockW, abs_mul, abs_inv, abs_of_pos hs_pos, hpm]
  have hV : ∀ i j, |(s⁻¹ • blockV htle H) i j| ≤ s⁻¹ := fun i j ↦ by
    simp [blockV, abs_mul, abs_inv, abs_of_pos hs_pos, hpm]
  have hD : ∀ i j, |(s⁻¹ • blockD htle H) i j| = s⁻¹ := fun i j ↦ by
    simp [blockD, abs_mul, abs_inv, abs_of_pos hs_pos, hpm]
  have hneu := neumann_isUnit_and_bound (inv_nonneg.mpr hs_pos.le) hts_lt hA hW hV
  have horth : Y ∈ Matrix.orthogonalGroup (Fin k) ℝ :=
    orthogonal_schur_sub_of_isUnit (scaled_fromBlocks_mem_orthogonalGroup hn htle hH) hneu.1
  have hentry : ∀ i j : Fin k,
      (1 / s) * (1 - (t : ℝ) / (s - t)) ≤ |Y i j| ∧
      |Y i j| ≤ (1 / s) * (1 + (t : ℝ) / (s - t)) := by
    intro i j
    have hpert := hneu.2 i j
    have hfrac : s⁻¹ * ((t : ℝ) * s⁻¹ / (1 - (t : ℝ) * s⁻¹)) =
        (1 / s) * ((t : ℝ) / (s - t)) := by
      have hst : s - (t : ℝ) ≠ 0 := by
        linarith [Nat.cast_nonneg (α := ℝ) t, Real.sqrt_pos.mpr hnpos]
      field_simp [hs_pos.ne', hst]
    rw [hfrac] at hpert
    have hYij : Y i j = (s⁻¹ • blockD htle H) i j +
        ((s⁻¹ • blockW htle H) * (1 - s⁻¹ • blockU htle H)⁻¹ * (s⁻¹ • blockV htle H)) i j := rfl
    have htri_hi : |Y i j| ≤ |(s⁻¹ • blockD htle H) i j| +
        |((s⁻¹ • blockW htle H) * (1 - s⁻¹ • blockU htle H)⁻¹ * (s⁻¹ • blockV htle H)) i j| := by
      rw [hYij]; exact abs_add_le _ _
    have htri_lo : |(s⁻¹ • blockD htle H) i j| -
        |((s⁻¹ • blockW htle H) * (1 - s⁻¹ • blockU htle H)⁻¹ * (s⁻¹ • blockV htle H)) i j| ≤
        |Y i j| := by
      have hsub := abs_sub_abs_le_abs_sub ((s⁻¹ • blockD htle H) i j)
        (-(((s⁻¹ • blockW htle H) * (1 - s⁻¹ • blockU htle H)⁻¹ * (s⁻¹ • blockV htle H)) i j))
      simpa [hYij, sub_neg_eq_add, abs_neg] using hsub
    rw [hD i j] at htri_hi htri_lo
    constructor <;> linarith [one_div s]
  have hk_pos : 0 < k := Nat.sub_pos_of_lt (nat_lt_four_mul_of_lt_sqrt hn ht)
  have hdev_lt : hadamardDeviation Y < 1 := by
    rw [hadamardDeviation_lt_iff hk_pos]
    intro i j
    exact (entry_deviation_bounds_of_lt_sqrt hn ht (hentry i j).1 (hentry i j).2).1
  have hdev_le : hadamardDeviation Y ≤
      (t : ℝ) / Real.sqrt k + (2 * (t : ℝ) ^ 2 + (t : ℝ) / 2) / k := by
    rw [hadamardDeviation_le_iff hk_pos]
    intro i j
    exact (entry_deviation_bounds_of_lt_sqrt hn ht (hentry i j).1 (hentry i j).2).2
  exact ⟨horth, hentry, isEpsHadamard_hadamardDeviation horth, hdev_lt, hdev_le⟩

end TheoremReducH

end Papers.arxiv_2507_07028
