module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury Zabegaev, Inga Berre, Eirik
   Keilegavlen, Kundan Kumar, "An Efficient Preconditioner for Mixed-Dimensional Contact
   Poromechanics Based on the Fixed Stress Splitting Scheme", arXiv:2501.07441,
   https://arxiv.org/abs/2501.07441, DOI: https://doi.org/10.1137/25m1731253. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07441.Preconditioner

import Mathlib.Tactic.Positivity

/-!
# Preconditioner Transfer Theorems, Spectral Equivalence, and Stabilization Coefficients

This module formalizes the Section 5.3 transfer theorems connecting the transformed nested
preconditioner $P$ to the sequential preconditioner $\hat{P}$, the sharp 3-iteration
exact-arithmetic GMRES convergence bound and Erratum B counterexample, and the fixed-stress
stabilization coefficients ($l_{\mathrm{mat}}$, $l_{\mathrm{frac}}$, $\gamma_c$) from Section 4.3
and Section 5.3 of Zabegaev et al. (`arxiv-2501.07441`).

## Main declarations

* `Poromechanics.schurComplement_transformed_eq`,
  `Poromechanics.transformed_mul_transformedPrecond_inv`,
  `Poromechanics.sequentialPrecond_mul_Q_eq_diag_L_mul_nestedPrecond`,
  `Poromechanics.charpoly_transformed_mul_nestedPrecond_inv_eq`: Section 5.3 Schur-complement
  invariance, Richardson operator identity, lower-unitriangular factorization, and spectral
  equivalence (`eq:p1_p2`).
* `Poromechanics.charpoly_transformed_mul_nestedPrecond_inv_exact`,
  `Poromechanics.transformed_mul_nestedPrecond_inv_sub_one_cube`,
  `Poromechanics.exists_exact_nestedPrecond_sub_one_sq_ne_zero`: sharp 3-iteration exact-arithmetic
  convergence and $5 \times 5$ Erratum B counterexample refuting 2-iteration convergence.
* `Poromechanics.biotModulusInv`, `Poromechanics.fixedStressMatrixCoef`,
  `Poromechanics.fixedStressFractureCoef`, `Poromechanics.gammaC_eq_fixedStressFractureCoef`:
  fixed-stress stabilization coefficients (`eq:fixed_stress_coefs`) and
  $\gamma_c = l_{\mathrm{frac}}$.

## Source correspondence

- `main.tex`: Section 4.3 (`eq:fixed_stress_coefs`), Section 4.5
  (line 499), and Section 5.3 (`sec:connection_preconditioner_sequential_scheme`, `eq:p1_p2`).

## Formalization Notes

- **Erratum B** (`main.tex`, Section 4.5, line 499): in exact arithmetic, `M = J * Q_r * P⁻¹`
  satisfies `(M - 1) ^ 3 = 0` rather than `(M - 1) ^ 2 = 0`
  (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2501_07441.Poromechanics

open Matrix Polynomial

private theorem fromBlocks_sub_eq {l m n o R : Type*} [Sub R]
    (A₁ A₂ : Matrix n l R) (B₁ B₂ : Matrix n m R) (C₁ C₂ : Matrix o l R) (D₁ D₂ : Matrix o m R) :
    fromBlocks A₁ B₁ C₁ D₁ - fromBlocks A₂ B₂ C₂ D₂ =
      fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext i j; cases i <;> cases j <;> rfl

/-! ### 4. Section 5.3 Transfer Theorems and Spectral Equivalence -/

section TransferTheorems

variable {M F R : Type*} [Ring R] [Fintype M] [DecidableEq M]

/-- **Schur complement invariance under right linear transformation**: when `W * Winv = 1`,
the Schur complement of `fromBlocks (A * W) B (C * W) D` with respect to `(A * W)⁻¹ = Winv * Ainv`
is identically equal to `D - C * Ainv * B`. -/
theorem schurComplement_transformed_eq {Ainv W Winv : Matrix M M R} (B : Matrix M F R)
    (C : Matrix F M R) (D : Matrix F F R) (hWW : W * Winv = 1) :
    genSchurComplement₁₁ B (C * W) D (Winv * Ainv) = genSchurComplement₁₁ B C D Ainv := by
  rw [genSchurComplement₁₁_def, genSchurComplement₁₁_def]
  have hCW : (C * W) * (Winv * Ainv) = C * Ainv := by
    calc
      (C * W) * (Winv * Ainv) = C * (W * Winv) * Ainv := by simp [Matrix.mul_assoc]
      _ = C * Ainv := by rw [hWW, Matrix.mul_one]
  rw [hCW]

/-- **Exact Richardson operator identity**: right transformation `Q_r = diag(W, I)` cancels
identically between `J * Q_r` and `(P̂ * Q_r)⁻¹`, yielding `(J * Q_r) * (P̂ * Q_r)⁻¹ = J * P̂⁻¹`
and identical Richardson iteration matrices `1 - (J * Q_r) * (P̂ * Q_r)⁻¹ = 1 - J * P̂⁻¹`. -/
theorem transformed_mul_transformedPrecond_inv [Fintype F] [DecidableEq F]
    (J PhatInv : Matrix (M ⊕ F) (M ⊕ F) R) {W Winv : Matrix M M R} (hWW : W * Winv = 1) :
    let Q := fromBlocks W 0 0 (1 : Matrix F F R)
    let QInv := fromBlocks Winv 0 0 (1 : Matrix F F R)
    (J * Q) * (QInv * PhatInv) = J * PhatInv ∧
    1 - (J * Q) * (QInv * PhatInv) = 1 - J * PhatInv := by
  have hQ : fromBlocks W 0 0 (1 : Matrix F F R) * fromBlocks Winv 0 0 (1 : Matrix F F R) = 1 := by
    rw [fromBlocks_multiply]; simp [hWW, fromBlocks_one]
  have hmul : (J * fromBlocks W 0 0 (1 : Matrix F F R)) *
      (fromBlocks Winv 0 0 (1 : Matrix F F R) * PhatInv) = J * PhatInv := by
    calc
      (J * fromBlocks W 0 0 (1 : Matrix F F R)) *
          (fromBlocks Winv 0 0 (1 : Matrix F F R) * PhatInv)
          = J * (fromBlocks W 0 0 (1 : Matrix F F R) *
              fromBlocks Winv 0 0 (1 : Matrix F F R)) * PhatInv := by simp [Matrix.mul_assoc]
      _ = J * PhatInv := by rw [hQ, Matrix.mul_one]
  exact ⟨hmul, by rw [hmul]⟩

end TransferTheorems

section NestedFactorization

variable {i₁ i₂ i₃ i₄ i₅ R : Type*} [Ring R]

private theorem blockLowerShear_mul_mechFlowCoupling [Fintype i₁] [Fintype i₂] [Fintype i₃]
    [DecidableEq i₁] [DecidableEq i₂] [DecidableEq i₃] (L : Matrix (i₂ ⊕ i₃) i₁ R)
    (J₂₅ : Matrix i₂ i₅ R) (J₃₅ : Matrix i₃ i₅ R) :
    blockLowerShear L * mechFlowCoupling (i₁ := i₁) (i₄ := i₄) J₂₅ J₃₅ =
      mechFlowCoupling J₂₅ J₃₅ := by
  rw [blockLowerShear_def, mechFlowCoupling_def, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

/-- **Exact lower-unitriangular factorization connecting `P̂ * Q_r` and `P`**: because block row 1
of `B = mechFlowCoupling J₂₅ J₃₅` is zero, the transformed sequential preconditioner factors as
`P̂ * Q_r = diag(L_A, L_S) * P`, where `L_A` and `L_S` are lower unitriangular block shears. -/
theorem sequentialPrecond_mul_Q_eq_diag_L_mul_nestedPrecond
    [Fintype i₁] [Fintype i₂] [Fintype i₃] [Fintype i₄] [Fintype i₅]
    [DecidableEq i₁] [DecidableEq i₂] [DecidableEq i₃] [DecidableEq i₄] [DecidableEq i₅]
    (J₁₁ : Matrix i₁ i₁ R) (J₁₂ : Matrix i₁ i₂ R) (J₂₁ : Matrix i₂ i₁ R)
    (J₂₂ : Matrix i₂ i₂ R) (J₂₃ : Matrix i₂ i₃ R) (J₃₂ : Matrix i₃ i₂ R) (J₃₃ : Matrix i₃ i₃ R)
    (J₂₅ : Matrix i₂ i₅ R) (J₃₅ : Matrix i₃ i₅ R) (J₄₄ : Matrix i₄ i₄ R) (J₄₅ : Matrix i₄ i₅ R)
    (J₅₄ : Matrix i₅ i₄ R) (S2_55 : Matrix i₅ i₅ R) (D₂₂Inv : Matrix i₂ i₂ R)
    {Jtilde₁₁Inv : Matrix i₁ i₁ R} {J₄₄Inv : Matrix i₄ i₄ R}
    (hJ11 : transformedPivot₁₁ J₁₁ J₁₂ D₂₂Inv J₂₁ * Jtilde₁₁Inv = 1)
    (hJ11' : Jtilde₁₁Inv * transformedPivot₁₁ J₁₁ J₁₂ D₂₂Inv J₂₁ = 1)
    (hJ44 : J₄₄ * J₄₄Inv = 1) (hJ44' : J₄₄Inv * J₄₄ = 1) :
    let A := contactJacobian J₁₁ J₁₂ J₂₁ J₂₂ J₂₃ J₃₂ J₃₃
    let B := mechFlowCoupling (i₁ := i₁) (i₄ := i₄) J₂₅ J₃₅
    let Sfs := secondSchurFlow J₄₄ J₄₅ J₅₄ S2_55
    let W := rightContactTransform (is := i₃) D₂₂Inv J₂₁
    let Q := fromBlocks W 0 0 (1 : Matrix (i₄ ⊕ i₅) (i₄ ⊕ i₅) R)
    let Jtilde₁₁ := transformedPivot₁₁ J₁₁ J₁₂ D₂₂Inv J₂₁
    let E₂₁ := transformError₂₁ J₂₂ D₂₂Inv J₂₁
    let Jtilde₃₁ := -(J₃₂ * D₂₂Inv * J₂₁)
    let L_A := blockLowerShear (colBlockPair E₂₁ Jtilde₃₁ * Jtilde₁₁Inv)
    let L_S := blockLowerShear (J₅₄ * J₄₄Inv)
    let S1_22 := J₂₂ + -(E₂₁ * Jtilde₁₁Inv * J₁₂)
    let S1_32 := J₃₂ - Jtilde₃₁ * Jtilde₁₁Inv * J₁₂
    let S3_55 := thirdSchurPivot S2_55 J₅₄ J₄₄Inv J₄₅
    sequentialPrecond A B Sfs * Q =
      fromBlocks L_A 0 0 L_S *
        nestedPrecond Jtilde₁₁ J₁₂ S1_22 J₂₃ S1_32 J₃₃ J₂₅ J₃₅ J₄₄ J₄₅ S3_55 := by
  intro A B Sfs W Q Jtilde₁₁ E₂₁ Jtilde₃₁ L_A L_S S1_22 S1_32 S3_55
  have hAW : A * W =
      L_A * fromBlocks Jtilde₁₁ (rowBlockLeft J₁₂) 0 (fromBlocks S1_22 J₂₃ S1_32 J₃₃) := by
    have hmul := contactJacobian_mul_rightContactTransform J₁₁ J₁₂ J₂₁ J₂₂ J₂₃ J₃₂ J₃₃ D₂₂Inv
    have hLDU := fromBlocks_eq_blockLDU (A := Jtilde₁₁) (Ainv := Jtilde₁₁Inv)
      (rowBlockLeft J₁₂) (colBlockPair E₂₁ Jtilde₃₁) (fromBlocks J₂₂ J₂₃ J₃₂ J₃₃) hJ11 hJ11'
    have hDU := blockLDUD_mul_U (A := Jtilde₁₁) (Ainv := Jtilde₁₁Inv)
      (rowBlockLeft J₁₂) (colBlockPair E₂₁ Jtilde₃₁) (fromBlocks J₂₂ J₂₃ J₃₂ J₃₃) hJ11
    have hS1 := firstSchurComplement_eq_genSchurComplement₁₁
      J₁₂ J₂₁ J₂₂ J₂₃ J₃₂ J₃₃ D₂₂Inv Jtilde₁₁Inv
    calc
      A * W = fromBlocks Jtilde₁₁ (rowBlockLeft J₁₂) (colBlockPair E₂₁ Jtilde₃₁)
          (fromBlocks J₂₂ J₂₃ J₃₂ J₃₃) := hmul
      _ = blockLDUL (colBlockPair E₂₁ Jtilde₃₁) Jtilde₁₁Inv *
            (blockLDUD Jtilde₁₁ (rowBlockLeft J₁₂) (colBlockPair E₂₁ Jtilde₃₁)
              (fromBlocks J₂₂ J₂₃ J₃₂ J₃₃) Jtilde₁₁Inv *
            blockLDUU Jtilde₁₁Inv (rowBlockLeft J₁₂)) := by rw [← Matrix.mul_assoc, hLDU]
      _ = L_A * fromBlocks Jtilde₁₁ (rowBlockLeft J₁₂) 0 (fromBlocks S1_22 J₂₃ S1_32 J₃₃) := by
          rw [hDU, blockLDUL_def, blockDU_def, ← hS1, firstSchurComplement_def]
  have hSfs : Sfs = L_S * fromBlocks J₄₄ J₄₅ 0 S3_55 := by
    have hLDU := fromBlocks_eq_blockLDU (A := J₄₄) (Ainv := J₄₄Inv) J₄₅ J₅₄ S2_55 hJ44 hJ44'
    have hDU := blockLDUD_mul_U (A := J₄₄) (Ainv := J₄₄Inv) J₄₅ J₅₄ S2_55 hJ44
    calc
      Sfs = blockLDUL J₅₄ J₄₄Inv *
            (blockLDUD J₄₄ J₄₅ J₅₄ S2_55 J₄₄Inv * blockLDUU J₄₄Inv J₄₅) := by
          rw [← Matrix.mul_assoc, ← hLDU]; rfl
      _ = L_S * fromBlocks J₄₄ J₄₅ 0 S3_55 := by rw [hDU, blockLDUL_def, blockDU_def]; rfl
  rw [sequentialPrecond_def, nestedPrecond_def, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add]
  rw [hAW, blockLowerShear_mul_mechFlowCoupling, hSfs]

end NestedFactorization

section ExactSchurFlow

variable {i₁ i₂ i₃ i₄ i₅ R : Type*} [Ring R] [Fintype i₁] [Fintype i₂] [Fintype i₃]

private theorem exactSchur_eq_secondSchurFlow
    (J₂₅ : Matrix i₂ i₅ R) (J₃₅ : Matrix i₃ i₅ R) (J₅₂ : Matrix i₅ i₂ R) (J₅₃ : Matrix i₅ i₃ R)
    (J₄₄ : Matrix i₄ i₄ R) (J₄₅ : Matrix i₄ i₅ R) (J₅₄ : Matrix i₅ i₄ R) (J₅₅ : Matrix i₅ i₅ R)
    (Ainv : Matrix (i₁ ⊕ (i₂ ⊕ i₃)) (i₁ ⊕ (i₂ ⊕ i₃)) R) :
    genSchurComplement₁₁ (mechFlowCoupling (i₁ := i₁) (i₄ := i₄) J₂₅ J₃₅)
        (flowMechCoupling (i₁ := i₁) (i₄ := i₄) J₅₂ J₅₃)
        (fromBlocks J₄₄ J₄₅ J₅₄ J₅₅) Ainv =
      secondSchurFlow J₄₄ J₄₅ J₅₄
        (genSchurComplement₁₁ (mechFlowCoupling (i₁ := i₁) (i₄ := i₄) J₂₅ J₃₅)
          (flowMechCoupling (i₁ := i₁) (i₄ := i₄) J₅₂ J₅₃)
          (fromBlocks J₄₄ J₄₅ J₅₄ J₅₅) Ainv).toBlocks₂₂ := by
  let B := mechFlowCoupling (i₁ := i₁) (i₄ := i₄) J₂₅ J₃₅
  let C := flowMechCoupling (i₁ := i₁) (i₄ := i₄) J₅₂ J₅₃
  let D := fromBlocks J₄₄ J₄₅ J₅₄ J₅₅
  have hC0 : ∀ r : i₄, ∀ c, C (Sum.inl r) c = 0 := fun r c ↦ by
    cases c <;> simp [C, flowMechCoupling_def]
  have hB0 : ∀ r, ∀ c : i₄, B r (Sum.inl c) = 0 := fun r c ↦ by
    cases r <;> simp [B, mechFlowCoupling_def]
  have h11 : ∀ r c, (C * Ainv * B) (Sum.inl r) (Sum.inl c) = 0 := fun r c ↦ by
    simp [Matrix.mul_apply, hC0]
  have h12 : ∀ r c, (C * Ainv * B) (Sum.inl r) (Sum.inr c) = 0 := fun r c ↦ by
    simp [Matrix.mul_apply, hC0]
  have h21 : ∀ r c, (C * Ainv * B) (Sum.inr r) (Sum.inl c) = 0 := fun r c ↦ by
    simp [Matrix.mul_apply, hB0]
  rw [← fromBlocks_toBlocks (genSchurComplement₁₁ B C D Ainv), secondSchurFlow_def]
  congr 1
  · ext r c; change (D - C * Ainv * B) (Sum.inl r) (Sum.inl c) = J₄₄ r c; simp [D, h11]
  · ext r c; change (D - C * Ainv * B) (Sum.inl r) (Sum.inr c) = J₄₅ r c; simp [D, h12]
  · ext r c; change (D - C * Ainv * B) (Sum.inr r) (Sum.inl c) = J₅₄ r c; simp [D, h21]

end ExactSchurFlow

section SpectralEquivalence

variable {i₁ i₂ i₃ i₄ i₅ R : Type*} [CommRing R]
  [Fintype i₁] [Fintype i₂] [Fintype i₃] [Fintype i₄] [Fintype i₅]
  [DecidableEq i₁] [DecidableEq i₂] [DecidableEq i₃] [DecidableEq i₄] [DecidableEq i₅]

private theorem charpoly_fromBlocks_diag_mul_lower {M F : Type*} [Fintype M] [Fintype F]
    [DecidableEq M] [DecidableEq F] {L₁ : Matrix M M R} {L₂ : Matrix F F R}
    {K : Matrix F M R} {D : Matrix F F R} (hL₁ : L₁.charpoly = (X - 1) ^ Fintype.card M) :
    (fromBlocks (1 : Matrix M M R) 0 K D * fromBlocks L₁ 0 0 L₂).charpoly =
      (X - 1) ^ Fintype.card M * (D * L₂).charpoly := by
  rw [fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [charpoly_fromBlocks_zero₁₂, hL₁]

private theorem charpoly_blockLowerShear {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (L : Matrix n m R) :
    (blockLowerShear L).charpoly = (X - 1) ^ (Fintype.card m + Fintype.card n) := by
  rw [blockLowerShear_def, charpoly_fromBlocks_zero₁₂, charpoly_one, charpoly_one, pow_add]

private theorem transformed_mul_nestedPrecond_inv_eq_mul_diagL
    (J₁₁ : Matrix i₁ i₁ R) (J₁₂ : Matrix i₁ i₂ R) (J₂₁ : Matrix i₂ i₁ R)
    (J₂₂ : Matrix i₂ i₂ R) (J₂₃ : Matrix i₂ i₃ R) (J₃₂ : Matrix i₃ i₂ R) (J₃₃ : Matrix i₃ i₃ R)
    (J₂₅ : Matrix i₂ i₅ R) (J₃₅ : Matrix i₃ i₅ R) (J₅₂ : Matrix i₅ i₂ R) (J₅₃ : Matrix i₅ i₃ R)
    (J₄₄ : Matrix i₄ i₄ R) (J₄₅ : Matrix i₄ i₅ R) (J₅₄ : Matrix i₅ i₄ R) (J₅₅ : Matrix i₅ i₅ R)
    (S2_55 : Matrix i₅ i₅ R) (D₂₂Inv : Matrix i₂ i₂ R)
    {Ainv : Matrix (i₁ ⊕ (i₂ ⊕ i₃)) (i₁ ⊕ (i₂ ⊕ i₃)) R}
    {SfsInv : Matrix (i₄ ⊕ i₅) (i₄ ⊕ i₅) R}
    {Jtilde₁₁Inv : Matrix i₁ i₁ R} {J₄₄Inv : Matrix i₄ i₄ R}
    {PInv : Matrix ((i₁ ⊕ (i₂ ⊕ i₃)) ⊕ (i₄ ⊕ i₅)) ((i₁ ⊕ (i₂ ⊕ i₃)) ⊕ (i₄ ⊕ i₅)) R}
    (hA : contactJacobian J₁₁ J₁₂ J₂₁ J₂₂ J₂₃ J₃₂ J₃₃ * Ainv = 1)
    (hSfs : secondSchurFlow J₄₄ J₄₅ J₅₄ S2_55 * SfsInv = 1)
    (hJ11 : transformedPivot₁₁ J₁₁ J₁₂ D₂₂Inv J₂₁ * Jtilde₁₁Inv = 1)
    (hJ11' : Jtilde₁₁Inv * transformedPivot₁₁ J₁₁ J₁₂ D₂₂Inv J₂₁ = 1)
    (hJ44 : J₄₄ * J₄₄Inv = 1) (hJ44' : J₄₄Inv * J₄₄ = 1)
    (hP : nestedPrecond (transformedPivot₁₁ J₁₁ J₁₂ D₂₂Inv J₂₁) J₁₂
        (J₂₂ + -(transformError₂₁ J₂₂ D₂₂Inv J₂₁ * Jtilde₁₁Inv * J₁₂)) J₂₃
        (J₃₂ - (-(J₃₂ * D₂₂Inv * J₂₁)) * Jtilde₁₁Inv * J₁₂) J₃₃
        J₂₅ J₃₅ J₄₄ J₄₅ (thirdSchurPivot S2_55 J₅₄ J₄₄Inv J₄₅) * PInv = 1) :
    fromBlocks (contactJacobian J₁₁ J₁₂ J₂₁ J₂₂ J₂₃ J₃₂ J₃₃)
        (mechFlowCoupling (i₁ := i₁) (i₄ := i₄) J₂₅ J₃₅)
        (flowMechCoupling (i₁ := i₁) (i₄ := i₄) J₅₂ J₅₃) (fromBlocks J₄₄ J₄₅ J₅₄ J₅₅) *
      fromBlocks (rightContactTransform (is := i₃) D₂₂Inv J₂₁) 0 0
        (1 : Matrix (i₄ ⊕ i₅) (i₄ ⊕ i₅) R) * PInv =
      (fromBlocks (contactJacobian J₁₁ J₁₂ J₂₁ J₂₂ J₂₃ J₃₂ J₃₃)
          (mechFlowCoupling (i₁ := i₁) (i₄ := i₄) J₂₅ J₃₅)
          (flowMechCoupling (i₁ := i₁) (i₄ := i₄) J₅₂ J₅₃) (fromBlocks J₄₄ J₄₅ J₅₄ J₅₅) *
        blockDUInv Ainv (mechFlowCoupling (i₁ := i₁) (i₄ := i₄) J₂₅ J₃₅) SfsInv) *
      fromBlocks (blockLowerShear (colBlockPair (transformError₂₁ J₂₂ D₂₂Inv J₂₁)
        (-(J₃₂ * D₂₂Inv * J₂₁)) * Jtilde₁₁Inv)) 0 0 (blockLowerShear (J₅₄ * J₄₄Inv)) := by
  let A := contactJacobian J₁₁ J₁₂ J₂₁ J₂₂ J₂₃ J₃₂ J₃₃
  let B := mechFlowCoupling (i₁ := i₁) (i₄ := i₄) J₂₅ J₃₅
  let C := flowMechCoupling (i₁ := i₁) (i₄ := i₄) J₅₂ J₅₃
  let D := fromBlocks J₄₄ J₄₅ J₅₄ J₅₅
  let J := fromBlocks A B C D
  let Sfs := secondSchurFlow J₄₄ J₄₅ J₅₄ S2_55
  let L_diag := fromBlocks (blockLowerShear (colBlockPair (transformError₂₁ J₂₂ D₂₂Inv J₂₁)
    (-(J₃₂ * D₂₂Inv * J₂₁)) * Jtilde₁₁Inv)) 0 0 (blockLowerShear (J₅₄ * J₄₄Inv))
  let Q := fromBlocks (rightContactTransform (is := i₃) D₂₂Inv J₂₁) 0 0
    (1 : Matrix (i₄ ⊕ i₅) (i₄ ⊕ i₅) R)
  let QInv := fromBlocks (rightContactTransformInv (is := i₃) D₂₂Inv J₂₁) 0 0
    (1 : Matrix (i₄ ⊕ i₅) (i₄ ⊕ i₅) R)
  let PhatInv := blockDUInv Ainv B SfsInv
  have hPQ := sequentialPrecond_mul_Q_eq_diag_L_mul_nestedPrecond J₁₁ J₁₂ J₂₁ J₂₂ J₂₃ J₃₂ J₃₃
    J₂₅ J₃₅ J₄₄ J₄₅ J₅₄ S2_55 D₂₂Inv hJ11 hJ11' hJ44 hJ44'
  have hQInvQ : QInv * Q = 1 := by rw [fromBlocks_multiply]; simp [fromBlocks_one]
  have hPInv_eq : PInv = QInv * PhatInv * L_diag := by
    have h1 : sequentialPrecond A B Sfs * Q * PInv = L_diag := by
      rw [hPQ, Matrix.mul_assoc, hP, Matrix.mul_one]
    have hPhat_left : PhatInv * sequentialPrecond A B Sfs = 1 := by
      rw [sequentialPrecond_def]
      exact blockDUInv_mul_blockDU B (mul_eq_one_comm.mp hA) (mul_eq_one_comm.mp hSfs)
    have h2 : QInv * PhatInv * (sequentialPrecond A B Sfs * Q) = 1 := by
      calc
        QInv * PhatInv * (sequentialPrecond A B Sfs * Q)
            = QInv * (PhatInv * sequentialPrecond A B Sfs) * Q := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hPhat_left, Matrix.mul_one, hQInvQ]
    calc
      PInv = (QInv * PhatInv * (sequentialPrecond A B Sfs * Q)) * PInv := by
          rw [h2, Matrix.one_mul]
      _ = QInv * PhatInv * (sequentialPrecond A B Sfs * Q * PInv) := by simp [Matrix.mul_assoc]
      _ = QInv * PhatInv * L_diag := by rw [h1]
  have hQmul : (J * Q) * (QInv * PhatInv) = J * PhatInv :=
    (transformed_mul_transformedPrecond_inv J PhatInv
      (rightContactTransform_mul_inv (is := i₃) D₂₂Inv J₂₁)).1
  calc
    J * Q * PInv = (J * Q) * (QInv * PhatInv) * L_diag := by
        rw [hPInv_eq]; simp [Matrix.mul_assoc]
    _ = (J * PhatInv) * L_diag := by rw [hQmul]

/-- **Exact spectral equivalence between `J * Q_r * P⁻¹` and `J * P̂⁻¹`**:
for an arbitrary invertible fixed-stress approximation `S²₅₅` with exact contact (`Jtilde₁₁Inv`)
and exact interface-flow (`J₄₄Inv`) decouplings, the preconditioned operator `J * Q_r * P⁻¹` has
the exact same characteristic polynomial (hence identical eigenvalue spectrum) as the sequential
preconditioned operator `J * P̂⁻¹`. -/
theorem charpoly_transformed_mul_nestedPrecond_inv_eq
    (J₁₁ : Matrix i₁ i₁ R) (J₁₂ : Matrix i₁ i₂ R) (J₂₁ : Matrix i₂ i₁ R)
    (J₂₂ : Matrix i₂ i₂ R) (J₂₃ : Matrix i₂ i₃ R) (J₃₂ : Matrix i₃ i₂ R) (J₃₃ : Matrix i₃ i₃ R)
    (J₂₅ : Matrix i₂ i₅ R) (J₃₅ : Matrix i₃ i₅ R) (J₅₂ : Matrix i₅ i₂ R) (J₅₃ : Matrix i₅ i₃ R)
    (J₄₄ : Matrix i₄ i₄ R) (J₄₅ : Matrix i₄ i₅ R) (J₅₄ : Matrix i₅ i₄ R) (J₅₅ : Matrix i₅ i₅ R)
    (S2_55 : Matrix i₅ i₅ R) (D₂₂Inv : Matrix i₂ i₂ R)
    {Ainv : Matrix (i₁ ⊕ (i₂ ⊕ i₃)) (i₁ ⊕ (i₂ ⊕ i₃)) R}
    {SfsInv : Matrix (i₄ ⊕ i₅) (i₄ ⊕ i₅) R}
    {Jtilde₁₁Inv : Matrix i₁ i₁ R} {J₄₄Inv : Matrix i₄ i₄ R}
    {PInv : Matrix ((i₁ ⊕ (i₂ ⊕ i₃)) ⊕ (i₄ ⊕ i₅)) ((i₁ ⊕ (i₂ ⊕ i₃)) ⊕ (i₄ ⊕ i₅)) R}
    (hA : contactJacobian J₁₁ J₁₂ J₂₁ J₂₂ J₂₃ J₃₂ J₃₃ * Ainv = 1)
    (hSfs : secondSchurFlow J₄₄ J₄₅ J₅₄ S2_55 * SfsInv = 1)
    (hJ11 : transformedPivot₁₁ J₁₁ J₁₂ D₂₂Inv J₂₁ * Jtilde₁₁Inv = 1)
    (hJ11' : Jtilde₁₁Inv * transformedPivot₁₁ J₁₁ J₁₂ D₂₂Inv J₂₁ = 1)
    (hJ44 : J₄₄ * J₄₄Inv = 1) (hJ44' : J₄₄Inv * J₄₄ = 1)
    (hP : nestedPrecond (transformedPivot₁₁ J₁₁ J₁₂ D₂₂Inv J₂₁) J₁₂
        (J₂₂ + -(transformError₂₁ J₂₂ D₂₂Inv J₂₁ * Jtilde₁₁Inv * J₁₂)) J₂₃
        (J₃₂ - (-(J₃₂ * D₂₂Inv * J₂₁)) * Jtilde₁₁Inv * J₁₂) J₃₃
        J₂₅ J₃₅ J₄₄ J₄₅ (thirdSchurPivot S2_55 J₅₄ J₄₄Inv J₄₅) * PInv = 1) :
    (fromBlocks (contactJacobian J₁₁ J₁₂ J₂₁ J₂₂ J₂₃ J₃₂ J₃₃)
        (mechFlowCoupling (i₁ := i₁) (i₄ := i₄) J₂₅ J₃₅)
        (flowMechCoupling (i₁ := i₁) (i₄ := i₄) J₅₂ J₅₃) (fromBlocks J₄₄ J₄₅ J₅₄ J₅₅) *
      fromBlocks (rightContactTransform (is := i₃) D₂₂Inv J₂₁) 0 0
        (1 : Matrix (i₄ ⊕ i₅) (i₄ ⊕ i₅) R) * PInv).charpoly =
      (fromBlocks (contactJacobian J₁₁ J₁₂ J₂₁ J₂₂ J₂₃ J₃₂ J₃₃)
          (mechFlowCoupling (i₁ := i₁) (i₄ := i₄) J₂₅ J₃₅)
          (flowMechCoupling (i₁ := i₁) (i₄ := i₄) J₅₂ J₅₃) (fromBlocks J₄₄ J₄₅ J₅₄ J₅₅) *
        blockDUInv Ainv (mechFlowCoupling (i₁ := i₁) (i₄ := i₄) J₂₅ J₃₅) SfsInv).charpoly := by
  let A := contactJacobian J₁₁ J₁₂ J₂₁ J₂₂ J₂₃ J₃₂ J₃₃
  let B := mechFlowCoupling (i₁ := i₁) (i₄ := i₄) J₂₅ J₃₅
  let C := flowMechCoupling (i₁ := i₁) (i₄ := i₄) J₅₂ J₅₃
  let D := fromBlocks J₄₄ J₄₅ J₅₄ J₅₅
  let L_A := blockLowerShear
    (colBlockPair (transformError₂₁ J₂₂ D₂₂Inv J₂₁) (-(J₃₂ * D₂₂Inv * J₂₁)) * Jtilde₁₁Inv)
  let L_S := blockLowerShear (J₅₄ * J₄₄Inv)
  let Sfs := secondSchurFlow J₄₄ J₄₅ J₅₄ S2_55
  have hJQP := transformed_mul_nestedPrecond_inv_eq_mul_diagL J₁₁ J₁₂ J₂₁ J₂₂ J₂₃ J₃₂ J₃₃ J₂₅ J₃₅
    J₅₂ J₅₃ J₄₄ J₄₅ J₅₄ J₅₅ S2_55 D₂₂Inv hA hSfs hJ11 hJ11' hJ44 hJ44' hP
  have hJPhat : fromBlocks A B C D * blockDUInv Ainv B SfsInv =
      fromBlocks 1 0 (C * Ainv) (genSchurComplement₁₁ B C D Ainv * SfsInv) := by
    have h12 : A * -(Ainv * B * SfsInv) + B * SfsInv = 0 := by
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hA, Matrix.one_mul,
        neg_add_cancel]
    have h22 : C * -(Ainv * B * SfsInv) + D * SfsInv =
        genSchurComplement₁₁ B C D Ainv * SfsInv := by
      rw [genSchurComplement₁₁_def, Matrix.sub_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, add_comm, sub_eq_add_neg]
    rw [blockDUInv_def, fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero]
    rw [hA, h12, h22]
  let Δ : Matrix i₅ i₅ R := (genSchurComplement₁₁ B C D Ainv).toBlocks₂₂ - S2_55
  have hSdiff : genSchurComplement₁₁ B C D Ainv = Sfs + fromBlocks 0 0 0 Δ := by
    rw [exactSchur_eq_secondSchurFlow J₂₅ J₃₅ J₅₂ J₅₃ J₄₄ J₄₅ J₅₄ J₅₅ Ainv,
      secondSchurFlow_def, show Sfs = fromBlocks J₄₄ J₄₅ J₅₄ S2_55 from rfl, fromBlocks_add]
    simp only [add_zero, Δ, add_sub_cancel]; rfl
  have hS_prod : genSchurComplement₁₁ B C D Ainv * SfsInv =
      1 + fromBlocks (0 : Matrix i₄ i₄ R) 0 0 Δ * SfsInv := by
    rw [hSdiff, Matrix.add_mul, hSfs]
  let U_S := fromBlocks J₄₄ J₄₅ 0 (thirdSchurPivot S2_55 J₅₄ J₄₄Inv J₄₅)
  let L_S_inv := blockLowerShear (-(J₅₄ * J₄₄Inv))
  have hLS_inv : L_S_inv * L_S = 1 := by
    rw [show L_S_inv = blockLowerShear (-(J₅₄ * J₄₄Inv)) from rfl,
      show L_S = blockLowerShear (J₅₄ * J₄₄Inv) from rfl, ← blockLowerShear_add,
      neg_add_cancel, blockLowerShear_zero]
  have hSfs_fac : Sfs = L_S * U_S := by
    have hLDU := fromBlocks_eq_blockLDU (A := J₄₄) (Ainv := J₄₄Inv) J₄₅ J₅₄ S2_55 hJ44 hJ44'
    have hDU := blockLDUD_mul_U (A := J₄₄) (Ainv := J₄₄Inv) J₄₅ J₅₄ S2_55 hJ44
    calc
      Sfs = blockLDUL J₅₄ J₄₄Inv *
            (blockLDUD J₄₄ J₄₅ J₅₄ S2_55 J₄₄Inv * blockLDUU J₄₄Inv J₄₅) := by
          rw [← Matrix.mul_assoc, ← hLDU]; rfl
      _ = L_S * U_S := by rw [hDU, blockLDUL_def, blockDU_def]; rfl
  have hUS_inv : U_S * (SfsInv * L_S) = 1 := by
    calc
      U_S * (SfsInv * L_S) = L_S_inv * (L_S * U_S) * SfsInv * L_S := by
          simp [← Matrix.mul_assoc, hLS_inv]
      _ = L_S_inv * (Sfs * SfsInv) * L_S := by rw [← hSfs_fac]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hSfs, Matrix.mul_one, hLS_inv]
  have hUS_inv_21 : (SfsInv * L_S).toBlocks₂₁ = 0 := by
    have h21 : ((SfsInv * L_S) * U_S).toBlocks₂₁ = 0 := by
      rw [mul_eq_one_comm.mp hUS_inv, ← fromBlocks_one, toBlocks_fromBlocks₂₁]
    rw [← fromBlocks_toBlocks (SfsInv * L_S),
      show U_S = fromBlocks J₄₄ J₄₅ 0 (thirdSchurPivot S2_55 J₅₄ J₄₄Inv J₄₅) from rfl,
      fromBlocks_multiply, toBlocks_fromBlocks₂₁] at h21
    simp only [Matrix.mul_zero, add_zero] at h21
    calc
      (SfsInv * L_S).toBlocks₂₁ = ((SfsInv * L_S).toBlocks₂₁ * J₄₄) * J₄₄Inv := by
          rw [Matrix.mul_assoc, hJ44, Matrix.mul_one]
      _ = 0 := by rw [h21, Matrix.zero_mul]
  have h22_eq : (SfsInv * L_S).toBlocks₂₂ = SfsInv.toBlocks₂₂ := by
    rw [← fromBlocks_toBlocks SfsInv, show L_S = fromBlocks 1 0 (J₅₄ * J₄₄Inv) 1 from rfl,
      fromBlocks_multiply, toBlocks_fromBlocks₂₂]
    simp
  have hchar_flow : (genSchurComplement₁₁ B C D Ainv * SfsInv * L_S).charpoly =
      (genSchurComplement₁₁ B C D Ainv * SfsInv).charpoly := by
    have hRHS_blocks : genSchurComplement₁₁ B C D Ainv * SfsInv =
        fromBlocks 1 0 (Δ * SfsInv.toBlocks₂₁) (1 + Δ * SfsInv.toBlocks₂₂) := by
      rw [hS_prod, ← fromBlocks_one, ← fromBlocks_toBlocks SfsInv, fromBlocks_multiply,
        fromBlocks_add]
      simp
    have hLHS_blocks : genSchurComplement₁₁ B C D Ainv * SfsInv * L_S =
        fromBlocks 1 0 (J₅₄ * J₄₄Inv) (1 + Δ * SfsInv.toBlocks₂₂) := by
      rw [hS_prod, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc,
        ← fromBlocks_toBlocks (SfsInv * L_S), hUS_inv_21, h22_eq,
        show L_S = fromBlocks 1 0 (J₅₄ * J₄₄Inv) 1 from rfl, fromBlocks_multiply, fromBlocks_add]
      simp
    rw [hLHS_blocks, hRHS_blocks, charpoly_fromBlocks_zero₁₂, charpoly_fromBlocks_zero₁₂]
  have hLA_char : L_A.charpoly = (X - 1) ^ Fintype.card (i₁ ⊕ (i₂ ⊕ i₃)) := by
    rw [charpoly_blockLowerShear, ← Fintype.card_sum]
  rw [hJQP, hJPhat]
  calc
    (fromBlocks (1 : Matrix (i₁ ⊕ (i₂ ⊕ i₃)) (i₁ ⊕ (i₂ ⊕ i₃)) R) 0 (C * Ainv)
        (genSchurComplement₁₁ B C D Ainv * SfsInv) * fromBlocks L_A 0 0 L_S).charpoly
        = (X - 1) ^ Fintype.card (i₁ ⊕ (i₂ ⊕ i₃)) *
            (genSchurComplement₁₁ B C D Ainv * SfsInv * L_S).charpoly :=
          charpoly_fromBlocks_diag_mul_lower hLA_char
    _ = (X - 1) ^ Fintype.card (i₁ ⊕ (i₂ ⊕ i₃)) *
            (genSchurComplement₁₁ B C D Ainv * SfsInv).charpoly := by rw [hchar_flow]
    _ = (fromBlocks (1 : Matrix (i₁ ⊕ (i₂ ⊕ i₃)) (i₁ ⊕ (i₂ ⊕ i₃)) R) 0 (C * Ainv)
            (genSchurComplement₁₁ B C D Ainv * SfsInv)).charpoly := by
          rw [charpoly_fromBlocks_zero₁₂, charpoly_one]

/-! ### 5. Sharp Exact-Arithmetic Convergence and Erratum B Counterexample -/

/-- **Exact-arithmetic characteristic polynomial**: when all three Schur complements are exact
(`S²₅₅ = S_exact_55` and `D₄₄Inv = J₄₄⁻¹`), every eigenvalue of `M = J * Q_r * P⁻¹` equals `1`:
`M.charpoly = (X - 1) ^ N`. -/
theorem charpoly_transformed_mul_nestedPrecond_inv_exact
    (J₁₁ : Matrix i₁ i₁ R) (J₁₂ : Matrix i₁ i₂ R) (J₂₁ : Matrix i₂ i₁ R)
    (J₂₂ : Matrix i₂ i₂ R) (J₂₃ : Matrix i₂ i₃ R) (J₃₂ : Matrix i₃ i₂ R) (J₃₃ : Matrix i₃ i₃ R)
    (J₂₅ : Matrix i₂ i₅ R) (J₃₅ : Matrix i₃ i₅ R) (J₅₂ : Matrix i₅ i₂ R) (J₅₃ : Matrix i₅ i₃ R)
    (J₄₄ : Matrix i₄ i₄ R) (J₄₅ : Matrix i₄ i₅ R) (J₅₄ : Matrix i₅ i₄ R) (J₅₅ : Matrix i₅ i₅ R)
    (D₂₂Inv : Matrix i₂ i₂ R)
    {Ainv : Matrix (i₁ ⊕ (i₂ ⊕ i₃)) (i₁ ⊕ (i₂ ⊕ i₃)) R}
    {SfsInv : Matrix (i₄ ⊕ i₅) (i₄ ⊕ i₅) R}
    {Jtilde₁₁Inv : Matrix i₁ i₁ R} {J₄₄Inv : Matrix i₄ i₄ R}
    {PInv : Matrix ((i₁ ⊕ (i₂ ⊕ i₃)) ⊕ (i₄ ⊕ i₅)) ((i₁ ⊕ (i₂ ⊕ i₃)) ⊕ (i₄ ⊕ i₅)) R}
    (hA : contactJacobian J₁₁ J₁₂ J₂₁ J₂₂ J₂₃ J₃₂ J₃₃ * Ainv = 1)
    (hSfs : secondSchurFlow J₄₄ J₄₅ J₅₄
        (genSchurComplement₁₁ (mechFlowCoupling (i₁ := i₁) (i₄ := i₄) J₂₅ J₃₅)
          (flowMechCoupling (i₁ := i₁) (i₄ := i₄) J₅₂ J₅₃)
          (fromBlocks J₄₄ J₄₅ J₅₄ J₅₅) Ainv).toBlocks₂₂ * SfsInv = 1)
    (hJ11 : transformedPivot₁₁ J₁₁ J₁₂ D₂₂Inv J₂₁ * Jtilde₁₁Inv = 1)
    (hJ11' : Jtilde₁₁Inv * transformedPivot₁₁ J₁₁ J₁₂ D₂₂Inv J₂₁ = 1)
    (hJ44 : J₄₄ * J₄₄Inv = 1) (hJ44' : J₄₄Inv * J₄₄ = 1)
    (hP : nestedPrecond (transformedPivot₁₁ J₁₁ J₁₂ D₂₂Inv J₂₁) J₁₂
        (J₂₂ + -(transformError₂₁ J₂₂ D₂₂Inv J₂₁ * Jtilde₁₁Inv * J₁₂)) J₂₃
        (J₃₂ - (-(J₃₂ * D₂₂Inv * J₂₁)) * Jtilde₁₁Inv * J₁₂) J₃₃ J₂₅ J₃₅ J₄₄ J₄₅
        (thirdSchurPivot
          (genSchurComplement₁₁ (mechFlowCoupling (i₁ := i₁) (i₄ := i₄) J₂₅ J₃₅)
            (flowMechCoupling (i₁ := i₁) (i₄ := i₄) J₅₂ J₅₃)
            (fromBlocks J₄₄ J₄₅ J₅₄ J₅₅) Ainv).toBlocks₂₂ J₅₄ J₄₄Inv J₄₅) * PInv = 1) :
    (fromBlocks (contactJacobian J₁₁ J₁₂ J₂₁ J₂₂ J₂₃ J₃₂ J₃₃)
        (mechFlowCoupling (i₁ := i₁) (i₄ := i₄) J₂₅ J₃₅)
        (flowMechCoupling (i₁ := i₁) (i₄ := i₄) J₅₂ J₅₃) (fromBlocks J₄₄ J₄₅ J₅₄ J₅₅) *
      fromBlocks (rightContactTransform (is := i₃) D₂₂Inv J₂₁) 0 0
        (1 : Matrix (i₄ ⊕ i₅) (i₄ ⊕ i₅) R) * PInv).charpoly =
      (X - 1) ^ Fintype.card ((i₁ ⊕ (i₂ ⊕ i₃)) ⊕ (i₄ ⊕ i₅)) := by
  have hchar := charpoly_transformed_mul_nestedPrecond_inv_eq
    J₁₁ J₁₂ J₂₁ J₂₂ J₂₃ J₃₂ J₃₃ J₂₅ J₃₅ J₅₂ J₅₃ J₄₄ J₄₅ J₅₄ J₅₅
    (genSchurComplement₁₁ (mechFlowCoupling (i₁ := i₁) (i₄ := i₄) J₂₅ J₃₅)
      (flowMechCoupling (i₁ := i₁) (i₄ := i₄) J₅₂ J₅₃)
      (fromBlocks J₄₄ J₄₅ J₅₄ J₅₅) Ainv).toBlocks₂₂ D₂₂Inv hA hSfs hJ11 hJ11' hJ44 hJ44' hP
  have hS_eq := exactSchur_eq_secondSchurFlow J₂₅ J₃₅ J₅₂ J₅₃ J₄₄ J₄₅ J₅₄ J₅₅ Ainv
  have hJPhat := fromBlocks_mul_blockDU_inv (A := contactJacobian J₁₁ J₁₂ J₂₁ J₂₂ J₂₃ J₃₂ J₃₃)
    (mechFlowCoupling (i₁ := i₁) (i₄ := i₄) J₂₅ J₃₅)
    (flowMechCoupling (i₁ := i₁) (i₄ := i₄) J₅₂ J₅₃) (fromBlocks J₄₄ J₄₅ J₅₄ J₅₅)
    hA (by rw [hS_eq]; exact hSfs)
  rw [hchar, hJPhat, charpoly_blockLDUL, ← Fintype.card_sum]

/-- **Sharp exact-arithmetic convergence (3-iteration exact GMRES bound)**: when all three Schur
complements are exact, the preconditioned operator `M = J * Q_r * P⁻¹` satisfies `(M - 1) ^ 3 = 0`.
The vanishing of block row 4 of `C` (`J₄{1,2,3} = 0`) kills `(L_S - 1) * (C * A⁻¹)`, reducing
the nilpotency index from the generic bound `4` to the sharp bound `3`. -/
theorem transformed_mul_nestedPrecond_inv_sub_one_cube
    (J₁₁ : Matrix i₁ i₁ R) (J₁₂ : Matrix i₁ i₂ R) (J₂₁ : Matrix i₂ i₁ R)
    (J₂₂ : Matrix i₂ i₂ R) (J₂₃ : Matrix i₂ i₃ R) (J₃₂ : Matrix i₃ i₂ R) (J₃₃ : Matrix i₃ i₃ R)
    (J₂₅ : Matrix i₂ i₅ R) (J₃₅ : Matrix i₃ i₅ R) (J₅₂ : Matrix i₅ i₂ R) (J₅₃ : Matrix i₅ i₃ R)
    (J₄₄ : Matrix i₄ i₄ R) (J₄₅ : Matrix i₄ i₅ R) (J₅₄ : Matrix i₅ i₄ R) (J₅₅ : Matrix i₅ i₅ R)
    (D₂₂Inv : Matrix i₂ i₂ R)
    {Ainv : Matrix (i₁ ⊕ (i₂ ⊕ i₃)) (i₁ ⊕ (i₂ ⊕ i₃)) R}
    {SfsInv : Matrix (i₄ ⊕ i₅) (i₄ ⊕ i₅) R}
    {Jtilde₁₁Inv : Matrix i₁ i₁ R} {J₄₄Inv : Matrix i₄ i₄ R}
    {PInv : Matrix ((i₁ ⊕ (i₂ ⊕ i₃)) ⊕ (i₄ ⊕ i₅)) ((i₁ ⊕ (i₂ ⊕ i₃)) ⊕ (i₄ ⊕ i₅)) R}
    (hA : contactJacobian J₁₁ J₁₂ J₂₁ J₂₂ J₂₃ J₃₂ J₃₃ * Ainv = 1)
    (hSfs : secondSchurFlow J₄₄ J₄₅ J₅₄
        (genSchurComplement₁₁ (mechFlowCoupling (i₁ := i₁) (i₄ := i₄) J₂₅ J₃₅)
          (flowMechCoupling (i₁ := i₁) (i₄ := i₄) J₅₂ J₅₃)
          (fromBlocks J₄₄ J₄₅ J₅₄ J₅₅) Ainv).toBlocks₂₂ * SfsInv = 1)
    (hJ11 : transformedPivot₁₁ J₁₁ J₁₂ D₂₂Inv J₂₁ * Jtilde₁₁Inv = 1)
    (hJ11' : Jtilde₁₁Inv * transformedPivot₁₁ J₁₁ J₁₂ D₂₂Inv J₂₁ = 1)
    (hJ44 : J₄₄ * J₄₄Inv = 1) (hJ44' : J₄₄Inv * J₄₄ = 1)
    (hP : nestedPrecond (transformedPivot₁₁ J₁₁ J₁₂ D₂₂Inv J₂₁) J₁₂
        (J₂₂ + -(transformError₂₁ J₂₂ D₂₂Inv J₂₁ * Jtilde₁₁Inv * J₁₂)) J₂₃
        (J₃₂ - (-(J₃₂ * D₂₂Inv * J₂₁)) * Jtilde₁₁Inv * J₁₂) J₃₃ J₂₅ J₃₅ J₄₄ J₄₅
        (thirdSchurPivot
          (genSchurComplement₁₁ (mechFlowCoupling (i₁ := i₁) (i₄ := i₄) J₂₅ J₃₅)
            (flowMechCoupling (i₁ := i₁) (i₄ := i₄) J₅₂ J₅₃)
            (fromBlocks J₄₄ J₄₅ J₅₄ J₅₅) Ainv).toBlocks₂₂ J₅₄ J₄₄Inv J₄₅) * PInv = 1) :
    (fromBlocks (contactJacobian J₁₁ J₁₂ J₂₁ J₂₂ J₂₃ J₃₂ J₃₃)
        (mechFlowCoupling (i₁ := i₁) (i₄ := i₄) J₂₅ J₃₅)
        (flowMechCoupling (i₁ := i₁) (i₄ := i₄) J₅₂ J₅₃) (fromBlocks J₄₄ J₄₅ J₅₄ J₅₅) *
      fromBlocks (rightContactTransform (is := i₃) D₂₂Inv J₂₁) 0 0
        (1 : Matrix (i₄ ⊕ i₅) (i₄ ⊕ i₅) R) * PInv - 1) ^ 3 = 0 := by
  let L_A := blockLowerShear
    (colBlockPair (transformError₂₁ J₂₂ D₂₂Inv J₂₁) (-(J₃₂ * D₂₂Inv * J₂₁)) * Jtilde₁₁Inv)
  let L_S := blockLowerShear (J₅₄ * J₄₄Inv)
  have hJQP := transformed_mul_nestedPrecond_inv_eq_mul_diagL J₁₁ J₁₂ J₂₁ J₂₂ J₂₃ J₃₂ J₃₃ J₂₅ J₃₅
    J₅₂ J₅₃ J₄₄ J₄₅ J₅₄ J₅₅
    (genSchurComplement₁₁ (mechFlowCoupling (i₁ := i₁) (i₄ := i₄) J₂₅ J₃₅)
      (flowMechCoupling (i₁ := i₁) (i₄ := i₄) J₅₂ J₅₃)
      (fromBlocks J₄₄ J₄₅ J₅₄ J₅₅) Ainv).toBlocks₂₂ D₂₂Inv hA hSfs hJ11 hJ11' hJ44 hJ44' hP
  have hS_eq := exactSchur_eq_secondSchurFlow J₂₅ J₃₅ J₅₂ J₅₃ J₄₄ J₄₅ J₅₄ J₅₅ Ainv
  have hJPhat := fromBlocks_mul_blockDU_inv (A := contactJacobian J₁₁ J₁₂ J₂₁ J₂₂ J₂₃ J₃₂ J₃₃)
    (mechFlowCoupling (i₁ := i₁) (i₄ := i₄) J₂₅ J₃₅)
    (flowMechCoupling (i₁ := i₁) (i₄ := i₄) J₅₂ J₅₃) (fromBlocks J₄₄ J₄₅ J₅₄ J₅₅)
    hA (by rw [hS_eq]; exact hSfs)
  have hM : fromBlocks (contactJacobian J₁₁ J₁₂ J₂₁ J₂₂ J₂₃ J₃₂ J₃₃)
        (mechFlowCoupling (i₁ := i₁) (i₄ := i₄) J₂₅ J₃₅)
        (flowMechCoupling (i₁ := i₁) (i₄ := i₄) J₅₂ J₅₃) (fromBlocks J₄₄ J₄₅ J₅₄ J₅₅) *
      fromBlocks (rightContactTransform (is := i₃) D₂₂Inv J₂₁) 0 0
        (1 : Matrix (i₄ ⊕ i₅) (i₄ ⊕ i₅) R) * PInv =
      fromBlocks L_A 0 (flowMechCoupling (i₁ := i₁) (i₄ := i₄) J₅₂ J₅₃ * Ainv * L_A) L_S := by
    rw [hJQP, hJPhat, blockLDUL_eq_fromBlocks, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rfl
  let N_A := L_A - 1
  let N_S := L_S - 1
  let K := flowMechCoupling (i₁ := i₁) (i₄ := i₄) J₅₂ J₅₃ * Ainv * L_A
  have hNA2 : N_A * N_A = 0 := by
    rw [show N_A = blockLDUL
      (colBlockPair (transformError₂₁ J₂₂ D₂₂Inv J₂₁) (-(J₃₂ * D₂₂Inv * J₂₁))) Jtilde₁₁Inv - 1
      from rfl]
    simpa [sq] using blockLDUL_sub_one_sq
      (colBlockPair (transformError₂₁ J₂₂ D₂₂Inv J₂₁) (-(J₃₂ * D₂₂Inv * J₂₁))) Jtilde₁₁Inv
  have hNS2 : N_S * N_S = 0 := by
    rw [show N_S = blockLDUL J₅₄ J₄₄Inv - 1 from rfl]
    simpa [sq] using blockLDUL_sub_one_sq J₅₄ J₄₄Inv
  have hNSK : N_S * K = 0 := by
    have hNS_eq : N_S = fromBlocks 0 0 (J₅₄ * J₄₄Inv) 0 := by
      rw [show N_S = blockLowerShear (J₅₄ * J₄₄Inv) - 1 from rfl, blockLowerShear_def,
        ← fromBlocks_one, fromBlocks_sub_eq]
      simp
    have hK_top : ∀ r : i₄, ∀ c, K (Sum.inl r) c = 0 := fun r c ↦ by
      have hC0 : ∀ x, flowMechCoupling (i₁ := i₁) (i₄ := i₄) J₅₂ J₅₃ (Sum.inl r) x = 0 := fun x ↦ by
        cases x <;> simp [flowMechCoupling_def]
      simp [K, Matrix.mul_apply, hC0]
    ext r c; rw [hNS_eq]
    cases r with
    | inl r₄ => simp [Matrix.mul_apply]
    | inr r₅ => simp [Matrix.mul_apply, hK_top]
  have hMsub : fromBlocks (contactJacobian J₁₁ J₁₂ J₂₁ J₂₂ J₂₃ J₃₂ J₃₃)
        (mechFlowCoupling (i₁ := i₁) (i₄ := i₄) J₂₅ J₃₅)
        (flowMechCoupling (i₁ := i₁) (i₄ := i₄) J₅₂ J₅₃) (fromBlocks J₄₄ J₄₅ J₅₄ J₅₅) *
      fromBlocks (rightContactTransform (is := i₃) D₂₂Inv J₂₁) 0 0
        (1 : Matrix (i₄ ⊕ i₅) (i₄ ⊕ i₅) R) * PInv - 1 = fromBlocks N_A 0 K N_S := by
    rw [hM, ← fromBlocks_one, fromBlocks_sub_eq]; simp [N_A, N_S, K]
  rw [hMsub, pow_succ, pow_succ, pow_one, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, hNA2, hNS2, hNSK, Matrix.mul_assoc]
  simp [fromBlocks_zero]

end SpectralEquivalence

section ErratumBCounterexample

private theorem ofConst_add (x y : ℝ) :
    (Matrix.of (fun _ _ : Fin 1 ↦ x)) + Matrix.of (fun _ _ : Fin 1 ↦ y) =
      Matrix.of (fun _ _ : Fin 1 ↦ x + y) := by ext; rfl

private theorem ofConst_sub (x y : ℝ) :
    (Matrix.of (fun _ _ : Fin 1 ↦ x)) - Matrix.of (fun _ _ : Fin 1 ↦ y) =
      Matrix.of (fun _ _ : Fin 1 ↦ x - y) := by ext; rfl

private theorem ofConst_neg (x : ℝ) :
    -(Matrix.of (fun _ _ : Fin 1 ↦ x)) = Matrix.of (fun _ _ : Fin 1 ↦ -x) := by ext; rfl

private theorem ofConst_mul (x y : ℝ) :
    (Matrix.of (fun _ _ : Fin 1 ↦ x)) * Matrix.of (fun _ _ : Fin 1 ↦ y) =
      Matrix.of (fun _ _ : Fin 1 ↦ x * y) := by ext; simp [Matrix.mul_apply]

private theorem ofConst_zero : Matrix.of (fun _ _ : Fin 1 ↦ (0 : ℝ)) = 0 := by ext; rfl

private theorem ofConst_one : Matrix.of (fun _ _ : Fin 1 ↦ (1 : ℝ)) = 1 := by
  ext i j; fin_cases i; fin_cases j; simp

private theorem fin1_eq_iff (a b : Fin 1) : (a = b) ↔ True := by simp [Subsingleton.elim a b]

/-- Sharpness of nilpotency index `3` for the nested 5-block preconditioner:
there exists an explicit `5 × 5` real mixed-dimensional contact poromechanics Jacobian on `Fin 1`
blocks (with singular sticking contact block `J₁₁ = 0`) satisfying all exact-arithmetic hypotheses
(`A`, `J̃₁₁`, `S¹`, `J₄₄`, `S_exact`, and `P` all invertible with exact Schur complements) such
that the preconditioned matrix `M = J * Q_r * P⁻¹` satisfies `(M - 1) ^ 2 ≠ 0` while
`(M - 1) ^ 3 = 0`. -/
theorem exists_exact_nestedPrecond_sub_one_sq_ne_zero :
    let m0 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 0
    let m1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let m2 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    let A := contactJacobian m0 m1 m1 m2 m1 m1 m1
    let B := mechFlowCoupling (i₁ := Fin 1) (i₄ := Fin 1) m0 m0
    let C := flowMechCoupling (i₁ := Fin 1) (i₄ := Fin 1) m0 m1
    let D := fromBlocks m1 m0 m0 m1
    let J := fromBlocks A B C D
    let Q := fromBlocks (rightContactTransform (is := Fin 1) m1 m1) 0 0
      (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    let Jtilde₁₁ := transformedPivot₁₁ m0 m1 m1 m1
    let E₂₁ := transformError₂₁ m2 m1 m1
    let Jtilde₃₁ := -(m1 * m1 * m1)
    ∃ (Ainv : Matrix (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) ℝ)
      (SfsInv : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
      (Jtilde₁₁Inv J₄₄Inv : Matrix (Fin 1) (Fin 1) ℝ)
      (PInv : Matrix ((Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) ⊕ (Fin 1 ⊕ Fin 1))
        ((Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) ⊕ (Fin 1 ⊕ Fin 1)) ℝ),
      m0.det = 0 ∧ A * Ainv = 1 ∧
      secondSchurFlow m1 m0 m0 (genSchurComplement₁₁ B C D Ainv).toBlocks₂₂ * SfsInv = 1 ∧
      Jtilde₁₁ * Jtilde₁₁Inv = 1 ∧ Jtilde₁₁Inv * Jtilde₁₁ = 1 ∧
      m1 * J₄₄Inv = 1 ∧ J₄₄Inv * m1 = 1 ∧
      nestedPrecond Jtilde₁₁ m1 (m2 + -(E₂₁ * Jtilde₁₁Inv * m1)) m1
        (m1 - Jtilde₃₁ * Jtilde₁₁Inv * m1) m1 m0 m0 m1 m0
        (thirdSchurPivot (genSchurComplement₁₁ B C D Ainv).toBlocks₂₂ m0 J₄₄Inv m0) * PInv = 1 ∧
      (J * Q * PInv - 1) ^ 2 ≠ 0 ∧ (J * Q * PInv - 1) ^ 3 = 0 := by
  intro m0 m1 m2 A B C D J Q Jtilde₁₁ E₂₁ Jtilde₃₁
  let mn1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1
  let r1n1 : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.of fun _ ↦ Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ))
  let Ainv : Matrix (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) ℝ :=
    fromBlocks mn1 r1n1 (colBlockPair m1 mn1) (fromBlocks m0 m0 m0 m1)
  let PAinv : Matrix (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) ℝ :=
    fromBlocks mn1 r1n1 0 (fromBlocks m1 mn1 m0 m1)
  let PInv : Matrix ((Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) ⊕ (Fin 1 ⊕ Fin 1))
      ((Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) ⊕ (Fin 1 ⊕ Fin 1)) ℝ := fromBlocks PAinv 0 0 1
  have hB0 : B = 0 := by
    ext r c; rcases r with r₁ | (r₂ | r₃) <;> rcases c with c₄ | c₅ <;>
      simp [B, mechFlowCoupling_def, colBlockPair_apply_inl, colBlockPair_apply_inr, m0]
  have hD1 : D = 1 := by
    rw [show D = fromBlocks m1 m0 m0 m1 from rfl, show m1 = 1 from ofConst_one,
      show m0 = 0 from ofConst_zero, fromBlocks_one]
  have hS_exact : genSchurComplement₁₁ B C D Ainv = 1 := by
    rw [hB0, genSchurComplement₁₁_zero_left, hD1]
  have hS2_55 : (genSchurComplement₁₁ B C D Ainv).toBlocks₂₂ = m1 := by
    rw [hS_exact, ← fromBlocks_one, toBlocks_fromBlocks₂₂, ← ofConst_one]
  have hS3_55 :
      thirdSchurPivot (genSchurComplement₁₁ B C D Ainv).toBlocks₂₂ m0 m1 m0 = m1 := by
    rw [thirdSchurPivot_def, hS2_55]; simp only [m0, m1, ofConst_mul, ofConst_sub]; norm_num
  have hJtilde₁₁ : Jtilde₁₁ = mn1 := by
    simp only [Jtilde₁₁, transformedPivot₁₁_def, m0, m1, mn1, ofConst_mul, ofConst_sub]; norm_num
  have hE₂₁ : E₂₁ = mn1 := by
    simp only [E₂₁, transformError₂₁_def, ← ofConst_one, m2, m1, mn1, ofConst_mul, ofConst_sub]
    norm_num
  have hJtilde₃₁ : Jtilde₃₁ = mn1 := by
    simp only [Jtilde₃₁, m1, mn1, ofConst_mul, ofConst_neg]; norm_num
  have hS1_22 : m2 + -(E₂₁ * mn1 * m1) = m1 := by
    rw [hE₂₁]; simp only [m2, mn1, m1, ofConst_mul, ofConst_neg, ofConst_add]; norm_num
  have hS1_32 : m1 - Jtilde₃₁ * mn1 * m1 = m0 := by
    rw [hJtilde₃₁]; simp only [m1, mn1, m0, ofConst_mul, ofConst_sub]; norm_num
  have hdet0 : m0.det = 0 := by rw [show m0 = 0 from ofConst_zero, det_zero]
  have hA : A * Ainv = 1 := by
    ext r c; rcases r with r₁ | (r₂ | r₃) <;> rcases c with c₁ | (c₂ | c₃) <;>
    · simp only [A, Ainv, contactJacobian_def, rowBlockLeft_apply_inl, rowBlockLeft_apply_inr,
        colBlockTop_apply_inl, colBlockTop_apply_inr, colBlockPair_apply_inl,
        colBlockPair_apply_inr, r1n1, m0, m1, m2, mn1, Matrix.mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_one, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.one_apply,
        Sum.inl.injEq, Sum.inr.injEq, fin1_eq_iff, ite_true]
      norm_num
  have hSfs : secondSchurFlow m1 m0 m0 (genSchurComplement₁₁ B C D Ainv).toBlocks₂₂ * 1 = 1 := by
    rw [hS2_55, secondSchurFlow_def, show fromBlocks m1 m0 m0 m1 = D from rfl, hD1, Matrix.one_mul]
  have hJ11 : Jtilde₁₁ * mn1 = 1 := by
    rw [hJtilde₁₁]; simp only [mn1, ofConst_mul, ← ofConst_one]; norm_num
  have hJ11' : mn1 * Jtilde₁₁ = 1 := by
    rw [hJtilde₁₁]; simp only [mn1, ofConst_mul, ← ofConst_one]; norm_num
  have hJ44 : m1 * m1 = 1 := by simp only [m1, ofConst_mul, ← ofConst_one]; norm_num
  have hPA : fromBlocks Jtilde₁₁ (rowBlockLeft m1) 0 (fromBlocks m1 m1 m0 m1) * PAinv = 1 := by
    rw [hJtilde₁₁]; ext r c; rcases r with r₁ | (r₂ | r₃) <;> rcases c with c₁ | (c₂ | c₃) <;>
    · simp only [PAinv, rowBlockLeft_apply_inl, rowBlockLeft_apply_inr, r1n1, m0, m1, mn1,
        Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.of_apply, Sum.elim_inl,
        Sum.elim_inr, Matrix.one_apply, Matrix.zero_apply, Sum.inl.injEq, Sum.inr.injEq,
        fin1_eq_iff, ite_true]
      norm_num
  have hP : nestedPrecond Jtilde₁₁ m1 (m2 + -(E₂₁ * mn1 * m1)) m1 (m1 - Jtilde₃₁ * mn1 * m1) m1 m0
      m0 m1 m0 (thirdSchurPivot (genSchurComplement₁₁ B C D Ainv).toBlocks₂₂ m0 m1 m0) *
      PInv = 1 := by
    rw [nestedPrecond_def, hS1_22, hS1_32, hS3_55, show mechFlowCoupling m0 m0 = B from rfl, hB0,
      show fromBlocks m1 m0 0 m1 = 1 from hD1,
      show PInv = fromBlocks PAinv 0 0 1 from rfl, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add]
    rw [hPA, fromBlocks_one]
  have hcube : (J * Q * PInv - 1) ^ 3 = 0 :=
    transformed_mul_nestedPrecond_inv_sub_one_cube m0 m1 m1 m2 m1 m1 m1 m0 m0 m0 m1 m1 m0 m0 m1 m1
      hA hSfs hJ11 hJ11' hJ44 hJ44 hP
  have hsq_ne : (J * Q * PInv - 1) ^ 2 ≠ 0 := by
    let L_A := blockLowerShear (colBlockPair E₂₁ Jtilde₃₁ * mn1)
    let L_S := blockLowerShear (m0 * m1)
    have hLS1 : L_S = 1 := by
      have h0 : m0 * m1 = 0 := by simp only [m0, m1, ofConst_mul, ← ofConst_zero]; norm_num
      rw [show L_S = blockLowerShear (m0 * m1) from rfl, h0, blockLowerShear_zero]
    have hJQP := transformed_mul_nestedPrecond_inv_eq_mul_diagL m0 m1 m1 m2 m1 m1 m1 m0 m0 m0 m1
      m1 m0 m0 m1 (genSchurComplement₁₁ B C D Ainv).toBlocks₂₂ m1 hA hSfs hJ11 hJ11' hJ44 hJ44 hP
    have hJPhat : J * blockDUInv Ainv B 1 = fromBlocks 1 0 (C * Ainv) 1 := by
      rw [show J = fromBlocks A B C D from rfl,
        fromBlocks_mul_blockDU_inv B C D hA (by rw [hS_exact, Matrix.one_mul]),
        blockLDUL_eq_fromBlocks]
    have hMsub : J * Q * PInv - 1 = fromBlocks (L_A - 1) 0 (C * Ainv * L_A) 0 := by
      rw [show J * Q * PInv = (J * blockDUInv Ainv B 1) * fromBlocks L_A 0 0 L_S from hJQP,
        hJPhat, hLS1, fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      rw [show (1 : Matrix ((Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) ⊕ (Fin 1 ⊕ Fin 1))
          ((Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) ⊕ (Fin 1 ⊕ Fin 1)) ℝ) =
        fromBlocks 1 0 0 1 from fromBlocks_one.symm, fromBlocks_sub_eq]; simp
    have hMsq : (J * Q * PInv - 1) ^ 2 = fromBlocks 0 0 (C * Ainv * L_A * (L_A - 1)) 0 := by
      have hNA2 : (L_A - 1) * (L_A - 1) = 0 := by
        rw [show L_A = blockLDUL (colBlockPair E₂₁ Jtilde₃₁) mn1 from rfl]
        simpa [sq] using blockLDUL_sub_one_sq (colBlockPair E₂₁ Jtilde₃₁) mn1
      rw [sq, hMsub, fromBlocks_multiply]; simp [hNA2]
    intro hzero; rw [hMsq] at hzero
    have hentry := congrFun (congrFun hzero (Sum.inr (Sum.inr 0))) (Sum.inl (Sum.inl 0))
    rw [fromBlocks_apply₂₁, Matrix.zero_apply] at hentry
    have hLA_eq : L_A = fromBlocks 1 0 (colBlockPair m1 m1) 1 := by
      rw [show L_A = blockLowerShear (colBlockPair E₂₁ Jtilde₃₁ * mn1) from rfl,
        blockLowerShear_def, colBlockPair_mul, hE₂₁, hJtilde₃₁]
      congr 2 <;> (simp only [mn1, m1, ofConst_mul]; norm_num)
    have hLA_sub : L_A - 1 = fromBlocks 0 0 (colBlockPair m1 m1) 0 := by
      rw [hLA_eq, show (1 : Matrix (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) ℝ) =
        fromBlocks 1 0 0 1 from fromBlocks_one.symm, fromBlocks_sub_eq]; simp
    rw [hLA_sub, hLA_eq] at hentry
    simp only [C, Ainv, flowMechCoupling_def, colBlockPair_apply_inl, colBlockPair_apply_inr, r1n1,
      m0, m1, mn1, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.of_apply, Sum.elim_inl,
      Sum.elim_inr, Matrix.one_apply, Matrix.zero_apply] at hentry
    norm_num at hentry
  exact ⟨Ainv, 1, mn1, m1, PInv, hdet0, hA, hSfs, hJ11, hJ11', hJ44, hJ44, hP, hsq_ne, hcube⟩

end ErratumBCounterexample

/-! ### 6. Fixed-Stress Stabilization Coefficients -/

section FixedStressCoefficients

/-- Inverse Biot modulus `1 / M = (α - φ₀) * (1 - α) / (lam + 2 / 3 * G)`. -/
noncomputable def biotModulusInv (α φ₀ lam G : ℝ) : ℝ :=
  (α - φ₀) * (1 - α) / (lam + 2 / 3 * G)

/-- Definitional equation for `biotModulusInv`. -/
theorem biotModulusInv_def (α φ₀ lam G : ℝ) :
    biotModulusInv α φ₀ lam G = (α - φ₀) * (1 - α) / (lam + 2 / 3 * G) := by
  unfold biotModulusInv; rfl

/-- Positivity of `biotModulusInv` under physical poroelastic parameter ranges
`φ₀ < α < 1`, `0 < lam`, `0 ≤ G`. -/
theorem biotModulusInv_pos {α φ₀ lam G : ℝ} (hφα : φ₀ < α) (hα1 : α < 1) (hlam : 0 < lam)
    (hG : 0 ≤ G) : 0 < biotModulusInv α φ₀ lam G := by
  rw [biotModulusInv_def]
  have h1 : 0 < α - φ₀ := sub_pos.mpr hφα
  have h2 : 0 < 1 - α := sub_pos.mpr hα1
  have h3 : 0 < lam + 2 / 3 * G := by linarith
  positivity

/-- Classical matrix fixed-stress stabilization coefficient `l_mat = α² / (2 * G / D + lam)`. -/
noncomputable def fixedStressMatrixCoef (α G lam : ℝ) (D : ℕ) : ℝ :=
  α ^ 2 / (2 * G / D + lam)

/-- Definitional equation for `fixedStressMatrixCoef`. -/
theorem fixedStressMatrixCoef_def (α G lam : ℝ) (D : ℕ) :
    fixedStressMatrixCoef α G lam D = α ^ 2 / (2 * G / D + lam) := by
  unfold fixedStressMatrixCoef; rfl

/-- Positivity of `fixedStressMatrixCoef` when `α ≠ 0`, `0 ≤ G`, `0 < lam`, and `0 < D`. -/
theorem fixedStressMatrixCoef_pos {α G lam : ℝ} {D : ℕ} (hα : α ≠ 0) (hG : 0 ≤ G)
    (hlam : 0 < lam) (hD : 0 < D) : 0 < fixedStressMatrixCoef α G lam D := by
  rw [fixedStressMatrixCoef_def]
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hden : 0 < 2 * G / D + lam := by
    have : 0 ≤ 2 * G / D := by positivity
    linarith
  exact div_pos (sq_pos_of_ne_zero hα) hden

/-- Fracture fixed-stress stabilization coefficient
`l_frac = u_n * α² * c_f / (lam * (invM + φ * c_f))`. -/
noncomputable def fixedStressFractureCoef (u_n α c_f lam invM φ : ℝ) : ℝ :=
  u_n * α ^ 2 * c_f / (lam * (invM + φ * c_f))

/-- Definitional equation for `fixedStressFractureCoef`. -/
theorem fixedStressFractureCoef_def (u_n α c_f lam invM φ : ℝ) :
    fixedStressFractureCoef u_n α c_f lam invM φ =
      u_n * α ^ 2 * c_f / (lam * (invM + φ * c_f)) := by
  unfold fixedStressFractureCoef; rfl

/-- Positivity of `fixedStressFractureCoef` under physical positive parameters. -/
theorem fixedStressFractureCoef_pos {u_n α c_f lam invM φ : ℝ} (hu : 0 < u_n) (hα : α ≠ 0)
    (hcf : 0 < c_f) (hlam : 0 < lam) (hinvM : 0 < invM) (hφ : 0 ≤ φ) :
    0 < fixedStressFractureCoef u_n α c_f lam invM φ := by
  rw [fixedStressFractureCoef_def]
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  have hden : 0 < lam * (invM + φ * c_f) := by
    have : 0 ≤ φ * c_f := by positivity
    have : 0 < invM + φ * c_f := by linarith
    positivity
  positivity

/-- Algebraic identity equating the sequential fracture stabilization coefficient
`γ_c = (a₀ * c_f) / (lam * β - 1)` (with `β = invM / α² + c_f * φ₀ / α² + 1 / lam`) and the
preconditioner coefficient `fixedStressFractureCoef a₀ α c_f lam invM φ₀`. -/
theorem gammaC_eq_fixedStressFractureCoef {a₀ α c_f lam invM φ₀ : ℝ} (hα : α ≠ 0)
    (hlam : lam ≠ 0) :
    let β := invM / α ^ 2 + c_f * φ₀ / α ^ 2 + 1 / lam
    let γ_c := (a₀ * c_f) / (lam * β - 1)
    γ_c = fixedStressFractureCoef a₀ α c_f lam invM φ₀ := by
  intro β γ_c
  rw [fixedStressFractureCoef_def]
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
  have hβ_sub : lam * β - 1 = lam * (invM + φ₀ * c_f) / α ^ 2 := by
    simp only [β]; field_simp [hα2, hlam]; ring
  simp only [γ_c, hβ_sub]
  by_cases hden : invM + φ₀ * c_f = 0
  · simp [hden]
  · field_simp [hα2, hlam, hden]

end FixedStressCoefficients

end Papers.arxiv_2501_07441.Poromechanics
