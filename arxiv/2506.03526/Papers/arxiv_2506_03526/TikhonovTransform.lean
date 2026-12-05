module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dakang Cen, Wenlong Zhang, Junbin Zhong, "A randomized progressive iterative regularization method
for data fitting problems", arXiv:2506.03526 (2025), https://arxiv.org/abs/2506.03526. Original
paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2506_03526.SpectralContraction

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Generalized Tikhonov Transformation and Deterministic Energy Estimate (Section 5)

This module formalizes the two-step denoising comparison, change of variables, variational
equation, and deterministic spectral Cauchy–Schwarz error bound from Section 5 of Cen, Zhang, and
Zhong, *A randomized progressive iterative regularization method for data fitting problems*
(`arXiv:2506.03526`):

1. **Two-step denoising and direct Tikhonov uniqueness**:
   `twoStepDenoiseVec`, `twoStepDenoiseVec_isUniqueMin`, `twoStepFitSol`,
   `twoStepFitSol_isUniqueMin`, `curveTikhonov_excess`, and `isUniqueMin_curveTikhonov`.
2. **Generalized Tikhonov transformation (`Γ * B = 1`, `Q = A * B`)**:
   `tikhonovTransformed_conj_gram_eq`, `curveTikhonov_obj_comp_eq`,
   `tikhonovTransformedSol_mulVec_eq`, `tikhonovTransformed_variational_eq`,
   `euclidNormSq_tikhonov_eq_tikhonovObjective`, and `isUniqueMin_tikhonovTransformed`.
3. **Energy norm, spectral expansion, and deterministic error estimate**:
   `lambdaNormSq_tikhonovTransformed_sub_eq`, `spectralEigenvalue_eigenvector_variational`,
   `spectralImageUnitVec`, `euclidNormSq_spectralImageUnitVec_le_one`,
   `sq_dotProduct_mulVec_le_lambdaNormSq_mul_spectral`, and
   `euclidNormSq_tikhonovTransformed_sub_le`.

## Main declarations

- `Papers.arxiv_2506_03526.twoStepDenoiseVec`,
  `Papers.arxiv_2506_03526.twoStepDenoiseVec_isUniqueMin`,
  `Papers.arxiv_2506_03526.twoStepFitSol`,
  `Papers.arxiv_2506_03526.twoStepFitSol_isUniqueMin`
- `Papers.arxiv_2506_03526.curveTikhonov_excess`,
  `Papers.arxiv_2506_03526.isUniqueMin_curveTikhonov`
- `Papers.arxiv_2506_03526.tikhonovTransformed_conj_gram_eq`,
  `Papers.arxiv_2506_03526.curveTikhonov_obj_comp_eq`,
  `Papers.arxiv_2506_03526.tikhonovTransformedSol_mulVec_eq`,
  `Papers.arxiv_2506_03526.tikhonovTransformed_variational_eq`,
  `Papers.arxiv_2506_03526.euclidNormSq_tikhonov_eq_tikhonovObjective`,
  `Papers.arxiv_2506_03526.isUniqueMin_tikhonovTransformed`
- `Papers.arxiv_2506_03526.lambdaNormSq_tikhonovTransformed_sub_eq`,
  `Papers.arxiv_2506_03526.spectralEigenvalue_eigenvector_variational`,
  `Papers.arxiv_2506_03526.spectralImageUnitVec`,
  `Papers.arxiv_2506_03526.sq_dotProduct_mulVec_le_lambdaNormSq_mul_spectral`,
  `Papers.arxiv_2506_03526.euclidNormSq_tikhonovTransformed_sub_le`

## Source correspondence

- `2025_data_fitting_01.tex`, Section 5 (lines 436–500, eqs. `(437)`, `(438)`, `(441)`–`(446)`,
  `(Sto-err-1)`, `(Sto-err-3)`–`(Sto-err-5)`).

## Formalization Notes

- Equation `(Q-mini-1)` (line 454) omits the square on `‖Q pHat - q^e‖`;
  `isUniqueMin_tikhonovTransformed` uses the squared misfit matching `(Sto-err-1)`.
- Change of variables `Γ * B = 1` with `IsUnit B` accommodates nonsingular negative-definite `Γ`
  from Section 7; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2506_03526

open scoped ComplexOrder Matrix InnerProductSpace

/-! ### 1. Two-step denoising, direct Tikhonov uniqueness, and transformed problem -/

section TikhonovTransformation

/-- First stage of two-step denoising: `u* = (1 + lam • Lᵀ L)⁻¹ q^e`. -/
noncomputable def twoStepDenoiseVec {k m : Type*} [Fintype k] [Fintype m] [DecidableEq m]
    (L : Matrix k m ℝ) (qNoisy : m → ℝ) (lam : ℝ) : m → ℝ :=
  (1 + lam • (Lᵀ * L))⁻¹ *ᵥ qNoisy

/-- Definitional formula for `twoStepDenoiseVec`. -/
theorem twoStepDenoiseVec_def {k m : Type*} [Fintype k] [Fintype m] [DecidableEq m]
    (L : Matrix k m ℝ) (qNoisy : m → ℝ) (lam : ℝ) :
    twoStepDenoiseVec L qNoisy lam = (1 + lam • (Lᵀ * L))⁻¹ *ᵥ qNoisy := by rfl

/-- Second stage of two-step fitting: `p* = (Aᵀ A)⁻¹ Aᵀ u*`. -/
noncomputable def twoStepFitSol {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (uStar : m → ℝ) : n → ℝ :=
  (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ uStar)

/-- Definitional formula for `twoStepFitSol`. -/
theorem twoStepFitSol_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (uStar : m → ℝ) :
    twoStepFitSol A uStar = (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ uStar) := by rfl

/-- Exact variational excess identity for `curveTikhonovSol` (`0 < lam`, injective `Γ`). -/
theorem curveTikhonov_excess {m k n : Type*} [Fintype m] [Fintype k] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {Γ : Matrix k n ℝ} (hΓ : Function.Injective Γ.mulVec) (q : m → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (p : n → ℝ) :
    let pStar := curveTikhonovSol A Γ q lam
    (∑ i : m, ((A *ᵥ p - q) i) ^ 2 + lam * ∑ j : k, ((Γ *ᵥ p) j) ^ 2) -
      (∑ i : m, ((A *ᵥ pStar - q) i) ^ 2 + lam * ∑ j : k, ((Γ *ᵥ pStar) j) ^ 2) =
      ∑ i : m, ((A *ᵥ (p - pStar)) i) ^ 2 + lam * ∑ j : k, ((Γ *ᵥ (p - pStar)) j) ^ 2 := by
  intro pStar
  have hPD := posDef_transpose_mul_self_add_smul_gram A hlam hΓ
  have hdet : IsUnit (Aᵀ * A + lam • (Γᵀ * Γ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit
  have hnormal : (Aᵀ * A + lam • (Γᵀ * Γ)) *ᵥ pStar = Aᵀ *ᵥ q := by
    dsimp only [pStar]
    rw [curveTikhonovSol_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]
  set d := p - pStar
  have hp : p = pStar + d := (add_sub_cancel pStar p).symm
  have hcross : ∑ i : m, (A *ᵥ pStar - q) i * (A *ᵥ d) i +
      lam * ∑ j : k, (Γ *ᵥ pStar) j * (Γ *ᵥ d) j = 0 := by
    calc ∑ i : m, (A *ᵥ pStar - q) i * (A *ᵥ d) i +
          lam * ∑ j : k, (Γ *ᵥ pStar) j * (Γ *ᵥ d) j
        = ((A *ᵥ d) ⬝ᵥ (A *ᵥ pStar) - (A *ᵥ d) ⬝ᵥ q) +
            lam * ((Γ *ᵥ d) ⬝ᵥ (Γ *ᵥ pStar)) := by
            simp only [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
            congr 1
            · congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
            · congr 1; refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = d ⬝ᵥ ((Aᵀ * A + lam • (Γᵀ * Γ)) *ᵥ pStar - Aᵀ *ᵥ q) := by
            simp only [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
              dotProduct_sub, dotProduct_add, dotProduct_smul, Matrix.dotProduct_mulVec,
              Matrix.vecMul_transpose, smul_eq_mul]
            ring
      _ = 0 := by
            rw [hnormal, sub_self, dotProduct_zero]
  have hexp1 : ∑ i : m, ((A *ᵥ p - q) i) ^ 2 =
      ∑ i : m, ((A *ᵥ pStar - q) i) ^ 2 + 2 * ∑ i : m, (A *ᵥ pStar - q) i * (A *ᵥ d) i +
        ∑ i : m, ((A *ᵥ d) i) ^ 2 := by
    have hs : ∀ i : m, (A *ᵥ p - q) i = (A *ᵥ pStar - q) i + (A *ᵥ d) i := by
      intro i
      rw [hp, Matrix.mulVec_add]
      change (A *ᵥ pStar) i + (A *ᵥ d) i - q i = (A *ᵥ pStar) i - q i + (A *ᵥ d) i
      ring
    simp_rw [hs, add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hexp2 : ∑ j : k, ((Γ *ᵥ p) j) ^ 2 =
      ∑ j : k, ((Γ *ᵥ pStar) j) ^ 2 + 2 * ∑ j : k, (Γ *ᵥ pStar) j * (Γ *ᵥ d) j +
        ∑ j : k, ((Γ *ᵥ d) j) ^ 2 := by
    have hs : ∀ j : k, (Γ *ᵥ p) j = (Γ *ᵥ pStar) j + (Γ *ᵥ d) j := by
      intro j
      rw [hp, Matrix.mulVec_add]
      rfl
    simp_rw [hs, add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp1, hexp2]
  linarith

/-- Global unique minimization theorem for the curve Tikhonov objective (`0 < lam`, injective `Γ`).
-/
theorem isUniqueMin_curveTikhonov {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) {Γ : Matrix k n ℝ} (hΓ : Function.Injective Γ.mulVec)
    (q : m → ℝ) {lam : ℝ} (hlam : 0 < lam) (p : n → ℝ) :
    (∑ i : m, ((A *ᵥ p - q) i) ^ 2 + lam * ∑ j : k, ((Γ *ᵥ p) j) ^ 2 ≤
      ∑ i : m, ((A *ᵥ curveTikhonovSol A Γ q lam - q) i) ^ 2 +
        lam * ∑ j : k, ((Γ *ᵥ curveTikhonovSol A Γ q lam) j) ^ 2) ↔
      p = curveTikhonovSol A Γ q lam := by
  refine ⟨fun hle ↦ ?_, fun hp ↦ hp ▸ le_rfl⟩
  have hex := curveTikhonov_excess A hΓ q hlam p
  have hnonneg1 : 0 ≤ ∑ i : m, ((A *ᵥ (p - curveTikhonovSol A Γ q lam)) i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnonneg2 : 0 ≤ lam * ∑ j : k, ((Γ *ᵥ (p - curveTikhonovSol A Γ q lam)) j) ^ 2 :=
    mul_nonneg hlam.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hzero : lam * ∑ j : k, ((Γ *ᵥ (p - curveTikhonovSol A Γ q lam)) j) ^ 2 = 0 := by linarith
  have hsum0 : ∑ j : k, ((Γ *ᵥ (p - curveTikhonovSol A Γ q lam)) j) ^ 2 = 0 :=
    (mul_eq_zero.mp hzero).resolve_left hlam.ne'
  have hG0 : Γ *ᵥ (p - curveTikhonovSol A Γ q lam) = 0 := by
    ext j
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum0 j
      (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp this
  exact sub_eq_zero.mp (hΓ (by simpa using hG0))

/-- Unique global minimization for the first stage of two-step denoising: for `0 ≤ lam`,
`u* = (1 + lam • Lᵀ * L)⁻¹ *ᵥ q^e` uniquely minimizes `‖u - q^e‖₂² + lam * ‖L *ᵥ u‖₂²`. -/
theorem twoStepDenoiseVec_isUniqueMin {k m : Type*} [Fintype k] [Fintype m] [DecidableEq m]
    (L : Matrix k m ℝ) (qNoisy : m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (u : m → ℝ) :
    let uStar := twoStepDenoiseVec L qNoisy lam
    (euclidNormSq (u - qNoisy) + lam * euclidNormSq (L *ᵥ u) ≤
      euclidNormSq (uStar - qNoisy) + lam * euclidNormSq (L *ᵥ uStar)) ↔ u = uStar := by
  intro uStar
  have hPD : (1 + lam • (Lᵀ * L)).PosDef := posDef_one_add_smul_gram L hlam
  have hdet : IsUnit (1 + lam • (Lᵀ * L)).det := (Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit
  have hnorm : (1 + lam • (Lᵀ * L)) *ᵥ uStar = qNoisy := by
    dsimp only [uStar]
    rw [twoStepDenoiseVec_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]
  set d := u - uStar
  have hu : u = uStar + d := (add_sub_cancel uStar u).symm
  have hcross : (uStar - qNoisy) ⬝ᵥ d + lam * ((L *ᵥ uStar) ⬝ᵥ (L *ᵥ d)) = 0 := by
    have hl : (uStar - qNoisy) ⬝ᵥ d + lam * ((L *ᵥ uStar) ⬝ᵥ (L *ᵥ d)) =
        ((1 + lam • (Lᵀ * L)) *ᵥ uStar - qNoisy) ⬝ᵥ d := by
      have h1 : (L *ᵥ uStar) ⬝ᵥ (L *ᵥ d) = ((Lᵀ * L) *ᵥ uStar) ⬝ᵥ d := by
        rw [← Matrix.dotProduct_transpose_mulVec, dotProduct_comm, Matrix.mulVec_mulVec]
      rw [h1, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul]
      ring
    rw [hl, hnorm, sub_self, zero_dotProduct]
  have hexcess : (euclidNormSq (u - qNoisy) + lam * euclidNormSq (L *ᵥ u)) -
      (euclidNormSq (uStar - qNoisy) + lam * euclidNormSq (L *ᵥ uStar)) =
      euclidNormSq d + lam * euclidNormSq (L *ᵥ d) := by
    have hdot_m : ∀ v : m → ℝ, euclidNormSq v = v ⬝ᵥ v := fun v ↦ by
      simp [euclidNormSq_def, dotProduct, sq]
    have hdot_k : ∀ v : k → ℝ, euclidNormSq v = v ⬝ᵥ v := fun v ↦ by
      simp [euclidNormSq_def, dotProduct, sq]
    rw [hdot_m (u - qNoisy), hdot_k (L *ᵥ u), hdot_m (uStar - qNoisy), hdot_k (L *ᵥ uStar),
      hdot_m d, hdot_k (L *ᵥ d)]
    have h1 : u - qNoisy = (uStar - qNoisy) + d := by rw [hu]; ext i; simp; ring
    have h2 : L *ᵥ u = L *ᵥ uStar + L *ᵥ d := by rw [hu, Matrix.mulVec_add]
    rw [h1, h2, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm d (uStar - qNoisy),
      add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm (L *ᵥ d) (L *ᵥ uStar)]
    linarith
  refine ⟨fun hle ↦ ?_, fun hEq ↦ hEq ▸ le_rfl⟩
  have hnn : 0 ≤ lam * euclidNormSq (L *ᵥ d) := mul_nonneg hlam (euclidNormSq_nonneg _)
  have hd_nn : 0 ≤ euclidNormSq d := euclidNormSq_nonneg _
  have hd0 : euclidNormSq d = 0 := by linarith
  have hsub : d = 0 := by
    ext i
    rw [euclidNormSq_def] at hd0
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
      hd0 i (Finset.mem_univ i))
  exact sub_eq_zero.mp hsub

/-- Unique global minimization for the second stage of two-step fitting: if `A` has full
column rank (`Function.Injective A.mulVec`), then `p* = (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ u*)` uniquely
minimizes `‖A *ᵥ p - u*‖₂²`. -/
theorem twoStepFitSol_isUniqueMin {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (hA : Function.Injective A.mulVec) (uStar : m → ℝ) (p : n → ℝ) :
    let pStar := twoStepFitSol A uStar
    (euclidNormSq (A *ᵥ p - uStar) ≤ euclidNormSq (A *ᵥ pStar - uStar)) ↔ p = pStar := by
  intro pStar
  have hPD : (Aᵀ * A).PosDef := posDef_transpose_mul_self_of_injective A hA
  have hdet : IsUnit (Aᵀ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit
  have hnorm : (Aᵀ * A) *ᵥ pStar = Aᵀ *ᵥ uStar := by
    dsimp only [pStar]
    rw [twoStepFitSol_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  set d := p - pStar
  have hp : p = pStar + d := (add_sub_cancel pStar p).symm
  have hcross : (A *ᵥ pStar - uStar) ⬝ᵥ (A *ᵥ d) = 0 := by
    have hl : (A *ᵥ pStar - uStar) ⬝ᵥ (A *ᵥ d) =
        ((Aᵀ * A) *ᵥ pStar - Aᵀ *ᵥ uStar) ⬝ᵥ d := by
      have h1 : (A *ᵥ pStar) ⬝ᵥ (A *ᵥ d) = ((Aᵀ * A) *ᵥ pStar) ⬝ᵥ d := by
        rw [← Matrix.dotProduct_transpose_mulVec, dotProduct_comm, Matrix.mulVec_mulVec]
      have h2 : uStar ⬝ᵥ (A *ᵥ d) = (Aᵀ *ᵥ uStar) ⬝ᵥ d := by
        rw [← Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
      rw [sub_dotProduct, sub_dotProduct, h1, h2]
    rw [hl, hnorm, sub_self, zero_dotProduct]
  have hexcess : euclidNormSq (A *ᵥ p - uStar) - euclidNormSq (A *ᵥ pStar - uStar) =
      euclidNormSq (A *ᵥ d) := by
    have hdot_m : ∀ v : m → ℝ, euclidNormSq v = v ⬝ᵥ v := fun v ↦ by
      simp [euclidNormSq_def, dotProduct, sq]
    rw [hdot_m (A *ᵥ p - uStar), hdot_m (A *ᵥ pStar - uStar), hdot_m (A *ᵥ d)]
    have h1 : A *ᵥ p - uStar = (A *ᵥ pStar - uStar) + A *ᵥ d := by
      rw [hp, Matrix.mulVec_add]; ext i; simp; ring
    rw [h1, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm (A *ᵥ d) (A *ᵥ pStar - uStar)]
    linarith
  refine ⟨fun hle ↦ ?_, fun hEq ↦ hEq ▸ le_rfl⟩
  have hd_nn : 0 ≤ euclidNormSq (A *ᵥ d) := euclidNormSq_nonneg _
  have hd0 : euclidNormSq (A *ᵥ d) = 0 := by linarith
  have hAd : A *ᵥ d = 0 := by
    ext i
    rw [euclidNormSq_def] at hd0
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
      hd0 i (Finset.mem_univ i))
  exact sub_eq_zero.mp (hA (by simpa using hAd))

/-- Congruence of the normal matrix under right-invertible preconditioning `Γ * B = 1`:
`Bᵀ * (Aᵀ * A + lam • (Γᵀ * Γ)) * B = (A * B)ᵀ * (A * B) + lam • 1`. -/
theorem tikhonovTransformed_conj_gram_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (Γ B : Matrix n n ℝ) (hΓB : Γ * B = 1) (lam : ℝ) :
    Bᵀ * (Aᵀ * A + lam • (Γᵀ * Γ)) * B = (A * B)ᵀ * (A * B) + lam • (1 : Matrix n n ℝ) := by
  calc Bᵀ * (Aᵀ * A + lam • (Γᵀ * Γ)) * B
      = Bᵀ * (Aᵀ * A) * B + lam • (Bᵀ * (Γᵀ * Γ) * B) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = (A * B)ᵀ * (A * B) + lam • ((Γ * B)ᵀ * (Γ * B)) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (A * B)ᵀ * (A * B) + lam • (1 : Matrix n n ℝ) := by
          rw [hΓB, Matrix.transpose_one, Matrix.one_mul]

/-- Objective equality under the change of variables `p = B *ᵥ pHat` when `Γ * B = 1`. -/
theorem curveTikhonov_obj_comp_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (Γ B : Matrix n n ℝ) (hΓB : Γ * B = 1) (q : m → ℝ) (lam : ℝ)
    (pHat : n → ℝ) :
    euclidNormSq (A *ᵥ (B *ᵥ pHat) - q) + lam * euclidNormSq (Γ *ᵥ (B *ᵥ pHat)) =
      euclidNormSq ((A * B) *ᵥ pHat - q) + lam * euclidNormSq pHat := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hΓB, Matrix.one_mulVec]

/-- Change-of-variables equivalence: if `Γ * B = 1` with `B` invertible and `Q = A * B`, then
`B *ᵥ tikhonovTransformedSol Q qNoisy lam = curveTikhonovSol A Γ qNoisy lam` for `0 < lam`. -/
theorem tikhonovTransformedSol_mulVec_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (Γ B : Matrix n n ℝ) (hΓB : Γ * B = 1) (hB : IsUnit B)
    (qNoisy : m → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    B *ᵥ tikhonovTransformedSol (A * B) qNoisy lam = curveTikhonovSol A Γ qNoisy lam := by
  classical
  set Q := A * B
  have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hBΓ : B * Γ = 1 := mul_eq_one_comm.mp hΓB
  have hΓ_inj : Function.Injective Γ.mulVec := by
    intro x y hxy
    have hx := congrArg (B.mulVec) hxy
    simpa [Matrix.mulVec_mulVec, hBΓ] using hx
  have hPD_A : (Aᵀ * A + lam • (Γᵀ * Γ)).PosDef :=
    posDef_transpose_mul_self_add_smul_gram A hlam hΓ_inj
  have hdet_A : IsUnit (Aᵀ * A + lam • (Γᵀ * Γ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hPD_A.isUnit
  have hPD_Q : (Qᵀ * Q + lam • (1 : Matrix n n ℝ)).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posDef_conjTranspose_mul_self_add_smul_one Q hlam
  have hdet_Q : IsUnit (Qᵀ * Q + lam • (1 : Matrix n n ℝ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hPD_Q.isUnit
  have hnorm_Q : (Qᵀ * Q + lam • (1 : Matrix n n ℝ)) *ᵥ tikhonovTransformedSol Q qNoisy lam =
      Qᵀ *ᵥ qNoisy := by
    rw [tikhonovTransformedSol_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_Q,
      Matrix.one_mulVec]
  have hBtQ := tikhonovTransformed_conj_gram_eq A Γ B hΓB lam
  have hBt_inj : Function.Injective Bᵀ.mulVec := by
    have hBt_det : IsUnit Bᵀ.det := by simpa [Matrix.det_transpose] using hB_det
    intro x y hxy
    have hmul := congrArg (Bᵀ⁻¹.mulVec) hxy
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hBt_det] using hmul
  have hnormal_A : (Aᵀ * A + lam • (Γᵀ * Γ)) *ᵥ (B *ᵥ tikhonovTransformedSol Q qNoisy lam) =
      Aᵀ *ᵥ qNoisy := by
    apply hBt_inj
    have hLHS : Bᵀ *ᵥ ((Aᵀ * A + lam • (Γᵀ * Γ)) *ᵥ (B *ᵥ tikhonovTransformedSol Q qNoisy lam)) =
        (Bᵀ * (Aᵀ * A + lam • (Γᵀ * Γ)) * B) *ᵥ tikhonovTransformedSol Q qNoisy lam := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hRHS : Bᵀ *ᵥ (Aᵀ *ᵥ qNoisy) = Qᵀ *ᵥ qNoisy := by
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
    rw [hLHS, hRHS, hBtQ, hnorm_Q]
  have hleft := congrArg ((Aᵀ * A + lam • (Γᵀ * Γ))⁻¹.mulVec) hnormal_A
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_A, Matrix.one_mulVec,
    ← curveTikhonovSol_def] at hleft
  exact hleft

/-- First-order variational equation: for `0 < lam`, `pHat = tikhonovTransformedSol Q qNoisy lam`
satisfies `Q *ᵥ pHat ⬝ᵥ Q *ᵥ u + lam * (pHat ⬝ᵥ u) = qNoisy ⬝ᵥ Q *ᵥ u` for all `u : n → ℝ`.
-/
theorem tikhonovTransformed_variational_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Q : Matrix m n ℝ) (qNoisy : m → ℝ) {lam : ℝ} (hlam : 0 < lam) (u : n → ℝ) :
    let pHat := tikhonovTransformedSol Q qNoisy lam
    (Q *ᵥ pHat) ⬝ᵥ (Q *ᵥ u) + lam * (pHat ⬝ᵥ u) = qNoisy ⬝ᵥ (Q *ᵥ u) := by
  intro pHat
  have hPD : (Qᵀ * Q + lam • (1 : Matrix n n ℝ)).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posDef_conjTranspose_mul_self_add_smul_one Q hlam
  have hdet : IsUnit (Qᵀ * Q + lam • (1 : Matrix n n ℝ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit
  have hnorm : (Qᵀ * Q + lam • (1 : Matrix n n ℝ)) *ᵥ pHat = Qᵀ *ᵥ qNoisy := by
    dsimp only [pHat]
    rw [tikhonovTransformedSol_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]
  have hdot := congrArg (fun v : n → ℝ ↦ v ⬝ᵥ u) hnorm
  calc (Q *ᵥ pHat) ⬝ᵥ (Q *ᵥ u) + lam * (pHat ⬝ᵥ u)
      = ((Qᵀ * Q) *ᵥ pHat) ⬝ᵥ u + ((lam • (1 : Matrix n n ℝ)) *ᵥ pHat) ⬝ᵥ u := by
          have h1 : (Q *ᵥ pHat) ⬝ᵥ (Q *ᵥ u) = ((Qᵀ * Q) *ᵥ pHat) ⬝ᵥ u := by
            rw [← Matrix.dotProduct_transpose_mulVec, dotProduct_comm, Matrix.mulVec_mulVec]
          have h2 : lam * (pHat ⬝ᵥ u) = ((lam • (1 : Matrix n n ℝ)) *ᵥ pHat) ⬝ᵥ u := by
            rw [Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul]
          rw [h1, h2]
    _ = ((Qᵀ * Q + lam • (1 : Matrix n n ℝ)) *ᵥ pHat) ⬝ᵥ u := by
          rw [Matrix.add_mulVec, add_dotProduct]
    _ = (Qᵀ *ᵥ qNoisy) ⬝ᵥ u := hdot
    _ = qNoisy ⬝ᵥ (Q *ᵥ u) := by
          rw [dotProduct_comm, Matrix.dotProduct_transpose_mulVec]

/-- Bridge connecting `euclidNormSq (Q *ᵥ p - qNoisy) + lam * euclidNormSq p` to
`Matrix.tikhonovObjective`. -/
theorem euclidNormSq_tikhonov_eq_tikhonovObjective {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (Q : Matrix m n ℝ) (qNoisy : m → ℝ) (lam : ℝ) (p : n → ℝ) :
    euclidNormSq (Q *ᵥ p - qNoisy) + lam * euclidNormSq p =
      Q.tikhonovObjective (WithLp.toLp 2 qNoisy) lam (WithLp.toLp 2 p) := by
  rw [Matrix.tikhonovObjective_def, ← euclidNormSq_eq_euclidean_norm_sq p]
  congr 1
  rw [EuclideanSpace.norm_sq_eq]
  rw [euclidNormSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Real.norm_eq_abs, sq_abs]

/-- Global unique minimization of the squared Tikhonov objective
`euclidNormSq (Q *ᵥ p - qNoisy) + lam * euclidNormSq p` by `tikhonovTransformedSol Q qNoisy lam`. -/
theorem isUniqueMin_tikhonovTransformed {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Q : Matrix m n ℝ) (qNoisy : m → ℝ) {lam : ℝ} (hlam : 0 < lam) (p : n → ℝ) :
    let pHat := tikhonovTransformedSol Q qNoisy lam
    (euclidNormSq (Q *ᵥ p - qNoisy) + lam * euclidNormSq p ≤
      euclidNormSq (Q *ᵥ pHat - qNoisy) + lam * euclidNormSq pHat) ↔ p = pHat := by
  classical
  intro pHat
  have hleast := Matrix.isLeast_tikhonovObjective Q (WithLp.toLp 2 qNoisy) hlam
  have hiff := Matrix.tikhonovObjective_eq_iff Q (WithLp.toLp 2 qNoisy) hlam (WithLp.toLp 2 p)
  have hbridge : (Q.tikhonovMatrix lam).toEuclideanLin (WithLp.toLp 2 qNoisy) =
      WithLp.toLp 2 pHat := by
    ext i
    dsimp only [pHat]
    rw [tikhonovTransformedSol_eq_tikhonovMatrix_mulVec]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [euclidNormSq_tikhonov_eq_tikhonovObjective, euclidNormSq_tikhonov_eq_tikhonovObjective,
    ← hbridge]
  refine ⟨fun hle ↦ ?_, fun hp ↦ by rw [hp, hbridge]⟩
  have hge : Q.tikhonovObjective (WithLp.toLp 2 qNoisy) lam
        ((Q.tikhonovMatrix lam).toEuclideanLin (WithLp.toLp 2 qNoisy)) ≤
      Q.tikhonovObjective (WithLp.toLp 2 qNoisy) lam (WithLp.toLp 2 p) :=
    hleast.2 ⟨WithLp.toLp 2 p, rfl⟩
  have heq : Q.tikhonovObjective (WithLp.toLp 2 qNoisy) lam (WithLp.toLp 2 p) =
      Q.tikhonovObjective (WithLp.toLp 2 qNoisy) lam
        ((Q.tikhonovMatrix lam).toEuclideanLin (WithLp.toLp 2 qNoisy)) :=
    le_antisymm hle hge
  have hlp := hiff.mp heq
  rw [hbridge] at hlp
  exact congrArg WithLp.ofLp hlp

end TikhonovTransformation

/-! ### 2. Energy norm, spectral eigenbasis, and deterministic error estimate -/

section DeterministicEstimate

/-- Exact variational identity for `u = pHat - pBar`:
`‖u‖_λ² = (ε + e) ⬝ᵥ (Q *ᵥ u) - lam * (pBar ⬝ᵥ u)` where `qNoisy = Q *ᵥ pBar + ε + e`. -/
theorem lambdaNormSq_tikhonovTransformed_sub_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (Q : Matrix m n ℝ) (pBar : n → ℝ) (eps noise : m → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    let qNoisy := Q *ᵥ pBar + eps + noise
    let pHat := tikhonovTransformedSol Q qNoisy lam
    let u := pHat - pBar
    lambdaNormSq Q lam u = (eps + noise) ⬝ᵥ (Q *ᵥ u) - lam * (pBar ⬝ᵥ u) := by
  intro qNoisy pHat u
  have hvar := tikhonovTransformed_variational_eq Q qNoisy hlam u
  dsimp only at hvar
  have hQp : Q *ᵥ pHat = Q *ᵥ pBar + Q *ᵥ u := by
    dsimp only [u]
    rw [Matrix.mulVec_sub]
    ext i; simp
  have hp : pHat = pBar + u := by
    dsimp only [u]
    ext i; simp
  have hleft : lambdaNormSq Q lam u =
      (Q *ᵥ u) ⬝ᵥ (Q *ᵥ u) + lam * (u ⬝ᵥ u) := by
    rw [lambdaNormSq_def]
    simp [euclidNormSq_def, dotProduct, sq]
  rw [hleft]
  have hq : qNoisy ⬝ᵥ (Q *ᵥ u) =
      (Q *ᵥ pBar) ⬝ᵥ (Q *ᵥ u) + (eps + noise) ⬝ᵥ (Q *ᵥ u) := by
    dsimp only [qNoisy]
    have hsplit : Q *ᵥ pBar + eps + noise = Q *ᵥ pBar + (eps + noise) := by ext i; simp; ring
    rw [hsplit, add_dotProduct]
  have hvar1 : (Q *ᵥ pHat) ⬝ᵥ (Q *ᵥ u) =
      (Q *ᵥ pBar) ⬝ᵥ (Q *ᵥ u) + (Q *ᵥ u) ⬝ᵥ (Q *ᵥ u) := by
    rw [hQp, add_dotProduct]
  have hvar2 : pHat ⬝ᵥ u = pBar ⬝ᵥ u + u ⬝ᵥ u := by
    rw [hp, add_dotProduct]
  change (Q *ᵥ u) ⬝ᵥ (Q *ᵥ u) + lam * (u ⬝ᵥ u) = (eps + noise) ⬝ᵥ (Q *ᵥ u) - lam * (pBar ⬝ᵥ u)
  have hvar' : (Q *ᵥ pHat) ⬝ᵥ (Q *ᵥ u) + lam * (pHat ⬝ᵥ u) = qNoisy ⬝ᵥ (Q *ᵥ u) := hvar
  rw [hvar1, hvar2, hq] at hvar'
  linarith

/-- Variational eigenvalue characterization of the sorted orthonormal eigenbasis of `Qᴴ * Q`:
each eigenvector `φ_k` satisfies `(Q *ᵥ φ_k) ⬝ᵥ (Q *ᵥ u) = spectralEigenvalue Q k * (φ_k ⬝ᵥ u)`
for all `u : n → ℝ`. -/
theorem spectralEigenvalue_eigenvector_variational {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (Q : Matrix m n ℝ) (k : Fin (Fintype.card n)) (u : n → ℝ) :
    let hG : (Qᴴ * Q).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self Q
    let eidx : Fin (Fintype.card n) ≃ n :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    let φk := (hG.eigenvectorBasis (eidx k)).ofLp
    (Q *ᵥ φk) ⬝ᵥ (Q *ᵥ u) = spectralEigenvalue Q k * (φk ⬝ᵥ u) := by
  intro hG eidx φk
  have hmul : (Qᵀ * Q) *ᵥ φk = spectralEigenvalue Q k • φk := by
    dsimp only [φk, eidx, hG]
    rw [spectralEigenvalue_def]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.IsHermitian.eigenvalues] using
      hG.mulVec_eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) k)
  calc (Q *ᵥ φk) ⬝ᵥ (Q *ᵥ u)
      = ((Qᵀ * Q) *ᵥ φk) ⬝ᵥ u := by
          rw [← Matrix.dotProduct_transpose_mulVec, dotProduct_comm, Matrix.mulVec_mulVec,
            dotProduct_comm]
    _ = (spectralEigenvalue Q k • φk) ⬝ᵥ u := by rw [hmul]
    _ = spectralEigenvalue Q k * (φk ⬝ᵥ u) := by rw [smul_dotProduct, smul_eq_mul]

/-- Normalized image vector `ψ_k = (ρ_k)^(-1/2) Q φ_k` (zero when `ρ_k = 0`) associated with the
`k`-th sorted eigenvector `φ_k` of `Qᵀ * Q`. -/
noncomputable def spectralImageUnitVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Q : Matrix m n ℝ) (k : Fin (Fintype.card n)) : m → ℝ :=
  let hG : (Qᴴ * Q).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self Q
  let ρk := hG.eigenvalues₀ k
  let eidx : Fin (Fintype.card n) ≃ n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let φk := (hG.eigenvectorBasis (eidx k)).ofLp
  if ρk ≤ 0 then 0 else (Real.sqrt ρk)⁻¹ • (Q *ᵥ φk)

private lemma spectral_Q_eigenvector_dot {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Q : Matrix m n ℝ) (j k : Fin (Fintype.card n)) :
    let hG : (Qᴴ * Q).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self Q
    let eidx : Fin (Fintype.card n) ≃ n :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    let φj := (hG.eigenvectorBasis (eidx j)).ofLp
    let φk := (hG.eigenvectorBasis (eidx k)).ofLp
    (Q *ᵥ φj) ⬝ᵥ (Q *ᵥ φk) = if j = k then spectralEigenvalue Q k else 0 := by
  intro hG eidx φj φk
  rw [dotProduct_comm, spectralEigenvalue_eigenvector_variational]
  have horth : φk ⬝ᵥ φj = if j = k then 1 else 0 := by
    have hin : inner ℝ (hG.eigenvectorBasis (eidx k)) (hG.eigenvectorBasis (eidx j)) =
        if k = j then (1 : ℝ) else 0 := by
      rw [hG.eigenvectorBasis.inner_eq_ite]
      simp [eidx.injective.eq_iff]
    rw [show φk ⬝ᵥ φj = inner ℝ (hG.eigenvectorBasis (eidx j)) (hG.eigenvectorBasis (eidx k)) by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm],
      real_inner_comm, hin]
    simp only [eq_comm]
  rw [horth]
  split_ifs <;> ring

/-- Each `spectralImageUnitVec Q k` has squared `ℓ²` norm `≤ 1` (`= 1` when `ρ_k > 0` and `0` when
`ρ_k = 0`). -/
theorem euclidNormSq_spectralImageUnitVec_le_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (Q : Matrix m n ℝ) (k : Fin (Fintype.card n)) :
    euclidNormSq (spectralImageUnitVec Q k) ≤ 1 := by
  dsimp only [spectralImageUnitVec]
  split_ifs with hρ
  · simp
  · set hG : (Qᴴ * Q).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self Q
    set ρk := hG.eigenvalues₀ k
    set eidx : Fin (Fintype.card n) ≃ n :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    set φk := (hG.eigenvectorBasis (eidx k)).ofLp
    have hpos : 0 < ρk := lt_of_not_ge hρ
    have hdot : (Q *ᵥ φk) ⬝ᵥ (Q *ᵥ φk) = ρk := by
      dsimp only [φk, eidx, ρk, hG]
      rw [← spectralEigenvalue_def]
      simpa using spectral_Q_eigenvector_dot Q k k
    have hnorm_sq : euclidNormSq ((Real.sqrt ρk)⁻¹ • (Q *ᵥ φk)) =
        (Real.sqrt ρk)⁻¹ ^ 2 * ((Q *ᵥ φk) ⬝ᵥ (Q *ᵥ φk)) := by
      simp only [euclidNormSq_def, Pi.smul_apply, smul_eq_mul, dotProduct, sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hnorm_sq, hdot, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- Exact spectral decomposition of `lambdaNormSq Q lam u` and deterministic Cauchy–Schwarz
bound: for every `u : n → ℝ`, `lam > 0`, and `eta : m → ℝ`,
`(eta ⬝ᵥ (Q *ᵥ u)) ^ 2 ≤ lambdaNormSq Q lam u * ∑ k, (ρ_k / (ρ_k + lam)) * (eta ⬝ᵥ ψ_k) ^ 2`.
-/
theorem sq_dotProduct_mulVec_le_lambdaNormSq_mul_spectral {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (Q : Matrix m n ℝ) {lam : ℝ} (hlam : 0 < lam) (eta : m → ℝ) (u : n → ℝ) :
    (eta ⬝ᵥ (Q *ᵥ u)) ^ 2 ≤
      lambdaNormSq Q lam u *
        ∑ k : Fin (Fintype.card n),
          (spectralEigenvalue Q k / (spectralEigenvalue Q k + lam)) *
            (eta ⬝ᵥ spectralImageUnitVec Q k) ^ 2 := by
  let hG : (Qᴴ * Q).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self Q
  let eidx : Fin (Fintype.card n) ≃ n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let b := hG.eigenvectorBasis.reindex eidx.symm
  have hb_apply : ∀ k : Fin (Fintype.card n), b k = hG.eigenvectorBasis (eidx k) := by
    intro k
    simp [b, OrthonormalBasis.reindex_apply]
  let uLp : EuclideanSpace ℝ n := WithLp.toLp 2 u
  let uk : Fin (Fintype.card n) → ℝ := fun k ↦ inner ℝ (b k) uLp
  have hu_expand : u = ∑ k : Fin (Fintype.card n), uk k • (b k).ofLp := by
    have hsum := b.sum_repr' uLp
    have hfun : u = uLp.ofLp := rfl
    rw [hfun, ← hsum]
    ext i
    simp [uk, Finset.sum_apply]
  have hu_norm : euclidNormSq u = ∑ k : Fin (Fintype.card n), uk k ^ 2 := by
    rw [euclidNormSq_eq_euclidean_norm_sq]
    have hss := b.sum_sq_norm_inner_right uLp
    simpa [uk, sq] using hss.symm
  have hQu_expand : Q *ᵥ u = ∑ k : Fin (Fintype.card n), uk k • (Q *ᵥ (b k).ofLp) := by
    conv_lhs => rw [hu_expand]
    simp_rw [Matrix.mulVec_sum, Matrix.mulVec_smul]
  have hQu_norm : euclidNormSq (Q *ᵥ u) =
      ∑ k : Fin (Fintype.card n), spectralEigenvalue Q k * uk k ^ 2 := by
    have hdot_sq : euclidNormSq (Q *ᵥ u) = (Q *ᵥ u) ⬝ᵥ (Q *ᵥ u) := by
      simp [euclidNormSq_def, dotProduct, sq]
    rw [hdot_sq, hQu_expand, sum_dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_dotProduct, dotProduct_sum, smul_eq_mul]
    have hinner : ∑ k : Fin (Fintype.card n),
        (Q *ᵥ (b j).ofLp) ⬝ᵥ (uk k • (Q *ᵥ (b k).ofLp)) =
        spectralEigenvalue Q j * uk j := by
      have hterm : ∀ k : Fin (Fintype.card n),
          (Q *ᵥ (b j).ofLp) ⬝ᵥ (uk k • (Q *ᵥ (b k).ofLp)) =
            if j = k then uk j * spectralEigenvalue Q j else 0 := by
        intro k
        rw [dotProduct_smul, smul_eq_mul, hb_apply j, hb_apply k, spectral_Q_eigenvector_dot]
        split_ifs with hjk
        · subst hjk; ring
        · simp
      simp_rw [hterm]
      simp [mul_comm]
    rw [hinner]
    ring
  have hlam_norm : lambdaNormSq Q lam u =
      ∑ k : Fin (Fintype.card n), (spectralEigenvalue Q k + lam) * uk k ^ 2 := by
    rw [lambdaNormSq_def, hQu_norm, hu_norm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have heta_Qu : eta ⬝ᵥ (Q *ᵥ u) =
      ∑ k : Fin (Fintype.card n),
        (Real.sqrt (spectralEigenvalue Q k + lam) * uk k) *
          ((Real.sqrt (spectralEigenvalue Q k / (spectralEigenvalue Q k + lam))) *
            (eta ⬝ᵥ spectralImageUnitVec Q k)) := by
    rw [hQu_expand, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul]
    have hρnn : 0 ≤ spectralEigenvalue Q k := spectralEigenvalue_nonneg Q k
    have hden_pos : 0 < spectralEigenvalue Q k + lam := by linarith
    by_cases hρ0 : spectralEigenvalue Q k = 0
    · have hQbk_sq : (Q *ᵥ (b k).ofLp) ⬝ᵥ (Q *ᵥ (b k).ofLp) = 0 := by
        rw [hb_apply k, spectral_Q_eigenvector_dot]
        simp [hρ0]
      have hQbk0 : Q *ᵥ (b k).ofLp = 0 := by
        ext i
        have hle0 : (Q *ᵥ (b k).ofLp) i ^ 2 ≤ 0 := by
          have := Finset.single_le_sum (f := fun j : m ↦ (Q *ᵥ (b k).ofLp) j ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
          have hdot' : ∑ j : m, (Q *ᵥ (b k).ofLp) j ^ 2 = 0 := by
            simpa [dotProduct, sq] using hQbk_sq
          linarith
        exact sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _))
      simp [hQbk0, hρ0]
    · have hρpos : 0 < spectralEigenvalue Q k := lt_of_le_of_ne hρnn (Ne.symm hρ0)
      have hψ :
          Q *ᵥ (b k).ofLp = Real.sqrt (spectralEigenvalue Q k) • spectralImageUnitVec Q k := by
        have hψ_eq : spectralImageUnitVec Q k =
            (Real.sqrt (spectralEigenvalue Q k))⁻¹ •
              (Q *ᵥ (hG.eigenvectorBasis (eidx k)).ofLp) := by
          dsimp only [spectralImageUnitVec]
          split_ifs with hle
          · rw [← spectralEigenvalue_def] at hle
            exact absurd hρpos (not_lt.mpr hle)
          · rw [spectralEigenvalue_def]
        rw [hψ_eq, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hρpos).ne', one_smul, hb_apply k]
      rw [hψ, dotProduct_smul, smul_eq_mul]
      have hsqrt_prod :
          Real.sqrt (spectralEigenvalue Q k + lam) *
              Real.sqrt (spectralEigenvalue Q k / (spectralEigenvalue Q k + lam)) =
            Real.sqrt (spectralEigenvalue Q k) := by
        rw [← Real.sqrt_mul hden_pos.le, mul_div_cancel₀ _ hden_pos.ne']
      calc uk k * (Real.sqrt (spectralEigenvalue Q k) * (eta ⬝ᵥ spectralImageUnitVec Q k))
          = (Real.sqrt (spectralEigenvalue Q k + lam) *
                Real.sqrt (spectralEigenvalue Q k / (spectralEigenvalue Q k + lam))) *
              uk k * (eta ⬝ᵥ spectralImageUnitVec Q k) := by rw [hsqrt_prod]; ring
        _ = (Real.sqrt (spectralEigenvalue Q k + lam) * uk k) *
              (Real.sqrt (spectralEigenvalue Q k / (spectralEigenvalue Q k + lam)) *
                (eta ⬝ᵥ spectralImageUnitVec Q k)) := by ring
  rw [heta_Qu]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (Fintype.card n)))
    (fun k ↦ Real.sqrt (spectralEigenvalue Q k + lam) * uk k)
    (fun k ↦ Real.sqrt (spectralEigenvalue Q k / (spectralEigenvalue Q k + lam)) *
      (eta ⬝ᵥ spectralImageUnitVec Q k))
  refine hcs.trans_eq ?_
  congr 1
  · rw [hlam_norm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hnn : 0 ≤ spectralEigenvalue Q k + lam := by linarith [spectralEigenvalue_nonneg Q k]
    rw [mul_pow, Real.sq_sqrt hnn]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hnn : 0 ≤ spectralEigenvalue Q k / (spectralEigenvalue Q k + lam) :=
      div_nonneg (spectralEigenvalue_nonneg Q k) (by linarith [spectralEigenvalue_nonneg Q k])
    rw [mul_pow, Real.sq_sqrt hnn]

/-- Deterministic energy error bound combining the variational equation and spectral Cauchy–Schwarz:
`euclidNormSq (Q *ᵥ (pHat - pBar)) ≤ lambdaNormSq Q lam (pHat - pBar) ≤`
`2 * lam * euclidNormSq pBar + 2 * ∑ k, (ρ_k / (ρ_k + lam)) * ((ε + e) ⬝ᵥ ψ_k) ^ 2`. -/
theorem euclidNormSq_tikhonovTransformed_sub_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (Q : Matrix m n ℝ) (pBar : n → ℝ) (eps noise : m → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    let qNoisy := Q *ᵥ pBar + eps + noise
    let pHat := tikhonovTransformedSol Q qNoisy lam
    euclidNormSq (Q *ᵥ (pHat - pBar)) ≤
      2 * lam * euclidNormSq pBar +
        2 * ∑ k : Fin (Fintype.card n),
          (spectralEigenvalue Q k / (spectralEigenvalue Q k + lam)) *
            ((eps + noise) ⬝ᵥ spectralImageUnitVec Q k) ^ 2 := by
  intro qNoisy pHat
  set u := pHat - pBar
  have hQu_le : euclidNormSq (Q *ᵥ u) ≤ lambdaNormSq Q lam u := by
    rw [lambdaNormSq_def]
    exact le_add_of_nonneg_right (mul_nonneg hlam.le (euclidNormSq_nonneg u))
  refine hQu_le.trans ?_
  set S := ∑ k : Fin (Fintype.card n),
    (spectralEigenvalue Q k / (spectralEigenvalue Q k + lam)) *
      ((eps + noise) ⬝ᵥ spectralImageUnitVec Q k) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ ↦
    mul_nonneg
      (div_nonneg (spectralEigenvalue_nonneg Q k) (by linarith [spectralEigenvalue_nonneg Q k]))
      (sq_nonneg _)
  have hvar := lambdaNormSq_tikhonovTransformed_sub_eq Q pBar eps noise hlam
  dsimp only at hvar
  change lambdaNormSq Q lam u = (eps + noise) ⬝ᵥ (Q *ᵥ u) - lam * (pBar ⬝ᵥ u) at hvar
  have hp_cs : (pBar ⬝ᵥ u) ^ 2 ≤ euclidNormSq pBar * euclidNormSq u := by
    simpa [euclidNormSq_def, dotProduct, sq] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n) pBar u
  have hp_lam : (lam * (pBar ⬝ᵥ u)) ^ 2 ≤ (lam * euclidNormSq pBar) * lambdaNormSq Q lam u := by
    calc (lam * (pBar ⬝ᵥ u)) ^ 2 = lam * (lam * (pBar ⬝ᵥ u) ^ 2) := by ring
      _ ≤ lam * (lam * (euclidNormSq pBar * euclidNormSq u)) := by gcongr
      _ = (lam * euclidNormSq pBar) * (lam * euclidNormSq u) := by ring
      _ ≤ (lam * euclidNormSq pBar) * lambdaNormSq Q lam u := by
            gcongr
            · exact mul_nonneg hlam.le (euclidNormSq_nonneg _)
            · rw [lambdaNormSq_def]; exact le_add_of_nonneg_left (euclidNormSq_nonneg _)
  have hnoise_cs : ((eps + noise) ⬝ᵥ (Q *ᵥ u)) ^ 2 ≤ lambdaNormSq Q lam u * S :=
    sq_dotProduct_mulVec_le_lambdaNormSq_mul_spectral Q hlam (eps + noise) u
  have hlam_u_sq : (lambdaNormSq Q lam u) ^ 2 ≤
      2 * (lam * euclidNormSq pBar + S) * lambdaNormSq Q lam u := by
    have hsq_sum : (lambdaNormSq Q lam u) ^ 2 ≤
        2 * ((eps + noise) ⬝ᵥ (Q *ᵥ u)) ^ 2 + 2 * (lam * (pBar ⬝ᵥ u)) ^ 2 := by
      rw [hvar]
      nlinarith [sq_nonneg ((eps + noise) ⬝ᵥ (Q *ᵥ u) + lam * (pBar ⬝ᵥ u))]
    nlinarith
  by_cases hu0 : lambdaNormSq Q lam u = 0
  · rw [hu0]
    exact add_nonneg (mul_nonneg (by positivity) (euclidNormSq_nonneg _))
      (mul_nonneg (by norm_num) hS_nn)
  · have hu_pos : 0 < lambdaNormSq Q lam u :=
      lt_of_le_of_ne (lambdaNormSq_nonneg Q hlam.le u) (Ne.symm hu0)
    have hdiv : lambdaNormSq Q lam u ≤ 2 * (lam * euclidNormSq pBar + S) :=
      le_of_mul_le_mul_right (by simpa [sq] using hlam_u_sq) hu_pos
    change lambdaNormSq Q lam u ≤ 2 * lam * euclidNormSq pBar + 2 * S
    linarith

end DeterministicEstimate

end Papers.arxiv_2506_03526
