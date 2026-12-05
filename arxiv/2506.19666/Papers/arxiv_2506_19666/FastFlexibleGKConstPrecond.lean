module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eva Mikušová and Iveta Hnětynková,
   "Fast Flexible LSQR with a Hybrid Variant for Efficient Large-Scale Regularization",
   arXiv:2506.19666 (2025-06-24), https://arxiv.org/abs/2506.19666. Original paper
   copyright (c) 2025 Eva Mikušová and Iveta Hnětynková, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import Papers.arxiv_2506_19666.FastFlexibleGKOrthogonality
public import Papers.arxiv_2506_19666.FastFlexibleLSQR

import Mathlib.Analysis.Matrix.PosDef

/-!
# Fast Flexible Golub–Kahan: Constant-Preconditioner Reduction and Preconditioned Krylov Subspaces

Formalization of the reduction of Fast Flexible Golub–Kahan bidiagonalization and FaFLSQR to
factorization-free preconditioned LSQR (for a fixed symmetric positive-definite preconditioner
$M_j = M_0$) and standard Golub–Kahan bidiagonalization ($M_j = I$) from Section 3 and the
Section 3.1 Remark of Eva Mikušová and Iveta Hnětynková, "Fast Flexible LSQR with a Hybrid
Variant for Efficient Large-Scale Regularization" (`arXiv:2506.19666v1`):

1. **Weighted column orthonormality (`\eqref{splitLSQR}`, Section 3.1 Remark)**: $V_k^T Z_k = I_k$,
   $M_0$-orthonormality of the columns of $Z_k$ (`Matrix.IsWeightedOrthonormalCols`), and
   $M_0^{-1}$-orthonormality of the columns of $V_k$.
2. **Reduction to lower bidiagonal matrix and short 3-term recurrence
   (`\eqref{reccurenceUArridge}`, `\eqref{splitLSQR}`, Section 3.1 Remark)**: $N_{k+}$ collapses to
   the lower bidiagonal matrix $\breve{L}_{k+}$, and the full $u$-recurrence collapses to the
   3-term recurrence $\beta_{j+1} u_{j+1} = A z_j - \alpha_j u_j$.
3. **Preconditioned Krylov subspace bases**: under $M_j = M_0$ ($j < k$), the columns of $U_k$
   span $\mathcal{K}_k(A M_0^{-1} A^T, b - A x_0)$, the columns of $Z_k$ span
   $\mathcal{K}_k(M_0^{-1} A^T A, M_0^{-1} A^T (b - A x_0))$, and $\breve{x}_k - x_0$ lies in
   $\mathcal{K}_k(M_0^{-1} A^T A, M_0^{-1} A^T (b - A x_0))$.
4. **Standard Golub–Kahan specialization**: when $M_j = I$, FFGK satisfies
   `Matrix.IsGolubKahanBidiag`.

## Main declarations

* `Papers.«arxiv-2506.19666».ffgk_const_precond_VMat_transpose_mul_ZMat_eq_one`,
  `Papers.«arxiv-2506.19666».ffgk_const_precond_ZMat_transpose_mul_M_mul_ZMat_eq_one`,
  `Papers.«arxiv-2506.19666».ffgk_const_precond_ZMat_isWeightedOrthonormalCols`,
  `Papers.«arxiv-2506.19666».ffgk_const_precond_VMat_transpose_mul_inv_mul_VMat_eq_one`,
  `Papers.«arxiv-2506.19666».ffgk_const_precond_VMat_isWeightedOrthonormalCols`.
* `Papers.«arxiv-2506.19666».ffgk_const_precond_nCoeff_eq`,
  `Papers.«arxiv-2506.19666».ffgk_const_precond_uRaw_succ`,
  `Papers.«arxiv-2506.19666».ffgk_const_precond_beta_smul_u_succ`,
  `Papers.«arxiv-2506.19666».ffgk_const_precond_NMat_eq_lowerBidiag`,
  `Papers.«arxiv-2506.19666».ffgk_const_one_isGolubKahanBidiag`.
* `Papers.«arxiv-2506.19666».ffgk_const_precond_span_u_eq_krylovSubspace`,
  `Papers.«arxiv-2506.19666».ffgk_const_precond_span_z_eq_krylovSubspace`,
  `Papers.«arxiv-2506.19666».faflsqrIterate_sub_mem_krylovSubspace_of_const_precond`.

## Source correspondence

Corresponds to `arxivSubmission.tex` (`arXiv:2506.19666v1`),
Section 3 introductory derivations (`\eqref{reccurenceUArridge}`, `\eqref{reccurenceVArridge}`,
`\eqref{splitLSQR}`) and Section 3.1 Constant-Preconditioner Remark (lines 300–303).

-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2506_19666

section Helpers

private lemma inner_toEuclideanLin_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪Aᵀ.toEuclideanLin u, v⟫_ℝ := by
  have hadj : LinearMap.adjoint A.toEuclideanLin = Aᵀ.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [← LinearMap.adjoint_inner_left, hadj]

private lemma inner_toEuclideanLin_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪A.toEuclideanLin v, u⟫_ℝ = ⟪v, Aᵀ.toEuclideanLin u⟫_ℝ := by
  rw [real_inner_comm, inner_toEuclideanLin_right, real_inner_comm]

private lemma inner_eq_dotProduct {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma posDef_transpose {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    Mᵀ = M := by
  have h := hM.isHermitian
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma posDef_inv_toEuclideanLin_cancel {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (v : EuclideanSpace ℝ (Fin n)) :
    M.toEuclideanLin (M⁻¹.toEuclideanLin v) = v := by
  have hmul : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)
  change (Matrix.toLpLin 2 2 M ∘ₗ Matrix.toLpLin 2 2 M⁻¹) v = v
  rw [← Matrix.toLpLin_mul_same, hmul, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma toEuclideanLin_coord {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (r : Fin m) :
    (A.toEuclideanLin v) r = ∑ c : Fin n, A r c * v c := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma toEuclideanLin_mul_apply {p q r : ℕ}
    (M₁ : Matrix (Fin p) (Fin q) ℝ) (M₂ : Matrix (Fin q) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin r)) :
    (M₁ * M₂).toEuclideanLin v = M₁.toEuclideanLin (M₂.toEuclideanLin v) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma norm_smul_inv_norm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : ‖v‖ • (‖v‖⁻¹ • v) = v := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]

private lemma finrank_krylovSubspace_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : Module.End ℝ V) (v : V) (k : ℕ) :
    Module.finrank ℝ (f.krylovSubspace v k) ≤ k := by
  classical
  have hset : ((fun j : ℕ ↦ (f ^ j) v) '' Set.Iio k) =
      Set.range (fun j : Fin k ↦ (f ^ (j : ℕ)) v) := by
    ext x
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_range]
    exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨⟨j, hj⟩, hx⟩, fun ⟨j, hx⟩ ↦ ⟨j.1, j.2, hx⟩⟩
  rw [Module.End.krylovSubspace_def, hset]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_range]
  exact Finset.card_image_le.trans (by simp)

private lemma apply_krylov_intertwine_u {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M₀ : Matrix (Fin n) (Fin n) ℝ) (r₀ : EuclideanSpace ℝ (Fin m)) :
    ∀ q : ℕ,
      A.toEuclideanLin
          ((((M₀⁻¹ * (Aᵀ * A)).toEuclideanLin : Module.End ℝ _) ^ q)
            ((M₀⁻¹ * Aᵀ).toEuclideanLin r₀)) =
        (((A * M₀⁻¹ * Aᵀ).toEuclideanLin : Module.End ℝ _) ^ (q + 1)) r₀
  | 0 => by
    simp only [pow_zero, zero_add, pow_one, one_apply_eq_self, ← toEuclideanLin_mul_apply,
      Matrix.mul_assoc]
  | q + 1 => by
    rw [pow_succ', mul_apply_eq_comp]
    have hcomm :
        A.toEuclideanLin
            ((M₀⁻¹ * (Aᵀ * A)).toEuclideanLin
              ((((M₀⁻¹ * (Aᵀ * A)).toEuclideanLin : Module.End ℝ _) ^ q)
                ((M₀⁻¹ * Aᵀ).toEuclideanLin r₀))) =
          (A * M₀⁻¹ * Aᵀ).toEuclideanLin
            (A.toEuclideanLin
              ((((M₀⁻¹ * (Aᵀ * A)).toEuclideanLin : Module.End ℝ _) ^ q)
                ((M₀⁻¹ * Aᵀ).toEuclideanLin r₀))) := by
      simp only [← toEuclideanLin_mul_apply, Matrix.mul_assoc]
    rw [hcomm, apply_krylov_intertwine_u A M₀ r₀ q, ← mul_apply_eq_comp, ← pow_succ']

private lemma apply_krylov_intertwine_z {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M₀ : Matrix (Fin n) (Fin n) ℝ) (r₀ : EuclideanSpace ℝ (Fin m)) :
    ∀ q : ℕ,
      (M₀⁻¹ * Aᵀ).toEuclideanLin
          ((((A * M₀⁻¹ * Aᵀ).toEuclideanLin : Module.End ℝ _) ^ q) r₀) =
        (((M₀⁻¹ * (Aᵀ * A)).toEuclideanLin : Module.End ℝ _) ^ q)
          ((M₀⁻¹ * Aᵀ).toEuclideanLin r₀)
  | 0 => by simp
  | q + 1 => by
    rw [pow_succ', mul_apply_eq_comp]
    have hcomm :
        (M₀⁻¹ * Aᵀ).toEuclideanLin
            ((A * M₀⁻¹ * Aᵀ).toEuclideanLin
              ((((A * M₀⁻¹ * Aᵀ).toEuclideanLin : Module.End ℝ _) ^ q) r₀)) =
          (M₀⁻¹ * (Aᵀ * A)).toEuclideanLin
            ((M₀⁻¹ * Aᵀ).toEuclideanLin
              ((((A * M₀⁻¹ * Aᵀ).toEuclideanLin : Module.End ℝ _) ^ q) r₀)) := by
      simp only [← toEuclideanLin_mul_apply, Matrix.mul_assoc]
    rw [hcomm, apply_krylov_intertwine_z A M₀ r₀ q, ← mul_apply_eq_comp, ← pow_succ']

private lemma map_A_krylovSubspace_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M₀ : Matrix (Fin n) (Fin n) ℝ) (r₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ)
    {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ Module.End.krylovSubspace (M₀⁻¹ * (Aᵀ * A)).toEuclideanLin
      ((M₀⁻¹ * Aᵀ).toEuclideanLin r₀) k) :
    A.toEuclideanLin w ∈
      Module.End.krylovSubspace (A * M₀⁻¹ * Aᵀ).toEuclideanLin r₀ (k + 1) := by
  have hle :
      Submodule.map A.toEuclideanLin
          (Module.End.krylovSubspace (M₀⁻¹ * (Aᵀ * A)).toEuclideanLin
            ((M₀⁻¹ * Aᵀ).toEuclideanLin r₀) k) ≤
        Module.End.krylovSubspace (A * M₀⁻¹ * Aᵀ).toEuclideanLin r₀ (k + 1) := by
    rw [Module.End.krylovSubspace_def, Submodule.map_span_le]
    rintro _ ⟨q, hq, rfl⟩
    rw [Set.mem_Iio] at hq
    rw [apply_krylov_intertwine_u]
    exact Module.End.pow_apply_mem_krylovSubspace _ _ (Nat.add_lt_add_right hq 1)
  exact hle (Submodule.mem_map_of_mem hw)

private lemma map_MinvAT_krylovSubspace_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M₀ : Matrix (Fin n) (Fin n) ℝ) (r₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ)
    {u : EuclideanSpace ℝ (Fin m)}
    (hu : u ∈ Module.End.krylovSubspace (A * M₀⁻¹ * Aᵀ).toEuclideanLin r₀ k) :
    (M₀⁻¹ * Aᵀ).toEuclideanLin u ∈
      Module.End.krylovSubspace (M₀⁻¹ * (Aᵀ * A)).toEuclideanLin
        ((M₀⁻¹ * Aᵀ).toEuclideanLin r₀) k := by
  have hle :
      Submodule.map (M₀⁻¹ * Aᵀ).toEuclideanLin
          (Module.End.krylovSubspace (A * M₀⁻¹ * Aᵀ).toEuclideanLin r₀ k) ≤
        Module.End.krylovSubspace (M₀⁻¹ * (Aᵀ * A)).toEuclideanLin
          ((M₀⁻¹ * Aᵀ).toEuclideanLin r₀) k := by
    rw [Module.End.krylovSubspace_def, Submodule.map_span_le]
    rintro _ ⟨q, hq, rfl⟩
    rw [Set.mem_Iio] at hq
    rw [apply_krylov_intertwine_z]
    exact Module.End.pow_apply_mem_krylovSubspace _ _ hq
  exact hle (Submodule.mem_map_of_mem hu)

end Helpers

section ConstantPreconditioner

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
  (M : ℕ → Matrix (Fin n) (Fin n) ℝ)

/-- When the preconditioner is constant $M_j = M_0$ ($j < k$) with $M_0$ positive definite,
$V_k^T Z_k = I_k$. -/
theorem ffgk_const_precond_VMat_transpose_mul_ZMat_eq_one {k : ℕ}
    {M₀ : Matrix (Fin n) (Fin n) ℝ} (hM₀ : M₀.PosDef) (hM : ∀ j < k, M j = M₀)
    (hβ : ∀ j < k, 0 < ffgkBeta A b x₀ M j)
    (hα : ∀ j < k, 0 < ffgkAlpha A b x₀ M j) :
    (ffgkVMat A b x₀ M k)ᵀ * ffgkZMat A b x₀ M k = 1 := by
  have hMPos : ∀ j < k, (M j).PosDef := fun j hj ↦ hM j hj ▸ hM₀
  have hsym : ∀ i j : Fin k,
      ⟪ffgkV A b x₀ M i, ffgkZ A b x₀ M j⟫_ℝ = ⟪ffgkV A b x₀ M j, ffgkZ A b x₀ M i⟫_ℝ := by
    intro i j
    rw [ffgkZ_eq, ffgkZ_eq, hM i i.2, hM j j.2, inner_toEuclideanLin_right,
      posDef_transpose hM₀.inv, real_inner_comm]
  ext i j
  rw [ffgk_VMat_transpose_mul_ZMat_apply, Matrix.one_apply]
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · have hne : i ≠ j := fun h ↦ hlt.ne (congrArg Fin.val h)
    simp only [hne, ↓reduceIte]
    rw [hsym i j]
    exact ffgk_orthogonality_v A b x₀ M hMPos hβ hα hlt j.2
  · obtain rfl : i = j := Fin.ext heq
    simp only [↓reduceIte]
    exact ffgk_inner_v_z_self A b x₀ M (hMPos i i.2) (hα i i.2)
  · have hne : i ≠ j := fun h ↦ hgt.ne' (congrArg Fin.val h)
    simp only [hne, ↓reduceIte]
    exact ffgk_orthogonality_v A b x₀ M hMPos hβ hα hgt i.2

/-- When the preconditioner is constant $M_j = M_0$ ($j < k$) with $M_0$ positive definite, the
columns of $Z_k$ are $M_0$-orthonormal: $Z_k^T M_0 Z_k = I_k$. -/
theorem ffgk_const_precond_ZMat_transpose_mul_M_mul_ZMat_eq_one {k : ℕ}
    {M₀ : Matrix (Fin n) (Fin n) ℝ} (hM₀ : M₀.PosDef) (hM : ∀ j < k, M j = M₀)
    (hβ : ∀ j < k, 0 < ffgkBeta A b x₀ M j)
    (hα : ∀ j < k, 0 < ffgkAlpha A b x₀ M j) :
    (ffgkZMat A b x₀ M k)ᵀ * M₀ * ffgkZMat A b x₀ M k = 1 := by
  have hMZ : M₀ * ffgkZMat A b x₀ M k = ffgkVMat A b x₀ M k := by
    ext r j
    have hlhs : (M₀ * ffgkZMat A b x₀ M k) r j = (M₀.toEuclideanLin (ffgkZ A b x₀ M j)) r := by
      rw [Matrix.mul_apply, toEuclideanLin_coord]
      simp only [ffgkZMat_apply]
    rw [hlhs, ffgkZ_eq, hM j j.2, posDef_inv_toEuclideanLin_cancel hM₀, ffgkVMat_apply]
  have hZT : (ffgkZMat A b x₀ M k)ᵀ * M₀ = (ffgkVMat A b x₀ M k)ᵀ := by
    calc (ffgkZMat A b x₀ M k)ᵀ * M₀
        = (ffgkZMat A b x₀ M k)ᵀ * M₀ᵀ := by rw [posDef_transpose hM₀]
      _ = (M₀ * ffgkZMat A b x₀ M k)ᵀ := (Matrix.transpose_mul M₀ (ffgkZMat A b x₀ M k)).symm
      _ = (ffgkVMat A b x₀ M k)ᵀ := by rw [hMZ]
  rw [hZT]
  exact ffgk_const_precond_VMat_transpose_mul_ZMat_eq_one A b x₀ M hM₀ hM hβ hα

/-- When the preconditioner is constant $M_j = M_0$ ($j < k$) with $M_0$ positive definite,
`ffgkZMat` has $M_0$-orthonormal columns (`Matrix.IsWeightedOrthonormalCols`). -/
theorem ffgk_const_precond_ZMat_isWeightedOrthonormalCols {k : ℕ}
    {M₀ : Matrix (Fin n) (Fin n) ℝ} (hM₀ : M₀.PosDef) (hM : ∀ j < k, M j = M₀)
    (hβ : ∀ j < k, 0 < ffgkBeta A b x₀ M j)
    (hα : ∀ j < k, 0 < ffgkAlpha A b x₀ M j) :
    M₀.IsWeightedOrthonormalCols (ffgkZMat A b x₀ M k) := by
  rw [Matrix.isWeightedOrthonormalCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact ffgk_const_precond_ZMat_transpose_mul_M_mul_ZMat_eq_one A b x₀ M hM₀ hM hβ hα

/-- When the preconditioner is constant $M_j = M_0$ ($j < k$) with $M_0$ positive definite, the
columns of $V_k$ are $M_0^{-1}$-orthonormal: $V_k^T M_0^{-1} V_k = I_k$. -/
theorem ffgk_const_precond_VMat_transpose_mul_inv_mul_VMat_eq_one {k : ℕ}
    {M₀ : Matrix (Fin n) (Fin n) ℝ} (hM₀ : M₀.PosDef) (hM : ∀ j < k, M j = M₀)
    (hβ : ∀ j < k, 0 < ffgkBeta A b x₀ M j)
    (hα : ∀ j < k, 0 < ffgkAlpha A b x₀ M j) :
    (ffgkVMat A b x₀ M k)ᵀ * M₀⁻¹ * ffgkVMat A b x₀ M k = 1 := by
  have hMinvV : M₀⁻¹ * ffgkVMat A b x₀ M k = ffgkZMat A b x₀ M k := by
    ext r j
    have hlhs : (M₀⁻¹ * ffgkVMat A b x₀ M k) r j =
        (M₀⁻¹.toEuclideanLin (ffgkV A b x₀ M j)) r := by
      rw [Matrix.mul_apply, toEuclideanLin_coord]
      simp only [ffgkVMat_apply]
    rw [hlhs, ← hM j j.2, ← ffgkZ_eq, ffgkZMat_apply]
  rw [Matrix.mul_assoc, hMinvV]
  exact ffgk_const_precond_VMat_transpose_mul_ZMat_eq_one A b x₀ M hM₀ hM hβ hα

/-- When the preconditioner is constant $M_j = M_0$ ($j < k$) with $M_0$ positive definite,
`ffgkVMat` has $M_0^{-1}$-orthonormal columns (`Matrix.IsWeightedOrthonormalCols`). -/
theorem ffgk_const_precond_VMat_isWeightedOrthonormalCols {k : ℕ}
    {M₀ : Matrix (Fin n) (Fin n) ℝ} (hM₀ : M₀.PosDef) (hM : ∀ j < k, M j = M₀)
    (hβ : ∀ j < k, 0 < ffgkBeta A b x₀ M j)
    (hα : ∀ j < k, 0 < ffgkAlpha A b x₀ M j) :
    (M₀⁻¹).IsWeightedOrthonormalCols (ffgkVMat A b x₀ M k) := by
  rw [Matrix.isWeightedOrthonormalCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact ffgk_const_precond_VMat_transpose_mul_inv_mul_VMat_eq_one A b x₀ M hM₀ hM hβ hα

/-- Under a constant positive-definite preconditioner $M_r = M_0$ ($r < k$), the upper-triangle
orthogonalization coefficients satisfy $n_{i, j} = \alpha_j \delta_{i, j}$ for $i \le j < k$. -/
theorem ffgk_const_precond_nCoeff_eq {k : ℕ}
    {M₀ : Matrix (Fin n) (Fin n) ℝ} (hM₀ : M₀.PosDef) (hM : ∀ r < k, M r = M₀)
    (hβ : ∀ r < k, 0 < ffgkBeta A b x₀ M r)
    (hα : ∀ r < k, 0 < ffgkAlpha A b x₀ M r)
    {i j : ℕ} (hij : i ≤ j) (hjk : j < k) :
    ffgkNCoeff A b x₀ M i j = if i = j then ffgkAlpha A b x₀ M j else 0 := by
  have hVZT := ffgk_const_precond_VMat_transpose_mul_ZMat_eq_one A b x₀ M hM₀ hM hβ hα
  have hVZ : ∀ (p q : Fin k), ⟪ffgkZ A b x₀ M q, ffgkV A b x₀ M p⟫_ℝ =
      if p = q then 1 else 0 := by
    intro p q
    have h := congrFun (congrFun hVZT p) q
    rwa [ffgk_VMat_transpose_mul_ZMat_apply, Matrix.one_apply, real_inner_comm] at h
  have hik : i < k := lt_of_le_of_lt hij hjk
  rw [ffgkNCoeff_def, inner_toEuclideanLin_left]
  cases i with
  | zero =>
    have h0 : Aᵀ.toEuclideanLin (ffgkU A b x₀ M 0) =
        ffgkAlpha A b x₀ M 0 • ffgkV A b x₀ M 0 := by
      rw [ffgk_alpha_smul_v A b x₀ M (hα 0 hik).ne', ffgkVRaw_zero]
    rw [h0, inner_smul_right, hVZ ⟨0, hik⟩ ⟨j, hjk⟩]
    by_cases hj0 : 0 = j
    · subst hj0; simp
    · have hne : (⟨0, hik⟩ : Fin k) ≠ ⟨j, hjk⟩ := fun h ↦ hj0 (congrArg Fin.val h)
      simp [hj0, hne]
  | succ p =>
    have hp : Aᵀ.toEuclideanLin (ffgkU A b x₀ M (p + 1)) =
        ffgkAlpha A b x₀ M (p + 1) • ffgkV A b x₀ M (p + 1) +
          ffgkBeta A b x₀ M (p + 1) • ffgkV A b x₀ M p := by
      rw [ffgk_alpha_smul_v A b x₀ M (hα (p + 1) hik).ne', ffgkVRaw_succ, sub_add_cancel]
    rw [hp, inner_add_right, inner_smul_right, inner_smul_right,
      hVZ ⟨p + 1, hik⟩ ⟨j, hjk⟩, hVZ ⟨p, by omega⟩ ⟨j, hjk⟩]
    have hpne : (⟨p, by omega⟩ : Fin k) ≠ ⟨j, hjk⟩ := fun h ↦ by
      have : p = j := congrArg Fin.val h
      omega
    simp only [hpne, ↓reduceIte, mul_zero, add_zero]
    by_cases hjeq : p + 1 = j
    · subst hjeq; simp
    · have hj' : (⟨p + 1, hik⟩ : Fin k) ≠ ⟨j, hjk⟩ := fun h ↦ hjeq (congrArg Fin.val h)
      simp [hjeq, hj']

/-- Under a constant positive-definite preconditioner $M_r = M_0$ ($r \le j$), the unnormalized
left FFGK recurrence collapses to $u_{j+1}^{\mathrm{raw}} = A z_j - \alpha_j u_j$. -/
theorem ffgk_const_precond_uRaw_succ {j : ℕ}
    {M₀ : Matrix (Fin n) (Fin n) ℝ} (hM₀ : M₀.PosDef) (hM : ∀ r ≤ j, M r = M₀)
    (hβ : ∀ r ≤ j, 0 < ffgkBeta A b x₀ M r)
    (hα : ∀ r ≤ j, 0 < ffgkAlpha A b x₀ M r) :
    ffgkURaw A b x₀ M (j + 1) =
      A.toEuclideanLin (ffgkZ A b x₀ M j) - ffgkAlpha A b x₀ M j • ffgkU A b x₀ M j := by
  rw [ffgkURaw_succ]
  congr 1
  rw [Finset.sum_eq_single (Fin.last j)]
  · rw [Fin.val_last, ffgk_const_precond_nCoeff_eq A b x₀ M hM₀
      (fun r hr ↦ hM r (Nat.lt_succ_iff.mp hr))
      (fun r hr ↦ hβ r (Nat.lt_succ_iff.mp hr))
      (fun r hr ↦ hα r (Nat.lt_succ_iff.mp hr)) le_rfl (Nat.lt_succ_self j)]
    simp
  · intro i _ hij
    have hne : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
    rw [ffgk_const_precond_nCoeff_eq A b x₀ M hM₀
      (fun r hr ↦ hM r (Nat.lt_succ_iff.mp hr))
      (fun r hr ↦ hβ r (Nat.lt_succ_iff.mp hr))
      (fun r hr ↦ hα r (Nat.lt_succ_iff.mp hr)) (Nat.lt_succ_iff.mp i.2) (Nat.lt_succ_self j)]
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Short 3-term $u$-recurrence under a constant preconditioner.** When $M_r = M_0$ ($r \le j$)
with $M_0$ positive definite and $\beta_r, \alpha_r > 0$ ($r \le j$),
$\beta_{j+1} u_{j+1} = A z_j - \alpha_j u_j$. -/
theorem ffgk_const_precond_beta_smul_u_succ {j : ℕ}
    {M₀ : Matrix (Fin n) (Fin n) ℝ} (hM₀ : M₀.PosDef) (hM : ∀ r ≤ j, M r = M₀)
    (hβ : ∀ r ≤ j, 0 < ffgkBeta A b x₀ M r)
    (hα : ∀ r ≤ j, 0 < ffgkAlpha A b x₀ M r) :
    ffgkBeta A b x₀ M (j + 1) • ffgkU A b x₀ M (j + 1) =
      A.toEuclideanLin (ffgkZ A b x₀ M j) - ffgkAlpha A b x₀ M j • ffgkU A b x₀ M j := by
  rw [ffgkU_succ, ffgkBeta_succ, norm_smul_inv_norm_smul,
    ffgk_const_precond_uRaw_succ A b x₀ M hM₀ hM hβ hα]

/-- When the preconditioner is constant $M_j = M_0$ ($j < k$) with $M_0$ positive definite and no
breakdown occurs through step $k$, the upper Hessenberg matrix $N_{k+}$ reduces to the lower
bidiagonal matrix $\breve{L}_{k+}$ with main diagonal $\alpha_j$ and first subdiagonal
$\beta_{j+1}$. -/
theorem ffgk_const_precond_NMat_eq_lowerBidiag {k : ℕ}
    {M₀ : Matrix (Fin n) (Fin n) ℝ} (hM₀ : M₀.PosDef) (hM : ∀ j < k, M j = M₀)
    (hnb : FFGKNoBreakdown A b x₀ M k) :
    (ffgkNMat A b x₀ M k).IsLowerBidiagonal ∧
      ∀ (i : Fin (k + 1)) (j : Fin k),
        ffgkNMat A b x₀ M k i j =
          if (i : ℕ) = (j : ℕ) then ffgkAlpha A b x₀ M j
          else if (i : ℕ) = (j : ℕ) + 1 then ffgkBeta A b x₀ M ((j : ℕ) + 1)
          else 0 := by
  have hnb' := ffgkNoBreakdown_iff.mp hnb
  have hβ : ∀ j < k, 0 < ffgkBeta A b x₀ M j := fun j hj ↦ hnb'.1 j hj.le
  have hentry : ∀ (i : Fin (k + 1)) (j : Fin k),
      ffgkNMat A b x₀ M k i j =
        if (i : ℕ) = (j : ℕ) then ffgkAlpha A b x₀ M j
        else if (i : ℕ) = (j : ℕ) + 1 then ffgkBeta A b x₀ M ((j : ℕ) + 1)
        else 0 := by
    intro i j
    rw [ffgkNMat_apply]
    by_cases hle : (i : ℕ) ≤ (j : ℕ)
    · simp only [hle, ↓reduceIte]
      rw [ffgk_const_precond_nCoeff_eq A b x₀ M hM₀ hM hβ hnb'.2 hle j.2]
      by_cases heq : (i : ℕ) = (j : ℕ)
      · simp [heq]
      · have hne2 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
        simp [heq, hne2]
    · have hne : (i : ℕ) ≠ (j : ℕ) := by omega
      simp [hle, hne]
  refine ⟨fun i j hij ↦ ?_, hentry⟩
  rw [hentry i j]
  simp [hij.1, hij.2]

private lemma ffgk_const_precond_mem_krylov {M₀ : Matrix (Fin n) (Fin n) ℝ} :
    ∀ j : ℕ, (∀ r ≤ j, M r = M₀) →
      ffgkU A b x₀ M j ∈
        Module.End.krylovSubspace (A * M₀⁻¹ * Aᵀ).toEuclideanLin
          (b - A.toEuclideanLin x₀) (j + 1) ∧
      ffgkZ A b x₀ M j ∈
        Module.End.krylovSubspace (M₀⁻¹ * (Aᵀ * A)).toEuclideanLin
          ((M₀⁻¹ * Aᵀ).toEuclideanLin (b - A.toEuclideanLin x₀)) (j + 1)
  | 0, hM => by
    have hu0 : ffgkU A b x₀ M 0 ∈
        Module.End.krylovSubspace (A * M₀⁻¹ * Aᵀ).toEuclideanLin
          (b - A.toEuclideanLin x₀) 1 := by
      rw [ffgkU_zero]
      exact Submodule.smul_mem _ _ (Module.End.mem_krylovSubspace_self le_rfl)
    refine ⟨hu0, ?_⟩
    rw [ffgkZ_eq, hM 0 le_rfl, ffgkV_eq, ffgkVRaw_zero, map_smul, ← toEuclideanLin_mul_apply]
    exact Submodule.smul_mem _ _ (map_MinvAT_krylovSubspace_le A M₀ _ 1 hu0)
  | j + 1, hM => by
    have hprev : ∀ r ≤ j,
        ffgkU A b x₀ M r ∈
          Module.End.krylovSubspace (A * M₀⁻¹ * Aᵀ).toEuclideanLin
            (b - A.toEuclideanLin x₀) (r + 1) ∧
        ffgkZ A b x₀ M r ∈
          Module.End.krylovSubspace (M₀⁻¹ * (Aᵀ * A)).toEuclideanLin
            ((M₀⁻¹ * Aᵀ).toEuclideanLin (b - A.toEuclideanLin x₀)) (r + 1) :=
      fun r hr ↦ ffgk_const_precond_mem_krylov r (fun s hs ↦ hM s (hs.trans (Nat.le_succ_of_le hr)))
    have hu_next : ffgkU A b x₀ M (j + 1) ∈
        Module.End.krylovSubspace (A * M₀⁻¹ * Aᵀ).toEuclideanLin
          (b - A.toEuclideanLin x₀) (j + 2) := by
      rw [ffgkU_succ, ffgkURaw_succ]
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
      · exact map_A_krylovSubspace_le A M₀ _ (j + 1) (hprev j le_rfl).2
      · refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
        exact Module.End.krylovSubspace_mono _ _ (by omega : (i : ℕ) + 1 ≤ j + 2)
          (hprev i (Nat.lt_succ_iff.mp i.2)).1
    refine ⟨hu_next, ?_⟩
    have hv_prev : M₀⁻¹.toEuclideanLin (ffgkV A b x₀ M j) = ffgkZ A b x₀ M j := by
      rw [ffgkZ_eq, hM j (Nat.le_succ j)]
    have hrew :
        M₀⁻¹.toEuclideanLin (ffgkV A b x₀ M (j + 1)) =
          (ffgkAlpha A b x₀ M (j + 1))⁻¹ •
            ((M₀⁻¹ * Aᵀ).toEuclideanLin (ffgkU A b x₀ M (j + 1)) -
              ffgkBeta A b x₀ M (j + 1) • ffgkZ A b x₀ M j) := by
      rw [ffgkV_eq, ffgkVRaw_succ, map_smul, map_sub, map_smul, ← toEuclideanLin_mul_apply, hv_prev]
    rw [ffgkZ_eq, hM (j + 1) le_rfl, hrew]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
    · exact map_MinvAT_krylovSubspace_le A M₀ _ (j + 2) hu_next
    · exact Submodule.smul_mem _ _
        (Module.End.krylovSubspace_mono _ _ (Nat.le_succ (j + 1)) (hprev j le_rfl).2)

/-- **Left preconditioned Krylov subspace basis.** Under a constant positive-definite
preconditioner $M_j = M_0$ ($j < k$) with $\beta_j > 0$ ($j < k$) and $\alpha_j > 0$ ($j + 1 < k$),
the left FFGK vectors $u_0, \dots, u_{k-1}$ span $\mathcal{K}_k(A M_0^{-1} A^T, b - A x_0)$. -/
theorem ffgk_const_precond_span_u_eq_krylovSubspace {k : ℕ}
    {M₀ : Matrix (Fin n) (Fin n) ℝ} (hM : ∀ j < k, M j = M₀)
    (hβ : ∀ j < k, 0 < ffgkBeta A b x₀ M j) :
    Submodule.span ℝ (Set.range fun j : Fin k ↦ ffgkU A b x₀ M j) =
      Module.End.krylovSubspace (A * M₀⁻¹ * Aᵀ).toEuclideanLin
        (b - A.toEuclideanLin x₀) k := by
  cases k with
  | zero => simp
  | succ k =>
    have hle : Submodule.span ℝ (Set.range fun j : Fin (k + 1) ↦ ffgkU A b x₀ M j) ≤
        Module.End.krylovSubspace (A * M₀⁻¹ * Aᵀ).toEuclideanLin
          (b - A.toEuclideanLin x₀) (k + 1) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Module.End.krylovSubspace_mono _ _ j.2
        (ffgk_const_precond_mem_krylov A b x₀ M j.1
          (fun r hr ↦ hM r (lt_of_le_of_lt hr j.2))).1
    have horth : Orthonormal ℝ (fun j : Fin (k + 1) ↦ ffgkU A b x₀ M j) := by
      rw [orthonormal_iff_ite]
      intro i j
      rw [ffgkU_orthonormal A b x₀ M (fun r hr ↦ hβ r (Nat.lt_succ_of_le hr))
        i (Nat.lt_succ_iff.mp i.2) j (Nat.lt_succ_iff.mp j.2)]
      by_cases hij : i = j
      · subst hij; simp
      · have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
        simp [hij, hval]
    have hdim_u :
        Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : Fin (k + 1) ↦ ffgkU A b x₀ M j)) =
          k + 1 := by
      simpa using finrank_span_eq_card horth.linearIndependent
    have hdim_k := finrank_krylovSubspace_le (A * M₀⁻¹ * Aᵀ).toEuclideanLin
      (b - A.toEuclideanLin x₀) (k + 1)
    exact Submodule.eq_of_le_of_finrank_le hle (by omega)

/-- **Right preconditioned Krylov subspace basis.** Under a constant positive-definite
preconditioner $M_j = M_0$ ($j < k$) with $\beta_j, \alpha_j > 0$ ($j < k$), the preconditioned
search vectors $z_0, \dots, z_{k-1}$ span
$\mathcal{K}_k(M_0^{-1} A^T A, M_0^{-1} A^T (b - A x_0))$. -/
theorem ffgk_const_precond_span_z_eq_krylovSubspace {k : ℕ}
    {M₀ : Matrix (Fin n) (Fin n) ℝ} (hM₀ : M₀.PosDef) (hM : ∀ j < k, M j = M₀)
    (hβ : ∀ j < k, 0 < ffgkBeta A b x₀ M j)
    (hα : ∀ j < k, 0 < ffgkAlpha A b x₀ M j) :
    Submodule.span ℝ (Set.range fun j : Fin k ↦ ffgkZ A b x₀ M j) =
      Module.End.krylovSubspace (M₀⁻¹ * (Aᵀ * A)).toEuclideanLin
        ((M₀⁻¹ * Aᵀ).toEuclideanLin (b - A.toEuclideanLin x₀)) k := by
  have hle : Submodule.span ℝ (Set.range fun j : Fin k ↦ ffgkZ A b x₀ M j) ≤
      Module.End.krylovSubspace (M₀⁻¹ * (Aᵀ * A)).toEuclideanLin
        ((M₀⁻¹ * Aᵀ).toEuclideanLin (b - A.toEuclideanLin x₀)) k := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Module.End.krylovSubspace_mono _ _ j.2
      (ffgk_const_precond_mem_krylov A b x₀ M j.1
        (fun r hr ↦ hM r (lt_of_le_of_lt hr j.2))).2
  have hMPos : ∀ j < k, (M j).PosDef := fun j hj ↦ hM j hj ▸ hM₀
  have hdim_z :
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : Fin k ↦ ffgkZ A b x₀ M j)) = k := by
    simpa using finrank_span_eq_card (ffgkZ_linearIndependent A b x₀ M hMPos hβ hα)
  have hdim_k := finrank_krylovSubspace_le (M₀⁻¹ * (Aᵀ * A)).toEuclideanLin
    ((M₀⁻¹ * Aᵀ).toEuclideanLin (b - A.toEuclideanLin x₀)) k
  exact Submodule.eq_of_le_of_finrank_le hle (by omega)

/-- Under a constant positive-definite preconditioner $M_j = M_0$ ($j < k$) with
$\beta_j, \alpha_j > 0$ ($j < k$), the FaFLSQR displacement `faflsqrIterate A b x₀ M k - x₀` lies
in the preconditioned Krylov subspace $\mathcal{K}_k(M_0^{-1} A^T A, M_0^{-1} A^T (b - A x_0))$. -/
theorem faflsqrIterate_sub_mem_krylovSubspace_of_const_precond {k : ℕ}
    {M₀ : Matrix (Fin n) (Fin n) ℝ} (hM₀ : M₀.PosDef) (hM : ∀ j < k, M j = M₀)
    (hβ : ∀ j < k, 0 < ffgkBeta A b x₀ M j)
    (hα : ∀ j < k, 0 < ffgkAlpha A b x₀ M j) :
    faflsqrIterate A b x₀ M k - x₀ ∈
      Module.End.krylovSubspace (M₀⁻¹ * (Aᵀ * A)).toEuclideanLin
        ((M₀⁻¹ * Aᵀ).toEuclideanLin (b - A.toEuclideanLin x₀)) k := by
  rw [← ffgk_const_precond_span_z_eq_krylovSubspace A b x₀ M hM₀ hM hβ hα]
  exact faflsqrIterate_sub_mem_span A b x₀ M k

/-- When all preconditioners up to step `k` equal `1`, `ffgkUMat`, `ffgkVMat`, `ffgkAlpha`, and
`ffgkBeta` satisfy `Matrix.IsGolubKahanBidiag` relative to `b - A x₀`. -/
theorem ffgk_const_one_isGolubKahanBidiag {k : ℕ}
    (hM : ∀ j < k, M j = 1) (hnb : FFGKNoBreakdown A b x₀ M k) :
    Matrix.IsGolubKahanBidiag A (b - A.toEuclideanLin x₀).ofLp
      (ffgkUMat A b x₀ M k) (ffgkVMat A b x₀ M k)
      (fun j : Fin k ↦ ffgkAlpha A b x₀ M j)
      (ffgkBeta A b x₀ M 0)
      (fun j : Fin (k - 1) ↦ ffgkBeta A b x₀ M ((j : ℕ) + 1))
      (ffgkBeta A b x₀ M k)
      (ffgkU A b x₀ M k).ofLp := by
  have hnb' := ffgkNoBreakdown_iff.mp hnb
  have hβ : ∀ j ≤ k, 0 < ffgkBeta A b x₀ M j := hnb'.1
  have hβ_lt : ∀ j < k, 0 < ffgkBeta A b x₀ M j := fun j hj ↦ hβ j hj.le
  have hU_cols : (ffgkUMat A b x₀ M k)ᵀ * ffgkUMat A b x₀ M k = 1 := by
    have hunit := ffgkUMat_isUnitaryCols_of_le A b x₀ M hβ (Nat.le_succ k)
    rwa [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] at hunit
  have hV_cols : (ffgkVMat A b x₀ M k)ᵀ * ffgkVMat A b x₀ M k = 1 := by
    have hinv := ffgk_const_precond_VMat_transpose_mul_inv_mul_VMat_eq_one A b x₀ M
      Matrix.PosDef.one hM hβ_lt hnb'.2
    simpa only [inv_one, Matrix.mul_one] using hinv
  have hZ_eq_V : ffgkZMat A b x₀ M k = ffgkVMat A b x₀ M k := by
    ext r j
    rw [ffgkZMat_apply, ffgkVMat_apply, ffgkZ_eq, hM j j.2, inv_one]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hr0 : ∀ h : 0 < k, ffgkBeta A b x₀ M 0 • (ffgkUMat A b x₀ M k).col ⟨0, h⟩ =
      (b - A.toEuclideanLin x₀).ofLp := by
    intro h
    ext r
    have hcol : (ffgkUMat A b x₀ M k).col ⟨0, h⟩ r = ffgkU A b x₀ M 0 r :=
      ffgkUMat_apply A b x₀ M k r ⟨0, h⟩
    simp only [Pi.smul_apply, smul_eq_mul, hcol]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v r)
      (ffgk_beta_smul_u_zero A b x₀ M (hβ 0 (Nat.zero_le k)).ne')
  have huNext : (ffgkUMat A b x₀ M k)ᵀ *ᵥ (ffgkU A b x₀ M k).ofLp = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ffgkUMat_apply, Pi.zero_apply]
    have horth := ffgkU_orthonormal A b x₀ M hβ i.1 (by omega) k le_rfl
    have hne : (i : ℕ) ≠ k := i.2.ne
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at horth
    rwa [inner_eq_dotProduct] at horth
  have hN := (ffgk_const_precond_NMat_eq_lowerBidiag A b x₀ M Matrix.PosDef.one hM hnb).2
  have hAV :
      A * ffgkVMat A b x₀ M k =
        ffgkUMat A b x₀ M k *
          Matrix.lowerBidiag (fun j : Fin k ↦ ffgkAlpha A b x₀ M j)
            (fun j : Fin (k - 1) ↦ ffgkBeta A b x₀ M ((j : ℕ) + 1)) +
          if h : 0 < k then
            ffgkBeta A b x₀ M k •
              Matrix.vecMulVec (ffgkU A b x₀ M k).ofLp
                (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt h⟩ 1)
          else 0 := by
    rw [← hZ_eq_V, ffgk_mul_ZMat A b x₀ M hβ]
    ext r j
    rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hcast :
        ∑ i : Fin k, ffgkUMat A b x₀ M (k + 1) r i.castSucc *
            ffgkNMat A b x₀ M k i.castSucc j =
          ∑ i : Fin k, ffgkUMat A b x₀ M k r i *
            Matrix.lowerBidiag (fun j : Fin k ↦ ffgkAlpha A b x₀ M j)
              (fun j : Fin (k - 1) ↦ ffgkBeta A b x₀ M ((j : ℕ) + 1)) i j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ffgkUMat_apply, ffgkUMat_apply, hN i.castSucc j]
      simp only [Fin.val_castSucc]
      by_cases hij : (i : ℕ) = (j : ℕ)
      · obtain rfl : i = j := Fin.ext hij
        simp [Matrix.lowerBidiag_apply_self]
      · by_cases his : (i : ℕ) = (j : ℕ) + 1
        · have heq : Matrix.lowerBidiag (fun j : Fin k ↦ ffgkAlpha A b x₀ M j)
              (fun j : Fin (k - 1) ↦ ffgkBeta A b x₀ M ((j : ℕ) + 1)) i j =
              ffgkBeta A b x₀ M ((j : ℕ) + 1) := by
            rw [Matrix.lowerBidiag_apply_of_eq_add_one _ _ his]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
            ite_eq_left_iff.mpr (fun h ↦ absurd his h), heq, mul_comm]
        · rw [Matrix.lowerBidiag_apply_ne _ _ ⟨hij, his⟩]
          simp [hij, his]
    rw [hcast]
    have hlast_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
    have hdif :
        (if h : 0 < k then
          ffgkBeta A b x₀ M k •
            Matrix.vecMulVec (ffgkU A b x₀ M k).ofLp
              (Pi.single (⟨k - 1, Nat.sub_one_lt_of_lt h⟩ : Fin k) 1)
        else 0) =
          ffgkBeta A b x₀ M k •
            Matrix.vecMulVec (ffgkU A b x₀ M k).ofLp
              (Pi.single (⟨k - 1, Nat.sub_one_lt_of_lt hlast_pos⟩ : Fin k) 1) := by
      split_ifs
      rfl
    rw [hdif]
    congr 1
    rw [ffgkUMat_apply, hN (Fin.last k) j]
    simp only [Fin.val_last, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    by_cases hjk : (j : ℕ) = k - 1
    · have hj_last : j = ⟨k - 1, Nat.sub_one_lt_of_lt hlast_pos⟩ := Fin.ext hjk
      have hne_kn : k ≠ (j : ℕ) := by omega
      have hkeq : k = (j : ℕ) + 1 := by omega
      have hsub1 : k - 1 + 1 = k := Nat.sub_add_cancel hlast_pos
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_kn),
        ite_eq_left_iff.mpr (fun h ↦ absurd hkeq h), hj_last]
      simp [hsub1, mul_comm]
    · have hne1 : k ≠ (j : ℕ) := by omega
      have hne2 : k ≠ (j : ℕ) + 1 := by omega
      have hj_ne : ⟨k - 1, Nat.sub_one_lt_of_lt hlast_pos⟩ ≠ j := fun h ↦
        hjk (congrArg Fin.val h).symm
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne2),
        Pi.single_eq_of_ne hj_ne.symm]
      simp
  have hAtU : Aᵀ * ffgkUMat A b x₀ M k =
      ffgkVMat A b x₀ M k *
        (Matrix.lowerBidiag (fun j : Fin k ↦ ffgkAlpha A b x₀ M j)
          (fun j : Fin (k - 1) ↦ ffgkBeta A b x₀ M ((j : ℕ) + 1)))ᵀ := by
    rw [← ffgkLMat_def]
    exact ffgk_transpose_mul_UMat A b x₀ M hnb'.2
  exact ⟨hU_cols, hV_cols, hr0, huNext, hAV, hAtU⟩

end ConstantPreconditioner

end Papers.arxiv_2506_19666
