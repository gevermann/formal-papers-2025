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

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.WeightedGMRES
public import Papers.arxiv_2506_19666.FastFlexibleGK

import Mathlib.Analysis.Matrix.PosDef

/-!
# Fast Flexible Golub–Kahan: One-Sided Orthogonality and Full Column Rank

Formalization of the one-sided $M_i^{-1}$-orthogonality theorem (`\label{TheoremOrthogonalityV}`),
upper triangularity and unit determinant of $V_k^T Z_k$, linear independence of the generated
bases, and full column rank of $N_{k+}$ from Section 3.2 of Eva Mikušová and Iveta Hnětynková,
"Fast Flexible LSQR with a Hybrid Variant for Efficient Large-Scale Regularization"
(`arXiv:2506.19666v1`).

## Main declarations

* `Papers.«arxiv-2506.19666».ffgk_inner_v_z_self`,
  `Papers.«arxiv-2506.19666».ffgk_inner_v_z_pred_eq_zero`,
  `Papers.«arxiv-2506.19666».ffgk_inner_v_z_succ_step`,
  `Papers.«arxiv-2506.19666».ffgk_inner_vRaw_z_eq_zero`,
  `Papers.«arxiv-2506.19666».ffgk_orthogonality_v`,
  `Papers.«arxiv-2506.19666».ffgk_orthogonality_v_precond`,
  `Papers.«arxiv-2506.19666».ffgk_V_weightedInner_eq_zero`.
* `Papers.«arxiv-2506.19666».ffgk_VMat_transpose_mul_ZMat_apply`,
  `Papers.«arxiv-2506.19666».ffgk_VMat_transpose_mul_ZMat_isUpperTriangular`,
  `Papers.«arxiv-2506.19666».ffgk_VMat_transpose_mul_ZMat_diag`,
  `Papers.«arxiv-2506.19666».ffgk_VMat_transpose_mul_ZMat_det`,
  `Papers.«arxiv-2506.19666».ffgk_VMat_transpose_mul_ZMat_isUnit`.
* `Papers.«arxiv-2506.19666».ffgkV_linearIndependent`,
  `Papers.«arxiv-2506.19666».ffgkZ_linearIndependent`,
  `Papers.«arxiv-2506.19666».ffgk_span_v_orthog_z_eq_zero`,
  `Papers.«arxiv-2506.19666».ffgkNMat_toEuclideanLin_injective`.

## Source correspondence

Corresponds to `arxivSubmission.tex` (`arXiv:2506.19666v1`),
Section 3.2 (`\label{SectionOrthogonality}`):
* `\label{TheoremOrthogonalityV}`, `\label{orthogonalityFLSQR}`,
  `\eqref{equation_vkzk1}`, `\eqref{equation_vkzi}`:
  `ffgk_inner_v_z_self`, `ffgk_inner_v_z_pred_eq_zero`, `ffgk_inner_v_z_succ_step`,
  `ffgk_inner_vRaw_z_eq_zero`, `ffgk_orthogonality_v`, `ffgk_orthogonality_v_precond`,
  `ffgk_V_weightedInner_eq_zero`, `ffgk_VMat_transpose_mul_ZMat_isUpperTriangular`,
  `ffgk_VMat_transpose_mul_ZMat_diag`, `ffgk_VMat_transpose_mul_ZMat_det`,
  `ffgk_VMat_transpose_mul_ZMat_isUnit`, `ffgkV_linearIndependent`, `ffgkZ_linearIndependent`,
  `ffgk_span_v_orthog_z_eq_zero`, `ffgkNMat_toEuclideanLin_injective`.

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

private lemma inner_eq_dotProduct {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma inner_toEuclideanLin_eq_dotProduct_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪M.toEuclideanLin v, v⟫_ℝ = v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  rw [real_inner_comm, inner_eq_dotProduct]
  rfl

private lemma posDef_inner_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪M.toEuclideanLin v, v⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct_mulVec]
  by_cases hv : v.ofLp = 0
  · simp [hv]
  · exact (hM.re_dotProduct_pos hv).le

private lemma toEuclideanLin_coord {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (r : Fin m) :
    (A.toEuclideanLin v) r = ∑ c : Fin n, A r c * v c := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

end Helpers

/-! ### One-Sided $M_i^{-1}$-Orthogonality and Linear Independence -/

section OrthogonalityV

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
  (M : ℕ → Matrix (Fin n) (Fin n) ℝ)

/-- Unit diagonal normalization: $\langle v_k, z_k \rangle = 1$ whenever $M_k$ is positive definite
and $\alpha_k > 0$. -/
theorem ffgk_inner_v_z_self {k : ℕ} (hM : (M k).PosDef) (hα : 0 < ffgkAlpha A b x₀ M k) :
    ⟪ffgkV A b x₀ M k, ffgkZ A b x₀ M k⟫_ℝ = 1 := by
  have hnonneg : 0 ≤ ⟪(M k)⁻¹.toEuclideanLin (ffgkVRaw A b x₀ M k), ffgkVRaw A b x₀ M k⟫_ℝ :=
    posDef_inner_nonneg hM.inv _
  rw [ffgkZ_eq, ffgkV_eq, map_smul, inner_smul_left, inner_smul_right, real_inner_comm]
  have hsq : ffgkAlpha A b x₀ M k ^ 2 =
      ⟪(M k)⁻¹.toEuclideanLin (ffgkVRaw A b x₀ M k), ffgkVRaw A b x₀ M k⟫_ℝ := by
    rw [ffgkAlpha_eq, Real.sq_sqrt hnonneg]
  rw [← hsq, RCLike.conj_to_real]
  have hne : ffgkAlpha A b x₀ M k ≠ 0 := hα.ne'
  field_simp

/-- Adjacent-step orthogonality: when $M_k$ is positive definite, $\beta_j > 0$ for $j \le k + 1$,
and $\alpha_k > 0$, $\langle v_{k+1}, z_k \rangle = 0$. -/
theorem ffgk_inner_v_z_pred_eq_zero {k : ℕ} (hMk : (M k).PosDef)
    (hβ : ∀ j ≤ k + 1, 0 < ffgkBeta A b x₀ M j) (hαk : 0 < ffgkAlpha A b x₀ M k) :
    ⟪ffgkV A b x₀ M (k + 1), ffgkZ A b x₀ M k⟫_ℝ = 0 := by
  have hrec_Az : A.toEuclideanLin (ffgkZ A b x₀ M k) =
      ffgkBeta A b x₀ M (k + 1) • ffgkU A b x₀ M (k + 1) +
        ∑ j : Fin (k + 1), ffgkNCoeff A b x₀ M j k • ffgkU A b x₀ M j := by
    have h1 := ffgk_beta_smul_u_succ A b x₀ M (hβ (k + 1) le_rfl).ne'
    rw [h1, ffgkURaw_succ, sub_add_cancel]
  have hu_inner : ⟪ffgkU A b x₀ M (k + 1), A.toEuclideanLin (ffgkZ A b x₀ M k)⟫_ℝ =
      ffgkBeta A b x₀ M (k + 1) := by
    rw [hrec_Az, inner_add_right, inner_smul_right, inner_sum,
      ffgkU_orthonormal A b x₀ M hβ (k + 1) le_rfl (k + 1) le_rfl]
    simp only [↓reduceIte, mul_one]
    have hsum : ∑ j : Fin (k + 1),
        ⟪ffgkU A b x₀ M (k + 1), ffgkNCoeff A b x₀ M j k • ffgkU A b x₀ M j⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [inner_smul_right, ffgkU_orthonormal A b x₀ M hβ (k + 1) le_rfl j (by omega)]
      have hne : k + 1 ≠ (j : ℕ) := by omega
      simp [hne]
    rw [hsum, add_zero]
  rw [ffgkV_eq, inner_smul_left, ffgkVRaw_succ, inner_sub_left, inner_smul_left,
    ← inner_toEuclideanLin_right, hu_inner, ffgk_inner_v_z_self A b x₀ M hMk hαk]
  simp

/-- Step-ratio identity for earlier search directions: for `i < k`, when $\beta_j > 0$ for all
$j \le k + 1$,
$\langle v_{k+1}, z_i \rangle = -(\alpha_{k+1}^{-1} \beta_{k+1}) \langle v_k, z_i \rangle$
(reflecting division by $\alpha_{k+1}$ in `ffgkV_eq`, with both sides vanishing once
$\langle v_k, z_i \rangle = 0$ is established). -/
theorem ffgk_inner_v_z_succ_step {k i : ℕ} (hik : i < k)
    (hβ : ∀ j ≤ k + 1, 0 < ffgkBeta A b x₀ M j) :
    ⟪ffgkV A b x₀ M (k + 1), ffgkZ A b x₀ M i⟫_ℝ =
      -((ffgkAlpha A b x₀ M (k + 1))⁻¹ * ffgkBeta A b x₀ M (k + 1)) *
        ⟪ffgkV A b x₀ M k, ffgkZ A b x₀ M i⟫_ℝ := by
  have hrec_Az : A.toEuclideanLin (ffgkZ A b x₀ M i) =
      ffgkBeta A b x₀ M (i + 1) • ffgkU A b x₀ M (i + 1) +
        ∑ j : Fin (i + 1), ffgkNCoeff A b x₀ M j i • ffgkU A b x₀ M j := by
    have h1 := ffgk_beta_smul_u_succ A b x₀ M (hβ (i + 1) (by omega)).ne'
    rw [h1, ffgkURaw_succ, sub_add_cancel]
  have hu_orth : ⟪ffgkU A b x₀ M (k + 1), A.toEuclideanLin (ffgkZ A b x₀ M i)⟫_ℝ = 0 := by
    rw [hrec_Az, inner_add_right, inner_smul_right, inner_sum]
    have h1 : ⟪ffgkU A b x₀ M (k + 1), ffgkU A b x₀ M (i + 1)⟫_ℝ = 0 := by
      rw [ffgkU_orthonormal A b x₀ M hβ (k + 1) le_rfl (i + 1) (by omega)]
      have hne1 : k + 1 ≠ i + 1 := by omega
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne1
    have h2 : ∑ j : Fin (i + 1), ⟪ffgkU A b x₀ M (k + 1),
        ffgkNCoeff A b x₀ M j i • ffgkU A b x₀ M j⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [inner_smul_right, ffgkU_orthonormal A b x₀ M hβ (k + 1) le_rfl j (by omega)]
      have hne : k + 1 ≠ (j : ℕ) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
    rw [h1, mul_zero, zero_add, h2]
  rw [ffgkV_eq, inner_smul_left, ffgkVRaw_succ, inner_sub_left, inner_smul_left,
    ← inner_toEuclideanLin_right, hu_orth, zero_sub]
  simp only [RCLike.conj_to_real]
  ring

/-- Unnormalized one-sided orthogonality: $\langle v_k^{\mathrm{raw}}, z_i \rangle = 0$ for all
$i < k$ whenever $M_j$ is positive definite for $j < k$, $\beta_j > 0$ for $j \le k$, and
$\alpha_j > 0$ for $j < k$. -/
theorem ffgk_inner_vRaw_z_eq_zero {k : ℕ}
    (hM : ∀ j < k, (M j).PosDef)
    (hβ : ∀ j ≤ k, 0 < ffgkBeta A b x₀ M j)
    (hα : ∀ j < k, 0 < ffgkAlpha A b x₀ M j) :
    ∀ i < k, ⟪ffgkVRaw A b x₀ M k, ffgkZ A b x₀ M i⟫_ℝ = 0 := by
  induction k with
  | zero =>
    intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  | succ k ih =>
    intro i hi
    have hrec_Az : A.toEuclideanLin (ffgkZ A b x₀ M i) =
        ffgkBeta A b x₀ M (i + 1) • ffgkU A b x₀ M (i + 1) +
          ∑ j : Fin (i + 1), ffgkNCoeff A b x₀ M j i • ffgkU A b x₀ M j := by
      have h1 := ffgk_beta_smul_u_succ A b x₀ M (hβ (i + 1) (by omega)).ne'
      rw [h1, ffgkURaw_succ, sub_add_cancel]
    have hstep :
        ⟪ffgkVRaw A b x₀ M (k + 1), ffgkZ A b x₀ M i⟫_ℝ =
          ⟪ffgkU A b x₀ M (k + 1), A.toEuclideanLin (ffgkZ A b x₀ M i)⟫_ℝ -
            ffgkBeta A b x₀ M (k + 1) * ⟪ffgkV A b x₀ M k, ffgkZ A b x₀ M i⟫_ℝ := by
      rw [ffgkVRaw_succ, inner_sub_left, inner_smul_left, inner_toEuclideanLin_right]
      simp
    rw [hstep, hrec_Az, inner_add_right, inner_smul_right, inner_sum]
    have hsum_zero :
        ∑ j : Fin (i + 1), ⟪ffgkU A b x₀ M (k + 1),
          ffgkNCoeff A b x₀ M j i • ffgkU A b x₀ M j⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [inner_smul_right, ffgkU_orthonormal A b x₀ M hβ (k + 1) le_rfl j (by omega)]
      have hne : k + 1 ≠ (j : ℕ) := by omega
      simp [hne]
    rw [hsum_zero, add_zero]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hik
    · rw [ffgkU_orthonormal A b x₀ M hβ (i + 1) le_rfl (i + 1) le_rfl]
      simp only [↓reduceIte, mul_one]
      rw [ffgk_inner_v_z_self A b x₀ M (hM i (Nat.lt_succ_self i)) (hα i (Nat.lt_succ_self i)),
        mul_one, sub_self]
    · have hne : k + 1 ≠ i + 1 := by omega
      rw [ffgkU_orthonormal A b x₀ M hβ (k + 1) le_rfl (i + 1) (by omega)]
      simp only [hne, ↓reduceIte, mul_zero, zero_sub]
      have hprev : ⟪ffgkV A b x₀ M k, ffgkZ A b x₀ M i⟫_ℝ = 0 := by
        rw [ffgkV_eq, inner_smul_left,
          ih (fun j hj ↦ hM j (Nat.lt_succ_of_lt hj))
            (fun j hj ↦ hβ j (Nat.le_succ_of_le hj))
            (fun j hj ↦ hα j (Nat.lt_succ_of_lt hj)) i hik,
          mul_zero]
      rw [hprev, mul_zero, neg_zero]

/-- One-sided orthogonality of the FFGK vectors $v_j$: for all $i < j < k$,
$\langle v_j, z_i \rangle = 0$. -/
theorem ffgk_orthogonality_v {k : ℕ}
    (hM : ∀ j < k, (M j).PosDef)
    (hβ : ∀ j < k, 0 < ffgkBeta A b x₀ M j)
    (hα : ∀ j < k, 0 < ffgkAlpha A b x₀ M j) :
    ∀ ⦃i j : ℕ⦄, i < j → j < k → ⟪ffgkV A b x₀ M j, ffgkZ A b x₀ M i⟫_ℝ = 0 := by
  intro i j hij hjk
  rw [ffgkV_eq, inner_smul_left]
  rw [ffgk_inner_vRaw_z_eq_zero A b x₀ M
    (fun r hr ↦ hM r (lt_trans hr hjk))
    (fun r hr ↦ hβ r (lt_of_le_of_lt hr hjk))
    (fun r hr ↦ hα r (lt_trans hr hjk)) i hij, mul_zero]

/-- One-sided $M_i^{-1}$-orthogonality of the FFGK vectors $v_j$: for all $i < j < k$,
$\langle v_j, M_i^{-1} v_i \rangle = 0$. -/
theorem ffgk_orthogonality_v_precond {k : ℕ}
    (hM : ∀ j < k, (M j).PosDef)
    (hβ : ∀ j < k, 0 < ffgkBeta A b x₀ M j)
    (hα : ∀ j < k, 0 < ffgkAlpha A b x₀ M j) :
    ∀ ⦃i j : ℕ⦄, i < j → j < k →
      ⟪ffgkV A b x₀ M j, (M i)⁻¹.toEuclideanLin (ffgkV A b x₀ M i)⟫_ℝ = 0 := by
  intro i j hij hjk
  simpa only [← ffgkZ_eq] using ffgk_orthogonality_v A b x₀ M hM hβ hα hij hjk

/-- Weighted inner-product form of one-sided orthogonality: for all $i < j < k$,
`(M i)⁻¹.weightedInner (ffgkV A b x₀ M j) (ffgkV A b x₀ M i) = 0`. -/
theorem ffgk_V_weightedInner_eq_zero {k : ℕ}
    (hM : ∀ j < k, (M j).PosDef)
    (hβ : ∀ j < k, 0 < ffgkBeta A b x₀ M j)
    (hα : ∀ j < k, 0 < ffgkAlpha A b x₀ M j) :
    ∀ ⦃i j : ℕ⦄, i < j → j < k →
      (M i)⁻¹.weightedInner (ffgkV A b x₀ M j) (ffgkV A b x₀ M i) = 0 := by
  intro i j hij hjk
  rw [Matrix.weightedInner_def]
  exact ffgk_orthogonality_v_precond A b x₀ M hM hβ hα hij hjk

/-- Entrywise formula for $V_k^T Z_k$: entry $(i, j)$ equals $\langle v_i, z_j \rangle$. -/
theorem ffgk_VMat_transpose_mul_ZMat_apply (k : ℕ) (i j : Fin k) :
    ((ffgkVMat A b x₀ M k)ᵀ * ffgkZMat A b x₀ M k) i j =
      ⟪ffgkV A b x₀ M i, ffgkZ A b x₀ M j⟫_ℝ := by
  rw [Matrix.mul_apply, inner_eq_dotProduct]
  simp [dotProduct]

/-- The matrix $V_k^T Z_k$ is upper triangular whenever $M_j$ is positive definite, $\beta_j > 0$,
and $\alpha_j > 0$ for all $j < k$. -/
theorem ffgk_VMat_transpose_mul_ZMat_isUpperTriangular {k : ℕ}
    (hM : ∀ j < k, (M j).PosDef)
    (hβ : ∀ j < k, 0 < ffgkBeta A b x₀ M j)
    (hα : ∀ j < k, 0 < ffgkAlpha A b x₀ M j) :
    ((ffgkVMat A b x₀ M k)ᵀ * ffgkZMat A b x₀ M k).IsUpperTriangular := by
  intro i j hij
  rw [ffgk_VMat_transpose_mul_ZMat_apply]
  exact ffgk_orthogonality_v A b x₀ M hM hβ hα hij i.2

/-- Every diagonal entry of $V_k^T Z_k$ equals $1$ whenever $M_j$ is positive definite and
$\alpha_j > 0$ for all $j < k$. -/
theorem ffgk_VMat_transpose_mul_ZMat_diag {k : ℕ}
    (hM : ∀ j < k, (M j).PosDef)
    (hα : ∀ j < k, 0 < ffgkAlpha A b x₀ M j) (i : Fin k) :
    ((ffgkVMat A b x₀ M k)ᵀ * ffgkZMat A b x₀ M k) i i = 1 := by
  rw [ffgk_VMat_transpose_mul_ZMat_apply]
  exact ffgk_inner_v_z_self A b x₀ M (hM i i.2) (hα i i.2)

/-- The determinant of $V_k^T Z_k$ equals $1$. -/
theorem ffgk_VMat_transpose_mul_ZMat_det {k : ℕ}
    (hM : ∀ j < k, (M j).PosDef)
    (hβ : ∀ j < k, 0 < ffgkBeta A b x₀ M j)
    (hα : ∀ j < k, 0 < ffgkAlpha A b x₀ M j) :
    ((ffgkVMat A b x₀ M k)ᵀ * ffgkZMat A b x₀ M k).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular
    (ffgk_VMat_transpose_mul_ZMat_isUpperTriangular A b x₀ M hM hβ hα)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  exact ffgk_VMat_transpose_mul_ZMat_diag A b x₀ M hM hα i

/-- The matrix $V_k^T Z_k$ is invertible (`IsUnit`). -/
theorem ffgk_VMat_transpose_mul_ZMat_isUnit {k : ℕ}
    (hM : ∀ j < k, (M j).PosDef)
    (hβ : ∀ j < k, 0 < ffgkBeta A b x₀ M j)
    (hα : ∀ j < k, 0 < ffgkAlpha A b x₀ M j) :
    IsUnit ((ffgkVMat A b x₀ M k)ᵀ * ffgkZMat A b x₀ M k) := by
  rw [Matrix.isUnit_iff_isUnit_det, ffgk_VMat_transpose_mul_ZMat_det A b x₀ M hM hβ hα]
  exact isUnit_one

/-- Linear independence of the right basis vectors $v_0, \dots, v_{k-1}$. -/
theorem ffgkV_linearIndependent {k : ℕ}
    (hM : ∀ j < k, (M j).PosDef)
    (hβ : ∀ j < k, 0 < ffgkBeta A b x₀ M j)
    (hα : ∀ j < k, 0 < ffgkAlpha A b x₀ M j) :
    LinearIndependent ℝ (fun j : Fin k ↦ ffgkV A b x₀ M j) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmul : ((ffgkVMat A b x₀ M k)ᵀ * ffgkZMat A b x₀ M k)ᵀ *ᵥ c = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      ffgk_VMat_transpose_mul_ZMat_apply, Pi.zero_apply]
    have hinner : ⟪∑ j : Fin k, c j • ffgkV A b x₀ M j, ffgkZ A b x₀ M i⟫_ℝ = 0 := by
      rw [hc, inner_zero_left]
    rw [sum_inner] at hinner
    simpa only [inner_smul_left, RCLike.conj_to_real, mul_comm] using hinner
  have hunit : IsUnit ((ffgkVMat A b x₀ M k)ᵀ * ffgkZMat A b x₀ M k)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose,
      ffgk_VMat_transpose_mul_ZMat_det A b x₀ M hM hβ hα]
    exact isUnit_one
  have hc0 : c = 0 := Matrix.mulVec_injective_of_isUnit hunit (by simpa using hmul)
  intro i
  exact congrFun hc0 i

/-- Linear independence of the preconditioned right basis vectors $z_0, \dots, z_{k-1}$. -/
theorem ffgkZ_linearIndependent {k : ℕ}
    (hM : ∀ j < k, (M j).PosDef)
    (hβ : ∀ j < k, 0 < ffgkBeta A b x₀ M j)
    (hα : ∀ j < k, 0 < ffgkAlpha A b x₀ M j) :
    LinearIndependent ℝ (fun j : Fin k ↦ ffgkZ A b x₀ M j) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmul : ((ffgkVMat A b x₀ M k)ᵀ * ffgkZMat A b x₀ M k) *ᵥ c = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, ffgk_VMat_transpose_mul_ZMat_apply, Pi.zero_apply]
    have hinner : ⟪ffgkV A b x₀ M i, ∑ j : Fin k, c j • ffgkZ A b x₀ M j⟫_ℝ = 0 := by
      rw [hc, inner_zero_right]
    rw [inner_sum] at hinner
    simpa only [inner_smul_right, mul_comm] using hinner
  have hunit := ffgk_VMat_transpose_mul_ZMat_isUnit A b x₀ M hM hβ hα
  have hc0 : c = 0 := Matrix.mulVec_injective_of_isUnit hunit (by simpa using hmul)
  intro i
  exact congrFun hc0 i

/-- Nondegeneracy of the pairing between $\mathrm{span}\{v_0, \dots, v_{k-1}\}$ and
$\{z_0, \dots, z_{k-1}\}$: any $w \in \mathrm{span}\{v_0, \dots, v_{k-1}\}$ orthogonal to every
$z_i$ ($i < k$) is zero. -/
theorem ffgk_span_v_orthog_z_eq_zero {k : ℕ}
    (hM : ∀ j < k, (M j).PosDef)
    (hβ : ∀ j < k, 0 < ffgkBeta A b x₀ M j)
    (hα : ∀ j < k, 0 < ffgkAlpha A b x₀ M j)
    {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦ ffgkV A b x₀ M j))
    (horth : ∀ i : Fin k, ⟪w, ffgkZ A b x₀ M i⟫_ℝ = 0) :
    w = 0 := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨c, rfl⟩ := hw
  have hmul : ((ffgkVMat A b x₀ M k)ᵀ * ffgkZMat A b x₀ M k)ᵀ *ᵥ c = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      ffgk_VMat_transpose_mul_ZMat_apply, Pi.zero_apply]
    have hi := horth i
    rw [sum_inner] at hi
    simpa only [inner_smul_left, RCLike.conj_to_real, mul_comm] using hi
  have hunit : IsUnit ((ffgkVMat A b x₀ M k)ᵀ * ffgkZMat A b x₀ M k)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose,
      ffgk_VMat_transpose_mul_ZMat_det A b x₀ M hM hβ hα]
    exact isUnit_one
  have hc0 : c = 0 := Matrix.mulVec_injective_of_isUnit hunit (by simpa using hmul)
  simp [hc0]

/-- Full column rank of the projected upper Hessenberg matrix $N_{k+}$ under `FFGKNoBreakdown`:
`(ffgkNMat A b x₀ M k).toEuclideanLin` is injective. -/
theorem ffgkNMat_toEuclideanLin_injective {k : ℕ}
    (hnb : FFGKNoBreakdown A b x₀ M k) :
    Function.Injective (ffgkNMat A b x₀ M k).toEuclideanLin := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  have hy_zero : ∀ d : ℕ, ∀ j : Fin k, k - 1 - (j : ℕ) ≤ d → y j = 0 := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have hjlast : (j : ℕ) = k - 1 := by omega
      have hcoord :
          ∑ c : Fin k, ffgkNMat A b x₀ M k ⟨k, Nat.lt_succ_self k⟩ c * y c = 0 := by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (k + 1)) ↦ v ⟨k, Nat.lt_succ_self k⟩) hy
        rw [toEuclideanLin_coord, PiLp.zero_apply] at h0
        exact h0
      rw [Finset.sum_eq_single j] at hcoord
      · rw [ffgkNMat_apply] at hcoord
        have h1 : ¬ (k ≤ (j : ℕ)) := by omega
        have h2 : k = (j : ℕ) + 1 := by omega
        dsimp only at hcoord
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), mul_eq_zero] at hcoord
        exact hcoord.resolve_left (hnb.beta_pos (by omega)).ne'
      · intro c _ hcj
        rw [ffgkNMat_apply]
        have h1 : ¬ k ≤ (c : ℕ) := by omega
        have h2 : k ≠ (c : ℕ) + 1 := fun heq ↦ hcj (Fin.ext (by omega))
        simp [h1, h2]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    | succ d ih =>
      intro j hj
      have hcoord :
          ∑ c : Fin k, ffgkNMat A b x₀ M k ⟨(j : ℕ) + 1, by omega⟩ c * y c = 0 := by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (k + 1)) ↦
          v ⟨(j : ℕ) + 1, by omega⟩) hy
        rw [toEuclideanLin_coord, PiLp.zero_apply] at h0
        exact h0
      rw [Finset.sum_eq_single j] at hcoord
      · rw [ffgkNMat_apply] at hcoord
        have h1 : ¬ ((j : ℕ) + 1 ≤ (j : ℕ)) := by omega
        simp only [h1, ↓reduceIte, mul_eq_zero] at hcoord
        exact hcoord.resolve_left (hnb.beta_pos (by omega)).ne'
      · intro c _ hcj
        rcases lt_or_gt_of_ne (fun h : (c : ℕ) = (j : ℕ) ↦ hcj (Fin.ext h)) with hlt | hgt
        · rw [ffgkNMat_apply]
          have h1 : ¬ ((j : ℕ) + 1 ≤ (c : ℕ)) := by omega
          have h2 : (j : ℕ) + 1 ≠ (c : ℕ) + 1 := by omega
          dsimp only
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h2), zero_mul]
        · rw [ih c (by omega), mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  ext j
  exact hy_zero (k - 1 - (j : ℕ)) j le_rfl

end OrthogonalityV

end Papers.arxiv_2506_19666
