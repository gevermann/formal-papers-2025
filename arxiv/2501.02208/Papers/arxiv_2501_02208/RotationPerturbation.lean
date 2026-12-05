module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Deng, Tianming Wang, "Robust
   Multi-Dimensional Scaling via Accelerated Alternating Projections", arXiv:2501.02208 (v1),
   https://arxiv.org/abs/2501.02208. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02208.Defs
public import Papers.arxiv_2501_02208.SpectralLemmas
public import Papers.arxiv_2501_02208.SubspacePerturbation
public import Mathlib.Basic.Real.Basic
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.InnerProductSpace.Sylvester
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Orthogonal Factor Alignment Perturbation for RMDS-AAP

Establishes the polar-factor rotation perturbation bound between the subspace alignment matrix
$G = A B^T$ from the rank-$r$ singular value decomposition of $(U^\star)^T U$ and the factor
alignment matrix $R = Y Z^T$ from the rank-$r$ singular value decomposition of $(X^\star)^T X$,
where $X = U \Lambda^{1/2}$ and $X^\star = U^\star (\Lambda^\star)^{1/2}$:

1. **General Sylvester polar-factor perturbation (`spectralNorm_polar_sub_le`)**: for square real
   matrices $M_1 = U_1 P_1$ and $M_2 = Q_2 U_2$ with orthogonal $U_1, U_2$, symmetric
   $m$-coercive $P_1$ ($m > 0$), and symmetric positive-semidefinite $Q_2$,
   $$\|U_1 - U_2\|_2 \le \frac{2}{m}\|M_1 - M_2\|_2.$$
2. **Square-root eigenvalue and commutator bounds (`spectralNorm_sqrt_diagonal_sub_le`,
   `spectralNorm_sqrt_diagonal_sub_le_of_psdRankTrunc`, `spectralNorm_rotation_sqrt_comm_le`)**:
   controls $\|\Lambda^{1/2} - (\Lambda^\star)^{1/2}\|_2 \le \|E\|_2 / \sqrt{\lambda_r^\star}$
   and $\|G (\Lambda^\star)^{1/2} - (\Lambda^\star)^{1/2} G\|_2 \le
   3\kappa \|E\|_2 / \sqrt{\lambda_r^\star}$ under $\|E\|_2 \le \frac{1}{2}\lambda_r^\star$.
3. **Rotation alignment perturbation (`spectralNorm_rotation_sub_le_fourteen`,
   `spectralNorm_rotation_sub_le`)**: proves the sharper bound
   $$\|G - R\|_2 \le 14 \kappa^{3/2} \frac{\|E\|_2}{\lambda_r^\star}$$
   and deduces the stated bound with constant $28$, together with unconditional existence of
   square compact SVDs (`exists_isCompactSVD_square`) and a concrete rank-$2$ non-vacuity witness
   (`rotation_perturbation_rank_two_witness`).

## Main declarations

- `exists_isCompactSVD_square`
- `spectralNorm_polar_sub_le`
- `spectralNorm_sqrt_diagonal_sub_le`, `spectralNorm_sqrt_diagonal_sub_le_of_psdRankTrunc`
- `spectralNorm_rotation_sqrt_comm_le`
- `spectralNorm_rotation_sub_le_fourteen`, `spectralNorm_rotation_sub_le`
- `rotation_perturbation_rank_two_witness`

## Source correspondence

- `main.tex` (arXiv:2501.02208v1):
  Section 4.1 (`lem:rotation_diff`, citing Ma et al. 2019, Lemma 47) and Section 4.4
  (square-root eigenvalue difference and commutator steps).
-/

public section

namespace Papers.arxiv_2501_02208

open Matrix
open scoped InnerProductSpace

/-! ### Square Compact SVD Existence and Polar Factor Perturbation -/

section PolarPerturbation

/-- Every square `r × r` real matrix admits a rank-`r` compact singular value decomposition. -/
theorem exists_isCompactSVD_square {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
    ∃ svd : Matrix.CompactSVD r r r, svd.IsCompactSVD A := by
  have hthin := (Matrix.CompactSVD.isOrderedThinSVD_def (Matrix.canonicalThinSVD A) A).mp
    (Matrix.isOrderedThinSVD_canonicalThinSVD A)
  exact ⟨(Matrix.canonicalThinSVD A).castRank (min_self r), hthin.1.castRank (min_self r)⟩

/-- Sylvester-type perturbation bound between orthogonal polar factors: if `M₁ = U₁ * P₁` with
orthogonal `U₁` and symmetric `m`-coercive `P₁` (`0 < m`), and `M₂ = Q₂ * U₂` with orthogonal
`U₂` and symmetric positive-semidefinite `Q₂`, then
`‖U₁ - U₂‖₂ ≤ (2 / m) * ‖M₁ - M₂‖₂`. -/
theorem spectralNorm_polar_sub_le {r : ℕ}
    {M₁ M₂ U₁ U₂ P₁ Q₂ : Matrix (Fin r) (Fin r) ℝ} {m : ℝ}
    (hm : 0 < m)
    (hU₁ : U₁ᵀ * U₁ = 1) (hU₂ : U₂ᵀ * U₂ = 1)
    (hP₁_symm : P₁.IsSymm) (hQ₂_symm : Q₂.IsSymm)
    (hM₁ : M₁ = U₁ * P₁) (hM₂ : M₂ = Q₂ * U₂)
    (hP₁_coerc : ∀ x : EuclideanSpace ℝ (Fin r), m * ‖x‖ ^ 2 ≤ ⟪P₁.toEuclideanLin x, x⟫_ℝ)
    (hQ₂_psd : ∀ x : EuclideanSpace ℝ (Fin r), 0 ≤ ⟪Q₂.toEuclideanLin x, x⟫_ℝ) :
    Matrix.spectralNorm (U₁ - U₂) ≤ (2 / m) * Matrix.spectralNorm (M₁ - M₂) := by
  have hU₁_orth : U₁.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hU₁
  have hU₂_orth : U₂.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hU₂
  have hU₂_right : U₂ * U₂ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp
      ((Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mpr hU₂)
  have hP₁_recover : M₁ᵀ * U₁ = P₁ := by
    calc M₁ᵀ * U₁ = P₁ᵀ * (U₁ᵀ * U₁) := by
          rw [hM₁, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = P₁ := by rw [hP₁_symm.eq, hU₁, Matrix.mul_one]
  have hQ₂_recover : U₂ * M₂ᵀ = Q₂ := by
    calc U₂ * M₂ᵀ = (U₂ * U₂ᵀ) * Q₂ᵀ := by
          rw [hM₂, Matrix.transpose_mul, ← Matrix.mul_assoc]
      _ = Q₂ := by rw [hU₂_right, Matrix.one_mul, hQ₂_symm.eq]
  have hsyl_mat :
      Q₂ * (U₁ - U₂) + (U₁ - U₂) * P₁ = (M₁ - M₂) - U₂ * (M₁ - M₂)ᵀ * U₁ := by
    calc Q₂ * (U₁ - U₂) + (U₁ - U₂) * P₁
        = Q₂ * U₁ - Q₂ * U₂ + (U₁ * P₁ - U₂ * P₁) := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = (U₂ * M₂ᵀ) * U₁ - M₂ + (M₁ - U₂ * (M₁ᵀ * U₁)) := by
          rw [hQ₂_recover, ← hM₂, ← hM₁, hP₁_recover]
      _ = (M₁ - M₂) - U₂ * (M₁ - M₂)ᵀ * U₁ := by
          rw [Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]
          simp only [Matrix.mul_assoc]
          abel
  let A : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    LinearMap.toContinuousLinearMap Q₂.toEuclideanLin
  let B : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    LinearMap.toContinuousLinearMap P₁.toEuclideanLin
  let X : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    LinearMap.toContinuousLinearMap (U₁ - U₂).toEuclideanLin
  have hA : ∀ x : EuclideanSpace ℝ (Fin r), 0 * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_ℝ := by
    intro x
    rw [zero_mul, RCLike.re_to_real]
    exact hQ₂_psd x
  have hB : ∀ y : EuclideanSpace ℝ (Fin r), m * ‖y‖ ^ 2 ≤ RCLike.re ⟪B y, y⟫_ℝ := by
    intro y
    rw [RCLike.re_to_real]
    exact hP₁_coerc y
  have hSyl_op :
      A ∘L X + X ∘L B =
        LinearMap.toContinuousLinearMap
          (Q₂ * (U₁ - U₂) + (U₁ - U₂) * P₁).toEuclideanLin := by
    ext x i
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', A, B, X]
    change (Q₂ *ᵥ ((U₁ - U₂) *ᵥ x.ofLp) + (U₁ - U₂) *ᵥ (P₁ *ᵥ x.ofLp)) i =
      ((Q₂ * (U₁ - U₂) + (U₁ - U₂) * P₁) *ᵥ x.ofLp) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec]
  have hcoerc := ContinuousLinearMap.add_mul_norm_le_norm_comp_add_comp hA hB X
  rw [zero_add, hSyl_op] at hcoerc
  have hX_norm : ‖X‖ = Matrix.spectralNorm (U₁ - U₂) :=
    (Matrix.spectralNorm_def (U₁ - U₂)).symm
  have hRHS_norm :
      ‖LinearMap.toContinuousLinearMap
          (Q₂ * (U₁ - U₂) + (U₁ - U₂) * P₁).toEuclideanLin‖ =
        Matrix.spectralNorm (Q₂ * (U₁ - U₂) + (U₁ - U₂) * P₁) :=
    (Matrix.spectralNorm_def _).symm
  rw [hX_norm, hRHS_norm, hsyl_mat] at hcoerc
  have hrot_term :
      Matrix.spectralNorm (U₂ * (M₁ - M₂)ᵀ * U₁) ≤ Matrix.spectralNorm (M₁ - M₂) := by
    calc Matrix.spectralNorm (U₂ * (M₁ - M₂)ᵀ * U₁)
        = Matrix.spectralNorm (U₂ * ((M₁ - M₂)ᵀ * U₁)) := by rw [Matrix.mul_assoc]
      _ = Matrix.spectralNorm ((M₁ - M₂)ᵀ * U₁) := hU₂_orth.spectralNorm_mul_left _
      _ ≤ Matrix.spectralNorm (M₁ - M₂)ᵀ :=
          spectralNorm_mul_le_isOrthonormalCols_right _ hU₁_orth
      _ = Matrix.spectralNorm (M₁ - M₂) := Matrix.spectralNorm_transpose _
  have hsum_le :
      Matrix.spectralNorm ((M₁ - M₂) - U₂ * (M₁ - M₂)ᵀ * U₁) ≤
        2 * Matrix.spectralNorm (M₁ - M₂) := by
    calc Matrix.spectralNorm ((M₁ - M₂) - U₂ * (M₁ - M₂)ᵀ * U₁)
        ≤ Matrix.spectralNorm (M₁ - M₂) + Matrix.spectralNorm (U₂ * (M₁ - M₂)ᵀ * U₁) :=
          Matrix.spectralNorm_sub_le _ _
      _ ≤ Matrix.spectralNorm (M₁ - M₂) + Matrix.spectralNorm (M₁ - M₂) :=
          add_le_add le_rfl hrot_term
      _ = 2 * Matrix.spectralNorm (M₁ - M₂) := (two_mul _).symm
  have hm_le : m * Matrix.spectralNorm (U₁ - U₂) ≤ 2 * Matrix.spectralNorm (M₁ - M₂) :=
    hcoerc.trans hsum_le
  calc Matrix.spectralNorm (U₁ - U₂)
      ≤ (2 * Matrix.spectralNorm (M₁ - M₂)) / m := (le_div_iff₀' hm).mpr hm_le
    _ = (2 / m) * Matrix.spectralNorm (M₁ - M₂) := by ring

private lemma left_polar_of_isCompactSVD {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    {svd : Matrix.CompactSVD r r r} (hsvd : svd.IsCompactSVD A) :
    let Q := svd.U * Matrix.diagonal svd.s * svd.Uᵀ
    let R := svd.U * svd.Vᵀ
    Q.IsSymm ∧ A = Q * R ∧
      (∀ x : EuclideanSpace ℝ (Fin r), 0 ≤ ⟪Q.toEuclideanLin x, x⟫_ℝ) := by
  obtain ⟨hU, _, hs_nn, hA⟩ := (Matrix.CompactSVD.isCompactSVD_def svd A).mp hsvd
  rw [Matrix.CompactSVD.eval_def] at hA
  have hUtU : svd.Uᵀ * svd.U = 1 := Matrix.isOrthonormalCols_iff.mp hU
  refine ⟨isSymm_of_eq_mul_diagonal rfl, ?_, fun x ↦ ?_⟩
  · calc A = svd.U * Matrix.diagonal svd.s * svd.Vᵀ := hA
      _ = svd.U * Matrix.diagonal svd.s * (svd.Uᵀ * svd.U) * svd.Vᵀ := by
          rw [hUtU, Matrix.mul_one]
      _ = (svd.U * Matrix.diagonal svd.s * svd.Uᵀ) * (svd.U * svd.Vᵀ) := by
          simp only [Matrix.mul_assoc]
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    change 0 ≤ x.ofLp ⬝ᵥ ((svd.U * Matrix.diagonal svd.s * svd.Uᵀ) *ᵥ x.ofLp)
    have hmv :
        (svd.U * Matrix.diagonal svd.s * svd.Uᵀ) *ᵥ x.ofLp =
          svd.U *ᵥ (Matrix.diagonal svd.s *ᵥ (svd.Uᵀ *ᵥ x.ofLp)) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hmv, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    set y : Fin r → ℝ := svd.Uᵀ *ᵥ x.ofLp
    have hdot : y ⬝ᵥ (Matrix.diagonal svd.s *ᵥ y) = ∑ j : Fin r, svd.s j * y j ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdot]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hs_nn j) (sq_nonneg _)

private lemma right_polar_diagonal_mul_orthogonal {r : ℕ}
    {lamstar : Fin r → ℝ} {m : ℝ} (hstar_ge : ∀ j, m ≤ lamstar j)
    {G : Matrix (Fin r) (Fin r) ℝ} (hGtG : Gᵀ * G = 1) (hGGt : G * Gᵀ = 1) :
    let P := Gᵀ * Matrix.diagonal lamstar * G
    P.IsSymm ∧ Matrix.diagonal lamstar * G = G * P ∧
      (∀ x : EuclideanSpace ℝ (Fin r), m * ‖x‖ ^ 2 ≤ ⟪P.toEuclideanLin x, x⟫_ℝ) := by
  have hG_orth : G.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hGtG
  have hsymm : (Gᵀ * Matrix.diagonal lamstar * G).IsSymm := by
    have hEq : Gᵀ * Matrix.diagonal lamstar * G = Gᵀ * Matrix.diagonal lamstar * (Gᵀ)ᵀ := by
      rw [Matrix.transpose_transpose]
    exact isSymm_of_eq_mul_diagonal hEq
  refine ⟨hsymm, ?_, fun x ↦ ?_⟩
  · calc Matrix.diagonal lamstar * G
        = (G * Gᵀ) * Matrix.diagonal lamstar * G := by rw [hGGt, Matrix.one_mul]
      _ = G * (Gᵀ * Matrix.diagonal lamstar * G) := by simp only [Matrix.mul_assoc]
  · have hnorm : ‖G.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [hG_orth.norm_toEuclideanLin x]
    have hsum_sq : ∑ j : Fin r, (G *ᵥ x.ofLp) j ^ 2 = ‖x‖ ^ 2 := by
      rw [← hnorm, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Real.norm_eq_abs, sq_abs]
      rfl
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    change m * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ ((Gᵀ * Matrix.diagonal lamstar * G) *ᵥ x.ofLp)
    have hmv :
        (Gᵀ * Matrix.diagonal lamstar * G) *ᵥ x.ofLp =
          Gᵀ *ᵥ (Matrix.diagonal lamstar *ᵥ (G *ᵥ x.ofLp)) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hmv, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    set y : Fin r → ℝ := G *ᵥ x.ofLp
    have hdot : y ⬝ᵥ (Matrix.diagonal lamstar *ᵥ y) = ∑ j : Fin r, lamstar j * y j ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdot, ← hsum_sq, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hstar_ge j) (sq_nonneg _)

end PolarPerturbation

/-! ### Square-Root Eigenvalue Difference and Commutator Estimates -/

section SqrtAndCommutatorEstimates

private lemma rpow_three_div_two_eq {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [Real.zero_rpow (by norm_num), zero_mul]
  · have hexp : ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 := by norm_num
    rw [hexp, Real.rpow_add hx_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- Spectral norm bound on the difference of diagonal square roots: if `0 ≤ lam j`,
`0 < m ≤ lamstar j`, and `|lam j - lamstar j| ≤ b` (`0 ≤ b`), then
`‖diagonal √lam - diagonal √lamstar‖₂ ≤ b / √m`. -/
theorem spectralNorm_sqrt_diagonal_sub_le {r : ℕ} {lam lamstar : Fin r → ℝ} {m b : ℝ}
    (hm : 0 < m) (hb : 0 ≤ b)
    (hlam_nn : ∀ j, 0 ≤ lam j) (hstar_ge : ∀ j, m ≤ lamstar j)
    (hdiff : ∀ j, |lam j - lamstar j| ≤ b) :
    Matrix.spectralNorm
        (Matrix.diagonal (fun j ↦ Real.sqrt (lam j)) -
          Matrix.diagonal (fun j ↦ Real.sqrt (lamstar j))) ≤
      b / Real.sqrt m := by
  have hdiag_sub :
      Matrix.diagonal (fun j ↦ Real.sqrt (lam j)) -
          Matrix.diagonal (fun j ↦ Real.sqrt (lamstar j)) =
        Matrix.diagonal (fun j ↦ Real.sqrt (lam j) - Real.sqrt (lamstar j)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiag_sub]
  have hsqrt_m_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  refine spectralNorm_diagonal_le _ (div_nonneg hb hsqrt_m_pos.le) fun j ↦ ?_
  have hsum_ge : Real.sqrt m ≤ Real.sqrt (lam j) + Real.sqrt (lamstar j) := by
    have h1 : 0 ≤ Real.sqrt (lam j) := Real.sqrt_nonneg _
    have h2 : Real.sqrt m ≤ Real.sqrt (lamstar j) := Real.sqrt_le_sqrt (hstar_ge j)
    linarith
  have hprod :
      (Real.sqrt (lam j) - Real.sqrt (lamstar j)) *
          (Real.sqrt (lam j) + Real.sqrt (lamstar j)) =
        lam j - lamstar j := by
    have hsq1 : Real.sqrt (lam j) ^ 2 = lam j := Real.sq_sqrt (hlam_nn j)
    have hsq2 : Real.sqrt (lamstar j) ^ 2 = lamstar j :=
      Real.sq_sqrt (hm.le.trans (hstar_ge j))
    nlinarith
  have habs_mul :
      |Real.sqrt (lam j) - Real.sqrt (lamstar j)| * Real.sqrt m ≤ b := by
    calc |Real.sqrt (lam j) - Real.sqrt (lamstar j)| * Real.sqrt m
        ≤ |Real.sqrt (lam j) - Real.sqrt (lamstar j)| *
            (Real.sqrt (lam j) + Real.sqrt (lamstar j)) :=
          mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
      _ = |(Real.sqrt (lam j) - Real.sqrt (lamstar j)) *
            (Real.sqrt (lam j) + Real.sqrt (lamstar j))| := by
          rw [abs_mul, abs_of_pos (lt_of_lt_of_le hsqrt_m_pos hsum_ge)]
      _ = |lam j - lamstar j| := by rw [hprod]
      _ ≤ b := hdiff j
  exact (le_div_iff₀ hsqrt_m_pos).mpr habs_mul

/-- Under $\|E\|_2 \le \frac{1}{2}\lambda_r^\star$ and $L = \mathcal{H}_r^+(L^\star + E) =
U \Lambda U^T$, the square-root eigenvalue matrices satisfy
$\|\Lambda^{1/2} - (\Lambda^\star)^{1/2}\|_2 \le \|E\|_2 / \sqrt{\lambda_r^\star}$. -/
theorem spectralNorm_sqrt_diagonal_sub_le_of_psdRankTrunc {n r : ℕ} (hr : 1 ≤ r)
    {Lstar L E : Matrix (Fin n) (Fin n) ℝ}
    {Ustar U : Matrix (Fin n) (Fin r) ℝ} {lamstar lam : Fin r → ℝ}
    (hUstar : Ustar.IsOrthonormalCols) (hanti_star : Antitone lamstar)
    (hpos_star : ∀ j, 0 < lamstar j)
    (hLstar : Lstar = Ustar * Matrix.diagonal lamstar * Ustarᵀ)
    (hE_symm : E.IsSymm)
    (hE : Matrix.spectralNorm E ≤ (1 / 2 : ℝ) * lamstar ⟨r - 1, by omega⟩)
    (hL : L = psdRankTrunc r (Lstar + E))
    (hU : U.IsOrthonormalCols) (hanti : Antitone lam) (hlam_pos : ∀ j, 0 < lam j)
    (hLU : L = U * Matrix.diagonal lam * Uᵀ) :
    Matrix.spectralNorm
        (Matrix.diagonal (fun j ↦ Real.sqrt (lam j)) -
          Matrix.diagonal (fun j ↦ Real.sqrt (lamstar j))) ≤
      Matrix.spectralNorm E / Real.sqrt (lamstar ⟨r - 1, by omega⟩) := by
  have hrn : r ≤ n := le_of_isOrthonormalCols hUstar
  obtain ⟨_, _, hdiff, _, _⟩ := lam_eq_topEigVals_and_add_mul hr hrn hUstar hanti_star
    hpos_star hLstar hE_symm hE hL hU hanti hlam_pos hLU
  exact spectralNorm_sqrt_diagonal_sub_le (hpos_star ⟨r - 1, by omega⟩)
    (Matrix.spectralNorm_nonneg E) (fun j ↦ (hlam_pos j).le)
    (fun j ↦ hanti_star (Nat.le_pred_of_lt j.2)) hdiff

/-- Square-root commutator bound with the subspace polar factor `G = svdH.U * svdH.Vᵀ` under
`‖E‖₂ ≤ (1 / 2) * λ_r^*`:
`‖G * (Λ^*)^{1/2} - (Λ^*)^{1/2} * G‖₂ ≤ 3 * (λ_1^* / λ_r^*) * (‖E‖₂ / √(λ_r^*))`. -/
theorem spectralNorm_rotation_sqrt_comm_le {n r : ℕ} (hr : 1 ≤ r)
    {Lstar L E : Matrix (Fin n) (Fin n) ℝ}
    {Ustar U : Matrix (Fin n) (Fin r) ℝ} {lamstar lam : Fin r → ℝ}
    (hUstar : Ustar.IsOrthonormalCols) (hanti_star : Antitone lamstar)
    (hpos_star : ∀ j, 0 < lamstar j)
    (hLstar : Lstar = Ustar * Matrix.diagonal lamstar * Ustarᵀ)
    (hE_symm : E.IsSymm)
    (hE : Matrix.spectralNorm E ≤ (1 / 2 : ℝ) * lamstar ⟨r - 1, by omega⟩)
    (hL : L = psdRankTrunc r (Lstar + E))
    (hU : U.IsOrthonormalCols) (hanti : Antitone lam) (hlam_pos : ∀ j, 0 < lam j)
    (hLU : L = U * Matrix.diagonal lam * Uᵀ)
    {svdH : Matrix.CompactSVD r r r} (hsvdH : svdH.IsCompactSVD (Ustarᵀ * U)) :
    Matrix.spectralNorm
        ((svdH.U * svdH.Vᵀ) * Matrix.diagonal (fun j ↦ Real.sqrt (lamstar j)) -
          Matrix.diagonal (fun j ↦ Real.sqrt (lamstar j)) * (svdH.U * svdH.Vᵀ)) ≤
      3 * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩) *
        (Matrix.spectralNorm E / Real.sqrt (lamstar ⟨r - 1, by omega⟩)) := by
  set lam1 : ℝ := lamstar ⟨0, hr⟩
  set lamr : ℝ := lamstar ⟨r - 1, by omega⟩
  have hlam1_pos : 0 < lam1 := hpos_star ⟨0, hr⟩
  have hlamr_pos : 0 < lamr := hpos_star ⟨r - 1, by omega⟩
  have hlamr_le_lam1 : lamr ≤ lam1 :=
    hanti_star (show (⟨0, hr⟩ : Fin r) ≤ ⟨r - 1, by omega⟩ from Nat.zero_le _)
  have hκ_ge_one : 1 ≤ lam1 / lamr := (one_le_div hlamr_pos).mpr hlamr_le_lam1
  obtain ⟨hGtG, _⟩ := orthogonal_rotation_of_isCompactSVD hsvdH
  have hschmitt := spectralNorm_sqrt_sub_conj_le hlamr_pos
    (fun j ↦ hanti_star (Nat.le_pred_of_lt j.2)) hGtG
  have hcomm := spectralNorm_diagonal_rotation_comm_le hr hUstar hanti_star hpos_star hLstar
    hE_symm hE hL hU hanti hlam_pos hLU hsvdH
  have hgap_half : (1 / 2 : ℝ) * lamr ≤ lamr - Matrix.spectralNorm E := by linarith
  have hfrac_le :
      2 * lam1 / (lamr - Matrix.spectralNorm E) ≤ 4 * (lam1 / lamr) := by
    calc 2 * lam1 / (lamr - Matrix.spectralNorm E)
        ≤ 2 * lam1 / ((1 / 2 : ℝ) * lamr) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hgap_half
      _ = 4 * (lam1 / lamr) := by ring
  have hcomm_six :
      Matrix.spectralNorm
          (Matrix.diagonal lamstar * (svdH.U * svdH.Vᵀ) -
            (svdH.U * svdH.Vᵀ) * Matrix.diagonal lamstar) ≤
        6 * (lam1 / lamr) * Matrix.spectralNorm E := by
    refine hcomm.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Matrix.spectralNorm_nonneg E)
    linarith
  have hsqrt_pos : 0 < 2 * Real.sqrt lamr := by positivity
  calc Matrix.spectralNorm
          ((svdH.U * svdH.Vᵀ) * Matrix.diagonal (fun j ↦ Real.sqrt (lamstar j)) -
            Matrix.diagonal (fun j ↦ Real.sqrt (lamstar j)) * (svdH.U * svdH.Vᵀ))
      ≤ Matrix.spectralNorm
            (Matrix.diagonal lamstar * (svdH.U * svdH.Vᵀ) -
              (svdH.U * svdH.Vᵀ) * Matrix.diagonal lamstar) /
          (2 * Real.sqrt lamr) := hschmitt
    _ ≤ (6 * (lam1 / lamr) * Matrix.spectralNorm E) / (2 * Real.sqrt lamr) :=
        div_le_div_of_nonneg_right hcomm_six hsqrt_pos.le
    _ = 3 * (lam1 / lamr) * (Matrix.spectralNorm E / Real.sqrt lamr) := by ring

end SqrtAndCommutatorEstimates

/-! ### Orthogonal Factor Alignment Perturbation Bounds -/

section RotationAlignment

/-- Sharper rotation alignment perturbation bound with constant `14`: under
`‖E‖₂ ≤ (1 / 2) * λ_r^*`, if `svdH` is a compact SVD of `Ustarᵀ * U` (`G = svdH.U * svdH.Vᵀ`)
and `svdX` is a compact SVD of `(Ustar * (Λ^*)^{1/2})ᵀ * (U * Λ^{1/2})`
(`R = svdX.U * svdX.Vᵀ`), then
`‖G - R‖₂ ≤ 14 * (λ_1^* / λ_r^*)^{3/2} * (‖E‖₂ / λ_r^*)`. -/
theorem spectralNorm_rotation_sub_le_fourteen {n r : ℕ} (hr : 1 ≤ r)
    {Lstar L E : Matrix (Fin n) (Fin n) ℝ}
    {Ustar U : Matrix (Fin n) (Fin r) ℝ} {lamstar lam : Fin r → ℝ}
    (hUstar : Ustar.IsOrthonormalCols) (hanti_star : Antitone lamstar)
    (hpos_star : ∀ j, 0 < lamstar j)
    (hLstar : Lstar = Ustar * Matrix.diagonal lamstar * Ustarᵀ)
    (hE_symm : E.IsSymm)
    (hE : Matrix.spectralNorm E ≤ (1 / 2 : ℝ) * lamstar ⟨r - 1, by omega⟩)
    (hL : L = psdRankTrunc r (Lstar + E))
    (hU : U.IsOrthonormalCols) (hanti : Antitone lam) (hlam_pos : ∀ j, 0 < lam j)
    (hLU : L = U * Matrix.diagonal lam * Uᵀ)
    {svdH svdX : Matrix.CompactSVD r r r}
    (hsvdH : svdH.IsCompactSVD (Ustarᵀ * U))
    (hsvdX : svdX.IsCompactSVD
      ((Ustar * Matrix.diagonal (fun j ↦ Real.sqrt (lamstar j)))ᵀ *
        (U * Matrix.diagonal (fun j ↦ Real.sqrt (lam j))))) :
    Matrix.spectralNorm (svdH.U * svdH.Vᵀ - svdX.U * svdX.Vᵀ) ≤
      14 * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩) ^ ((3 : ℝ) / 2) *
        (Matrix.spectralNorm E / lamstar ⟨r - 1, by omega⟩) := by
  have hrn : r ≤ n := le_of_isOrthonormalCols hUstar
  obtain ⟨_, _, _, _, hlam_le⟩ := lam_eq_topEigVals_and_add_mul hr hrn hUstar hanti_star
    hpos_star hLstar hE_symm hE hL hU hanti hlam_pos hLU
  set lam1 : ℝ := lamstar ⟨0, hr⟩
  set lamr : ℝ := lamstar ⟨r - 1, by omega⟩
  set κ : ℝ := lam1 / lamr
  set Sstar : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun j ↦ Real.sqrt (lamstar j)
  set S : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun j ↦ Real.sqrt (lam j)
  set H : Matrix (Fin r) (Fin r) ℝ := Ustarᵀ * U
  set G : Matrix (Fin r) (Fin r) ℝ := svdH.U * svdH.Vᵀ
  set R : Matrix (Fin r) (Fin r) ℝ := svdX.U * svdX.Vᵀ
  set M₁ : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal lamstar * G
  set M₂ : Matrix (Fin r) (Fin r) ℝ := (Ustar * Sstar)ᵀ * (U * S)
  have hlam1_pos : 0 < lam1 := hpos_star ⟨0, hr⟩
  have hlamr_pos : 0 < lamr := hpos_star ⟨r - 1, by omega⟩
  have hlamr_le_lam1 : lamr ≤ lam1 :=
    hanti_star (show (⟨0, hr⟩ : Fin r) ≤ ⟨r - 1, by omega⟩ from Nat.zero_le _)
  have hκ_ge_one : 1 ≤ κ := (one_le_div hlamr_pos).mpr hlamr_le_lam1
  have hκ_nn : 0 ≤ κ := zero_le_one.trans hκ_ge_one
  have hsqrt_κ_ge_one : 1 ≤ Real.sqrt κ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hκ_ge_one
  have hκ_le_rpow : κ ≤ κ * Real.sqrt κ := le_mul_of_one_le_right hκ_nn hsqrt_κ_ge_one
  have hsqrt_κ_le_rpow : Real.sqrt κ ≤ κ * Real.sqrt κ :=
    le_mul_of_one_le_left (Real.sqrt_nonneg κ) hκ_ge_one
  have hsqrt_ratio : Real.sqrt lam1 / Real.sqrt lamr = Real.sqrt κ :=
    (Real.sqrt_div hlam1_pos.le lamr).symm
  obtain ⟨hGtG, hGGt⟩ := orthogonal_rotation_of_isCompactSVD hsvdH
  obtain ⟨hRtR, _⟩ := orthogonal_rotation_of_isCompactSVD hsvdX
  have hG_orth : G.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hGtG
  obtain ⟨hP₁_symm, hM₁_eq, hP₁_coerc⟩ := right_polar_diagonal_mul_orthogonal
    (m := lamr) (fun j ↦ hanti_star (Nat.le_pred_of_lt j.2)) hGtG hGGt
  obtain ⟨hQ₂_symm, hM₂_eq, hQ₂_psd⟩ := left_polar_of_isCompactSVD hsvdX
  have hpolar := spectralNorm_polar_sub_le hlamr_pos hGtG hRtR hP₁_symm hQ₂_symm
    hM₁_eq hM₂_eq hP₁_coerc hQ₂_psd
  have hM₂_simp : M₂ = Sstar * H * S := by
    simp only [M₂, H, Sstar, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hSstar_sq : Sstar * Sstar = Matrix.diagonal lamstar := by
    simp only [Sstar, Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    exact Real.mul_self_sqrt (hpos_star j).le
  have hdecomp :
      M₂ - M₁ =
        Sstar * (H - G) * S + Sstar * G * (S - Sstar) + Sstar * (G * Sstar - Sstar * G) := by
    rw [hM₂_simp]
    have hM₁_sq : M₁ = Sstar * Sstar * G := by rw [hSstar_sq]
    rw [hM₁_sq]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have hSstar_norm : Matrix.spectralNorm Sstar ≤ Real.sqrt lam1 := by
    refine spectralNorm_diagonal_le _ (Real.sqrt_nonneg lam1) fun j ↦ ?_
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hanti_star (Nat.zero_le _))
  have hS_norm : Matrix.spectralNorm S ≤ Real.sqrt (3 / 2) * Real.sqrt lam1 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2) lam1]
    refine spectralNorm_diagonal_le _ (Real.sqrt_nonneg _) fun j ↦ ?_
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hlam_le j)
  have hHG_norm : Matrix.spectralNorm (H - G) ≤ 2 * (Matrix.spectralNorm E / lamr) := by
    have hrot := spectralNorm_sub_rotation_le hr hUstar hanti_star hpos_star hLstar hE_symm hE
      hL hU hanti hlam_pos hLU hsvdH
    have hgap : (1 / 2 : ℝ) * lamr ≤ lamr - Matrix.spectralNorm E := by linarith
    calc Matrix.spectralNorm (H - G)
        ≤ Matrix.spectralNorm E / (lamr - Matrix.spectralNorm E) := hrot
      _ ≤ Matrix.spectralNorm E / ((1 / 2 : ℝ) * lamr) :=
          div_le_div_of_nonneg_left (Matrix.spectralNorm_nonneg E) (by positivity) hgap
      _ = 2 * (Matrix.spectralNorm E / lamr) := by ring
  have hterm1 :
      Matrix.spectralNorm (Sstar * (H - G) * S) ≤
        3 * (κ * Real.sqrt κ) * Matrix.spectralNorm E := by
    have hsqrt_le : Real.sqrt (3 / 2) ≤ (3 / 2 : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hsq_lam1 : Real.sqrt lam1 * Real.sqrt lam1 = lam1 := Real.mul_self_sqrt hlam1_pos.le
    calc Matrix.spectralNorm (Sstar * (H - G) * S)
        ≤ Matrix.spectralNorm (Sstar * (H - G)) * Matrix.spectralNorm S :=
          Matrix.spectralNorm_mul_le _ _
      _ ≤ (Matrix.spectralNorm Sstar * Matrix.spectralNorm (H - G)) *
            (Real.sqrt (3 / 2) * Real.sqrt lam1) :=
          mul_le_mul (Matrix.spectralNorm_mul_le _ _) hS_norm
            (Matrix.spectralNorm_nonneg _)
            (mul_nonneg (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _))
      _ ≤ (Real.sqrt lam1 * (2 * (Matrix.spectralNorm E / lamr))) *
            ((3 / 2 : ℝ) * Real.sqrt lam1) := by
          refine mul_le_mul (mul_le_mul hSstar_norm hHG_norm (Matrix.spectralNorm_nonneg _)
            (Real.sqrt_nonneg _))
            (mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _))
            (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            (mul_nonneg (Real.sqrt_nonneg _)
              (mul_nonneg (by norm_num) (div_nonneg (Matrix.spectralNorm_nonneg E) hlamr_pos.le)))
      _ = 3 * ((Real.sqrt lam1 * Real.sqrt lam1) / lamr) * Matrix.spectralNorm E := by ring
      _ = 3 * κ * Matrix.spectralNorm E := by rw [hsq_lam1]
      _ ≤ 3 * (κ * Real.sqrt κ) * Matrix.spectralNorm E := by
          nlinarith [Matrix.spectralNorm_nonneg E]
  have hterm2 :
      Matrix.spectralNorm (Sstar * G * (S - Sstar)) ≤
        (κ * Real.sqrt κ) * Matrix.spectralNorm E := by
    have hSG : Matrix.spectralNorm (Sstar * G) ≤ Real.sqrt lam1 :=
      (spectralNorm_mul_le_isOrthonormalCols_right Sstar hG_orth).trans hSstar_norm
    have hSS : Matrix.spectralNorm (S - Sstar) ≤ Matrix.spectralNorm E / Real.sqrt lamr :=
      spectralNorm_sqrt_diagonal_sub_le_of_psdRankTrunc hr hUstar hanti_star hpos_star hLstar
        hE_symm hE hL hU hanti hlam_pos hLU
    calc Matrix.spectralNorm (Sstar * G * (S - Sstar))
        ≤ Matrix.spectralNorm (Sstar * G) * Matrix.spectralNorm (S - Sstar) :=
          Matrix.spectralNorm_mul_le _ _
      _ ≤ Real.sqrt lam1 * (Matrix.spectralNorm E / Real.sqrt lamr) :=
          mul_le_mul hSG hSS (Matrix.spectralNorm_nonneg _) (Real.sqrt_nonneg _)
      _ = (Real.sqrt lam1 / Real.sqrt lamr) * Matrix.spectralNorm E := by ring
      _ = Real.sqrt κ * Matrix.spectralNorm E := by rw [hsqrt_ratio]
      _ ≤ (κ * Real.sqrt κ) * Matrix.spectralNorm E :=
          mul_le_mul_of_nonneg_right hsqrt_κ_le_rpow (Matrix.spectralNorm_nonneg E)
  have hterm3 :
      Matrix.spectralNorm (Sstar * (G * Sstar - Sstar * G)) ≤
        3 * (κ * Real.sqrt κ) * Matrix.spectralNorm E := by
    have hcomm_sqrt := spectralNorm_rotation_sqrt_comm_le hr hUstar hanti_star hpos_star hLstar
      hE_symm hE hL hU hanti hlam_pos hLU hsvdH
    calc Matrix.spectralNorm (Sstar * (G * Sstar - Sstar * G))
        ≤ Matrix.spectralNorm Sstar * Matrix.spectralNorm (G * Sstar - Sstar * G) :=
          Matrix.spectralNorm_mul_le _ _
      _ ≤ Real.sqrt lam1 * (3 * κ * (Matrix.spectralNorm E / Real.sqrt lamr)) :=
          mul_le_mul hSstar_norm hcomm_sqrt (Matrix.spectralNorm_nonneg _) (Real.sqrt_nonneg _)
      _ = 3 * (κ * (Real.sqrt lam1 / Real.sqrt lamr)) * Matrix.spectralNorm E := by ring
      _ = 3 * (κ * Real.sqrt κ) * Matrix.spectralNorm E := by rw [hsqrt_ratio]
  have hMdiff :
      Matrix.spectralNorm (M₁ - M₂) ≤ 7 * κ ^ ((3 : ℝ) / 2) * Matrix.spectralNorm E := by
    rw [Matrix.spectralNorm_sub_rev, hdecomp, rpow_three_div_two_eq hκ_nn]
    calc Matrix.spectralNorm
            (Sstar * (H - G) * S + Sstar * G * (S - Sstar) +
              Sstar * (G * Sstar - Sstar * G))
        ≤ Matrix.spectralNorm (Sstar * (H - G) * S + Sstar * G * (S - Sstar)) +
            Matrix.spectralNorm (Sstar * (G * Sstar - Sstar * G)) :=
          Matrix.spectralNorm_add_le _ _
      _ ≤ Matrix.spectralNorm (Sstar * (H - G) * S) +
            Matrix.spectralNorm (Sstar * G * (S - Sstar)) +
            Matrix.spectralNorm (Sstar * (G * Sstar - Sstar * G)) :=
          add_le_add (Matrix.spectralNorm_add_le _ _) le_rfl
      _ ≤ 3 * (κ * Real.sqrt κ) * Matrix.spectralNorm E +
            (κ * Real.sqrt κ) * Matrix.spectralNorm E +
            3 * (κ * Real.sqrt κ) * Matrix.spectralNorm E :=
          add_le_add (add_le_add hterm1 hterm2) hterm3
      _ = 7 * (κ * Real.sqrt κ) * Matrix.spectralNorm E := by ring
  calc Matrix.spectralNorm (G - R)
      ≤ (2 / lamr) * Matrix.spectralNorm (M₁ - M₂) := hpolar
    _ ≤ (2 / lamr) * (7 * κ ^ ((3 : ℝ) / 2) * Matrix.spectralNorm E) :=
        mul_le_mul_of_nonneg_left hMdiff (by positivity)
    _ = 14 * κ ^ ((3 : ℝ) / 2) * (Matrix.spectralNorm E / lamr) := by ring

/-- Orthogonal factor alignment perturbation bound: under `‖E‖₂ ≤ (1 / 2) * λ_r^*`, if `svdH`
is a compact SVD of `Ustarᵀ * U` (`G = svdH.U * svdH.Vᵀ`) and `svdX` is a compact SVD of
`(Ustar * (Λ^*)^{1/2})ᵀ * (U * Λ^{1/2})` (`R = svdX.U * svdX.Vᵀ`), then
`‖G - R‖₂ ≤ 28 * (λ_1^* / λ_r^*)^{3/2} * (‖E‖₂ / λ_r^*)`. -/
theorem spectralNorm_rotation_sub_le {n r : ℕ} (hr : 1 ≤ r)
    {Lstar L E : Matrix (Fin n) (Fin n) ℝ}
    {Ustar U : Matrix (Fin n) (Fin r) ℝ} {lamstar lam : Fin r → ℝ}
    (hUstar : Ustar.IsOrthonormalCols) (hanti_star : Antitone lamstar)
    (hpos_star : ∀ j, 0 < lamstar j)
    (hLstar : Lstar = Ustar * Matrix.diagonal lamstar * Ustarᵀ)
    (hE_symm : E.IsSymm)
    (hE : Matrix.spectralNorm E ≤ (1 / 2 : ℝ) * lamstar ⟨r - 1, by omega⟩)
    (hL : L = psdRankTrunc r (Lstar + E))
    (hU : U.IsOrthonormalCols) (hanti : Antitone lam) (hlam_pos : ∀ j, 0 < lam j)
    (hLU : L = U * Matrix.diagonal lam * Uᵀ)
    {svdH svdX : Matrix.CompactSVD r r r}
    (hsvdH : svdH.IsCompactSVD (Ustarᵀ * U))
    (hsvdX : svdX.IsCompactSVD
      ((Ustar * Matrix.diagonal (fun j ↦ Real.sqrt (lamstar j)))ᵀ *
        (U * Matrix.diagonal (fun j ↦ Real.sqrt (lam j))))) :
    Matrix.spectralNorm (svdH.U * svdH.Vᵀ - svdX.U * svdX.Vᵀ) ≤
      28 * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩) ^ ((3 : ℝ) / 2) *
        (Matrix.spectralNorm E / lamstar ⟨r - 1, by omega⟩) := by
  have h14 := spectralNorm_rotation_sub_le_fourteen hr hUstar hanti_star hpos_star hLstar
    hE_symm hE hL hU hanti hlam_pos hLU hsvdH hsvdX
  have hκ_nn : 0 ≤ (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩) ^ ((3 : ℝ) / 2) :=
    Real.rpow_nonneg (div_nonneg (hpos_star ⟨0, hr⟩).le (hpos_star ⟨r - 1, by omega⟩).le) _
  have hrat_nn : 0 ≤ Matrix.spectralNorm E / lamstar ⟨r - 1, by omega⟩ :=
    div_nonneg (Matrix.spectralNorm_nonneg E) (hpos_star ⟨r - 1, by omega⟩).le
  refine h14.trans ?_
  nlinarith [mul_nonneg hκ_nn hrat_nn]

/-- Concrete rank-`2` (`3 × 3`, `κ = 4`, `E ≠ 0`) witness demonstrating joint satisfiability of
all hypotheses of `spectralNorm_rotation_sub_le` on non-degenerate matrices with distinct
eigenvalues. -/
theorem rotation_perturbation_rank_two_witness :
    ∃ (Lstar L E : Matrix (Fin 3) (Fin 3) ℝ)
      (Ustar U : Matrix (Fin 3) (Fin 2) ℝ)
      (lamstar lam : Fin 2 → ℝ)
      (svdH svdX : Matrix.CompactSVD 2 2 2),
      Ustar.IsOrthonormalCols ∧ Antitone lamstar ∧ (∀ j, 0 < lamstar j) ∧
      lamstar ⟨0, by decide⟩ / lamstar ⟨1, by decide⟩ = 4 ∧
      Lstar = Ustar * Matrix.diagonal lamstar * Ustarᵀ ∧
      E.IsSymm ∧ E ≠ 0 ∧
      Matrix.spectralNorm E ≤ (1 / 2 : ℝ) * lamstar ⟨1, by decide⟩ ∧
      L = psdRankTrunc 2 (Lstar + E) ∧
      U.IsOrthonormalCols ∧ Antitone lam ∧ (∀ j, 0 < lam j) ∧
      L = U * Matrix.diagonal lam * Uᵀ ∧
      svdH.IsCompactSVD (Ustarᵀ * U) ∧
      svdX.IsCompactSVD
        ((Ustar * Matrix.diagonal (fun j ↦ Real.sqrt (lamstar j)))ᵀ *
          (U * Matrix.diagonal (fun j ↦ Real.sqrt (lam j)))) ∧
      Matrix.spectralNorm (svdH.U * svdH.Vᵀ - svdX.U * svdX.Vᵀ) ≤
        28 * (lamstar ⟨0, by decide⟩ / lamstar ⟨1, by decide⟩) ^ ((3 : ℝ) / 2) *
          (Matrix.spectralNorm E / lamstar ⟨1, by decide⟩) := by
  let Ustar : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  let lamstar : Fin 2 → ℝ := ![4, 1]
  let Lstar : Matrix (Fin 3) (Fin 3) ℝ := Ustar * Matrix.diagonal lamstar * Ustarᵀ
  let E : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(1 / 4 : ℝ), -(1 / 4 : ℝ), 0]
  have hUstar : Ustar.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ustar, Matrix.mul_apply, Fin.sum_univ_three]
  have hanti_star : Antitone lamstar := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [lamstar] at hij ⊢
  have hpos_star : ∀ j, 0 < lamstar j := fun j ↦ by fin_cases j <;> simp [lamstar]
  have hE_symm : E.IsSymm := Matrix.isSymm_diagonal _
  have hE_ne : E ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [E] at h00
  have hE_norm : Matrix.spectralNorm E ≤ (1 / 2 : ℝ) * lamstar ⟨1, by decide⟩ := by
    have h1 : Matrix.spectralNorm E ≤ 1 / 4 := by
      refine spectralNorm_diagonal_le _ (by norm_num) fun j ↦ ?_
      fin_cases j <;> simp
    have h2 : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * lamstar ⟨1, by decide⟩ := by
      simp [lamstar]; norm_num
    exact h1.trans h2
  obtain ⟨U, lam, hU, hanti, hlam_pos, hLU⟩ :=
    exists_decomp_of_psdRankTrunc (by decide : 1 ≤ 2) hUstar hanti_star hpos_star rfl
      hE_symm hE_norm rfl
  obtain ⟨svdH, hsvdH⟩ := exists_isCompactSVD_square (Ustarᵀ * U)
  obtain ⟨svdX, hsvdX⟩ := exists_isCompactSVD_square
    ((Ustar * Matrix.diagonal (fun j ↦ Real.sqrt (lamstar j)))ᵀ *
      (U * Matrix.diagonal (fun j ↦ Real.sqrt (lam j))))
  have hbound := spectralNorm_rotation_sub_le (by decide : 1 ≤ 2) hUstar hanti_star hpos_star
    rfl hE_symm hE_norm rfl hU hanti hlam_pos hLU hsvdH hsvdX
  refine ⟨Lstar, psdRankTrunc 2 (Lstar + E), E, Ustar, U, lamstar, lam, svdH, svdX,
    hUstar, hanti_star, hpos_star, ?_, rfl, hE_symm, hE_ne, hE_norm, rfl,
    hU, hanti, hlam_pos, hLU, hsvdH, hsvdX, hbound⟩
  simp [lamstar]

end RotationAlignment

end Papers.arxiv_2501_02208
