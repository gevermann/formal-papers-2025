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
public import Mathlib.Basic.Real.Basic
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.HadamardProduct
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Subspace and Eigenvalue Perturbation Bounds for RMDS-AAP

Formalizes the matrix perturbation bounds from Section 3.1 of Deng and Wang (2025):

- Spectral and eigen-decomposition guarantees under $\|E\|_2 \le \frac{1}{2}\lambda_r^\star$
  (`topEigVals_add_ge_half_of_pert`, `exists_decomp_of_psdRankTrunc`,
  `lam_eq_topEigVals_and_add_mul`).
- Orthogonal rotation recovery from compact SVD (`orthogonal_rotation_of_isCompactSVD`),
  left-subspace residual bound (`spectralNorm_perp_mul_le`), and polar-factor closeness
  (`spectralNorm_sub_rotation_le_perp_sq`, `spectralNorm_sub_rotation_le`).
- Commutator perturbation bounds (`lem:perturb_gt`, Ding & Chen 2020 Lemma 1):
  `spectralNorm_diag_mul_sub_mul_diag`,
  `spectralNorm_diagonal_mul_sub_mul_diagonal_of_svd`,
  `spectralNorm_diagonal_rotation_comm_le`.
- Entrywise low-rank perturbation bound (`lem:L_infinity`, Ding & Chen 2020 Lemma 19):
  `entryInfNorm_sub_le_of_psdRankTrunc`.

## Source correspondence

- `main.tex` (arXiv:2501.02208v1):
  Section 4.1 (`lem:L_infinity`, `lem:perturb_gt`).
-/

public section

namespace Papers.arxiv_2501_02208

open Matrix

/-! ### Private Norm Helpers -/

section PrivateNormHelpers

open scoped Matrix.Norms.L2Operator in
private lemma spectralNorm_diagonal_le {r : ℕ} (d : Fin r → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hd : ∀ j, |d j| ≤ b) : Matrix.spectralNorm (Matrix.diagonal d) ≤ b := by
  rw [Matrix.spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hb).mpr fun j ↦ by
    simpa only [Real.norm_eq_abs] using hd j

open scoped Matrix.Norms.L2Operator in
private lemma abs_apply_le_spectralNorm_diagonal {r : ℕ} (d : Fin r → ℝ) (j : Fin r) :
    |d j| ≤ Matrix.spectralNorm (Matrix.diagonal d) := by
  rw [Matrix.spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_diagonal]
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm d j

private lemma entryInfNorm_mul_transpose_le {m n r : ℕ}
    (A : Matrix (Fin m) (Fin r) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) :
    entryInfNorm (A * Bᵀ) ≤ A.maxRowEuclideanNorm * B.maxRowEuclideanNorm := by
  have hnonneg : 0 ≤ A.maxRowEuclideanNorm * B.maxRowEuclideanNorm :=
    mul_nonneg A.maxRowEuclideanNorm_nonneg B.maxRowEuclideanNorm_nonneg
  refine (entryInfNorm_le_iff hnonneg).mpr fun i j ↦ ?_
  rw [Matrix.mul_apply]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
    (fun k ↦ A i k) (fun k ↦ B j k)
  have hA := A.sum_norm_sq_row_le_maxRowEuclideanNorm_sq i
  have hB := B.sum_norm_sq_row_le_maxRowEuclideanNorm_sq j
  simp only [Real.norm_eq_abs, sq_abs] at hA hB
  have hsq : (∑ k : Fin r, A i k * Bᵀ k j) ^ 2 ≤
      (A.maxRowEuclideanNorm * B.maxRowEuclideanNorm) ^ 2 := by
    calc (∑ k : Fin r, A i k * Bᵀ k j) ^ 2
        = (∑ k : Fin r, A i k * B j k) ^ 2 := by
          simp only [Matrix.transpose_apply]
      _ ≤ (∑ k : Fin r, A i k ^ 2) * (∑ k : Fin r, B j k ^ 2) := hcs
      _ ≤ A.maxRowEuclideanNorm ^ 2 * B.maxRowEuclideanNorm ^ 2 :=
          mul_le_mul hA hB (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
      _ = (A.maxRowEuclideanNorm * B.maxRowEuclideanNorm) ^ 2 := by ring
  exact (sq_le_sq₀ (abs_nonneg _) hnonneg).mp (by simpa only [sq_abs] using hsq)

private lemma maxRowEuclideanNorm_mul_le {m k p : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin p) ℝ) :
    (A * B).maxRowEuclideanNorm ≤ A.maxRowEuclideanNorm * Matrix.spectralNorm B := by
  have hnonneg : 0 ≤ A.maxRowEuclideanNorm * Matrix.spectralNorm B :=
    mul_nonneg A.maxRowEuclideanNorm_nonneg (Matrix.spectralNorm_nonneg B)
  refine (Matrix.maxRowEuclideanNorm_le_iff _ hnonneg).mpr fun i ↦ ?_
  let v : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (A i)
  have hv_norm : ‖v‖ ≤ A.maxRowEuclideanNorm := by
    rw [PiLp.norm_eq_of_L2]
    exact A.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm i
  have hBt_v : ‖Bᵀ.toEuclideanLin v‖ =
      Real.sqrt (∑ j : Fin p, ‖(A * B) i j‖ ^ 2) := by
    rw [PiLp.norm_eq_of_L2]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ ?_)
    have heq : (Bᵀ.toEuclideanLin v).ofLp j = (A * B) i j := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Matrix.mul_apply, WithLp.ofLp_toLp, v]
      exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    rw [heq]
  rw [← hBt_v]
  calc ‖Bᵀ.toEuclideanLin v‖
      ≤ Matrix.spectralNorm Bᵀ * ‖v‖ := Matrix.norm_toEuclideanLin_le_spectralNorm Bᵀ v
    _ = Matrix.spectralNorm B * ‖v‖ := by rw [Matrix.spectralNorm_transpose]
    _ ≤ Matrix.spectralNorm B * A.maxRowEuclideanNorm :=
        mul_le_mul_of_nonneg_left hv_norm (Matrix.spectralNorm_nonneg B)
    _ = A.maxRowEuclideanNorm * Matrix.spectralNorm B := mul_comm _ _

end PrivateNormHelpers

/-! ### Eigenvalue and Spectral Truncation Guarantees -/

section EigenvaluePerturbation

/-- A matrix factored as `U * diagonal lam * Uᵀ` is symmetric. -/
theorem isSymm_of_eq_mul_diagonal {n r : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {lam : Fin r → ℝ}
    (hL : L = U * Matrix.diagonal lam * Uᵀ) : L.IsSymm := by
  rw [hL]
  ext i j
  simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_comm, mul_left_comm]

/-- Under $\|E\|_2 \le \frac{1}{2}\lambda_r^\star$, every top-`r` eigenvalue of $L^\star + E$
is at least $\frac{1}{2}\lambda_r^\star$. -/
theorem topEigVals_add_ge_half_of_pert {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {Lstar E : Matrix (Fin n) (Fin n) ℝ}
    {Ustar : Matrix (Fin n) (Fin r) ℝ} {lamstar : Fin r → ℝ}
    (hUstar : Ustar.IsOrthonormalCols) (hanti_star : Antitone lamstar)
    (hpos_star : ∀ j, 0 < lamstar j)
    (hLstar : Lstar = Ustar * Matrix.diagonal lamstar * Ustarᵀ)
    (hE_symm : E.IsSymm)
    (hE : Matrix.spectralNorm E ≤ (1 / 2 : ℝ) * lamstar ⟨r - 1, by omega⟩)
    (j : Fin r) :
    (1 / 2 : ℝ) * lamstar ⟨r - 1, by omega⟩ ≤
      topEigVals r hrn ((isSymm_of_eq_mul_diagonal hLstar).add hE_symm) j := by
  have hLstar_symm : Lstar.IsSymm := isSymm_of_eq_mul_diagonal hLstar
  have hZ_symm : (Lstar + E).IsSymm := hLstar_symm.add hE_symm
  have hweyl := abs_topEigVals_sub_le r hrn hZ_symm hLstar_symm j
  rw [show Lstar + E - Lstar = E by abel] at hweyl
  have hstar_eq :=
    topEigVals_of_eq_mul_diagonal hrn hLstar_symm hUstar hanti_star hpos_star hLstar j
  have hlower := (abs_sub_le_iff.mp hweyl).2
  have hmin : lamstar ⟨r - 1, by omega⟩ ≤ lamstar j :=
    hanti_star (show j ≤ ⟨r - 1, by omega⟩ from Nat.le_pred_of_lt j.2)
  linarith

/-- Whenever $\|E\|_2 \le \frac{1}{2}\lambda_r^\star$, the truncated matrix
$L = \mathcal{H}_r^+(L^\star + E)$ admits an orthonormal rank-`r` eigendecomposition with strictly
positive antitone eigenvalues. -/
theorem exists_decomp_of_psdRankTrunc {n r : ℕ} (hr : 1 ≤ r)
    {Lstar L E : Matrix (Fin n) (Fin n) ℝ}
    {Ustar : Matrix (Fin n) (Fin r) ℝ} {lamstar : Fin r → ℝ}
    (hUstar : Ustar.IsOrthonormalCols) (hanti_star : Antitone lamstar)
    (hpos_star : ∀ j, 0 < lamstar j)
    (hLstar : Lstar = Ustar * Matrix.diagonal lamstar * Ustarᵀ)
    (hE_symm : E.IsSymm)
    (hE : Matrix.spectralNorm E ≤ (1 / 2 : ℝ) * lamstar ⟨r - 1, by omega⟩)
    (hL : L = psdRankTrunc r (Lstar + E)) :
    ∃ (U : Matrix (Fin n) (Fin r) ℝ) (lam : Fin r → ℝ),
      U.IsOrthonormalCols ∧ Antitone lam ∧ (∀ j, 0 < lam j) ∧
        L = U * Matrix.diagonal lam * Uᵀ := by
  have hrn : r ≤ n := le_of_isOrthonormalCols hUstar
  have hZ_symm : (Lstar + E).IsSymm := (isSymm_of_eq_mul_diagonal hLstar).add hE_symm
  refine ⟨topEigVecs r hrn hZ_symm, topEigVals r hrn hZ_symm,
    isOrthonormalCols_topEigVecs r hrn hZ_symm, antitone_topEigVals r hrn hZ_symm,
    fun j ↦ ?_, ?_⟩
  · have hhalf := topEigVals_add_ge_half_of_pert hr hrn hUstar hanti_star hpos_star hLstar
      hE_symm hE j
    exact lt_of_lt_of_le (mul_pos (by norm_num) (hpos_star ⟨r - 1, by omega⟩)) hhalf
  · have hnn : ∀ j : Fin r, 0 ≤ topEigVals r hrn hZ_symm j := fun j ↦
      le_trans (mul_nonneg (by norm_num) (hpos_star ⟨r - 1, by omega⟩).le)
        (topEigVals_add_ge_half_of_pert hr hrn hUstar hanti_star hpos_star hLstar hE_symm hE j)
    rw [hL]
    exact psdRankTrunc_eq_topEigVecs_mul r hrn hZ_symm hnn

/-- Wrapper around `topEigenDecomp_of_psdRankTrunc_eq`: under
$\|E\|_2 \le \frac{1}{2}\lambda_r^\star$, any rank-`r` eigendecomposition $L = U\Lambda U^T$ of
$L = \mathcal{H}_r^+(L^\star + E)$ recovers the exact top-`r` eigenvalues of $L^\star + E$,
satisfies $(L^\star + E)U = U\Lambda$, and obeys Weyl bounds
$|\lambda_j - \lambda_j^\star| \le \|E\|_2$, $\lambda_j \ge \frac{1}{2}\lambda_r^\star$,
and $\lambda_j \le \frac{3}{2}\lambda_1^\star$. -/
theorem lam_eq_topEigVals_and_add_mul {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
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
    (∀ j : Fin r, lam j = topEigVals r hrn ((isSymm_of_eq_mul_diagonal hLstar).add hE_symm) j) ∧
    (Lstar + E) * U = U * Matrix.diagonal lam ∧
    (∀ j : Fin r, |lam j - lamstar j| ≤ Matrix.spectralNorm E) ∧
    (∀ j : Fin r, (1 / 2 : ℝ) * lamstar ⟨r - 1, by omega⟩ ≤ lam j) ∧
    (∀ j : Fin r, lam j ≤ (3 / 2 : ℝ) * lamstar ⟨0, hr⟩) := by
  have hLstar_symm : Lstar.IsSymm := isSymm_of_eq_mul_diagonal hLstar
  have hZ_symm : (Lstar + E).IsSymm := hLstar_symm.add hE_symm
  have htop_pos : ∀ j : Fin r, 0 < topEigVals r hrn hZ_symm j := fun j ↦
    lt_of_lt_of_le (mul_pos (by norm_num) (hpos_star ⟨r - 1, by omega⟩))
      (topEigVals_add_ge_half_of_pert hr hrn hUstar hanti_star hpos_star hLstar hE_symm hE j)
  obtain ⟨hlam_eq, hmul⟩ :=
    topEigenDecomp_of_psdRankTrunc_eq hrn hZ_symm htop_pos hL hU hanti hlam_pos hLU
  have hdiff : ∀ j : Fin r, |lam j - lamstar j| ≤ Matrix.spectralNorm E := by
    intro j
    have hweyl := abs_topEigVals_sub_le r hrn hZ_symm hLstar_symm j
    have hstar_eq :=
      topEigVals_of_eq_mul_diagonal hrn hLstar_symm hUstar hanti_star hpos_star hLstar j
    rw [show Lstar + E - Lstar = E by abel, hstar_eq, ← hlam_eq j] at hweyl
    exact hweyl
  refine ⟨hlam_eq, hmul, hdiff, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [hlam_eq j]
    exact topEigVals_add_ge_half_of_pert hr hrn hUstar hanti_star hpos_star hLstar hE_symm hE j
  · have hle1 := (abs_sub_le_iff.mp (hdiff j)).1
    have hmax1 : lamstar j ≤ lamstar ⟨0, hr⟩ :=
      hanti_star (show (⟨0, hr⟩ : Fin r) ≤ j from Nat.zero_le _)
    have hmin_le : lamstar ⟨r - 1, by omega⟩ ≤ lamstar ⟨0, hr⟩ :=
      hanti_star (show (⟨0, hr⟩ : Fin r) ≤ ⟨r - 1, by omega⟩ from Nat.zero_le _)
    linarith

end EigenvaluePerturbation

/-! ### Orthogonal Rotation and Subspace Residual Bounds -/

section SubspaceResiduals

/-- For a square `r × r` compact SVD `svd`, the polar factor `G = svd.U * svd.Vᵀ` is
orthogonal (`Gᵀ * G = 1 ∧ G * Gᵀ = 1`). -/
theorem orthogonal_rotation_of_isCompactSVD {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    {svd : Matrix.CompactSVD r r r} (hsvd : svd.IsCompactSVD A) :
    (svd.U * svd.Vᵀ)ᵀ * (svd.U * svd.Vᵀ) = 1 ∧
      (svd.U * svd.Vᵀ) * (svd.U * svd.Vᵀ)ᵀ = 1 := by
  have hUtU : svd.Uᵀ * svd.U = 1 := Matrix.isOrthonormalCols_iff.mp hsvd.1
  have hVtV : svd.Vᵀ * svd.V = 1 := Matrix.isOrthonormalCols_iff.mp hsvd.2.1
  have hVVt : svd.V * svd.Vᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp
      ((Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mpr hVtV)
  have hUUt : svd.U * svd.Uᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp
      ((Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mpr hUtU)
  refine ⟨?_, ?_⟩
  · calc (svd.U * svd.Vᵀ)ᵀ * (svd.U * svd.Vᵀ)
        = svd.V * (svd.Uᵀ * svd.U) * svd.Vᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = svd.V * svd.Vᵀ := by rw [hUtU, Matrix.mul_one]
      _ = 1 := hVVt
  · calc (svd.U * svd.Vᵀ) * (svd.U * svd.Vᵀ)ᵀ
        = svd.U * (svd.Vᵀ * svd.V) * svd.Uᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = svd.U * svd.Uᵀ := by rw [hVtV, Matrix.mul_one]
      _ = 1 := hUUt

/-- Unconditional norm bound $\|(I - U^\star (U^\star)^T) U\|_2 \le 1$. -/
theorem spectralNorm_perp_mul_le_one {n r : ℕ}
    {Ustar U : Matrix (Fin n) (Fin r) ℝ}
    (hUstar : Ustar.IsOrthonormalCols) (hU : U.IsOrthonormalCols) :
    Matrix.spectralNorm ((1 - Ustar * Ustarᵀ) * U) ≤ 1 := by
  refine (Matrix.spectralNorm_mul_le _ _).trans ?_
  calc Matrix.spectralNorm (1 - Ustar * Ustarᵀ) * Matrix.spectralNorm U
      ≤ 1 * 1 := mul_le_mul hUstar.spectralNorm_one_sub_mul_transpose_self_le_one
          hU.spectralNorm_le_one (Matrix.spectralNorm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Subspace residual bound $\|(I - U^\star (U^\star)^T) U\|_2 \le
\frac{\|E\|_2}{\lambda_r^\star - \|E\|_2}$. -/
theorem spectralNorm_perp_mul_le {n r : ℕ} (hr : 1 ≤ r)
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
    Matrix.spectralNorm ((1 - Ustar * Ustarᵀ) * U) ≤
      Matrix.spectralNorm E / (lamstar ⟨r - 1, by omega⟩ - Matrix.spectralNorm E) := by
  have hrn : r ≤ n := le_of_isOrthonormalCols hUstar
  obtain ⟨_, hadd_mul, hdiff, _, _⟩ := lam_eq_topEigVals_and_add_mul hr hrn hUstar hanti_star
    hpos_star hLstar hE_symm hE hL hU hanti hlam_pos hLU
  obtain ⟨Ustar_perp, hUp, horth, hsum⟩ := Matrix.exists_isOrthonormalCols_compl hUstar
  have horth_t : Ustar_perpᵀ * Ustar = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose horth
  have hUp_Lstar : Ustar_perpᵀ * Lstar = 0 := by
    rw [hLstar, ← Matrix.mul_assoc, ← Matrix.mul_assoc, horth_t, Matrix.zero_mul,
      Matrix.zero_mul]
  have hmul_lam : (Ustar_perpᵀ * U) * Matrix.diagonal lam = Ustar_perpᵀ * E * U := by
    have hmul := congrArg (Ustar_perpᵀ * ·) hadd_mul
    rw [← Matrix.mul_assoc, Matrix.mul_add, hUp_Lstar, zero_add] at hmul
    simpa only [Matrix.mul_assoc] using hmul.symm
  have hUp_U_eq :
      Ustar_perpᵀ * U =
        Ustar_perpᵀ * E * U * Matrix.diagonal (fun j ↦ (lam j)⁻¹) := by
    have hinv_diag :
        Matrix.diagonal lam * Matrix.diagonal (fun j ↦ (lam j)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      simp [Matrix.diagonal_apply, Matrix.one_apply, (hlam_pos i).ne']
    calc Ustar_perpᵀ * U
        = (Ustar_perpᵀ * U) * (Matrix.diagonal lam * Matrix.diagonal (fun j ↦ (lam j)⁻¹)) := by
          rw [hinv_diag, Matrix.mul_one]
      _ = ((Ustar_perpᵀ * U) * Matrix.diagonal lam) * Matrix.diagonal (fun j ↦ (lam j)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = Ustar_perpᵀ * E * U * Matrix.diagonal (fun j ↦ (lam j)⁻¹) := by rw [hmul_lam]
  have hgap_pos : 0 < lamstar ⟨r - 1, by omega⟩ - Matrix.spectralNorm E := by
    linarith [hpos_star ⟨r - 1, by omega⟩]
  have hdiag_inv :
      Matrix.spectralNorm (Matrix.diagonal (fun j ↦ (lam j)⁻¹)) ≤
        (lamstar ⟨r - 1, by omega⟩ - Matrix.spectralNorm E)⁻¹ := by
    refine spectralNorm_diagonal_le _ (inv_nonneg.mpr hgap_pos.le) fun j ↦ ?_
    have hlow : lamstar ⟨r - 1, by omega⟩ - Matrix.spectralNorm E ≤ lam j := by
      have hmin : lamstar ⟨r - 1, by omega⟩ ≤ lamstar j :=
        hanti_star (show j ≤ ⟨r - 1, by omega⟩ from Nat.le_pred_of_lt j.2)
      have hweyl := (abs_sub_le_iff.mp (hdiff j)).2
      linarith
    rw [abs_of_pos (inv_pos.mpr (hlam_pos j))]
    exact inv_anti₀ hgap_pos hlow
  have hproj_eq : (1 - Ustar * Ustarᵀ) * U = Ustar_perp * (Ustar_perpᵀ * U) := by
    rw [← eq_sub_of_add_eq' hsum, Matrix.mul_assoc]
  rw [hproj_eq, hUp.spectralNorm_mul_left, hUp_U_eq]
  refine (Matrix.spectralNorm_mul_le _ _).trans ?_
  calc Matrix.spectralNorm (Ustar_perpᵀ * E * U) *
          Matrix.spectralNorm (Matrix.diagonal fun j ↦ (lam j)⁻¹)
      ≤ Matrix.spectralNorm E * (lamstar ⟨r - 1, by omega⟩ - Matrix.spectralNorm E)⁻¹ :=
        mul_le_mul (Matrix.spectralNorm_transpose_mul_mul_le hUp hU E) hdiag_inv
          (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg E)
    _ = Matrix.spectralNorm E / (lamstar ⟨r - 1, by omega⟩ - Matrix.spectralNorm E) :=
        (div_eq_mul_inv _ _).symm

/-- Unconditional polar-factor closeness bound:
`‖Ustarᵀ * U - svd.U * svd.Vᵀ‖_2 ≤ ‖(1 - Ustar * Ustarᵀ) * U‖_2 ^ 2`. -/
theorem spectralNorm_sub_rotation_le_perp_sq {n r : ℕ}
    {Ustar U : Matrix (Fin n) (Fin r) ℝ}
    (hUstar : Ustar.IsOrthonormalCols) (hU : U.IsOrthonormalCols)
    {svd : Matrix.CompactSVD r r r} (hsvd : svd.IsCompactSVD (Ustarᵀ * U)) :
    Matrix.spectralNorm (Ustarᵀ * U - svd.U * svd.Vᵀ) ≤
      Matrix.spectralNorm ((1 - Ustar * Ustarᵀ) * U) ^ 2 := by
  have hUtU_sv : svd.U.IsOrthonormalCols := hsvd.1
  have hVtV_sv : svd.V.IsOrthonormalCols := hsvd.2.1
  have hs_nn : ∀ j, 0 ≤ svd.s j := hsvd.2.2.1
  have hH_eq : Ustarᵀ * U = svd.U * Matrix.diagonal svd.s * svd.Vᵀ := by
    simpa only [Matrix.CompactSVD.eval_def] using hsvd.2.2.2
  have hVVt : svd.V * svd.Vᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp
      ((Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mpr
        (Matrix.isOrthonormalCols_iff.mp hVtV_sv))
  have hH_norm : Matrix.spectralNorm (Ustarᵀ * U) ≤ 1 := by
    refine (Matrix.spectralNorm_mul_le _ _).trans ?_
    rw [Matrix.spectralNorm_transpose]
    calc Matrix.spectralNorm Ustar * Matrix.spectralNorm U
        ≤ 1 * 1 := mul_le_mul hUstar.spectralNorm_le_one hU.spectralNorm_le_one
            (Matrix.spectralNorm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hs_le_one : ∀ j, svd.s j ≤ 1 := fun j ↦ by
    have hdiag_norm : Matrix.spectralNorm (Matrix.diagonal svd.s) =
        Matrix.spectralNorm (Ustarᵀ * U) := by
      rw [hH_eq, Matrix.mul_assoc, hUtU_sv.spectralNorm_mul_left,
        hVtV_sv.spectralNorm_mul_transpose_right]
    have hle := (abs_apply_le_spectralNorm_diagonal svd.s j).trans (hdiag_norm ▸ hH_norm)
    rwa [abs_of_nonneg (hs_nn j)] at hle
  have hgram_sub :
      1 - (Ustarᵀ * U)ᵀ * (Ustarᵀ * U) =
        ((1 - Ustar * Ustarᵀ) * U)ᵀ * ((1 - Ustar * Ustarᵀ) * U) := by
    have hUUstar : Ustarᵀ * Ustar = 1 := Matrix.isOrthonormalCols_iff.mp hUstar
    have hUU : Uᵀ * U = 1 := Matrix.isOrthonormalCols_iff.mp hU
    have hidem : (1 - Ustar * Ustarᵀ) * (1 - Ustar * Ustarᵀ) = 1 - Ustar * Ustarᵀ := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_assoc, ← Matrix.mul_assoc Ustarᵀ Ustar, hUUstar]
      abel
    have hsym : (1 - Ustar * Ustarᵀ)ᵀ = 1 - Ustar * Ustarᵀ := by
      simp [Matrix.transpose_sub, Matrix.transpose_mul]
    calc 1 - (Ustarᵀ * U)ᵀ * (Ustarᵀ * U)
        = Uᵀ * U - Uᵀ * (Ustar * Ustarᵀ) * U := by
          rw [hUU, Matrix.transpose_mul, Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
      _ = Uᵀ * (1 - Ustar * Ustarᵀ) * U := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
      _ = Uᵀ * ((1 - Ustar * Ustarᵀ)ᵀ * (1 - Ustar * Ustarᵀ)) * U := by
          rw [hsym, hidem]
      _ = ((1 - Ustar * Ustarᵀ) * U)ᵀ * ((1 - Ustar * Ustarᵀ) * U) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hgram_svd :
      1 - (Ustarᵀ * U)ᵀ * (Ustarᵀ * U) =
        svd.V * Matrix.diagonal (fun j ↦ 1 - svd.s j ^ 2) * svd.Vᵀ := by
    have hUtU : svd.Uᵀ * svd.U = 1 := Matrix.isOrthonormalCols_iff.mp hUtU_sv
    have hHtH :
        (Ustarᵀ * U)ᵀ * (Ustarᵀ * U) =
          svd.V * Matrix.diagonal (fun j ↦ svd.s j ^ 2) * svd.Vᵀ := by
      calc (Ustarᵀ * U)ᵀ * (Ustarᵀ * U)
          = (svd.U * Matrix.diagonal svd.s * svd.Vᵀ)ᵀ *
              (svd.U * Matrix.diagonal svd.s * svd.Vᵀ) := by rw [hH_eq]
        _ = svd.V * Matrix.diagonal svd.s * (svd.Uᵀ * svd.U) *
              Matrix.diagonal svd.s * svd.Vᵀ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.diagonal_transpose, Matrix.mul_assoc]
        _ = svd.V * (Matrix.diagonal svd.s * Matrix.diagonal svd.s) * svd.Vᵀ := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = svd.V * Matrix.diagonal (fun j ↦ svd.s j ^ 2) * svd.Vᵀ := by
            rw [Matrix.diagonal_mul_diagonal,
              show (fun j ↦ svd.s j * svd.s j) = (fun j ↦ svd.s j ^ 2) from
                funext fun j ↦ (sq (svd.s j)).symm]
    have h1_svd : (1 : Matrix (Fin r) (Fin r) ℝ) =
        svd.V * (1 : Matrix (Fin r) (Fin r) ℝ) * svd.Vᵀ := by
      rw [Matrix.mul_one, hVVt]
    calc 1 - (Ustarᵀ * U)ᵀ * (Ustarᵀ * U)
        = svd.V * 1 * svd.Vᵀ - svd.V * Matrix.diagonal (fun j ↦ svd.s j ^ 2) * svd.Vᵀ := by
          conv_lhs => rw [h1_svd, hHtH]
      _ = svd.V * (1 - Matrix.diagonal (fun j ↦ svd.s j ^ 2)) * svd.Vᵀ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = svd.V * Matrix.diagonal (fun j ↦ 1 - svd.s j ^ 2) * svd.Vᵀ := by
          congr 2; ext i j
          by_cases hij : i = j <;> simp [hij]
  have hdiag_sq_norm :
      Matrix.spectralNorm (Matrix.diagonal fun j ↦ 1 - svd.s j ^ 2) =
        Matrix.spectralNorm ((1 - Ustar * Ustarᵀ) * U) ^ 2 := by
    have h1 : Matrix.spectralNorm (1 - (Ustarᵀ * U)ᵀ * (Ustarᵀ * U)) =
        Matrix.spectralNorm (Matrix.diagonal fun j ↦ 1 - svd.s j ^ 2) := by
      rw [hgram_svd, Matrix.mul_assoc, hVtV_sv.spectralNorm_mul_left,
        hVtV_sv.spectralNorm_mul_transpose_right]
    have h2 : Matrix.spectralNorm (1 - (Ustarᵀ * U)ᵀ * (Ustarᵀ * U)) =
        Matrix.spectralNorm ((1 - Ustar * Ustarᵀ) * U) ^ 2 := by
      rw [hgram_sub, Matrix.spectralNorm_transpose_mul_self]
    exact h1.symm.trans h2
  have hdiff_eq :
      Ustarᵀ * U - svd.U * svd.Vᵀ =
        svd.U * Matrix.diagonal (fun j ↦ svd.s j - 1) * svd.Vᵀ := by
    calc Ustarᵀ * U - svd.U * svd.Vᵀ
        = svd.U * Matrix.diagonal svd.s * svd.Vᵀ - svd.U * 1 * svd.Vᵀ := by
          rw [hH_eq, Matrix.mul_one]
      _ = svd.U * (Matrix.diagonal svd.s - 1) * svd.Vᵀ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = svd.U * Matrix.diagonal (fun j ↦ svd.s j - 1) * svd.Vᵀ := by
          congr 2; ext i j
          by_cases hij : i = j <;> simp [hij]
  rw [hdiff_eq, Matrix.mul_assoc, hUtU_sv.spectralNorm_mul_left,
    hVtV_sv.spectralNorm_mul_transpose_right]
  refine spectralNorm_diagonal_le _ (sq_nonneg _) fun j ↦ ?_
  have hsj_nn : 0 ≤ svd.s j := hs_nn j
  have hsj_le : svd.s j ≤ 1 := hs_le_one j
  have h1_sub : 1 - svd.s j ≤ 1 - svd.s j ^ 2 := by nlinarith
  have hsq_le : 1 - svd.s j ^ 2 ≤ Matrix.spectralNorm ((1 - Ustar * Ustarᵀ) * U) ^ 2 := by
    have hsq_nn : 0 ≤ 1 - svd.s j ^ 2 := by nlinarith
    have hle := abs_apply_le_spectralNorm_diagonal (fun k ↦ 1 - svd.s k ^ 2) j
    rw [abs_of_nonneg hsq_nn, hdiag_sq_norm] at hle
    exact hle
  rw [abs_of_nonpos (sub_nonpos.mpr hsj_le), neg_sub]
  exact h1_sub.trans hsq_le

/-- Polar-factor closeness bound:
`‖(Ustar)ᵀ U - G‖_2 ≤ ‖E‖_2 / (λ_r* - ‖E‖_2)`. -/
theorem spectralNorm_sub_rotation_le {n r : ℕ} (hr : 1 ≤ r)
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
    {svd : Matrix.CompactSVD r r r} (hsvd : svd.IsCompactSVD (Ustarᵀ * U)) :
    Matrix.spectralNorm (Ustarᵀ * U - svd.U * svd.Vᵀ) ≤
      Matrix.spectralNorm E / (lamstar ⟨r - 1, by omega⟩ - Matrix.spectralNorm E) := by
  have hperp := spectralNorm_perp_mul_le hr hUstar hanti_star hpos_star hLstar hE_symm hE hL
    hU hanti hlam_pos hLU
  have hgap_pos : 0 < lamstar ⟨r - 1, by omega⟩ - Matrix.spectralNorm E := by
    linarith [hpos_star ⟨r - 1, by omega⟩]
  have hratio_le_one :
      Matrix.spectralNorm E / (lamstar ⟨r - 1, by omega⟩ - Matrix.spectralNorm E) ≤ 1 := by
    rw [div_le_one hgap_pos]
    linarith
  have hratio_nn :
      0 ≤ Matrix.spectralNorm E / (lamstar ⟨r - 1, by omega⟩ - Matrix.spectralNorm E) :=
    div_nonneg (Matrix.spectralNorm_nonneg E) hgap_pos.le
  calc Matrix.spectralNorm (Ustarᵀ * U - svd.U * svd.Vᵀ)
      ≤ Matrix.spectralNorm ((1 - Ustar * Ustarᵀ) * U) ^ 2 :=
        spectralNorm_sub_rotation_le_perp_sq hUstar hU hsvd
    _ ≤ (Matrix.spectralNorm E / (lamstar ⟨r - 1, by omega⟩ - Matrix.spectralNorm E)) ^ 2 :=
        pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hperp 2
    _ ≤ Matrix.spectralNorm E / (lamstar ⟨r - 1, by omega⟩ - Matrix.spectralNorm E) := by
        nlinarith

end SubspaceResiduals

/-! ### Commutator Perturbation Bounds (`lem:perturb_gt`, Ding & Chen 2020 Lemma 1) -/

section CommutatorBounds

/-- Commutator bound with the overlap $H = (U^\star)^T U$:
$\|\Lambda^\star H - H \Lambda^\star\|_2 \le 2\|E\|_2$. -/
theorem spectralNorm_diag_mul_sub_mul_diag {n r : ℕ} (hr : 1 ≤ r)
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
        (Matrix.diagonal lamstar * (Ustarᵀ * U) - (Ustarᵀ * U) * Matrix.diagonal lamstar) ≤
      2 * Matrix.spectralNorm E := by
  have hrn : r ≤ n := le_of_isOrthonormalCols hUstar
  obtain ⟨_, hadd_mul, hdiff, _, _⟩ := lam_eq_topEigVals_and_add_mul hr hrn hUstar hanti_star
    hpos_star hLstar hE_symm hE hL hU hanti hlam_pos hLU
  have hUUstar : Ustarᵀ * Ustar = 1 := Matrix.isOrthonormalCols_iff.mp hUstar
  have hcomm_eq :
      Matrix.diagonal lamstar * (Ustarᵀ * U) - (Ustarᵀ * U) * Matrix.diagonal lam =
        -(Ustarᵀ * E * U) := by
    have hmul := congrArg (Ustarᵀ * ·) hadd_mul
    have hLstar_mul : Ustarᵀ * (Lstar * U) = Matrix.diagonal lamstar * (Ustarᵀ * U) := by
      calc Ustarᵀ * (Lstar * U)
          = (Ustarᵀ * Ustar) * Matrix.diagonal lamstar * (Ustarᵀ * U) := by
            rw [hLstar]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal lamstar * (Ustarᵀ * U) := by rw [hUUstar, Matrix.one_mul]
    rw [Matrix.add_mul, Matrix.mul_add, hLstar_mul] at hmul
    have hmul' :
        Matrix.diagonal lamstar * (Ustarᵀ * U) + Ustarᵀ * E * U =
          (Ustarᵀ * U) * Matrix.diagonal lam := by
      simpa only [Matrix.mul_assoc] using hmul
    rw [← hmul']
    abel
  have hterm1 :
      Matrix.spectralNorm
          (Matrix.diagonal lamstar * (Ustarᵀ * U) - (Ustarᵀ * U) * Matrix.diagonal lam) ≤
        Matrix.spectralNorm E := by
    rw [hcomm_eq, Matrix.spectralNorm_neg]
    exact Matrix.spectralNorm_transpose_mul_mul_le hUstar hU E
  have hterm2 :
      Matrix.spectralNorm ((Ustarᵀ * U) * (Matrix.diagonal lam - Matrix.diagonal lamstar)) ≤
        Matrix.spectralNorm E := by
    have hdiag_diff :
        Matrix.diagonal lam - Matrix.diagonal lamstar =
          Matrix.diagonal (fun j ↦ lam j - lamstar j) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have hH_norm : Matrix.spectralNorm (Ustarᵀ * U) ≤ 1 := by
      refine (Matrix.spectralNorm_mul_le _ _).trans ?_
      rw [Matrix.spectralNorm_transpose]
      calc Matrix.spectralNorm Ustar * Matrix.spectralNorm U
          ≤ 1 * 1 := mul_le_mul hUstar.spectralNorm_le_one hU.spectralNorm_le_one
              (Matrix.spectralNorm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hdiag_norm :
        Matrix.spectralNorm (Matrix.diagonal lam - Matrix.diagonal lamstar) ≤
          Matrix.spectralNorm E := by
      rw [hdiag_diff]
      exact spectralNorm_diagonal_le _ (Matrix.spectralNorm_nonneg E) hdiff
    calc Matrix.spectralNorm ((Ustarᵀ * U) * (Matrix.diagonal lam - Matrix.diagonal lamstar))
        ≤ Matrix.spectralNorm (Ustarᵀ * U) *
            Matrix.spectralNorm (Matrix.diagonal lam - Matrix.diagonal lamstar) :=
          Matrix.spectralNorm_mul_le _ _
      _ ≤ 1 * Matrix.spectralNorm E :=
          mul_le_mul hH_norm hdiag_norm (Matrix.spectralNorm_nonneg _) zero_le_one
      _ = Matrix.spectralNorm E := one_mul _
  have hsplit :
      Matrix.diagonal lamstar * (Ustarᵀ * U) - (Ustarᵀ * U) * Matrix.diagonal lamstar =
        (Matrix.diagonal lamstar * (Ustarᵀ * U) - (Ustarᵀ * U) * Matrix.diagonal lam) +
          (Ustarᵀ * U) * (Matrix.diagonal lam - Matrix.diagonal lamstar) := by
    rw [Matrix.mul_sub]
    abel
  rw [hsplit]
  exact (Matrix.spectralNorm_add_le _ _).trans (by linarith)

/-- Mixed eigenvalue-subspace commutator bound for rank-`r` PSD truncation:
$\|\Lambda^\star H - G \Lambda^\star\|_2 \le
\left(2 + \frac{\lambda_1^\star}{\lambda_r^\star - \|E\|_2}\right)\|E\|_2$. -/
theorem spectralNorm_diagonal_mul_sub_mul_diagonal_of_svd {n r : ℕ} (hr : 1 ≤ r)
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
    {svd : Matrix.CompactSVD r r r} (hsvd : svd.IsCompactSVD (Ustarᵀ * U)) :
    Matrix.spectralNorm
        (Matrix.diagonal lamstar * (Ustarᵀ * U) - (svd.U * svd.Vᵀ) * Matrix.diagonal lamstar) ≤
      (2 + lamstar ⟨0, hr⟩ / (lamstar ⟨r - 1, by omega⟩ - Matrix.spectralNorm E)) *
        Matrix.spectralNorm E := by
  have hcomm := spectralNorm_diag_mul_sub_mul_diag hr hUstar hanti_star hpos_star hLstar
    hE_symm hE hL hU hanti hlam_pos hLU
  have hrot := spectralNorm_sub_rotation_le hr hUstar hanti_star hpos_star hLstar hE_symm hE
    hL hU hanti hlam_pos hLU hsvd
  have hdiag_norm : Matrix.spectralNorm (Matrix.diagonal lamstar) ≤ lamstar ⟨0, hr⟩ := by
    refine spectralNorm_diagonal_le _ (hpos_star ⟨0, hr⟩).le fun j ↦ ?_
    rw [abs_of_pos (hpos_star j)]
    exact hanti_star (show (⟨0, hr⟩ : Fin r) ≤ j from Nat.zero_le _)
  have hsplit :
      Matrix.diagonal lamstar * (Ustarᵀ * U) - (svd.U * svd.Vᵀ) * Matrix.diagonal lamstar =
        (Matrix.diagonal lamstar * (Ustarᵀ * U) - (Ustarᵀ * U) * Matrix.diagonal lamstar) +
          (Ustarᵀ * U - svd.U * svd.Vᵀ) * Matrix.diagonal lamstar := by
    rw [Matrix.sub_mul]
    abel
  have hterm2 :
      Matrix.spectralNorm ((Ustarᵀ * U - svd.U * svd.Vᵀ) * Matrix.diagonal lamstar) ≤
        (lamstar ⟨0, hr⟩ / (lamstar ⟨r - 1, by omega⟩ - Matrix.spectralNorm E)) *
          Matrix.spectralNorm E := by
    calc Matrix.spectralNorm ((Ustarᵀ * U - svd.U * svd.Vᵀ) * Matrix.diagonal lamstar)
        ≤ Matrix.spectralNorm (Ustarᵀ * U - svd.U * svd.Vᵀ) *
            Matrix.spectralNorm (Matrix.diagonal lamstar) := Matrix.spectralNorm_mul_le _ _
      _ ≤ (Matrix.spectralNorm E / (lamstar ⟨r - 1, by omega⟩ - Matrix.spectralNorm E)) *
            lamstar ⟨0, hr⟩ :=
          mul_le_mul hrot hdiag_norm (Matrix.spectralNorm_nonneg _)
            (div_nonneg (Matrix.spectralNorm_nonneg E)
              (by linarith [hpos_star ⟨r - 1, by omega⟩]))
      _ = (lamstar ⟨0, hr⟩ / (lamstar ⟨r - 1, by omega⟩ - Matrix.spectralNorm E)) *
            Matrix.spectralNorm E := by ring
  rw [hsplit]
  calc Matrix.spectralNorm
          ((Matrix.diagonal lamstar * (Ustarᵀ * U) - (Ustarᵀ * U) * Matrix.diagonal lamstar) +
            (Ustarᵀ * U - svd.U * svd.Vᵀ) * Matrix.diagonal lamstar)
      ≤ Matrix.spectralNorm
            (Matrix.diagonal lamstar * (Ustarᵀ * U) - (Ustarᵀ * U) * Matrix.diagonal lamstar) +
          Matrix.spectralNorm ((Ustarᵀ * U - svd.U * svd.Vᵀ) * Matrix.diagonal lamstar) :=
        Matrix.spectralNorm_add_le _ _
    _ ≤ 2 * Matrix.spectralNorm E +
          (lamstar ⟨0, hr⟩ / (lamstar ⟨r - 1, by omega⟩ - Matrix.spectralNorm E)) *
            Matrix.spectralNorm E := add_le_add hcomm hterm2
    _ = (2 + lamstar ⟨0, hr⟩ / (lamstar ⟨r - 1, by omega⟩ - Matrix.spectralNorm E)) *
          Matrix.spectralNorm E := by ring

/-- Eigenvalue commutator bound with the polar alignment factor $G$ for rank-`r` PSD truncation:
$\|\Lambda^\star G - G \Lambda^\star\|_2 \le
\left(2 + \frac{2\lambda_1^\star}{\lambda_r^\star - \|E\|_2}\right)\|E\|_2$. -/
theorem spectralNorm_diagonal_rotation_comm_le {n r : ℕ} (hr : 1 ≤ r)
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
    {svd : Matrix.CompactSVD r r r} (hsvd : svd.IsCompactSVD (Ustarᵀ * U)) :
    Matrix.spectralNorm
        (Matrix.diagonal lamstar * (svd.U * svd.Vᵀ) -
          (svd.U * svd.Vᵀ) * Matrix.diagonal lamstar) ≤
      (2 + 2 * lamstar ⟨0, hr⟩ / (lamstar ⟨r - 1, by omega⟩ - Matrix.spectralNorm E)) *
        Matrix.spectralNorm E := by
  have hpart2 := spectralNorm_diagonal_mul_sub_mul_diagonal_of_svd hr hUstar hanti_star hpos_star
    hLstar hE_symm hE hL hU hanti hlam_pos hLU hsvd
  have hrot := spectralNorm_sub_rotation_le hr hUstar hanti_star hpos_star hLstar hE_symm hE
    hL hU hanti hlam_pos hLU hsvd
  have hdiag_norm : Matrix.spectralNorm (Matrix.diagonal lamstar) ≤ lamstar ⟨0, hr⟩ := by
    refine spectralNorm_diagonal_le _ (hpos_star ⟨0, hr⟩).le fun j ↦ ?_
    rw [abs_of_pos (hpos_star j)]
    exact hanti_star (show (⟨0, hr⟩ : Fin r) ≤ j from Nat.zero_le _)
  have hsplit :
      Matrix.diagonal lamstar * (svd.U * svd.Vᵀ) - (svd.U * svd.Vᵀ) * Matrix.diagonal lamstar =
        Matrix.diagonal lamstar * (svd.U * svd.Vᵀ - Ustarᵀ * U) +
          (Matrix.diagonal lamstar * (Ustarᵀ * U) -
            (svd.U * svd.Vᵀ) * Matrix.diagonal lamstar) := by
    rw [Matrix.mul_sub]
    abel
  have hterm1 :
      Matrix.spectralNorm (Matrix.diagonal lamstar * (svd.U * svd.Vᵀ - Ustarᵀ * U)) ≤
        (lamstar ⟨0, hr⟩ / (lamstar ⟨r - 1, by omega⟩ - Matrix.spectralNorm E)) *
          Matrix.spectralNorm E := by
    calc Matrix.spectralNorm (Matrix.diagonal lamstar * (svd.U * svd.Vᵀ - Ustarᵀ * U))
        ≤ Matrix.spectralNorm (Matrix.diagonal lamstar) *
            Matrix.spectralNorm (svd.U * svd.Vᵀ - Ustarᵀ * U) := Matrix.spectralNorm_mul_le _ _
      _ = Matrix.spectralNorm (Matrix.diagonal lamstar) *
            Matrix.spectralNorm (Ustarᵀ * U - svd.U * svd.Vᵀ) := by
          rw [Matrix.spectralNorm_sub_rev]
      _ ≤ lamstar ⟨0, hr⟩ *
            (Matrix.spectralNorm E / (lamstar ⟨r - 1, by omega⟩ - Matrix.spectralNorm E)) :=
          mul_le_mul hdiag_norm hrot (Matrix.spectralNorm_nonneg _) (hpos_star ⟨0, hr⟩).le
      _ = (lamstar ⟨0, hr⟩ / (lamstar ⟨r - 1, by omega⟩ - Matrix.spectralNorm E)) *
            Matrix.spectralNorm E := by ring
  rw [hsplit]
  calc Matrix.spectralNorm
          (Matrix.diagonal lamstar * (svd.U * svd.Vᵀ - Ustarᵀ * U) +
            (Matrix.diagonal lamstar * (Ustarᵀ * U) -
              (svd.U * svd.Vᵀ) * Matrix.diagonal lamstar))
      ≤ Matrix.spectralNorm (Matrix.diagonal lamstar * (svd.U * svd.Vᵀ - Ustarᵀ * U)) +
          Matrix.spectralNorm
            (Matrix.diagonal lamstar * (Ustarᵀ * U) -
              (svd.U * svd.Vᵀ) * Matrix.diagonal lamstar) :=
        Matrix.spectralNorm_add_le _ _
    _ ≤ (lamstar ⟨0, hr⟩ / (lamstar ⟨r - 1, by omega⟩ - Matrix.spectralNorm E)) *
            Matrix.spectralNorm E +
          (2 + lamstar ⟨0, hr⟩ / (lamstar ⟨r - 1, by omega⟩ - Matrix.spectralNorm E)) *
            Matrix.spectralNorm E := add_le_add hterm1 hpart2
    _ = (2 + 2 * lamstar ⟨0, hr⟩ / (lamstar ⟨r - 1, by omega⟩ - Matrix.spectralNorm E)) *
          Matrix.spectralNorm E := by ring

end CommutatorBounds

/-! ### Entrywise Low-Rank Perturbation Bound (`lem:L_infinity`, Ding & Chen 2020 Lemma 19) -/

section LInfinityBound

/-- Entrywise perturbation bound for rank-`r` PSD truncation: under
$\|E\|_2 \le \frac{1}{2}\lambda_r^\star$ and $\kappa = \lambda_1^\star / \lambda_r^\star$,
$$\|L - L^\star\|_\infty \le \|\Delta\|_{2,\infty}(\|U\|_{2,\infty} + \|U^\star\|_{2,\infty})
\|\Lambda\|_2 + (3 + 4\kappa)\|U^\star\|_{2,\infty}^2\|E\|_2.$$ -/
theorem entryInfNorm_sub_le_of_psdRankTrunc {n r : ℕ} (hr : 1 ≤ r)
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
    {svd : Matrix.CompactSVD r r r} (hsvd : svd.IsCompactSVD (Ustarᵀ * U)) :
    entryInfNorm (L - Lstar) ≤
      (U - Ustar * (svd.U * svd.Vᵀ)).maxRowEuclideanNorm *
          (U.maxRowEuclideanNorm + Ustar.maxRowEuclideanNorm) *
          Matrix.spectralNorm (Matrix.diagonal lam) +
        (3 + 4 * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩)) *
          Ustar.maxRowEuclideanNorm ^ 2 * Matrix.spectralNorm E := by
  have hrn : r ≤ n := le_of_isOrthonormalCols hUstar
  obtain ⟨_, _, hdiff, _, _⟩ := lam_eq_topEigVals_and_add_mul hr hrn hUstar hanti_star hpos_star
    hLstar hE_symm hE hL hU hanti hlam_pos hLU
  obtain ⟨hGtG, hGGt⟩ := orthogonal_rotation_of_isCompactSVD hsvd
  have hcomm_G := spectralNorm_diagonal_rotation_comm_le hr hUstar hanti_star hpos_star hLstar
    hE_symm hE hL hU hanti hlam_pos hLU hsvd
  set G : Matrix (Fin r) (Fin r) ℝ := svd.U * svd.Vᵀ
  set Delta : Matrix (Fin n) (Fin r) ℝ := U - Ustar * G
  have hG_orth : G.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hGtG
  have hGt_orth : Gᵀ.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr (by simpa using hGGt)
  have hU_eq : U = Delta + Ustar * G := by simp only [Delta, sub_add_cancel]
  have hexpand :
      L - Lstar =
        (Delta * Matrix.diagonal lam) * Uᵀ +
          (Ustar * G * Matrix.diagonal lam) * Deltaᵀ +
          (Ustar * (G * Matrix.diagonal lam * Gᵀ - Matrix.diagonal lamstar)) * Ustarᵀ := by
    have h1 :
        U * Matrix.diagonal lam * Uᵀ =
          (Delta * Matrix.diagonal lam) * Uᵀ + Ustar * G * Matrix.diagonal lam * Uᵀ := by
      nth_rw 1 [hU_eq]
      rw [Matrix.add_mul, Matrix.add_mul]
    have h2 :
        Ustar * G * Matrix.diagonal lam * Uᵀ =
          (Ustar * G * Matrix.diagonal lam) * Deltaᵀ +
            Ustar * (G * Matrix.diagonal lam * Gᵀ) * Ustarᵀ := by
      nth_rw 1 [hU_eq]
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_add]
      simp only [Matrix.mul_assoc]
    have h3 :
        Ustar * (G * Matrix.diagonal lam * Gᵀ) * Ustarᵀ -
            Ustar * Matrix.diagonal lamstar * Ustarᵀ =
          (Ustar * (G * Matrix.diagonal lam * Gᵀ - Matrix.diagonal lamstar)) * Ustarᵀ := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    calc L - Lstar
        = U * Matrix.diagonal lam * Uᵀ - Ustar * Matrix.diagonal lamstar * Ustarᵀ := by
          rw [hLU, hLstar]
      _ = ((Delta * Matrix.diagonal lam) * Uᵀ +
            (Ustar * G * Matrix.diagonal lam) * Deltaᵀ +
            Ustar * (G * Matrix.diagonal lam * Gᵀ) * Ustarᵀ) -
            Ustar * Matrix.diagonal lamstar * Ustarᵀ := by
          rw [h1, h2, add_assoc]
      _ = (Delta * Matrix.diagonal lam) * Uᵀ +
            (Ustar * G * Matrix.diagonal lam) * Deltaᵀ +
            (Ustar * (G * Matrix.diagonal lam * Gᵀ) * Ustarᵀ -
              Ustar * Matrix.diagonal lamstar * Ustarᵀ) := add_sub_assoc _ _ _
      _ = (Delta * Matrix.diagonal lam) * Uᵀ +
            (Ustar * G * Matrix.diagonal lam) * Deltaᵀ +
            (Ustar * (G * Matrix.diagonal lam * Gᵀ - Matrix.diagonal lamstar)) * Ustarᵀ := by
          rw [h3]
  have hterm1 :
      entryInfNorm ((Delta * Matrix.diagonal lam) * Uᵀ) ≤
        Delta.maxRowEuclideanNorm * U.maxRowEuclideanNorm *
          Matrix.spectralNorm (Matrix.diagonal lam) := by
    refine (entryInfNorm_mul_transpose_le (Delta * Matrix.diagonal lam) U).trans ?_
    have hmul := maxRowEuclideanNorm_mul_le Delta (Matrix.diagonal lam)
    calc (Delta * Matrix.diagonal lam).maxRowEuclideanNorm * U.maxRowEuclideanNorm
        ≤ (Delta.maxRowEuclideanNorm * Matrix.spectralNorm (Matrix.diagonal lam)) *
            U.maxRowEuclideanNorm :=
          mul_le_mul_of_nonneg_right hmul U.maxRowEuclideanNorm_nonneg
      _ = Delta.maxRowEuclideanNorm * U.maxRowEuclideanNorm *
            Matrix.spectralNorm (Matrix.diagonal lam) := by ring
  have hterm2 :
      entryInfNorm ((Ustar * G * Matrix.diagonal lam) * Deltaᵀ) ≤
        Delta.maxRowEuclideanNorm * Ustar.maxRowEuclideanNorm *
          Matrix.spectralNorm (Matrix.diagonal lam) := by
    refine (entryInfNorm_mul_transpose_le (Ustar * G * Matrix.diagonal lam) Delta).trans ?_
    have hmul1 : (Ustar * G).maxRowEuclideanNorm ≤ Ustar.maxRowEuclideanNorm := by
      calc (Ustar * G).maxRowEuclideanNorm
          ≤ Ustar.maxRowEuclideanNorm * Matrix.spectralNorm G :=
            maxRowEuclideanNorm_mul_le Ustar G
        _ ≤ Ustar.maxRowEuclideanNorm * 1 :=
            mul_le_mul_of_nonneg_left hG_orth.spectralNorm_le_one Ustar.maxRowEuclideanNorm_nonneg
        _ = Ustar.maxRowEuclideanNorm := mul_one _
    have hmul2 :
        (Ustar * G * Matrix.diagonal lam).maxRowEuclideanNorm ≤
          Ustar.maxRowEuclideanNorm * Matrix.spectralNorm (Matrix.diagonal lam) :=
      (maxRowEuclideanNorm_mul_le (Ustar * G) (Matrix.diagonal lam)).trans
        (mul_le_mul_of_nonneg_right hmul1 (Matrix.spectralNorm_nonneg _))
    calc (Ustar * G * Matrix.diagonal lam).maxRowEuclideanNorm * Delta.maxRowEuclideanNorm
        ≤ (Ustar.maxRowEuclideanNorm * Matrix.spectralNorm (Matrix.diagonal lam)) *
            Delta.maxRowEuclideanNorm :=
          mul_le_mul_of_nonneg_right hmul2 Delta.maxRowEuclideanNorm_nonneg
      _ = Delta.maxRowEuclideanNorm * Ustar.maxRowEuclideanNorm *
            Matrix.spectralNorm (Matrix.diagonal lam) := by ring
  have hmid_norm :
      Matrix.spectralNorm (G * Matrix.diagonal lam * Gᵀ - Matrix.diagonal lamstar) ≤
        (3 + 4 * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩)) * Matrix.spectralNorm E := by
    have hfactor :
        G * Matrix.diagonal lam * Gᵀ - Matrix.diagonal lamstar =
          (G * Matrix.diagonal lam - Matrix.diagonal lamstar * G) * Gᵀ := by
      rw [Matrix.sub_mul, Matrix.mul_assoc (Matrix.diagonal lamstar) G Gᵀ, hGGt, Matrix.mul_one]
    have hsplit :
        G * Matrix.diagonal lam - Matrix.diagonal lamstar * G =
          G * (Matrix.diagonal lam - Matrix.diagonal lamstar) -
            (Matrix.diagonal lamstar * G - G * Matrix.diagonal lamstar) := by
      rw [Matrix.mul_sub]
      abel
    have hdiag_diff :
        Matrix.spectralNorm (G * (Matrix.diagonal lam - Matrix.diagonal lamstar)) ≤
          Matrix.spectralNorm E := by
      have hdiag :
          Matrix.spectralNorm (Matrix.diagonal lam - Matrix.diagonal lamstar) ≤
            Matrix.spectralNorm E := by
        rw [show Matrix.diagonal lam - Matrix.diagonal lamstar =
            Matrix.diagonal (fun j ↦ lam j - lamstar j) by
          ext i j; by_cases hij : i = j <;> simp [hij]]
        exact spectralNorm_diagonal_le _ (Matrix.spectralNorm_nonneg E) hdiff
      calc Matrix.spectralNorm (G * (Matrix.diagonal lam - Matrix.diagonal lamstar))
          ≤ Matrix.spectralNorm G *
              Matrix.spectralNorm (Matrix.diagonal lam - Matrix.diagonal lamstar) :=
            Matrix.spectralNorm_mul_le _ _
        _ ≤ 1 * Matrix.spectralNorm E :=
            mul_le_mul hG_orth.spectralNorm_le_one hdiag
              (Matrix.spectralNorm_nonneg _) zero_le_one
        _ = Matrix.spectralNorm E := one_mul _
    have hcomm_kappa :
        Matrix.spectralNorm (Matrix.diagonal lamstar * G - G * Matrix.diagonal lamstar) ≤
          (2 + 4 * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩)) * Matrix.spectralNorm E := by
      have hlr_pos : 0 < lamstar ⟨r - 1, by omega⟩ := hpos_star ⟨r - 1, by omega⟩
      have hden_ge :
          (1 / 2 : ℝ) * lamstar ⟨r - 1, by omega⟩ ≤
            lamstar ⟨r - 1, by omega⟩ - Matrix.spectralNorm E := by linarith
      have hdiv_le :
          2 * lamstar ⟨0, hr⟩ / (lamstar ⟨r - 1, by omega⟩ - Matrix.spectralNorm E) ≤
            4 * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩) := by
        calc 2 * lamstar ⟨0, hr⟩ / (lamstar ⟨r - 1, by omega⟩ - Matrix.spectralNorm E)
            ≤ 2 * lamstar ⟨0, hr⟩ / ((1 / 2 : ℝ) * lamstar ⟨r - 1, by omega⟩) :=
              div_le_div_of_nonneg_left (mul_nonneg zero_le_two (hpos_star ⟨0, hr⟩).le)
                (mul_pos (by norm_num) hlr_pos) hden_ge
          _ = 4 * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩) := by ring
      refine hcomm_G.trans ?_
      exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hdiv_le) (Matrix.spectralNorm_nonneg E)
    rw [hfactor]
    calc Matrix.spectralNorm ((G * Matrix.diagonal lam - Matrix.diagonal lamstar * G) * Gᵀ)
        ≤ Matrix.spectralNorm (G * Matrix.diagonal lam - Matrix.diagonal lamstar * G) *
            Matrix.spectralNorm Gᵀ := Matrix.spectralNorm_mul_le _ _
      _ ≤ Matrix.spectralNorm (G * Matrix.diagonal lam - Matrix.diagonal lamstar * G) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (Matrix.spectralNorm_nonneg _)
          simpa only [Matrix.spectralNorm_transpose] using hGt_orth.spectralNorm_le_one
      _ = Matrix.spectralNorm (G * Matrix.diagonal lam - Matrix.diagonal lamstar * G) := mul_one _
      _ ≤ Matrix.spectralNorm (G * (Matrix.diagonal lam - Matrix.diagonal lamstar)) +
            Matrix.spectralNorm (Matrix.diagonal lamstar * G - G * Matrix.diagonal lamstar) := by
          rw [hsplit]
          exact Matrix.spectralNorm_sub_le _ _
      _ ≤ Matrix.spectralNorm E +
            (2 + 4 * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩)) * Matrix.spectralNorm E :=
          add_le_add hdiag_diff hcomm_kappa
      _ = (3 + 4 * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩)) * Matrix.spectralNorm E := by
          ring
  have hterm3 :
      entryInfNorm ((Ustar * (G * Matrix.diagonal lam * Gᵀ - Matrix.diagonal lamstar)) * Ustarᵀ) ≤
        (3 + 4 * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩)) *
          Ustar.maxRowEuclideanNorm ^ 2 * Matrix.spectralNorm E := by
    refine (entryInfNorm_mul_transpose_le _ Ustar).trans ?_
    have hmul := maxRowEuclideanNorm_mul_le Ustar
      (G * Matrix.diagonal lam * Gᵀ - Matrix.diagonal lamstar)
    calc (Ustar * (G * Matrix.diagonal lam * Gᵀ - Matrix.diagonal lamstar)).maxRowEuclideanNorm *
            Ustar.maxRowEuclideanNorm
        ≤ (Ustar.maxRowEuclideanNorm *
            Matrix.spectralNorm (G * Matrix.diagonal lam * Gᵀ - Matrix.diagonal lamstar)) *
            Ustar.maxRowEuclideanNorm :=
          mul_le_mul_of_nonneg_right hmul Ustar.maxRowEuclideanNorm_nonneg
      _ ≤ (Ustar.maxRowEuclideanNorm *
            ((3 + 4 * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩)) * Matrix.spectralNorm E)) *
            Ustar.maxRowEuclideanNorm :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmid_norm Ustar.maxRowEuclideanNorm_nonneg)
            Ustar.maxRowEuclideanNorm_nonneg
      _ = (3 + 4 * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩)) *
            Ustar.maxRowEuclideanNorm ^ 2 * Matrix.spectralNorm E := by ring
  rw [hexpand]
  calc entryInfNorm
          ((Delta * Matrix.diagonal lam) * Uᵀ +
            (Ustar * G * Matrix.diagonal lam) * Deltaᵀ +
            (Ustar * (G * Matrix.diagonal lam * Gᵀ - Matrix.diagonal lamstar)) * Ustarᵀ)
      ≤ entryInfNorm ((Delta * Matrix.diagonal lam) * Uᵀ +
            (Ustar * G * Matrix.diagonal lam) * Deltaᵀ) +
          entryInfNorm
            ((Ustar * (G * Matrix.diagonal lam * Gᵀ - Matrix.diagonal lamstar)) * Ustarᵀ) :=
        entryInfNorm_add_le _ _
    _ ≤ (entryInfNorm ((Delta * Matrix.diagonal lam) * Uᵀ) +
            entryInfNorm ((Ustar * G * Matrix.diagonal lam) * Deltaᵀ)) +
          entryInfNorm
            ((Ustar * (G * Matrix.diagonal lam * Gᵀ - Matrix.diagonal lamstar)) * Ustarᵀ) :=
        add_le_add (entryInfNorm_add_le _ _) le_rfl
    _ ≤ (Delta.maxRowEuclideanNorm * U.maxRowEuclideanNorm *
            Matrix.spectralNorm (Matrix.diagonal lam) +
          Delta.maxRowEuclideanNorm * Ustar.maxRowEuclideanNorm *
            Matrix.spectralNorm (Matrix.diagonal lam)) +
          (3 + 4 * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩)) *
            Ustar.maxRowEuclideanNorm ^ 2 * Matrix.spectralNorm E :=
        add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = Delta.maxRowEuclideanNorm * (U.maxRowEuclideanNorm + Ustar.maxRowEuclideanNorm) *
          Matrix.spectralNorm (Matrix.diagonal lam) +
          (3 + 4 * (lamstar ⟨0, hr⟩ / lamstar ⟨r - 1, by omega⟩)) *
          Ustar.maxRowEuclideanNorm ^ 2 * Matrix.spectralNorm E := by ring

end LInfinityBound

end Papers.arxiv_2501_02208
