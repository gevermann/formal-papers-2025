module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Enrique Aguilar, Paul-Christian
   Bürkner, "Dependency-Aware Shrinkage Priors for High Dimensional Regression",
   arXiv:2505.10715 (v1), https://arxiv.org/abs/2505.10715. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Papers.arxiv_2505_10715.Posterior

import PaperLib.Analysis.Matrix.RayleighBound
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Two-Sided Euclidean Spectral Norm Bounds on Posterior Precision Inverses

Formalization of Section 2.2.2 (`content/02_methods.tex`, Eq. 9) and Appendix 5.2
(`content/appendix.tex`, Section "Bounds") of Javier Enrique Aguilar and Paul-Christian Bürkner,
*Dependency-Aware Shrinkage Priors for High Dimensional Regression* (`arXiv:2505.10715v1`).

## Main declarations

* `daspPrecision_one_sub_eq_neg`, `daspPrecision_inv_sub_inv_one_eq`: exact precision difference
  `Q_I - Q_Ω = -((daspScaleMatrix lam)⁻¹ * (Ω⁻¹ - 1) * (daspScaleMatrix lam)⁻¹)` and resolvent
  identity `Q_Ω⁻¹ - Q_I⁻¹ = -(Q_Ω⁻¹ * ((daspScaleMatrix lam)⁻¹ * (Ω⁻¹ - 1) *
  (daspScaleMatrix lam)⁻¹) * Q_I⁻¹)`.
* `l2_opNorm_mul_three_ge`: reverse submultiplicative Euclidean operator-norm inequality
  `‖A⁻¹‖⁻¹ * ‖B‖ * ‖C⁻¹‖⁻¹ ≤ ‖A * B * C‖`.
* `daspMaxScale`, `daspMinScale`: maximum and minimum local shrinkage scales `λ_max` and `λ_min`.
* `dasp_inv_precision_sub_upper_bound`, `dasp_inv_precision_sub_lower_bound`,
  `dasp_inv_precision_sub_two_sided_bounds`: the complete two-sided Euclidean operator-norm
  sandwich for `‖Q_Ω⁻¹ - Q_I⁻¹‖`.
* `dasp_inv_precision_sub_norm_eq_zero_iff`: vanishing characterization
  `‖Q_Ω⁻¹ - Q_I⁻¹‖ = 0 ↔ Ω = 1`.

## Source correspondence

* `content/02_methods.tex`, Section 2.2.2:
  - Eq. (9): `dasp_inv_precision_sub_two_sided_bounds`,
    `dasp_inv_precision_sub_norm_eq_zero_iff` (prose line 131).
* `content/appendix.tex`, Section 5.2 (`\subsection{Bounds}`, lines 96–300):
  - Extremal local scales (line 107): `daspMaxScale`, `daspMinScale`.
  - Reverse three-factor spectral norm inequality (Eq. (28), line 132):
    `l2_opNorm_mul_three_ge`.
  - Resolvent identity (Eq. (31), line 158): `daspPrecision_one_sub_eq_neg`,
    `daspPrecision_inv_sub_inv_one_eq`.
  - Upper spectral norm bound (Eq. (32), line 175 and Eq. (34), line 205):
    `dasp_inv_precision_sub_upper_bound`.
  - Lower spectral norm bound (Eq. (36), line 230, line 279, and Eq. (40), line 288):
    `dasp_inv_precision_sub_lower_bound`.

## Formalization Notes

* `content/appendix.tex`, line 161 writes
  `Q_I - Q_Ω = D_λ⁻¹(Ω⁻¹ - I_p)D_λ⁻¹`, omitting the minus sign
  (`Q_I - Q_Ω = -D_λ⁻¹(Ω⁻¹ - I_p)D_λ⁻¹`); line 297 also contains a stray trailing `\|` delimiter.
  The minus sign is proved in `daspPrecision_one_sub_eq_neg` and `daspPrecision_inv_sub_inv_one_eq`
  (and verified non-zero via `daspPrecision_one_sub_erratum_counterexample` in `Witnesses.lean`),
  and cancels upon taking Euclidean operator norms. See `README.md#formalization-notes`, Item 5.
-/

public section

namespace Papers.arxiv_2505_10715

open ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator

/-! ### Two-Sided Spectral Norm Bounds on `Q_Ω⁻¹ - Q_I⁻¹` -/

section SpectralNormBounds

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Exact precision matrix difference at `τ = 1`:
`daspPrecision X 1 lam 1 - daspPrecision X 1 lam Ω =
  -((daspScaleMatrix lam)⁻¹ * (Ω⁻¹ - 1) * (daspScaleMatrix lam)⁻¹)`. -/
theorem daspPrecision_one_sub_eq_neg (X : Matrix ι κ ℝ) (lam : κ → ℝ) (Ω : Matrix κ κ ℝ) :
    daspPrecision X 1 lam 1 - daspPrecision X 1 lam Ω =
      -((daspScaleMatrix lam)⁻¹ * (Ω⁻¹ - 1) * (daspScaleMatrix lam)⁻¹) := by
  simp only [daspPrecision_def, inv_one, one_pow, one_smul]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  abel

/-- **Exact resolvent identity**:
for `Q_Ω = daspPrecision X 1 lam Ω` and `Q_I = daspPrecision X 1 lam 1`,
`Q_Ω⁻¹ - Q_I⁻¹ = -(Q_Ω⁻¹ * ((daspScaleMatrix lam)⁻¹ * (Ω⁻¹ - 1) * (daspScaleMatrix lam)⁻¹) *
Q_I⁻¹)`. -/
theorem daspPrecision_inv_sub_inv_one_eq (X : Matrix ι κ ℝ)
    {lam : κ → ℝ} {Ω : Matrix κ κ ℝ} (hlam : ∀ i, lam i ≠ 0) (hΩ : Ω.PosDef) :
    (daspPrecision X 1 lam Ω)⁻¹ - (daspPrecision X 1 lam 1)⁻¹ =
      -((daspPrecision X 1 lam Ω)⁻¹ *
        ((daspScaleMatrix lam)⁻¹ * (Ω⁻¹ - 1) * (daspScaleMatrix lam)⁻¹) *
        (daspPrecision X 1 lam 1)⁻¹) := by
  classical
  have hQΩ := (posDef_daspPrecision X one_ne_zero hlam hΩ).isUnit
  have hQI := (posDef_daspPrecision X one_ne_zero hlam Matrix.PosDef.one).isUnit
  rw [Matrix.inv_sub_inv_eq hQI hQΩ, daspPrecision_one_sub_eq_neg, Matrix.mul_neg, Matrix.neg_mul]

/-- **Reverse submultiplicative spectral norm inequality**:
for invertible real matrices `A` and `C` and any matrix `B`,
`‖A⁻¹‖⁻¹ * ‖B‖ * ‖C⁻¹‖⁻¹ ≤ ‖A * B * C‖`. -/
theorem l2_opNorm_mul_three_ge {A B C : Matrix κ κ ℝ} (hA : IsUnit A) (hC : IsUnit C) :
    ‖A⁻¹‖⁻¹ * ‖B‖ * ‖C⁻¹‖⁻¹ ≤ ‖A * B * C‖ := by
  by_cases hA0 : ‖A⁻¹‖ = 0
  · simp [hA0]
  · by_cases hC0 : ‖C⁻¹‖ = 0
    · simp [hC0]
    · have hA_pos : 0 < ‖A⁻¹‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hA0)
      have hC_pos : 0 < ‖C⁻¹‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hC0)
      have hB_eq : B = A⁻¹ * (A * B * C) * C⁻¹ := by
        have hdetA := (Matrix.isUnit_iff_isUnit_det A).mp hA
        have hdetC := (Matrix.isUnit_iff_isUnit_det C).mp hC
        calc B = (A⁻¹ * A) * B * (C * C⁻¹) := by
              rw [Matrix.nonsing_inv_mul A hdetA, Matrix.mul_nonsing_inv C hdetC,
                Matrix.one_mul, Matrix.mul_one]
          _ = A⁻¹ * (A * B * C) * C⁻¹ := by simp only [Matrix.mul_assoc]
      have hsub : ‖B‖ ≤ ‖A⁻¹‖ * ‖A * B * C‖ * ‖C⁻¹‖ := by
        conv_lhs => rw [hB_eq]
        exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      calc ‖A⁻¹‖⁻¹ * ‖B‖ * ‖C⁻¹‖⁻¹
          ≤ ‖A⁻¹‖⁻¹ * (‖A⁻¹‖ * ‖A * B * C‖ * ‖C⁻¹‖) * ‖C⁻¹‖⁻¹ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hA_pos.le))
              (inv_nonneg.mpr hC_pos.le)
        _ = ‖A * B * C‖ := by field_simp [hA0, hC0]

variable [Nonempty κ]

/-- Maximum local shrinkage scale `λ_1 = max_{i ∈ κ} lam i`. -/
noncomputable def daspMaxScale (lam : κ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty lam

/-- Minimum local shrinkage scale `λ_p = min_{i ∈ κ} lam i`. -/
noncomputable def daspMinScale (lam : κ → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty lam

omit [DecidableEq κ] in
theorem daspMinScale_pos {lam : κ → ℝ} (hlam : ∀ i, 0 < lam i) :
    0 < daspMinScale lam :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hlam i

omit [DecidableEq κ] in
theorem daspMinScale_le {lam : κ → ℝ} (i : κ) :
    daspMinScale lam ≤ lam i :=
  Finset.inf'_le lam (Finset.mem_univ i)

omit [DecidableEq κ] in
theorem le_daspMaxScale {lam : κ → ℝ} (i : κ) :
    lam i ≤ daspMaxScale lam :=
  Finset.le_sup' lam (Finset.mem_univ i)

omit [DecidableEq κ] in
theorem daspMinScale_le_daspMaxScale (lam : κ → ℝ) :
    daspMinScale lam ≤ daspMaxScale lam :=
  (daspMinScale_le (Classical.arbitrary κ)).trans (le_daspMaxScale _)

omit [DecidableEq κ] in
theorem daspMaxScale_pos {lam : κ → ℝ} (hlam : ∀ i, 0 < lam i) :
    0 < daspMaxScale lam :=
  (daspMinScale_pos hlam).trans_le (daspMinScale_le_daspMaxScale lam)

private lemma l2_opNorm_daspScaleMatrix_le {lam : κ → ℝ} (hlam : ∀ i, 0 < lam i) :
    ‖daspScaleMatrix lam‖ ≤ daspMaxScale lam := by
  rw [daspScaleMatrix_def]
  have hpsd : (Matrix.diagonal lam).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ (hlam i).le
  rw [hpsd.l2_opNorm_eq_maxEigenvalue, Matrix.IsHermitian.maxEigenvalue_def]
  exact Matrix.eigenvalues₀_zero_diagonal_le fun i ↦ le_daspMaxScale i

private lemma l2_opNorm_inv_daspScaleMatrix_le {lam : κ → ℝ} (hlam : ∀ i, 0 < lam i) :
    ‖(daspScaleMatrix lam)⁻¹‖ ≤ (daspMinScale lam)⁻¹ := by
  have hmin_pos := daspMinScale_pos hlam
  rw [inv_daspScaleMatrix fun i ↦ (hlam i).ne']
  have hpsd : (Matrix.diagonal fun i ↦ (lam i)⁻¹).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ inv_nonneg.mpr (hlam i).le
  rw [hpsd.l2_opNorm_eq_maxEigenvalue, Matrix.IsHermitian.maxEigenvalue_def]
  exact Matrix.eigenvalues₀_zero_diagonal_le fun i ↦ inv_anti₀ hmin_pos (daspMinScale_le i)

/-- **Upper spectral norm bound on `Q_Ω⁻¹ - Q_I⁻¹`**:
for any design matrix `X`, positive local scales `∀ i, 0 < lam i`, and positive-definite `Ω`,
`‖(daspPrecision X 1 lam Ω)⁻¹ - (daspPrecision X 1 lam 1)⁻¹‖ ≤
  ‖Ω⁻¹ - 1‖ / (λ_min^2 * (ν_min + (λ_max^2 * ω_max)⁻¹) * (ν_min + (λ_max^2)⁻¹))`. -/
theorem dasp_inv_precision_sub_upper_bound (X : Matrix ι κ ℝ)
    {lam : κ → ℝ} (hlam : ∀ i, 0 < lam i) {Ω : Matrix κ κ ℝ} (hΩ : Ω.PosDef) :
    let hGram : (Xᵀ * X).IsHermitian := (gramMatrix_posSemidef X).isHermitian
    let ν_min := hGram.minEigenvalue
    let ω_max := hΩ.isHermitian.maxEigenvalue
    let lmax := daspMaxScale lam
    let lmin := daspMinScale lam
    ‖(daspPrecision X 1 lam Ω)⁻¹ - (daspPrecision X 1 lam 1)⁻¹‖ ≤
      ‖Ω⁻¹ - (1 : Matrix κ κ ℝ)‖ /
        (lmin ^ 2 * (ν_min + (lmax ^ 2 * ω_max)⁻¹) * (ν_min + (lmax ^ 2)⁻¹)) := by
  intro hGram ν_min ω_max lmax lmin
  have hlam_ne : ∀ i, lam i ≠ 0 := fun i ↦ (hlam i).ne'
  have hlmin_pos : 0 < lmin := daspMinScale_pos hlam
  have hlmax_pos : 0 < lmax := daspMaxScale_pos hlam
  have hωmax_pos : 0 < ω_max :=
    hΩ.minEigenvalue_pos.trans_le hΩ.isHermitian.minEigenvalue_le_maxEigenvalue
  have hν_nonneg : 0 ≤ ν_min :=
    hGram.posSemidef_iff_minEigenvalue_nonneg.mp (gramMatrix_posSemidef X)
  have hQΩ_pd := posDef_daspPrecision X one_ne_zero hlam_ne hΩ
  have hQI_pd := posDef_daspPrecision X one_ne_zero hlam_ne Matrix.PosDef.one
  have hDinv_le : ‖(daspScaleMatrix lam)⁻¹‖ ≤ lmin⁻¹ := l2_opNorm_inv_daspScaleMatrix_le hlam
  have hmid : ‖(daspScaleMatrix lam)⁻¹ * (Ω⁻¹ - 1) * (daspScaleMatrix lam)⁻¹‖ ≤
      (lmin ^ 2)⁻¹ * ‖Ω⁻¹ - (1 : Matrix κ κ ℝ)‖ := by
    calc ‖(daspScaleMatrix lam)⁻¹ * (Ω⁻¹ - 1) * (daspScaleMatrix lam)⁻¹‖
        ≤ ‖(daspScaleMatrix lam)⁻¹ * (Ω⁻¹ - 1)‖ * ‖(daspScaleMatrix lam)⁻¹‖ := norm_mul_le _ _
      _ ≤ (‖(daspScaleMatrix lam)⁻¹‖ * ‖Ω⁻¹ - 1‖) * ‖(daspScaleMatrix lam)⁻¹‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (lmin⁻¹ * ‖Ω⁻¹ - 1‖) * lmin⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hDinv_le (norm_nonneg _)) hDinv_le
            (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hlmin_pos.le) (norm_nonneg _))
      _ = (lmin ^ 2)⁻¹ * ‖Ω⁻¹ - 1‖ := by rw [← inv_pow]; ring
  have hD_le : ‖daspScaleMatrix lam‖ ≤ lmax := l2_opNorm_daspScaleMatrix_le hlam
  have hΩ_norm : ‖Ω‖ = ω_max := hΩ.posSemidef.l2_opNorm_eq_maxEigenvalue
  have hDΩD_pd : (daspScaleMatrix lam * Ω * daspScaleMatrix lam).PosDef := by
    simpa only [daspCov_def, one_pow, mul_one, one_smul] using
      posDef_daspCov one_ne_zero one_ne_zero hlam_ne hΩ
  have hDΩD_norm : ‖daspScaleMatrix lam * Ω * daspScaleMatrix lam‖ ≤ lmax ^ 2 * ω_max := by
    calc ‖daspScaleMatrix lam * Ω * daspScaleMatrix lam‖
        ≤ ‖daspScaleMatrix lam * Ω‖ * ‖daspScaleMatrix lam‖ := norm_mul_le _ _
      _ ≤ (‖daspScaleMatrix lam‖ * ‖Ω‖) * ‖daspScaleMatrix lam‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (lmax * ω_max) * lmax := by
          rw [hΩ_norm]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hD_le hωmax_pos.le) hD_le
            (norm_nonneg _) (mul_nonneg hlmax_pos.le hωmax_pos.le)
      _ = lmax ^ 2 * ω_max := by ring
  have hPΩ_pd : ((daspScaleMatrix lam)⁻¹ * Ω⁻¹ * (daspScaleMatrix lam)⁻¹).PosDef := by
    rw [← inv_daspScale_mul_mul hlam_ne (isUnit_iff_ne_zero.mpr hΩ.det_pos.ne')]
    exact hDΩD_pd.inv
  have hPΩ_min : (lmax ^ 2 * ω_max)⁻¹ ≤ hPΩ_pd.isHermitian.minEigenvalue := by
    have heq : hPΩ_pd.isHermitian.minEigenvalue =
        ‖daspScaleMatrix lam * Ω * daspScaleMatrix lam‖⁻¹ := by
      have hinv_eq := inv_daspScale_mul_mul hlam_ne (isUnit_iff_ne_zero.mpr hΩ.det_pos.ne')
      have hcongr : hPΩ_pd.isHermitian.minEigenvalue = hDΩD_pd.inv.isHermitian.minEigenvalue :=
        Matrix.IsHermitian.minEigenvalue_congr hinv_eq.symm hPΩ_pd.isHermitian
          hDΩD_pd.inv.isHermitian
      rw [hcongr, hDΩD_pd.minEigenvalue_inv, hDΩD_pd.posSemidef.l2_opNorm_eq_maxEigenvalue]
    rw [heq]
    have hnorm_pos : 0 < ‖daspScaleMatrix lam * Ω * daspScaleMatrix lam‖ := by
      rw [hDΩD_pd.posSemidef.l2_opNorm_eq_maxEigenvalue]
      exact hDΩD_pd.minEigenvalue_pos.trans_le hDΩD_pd.isHermitian.minEigenvalue_le_maxEigenvalue
    exact inv_anti₀ hnorm_pos hDΩD_norm
  have hQΩ_min : ν_min + (lmax ^ 2 * ω_max)⁻¹ ≤ hQΩ_pd.isHermitian.minEigenvalue := by
    have hsum_eq : daspPrecision X 1 lam Ω =
        Xᵀ * X + (daspScaleMatrix lam)⁻¹ * Ω⁻¹ * (daspScaleMatrix lam)⁻¹ := by
      simp [daspPrecision_def]
    have hw := hGram.le_minEigenvalue_add hPΩ_pd.isHermitian
    have hcongr := Matrix.IsHermitian.minEigenvalue_congr hsum_eq.symm
      (hGram.add hPΩ_pd.isHermitian) hQΩ_pd.isHermitian
    rw [hcongr] at hw
    linarith
  have hPI_pd : (Matrix.diagonal fun i ↦ (lam i)⁻¹ ^ 2).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ sq_pos_of_pos (inv_pos.mpr (hlam i))
  have hPI_min : (lmax ^ 2)⁻¹ ≤ hPI_pd.isHermitian.minEigenvalue := by
    rw [Matrix.IsHermitian.minEigenvalue_eq_eigenvalues₀_last]
    refine Matrix.le_eigenvalues₀_last_diagonal fun i ↦ ?_
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hlmax_pos.le)
      (inv_anti₀ (hlam i) (le_daspMaxScale i)) 2
  have hQI_min : ν_min + (lmax ^ 2)⁻¹ ≤ hQI_pd.isHermitian.minEigenvalue := by
    have hsum_eq : daspPrecision X 1 lam 1 =
        Xᵀ * X + Matrix.diagonal fun i ↦ (lam i)⁻¹ ^ 2 := by
      simpa only [inv_one, one_pow, one_smul] using
        daspPrecision_one X 1 (fun i ↦ (hlam i).ne')
    have hw := hGram.le_minEigenvalue_add hPI_pd.isHermitian
    have hcongr := Matrix.IsHermitian.minEigenvalue_congr hsum_eq.symm
      (hGram.add hPI_pd.isHermitian) hQI_pd.isHermitian
    rw [hcongr] at hw
    linarith
  have hden1_pos : 0 < ν_min + (lmax ^ 2 * ω_max)⁻¹ :=
    add_pos_of_nonneg_of_pos hν_nonneg (inv_pos.mpr (mul_pos (sq_pos_of_pos hlmax_pos) hωmax_pos))
  have hden2_pos : 0 < ν_min + (lmax ^ 2)⁻¹ :=
    add_pos_of_nonneg_of_pos hν_nonneg (inv_pos.mpr (sq_pos_of_pos hlmax_pos))
  have hQΩ_inv_le : ‖(daspPrecision X 1 lam Ω)⁻¹‖ ≤ (ν_min + (lmax ^ 2 * ω_max)⁻¹)⁻¹ := by
    rw [hQΩ_pd.l2_opNorm_inv_eq_inv_minEigenvalue]
    exact inv_anti₀ hden1_pos hQΩ_min
  have hQI_inv_le : ‖(daspPrecision X 1 lam 1)⁻¹‖ ≤ (ν_min + (lmax ^ 2)⁻¹)⁻¹ := by
    rw [hQI_pd.l2_opNorm_inv_eq_inv_minEigenvalue]
    exact inv_anti₀ hden2_pos hQI_min
  rw [daspPrecision_inv_sub_inv_one_eq X hlam_ne hΩ, norm_neg]
  calc ‖(daspPrecision X 1 lam Ω)⁻¹ *
          ((daspScaleMatrix lam)⁻¹ * (Ω⁻¹ - 1) * (daspScaleMatrix lam)⁻¹) *
          (daspPrecision X 1 lam 1)⁻¹‖
      ≤ ‖(daspPrecision X 1 lam Ω)⁻¹ *
          ((daspScaleMatrix lam)⁻¹ * (Ω⁻¹ - 1) * (daspScaleMatrix lam)⁻¹)‖ *
          ‖(daspPrecision X 1 lam 1)⁻¹‖ := norm_mul_le _ _
    _ ≤ (‖(daspPrecision X 1 lam Ω)⁻¹‖ *
          ‖(daspScaleMatrix lam)⁻¹ * (Ω⁻¹ - 1) * (daspScaleMatrix lam)⁻¹‖) *
          ‖(daspPrecision X 1 lam 1)⁻¹‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ ((ν_min + (lmax ^ 2 * ω_max)⁻¹)⁻¹ * ((lmin ^ 2)⁻¹ * ‖Ω⁻¹ - 1‖)) *
          (ν_min + (lmax ^ 2)⁻¹)⁻¹ :=
        mul_le_mul
          (mul_le_mul hQΩ_inv_le hmid (norm_nonneg _) (inv_nonneg.mpr hden1_pos.le))
          hQI_inv_le (norm_nonneg _)
          (mul_nonneg (inv_nonneg.mpr hden1_pos.le)
            (mul_nonneg (inv_nonneg.mpr (sq_pos_of_pos hlmin_pos).le) (norm_nonneg _)))
    _ = ‖Ω⁻¹ - 1‖ /
          (lmin ^ 2 * (ν_min + (lmax ^ 2 * ω_max)⁻¹) * (ν_min + (lmax ^ 2)⁻¹)) := by
        field_simp [hlmin_pos.ne', hden1_pos.ne', hden2_pos.ne']

/-- **Lower spectral norm bound on `Q_Ω⁻¹ - Q_I⁻¹`**:
for any design matrix `X`, positive local scales `∀ i, 0 < lam i`, and positive-definite `Ω`,
`‖Ω⁻¹ - 1‖ / (λ_max^2 * (ν_max + (λ_min^2 * ω_min)⁻¹) * (ν_max + (λ_min^2)⁻¹)) ≤
  ‖(daspPrecision X 1 lam Ω)⁻¹ - (daspPrecision X 1 lam 1)⁻¹‖`. -/
theorem dasp_inv_precision_sub_lower_bound (X : Matrix ι κ ℝ)
    {lam : κ → ℝ} (hlam : ∀ i, 0 < lam i) {Ω : Matrix κ κ ℝ} (hΩ : Ω.PosDef) :
    let hGram : (Xᵀ * X).IsHermitian := (gramMatrix_posSemidef X).isHermitian
    let ν_max := hGram.maxEigenvalue
    let ω_min := hΩ.isHermitian.minEigenvalue
    let lmax := daspMaxScale lam
    let lmin := daspMinScale lam
    ‖Ω⁻¹ - (1 : Matrix κ κ ℝ)‖ /
        (lmax ^ 2 * (ν_max + (lmin ^ 2 * ω_min)⁻¹) * (ν_max + (lmin ^ 2)⁻¹)) ≤
      ‖(daspPrecision X 1 lam Ω)⁻¹ - (daspPrecision X 1 lam 1)⁻¹‖ := by
  intro hGram ν_max ω_min lmax lmin
  have hlam_ne : ∀ i, lam i ≠ 0 := fun i ↦ (hlam i).ne'
  have hlmin_pos : 0 < lmin := daspMinScale_pos hlam
  have hlmax_pos : 0 < lmax := daspMaxScale_pos hlam
  have hωmin_pos : 0 < ω_min := hΩ.minEigenvalue_pos
  have hν_nonneg : 0 ≤ ν_max :=
    (hGram.posSemidef_iff_minEigenvalue_nonneg.mp (gramMatrix_posSemidef X)).trans
      hGram.minEigenvalue_le_maxEigenvalue
  have hQΩ_pd := posDef_daspPrecision X one_ne_zero hlam_ne hΩ
  have hQI_pd := posDef_daspPrecision X one_ne_zero hlam_ne Matrix.PosDef.one
  have hQΩ_det : IsUnit (daspPrecision X 1 lam Ω).det :=
    isUnit_iff_ne_zero.mpr hQΩ_pd.det_pos.ne'
  have hQI_det : IsUnit (daspPrecision X 1 lam 1).det :=
    isUnit_iff_ne_zero.mpr hQI_pd.det_pos.ne'
  have hD_det : IsUnit (daspScaleMatrix lam).det := by
    rw [daspScaleMatrix_def, Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hlam_ne i
  have hDΩD_pd : (daspScaleMatrix lam * Ω * daspScaleMatrix lam).PosDef := by
    simpa only [daspCov_def, one_pow, mul_one, one_smul] using
      posDef_daspCov one_ne_zero one_ne_zero hlam_ne hΩ
  have hDΩD_min : lmin ^ 2 * ω_min ≤ hDΩD_pd.isHermitian.minEigenvalue := by
    have hdiag_pd : (Matrix.diagonal lam * Ω * Matrix.diagonal lam).PosDef := by
      simpa only [daspScaleMatrix_def] using hDΩD_pd
    have hcongr : hDΩD_pd.isHermitian.minEigenvalue = hdiag_pd.isHermitian.minEigenvalue :=
      Matrix.IsHermitian.minEigenvalue_congr (by simp only [daspScaleMatrix_def]) _ _
    dsimp only [ω_min]
    rw [hcongr, Matrix.IsHermitian.minEigenvalue_eq_eigenvalues₀_last,
      Matrix.IsHermitian.minEigenvalue_eq_eigenvalues₀_last]
    exact hΩ.posSemidef.sq_mul_eigenvalues₀_last_le_diagonal_mul_mul_diagonal
      (d := lam) (c := lmin) hlmin_pos.le
      (fun i ↦ (daspMinScale_le i).trans (le_abs_self _)) hdiag_pd.posSemidef
  have hPΩ_pd : ((daspScaleMatrix lam)⁻¹ * Ω⁻¹ * (daspScaleMatrix lam)⁻¹).PosDef := by
    rw [← inv_daspScale_mul_mul hlam_ne (isUnit_iff_ne_zero.mpr hΩ.det_pos.ne')]
    exact hDΩD_pd.inv
  have hPΩ_max : hPΩ_pd.isHermitian.maxEigenvalue ≤ (lmin ^ 2 * ω_min)⁻¹ := by
    have hinv_eq := inv_daspScale_mul_mul hlam_ne (isUnit_iff_ne_zero.mpr hΩ.det_pos.ne')
    have hcongr : hPΩ_pd.isHermitian.maxEigenvalue = hDΩD_pd.inv.isHermitian.maxEigenvalue := by
      rw [← hPΩ_pd.posSemidef.l2_opNorm_eq_maxEigenvalue,
        ← hDΩD_pd.inv.posSemidef.l2_opNorm_eq_maxEigenvalue, hinv_eq]
    rw [hcongr, hDΩD_pd.maxEigenvalue_inv]
    exact inv_anti₀ (mul_pos (sq_pos_of_pos hlmin_pos) hωmin_pos) hDΩD_min
  have hQΩ_norm : ‖daspPrecision X 1 lam Ω‖ ≤ ν_max + (lmin ^ 2 * ω_min)⁻¹ := by
    have hsum_eq : daspPrecision X 1 lam Ω =
        Xᵀ * X + (daspScaleMatrix lam)⁻¹ * Ω⁻¹ * (daspScaleMatrix lam)⁻¹ := by
      simp [daspPrecision_def]
    have h1 := norm_add_le (Xᵀ * X) ((daspScaleMatrix lam)⁻¹ * Ω⁻¹ * (daspScaleMatrix lam)⁻¹)
    rw [← hsum_eq] at h1
    have hG_norm : ‖Xᵀ * X‖ = ν_max := (gramMatrix_posSemidef X).l2_opNorm_eq_maxEigenvalue
    rw [hG_norm, hPΩ_pd.posSemidef.l2_opNorm_eq_maxEigenvalue] at h1
    linarith
  have hPI_pd : (Matrix.diagonal fun i ↦ (lam i)⁻¹ ^ 2).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ sq_pos_of_pos (inv_pos.mpr (hlam i))
  have hPI_max : hPI_pd.isHermitian.maxEigenvalue ≤ (lmin ^ 2)⁻¹ := by
    rw [Matrix.IsHermitian.maxEigenvalue_def]
    refine Matrix.eigenvalues₀_zero_diagonal_le fun i ↦ ?_
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (hlam i).le)
      (inv_anti₀ hlmin_pos (daspMinScale_le i)) 2
  have hQI_norm : ‖daspPrecision X 1 lam 1‖ ≤ ν_max + (lmin ^ 2)⁻¹ := by
    have hsum_eq : daspPrecision X 1 lam 1 =
        Xᵀ * X + Matrix.diagonal fun i ↦ (lam i)⁻¹ ^ 2 := by
      simpa only [inv_one, one_pow, one_smul] using
        daspPrecision_one X 1 (fun i ↦ (hlam i).ne')
    have h1 := norm_add_le (Xᵀ * X) (Matrix.diagonal fun i ↦ (lam i)⁻¹ ^ 2)
    rw [← hsum_eq] at h1
    have hG_norm : ‖Xᵀ * X‖ = ν_max := (gramMatrix_posSemidef X).l2_opNorm_eq_maxEigenvalue
    rw [hG_norm, hPI_pd.posSemidef.l2_opNorm_eq_maxEigenvalue] at h1
    linarith
  let Δ := (daspPrecision X 1 lam Ω)⁻¹ - (daspPrecision X 1 lam 1)⁻¹
  have hinv_id : -(Ω⁻¹ - (1 : Matrix κ κ ℝ)) =
      daspScaleMatrix lam * daspPrecision X 1 lam Ω * Δ *
        daspPrecision X 1 lam 1 * daspScaleMatrix lam := by
    dsimp only [Δ]
    rw [daspPrecision_inv_sub_inv_one_eq X hlam_ne hΩ, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.neg_mul]
    congr 1
    calc (Ω⁻¹ - 1)
        = (daspScaleMatrix lam * (daspScaleMatrix lam)⁻¹) * (Ω⁻¹ - 1) *
            ((daspScaleMatrix lam)⁻¹ * daspScaleMatrix lam) := by
          rw [Matrix.mul_nonsing_inv _ hD_det, Matrix.nonsing_inv_mul _ hD_det,
            Matrix.one_mul, Matrix.mul_one]
      _ = daspScaleMatrix lam *
            ((daspPrecision X 1 lam Ω * (daspPrecision X 1 lam Ω)⁻¹) *
              ((daspScaleMatrix lam)⁻¹ * (Ω⁻¹ - 1) * (daspScaleMatrix lam)⁻¹) *
              ((daspPrecision X 1 lam 1)⁻¹ * daspPrecision X 1 lam 1)) *
            daspScaleMatrix lam := by
          rw [Matrix.mul_nonsing_inv _ hQΩ_det, Matrix.nonsing_inv_mul _ hQI_det,
            Matrix.one_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = daspScaleMatrix lam * daspPrecision X 1 lam Ω *
            ((daspPrecision X 1 lam Ω)⁻¹ *
              ((daspScaleMatrix lam)⁻¹ * (Ω⁻¹ - 1) * (daspScaleMatrix lam)⁻¹) *
              (daspPrecision X 1 lam 1)⁻¹) *
            daspPrecision X 1 lam 1 * daspScaleMatrix lam := by
          simp only [Matrix.mul_assoc]
  have hD_le : ‖daspScaleMatrix lam‖ ≤ lmax := l2_opNorm_daspScaleMatrix_le hlam
  have hsub_all : ‖Ω⁻¹ - (1 : Matrix κ κ ℝ)‖ ≤
      (lmax ^ 2 * (ν_max + (lmin ^ 2 * ω_min)⁻¹) * (ν_max + (lmin ^ 2)⁻¹)) * ‖Δ‖ := by
    have h1 : ‖Ω⁻¹ - (1 : Matrix κ κ ℝ)‖ =
        ‖daspScaleMatrix lam * daspPrecision X 1 lam Ω * Δ *
          daspPrecision X 1 lam 1 * daspScaleMatrix lam‖ := by
      rw [← norm_neg (Ω⁻¹ - 1), hinv_id]
    rw [h1]
    have hm1 := norm_mul_le
      (daspScaleMatrix lam * daspPrecision X 1 lam Ω * Δ * daspPrecision X 1 lam 1)
      (daspScaleMatrix lam)
    have hm2 := norm_mul_le
      (daspScaleMatrix lam * daspPrecision X 1 lam Ω * Δ) (daspPrecision X 1 lam 1)
    have hm3 := norm_mul_le (daspScaleMatrix lam * daspPrecision X 1 lam Ω) Δ
    have hm4 := norm_mul_le (daspScaleMatrix lam) (daspPrecision X 1 lam Ω)
    have hstep1 : ‖daspScaleMatrix lam * daspPrecision X 1 lam Ω‖ ≤
        lmax * (ν_max + (lmin ^ 2 * ω_min)⁻¹) :=
      hm4.trans (mul_le_mul hD_le hQΩ_norm (norm_nonneg _) hlmax_pos.le)
    have hstep2 : ‖daspScaleMatrix lam * daspPrecision X 1 lam Ω * Δ‖ ≤
        (lmax * (ν_max + (lmin ^ 2 * ω_min)⁻¹)) * ‖Δ‖ :=
      hm3.trans (mul_le_mul_of_nonneg_right hstep1 (norm_nonneg _))
    have hden1_nn : 0 ≤ ν_max + (lmin ^ 2 * ω_min)⁻¹ :=
      add_nonneg hν_nonneg (inv_nonneg.mpr (mul_pos (sq_pos_of_pos hlmin_pos) hωmin_pos).le)
    have hden2_nn : 0 ≤ ν_max + (lmin ^ 2)⁻¹ :=
      add_nonneg hν_nonneg (inv_nonneg.mpr (sq_pos_of_pos hlmin_pos).le)
    have hstep3 :
        ‖daspScaleMatrix lam * daspPrecision X 1 lam Ω * Δ * daspPrecision X 1 lam 1‖ ≤
        ((lmax * (ν_max + (lmin ^ 2 * ω_min)⁻¹)) * ‖Δ‖) * (ν_max + (lmin ^ 2)⁻¹) :=
      hm2.trans (mul_le_mul hstep2 hQI_norm (norm_nonneg _)
        (mul_nonneg (mul_nonneg hlmax_pos.le hden1_nn) (norm_nonneg _)))
    have hstep4 :
        ‖daspScaleMatrix lam * daspPrecision X 1 lam Ω * Δ *
          daspPrecision X 1 lam 1 * daspScaleMatrix lam‖ ≤
        (((lmax * (ν_max + (lmin ^ 2 * ω_min)⁻¹)) * ‖Δ‖) * (ν_max + (lmin ^ 2)⁻¹)) * lmax :=
      hm1.trans (mul_le_mul hstep3 hD_le (norm_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg hlmax_pos.le hden1_nn) (norm_nonneg _)) hden2_nn))
    calc ‖daspScaleMatrix lam * daspPrecision X 1 lam Ω * Δ *
            daspPrecision X 1 lam 1 * daspScaleMatrix lam‖
        ≤ (((lmax * (ν_max + (lmin ^ 2 * ω_min)⁻¹)) * ‖Δ‖) * (ν_max + (lmin ^ 2)⁻¹)) * lmax :=
          hstep4
      _ = (lmax ^ 2 * (ν_max + (lmin ^ 2 * ω_min)⁻¹) * (ν_max + (lmin ^ 2)⁻¹)) * ‖Δ‖ := by ring
  have hden_pos :
      0 < lmax ^ 2 * (ν_max + (lmin ^ 2 * ω_min)⁻¹) * (ν_max + (lmin ^ 2)⁻¹) :=
    mul_pos (mul_pos (sq_pos_of_pos hlmax_pos)
      (add_pos_of_nonneg_of_pos hν_nonneg
        (inv_pos.mpr (mul_pos (sq_pos_of_pos hlmin_pos) hωmin_pos))))
      (add_pos_of_nonneg_of_pos hν_nonneg (inv_pos.mpr (sq_pos_of_pos hlmin_pos)))
  exact (div_le_iff₀ hden_pos).mpr (by rw [mul_comm]; exact hsub_all)

/-- **Combined two-sided spectral norm sandwich on `Q_Ω⁻¹ - Q_I⁻¹`**:
both the lower and upper Euclidean operator-norm bounds hold simultaneously for every design matrix
`X`, positive local scales `∀ i, 0 < lam i`, and positive-definite correlation matrix `Ω`. -/
theorem dasp_inv_precision_sub_two_sided_bounds (X : Matrix ι κ ℝ)
    {lam : κ → ℝ} (hlam : ∀ i, 0 < lam i) {Ω : Matrix κ κ ℝ} (hΩ : Ω.PosDef) :
    let hGram : (Xᵀ * X).IsHermitian := (gramMatrix_posSemidef X).isHermitian
    let ν_max := hGram.maxEigenvalue
    let ν_min := hGram.minEigenvalue
    let ω_max := hΩ.isHermitian.maxEigenvalue
    let ω_min := hΩ.isHermitian.minEigenvalue
    let lmax := daspMaxScale lam
    let lmin := daspMinScale lam
    ‖Ω⁻¹ - (1 : Matrix κ κ ℝ)‖ /
        (lmax ^ 2 * (ν_max + (lmin ^ 2 * ω_min)⁻¹) * (ν_max + (lmin ^ 2)⁻¹)) ≤
      ‖(daspPrecision X 1 lam Ω)⁻¹ - (daspPrecision X 1 lam 1)⁻¹‖ ∧
    ‖(daspPrecision X 1 lam Ω)⁻¹ - (daspPrecision X 1 lam 1)⁻¹‖ ≤
      ‖Ω⁻¹ - (1 : Matrix κ κ ℝ)‖ /
        (lmin ^ 2 * (ν_min + (lmax ^ 2 * ω_max)⁻¹) * (ν_min + (lmax ^ 2)⁻¹)) :=
  ⟨dasp_inv_precision_sub_lower_bound X hlam hΩ, dasp_inv_precision_sub_upper_bound X hlam hΩ⟩

/-- Vanishing-difference characterization:
`‖(daspPrecision X 1 lam Ω)⁻¹ - (daspPrecision X 1 lam 1)⁻¹‖ = 0` if and only if `Ω = 1`. -/
theorem dasp_inv_precision_sub_norm_eq_zero_iff (X : Matrix ι κ ℝ)
    {lam : κ → ℝ} (hlam : ∀ i, 0 < lam i) {Ω : Matrix κ κ ℝ} (hΩ : Ω.PosDef) :
    ‖(daspPrecision X 1 lam Ω)⁻¹ - (daspPrecision X 1 lam 1)⁻¹‖ = 0 ↔ Ω = 1 := by
  constructor
  · intro h0
    have hlow := dasp_inv_precision_sub_lower_bound X hlam hΩ
    dsimp only at hlow
    rw [h0] at hlow
    have hlmin_pos : 0 < daspMinScale lam := daspMinScale_pos hlam
    have hlmax_pos : 0 < daspMaxScale lam := daspMaxScale_pos hlam
    have hGram : (Xᵀ * X).IsHermitian := (gramMatrix_posSemidef X).isHermitian
    have hν_nn : 0 ≤ hGram.maxEigenvalue :=
      (hGram.posSemidef_iff_minEigenvalue_nonneg.mp (gramMatrix_posSemidef X)).trans
        hGram.minEigenvalue_le_maxEigenvalue
    have hden_pos : 0 < daspMaxScale lam ^ 2 *
        (hGram.maxEigenvalue + (daspMinScale lam ^ 2 * hΩ.isHermitian.minEigenvalue)⁻¹) *
        (hGram.maxEigenvalue + (daspMinScale lam ^ 2)⁻¹) :=
      mul_pos (mul_pos (sq_pos_of_pos hlmax_pos)
        (add_pos_of_nonneg_of_pos hν_nn
          (inv_pos.mpr (mul_pos (sq_pos_of_pos hlmin_pos) hΩ.minEigenvalue_pos))))
        (add_pos_of_nonneg_of_pos hν_nn (inv_pos.mpr (sq_pos_of_pos hlmin_pos)))
    have hnum_le : ‖Ω⁻¹ - (1 : Matrix κ κ ℝ)‖ ≤ 0 := by
      have := (div_le_iff₀ hden_pos).mp hlow
      simpa using this
    have hnorm0 : ‖Ω⁻¹ - (1 : Matrix κ κ ℝ)‖ = 0 :=
      le_antisymm hnum_le (norm_nonneg _)
    have hinv_eq : Ω⁻¹ = 1 := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    have hdet : IsUnit Ω.det := isUnit_iff_ne_zero.mpr hΩ.det_pos.ne'
    calc Ω = Ω * (Ω⁻¹ * 1) := by rw [hinv_eq, Matrix.mul_one, Matrix.mul_one]
      _ = (Ω * Ω⁻¹) * 1 := by rw [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv Ω hdet, Matrix.one_mul]
  · intro h1
    subst h1
    simp

end SpectralNormBounds

end Papers.arxiv_2505_10715
