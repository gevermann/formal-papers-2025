module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alen Alexanderian, Hugo Díaz, Vishwas Rao,
   Arvind K. Saibaba, "Optimal sensor placement under model uncertainty in the weak-constraint
   4D-Var framework", arXiv:2502.00150, https://arxiv.org/abs/2502.00150. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00150.SensorSelection

import PaperLib.Analysis.Matrix.LogDetLoewner
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Normed

/-!
# Comparison Between Weak-Constraint and Strong-Constraint 4D-Var EIG Criteria

This module formalizes Section 3.4 of Alexanderian, Díaz, Rao, and
Saibaba (`arXiv:2502.00150`), building on the sensor selection operators and selected WC4D-Var
criterion in `Papers.arxiv_2502_00150.SensorSelection`:

- **SC4D-Var Expected Information Gain and criterion**:
  exact closed-form EIG
  `\mathrm{EIG}^{\mathrm{SC}} = \frac{1}{2}\log\det(B \Gamma_{\mathrm{sc,post}}^{-1})` and its
  KL-divergence expectation identity, the scaled criterion
  `\phi_{\mathrm{EIG}}^{\mathrm{SC}} = 2\,\mathrm{EIG}^{\mathrm{SC}}`, and the sensor-selected
  criterion `\phi_{\mathrm{EIG}}^{\mathrm{SC}}(S)`.
- **WC4D-Var vs. SC4D-Var gap bounds and vanishing-model-error limit**:
  `0 ≤ \phi_{\mathrm{EIG}} - \phi_{\mathrm{EIG}}^{\mathrm{SC}} ≤
  \log\det(I + Z \mathrm{blkdiag}(0, \Gamma_Q) Z^\top)`
  for `Z = \Gamma_R^{-1/2} H L^{-1}`, together with convergence
  `\phi_{\mathrm{EIG}} \to \phi_{\mathrm{EIG}}^{\mathrm{SC}}` as `\Gamma_Q \to 0`.
- **Optimal sensor placement gap**: design-dependent and uniform gap bounds between
  optimal WC4D-Var and SC4D-Var sensor placements `S^*_{\mathrm{WC}}` and `S^*_{\mathrm{SC}}`.

## Source correspondence

- `3eig.tex`:
  - `\label{eq:DOpt_SC}`, `\label{eq:EIG_SC}`:
    `LinearGaussianAssimilation.scExpectedInfoGain`,
    `LinearGaussianAssimilation.scExpectedInfoGain_eq_half_log_det_B_mul_scPostPrec`,
    `LinearGaussianAssimilation.scExpectedInfoGain_eq_klDiv_integral`,
    `LinearGaussianAssimilation.scCriterion`,
    `LinearGaussianAssimilation.scCriterion_eq_two_mul_eig`,
    `LinearGaussianAssimilation.scCriterionSelected`.
  - `\label{proposition:bound_SCandWCoptCriteria}`, `\label{eq:gapEIG_SC_WC}`:
    `LinearGaussianAssimilation.unweightedObsPropagatorOp`,
    `LinearGaussianAssimilation.backgroundInitCov`,
    `LinearGaussianAssimilation.modelErrorZeroInitCov`,
    `LinearGaussianAssimilation.wcCriterion_sub_scCriterion_bounds`,
    `LinearGaussianAssimilation.tendsto_wcCriterion_sub_scCriterion_zero`.
  - `\label{eq:gapEIG_SC_WC2}`, `\label{proposition:SCandWCoptCriteriaGap}`:
    `LinearGaussianAssimilation.IsHomoscedasticDiagNoise.scCriterionSelected_eq_log_det`,
    `LinearGaussianAssimilation.IsHomoscedasticDiagNoise.wcCriterionSelected_sub_sc_bounds`,
    `LinearGaussianAssimilation.IsHomoscedasticDiagNoise.wcCriterionSelected_sub_sc_le_uniform`,
    `LinearGaussianAssimilation.IsHomoscedasticDiagNoise.optimal_wcCriterionSelected_gap`,
    `LinearGaussianAssimilation.IsHomoscedasticDiagNoise.optimal_wc_gap_le_uniform`.

## Formalization Notes

In `3eig.tex` lines 369, 374, 384, and 389, the paper writes
`(I \otimes S) Z ... Z^\top (I \otimes S)^\top` where `Z = \Gamma_R^{-1/2} H L^{-1} ∈ ℝ^{N_m × N_d}`
and `I \otimes S ∈ ℝ^{N_m × (n_T+1)k}`; the conformable product selecting the `k` active sensors
at each snapshot is `(I \otimes S)^\top Z ... Z^\top (I \otimes S)` (used in
`wcCriterionSelected_sub_sc_bounds` and `optimal_wcCriterionSelected_gap`).
In `3eig.tex` lines 395–396, the proof of Proposition `\label{proposition:SCandWCoptCriteriaGap}`
omits the nonpositive term
`\phi_{\mathrm{EIG}}^{\mathrm{SC}}(S^*_{\mathrm{WC}}) -
\phi_{\mathrm{EIG}}^{\mathrm{SC}}(S^*_{\mathrm{SC}}) \le 0`
between `\alpha` and `\beta` (`optimal_wcCriterionSelected_gap` includes all three terms).
In `3eig.tex` line 306, the second factor of `\phi_{\mathrm{EIG}}^{\mathrm{SC}}(S)` omits the
transpose on `S` (`S^\top R_\ell^{-1/2} ...`).
In `3eig.tex` line 334, the upper-left block sum starts at `\ell = 1` instead of `\ell = 0` (see
`scCriterion_eq_log_det_one_add_Z_backgroundInitCov_Zt`), and line 345 writes
`\mathrm{blkdiag}(0, \Gamma_{\mathrm{pr}})` instead of `\mathrm{blkdiag}(0, \Gamma_Q)`.
-/

public section

noncomputable section

open Filter Topology
open scoped Kronecker Matrix MatrixOrder RealInnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2502_00150

namespace LinearGaussianAssimilation

variable {nT dS ns : ℕ} (M : LinearGaussianAssimilation nT dS ns)

/-! ### SC4D-Var Expected Information Gain and Criterion (Section 3.4) -/

/-- Strong-constraint 4D-Var Expected Information Gain:
`\mathrm{EIG}[\mu_{\mathrm{post}}^{\mathrm{sc}} \Vert \mu_{\mathrm{back}}] = \frac{1}{2}
\log\det(I + \sum_{\ell=0}^{n_T} (H_\ell M_{0\mapsto\ell} B^{1/2})^\top R_\ell^{-1}
(H_\ell M_{0\mapsto\ell} B^{1/2}))`. -/
def scExpectedInfoGain : ℝ :=
  (1 / 2 : ℝ) *
    Real.log
      (1 + ∑ l : Fin (nT + 1),
        (M.obsOpStep l * M.evolutionOp 0 l * CFC.sqrt M.backgroundCov)ᵀ *
          (M.measCovStep l)⁻¹ *
          (M.obsOpStep l * M.evolutionOp 0 l * CFC.sqrt M.backgroundCov)).det

/-- Equivalence with `\frac{1}{2}\log\det(B \Gamma_{\mathrm{sc,post}}^{-1})` (`\label{eq:DOpt_SC}`,
`3eig.tex` lines 273–282). -/
theorem scExpectedInfoGain_eq_half_log_det_B_mul_scPostPrec :
    M.scExpectedInfoGain = (1 / 2 : ℝ) * Real.log (M.backgroundCov * M.scPostPrecision).det := by
  have hsqrt_mul : CFC.sqrt M.backgroundCov * CFC.sqrt M.backgroundCov = M.backgroundCov :=
    CFC.sqrt_mul_sqrt_self M.backgroundCov M.backgroundCov_posDef.posSemidef.nonneg
  have hsqrt_symm : (CFC.sqrt M.backgroundCov)ᵀ = CFC.sqrt M.backgroundCov := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M.backgroundCov)).isHermitian.eq
  have hB_inv : M.backgroundCov * M.backgroundCov⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr M.backgroundCov_posDef.det_pos.ne')
  set G : Matrix (Fin dS) (Fin dS) ℝ :=
    ∑ l : Fin (nT + 1),
      (M.obsOpStep l * M.evolutionOp 0 l)ᵀ * (M.measCovStep l)⁻¹ *
        (M.obsOpStep l * M.evolutionOp 0 l)
  have hsum_eq :
      (∑ l : Fin (nT + 1),
        (M.obsOpStep l * M.evolutionOp 0 l * CFC.sqrt M.backgroundCov)ᵀ *
          (M.measCovStep l)⁻¹ *
          (M.obsOpStep l * M.evolutionOp 0 l * CFC.sqrt M.backgroundCov)) =
      CFC.sqrt M.backgroundCov * G * CFC.sqrt M.backgroundCov := by
    simp only [G, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Matrix.transpose_mul, hsqrt_symm, Matrix.mul_assoc]
  have hdet_eq :
      (1 + CFC.sqrt M.backgroundCov * G * CFC.sqrt M.backgroundCov).det =
        (M.backgroundCov * M.scPostPrecision).det := by
    calc (1 + CFC.sqrt M.backgroundCov * G * CFC.sqrt M.backgroundCov).det
        = (1 + (CFC.sqrt M.backgroundCov * G) * CFC.sqrt M.backgroundCov).det := rfl
      _ = (1 + CFC.sqrt M.backgroundCov * (CFC.sqrt M.backgroundCov * G)).det :=
          Matrix.det_one_add_mul_comm _ _
      _ = (1 + M.backgroundCov * G).det := by
          congr 1
          rw [← Matrix.mul_assoc, hsqrt_mul]
      _ = (M.backgroundCov * M.scPostPrecision).det := by
          rw [M.scPostPrecision_def, Matrix.mul_add, hB_inv, add_comm 1 (M.backgroundCov * G)]
  rw [scExpectedInfoGain, hsum_eq, hdet_eq]

/-- Stacked SC4D-Var observation operator `H_{\mathrm{sc}}` mapping `u_0 \mapsto
(H_\ell M_{0 \mapsto \ell} u_0)_{\ell=0}^{n_T}`. -/
def scObsOp : Matrix (Fin (nT + 1) × Fin ns) (Fin dS) ℝ :=
  fun p a ↦ (M.obsOpStep p.1 * M.evolutionOp 0 p.1) p.2 a

/-- Background Gaussian measure `\mu_{\mathrm{back}} = \mathcal{N}(u_0^b, B)`. -/
def scPriorMeasure : MeasureTheory.Measure (EuclideanSpace ℝ (Fin dS)) :=
  ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 M.backgroundMean) M.backgroundCov

/-- SC4D-Var posterior Gaussian measure `\mu_{\mathrm{post}}^{\mathrm{sc}}(y) =
\mathcal{N}(u_{0,\mathrm{sc}}^{\mathrm{post}}(y), \Gamma_{\mathrm{sc,post}})`. -/
def scPosteriorMeasure (y : EuclideanSpace ℝ (Fin (nT + 1) × Fin ns)) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin dS)) :=
  ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 (M.scPostMean y.ofLp)) M.scPostCov

/-- SC4D-Var marginal observation mean `H_{\mathrm{sc}} u_0^b`. -/
def scMarginalDataMean : Fin (nT + 1) × Fin ns → ℝ :=
  M.scObsOp *ᵥ M.backgroundMean

/-- SC4D-Var marginal observation covariance `H_{\mathrm{sc}} B H_{\mathrm{sc}}^\top + \Gamma_R`. -/
def scMarginalDataCov : Matrix (Fin (nT + 1) × Fin ns) (Fin (nT + 1) × Fin ns) ℝ :=
  M.scObsOp * M.backgroundCov * M.scObsOpᵀ + M.measCov

/-- SC4D-Var marginal observation Gaussian measure. -/
def scMarginalDataMeasure : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (nT + 1) × Fin ns)) :=
  ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 M.scMarginalDataMean) M.scMarginalDataCov

/-- **KL-expectation formulation of SC4D-Var EIG (`\label{eqn:eigdef}`,
`3eig.tex:264-283`)**: the marginal expectation over `y` (under `u_0 ~ \mu_{\mathrm{back}}`,
repaired from printed `\mu_{\mathrm{pr}}`) of `D_{\mathrm{KL}}(\mu_{\mathrm{post}}^{\mathrm{sc}}
\Vert \mu_{\mathrm{back}})` equals `M.scExpectedInfoGain`. -/
theorem scExpectedInfoGain_eq_klDiv_integral :
    (∫ y, (InformationTheory.klDiv (M.scPosteriorMeasure y) M.scPriorMeasure).toReal
        ∂M.scMarginalDataMeasure) = M.scExpectedInfoGain := by
  have hmeas_inv : M.measCov⁻¹ = blockDiagSteps (fun l ↦ (M.measCovStep l)⁻¹) := by
    rw [M.measCov_def, blockDiagSteps_inv]
    exact fun l ↦ isUnit_iff_ne_zero.mpr (M.measCovStep_posDef l).det_pos.ne'
  have hprec_eq : M.scObsOpᵀ * M.measCov⁻¹ * M.scObsOp + M.backgroundCov⁻¹ = M.scPostPrecision := by
    rw [M.scPostPrecision_def, add_comm]
    congr 1
    ext a b
    rw [Matrix.sum_apply, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.transpose_apply, hmeas_inv]
    have hinner : ∀ l : Fin (nT + 1), ∀ i : Fin ns,
        (∑ x : Fin (nT + 1), ∑ j : Fin ns,
          M.scObsOp (x, j) a * blockDiagSteps (fun k ↦ (M.measCovStep k)⁻¹) (x, j) (l, i)) =
        ∑ j : Fin ns, M.scObsOp (l, j) a * (M.measCovStep l)⁻¹ j i := by
      intro l i
      rw [Finset.sum_eq_single l]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [blockDiagSteps_apply_same]
      · intro x _ hxl
        apply Finset.sum_eq_zero; intro j _
        rw [blockDiagSteps_apply_ne _ hxl, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ l) hmem
    simp_rw [hinner]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Matrix.mul_apply, scObsOp, Finset.sum_mul]
  have hmean_eq : ∀ y : Fin (nT + 1) × Fin ns → ℝ,
      M.scPostCov *ᵥ (M.scObsOpᵀ *ᵥ (M.measCov⁻¹ *ᵥ y) + M.backgroundCov⁻¹ *ᵥ M.backgroundMean) =
        M.scPostMean y := by
    intro y
    have hcov_eq : (M.scObsOpᵀ * M.measCov⁻¹ * M.scObsOp + M.backgroundCov⁻¹)⁻¹ = M.scPostCov := by
      rw [hprec_eq, M.scPostCov_def]
    have hy_eq : M.scObsOpᵀ *ᵥ (M.measCov⁻¹ *ᵥ y) =
        ∑ l : Fin (nT + 1),
          (M.obsOpStep l * M.evolutionOp 0 l)ᵀ *ᵥ ((M.measCovStep l)⁻¹ *ᵥ fun i ↦ y (l, i)) := by
      ext a
      rw [Finset.sum_apply]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.transpose_apply,
        hmeas_inv, blockDiagSteps_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single l]
      · simp [scObsOp, mul_left_comm, mul_comm]
      · intro k _ hkl
        apply Finset.sum_eq_zero; intro i _
        simp [hkl.symm]
      · intro hmem; exact absurd (Finset.mem_univ l) hmem
    rw [M.scPostMean_def, hy_eq, add_comm]
  have heig := linearGaussian_eig_eq_neg_half_log_det
    M.backgroundMean M.backgroundCov M.backgroundCov_posDef M.scObsOp M.measCov M.posDef_measCov
  dsimp only at heig
  have hcov_eq : (M.scObsOpᵀ * M.measCov⁻¹ * M.scObsOp + M.backgroundCov⁻¹)⁻¹ = M.scPostCov := by
    rw [hprec_eq, M.scPostCov_def]
  have hLHS :
      (∫ y, (InformationTheory.klDiv (M.scPosteriorMeasure y) M.scPriorMeasure).toReal
          ∂M.scMarginalDataMeasure) =
        -(1 / 2 : ℝ) * Real.log (M.scPostCov * M.backgroundCov⁻¹).det := by
    have heig' := heig
    simp_rw [hcov_eq, hmean_eq] at heig'
    exact heig'
  rw [hLHS, M.scExpectedInfoGain_eq_half_log_det_B_mul_scPostPrec]
  have hdet_inv : (M.scPostCov * M.backgroundCov⁻¹).det =
      ((M.backgroundCov * M.scPostPrecision).det)⁻¹ := by
    symm
    apply inv_eq_of_mul_eq_one_right
    rw [← Matrix.det_mul, Matrix.mul_assoc, ← Matrix.mul_assoc M.scPostPrecision,
      M.scPostCov_def,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr M.posDef_scPostPrecision.det_pos.ne'),
      Matrix.one_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr M.backgroundCov_posDef.det_pos.ne'),
      Matrix.det_one]
  rw [hdet_inv, Real.log_inv]
  ring

/-- Scaled SC4D-Var D-optimality criterion `\phi_{\mathrm{EIG}}^{\mathrm{SC}}`. -/
def scCriterion : ℝ :=
  Real.log
    (1 + ∑ l : Fin (nT + 1),
      (M.obsOpStep l * M.evolutionOp 0 l * CFC.sqrt M.backgroundCov)ᵀ *
        (M.measCovStep l)⁻¹ *
        (M.obsOpStep l * M.evolutionOp 0 l * CFC.sqrt M.backgroundCov)).det

theorem scCriterion_def :
    M.scCriterion =
      Real.log
        (1 + ∑ l : Fin (nT + 1),
          (M.obsOpStep l * M.evolutionOp 0 l * CFC.sqrt M.backgroundCov)ᵀ *
            (M.measCovStep l)⁻¹ *
            (M.obsOpStep l * M.evolutionOp 0 l * CFC.sqrt M.backgroundCov)).det := by rfl

theorem scCriterion_eq_two_mul_eig :
    M.scCriterion = 2 * M.scExpectedInfoGain := by
  rw [scCriterion, scExpectedInfoGain]
  ring

/-- Sensor-selected SC4D-Var D-optimality criterion `\phi_{\mathrm{EIG}}^{\mathrm{SC}}(S)` for an
arbitrary selection matrix `S ∈ ℝ^{n_s × k}` (`3eig.tex` lines 302–307). -/
def scCriterionSelectedMatrix {k : ℕ} (S : Matrix (Fin ns) (Fin k) ℝ) : ℝ :=
  Real.log
    (1 + ∑ l : Fin (nT + 1),
      (Sᵀ * (M.measCovStep_posDef l).invSqrt * M.obsOpStep l *
          M.evolutionOp 0 l * CFC.sqrt M.backgroundCov)ᵀ *
        (Sᵀ * (M.measCovStep_posDef l).invSqrt * M.obsOpStep l *
          M.evolutionOp 0 l * CFC.sqrt M.backgroundCov)).det

/-- Sensor-selected SC4D-Var D-optimality criterion `\phi_{\mathrm{EIG}}^{\mathrm{SC}}(S)` for a
binary sensor placement `S` (`3eig.tex` lines 302–307). -/
def scCriterionSelected {k : ℕ} (S : SensorSelection ns k) : ℝ :=
  M.scCriterionSelectedMatrix S.toMatrix

theorem scCriterionSelected_def {k : ℕ} (S : SensorSelection ns k) :
    M.scCriterionSelected S = M.scCriterionSelectedMatrix S.toMatrix := by
  rfl

/-! ### Comparison Between WC4D-Var and SC4D-Var (Section 3.4) -/

/-- Unweighted observation-propagator operator `Z := \Gamma_R^{-1/2} H L^{-1}`
(`3eig.tex` line 323). -/
def unweightedObsPropagatorOp :
    Matrix (Fin (nT + 1) × Fin ns) (Fin (nT + 1) × Fin dS) ℝ :=
  M.posDef_measCov.invSqrt * M.obsOp * M.trajectoryPropagatorOp

theorem unweightedObsPropagatorOp_def :
    M.unweightedObsPropagatorOp =
      M.posDef_measCov.invSqrt * M.obsOp * M.trajectoryPropagatorOp := by rfl

/-- Initial-condition block covariance `\mathrm{blkdiag}(B, 0, \dots, 0)` (`3eig.tex` line 343). -/
def backgroundInitCov :
    Matrix (Fin (nT + 1) × Fin dS) (Fin (nT + 1) × Fin dS) ℝ :=
  blockDiagSteps (Fin.cases M.backgroundCov (fun _ ↦ 0))

theorem posSemidef_backgroundInitCov : M.backgroundInitCov.PosSemidef := by
  rw [backgroundInitCov]
  exact posSemidef_blockDiagSteps
    (Fin.cases M.backgroundCov_posDef.posSemidef (fun _ ↦ Matrix.PosSemidef.zero))

/-- Model-error block covariance `\mathrm{blkdiag}(0, Q_1, \dots, Q_{n_T}) =
\mathrm{blkdiag}(0, \Gamma_Q)` (`3eig.tex` lines 317–320). -/
def modelErrorZeroInitCov :
    Matrix (Fin (nT + 1) × Fin dS) (Fin (nT + 1) × Fin dS) ℝ :=
  blockDiagSteps (Fin.cases 0 M.modelCovStep)

theorem posSemidef_modelErrorZeroInitCov : M.modelErrorZeroInitCov.PosSemidef := by
  rw [modelErrorZeroInitCov]
  exact posSemidef_blockDiagSteps
    (Fin.cases Matrix.PosSemidef.zero (fun l ↦ (M.modelCovStep_posDef l).posSemidef))

/-- Additive decomposition `\Gamma_{\mathrm{mod}} = \mathrm{blkdiag}(B, 0) +
\mathrm{blkdiag}(0, \Gamma_Q)` (`3eig.tex` line 345). -/
theorem modCov_eq_backgroundInitCov_add_modelErrorZeroInitCov :
    M.modCov = M.backgroundInitCov + M.modelErrorZeroInitCov := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [M.modCov_def, backgroundInitCov, modelErrorZeroInitCov, Matrix.add_apply]
  by_cases hij : i = j
  · subst hij
    simp only [blockDiagSteps_apply_same]
    refine Fin.cases ?_ ?_ i <;> simp [M.modCovStep_zero, M.modCovStep_succ]
  · simp [blockDiagSteps_apply_ne _ hij]

/-- Preconditioned WC4D-Var identity in terms of `Z = \Gamma_R^{-1/2} H L^{-1}`:
`\phi_{\mathrm{EIG}} = \log\det(I + Z \Gamma_{\mathrm{mod}} Z^\top)` (`3eig.tex` line 329). -/
theorem wcCriterion_eq_log_det_one_add_Z_modCov_Zt :
    M.wcCriterion =
      Real.log
        (1 + M.unweightedObsPropagatorOp * M.modCov * M.unweightedObsPropagatorOpᵀ).det := by
  have hsqrt_mul : CFC.sqrt M.modCov * CFC.sqrt M.modCov = M.modCov :=
    CFC.sqrt_mul_sqrt_self M.modCov M.posDef_modCov.posSemidef.nonneg
  have hdet_comm :
      (1 + M.unweightedObsPropagatorOp * M.modCov * M.unweightedObsPropagatorOpᵀ).det =
      (1 + CFC.sqrt M.modCov * M.unweightedObsPropagatorOpᵀ *
        M.unweightedObsPropagatorOp * CFC.sqrt M.modCov).det := by
    calc (1 + M.unweightedObsPropagatorOp * M.modCov * M.unweightedObsPropagatorOpᵀ).det
        = (1 + (M.unweightedObsPropagatorOp * CFC.sqrt M.modCov) *
            (CFC.sqrt M.modCov * M.unweightedObsPropagatorOpᵀ)).det := by
          conv_lhs => rw [← hsqrt_mul]
          simp only [Matrix.mul_assoc]
      _ = (1 + (CFC.sqrt M.modCov * M.unweightedObsPropagatorOpᵀ) *
            (M.unweightedObsPropagatorOp * CFC.sqrt M.modCov)).det :=
          Matrix.det_one_add_mul_comm _ _
      _ = (1 + CFC.sqrt M.modCov * M.unweightedObsPropagatorOpᵀ *
            M.unweightedObsPropagatorOp * CFC.sqrt M.modCov).det := by
          simp only [Matrix.mul_assoc]
  have hZtZ :
      M.unweightedObsPropagatorOpᵀ * M.unweightedObsPropagatorOp =
        M.trajectoryPropagatorOpᵀ * M.obsOpᵀ * M.measCov⁻¹ *
          M.obsOp * M.trajectoryPropagatorOp := by
    calc M.unweightedObsPropagatorOpᵀ * M.unweightedObsPropagatorOp
        = M.trajectoryPropagatorOpᵀ * M.obsOpᵀ *
            (M.posDef_measCov.invSqrt * M.posDef_measCov.invSqrt) *
            M.obsOp * M.trajectoryPropagatorOp := by
          simp only [unweightedObsPropagatorOp, Matrix.transpose_mul,
            M.posDef_measCov.isSymm_invSqrt.eq, Matrix.mul_assoc]
      _ = M.trajectoryPropagatorOpᵀ * M.obsOpᵀ * M.measCov⁻¹ *
            M.obsOp * M.trajectoryPropagatorOp := by
          rw [M.posDef_measCov.invSqrt_mul_invSqrt]
  rw [M.wcCriterion_eq_precond_log_det, hdet_comm]
  have hprod :
      CFC.sqrt M.modCov * M.unweightedObsPropagatorOpᵀ * M.unweightedObsPropagatorOp *
        CFC.sqrt M.modCov =
      CFC.sqrt M.modCov * M.trajectoryPropagatorOpᵀ * M.obsOpᵀ * M.measCov⁻¹ *
        M.obsOp * M.trajectoryPropagatorOp * CFC.sqrt M.modCov := by
    calc CFC.sqrt M.modCov * M.unweightedObsPropagatorOpᵀ * M.unweightedObsPropagatorOp *
          CFC.sqrt M.modCov
        = CFC.sqrt M.modCov * (M.unweightedObsPropagatorOpᵀ * M.unweightedObsPropagatorOp) *
            CFC.sqrt M.modCov := by simp only [Matrix.mul_assoc]
      _ = CFC.sqrt M.modCov * (M.trajectoryPropagatorOpᵀ * M.obsOpᵀ * M.measCov⁻¹ *
            M.obsOp * M.trajectoryPropagatorOp) * CFC.sqrt M.modCov := by rw [hZtZ]
      _ = CFC.sqrt M.modCov * M.trajectoryPropagatorOpᵀ * M.obsOpᵀ * M.measCov⁻¹ *
            M.obsOp * M.trajectoryPropagatorOp * CFC.sqrt M.modCov := by
          simp only [Matrix.mul_assoc]
  rw [hprod]

/-- Helper: determinant of `1` plus a `(0, 0)`-block matrix `blkdiag(X, 0)` equals `(1 + X).det`. -/
private lemma det_one_add_blockDiag_zero_tail (X : Matrix (Fin dS) (Fin dS) ℝ) :
    (1 + blockDiagSteps (Fin.cases X (fun _ : Fin nT ↦ (0 : Matrix (Fin dS) (Fin dS) ℝ)))).det =
      (1 + X).det := by
  let e : (Fin (nT + 1) × Fin dS) ≃ Fin dS ⊕ (Fin nT × Fin dS) :=
    { toFun := fun ⟨i, a⟩ ↦ Fin.cases (Sum.inl a) (fun ti ↦ Sum.inr (ti, a)) i
      invFun := Sum.elim (fun a ↦ (0, a)) (fun ⟨ti, a⟩ ↦ (ti.succ, a))
      left_inv := fun ⟨i, a⟩ ↦ by
        rcases Fin.eq_zero_or_eq_succ i with hi0 | ⟨ti, hti⟩
        · subst hi0; rfl
        · subst hti; rfl
      right_inv := by rintro (a | ⟨ti, a⟩) <;> rfl }
  rw [← Matrix.det_reindex_self e]
  have hblock :
      Matrix.reindex e e
          (1 + blockDiagSteps (Fin.cases X (fun _ : Fin nT ↦ (0 : Matrix (Fin dS) (Fin dS) ℝ)))) =
        Matrix.fromBlocks (1 + X) 0 0 1 := by
    ext i j
    rcases i with a | ⟨ti, a⟩ <;> rcases j with b | ⟨tj, b⟩
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.fromBlocks_apply₁₁]
      change (if (0, a) = (0, b) then (1 : ℝ) else 0) +
          blockDiagSteps (Fin.cases X (fun _ : Fin nT ↦ (0 : Matrix (Fin dS) (Fin dS) ℝ)))
            (0, a) (0, b) =
        (if a = b then 1 else 0) + X a b
      rw [blockDiagSteps_apply_same, Fin.cases_zero]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    · have hne0 : (0 : Fin (nT + 1)) ≠ tj.succ := Fin.ne_of_val_ne (by simp)
      simp [e, blockDiagSteps_apply_ne _ hne0, hne0]
    · have hne0 : ti.succ ≠ (0 : Fin (nT + 1)) := Fin.ne_of_val_ne (by simp)
      simp [e, blockDiagSteps_apply_ne _ hne0, hne0]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.fromBlocks_apply₂₂]
      change (if (ti.succ, a) = (tj.succ, b) then (1 : ℝ) else 0) +
          blockDiagSteps (Fin.cases X (fun _ : Fin nT ↦ (0 : Matrix (Fin dS) (Fin dS) ℝ)))
            (ti.succ, a) (tj.succ, b) =
        if (ti, a) = (tj, b) then 1 else 0
      by_cases hti : ti = tj
      · subst hti
        rw [blockDiagSteps_apply_same, Fin.cases_succ, Matrix.zero_apply, add_zero]
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab]
      · have hne_t : ti.succ ≠ tj.succ := fun h ↦ hti (Fin.succ_inj.mp h)
        have hne : (ti.succ, a) ≠ (tj.succ, b) := fun h ↦
          hti (Fin.succ_inj.mp (congrArg Prod.fst h))
        have hne' : (ti, a) ≠ (tj, b) := fun h ↦ hti (congrArg Prod.fst h)
        rw [blockDiagSteps_apply_ne _ hne_t, ite_eq_right hne, ite_eq_right hne', zero_add]
  rw [hblock, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

private lemma blockDiag_zero_tail_mul_mul (A₀ : Matrix (Fin dS) (Fin dS) ℝ)
    (K : Matrix (Fin (nT + 1) × Fin dS) (Fin (nT + 1) × Fin dS) ℝ) :
    blockDiagSteps (Fin.cases A₀ (fun _ : Fin nT ↦ (0 : Matrix (Fin dS) (Fin dS) ℝ))) * K *
      blockDiagSteps (Fin.cases A₀ (fun _ : Fin nT ↦ (0 : Matrix (Fin dS) (Fin dS) ℝ))) =
      blockDiagSteps (Fin.cases (A₀ * Matrix.of (fun a b ↦ K (0, a) (0, b)) * A₀)
        (fun _ : Fin nT ↦ (0 : Matrix (Fin dS) (Fin dS) ℝ))) := by
  let L := blockDiagSteps (Fin.cases A₀ (fun _ : Fin nT ↦ (0 : Matrix (Fin dS) (Fin dS) ℝ)))
  ext ⟨i, a⟩ ⟨j, b⟩
  rcases Fin.eq_zero_or_eq_succ i with hi0 | ⟨ki, hki⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with hj0 | ⟨kj, hkj⟩
  · subst hi0 hj0
    simp only [blockDiagSteps_apply_same, Fin.cases_zero, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : Fin (nT + 1))]
    · simp only [Matrix.of_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_eq_single (0 : Fin (nT + 1))]
      · simp only [blockDiagSteps_apply_same, Fin.cases_zero]
      · intro ti _ hti
        apply Finset.sum_eq_zero
        intro d _
        simp [blockDiagSteps_apply_ne _ (Ne.symm hti)]
      · intro hmem; exact absurd (Finset.mem_univ 0) hmem
    · intro tj _ htj
      apply Finset.sum_eq_zero
      intro c _
      simp [blockDiagSteps_apply_ne _ htj]
    · intro hmem; exact absurd (Finset.mem_univ 0) hmem
  · subst hi0 hkj
    rw [blockDiagSteps_apply_ne _ (Fin.succ_ne_zero kj).symm]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type]
    apply Finset.sum_eq_zero; intro tj _
    apply Finset.sum_eq_zero; intro c _
    by_cases h0 : tj = kj.succ
    · subst h0
      simp [blockDiagSteps_apply_same]
    · simp [blockDiagSteps_apply_ne _ h0]
  · subst hki hj0
    rw [blockDiagSteps_apply_ne _ (Fin.succ_ne_zero ki)]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type]
    apply Finset.sum_eq_zero; intro tj _
    apply Finset.sum_eq_zero; intro c _
    have hL : (∑ ti : Fin (nT + 1), ∑ d : Fin dS,
        L (ki.succ, a) (ti, d) * K (ti, d) (tj, c)) = 0 := by
      apply Finset.sum_eq_zero; intro ti _
      apply Finset.sum_eq_zero; intro d _
      by_cases h0 : ki.succ = ti
      · subst h0
        simp [L, blockDiagSteps_apply_same]
      · simp [L, blockDiagSteps_apply_ne _ h0]
    rw [hL, zero_mul]
  · subst hki hkj
    have hrhs :
        blockDiagSteps (Fin.cases (A₀ * Matrix.of (fun a b ↦ K (0, a) (0, b)) * A₀)
          (fun _ : Fin nT ↦ (0 : Matrix (Fin dS) (Fin dS) ℝ))) (ki.succ, a) (kj.succ, b) = 0 := by
      by_cases hk : ki = kj
      · subst hk; simp [blockDiagSteps_apply_same]
      · simp [blockDiagSteps_apply_ne _ (fun h ↦ hk (Fin.succ_inj.mp h))]
    rw [hrhs]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type]
    apply Finset.sum_eq_zero; intro tj _
    apply Finset.sum_eq_zero; intro c _
    have hL : (∑ ti : Fin (nT + 1), ∑ d : Fin dS,
        L (ki.succ, a) (ti, d) * K (ti, d) (tj, c)) = 0 := by
      apply Finset.sum_eq_zero; intro ti _
      apply Finset.sum_eq_zero; intro d _
      by_cases h0 : ki.succ = ti
      · subst h0
        simp [L, blockDiagSteps_apply_same]
      · simp [L, blockDiagSteps_apply_ne _ h0]
    rw [hL, zero_mul]

/-- SC4D-Var identity in terms of `Z = \Gamma_R^{-1/2} H L^{-1}`:
`\phi_{\mathrm{EIG}}^{\mathrm{SC}} = \log\det(I + Z \mathrm{blkdiag}(B, 0) Z^\top)`
(`3eig.tex` lines 331–343). -/
theorem scCriterion_eq_log_det_one_add_Z_backgroundInitCov_Zt :
    M.scCriterion =
      Real.log
        (1 + M.unweightedObsPropagatorOp * M.backgroundInitCov *
          M.unweightedObsPropagatorOpᵀ).det := by
  have hsqrt_mul : CFC.sqrt M.backgroundCov * CFC.sqrt M.backgroundCov = M.backgroundCov :=
    CFC.sqrt_mul_sqrt_self M.backgroundCov M.backgroundCov_posDef.posSemidef.nonneg
  have hsqrt_symm : (CFC.sqrt M.backgroundCov)ᵀ = CFC.sqrt M.backgroundCov := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M.backgroundCov)).isHermitian.eq
  let Bhalf : Matrix (Fin (nT + 1) × Fin dS) (Fin (nT + 1) × Fin dS) ℝ :=
    blockDiagSteps (Fin.cases (CFC.sqrt M.backgroundCov) (fun _ : Fin nT ↦ 0))
  have hB_split : M.backgroundInitCov = Bhalf * Bhalf := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [backgroundInitCov, Bhalf, blockDiagSteps_mul]
    by_cases hij : i = j
    · subst hij
      simp only [blockDiagSteps_apply_same]
      refine Fin.cases ?_ ?_ i
      · simp [hsqrt_mul]
      · intro k; simp
    · simp [blockDiagSteps_apply_ne _ hij]
  have hdet_comm :
      (1 + M.unweightedObsPropagatorOp * M.backgroundInitCov *
        M.unweightedObsPropagatorOpᵀ).det =
      (1 + Bhalf * M.unweightedObsPropagatorOpᵀ *
        M.unweightedObsPropagatorOp * Bhalf).det := by
    calc (1 + M.unweightedObsPropagatorOp * M.backgroundInitCov *
            M.unweightedObsPropagatorOpᵀ).det
        = (1 + (M.unweightedObsPropagatorOp * Bhalf) *
            (Bhalf * M.unweightedObsPropagatorOpᵀ)).det := by
          rw [hB_split]
          simp only [Matrix.mul_assoc]
      _ = (1 + (Bhalf * M.unweightedObsPropagatorOpᵀ) *
            (M.unweightedObsPropagatorOp * Bhalf)).det :=
          Matrix.det_one_add_mul_comm _ _
      _ = (1 + Bhalf * M.unweightedObsPropagatorOpᵀ *
            M.unweightedObsPropagatorOp * Bhalf).det := by
          simp only [Matrix.mul_assoc]
  have hZtZ :
      M.unweightedObsPropagatorOpᵀ * M.unweightedObsPropagatorOp =
        M.trajectoryPropagatorOpᵀ * M.obsOpᵀ * M.measCov⁻¹ *
          M.obsOp * M.trajectoryPropagatorOp := by
    calc M.unweightedObsPropagatorOpᵀ * M.unweightedObsPropagatorOp
        = M.trajectoryPropagatorOpᵀ * M.obsOpᵀ *
            (M.posDef_measCov.invSqrt * M.posDef_measCov.invSqrt) *
            M.obsOp * M.trajectoryPropagatorOp := by
          simp only [unweightedObsPropagatorOp, Matrix.transpose_mul,
            M.posDef_measCov.isSymm_invSqrt.eq, Matrix.mul_assoc]
      _ = M.trajectoryPropagatorOpᵀ * M.obsOpᵀ * M.measCov⁻¹ *
            M.obsOp * M.trajectoryPropagatorOp := by
          rw [M.posDef_measCov.invSqrt_mul_invSqrt]
  let S_sc : Matrix (Fin dS) (Fin dS) ℝ :=
    ∑ l : Fin (nT + 1),
      (M.obsOpStep l * M.evolutionOp 0 l * CFC.sqrt M.backgroundCov)ᵀ *
        (M.measCovStep l)⁻¹ *
        (M.obsOpStep l * M.evolutionOp 0 l * CFC.sqrt M.backgroundCov)
  have h00_eq :
      Matrix.of (fun a b ↦ (M.unweightedObsPropagatorOpᵀ * M.unweightedObsPropagatorOp)
          (0, a) (0, b)) =
        ∑ l : Fin (nT + 1),
          (M.obsOpStep l * M.evolutionOp 0 l)ᵀ * (M.measCovStep l)⁻¹ *
            (M.obsOpStep l * M.evolutionOp 0 l) := by
    have hblock_mid :
        M.obsOpᵀ * M.measCov⁻¹ * M.obsOp =
          blockDiagSteps (fun l ↦ (M.obsOpStep l)ᵀ * (M.measCovStep l)⁻¹ * M.obsOpStep l) := by
      rw [M.obsOp_def, M.measCov_def, blockDiagSteps_transpose, blockDiagSteps_inv,
        blockDiagSteps_mul, blockDiagSteps_mul]
      intro l
      exact isUnit_iff_ne_zero.mpr (M.measCovStep_posDef l).det_pos.ne'
    ext a b
    rw [Matrix.of_apply, hZtZ]
    have hassoc :
        M.trajectoryPropagatorOpᵀ * M.obsOpᵀ * M.measCov⁻¹ *
          M.obsOp * M.trajectoryPropagatorOp =
        M.trajectoryPropagatorOpᵀ * (M.obsOpᵀ * M.measCov⁻¹ * M.obsOp) *
          M.trajectoryPropagatorOp := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hblock_mid, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.transpose_apply, trajectoryPropagatorOp_apply]
    have hinner :
        ∀ (i : Fin (nT + 1)),
        (∑ d : Fin dS,
          (∑ x : Fin (nT + 1), ∑ y : Fin dS,
            M.evolutionOp 0 x y a *
              blockDiagSteps (fun k ↦ (M.obsOpStep k)ᵀ * (M.measCovStep k)⁻¹ * M.obsOpStep k)
                (x, y) (i, d)) *
            M.evolutionOp 0 i d b) =
        ∑ d : Fin dS, ∑ y : Fin dS,
          M.evolutionOp 0 i y a *
            ((M.obsOpStep i)ᵀ * (M.measCovStep i)⁻¹ * M.obsOpStep i) y d *
            M.evolutionOp 0 i d b := by
      intro i
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hx :
          (∑ x : Fin (nT + 1), ∑ y : Fin dS,
            M.evolutionOp 0 x y a *
              blockDiagSteps (fun k ↦ (M.obsOpStep k)ᵀ * (M.measCovStep k)⁻¹ * M.obsOpStep k)
                (x, y) (i, d)) =
          ∑ y : Fin dS,
            M.evolutionOp 0 i y a *
              ((M.obsOpStep i)ᵀ * (M.measCovStep i)⁻¹ * M.obsOpStep i) y d := by
        rw [Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [blockDiagSteps_apply_same]
        · intro x _ hxne
          apply Finset.sum_eq_zero
          intro y _
          rw [blockDiagSteps_apply_ne _ hxne, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      rw [hx, Finset.sum_mul]
    simp_rw [hinner]
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc (∑ d : Fin dS, ∑ y : Fin dS,
            M.evolutionOp 0 i y a *
              ((M.obsOpStep i)ᵀ * (M.measCovStep i)⁻¹ * M.obsOpStep i) y d *
              M.evolutionOp 0 i d b)
        = ((M.evolutionOp 0 i)ᵀ * ((M.obsOpStep i)ᵀ * (M.measCovStep i)⁻¹ * M.obsOpStep i) *
            M.evolutionOp 0 i) a b := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      _ = ((M.obsOpStep i * M.evolutionOp 0 i)ᵀ * (M.measCovStep i)⁻¹ *
            (M.obsOpStep i * M.evolutionOp 0 i)) a b := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hS_sc_eq :
      CFC.sqrt M.backgroundCov *
          Matrix.of (fun a b ↦ (M.unweightedObsPropagatorOpᵀ * M.unweightedObsPropagatorOp)
            (0, a) (0, b)) *
          CFC.sqrt M.backgroundCov = S_sc := by
    rw [h00_eq]
    simp only [S_sc, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Matrix.transpose_mul, hsqrt_symm, Matrix.mul_assoc]
  have hBhalf_block :
      Bhalf * M.unweightedObsPropagatorOpᵀ * M.unweightedObsPropagatorOp * Bhalf =
        blockDiagSteps (Fin.cases S_sc (fun _ : Fin nT ↦ 0)) := by
    have hZ_rw :
        Bhalf * M.unweightedObsPropagatorOpᵀ * M.unweightedObsPropagatorOp * Bhalf =
          Bhalf * (M.unweightedObsPropagatorOpᵀ * M.unweightedObsPropagatorOp) * Bhalf := by
      simp only [Matrix.mul_assoc]
    rw [hZ_rw]
    simpa only [Bhalf, hS_sc_eq] using
      blockDiag_zero_tail_mul_mul (CFC.sqrt M.backgroundCov)
        (M.unweightedObsPropagatorOpᵀ * M.unweightedObsPropagatorOp)
  rw [scCriterion_def, hdet_comm, hBhalf_block, det_one_add_blockDiag_zero_tail]

/-- **Proposition 3.2**:
the WC4D-Var D-optimality criterion dominates the SC4D-Var criterion and their difference is
bounded above by `\log\det(I + Z \mathrm{blkdiag}(0, \Gamma_Q) Z^\top)` where
`Z = \Gamma_R^{-1/2} H L^{-1}`. -/
theorem wcCriterion_sub_scCriterion_bounds :
    0 ≤ M.wcCriterion - M.scCriterion ∧
      M.wcCriterion - M.scCriterion ≤
        Real.log
          (1 + M.unweightedObsPropagatorOp * M.modelErrorZeroInitCov *
            M.unweightedObsPropagatorOpᵀ).det := by
  set Mmat := M.unweightedObsPropagatorOp * M.modCov * M.unweightedObsPropagatorOpᵀ
  set Nmat := M.unweightedObsPropagatorOp * M.backgroundInitCov * M.unweightedObsPropagatorOpᵀ
  set Dmat :=
    M.unweightedObsPropagatorOp * M.modelErrorZeroInitCov * M.unweightedObsPropagatorOpᵀ
  have hN_psd : Nmat.PosSemidef := by
    have h := M.posSemidef_backgroundInitCov.mul_mul_conjTranspose_same M.unweightedObsPropagatorOp
    simpa [Nmat, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hD_psd : Dmat.PosSemidef := by
    have h := M.posSemidef_modelErrorZeroInitCov.mul_mul_conjTranspose_same
      M.unweightedObsPropagatorOp
    simpa [Dmat, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hsplit : Mmat = Nmat + Dmat := by
    simp only [Mmat, Nmat, Dmat, M.modCov_eq_backgroundInitCov_add_modelErrorZeroInitCov,
      Matrix.mul_add, Matrix.add_mul]
  have hNM : Nmat ≤ Mmat := by
    rw [Matrix.le_iff, hsplit, add_sub_cancel_left]
    exact hD_psd
  have hsub_eq : Mmat - Nmat = Dmat := by
    rw [hsplit, add_sub_cancel_left]
  rw [M.wcCriterion_eq_log_det_one_add_Z_modCov_Zt,
    M.scCriterion_eq_log_det_one_add_Z_backgroundInitCov_Zt]
  have hbound := hN_psd.log_det_one_add_sub_le hNM
  rwa [hsub_eq] at hbound

/-- Quantitative operator-norm upper bound on
`\phi_{\mathrm{EIG}} - \phi_{\mathrm{EIG}}^{\mathrm{SC}}`:
`0 ≤ \phi_{\mathrm{EIG}} - \phi_{\mathrm{EIG}}^{\mathrm{SC}} ≤
N_m \log(1 + \|Z \mathrm{blkdiag}(0, \Gamma_Q) Z^\top\|_2)`. -/
theorem wcCriterion_sub_scCriterion_le_card_mul_log_one_add_norm :
    M.wcCriterion - M.scCriterion ≤
      (Fintype.card (Fin (nT + 1) × Fin ns) : ℝ) *
        Real.log
          (1 + ‖M.unweightedObsPropagatorOp * M.modelErrorZeroInitCov *
            M.unweightedObsPropagatorOpᵀ‖) := by
  set Dmat :=
    M.unweightedObsPropagatorOp * M.modelErrorZeroInitCov * M.unweightedObsPropagatorOpᵀ
  have hD_psd : Dmat.PosSemidef := by
    have h := M.posSemidef_modelErrorZeroInitCov.mul_mul_conjTranspose_same
      M.unweightedObsPropagatorOp
    simpa [Dmat, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hD_le :
      Dmat ≤ ‖Dmat‖ • (1 : Matrix (Fin (nT + 1) × Fin ns) (Fin (nT + 1) × Fin ns) ℝ) := by
    let Bmat : Matrix (Fin (nT + 1) × Fin ns) (Fin (nT + 1) × Fin ns) ℝ :=
      ‖Dmat‖ • (1 : Matrix (Fin (nT + 1) × Fin ns) (Fin (nT + 1) × Fin ns) ℝ) - Dmat
    rw [Matrix.le_iff]
    refine ⟨(Matrix.isHermitian_one.smul (IsSelfAdjoint.all ‖Dmat‖)).sub hD_psd.isHermitian,
      fun x ↦ ?_⟩
    change 0 ≤ x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * Bmat i j * xj
    have hquad_eq :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * Bmat i j * xj) =
          ‖Dmat‖ * ‖WithLp.toLp 2 (⇑x)‖ ^ 2 -
            ⟪WithLp.toLp 2 (⇑x), Dmat.toEuclideanLin (WithLp.toLp 2 (⇑x))⟫ := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      have hinner_sum : ∀ i : Fin (nT + 1) × Fin ns,
          (x.sum fun j xj ↦ star (x i) * Bmat i j * xj) =
            ∑ j, star (x i) * Bmat i j * x j := fun i ↦
        Finsupp.sum_fintype x _ (fun _ ↦ by simp)
      simp_rw [hinner_sum, star_trivial]
      simp only [Bmat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, ← real_inner_self_eq_norm_sq, dotProduct, Matrix.mulVec,
        Finset.mul_sum]
      have hsplit : ∀ i : Fin (nT + 1) × Fin ns,
          (∑ j : Fin (nT + 1) × Fin ns,
              x i * ((‖Dmat‖ * if i = j then 1 else 0) - Dmat i j) * x j) =
            (∑ j : Fin (nT + 1) × Fin ns, x i * (‖Dmat‖ * if i = j then 1 else 0) * x j) -
              ∑ j : Fin (nT + 1) × Fin ns, x i * Dmat i j * x j := fun i ↦ by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      simp_rw [hsplit]
      rw [Finset.sum_sub_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp; ring
        · intro j _ hj; simp [hj.symm]
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    rw [hquad_eq, sub_nonneg]
    set v : EuclideanSpace ℝ (Fin (nT + 1) × Fin ns) := WithLp.toLp 2 (⇑x)
    calc ⟪v, Dmat.toEuclideanLin v⟫
        ≤ ‖v‖ * ‖Dmat.toEuclideanLin v‖ := real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖Dmat‖ * ‖v‖) := by
          gcongr
          exact (Matrix.toEuclideanCLM (𝕜 := ℝ) Dmat).le_opNorm v
      _ = ‖Dmat‖ * ‖v‖ ^ 2 := by ring
  have hdet_le :
      (1 + Dmat).det ≤
        ((1 + ‖Dmat‖) • (1 : Matrix (Fin (nT + 1) × Fin ns) (Fin (nT + 1) × Fin ns) ℝ)).det := by
    have hsum :
        (1 + ‖Dmat‖) • (1 : Matrix (Fin (nT + 1) × Fin ns) (Fin (nT + 1) × Fin ns) ℝ) =
          1 + ‖Dmat‖ • (1 : Matrix (Fin (nT + 1) × Fin ns) (Fin (nT + 1) × Fin ns) ℝ) := by
      rw [add_smul, one_smul]
    rw [hsum]
    exact hD_psd.det_one_add_le_det_one_add hD_le
  have hlog_le :
      Real.log (1 + Dmat).det ≤
        (Fintype.card (Fin (nT + 1) × Fin ns) : ℝ) * Real.log (1 + ‖Dmat‖) := by
    have h1D_pos : 0 < (1 + Dmat).det := hD_psd.det_one_add_pos
    calc Real.log (1 + Dmat).det
        ≤ Real.log
            (((1 + ‖Dmat‖) •
              (1 : Matrix (Fin (nT + 1) × Fin ns) (Fin (nT + 1) × Fin ns) ℝ)).det) :=
          Real.log_le_log h1D_pos hdet_le
      _ = Real.log ((1 + ‖Dmat‖) ^ Fintype.card (Fin (nT + 1) × Fin ns)) := by
          rw [Matrix.det_smul, Matrix.det_one, mul_one]
      _ = (Fintype.card (Fin (nT + 1) × Fin ns) : ℝ) * Real.log (1 + ‖Dmat‖) :=
          Real.log_pow _ _
  exact M.wcCriterion_sub_scCriterion_bounds.2.trans hlog_le

/-- Convergence of the WC4D-Var EIG criterion to the SC4D-Var EIG criterion as the model-error
covariances vanish (`\Gamma_Q \to 0`,
Proposition `\label{proposition:bound_SCandWCoptCriteria}`). -/
theorem tendsto_wcCriterion_sub_scCriterion_zero {ι : Type*} {F : Filter ι}
    (Q : ι → Fin nT → Matrix (Fin dS) (Fin dS) ℝ)
    (hQ_pos : ∀ t l, (Q t l).PosDef)
    (hQ_tendsto : ∀ l, Tendsto (fun t ↦ Q t l) F (𝓝 0)) :
    Tendsto
      (fun t ↦
        ({ M with modelCovStep := Q t, modelCovStep_posDef := hQ_pos t } :
          LinearGaussianAssimilation nT dS ns).wcCriterion)
      F (𝓝 M.scCriterion) := by
  let Mt : ι → LinearGaussianAssimilation nT dS ns := fun t ↦
    { M with modelCovStep := Q t, modelCovStep_posDef := hQ_pos t }
  have hsc_eq : ∀ t, (Mt t).scCriterion = M.scCriterion := fun t ↦ by
    simp only [scCriterion_def]
    refine congrArg (fun X : Matrix (Fin dS) (Fin dS) ℝ ↦ Real.log (1 + X).det)
      (Finset.sum_congr rfl fun l _ ↦ ?_)
    rw [(Mt t).evolutionOp_congr M rfl 0 l]
  have hZ_eq :
      ∀ t, (Mt t).unweightedObsPropagatorOp = M.unweightedObsPropagatorOp := fun t ↦ by
    have hmc : (Mt t).measCov = M.measCov := by
      rw [measCov_def, M.measCov_def]
    have hmc_invSqrt : (Mt t).posDef_measCov.invSqrt = M.posDef_measCov.invSqrt := by
      have hsubst :
          ∀ {A B : Matrix (Fin (nT + 1) × Fin ns) (Fin (nT + 1) × Fin ns) ℝ}
            (hAB : A = B) (hA : A.PosDef) (hB : B.PosDef), hA.invSqrt = hB.invSqrt := by
        rintro A B rfl hA hB; rfl
      exact hsubst hmc _ _
    have hobs : (Mt t).obsOp = M.obsOp := by
      rw [obsOp_def, M.obsOp_def]
    rw [unweightedObsPropagatorOp_def, M.unweightedObsPropagatorOp_def,
      (Mt t).trajectoryPropagatorOp_congr M rfl, hmc_invSqrt, hobs]
  have hQblock_tendsto :
      Tendsto (fun t ↦ (Mt t).modelErrorZeroInitCov) F (𝓝 0) := by
    have hpi :
        Tendsto
          (fun t p q ↦ (Mt t).modelErrorZeroInitCov p q)
          F (𝓝 (0 : Fin (nT + 1) × Fin dS → Fin (nT + 1) × Fin dS → ℝ)) := by
      rw [tendsto_pi_nhds]
      intro p
      rw [tendsto_pi_nhds]
      intro q
      simp only [modelErrorZeroInitCov, blockDiagSteps_apply, Pi.zero_apply]
      by_cases hpq : p.1 = q.1
      · simp only [hpq, ↓reduceIte]
        rcases Fin.eq_zero_or_eq_succ q.1 with h0 | ⟨l, hl⟩
        · simp only [h0, Fin.cases_zero, Matrix.zero_apply]
          exact tendsto_const_nhds
        · simp only [hl, Fin.cases_succ]
          have hloc := hQ_tendsto l
          have hcont_eval : Continuous
              (fun A : Matrix (Fin dS) (Fin dS) ℝ ↦ A p.2 q.2) :=
            (continuous_apply q.2).comp (continuous_apply p.2)
          exact hcont_eval.continuousAt.tendsto.comp hloc
      · simp only [hpq, ↓reduceIte]
        exact tendsto_const_nhds
    have hcont_of : Continuous
        (Matrix.of : (Fin (nT + 1) × Fin dS → Fin (nT + 1) × Fin dS → ℝ) →
          Matrix (Fin (nT + 1) × Fin dS) (Fin (nT + 1) × Fin dS) ℝ) :=
      continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_id
    exact (hcont_of.continuousAt (x := 0)).tendsto.comp hpi
  have hD_tendsto :
      Tendsto
        (fun t ↦
          M.unweightedObsPropagatorOp * (Mt t).modelErrorZeroInitCov *
            M.unweightedObsPropagatorOpᵀ)
        F (𝓝 0) := by
    let conjLin :
        Matrix (Fin (nT + 1) × Fin dS) (Fin (nT + 1) × Fin dS) ℝ →ₗ[ℝ]
          Matrix (Fin (nT + 1) × Fin ns) (Fin (nT + 1) × Fin ns) ℝ :=
      { toFun := fun Qmat ↦
          M.unweightedObsPropagatorOp * Qmat * M.unweightedObsPropagatorOpᵀ
        map_add' := fun A B ↦ by simp only [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c A ↦ by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    have hcont : Continuous conjLin := LinearMap.continuous_of_finiteDimensional conjLin
    have hcomp := (hcont.continuousAt (x := 0)).tendsto.comp hQblock_tendsto
    rw [map_zero] at hcomp
    exact hcomp
  have hupper_tendsto :
      Tendsto
        (fun t ↦
          (Fintype.card (Fin (nT + 1) × Fin ns) : ℝ) *
            Real.log
              (1 + ‖M.unweightedObsPropagatorOp * (Mt t).modelErrorZeroInitCov *
                M.unweightedObsPropagatorOpᵀ‖))
        F (𝓝 0) := by
    have hnorm : Tendsto
        (fun t ↦
          1 + ‖M.unweightedObsPropagatorOp * (Mt t).modelErrorZeroInitCov *
            M.unweightedObsPropagatorOpᵀ‖)
        F (𝓝 (1 + ‖(0 : Matrix (Fin (nT + 1) × Fin ns) (Fin (nT + 1) × Fin ns) ℝ)‖)) :=
      tendsto_const_nhds.add hD_tendsto.norm
    simp only [norm_zero, add_zero] at hnorm
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hnorm
    simp only [Function.comp_def, Real.log_one] at hlog
    simpa using tendsto_const_nhds.mul hlog
  have hdiff_tendsto : Tendsto (fun t ↦ (Mt t).wcCriterion - M.scCriterion) F (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_tendsto
      (fun t ↦ ?_) (fun t ↦ ?_)
    · rw [← hsc_eq t]
      exact (Mt t).wcCriterion_sub_scCriterion_bounds.1
    · rw [← hsc_eq t, ← hZ_eq t]
      exact (Mt t).wcCriterion_sub_scCriterion_le_card_mul_log_one_add_norm
  simpa using hdiff_tendsto.add_const M.scCriterion

/-! ### Optimal Sensor Placement Gap (Proposition `\label{proposition:SCandWCoptCriteriaGap}`) -/

private lemma invSqrt_smul_one {m : Type*} [Fintype m] [DecidableEq m] {c : ℝ} (hc : 0 < c) :
    ((Matrix.PosDef.one (n := m) (R := ℝ)).smul (sq_pos_of_pos hc)).invSqrt =
      c⁻¹ • (1 : Matrix m m ℝ) := by
  set A : Matrix m m ℝ := (c ^ 2) • (1 : Matrix m m ℝ)
  have hA : A.PosDef := (Matrix.PosDef.one (n := m) (R := ℝ)).smul (sq_pos_of_pos hc)
  have hsqrt_eq : CFC.sqrt A = c • (1 : Matrix m m ℝ) := by
    rw [CFC.sqrt_eq_iff A (c • (1 : Matrix m m ℝ)) hA.posSemidef.nonneg
      (Matrix.nonneg_iff_posSemidef.mpr
        ((Matrix.PosDef.one (n := m) (R := ℝ)).posSemidef.smul hc.le))]
    rw [smul_mul_smul_comm, Matrix.mul_one, ← sq]
  rw [Matrix.PosDef.invSqrt_def, hsqrt_eq]
  apply Matrix.inv_eq_right_inv
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hc.ne', one_smul, Matrix.mul_one]

private lemma one_kronecker_mul_blockDiagSteps {m p q r : ℕ}
    (A : Matrix (Fin p) (Fin q) ℝ) (B : Fin m → Matrix (Fin q) (Fin r) ℝ) :
    ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ A) * blockDiagSteps B =
      blockDiagSteps (fun l ↦ A * B l) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst hij
    rw [blockDiagSteps_apply_same, Finset.sum_eq_single i]
    · simp [blockDiagSteps_apply_same, Matrix.mul_apply]
    · intro t _ ht
      apply Finset.sum_eq_zero
      intro c _
      rw [Matrix.kronecker_apply, Matrix.one_apply_ne (Ne.symm ht), zero_mul, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  · rw [blockDiagSteps_apply_ne _ hij]
    apply Finset.sum_eq_zero
    intro t _
    apply Finset.sum_eq_zero
    intro c _
    by_cases hit : i = t
    · subst hit
      rw [blockDiagSteps_apply_ne B hij, mul_zero]
    · rw [Matrix.kronecker_apply, Matrix.one_apply_ne hit, zero_mul, zero_mul]

/-- Under Assumption 3.1, the sensor-selected SC4D-Var criterion
equals `\log\det(I + (I \otimes S)^\top Z \mathrm{blkdiag}(B, 0) Z^\top (I \otimes S))`
(`3eig.tex` lines 384–392). -/
theorem IsHomoscedasticDiagNoise.scCriterionSelected_eq_log_det
    {M : LinearGaussianAssimilation nT dS ns} {σ : Fin (nT + 1) → ℝ}
    (hnoise : M.IsHomoscedasticDiagNoise σ) {k : ℕ} (S : SensorSelection ns k) :
    M.scCriterionSelected S =
      Real.log
        (1 + (S.spatioTemporalMatrix nT)ᵀ * M.unweightedObsPropagatorOp *
          M.backgroundInitCov * M.unweightedObsPropagatorOpᵀ *
          S.spatioTemporalMatrix nT).det := by
  obtain ⟨hσ_pos, hR_eq⟩ := (M.isHomoscedasticDiagNoise_iff σ).mp hnoise
  have hstep_invSqrt : ∀ l : Fin (nT + 1),
      (M.measCovStep_posDef l).invSqrt = (σ l)⁻¹ • (1 : Matrix (Fin ns) (Fin ns) ℝ) := by
    intro l
    have hR := hR_eq l
    have hR_pos : (0 : ℝ) < σ l ^ 2 := sq_pos_of_pos (hσ_pos l)
    have hsubst :
        ∀ (R : Matrix (Fin ns) (Fin ns) ℝ) (hPos : R.PosDef)
          (hR_eq : R = (σ l ^ 2) • (1 : Matrix (Fin ns) (Fin ns) ℝ))
          (hPos' : ((σ l ^ 2) • (1 : Matrix (Fin ns) (Fin ns) ℝ)).PosDef),
          hPos.invSqrt = hPos'.invSqrt := by
      intro R hPos hR_eq hPos'
      subst hR_eq
      rfl
    rw [hsubst _ (M.measCovStep_posDef l) hR
      ((Matrix.PosDef.one (n := Fin ns) (R := ℝ)).smul hR_pos)]
    exact invSqrt_smul_one (hσ_pos l)
  have hfull_invSqrt :
      M.posDef_measCov.invSqrt =
        blockDiagSteps (fun l ↦ (σ l)⁻¹ • (1 : Matrix (Fin ns) (Fin ns) ℝ)) := by
    rw [Matrix.PosDef.invSqrt_def]
    apply Matrix.inv_eq_right_inv
    have hsqrt_nonneg :
        0 ≤ blockDiagSteps (fun l ↦ (σ l) • (1 : Matrix (Fin ns) (Fin ns) ℝ)) :=
      Matrix.nonneg_iff_posSemidef.mpr (posDef_blockDiagSteps fun l ↦
        (Matrix.PosDef.one (n := Fin ns) (R := ℝ)).smul (hσ_pos l)).posSemidef
    have hsqrt_eq :
        CFC.sqrt M.measCov =
          blockDiagSteps (fun l ↦ (σ l) • (1 : Matrix (Fin ns) (Fin ns) ℝ)) := by
      rw [CFC.sqrt_eq_iff M.measCov _ M.posDef_measCov.posSemidef.nonneg hsqrt_nonneg,
        blockDiagSteps_mul, M.measCov_def]
      congr 1
      funext l
      rw [hR_eq l, smul_mul_smul_comm, Matrix.mul_one, sq]
    rw [hsqrt_eq, blockDiagSteps_mul]
    have hone :
        blockDiagSteps (fun l : Fin (nT + 1) ↦
          ((σ l) • (1 : Matrix (Fin ns) (Fin ns) ℝ)) *
            ((σ l)⁻¹ • (1 : Matrix (Fin ns) (Fin ns) ℝ))) =
        blockDiagSteps (fun _ : Fin (nT + 1) ↦ (1 : Matrix (Fin ns) (Fin ns) ℝ)) := by
      congr 1
      funext l
      rw [smul_mul_smul_comm, mul_inv_cancel₀ (hσ_pos l).ne', one_smul, Matrix.mul_one]
    rw [hone, blockDiagSteps_one]
  -- Define restricted assimilation model with sensor-projected observation operators `Sᵀ * H_l`
  -- and reduced homoscedastic noise `σ_l^2 • I_k`.
  let M_S : LinearGaussianAssimilation nT dS k :=
    { forwardOp := M.forwardOp
      obsOpStep := fun l ↦ S.toMatrixᵀ * M.obsOpStep l
      backgroundMean := M.backgroundMean
      backgroundCov := M.backgroundCov
      backgroundCov_posDef := M.backgroundCov_posDef
      modelCovStep := M.modelCovStep
      modelCovStep_posDef := M.modelCovStep_posDef
      measCovStep := fun l ↦ (σ l ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ)
      measCovStep_posDef := fun l ↦
        (Matrix.PosDef.one (n := Fin k) (R := ℝ)).smul (sq_pos_of_pos (hσ_pos l)) }
  have hsc_eq : M.scCriterionSelected S = M_S.scCriterion := by
    rw [scCriterionSelected_def, scCriterionSelectedMatrix, M_S.scCriterion_def]
    congr 2
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun l _ ↦ ?_)
    have hstep_S :
        (M_S.measCovStep l)⁻¹ = (σ l ^ 2)⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ) := by
      apply Matrix.inv_eq_right_inv
      change ((σ l ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ)) * ((σ l ^ 2)⁻¹ • 1) = 1
      rw [smul_mul_smul_comm, mul_inv_cancel₀ (sq_pos_of_pos (hσ_pos l)).ne', one_smul,
        Matrix.mul_one]
    rw [hstep_invSqrt l, hstep_S, M_S.evolutionOp_congr M rfl 0 l]
    simp only [M_S, Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.mul_one, smul_smul, ← sq, inv_pow, Matrix.mul_assoc]
  have hZ_eq :
      M_S.unweightedObsPropagatorOp =
        (S.spatioTemporalMatrix nT)ᵀ * M.unweightedObsPropagatorOp := by
    have hS_invSqrt :
        M_S.posDef_measCov.invSqrt =
          blockDiagSteps (fun l ↦ (σ l)⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)) := by
      rw [Matrix.PosDef.invSqrt_def]
      apply Matrix.inv_eq_right_inv
      have hsqrt_nonneg :
          0 ≤ blockDiagSteps (fun l ↦ (σ l) • (1 : Matrix (Fin k) (Fin k) ℝ)) :=
        Matrix.nonneg_iff_posSemidef.mpr (posDef_blockDiagSteps fun l ↦
          (Matrix.PosDef.one (n := Fin k) (R := ℝ)).smul (hσ_pos l)).posSemidef
      have hsqrt_eq :
          CFC.sqrt M_S.measCov =
            blockDiagSteps (fun l ↦ (σ l) • (1 : Matrix (Fin k) (Fin k) ℝ)) := by
        rw [CFC.sqrt_eq_iff M_S.measCov _ M_S.posDef_measCov.posSemidef.nonneg hsqrt_nonneg,
          blockDiagSteps_mul, M_S.measCov_def]
        congr 1
        funext l
        change (σ l • (1 : Matrix (Fin k) (Fin k) ℝ)) * (σ l • 1) = (σ l ^ 2) • 1
        rw [smul_mul_smul_comm, Matrix.mul_one, sq]
      rw [hsqrt_eq, blockDiagSteps_mul]
      have hone :
          blockDiagSteps (fun l : Fin (nT + 1) ↦
            ((σ l) • (1 : Matrix (Fin k) (Fin k) ℝ)) *
              ((σ l)⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ))) =
          blockDiagSteps (fun _ : Fin (nT + 1) ↦ (1 : Matrix (Fin k) (Fin k) ℝ)) := by
        congr 1
        funext l
        rw [smul_mul_smul_comm, mul_inv_cancel₀ (hσ_pos l).ne', one_smul, Matrix.mul_one]
      rw [hone, blockDiagSteps_one]
    have hprop_eq : M_S.trajectoryPropagatorOp = M.trajectoryPropagatorOp :=
      M_S.trajectoryPropagatorOp_congr M rfl
    have hleft :
        M_S.posDef_measCov.invSqrt * M_S.obsOp =
          (S.spatioTemporalMatrix nT)ᵀ * (M.posDef_measCov.invSqrt * M.obsOp) := by
      rw [hS_invSqrt, hfull_invSqrt, M_S.obsOp_def, M.obsOp_def,
        blockDiagSteps_mul, blockDiagSteps_mul, SensorSelection.spatioTemporalMatrix_def,
        Matrix.transpose_kronecker, Matrix.transpose_one, one_kronecker_mul_blockDiagSteps]
      congr 1
      funext l
      simp only [M_S, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
    rw [unweightedObsPropagatorOp_def, M.unweightedObsPropagatorOp_def, hprop_eq,
      hleft, Matrix.mul_assoc]
  rw [hsc_eq, M_S.scCriterion_eq_log_det_one_add_Z_backgroundInitCov_Zt, hZ_eq]
  have hB_eq : M_S.backgroundInitCov = M.backgroundInitCov := rfl
  rw [hB_eq]
  congr 2
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- **Selected-design WC/SC gap bound (`\label{eq:gapEIG_SC_WC2}`, `3eig.tex` line 384)**:
under Assumption 3.1, for every sensor selection `S`,
`0 ≤ \phi_{\mathrm{EIG}}(S) - \phi_{\mathrm{EIG}}^{\mathrm{SC}}(S) ≤
\log\det(I + (I \otimes S)^\top Z \mathrm{blkdiag}(0, \Gamma_Q) Z^\top (I \otimes S))`. -/
theorem IsHomoscedasticDiagNoise.wcCriterionSelected_sub_sc_bounds
    {M : LinearGaussianAssimilation nT dS ns} {σ : Fin (nT + 1) → ℝ}
    (hnoise : M.IsHomoscedasticDiagNoise σ) {k : ℕ} (S : SensorSelection ns k) :
    0 ≤ M.wcCriterionSelected S - M.scCriterionSelected S ∧
      M.wcCriterionSelected S - M.scCriterionSelected S ≤
        Real.log
          (1 + (S.spatioTemporalMatrix nT)ᵀ * M.unweightedObsPropagatorOp *
            M.modelErrorZeroInitCov * M.unweightedObsPropagatorOpᵀ *
            S.spatioTemporalMatrix nT).det := by
  have hwc_Z :
      M.wcCriterionSelected S =
        Real.log
          (1 + (S.spatioTemporalMatrix nT)ᵀ * M.unweightedObsPropagatorOp *
            M.modCov * M.unweightedObsPropagatorOpᵀ *
            S.spatioTemporalMatrix nT).det := by
    have hsqrt_mul : CFC.sqrt M.modCov * CFC.sqrt M.modCov = M.modCov :=
      CFC.sqrt_mul_sqrt_self M.modCov M.posDef_modCov.posSemidef.nonneg
    have hsqrt_symm : (CFC.sqrt M.modCov)ᵀ = CFC.sqrt M.modCov := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M.modCov)).isHermitian.eq
    have hA_eq :
        M.precondObsMatrix * S.spatioTemporalMatrix nT =
          CFC.sqrt M.modCov * M.unweightedObsPropagatorOpᵀ * S.spatioTemporalMatrix nT := by
      simp only [precondObsMatrix_def, unweightedObsPropagatorOp_def, Matrix.transpose_mul,
        M.posDef_measCov.isSymm_invSqrt.eq, Matrix.mul_assoc]
    have hprod_eq :
        M.precondObsMatrix * S.spatioTemporalMatrix nT *
          (S.spatioTemporalMatrix nT)ᵀ * M.precondObsMatrixᵀ =
        (CFC.sqrt M.modCov * M.unweightedObsPropagatorOpᵀ * S.spatioTemporalMatrix nT) *
          (CFC.sqrt M.modCov * M.unweightedObsPropagatorOpᵀ * S.spatioTemporalMatrix nT)ᵀ := by
      rw [← hA_eq, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [M.wcCriterionSelected_def, hprod_eq, Matrix.det_one_add_mul_comm]
    congr 2
    calc 1 + (CFC.sqrt M.modCov * M.unweightedObsPropagatorOpᵀ * S.spatioTemporalMatrix nT)ᵀ *
            (CFC.sqrt M.modCov * M.unweightedObsPropagatorOpᵀ * S.spatioTemporalMatrix nT)
        = 1 + (S.spatioTemporalMatrix nT)ᵀ * M.unweightedObsPropagatorOp *
            (CFC.sqrt M.modCov * CFC.sqrt M.modCov) *
            M.unweightedObsPropagatorOpᵀ * S.spatioTemporalMatrix nT := by
          simp only [Matrix.transpose_mul, hsqrt_symm, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 + (S.spatioTemporalMatrix nT)ᵀ * M.unweightedObsPropagatorOp *
            M.modCov * M.unweightedObsPropagatorOpᵀ * S.spatioTemporalMatrix nT := by
          rw [hsqrt_mul]
  let ZS := (S.spatioTemporalMatrix nT)ᵀ * M.unweightedObsPropagatorOp
  set Mmat := ZS * M.modCov * ZSᵀ
  set Nmat := ZS * M.backgroundInitCov * ZSᵀ
  set Dmat := ZS * M.modelErrorZeroInitCov * ZSᵀ
  have hN_psd : Nmat.PosSemidef := by
    have h := M.posSemidef_backgroundInitCov.mul_mul_conjTranspose_same ZS
    simpa [Nmat, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hD_psd : Dmat.PosSemidef := by
    have h := M.posSemidef_modelErrorZeroInitCov.mul_mul_conjTranspose_same ZS
    simpa [Dmat, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hsplit : Mmat = Nmat + Dmat := by
    simp only [Mmat, Nmat, Dmat, M.modCov_eq_backgroundInitCov_add_modelErrorZeroInitCov,
      Matrix.mul_add, Matrix.add_mul]
  have hNM : Nmat ≤ Mmat := by
    rw [Matrix.le_iff, hsplit, add_sub_cancel_left]
    exact hD_psd
  have hsub_eq : Mmat - Nmat = Dmat := by
    rw [hsplit, add_sub_cancel_left]
  rw [hwc_Z, hnoise.scCriterionSelected_eq_log_det S]
  have hM_eq :
      (S.spatioTemporalMatrix nT)ᵀ * M.unweightedObsPropagatorOp *
        M.modCov * M.unweightedObsPropagatorOpᵀ * S.spatioTemporalMatrix nT = Mmat := by
    simp only [Mmat, ZS, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hN_eq :
      (S.spatioTemporalMatrix nT)ᵀ * M.unweightedObsPropagatorOp *
        M.backgroundInitCov * M.unweightedObsPropagatorOpᵀ * S.spatioTemporalMatrix nT = Nmat := by
    simp only [Nmat, ZS, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hD_eq :
      (S.spatioTemporalMatrix nT)ᵀ * M.unweightedObsPropagatorOp *
        M.modelErrorZeroInitCov * M.unweightedObsPropagatorOpᵀ *
        S.spatioTemporalMatrix nT = Dmat := by
    simp only [Dmat, ZS, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hM_eq, hN_eq, hD_eq]
  have hbound := hN_psd.log_det_one_add_sub_le hNM
  rwa [hsub_eq] at hbound

/-- Uniform (selection-independent) upper bound on `\phi_{\mathrm{EIG}}(S) -
\phi_{\mathrm{EIG}}^{\mathrm{SC}}(S)` (`3eig.tex` lines 402–410). -/
theorem IsHomoscedasticDiagNoise.wcCriterionSelected_sub_sc_le_uniform
    {M : LinearGaussianAssimilation nT dS ns} {σ : Fin (nT + 1) → ℝ}
    (hnoise : M.IsHomoscedasticDiagNoise σ) {k : ℕ} (S : SensorSelection ns k) :
    M.wcCriterionSelected S - M.scCriterionSelected S ≤
      Real.log
        (1 + M.unweightedObsPropagatorOp * M.modelErrorZeroInitCov *
          M.unweightedObsPropagatorOpᵀ).det := by
  have hD_psd :
      (M.unweightedObsPropagatorOp * M.modelErrorZeroInitCov *
        M.unweightedObsPropagatorOpᵀ).PosSemidef := by
    have h := M.posSemidef_modelErrorZeroInitCov.mul_mul_conjTranspose_same
      M.unweightedObsPropagatorOp
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hconj :=
    hD_psd.log_det_one_add_conj_le (U := (S.spatioTemporalMatrix nT)ᵀ)
      (by simpa only [Matrix.transpose_transpose] using
        S.spatioTemporalMatrix_mul_transpose_le_one nT)
  have hassoc :
      (S.spatioTemporalMatrix nT)ᵀ *
          (M.unweightedObsPropagatorOp * M.modelErrorZeroInitCov *
            M.unweightedObsPropagatorOpᵀ) *
          ((S.spatioTemporalMatrix nT)ᵀ)ᵀ =
        (S.spatioTemporalMatrix nT)ᵀ * M.unweightedObsPropagatorOp *
          M.modelErrorZeroInitCov * M.unweightedObsPropagatorOpᵀ *
          S.spatioTemporalMatrix nT := by
    simp only [Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hassoc] at hconj
  exact (hnoise.wcCriterionSelected_sub_sc_bounds S).2.trans hconj

/-- **Proposition 3.3**: if `S^*_{\mathrm{WC}}`
maximizes `\phi_{\mathrm{EIG}}(S)` and `S^*_{\mathrm{SC}}` maximizes
`\phi_{\mathrm{EIG}}^{\mathrm{SC}}(S)` over all `k`-sensor placements, then
`0 ≤ \phi_{\mathrm{EIG}}(S^*_{\mathrm{WC}}) - \phi_{\mathrm{EIG}}(S^*_{\mathrm{SC}}) ≤
\log\det(I + (I \otimes S^*_{\mathrm{WC}})^\top Z \mathrm{blkdiag}(0, \Gamma_Q) Z^\top
(I \otimes S^*_{\mathrm{WC}}))`. -/
theorem IsHomoscedasticDiagNoise.optimal_wcCriterionSelected_gap
    {M : LinearGaussianAssimilation nT dS ns} {σ : Fin (nT + 1) → ℝ}
    (hnoise : M.IsHomoscedasticDiagNoise σ) {k : ℕ} {S_wc S_sc : SensorSelection ns k}
    (hwc : ∀ S : SensorSelection ns k, M.wcCriterionSelected S ≤ M.wcCriterionSelected S_wc)
    (hsc : ∀ S : SensorSelection ns k, M.scCriterionSelected S ≤ M.scCriterionSelected S_sc) :
    0 ≤ M.wcCriterionSelected S_wc - M.wcCriterionSelected S_sc ∧
      M.wcCriterionSelected S_wc - M.wcCriterionSelected S_sc ≤
        Real.log
          (1 + (S_wc.spatioTemporalMatrix nT)ᵀ * M.unweightedObsPropagatorOp *
            M.modelErrorZeroInitCov * M.unweightedObsPropagatorOpᵀ *
            S_wc.spatioTemporalMatrix nT).det := by
  refine ⟨sub_nonneg.mpr (hwc S_sc), ?_⟩
  have h1 := (hnoise.wcCriterionSelected_sub_sc_bounds S_wc).2
  have h2 := hsc S_wc
  have h3 := (hnoise.wcCriterionSelected_sub_sc_bounds S_sc).1
  linarith

/-- Uniform design-independent upper bound on the optimal WC/SC sensor-placement gap
(`\label{proposition:SCandWCoptCriteriaGap}`, `3eig.tex` lines 399–410). -/
theorem IsHomoscedasticDiagNoise.optimal_wc_gap_le_uniform
    {M : LinearGaussianAssimilation nT dS ns} {σ : Fin (nT + 1) → ℝ}
    (hnoise : M.IsHomoscedasticDiagNoise σ) {k : ℕ} {S_wc S_sc : SensorSelection ns k}
    (hwc : ∀ S : SensorSelection ns k, M.wcCriterionSelected S ≤ M.wcCriterionSelected S_wc)
    (hsc : ∀ S : SensorSelection ns k, M.scCriterionSelected S ≤ M.scCriterionSelected S_sc) :
    0 ≤ M.wcCriterionSelected S_wc - M.wcCriterionSelected S_sc ∧
      M.wcCriterionSelected S_wc - M.wcCriterionSelected S_sc ≤
        Real.log
          (1 + M.unweightedObsPropagatorOp * M.modelErrorZeroInitCov *
            M.unweightedObsPropagatorOpᵀ).det := by
  refine ⟨sub_nonneg.mpr (hwc S_sc), ?_⟩
  have h1 := hnoise.wcCriterionSelected_sub_sc_le_uniform S_wc
  have h2 := hsc S_wc
  have h3 := (hnoise.wcCriterionSelected_sub_sc_bounds S_sc).1
  linarith

end LinearGaussianAssimilation

end Papers.arxiv_2502_00150

