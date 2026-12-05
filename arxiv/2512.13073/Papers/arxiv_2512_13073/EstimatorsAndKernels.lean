module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jocelyn Nembé, "Spectral Equivariance and
   Geometric Transport in Reproducing Kernel Hilbert Spaces: A Unified Framework for Orthogonal
   Polynomial and Kernel Estimation", arXiv:2512.13073 (v1), https://arxiv.org/abs/2512.13073.
   Original paper copyright (c) 2025 Jocelyn Nembé, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.KernelDensity
public import Papers.arxiv_2512_13073.SpectralEquivariance

/-!
# Orthogonal Series Estimators, Kernel Smoothing, and Bandwidth Transport

This module formalizes Section 5 and Section 6 of Jocelyn Nembé, *Spectral Equivariance and
Geometric Transport in Reproducing Kernel Hilbert Spaces: A Unified Framework for Orthogonal
Polynomial and Kernel Estimation* (`arXiv:2512.13073v1`):

1. **Orthogonal Series Estimators as Projections and Equivariance (`\label{sec:projection}`)**:
   - Sample-level Galerkin projection characterization
     `Papers.«arxiv-2512.13073».projectionEstimator_eq_iff_galerkin` and
     `Papers.«arxiv-2512.13073».linearComb_eq_projectionEstimator_iff_galerkin` identifying Čencov's
     empirical
     orthogonal series estimator with the unique finite-span Galerkin projection matching the
     empirical Fourier moments, complementing
     `Papers.«arxiv-2512.13073».spectralTruncation_eq_starProjection`.
   - Operator-level base and twin orthogonal series estimators
     `Papers.«arxiv-2512.13073».baseSpectralEstimator`
     and `Papers.«arxiv-2512.13073».twinSpectralEstimator` on `Lp ℝ 2 μ`, with unitary conjugation
     `Papers.«arxiv-2512.13073».twinSpectralEstimator_conj` and equivariance
     `Papers.«arxiv-2512.13073».twinSpectralEstimator_equivariance` ($\hat{f}_{g,K} = U_g
     \hat{f}_{e,K}$).
   - Sample-level Jacobian-weighted empirical Fourier coefficients
     `Papers.«arxiv-2512.13073».twinEmpiricalFourierCoeff` and estimator
     `Papers.«arxiv-2512.13073».twinProjectionEstimator`,
     satisfying exact sample transport equivariance
     `Papers.«arxiv-2512.13073».twinProjectionEstimator_smul_sample`
     and unweighted invariance `Papers.«arxiv-2512.13073».projectionEstimator_invariant_smul` under
     measure-preserving group actions.
2. **Bandwidth Group Action, Kernel Mean Embeddings, and Kernel Equivariance
   (`\label{sec:kernel}`)**:
   - Forward bandwidth dilation `Papers.«arxiv-2512.13073».bandwidthDilation` ($g_h \cdot x = h x$,
     $h > 0$) in
     `Papers.«arxiv-2512.13073».PosDilationGroup`, with Lebesgue Jacobian $h^{-1}$
     (`Papers.«arxiv-2512.13073».pushforwardJacobian_bandwidthDilation`), transported kernel
     $K_{g_h}(x, y) = h^{-1} K_e(x / h, y / h)$
     (`Papers.«arxiv-2512.13073».transportedKernel_bandwidthDilation_ae`), and convolution bridges
     (`Papers.«arxiv-2512.13073».convKernel`) to `ProbabilityTheory.scaledKernel` and
     `ProbabilityTheory.parzenRosenblattKDE`, alongside the inverse-dilation discrepancy witness
     `Papers.«arxiv-2512.13073».counterexample_inverse_dilation_bandwidth_jacobian`.
   - Spectral idempotence characterization `Papers.«arxiv-2512.13073».twinIntegralOp_idempotent_iff`
     ($T_g^2 = T_g
     \iff \forall k, \lambda_k \in \{0, 1\}$), concrete non-idempotence witness
     `Papers.«arxiv-2512.13073».counterexample_prop_parzen_not_idempotent` for strictly attenuated
     Gaussian
     Hermite eigenvalues $\lambda_k = 2^{-(k+1)} \in (0, 1)$, and the reproducing kernel Hilbert
     space empirical kernel mean embedding `Papers.«arxiv-2512.13073».rkhsMeanEmbedding`
     characterized as the
     unique Riesz representative of empirical averaging
     (`Papers.«arxiv-2512.13073».inner_rkhsMeanEmbedding`,
     `Papers.«arxiv-2512.13073».eq_rkhsMeanEmbedding_iff_forall_inner`).
   - Kernel smoothing equivariance on $L^2(\mu)$
     (`Papers.«arxiv-2512.13073».twinIntegralOp_equivariance`),
     pointwise RKHS equivariance for Jacobian-weighted kernel mean embeddings
     (`Papers.«arxiv-2512.13073».weightedRkhsMeanEmbedding`,
     `Papers.«arxiv-2512.13073».mercerSpaceTransportEquiv_rkhsMeanEmbedding`), and the bandwidth
     scaling law
     `Papers.«arxiv-2512.13073».parzenRosenblattKDE_bandwidth_smul` contrasted with fixed-sample
     $L^2$-vs-$L^1$
     scaling witnesses
     (`Papers.«arxiv-2512.13073».counterexample_parzenRosenblattKDE_fixed_sample_unitary`,
     `Papers.«arxiv-2512.13073».counterexample_parzenRosenblattKDE_unscaled_sample`).

## Main declarations

* `Papers.«arxiv-2512.13073».projectionEstimator_eq_iff_galerkin`,
  `Papers.«arxiv-2512.13073».linearComb_eq_projectionEstimator_of_galerkin`,
  `Papers.«arxiv-2512.13073».linearComb_eq_projectionEstimator_iff_galerkin`.
* `Papers.«arxiv-2512.13073».baseSpectralEstimator`,
  `Papers.«arxiv-2512.13073».twinSpectralEstimator`,
  `Papers.«arxiv-2512.13073».baseSpectralEstimator_eq_starProjection`,
  `Papers.«arxiv-2512.13073».twinSpectralEstimator_eq_starProjection`,
  `Papers.«arxiv-2512.13073».twinSpectralEstimator_conj`,
  `Papers.«arxiv-2512.13073».twinSpectralEstimator_equivariance`.
* `Papers.«arxiv-2512.13073».twinEmpiricalFourierCoeff`,
  `Papers.«arxiv-2512.13073».twinProjectionEstimator`,
  `Papers.«arxiv-2512.13073».twinEmpiricalFourierCoeff_smul_sample`,
  `Papers.«arxiv-2512.13073».twinProjectionEstimator_smul_sample`,
  `Papers.«arxiv-2512.13073».twinProjectionEstimator_const_one`,
  `Papers.«arxiv-2512.13073».projectionEstimator_invariant_smul`.
* `Papers.«arxiv-2512.13073».counterexample_inverse_dilation_bandwidth_jacobian`,
  `Papers.«arxiv-2512.13073».bandwidthDilation`,
  `Papers.«arxiv-2512.13073».pushforwardJacobian_bandwidthDilation`,
  `Papers.«arxiv-2512.13073».transportedKernel_bandwidthDilation_ae`,
  `Papers.«arxiv-2512.13073».convKernel`,
  `Papers.«arxiv-2512.13073».convKernel_div_eq_scaledKernel`,
  `Papers.«arxiv-2512.13073».transportedKernel_convKernel_ae`,
  `Papers.«arxiv-2512.13073».sum_convKernel_eq_parzenRosenblattKDE`.
* `Papers.«arxiv-2512.13073».twinIntegralOp_idempotent_iff`,
  `Papers.«arxiv-2512.13073».counterexample_prop_parzen_not_idempotent`,
  `Papers.«arxiv-2512.13073».exists_gaussianHermite_twinIntegralOp_not_idempotent`,
  `Papers.«arxiv-2512.13073».rkhsMeanEmbedding`,
  `Papers.«arxiv-2512.13073».inner_rkhsMeanEmbedding`,
  `Papers.«arxiv-2512.13073».eq_rkhsMeanEmbedding_iff_forall_inner`,
  `Papers.«arxiv-2512.13073».rkhsMeanEmbedding_eq_parzenRosenblattKDE`.
* `Papers.«arxiv-2512.13073».twinIntegralOp_equivariance`,
  `Papers.«arxiv-2512.13073».weightedRkhsMeanEmbedding`,
  `Papers.«arxiv-2512.13073».mercerSpaceTransportEquiv_rkhsMeanEmbedding`,
  `Papers.«arxiv-2512.13073».parzenRosenblattKDE_bandwidth_smul`,
  `Papers.«arxiv-2512.13073».parzenRosenblattKDE_bandwidth_unitary_smul`,
  `Papers.«arxiv-2512.13073».counterexample_parzenRosenblattKDE_fixed_sample_unitary`,
  `Papers.«arxiv-2512.13073».counterexample_parzenRosenblattKDE_unscaled_sample`.

## Source correspondence

* `\label{sec:projection}`, `\label{eq:estimator_base}`, `\label{prop:projection_base}`
  (Section 5.1, orthogonal series estimators as projections):
  `Papers.«arxiv-2512.13073».projectionEstimator_eq_iff_galerkin`,
  `Papers.«arxiv-2512.13073».linearComb_eq_projectionEstimator_of_galerkin`,
  `Papers.«arxiv-2512.13073».linearComb_eq_projectionEstimator_iff_galerkin`,
  `Papers.«arxiv-2512.13073».baseSpectralEstimator`,
  `Papers.«arxiv-2512.13073».baseSpectralEstimator_eq_starProjection`.
* `\label{thm:equivariance_estimators}` (Section 5.2, equivariance of orthogonal series estimators):
  `Papers.«arxiv-2512.13073».twinSpectralEstimator`,
  `Papers.«arxiv-2512.13073».twinSpectralEstimator_conj`,
  `Papers.«arxiv-2512.13073».twinSpectralEstimator_equivariance`,
  `Papers.«arxiv-2512.13073».twinEmpiricalFourierCoeff`,
  `Papers.«arxiv-2512.13073».twinProjectionEstimator`,
  `Papers.«arxiv-2512.13073».twinProjectionEstimator_smul_sample`,
  `Papers.«arxiv-2512.13073».projectionEstimator_invariant_smul`.
* `\label{sec:kernel}` (Section 6.1, bandwidth as a dilation group action):
  `Papers.«arxiv-2512.13073».counterexample_inverse_dilation_bandwidth_jacobian`,
  `Papers.«arxiv-2512.13073».bandwidthDilation`,
  `Papers.«arxiv-2512.13073».pushforwardJacobian_bandwidthDilation`,
  `Papers.«arxiv-2512.13073».transportedKernel_bandwidthDilation_ae`,
  `Papers.«arxiv-2512.13073».convKernel`,
  `Papers.«arxiv-2512.13073».convKernel_div_eq_scaledKernel`,
  `Papers.«arxiv-2512.13073».transportedKernel_convKernel_ae`,
  `Papers.«arxiv-2512.13073».sum_convKernel_eq_parzenRosenblattKDE`.
* `\label{prop:parzen}` (Section 6.1–6.2, Parzen–Rosenblatt smoothing, spectral attenuation, and
  RKHS Riesz representation):
  `Papers.«arxiv-2512.13073».twinIntegralOp_idempotent_iff`,
  `Papers.«arxiv-2512.13073».counterexample_prop_parzen_not_idempotent`,
  `Papers.«arxiv-2512.13073».exists_gaussianHermite_twinIntegralOp_not_idempotent`,
  `Papers.«arxiv-2512.13073».rkhsMeanEmbedding`,
  `Papers.«arxiv-2512.13073».rkhsMeanEmbedding_apply`,
  `Papers.«arxiv-2512.13073».inner_rkhsMeanEmbedding`,
  `Papers.«arxiv-2512.13073».eq_rkhsMeanEmbedding_iff_forall_inner`,
  `Papers.«arxiv-2512.13073».rkhsMeanEmbedding_eq_parzenRosenblattKDE`.
* `\label{thm:equivariance_kernel}` (Section 6.2, equivariance of kernel smoothing):
  `Papers.«arxiv-2512.13073».twinIntegralOp_equivariance`,
  `Papers.«arxiv-2512.13073».weightedRkhsMeanEmbedding`,
  `Papers.«arxiv-2512.13073».mercerSpaceTransportEquiv_rkhsMeanEmbedding`,
  `Papers.«arxiv-2512.13073».parzenRosenblattKDE_bandwidth_smul`,
  `Papers.«arxiv-2512.13073».parzenRosenblattKDE_bandwidth_unitary_smul`,
  `Papers.«arxiv-2512.13073».counterexample_parzenRosenblattKDE_fixed_sample_unitary`,
  `Papers.«arxiv-2512.13073».counterexample_parzenRosenblattKDE_unscaled_sample`.
-/

public section
noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Submodule
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2512_13073

/-! ### Section 1: Sample Galerkin Characterization and Spectral Estimator Equivariance -/

section GalerkinProjection

private lemma integral_linearComb_mul_basis_eq_coeff {ι E : Type*} [MeasurableSpace E]
    {μ : Measure E} {φ : ι → E → ℝ} {S : Finset ι}
    (horth : MeasureTheory.IsL2OrthonormalOn φ S μ) (c : ι → ℝ) {k : ι} (hk : k ∈ S) :
    ∫ y, (∑ j ∈ S, c j * φ j y) * φ k y ∂μ = c k := by
  have hint : ∀ j ∈ S, Integrable (fun y ↦ c j * (φ j y * φ k y)) μ := fun j hj ↦
    ((horth.memLp hj).integrable_mul (horth.memLp hk)).const_mul (c j)
  have hexp : (fun y ↦ (∑ j ∈ S, c j * φ j y) * φ k y) =
      fun y ↦ ∑ j ∈ S, c j * (φ j y * φ k y) := funext fun y ↦ by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_assoc (c j) (φ j y) (φ k y)
  rw [hexp, integral_finsetSum S hint]
  classical
  rw [Finset.sum_eq_single k
    (fun j hj hjk ↦ by rw [integral_const_mul, horth.integral_mul_of_ne hj hk hjk, mul_zero])
    (fun hkS ↦ (hkS hk).elim)]
  rw [integral_const_mul, show (fun y ↦ φ k y * φ k y) = fun y ↦ φ k y ^ 2 from
    funext fun y ↦ (sq (φ k y)).symm, horth.integral_sq hk, mul_one]

/-- **Sample-level Galerkin characterization of `MeasureTheory.projectionEstimator` (coefficient
form)**: under `IsL2OrthonormalOn φ (Finset.range (K + 1)) μ`, a finite expansion
`y ↦ ∑ j ∈ Finset.range (K + 1), c j * φ j y` has $L^2(\mu)$ inner products matching the empirical
Fourier moments `MeasureTheory.empiricalFourierCoeff φ X k` for all `k ≤ K` if and only if each
coefficient `c k` equals `MeasureTheory.empiricalFourierCoeff φ X k`. -/
theorem projectionEstimator_eq_iff_galerkin {κ E : Type*} [Fintype κ] [MeasurableSpace E]
    {μ : Measure E} {φ : ℕ → E → ℝ} {K : ℕ}
    (horth : MeasureTheory.IsL2OrthonormalOn φ (Finset.range (K + 1)) μ)
    (X : κ → E) (c : ℕ → ℝ) :
    (∀ k ∈ Finset.range (K + 1),
        ∫ y, (∑ j ∈ Finset.range (K + 1), c j * φ j y) * φ k y ∂μ =
          MeasureTheory.empiricalFourierCoeff φ X k) ↔
      ∀ k ∈ Finset.range (K + 1), c k = MeasureTheory.empiricalFourierCoeff φ X k := by
  refine ⟨fun hgal k hk ↦ ?_, fun hcoeff k hk ↦ ?_⟩
  · rw [← integral_linearComb_mul_basis_eq_coeff horth c hk]
    exact hgal k hk
  · rw [integral_linearComb_mul_basis_eq_coeff horth c hk, hcoeff k hk]

/-- Any finite expansion `y ↦ ∑ j ∈ Finset.range (K + 1), c j * φ j y` over an
$L^2(\mu)$-orthonormal system satisfying the empirical Galerkin equations coincides pointwise with
`MeasureTheory.projectionEstimator φ (Finset.range (K + 1)) X`. -/
theorem linearComb_eq_projectionEstimator_of_galerkin {κ E : Type*} [Fintype κ] [MeasurableSpace E]
    {μ : Measure E} {φ : ℕ → E → ℝ} {K : ℕ}
    (horth : MeasureTheory.IsL2OrthonormalOn φ (Finset.range (K + 1)) μ)
    (X : κ → E) {c : ℕ → ℝ}
    (hgal : ∀ k ∈ Finset.range (K + 1),
      ∫ y, (∑ j ∈ Finset.range (K + 1), c j * φ j y) * φ k y ∂μ =
        MeasureTheory.empiricalFourierCoeff φ X k) :
    (fun y ↦ ∑ j ∈ Finset.range (K + 1), c j * φ j y) =
      MeasureTheory.projectionEstimator φ (Finset.range (K + 1)) X := by
  have hc := (projectionEstimator_eq_iff_galerkin horth X c).mp hgal
  ext y; rw [MeasureTheory.projectionEstimator_apply]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hc j hj]

/-- **Sample-level Galerkin characterization of `MeasureTheory.projectionEstimator` (function
form)**: under `IsL2OrthonormalOn φ (Finset.range (K + 1)) μ`, a linear combination
`y ↦ ∑ j ∈ Finset.range (K + 1), c j * φ j y` equals
`MeasureTheory.projectionEstimator φ (Finset.range (K + 1)) X` if and only if it satisfies the
empirical Galerkin moment equations for all `k ∈ Finset.range (K + 1)`. -/
theorem linearComb_eq_projectionEstimator_iff_galerkin {κ E : Type*} [Fintype κ]
    [MeasurableSpace E] {μ : Measure E} {φ : ℕ → E → ℝ} {K : ℕ}
    (horth : MeasureTheory.IsL2OrthonormalOn φ (Finset.range (K + 1)) μ)
    (X : κ → E) (c : ℕ → ℝ) :
    (fun y ↦ ∑ j ∈ Finset.range (K + 1), c j * φ j y) =
        MeasureTheory.projectionEstimator φ (Finset.range (K + 1)) X ↔
      ∀ k ∈ Finset.range (K + 1),
        ∫ y, (∑ j ∈ Finset.range (K + 1), c j * φ j y) * φ k y ∂μ =
          MeasureTheory.empiricalFourierCoeff φ X k := by
  refine ⟨fun heq k hk ↦ ?_, linearComb_eq_projectionEstimator_of_galerkin horth X⟩
  have hfun : (fun y ↦ (∑ j ∈ Finset.range (K + 1), c j * φ j y) * φ k y) =
      fun y ↦ (∑ j ∈ Finset.range (K + 1), MeasureTheory.empiricalFourierCoeff φ X j * φ j y) *
        φ k y := funext fun y ↦ by
    have hy := congrFun heq y; rw [MeasureTheory.projectionEstimator_apply] at hy; rw [hy]
  rw [hfun,
    integral_linearComb_mul_basis_eq_coeff horth (MeasureTheory.empiricalFourierCoeff φ X) hk]

end GalerkinProjection

section SpectralEstimatorEquivariance

variable {G E : Type*} [Group G] [MeasurableSpace E] [MulAction G E] [MeasurableConstSMul G E]

/-- **Base orthogonal series spectral estimator** $\hat{f}_{e,K} = S_{e,K}(\hat{f}_{\mathrm{emp}})$
on `Lp ℝ 2 μ`, realized as the continuous linear truncation operator `spectralTruncation P K`. -/
def baseSpectralEstimator {μ : Measure E} (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (K : ℕ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  spectralTruncation P K

/-- Definitional unfolding of `Papers.«arxiv-2512.13073».baseSpectralEstimator`. -/
theorem baseSpectralEstimator_def {μ : Measure E} (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (K : ℕ) :
    baseSpectralEstimator P K = spectralTruncation P K := by rfl

@[simp, grind =]
theorem baseSpectralEstimator_apply {μ : Measure E} (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (K : ℕ)
    (f_emp : Lp ℝ 2 μ) :
    baseSpectralEstimator P K f_emp = ∑ k ∈ Finset.range (K + 1), ⟪P k, f_emp⟫_ℝ • P k := by
  rw [baseSpectralEstimator_def, spectralTruncation_apply]

/-- Orthogonal projection property of `baseSpectralEstimator` onto `finiteEigenSpan P K`. -/
theorem baseSpectralEstimator_eq_starProjection {μ : Measure E} (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ))
    (K : ℕ) (f_emp : Lp ℝ 2 μ) :
    baseSpectralEstimator P K f_emp = (finiteEigenSpan P K).starProjection f_emp := by
  rw [baseSpectralEstimator_def, spectralTruncation_eq_starProjection]

/-- **Twin orthogonal series spectral estimator**
$\hat{f}_{g,K} = S_{g,K}(\hat{f}_{\mathrm{emp}}^{(g)})$ on `Lp ℝ 2 μ`, projecting onto the
transported eigen-subspace spanned by `transportedBasis P g`. -/
def twinSpectralEstimator {μ : Measure E} [SigmaFinite μ] [IsSMulQuasiInvariant G E μ]
    (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (g : G) (K : ℕ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  spectralTruncation (transportedBasis P g) K

/-- Definitional unfolding of `Papers.«arxiv-2512.13073».twinSpectralEstimator`. -/
theorem twinSpectralEstimator_def {μ : Measure E} [SigmaFinite μ] [IsSMulQuasiInvariant G E μ]
    (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (g : G) (K : ℕ) :
    twinSpectralEstimator P g K = spectralTruncation (transportedBasis P g) K := by rfl

@[simp, grind =]
theorem twinSpectralEstimator_apply {μ : Measure E} [SigmaFinite μ] [IsSMulQuasiInvariant G E μ]
    (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (g : G) (K : ℕ) (f_emp_g : Lp ℝ 2 μ) :
    twinSpectralEstimator P g K f_emp_g =
      ∑ k ∈ Finset.range (K + 1),
        ⟪twinTransportOp μ g (P k), f_emp_g⟫_ℝ • twinTransportOp μ g (P k) := by
  rw [twinSpectralEstimator_def, spectralTruncation_apply]
  simp only [transportedBasis_apply]

/-- Orthogonal projection property of `twinSpectralEstimator` onto
`finiteEigenSpan (transportedBasis P g) K`. -/
theorem twinSpectralEstimator_eq_starProjection {μ : Measure E} [SigmaFinite μ]
    [IsSMulQuasiInvariant G E μ] (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (g : G) (K : ℕ)
    (f_emp_g : Lp ℝ 2 μ) :
    twinSpectralEstimator P g K f_emp_g =
      (finiteEigenSpan (transportedBasis P g) K).starProjection f_emp_g := by
  rw [twinSpectralEstimator_def, spectralTruncation_eq_starProjection]

/-- **Unitary conjugation of spectral estimators**: as continuous linear operators on `Lp ℝ 2 μ`,
`twinSpectralEstimator P g K = U_g ∘L baseSpectralEstimator P K ∘L U_g⁻¹`. -/
theorem twinSpectralEstimator_conj {μ : Measure E} [SigmaFinite μ] [IsSMulQuasiInvariant G E μ]
    (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (g : G) (K : ℕ) :
    twinSpectralEstimator P g K =
      twinTransportCLM μ g ∘L baseSpectralEstimator P K ∘L twinTransportCLM μ g⁻¹ := by
  rw [twinSpectralEstimator_def, baseSpectralEstimator_def, spectralTruncation_transportedBasis]

/-- **Equivariance of orthogonal series spectral estimators**: transporting the empirical
$L^2(\mu)$ input via `twinTransportOp μ g` commutes with finite-rank spectral estimation,
$\hat{f}_{g,K}(U_g f_{\mathrm{emp}}) = U_g(\hat{f}_{e,K}(f_{\mathrm{emp}}))$. -/
theorem twinSpectralEstimator_equivariance {μ : Measure E} [SigmaFinite μ]
    [IsSMulQuasiInvariant G E μ] (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (g : G) (K : ℕ)
    (f_emp : Lp ℝ 2 μ) :
    twinSpectralEstimator P g K (twinTransportOp μ g f_emp) =
      twinTransportOp μ g (baseSpectralEstimator P K f_emp) := by
  rw [twinSpectralEstimator_def, baseSpectralEstimator_def,
    spectralTruncation_transportedBasis_transport]

end SpectralEstimatorEquivariance

section SampleLevelEquivariance

/-- Jacobian-corrected empirical Fourier coefficient
$|\kappa|^{-1} \sum_{i \in \kappa} J(Y_i)^{-1/2} \varphi_k^{(g)}(Y_i)$ for a finite sample
`Y : κ → E` in a twin space with Jacobian weight `J : E → ℝ`. -/
def twinEmpiricalFourierCoeff {κ E : Type*} [Fintype κ] (J : E → ℝ) (φ_g : ℕ → E → ℝ)
    (Y : κ → E) (k : ℕ) : ℝ :=
  ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, (Real.sqrt (J (Y i)))⁻¹ * φ_g k (Y i)

/-- Definitional unfolding of `Papers.«arxiv-2512.13073».twinEmpiricalFourierCoeff`. -/
theorem twinEmpiricalFourierCoeff_def {κ E : Type*} [Fintype κ] (J : E → ℝ) (φ_g : ℕ → E → ℝ)
    (Y : κ → E) :
    twinEmpiricalFourierCoeff J φ_g Y =
      fun k ↦ ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, (Real.sqrt (J (Y i)))⁻¹ * φ_g k (Y i) := by rfl

@[simp, grind =]
theorem twinEmpiricalFourierCoeff_apply {κ E : Type*} [Fintype κ] (J : E → ℝ) (φ_g : ℕ → E → ℝ)
    (Y : κ → E) (k : ℕ) :
    twinEmpiricalFourierCoeff J φ_g Y k =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, (Real.sqrt (J (Y i)))⁻¹ * φ_g k (Y i) := by rfl

/-- Jacobian-corrected sample orthogonal series estimator
$\sum_{k=0}^{K} \hat{\theta}_k^{(g)} \varphi_k^{(g)}(y)$ built from
`twinEmpiricalFourierCoeff`. -/
def twinProjectionEstimator {κ E : Type*} [Fintype κ] (J : E → ℝ) (φ_g : ℕ → E → ℝ)
    (K : ℕ) (Y : κ → E) (y : E) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), twinEmpiricalFourierCoeff J φ_g Y k * φ_g k y

/-- Definitional unfolding of `Papers.«arxiv-2512.13073».twinProjectionEstimator`. -/
theorem twinProjectionEstimator_def {κ E : Type*} [Fintype κ] (J : E → ℝ) (φ_g : ℕ → E → ℝ)
    (K : ℕ) (Y : κ → E) :
    twinProjectionEstimator J φ_g K Y =
      fun y ↦ ∑ k ∈ Finset.range (K + 1), twinEmpiricalFourierCoeff J φ_g Y k * φ_g k y := by rfl

@[simp, grind =]
theorem twinProjectionEstimator_apply {κ E : Type*} [Fintype κ] (J : E → ℝ) (φ_g : ℕ → E → ℝ)
    (K : ℕ) (Y : κ → E) (y : E) :
    twinProjectionEstimator J φ_g K Y y =
      ∑ k ∈ Finset.range (K + 1), twinEmpiricalFourierCoeff J φ_g Y k * φ_g k y := by rfl

/-- Under a group action with positive Jacobian values `0 < J (g • X i)` at the transported sample
points and transported basis functions `φ_g k y = √(J y) * φ k (g⁻¹ • y)`, the Jacobian-corrected
empirical Fourier coefficients on `fun i ↦ g • X i` equal the base empirical Fourier coefficients
on `X`. -/
theorem twinEmpiricalFourierCoeff_smul_sample {G κ E : Type*} [Group G] [MulAction G E]
    [Fintype κ] {J : E → ℝ} {φ φ_g : ℕ → E → ℝ} {g : G} {X : κ → E}
    (hφ : ∀ k y, φ_g k y = Real.sqrt (J y) * φ k (g⁻¹ • y))
    (hJ : ∀ i, 0 < J (g • X i)) (k : ℕ) :
    twinEmpiricalFourierCoeff J φ_g (fun i ↦ g • X i) k =
      MeasureTheory.empiricalFourierCoeff φ X k := by
  rw [twinEmpiricalFourierCoeff_apply, MeasureTheory.empiricalFourierCoeff_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hφ k (g • X i), inv_smul_smul, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (hJ i)).ne']

/-- **Sample-level equivariance of orthogonal series projection estimators**: when
`φ_g k y = √(J y) * φ k (g⁻¹ • y)` and `0 < J (g • X i)` for every observation `i`, evaluating
`twinProjectionEstimator` on the transported sample `fun i ↦ g • X i` recovers the unitary
pointwise transport `√(J y) * projectionEstimator φ (Finset.range (K + 1)) X (g⁻¹ • y)`. -/
theorem twinProjectionEstimator_smul_sample {G κ E : Type*} [Group G] [MulAction G E]
    [Fintype κ] {J : E → ℝ} {φ φ_g : ℕ → E → ℝ} {g : G} (K : ℕ) {X : κ → E}
    (hφ : ∀ k y, φ_g k y = Real.sqrt (J y) * φ k (g⁻¹ • y))
    (hJ : ∀ i, 0 < J (g • X i)) (y : E) :
    twinProjectionEstimator J φ_g K (fun i ↦ g • X i) y =
      Real.sqrt (J y) * MeasureTheory.projectionEstimator φ (Finset.range (K + 1)) X (g⁻¹ • y) := by
  rw [twinProjectionEstimator_apply, MeasureTheory.projectionEstimator_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [twinEmpiricalFourierCoeff_smul_sample hφ hJ k, hφ k y]
  ring

/-- For unit Jacobian `J = fun _ ↦ 1` (measure-preserving actions), `twinProjectionEstimator`
reduces directly to Čencov's unweighted `MeasureTheory.projectionEstimator`. -/
theorem twinProjectionEstimator_const_one {κ E : Type*} [Fintype κ] (φ_g : ℕ → E → ℝ) (K : ℕ)
    (Y : κ → E) (y : E) :
    twinProjectionEstimator (fun _ ↦ 1) φ_g K Y y =
      MeasureTheory.projectionEstimator φ_g (Finset.range (K + 1)) Y y := by
  rw [twinProjectionEstimator_apply, MeasureTheory.projectionEstimator_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [twinEmpiricalFourierCoeff_apply, MeasureTheory.empiricalFourierCoeff_apply, Real.sqrt_one,
    inv_one]
  simp only [one_mul]

/-- **Unweighted sample equivariance under measure-preserving actions (`J ≡ 1`)**: transporting the
basis by precomposition `fun k z ↦ φ k (g⁻¹ • z)` and the sample by `fun i ↦ g • X i` transforms
`MeasureTheory.projectionEstimator` by precomposition with `g⁻¹ • ·`. -/
theorem projectionEstimator_invariant_smul {G κ E : Type*} [Group G] [MulAction G E] [Fintype κ]
    (φ : ℕ → E → ℝ) (g : G) (K : ℕ) (X : κ → E) (y : E) :
    MeasureTheory.projectionEstimator (fun k z ↦ φ k (g⁻¹ • z)) (Finset.range (K + 1))
        (fun i ↦ g • X i) y =
      MeasureTheory.projectionEstimator φ (Finset.range (K + 1)) X (g⁻¹ • y) := by
  have h := twinProjectionEstimator_smul_sample (J := fun _ ↦ 1) (φ := φ)
    (φ_g := fun k z ↦ φ k (g⁻¹ • z)) (g := g) K (X := X)
    (fun _ _ ↦ by rw [Real.sqrt_one, one_mul]) (fun _ ↦ one_pos) y
  rwa [twinProjectionEstimator_const_one, Real.sqrt_one, one_mul] at h

end SampleLevelEquivariance

/-! ### Section 2: Bandwidth Group Action, Erratum Counterexample, and Convolution Bridge -/

section BandwidthAction

/-- **Inverse-dilation bandwidth discrepancy witness**: for `h = 2`, the contraction map
`x ↦ x / 2` corresponds to `g_inv := PosDilationGroup.mk 2⁻¹ _`, whose forward pushforward
Jacobian with respect to Lebesgue `volume` on `ℝ` is `2` almost everywhere (hence NOT `2⁻¹` a.e.)
and whose `MeasureTheory.transportedKernel` evaluates almost everywhere to
`2 * K_e (2 * x) (2 * y)` rather than `2⁻¹ * K_e (x / 2) (y / 2)` (refuted explicitly on the
square-integrable Gaussian kernel `K_e x y = exp (-(x ^ 2 + y ^ 2))`). -/
theorem counterexample_inverse_dilation_bandwidth_jacobian :
    let g_inv : PosDilationGroup := ⟨2⁻¹, by norm_num⟩
    let K_gauss : ℝ → ℝ → ℝ := fun x y ↦ Real.exp (-(x ^ 2 + y ^ 2))
    (∀ x : ℝ, g_inv • x = x / 2) ∧
      (MeasureTheory.pushforwardJacobian (volume : Measure ℝ) g_inv =ᵐ[volume]
        fun _ ↦ (2 : ℝ)) ∧
      ¬ (MeasureTheory.pushforwardJacobian (volume : Measure ℝ) g_inv =ᵐ[volume]
        fun _ ↦ (2 : ℝ)⁻¹) ∧
      (∀ K_e : ℝ → ℝ → ℝ,
        ∀ᵐ z : ℝ × ℝ ∂((volume : Measure ℝ).prod volume),
          MeasureTheory.transportedKernel (volume : Measure ℝ) g_inv K_e z.1 z.2 =
            2 * K_e (2 * z.1) (2 * z.2)) ∧
      MemLp (Function.uncurry K_gauss) 2 ((volume : Measure ℝ).prod volume) ∧
      ¬ (∀ᵐ z : ℝ × ℝ ∂((volume : Measure ℝ).prod volume),
        MeasureTheory.transportedKernel (volume : Measure ℝ) g_inv K_gauss z.1 z.2 =
          2⁻¹ * K_gauss (z.1 / 2) (z.2 / 2)) := by
  intro g_inv K_gauss
  have hsmul : ∀ x : ℝ, g_inv • x = x / 2 := fun x ↦ by
    rw [PosDilationGroup.smul_apply]
    change 2⁻¹ * x = x / 2
    ring
  have hjac : MeasureTheory.pushforwardJacobian (volume : Measure ℝ) g_inv =ᵐ[volume]
      fun _ ↦ (2 : ℝ) := by
    filter_upwards [pushforwardJacobian_posDilationGroup_volume g_inv] with x hx
    rw [hx]
    change (2⁻¹ : ℝ)⁻¹ = 2
    norm_num
  have hjac_ne : ¬ (MeasureTheory.pushforwardJacobian (volume : Measure ℝ) g_inv =ᵐ[volume]
      fun _ ↦ (2 : ℝ)⁻¹) := fun hbad ↦ by
    have hae : (fun _ : ℝ ↦ (2 : ℝ)) =ᵐ[volume] fun _ ↦ (2 : ℝ)⁻¹ := hjac.symm.trans hbad
    have hpos : (0 : ℝ≥0∞) < (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1) := by
      rw [Real.volume_Ioo]; norm_num
    have hzero : (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1) = 0 :=
      measure_mono_null (fun _ _ ↦ by norm_num) (mem_ae_iff.mp hae)
    exact hpos.ne' hzero
  have htrans : ∀ K_e : ℝ → ℝ → ℝ,
      ∀ᵐ z : ℝ × ℝ ∂((volume : Measure ℝ).prod volume),
        MeasureTheory.transportedKernel (volume : Measure ℝ) g_inv K_e z.1 z.2 =
          2 * K_e (2 * z.1) (2 * z.2) := fun K_e ↦ by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hjac,
      Measure.quasiMeasurePreserving_snd.ae_eq_comp hjac] with z hz₁ hz₂
    dsimp only [Function.comp_def] at hz₁ hz₂
    rw [MeasureTheory.transportedKernel_apply, hz₁, hz₂, smul_eq_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hinv : ∀ u : ℝ, g_inv⁻¹ • u = 2 * u := fun u ↦ by
      rw [PosDilationGroup.smul_apply, PosDilationGroup.scale_inv]
      change (2⁻¹ : ℝ)⁻¹ * u = 2 * u; ring
    rw [hinv z.1, hinv z.2]
  have hgauss_1d : MemLp (fun x : ℝ ↦ Real.exp (-(x ^ 2))) 2 (volume : Measure ℝ) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    refine (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).congr (.of_forall fun x ↦ ?_)
    dsimp only; rw [← Real.exp_nat_mul]; congr 1; ring
  have hK_mem : MemLp (Function.uncurry K_gauss) 2 ((volume : Measure ℝ).prod volume) := by
    refine (memLp_outer (hgauss_1d.toLp _) (hgauss_1d.toLp _)).ae_eq ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hgauss_1d.coeFn_toLp,
      Measure.quasiMeasurePreserving_snd.ae_eq_comp hgauss_1d.coeFn_toLp] with z hz₁ hz₂
    dsimp only [Function.comp_def, K_gauss, Function.uncurry] at hz₁ hz₂ ⊢
    rw [hz₁, hz₂, ← Real.exp_add, neg_add]
  have hK_not : ¬ (∀ᵐ z : ℝ × ℝ ∂((volume : Measure ℝ).prod volume),
      MeasureTheory.transportedKernel (volume : Measure ℝ) g_inv K_gauss z.1 z.2 =
        2⁻¹ * K_gauss (z.1 / 2) (z.2 / 2)) := fun hbad ↦ by
    let box : Set (ℝ × ℝ) := Set.Ioo (-4⁻¹ : ℝ) 4⁻¹ ×ˢ Set.Ioo (-4⁻¹ : ℝ) 4⁻¹
    have hbox_pos : 0 < ((volume : Measure ℝ).prod volume) box := by
      rw [Measure.prod_prod, Real.volume_Ioo]
      norm_num
    have hmem_box : ∃ z ∈ box,
        2 * K_gauss (2 * z.1) (2 * z.2) = 2⁻¹ * K_gauss (z.1 / 2) (z.2 / 2) := by
      have hae_eq : ∀ᵐ z : ℝ × ℝ ∂((volume : Measure ℝ).prod volume),
          2 * K_gauss (2 * z.1) (2 * z.2) = 2⁻¹ * K_gauss (z.1 / 2) (z.2 / 2) := by
        filter_upwards [htrans K_gauss, hbad] with z hz₁ hz₂
        exact hz₁.symm.trans hz₂
      by_contra hnone
      push Not at hnone
      have hsub : box ⊆ {z : ℝ × ℝ |
          2 * K_gauss (2 * z.1) (2 * z.2) ≠ 2⁻¹ * K_gauss (z.1 / 2) (z.2 / 2)} :=
        fun z hz ↦ hnone z hz
      have hzero : ((volume : Measure ℝ).prod volume) box = 0 :=
        measure_mono_null hsub (mem_ae_iff.mp hae_eq)
      exact hbox_pos.ne' hzero
    rcases hmem_box with ⟨⟨x, y⟩, ⟨hx, hy⟩, heq⟩
    dsimp only [K_gauss] at heq
    have hx2 : x ^ 2 < 16⁻¹ := by nlinarith [hx.1, hx.2]
    have hy2 : y ^ 2 < 16⁻¹ := by nlinarith [hy.1, hy.2]
    have hexp_gt : (2⁻¹ : ℝ) < Real.exp (-((2 * x) ^ 2 + (2 * y) ^ 2)) := by
      have h1 := Real.add_one_le_exp (-((2 * x) ^ 2 + (2 * y) ^ 2))
      nlinarith
    have hexp_le : Real.exp (-((x / 2) ^ 2 + (y / 2) ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x / 2), sq_nonneg (y / 2)])
    nlinarith
  exact ⟨hsmul, hjac, hjac_ne, htrans, hK_mem, hK_not⟩

/-- **Forward bandwidth dilation** $g_h \in \mathrm{PosDilationGroup}$ ($g_h \cdot x = h x$) for
bandwidth $h > 0$, whose inverse $g_h^{-1} \cdot x = x / h$ and Lebesgue Jacobian $J_{g_h} = h^{-1}$
generate classical kernel bandwidth rescaling. -/
def bandwidthDilation (h : ℝ) (hh : 0 < h) : PosDilationGroup :=
  ⟨h, hh⟩

/-- Definitional unfolding of `Papers.«arxiv-2512.13073».bandwidthDilation`. -/
theorem bandwidthDilation_def (h : ℝ) (hh : 0 < h) :
    bandwidthDilation h hh = ⟨h, hh⟩ := by rfl

@[simp, grind =]
theorem scale_bandwidthDilation (h : ℝ) (hh : 0 < h) :
    (bandwidthDilation h hh).scale = h := by rfl

/-- Action formula `bandwidthDilation h hh • x = h * x` on `ℝ`. -/
@[grind =]
theorem bandwidthDilation_smul (h : ℝ) (hh : 0 < h) (x : ℝ) :
    bandwidthDilation h hh • x = h * x := by rfl

/-- Inverse action formula `(bandwidthDilation h hh)⁻¹ • x = x / h` on `ℝ`. -/
theorem inv_bandwidthDilation_smul (h : ℝ) (hh : 0 < h) (x : ℝ) :
    (bandwidthDilation h hh)⁻¹ • x = x / h := by
  rw [PosDilationGroup.smul_apply, PosDilationGroup.scale_inv, scale_bandwidthDilation,
    div_eq_inv_mul]

/-- The forward pushforward Jacobian of Lebesgue `volume` on `ℝ` under `bandwidthDilation h hh`
equals `h⁻¹` almost everywhere. -/
theorem pushforwardJacobian_bandwidthDilation {h : ℝ} (hh : 0 < h) :
    MeasureTheory.pushforwardJacobian (volume : Measure ℝ) (bandwidthDilation h hh) =ᵐ[volume]
      fun _ ↦ h⁻¹ :=
  pushforwardJacobian_posDilationGroup_volume (bandwidthDilation h hh)

/-- **Repaired bandwidth kernel transport formula**: under `bandwidthDilation h hh` ($h > 0$),
`MeasureTheory.transportedKernel` on `(ℝ, volume)` evaluates `(volume.prod volume)`-almost
everywhere to $h^{-1} K_e(x / h, y / h)$. -/
theorem transportedKernel_bandwidthDilation_ae {h : ℝ} (hh : 0 < h) (K_e : ℝ → ℝ → ℝ) :
    ∀ᵐ z : ℝ × ℝ ∂((volume : Measure ℝ).prod volume),
      MeasureTheory.transportedKernel (volume : Measure ℝ) (bandwidthDilation h hh) K_e z.1 z.2 =
        h⁻¹ * K_e (z.1 / h) (z.2 / h) := by
  have hjac := pushforwardJacobian_bandwidthDilation hh
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hjac,
    Measure.quasiMeasurePreserving_snd.ae_eq_comp hjac] with z hz₁ hz₂
  dsimp only [Function.comp_def] at hz₁ hz₂
  rw [MeasureTheory.transportedKernel_apply, hz₁, hz₂, smul_eq_mul,
    Real.mul_self_sqrt (inv_nonneg.mpr hh.le), inv_bandwidthDilation_smul,
    inv_bandwidthDilation_smul]

/-- Translation-invariant bivariate convolution kernel `convKernel W x y = W (x - y)` associated
with a univariate window `W : ℝ → ℝ`. -/
def convKernel (W : ℝ → ℝ) (x y : ℝ) : ℝ :=
  W (x - y)

/-- Definitional unfolding of `Papers.«arxiv-2512.13073».convKernel`. -/
theorem convKernel_def (W : ℝ → ℝ) :
    convKernel W = fun x y ↦ W (x - y) := by rfl

@[simp, grind =]
theorem convKernel_apply (W : ℝ → ℝ) (x y : ℝ) :
    convKernel W x y = W (x - y) := by rfl

/-- Pointwise bridge identifying the bandwidth-transported convolution kernel
`h⁻¹ * convKernel W (x / h) (y / h)` with `ProbabilityTheory.scaledKernel W h (x - y)`. -/
theorem convKernel_div_eq_scaledKernel (W : ℝ → ℝ) (h x y : ℝ) :
    h⁻¹ * convKernel W (x / h) (y / h) = ProbabilityTheory.scaledKernel W h (x - y) := by
  rw [convKernel_apply, ProbabilityTheory.scaledKernel_apply, sub_div]

/-- Almost-everywhere identification of `MeasureTheory.transportedKernel` of `convKernel W` under
`bandwidthDilation h hh` with `ProbabilityTheory.scaledKernel W h (z.1 - z.2)`. -/
theorem transportedKernel_convKernel_ae (W : ℝ → ℝ) {h : ℝ} (hh : 0 < h) :
    ∀ᵐ z : ℝ × ℝ ∂((volume : Measure ℝ).prod volume),
      MeasureTheory.transportedKernel (volume : Measure ℝ) (bandwidthDilation h hh)
          (convKernel W) z.1 z.2 =
        ProbabilityTheory.scaledKernel W h (z.1 - z.2) := by
  filter_upwards [transportedKernel_bandwidthDilation_ae hh (convKernel W)] with z hz
  rw [hz, convKernel_div_eq_scaledKernel]

/-- Empirical average of the bandwidth-transported convolution kernel recovers the classical
`ProbabilityTheory.parzenRosenblattKDE`. -/
theorem sum_convKernel_eq_parzenRosenblattKDE {κ : Type*} [Fintype κ] (W : ℝ → ℝ) (h : ℝ)
    (X : κ → ℝ) (x : ℝ) :
    ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, h⁻¹ * convKernel W (x / h) (X i / h) =
      ProbabilityTheory.parzenRosenblattKDE W h X x := by
  rw [ProbabilityTheory.parzenRosenblattKDE_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ convKernel_div_eq_scaledKernel W h x (X i)

end BandwidthAction

/-! ### Section 3: Spectral Attenuation vs Orthogonal Projection and RKHS Mean Embeddings -/

section SpectralAttenuationAndRKHS

/-- **Idempotence / orthogonal-projection characterization of `twinIntegralOp` on `L²(μ)`**:
for a base kernel `K_e` with Mercer expansion `mercerKernelLp P lam` (`∑' k, (lam k) ^ 2 < ∞`),
the self-adjoint transported integral operator `twinIntegralOp μ g K_e hK` satisfies
$T_g \circ T_g = T_g$ if and only if every eigenvalue satisfies $\lambda_k \in \{0, 1\}$. -/
theorem twinIntegralOp_idempotent_iff {G E : Type*} [Group G] [MeasurableSpace E]
    [MulAction G E] [MeasurableConstSMul G E] {μ : Measure E} [SigmaFinite μ]
    [IsSMulQuasiInvariant G E μ] (g : G) {K_e : E → E → ℝ}
    (hK : MemLp (Function.uncurry K_e) 2 (μ.prod μ))
    {P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)} {lam : ℕ → ℝ}
    (hlam : Summable (fun k ↦ (lam k) ^ 2))
    (hmercer : hK.toLp (Function.uncurry K_e) = mercerKernelLp P lam) :
    twinIntegralOp μ g K_e hK ∘L twinIntegralOp μ g K_e hK = twinIntegralOp μ g K_e hK ↔
      ∀ k, lam k = 0 ∨ lam k = 1 := by
  let T := twinIntegralOp μ g K_e hK
  have heig : ∀ k, T (transportedBasis P g k) = lam k • transportedBasis P g k := fun k ↦
    twinIntegralOp_apply_transportedBasis g hK P (hsIntegralOp_apply_basis hK hlam hmercer k)
  refine ⟨fun hidem k ↦ ?_, fun h01 ↦ ContinuousLinearMap.ext fun f ↦ ?_⟩
  · have hk := congrArg (fun S : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ ↦ S (transportedBasis P g k)) hidem
    dsimp only [ContinuousLinearMap.comp_apply] at hk
    rw [heig k, map_smul, heig k, smul_smul, ← sq] at hk
    have hsq : (lam k) ^ 2 = lam k :=
      smul_left_injective ℝ ((orthonormal_transportedBasis P g).ne_zero k) hk
    have hmul : lam k * (lam k - 1) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).imp_right sub_eq_zero.mp
  · have hsum : HasSum (fun k ↦ (lam k * ⟪transportedBasis P g k, f⟫_ℝ) • transportedBasis P g k)
        (T f) := hasSum_twinIntegralOp_apply g hK hlam hmercer f
    have hsum2 : HasSum
        (fun k ↦ T ((lam k * ⟪transportedBasis P g k, f⟫_ℝ) • transportedBasis P g k))
        (T (T f)) := hsum.mapL T
    refine (hsum2.congr_fun fun k ↦ ?_).unique hsum
    rw [map_smul, heig k, smul_smul]
    congr 1
    rcases h01 k with hk | hk <;> simp [hk]

private lemma summable_sq_geometric_half_succ :
    Summable (fun k : ℕ ↦ ((2⁻¹ : ℝ) ^ (k + 1)) ^ 2) := by
  refine ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 4⁻¹)
    (by norm_num : (4⁻¹ : ℝ) < 1)).mul_left (4⁻¹ : ℝ)).congr fun k ↦ ?_
  calc (4⁻¹ : ℝ) * (4⁻¹ : ℝ) ^ k
      = (4⁻¹ : ℝ) ^ (k + 1) := by rw [pow_succ']
    _ = ((2⁻¹ : ℝ) ^ (k + 1)) ^ 2 := by
        rw [← pow_mul, mul_comm (k + 1) 2, pow_mul]
        norm_num

/-- **Counterexample to $L^2(\mu)$ idempotence under soft spectral attenuation**: on
`(ℝ, gaussianReal 0 1)` with the Hermite basis `TauCeti.gaussianHermiteHilbertBasis ℝ` and strictly
attenuated geometric eigenvalues `lam k = (2⁻¹) ^ (k + 1)` (`lam 0 = 1 / 2 ∈ (0, 1)`),
`twinIntegralOp` is NOT idempotent ($T_g \circ T_g \neq T_g$), hence is not an orthogonal
projection in $L^2(\gamma)$. -/
theorem counterexample_prop_parzen_not_idempotent {G : Type*} [Group G] [MulAction G ℝ]
    [MeasurableConstSMul G ℝ] [IsSMulQuasiInvariant G ℝ (gaussianReal 0 1)] (g : G)
    {K_e : ℝ → ℝ → ℝ}
    (hK : MemLp (Function.uncurry K_e) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)))
    (hmercer :
      hK.toLp (Function.uncurry K_e) =
        mercerKernelLp (TauCeti.gaussianHermiteHilbertBasis ℝ)
          (fun k ↦ (2⁻¹ : ℝ) ^ (k + 1))) :
    twinIntegralOp (gaussianReal 0 1) g K_e hK ∘L
        twinIntegralOp (gaussianReal 0 1) g K_e hK ≠
      twinIntegralOp (gaussianReal 0 1) g K_e hK := by
  intro hidem
  have h0 :=
    (twinIntegralOp_idempotent_iff g hK summable_sq_geometric_half_succ hmercer).mp hidem 0
  norm_num at h0

/-- Concrete joint inhabitation witness on `(ℝ, gaussianReal 0 1)` under `PosDilationGroup`: for
every positive dilation `g : PosDilationGroup`, there exists a positive Hilbert–Schmidt kernel
`K_e` with geometric Hermite eigenvalues `lam k = (2⁻¹) ^ (k + 1)` whose transported integral
operator `twinIntegralOp` is compact and positive yet strictly non-idempotent. -/
theorem exists_gaussianHermite_twinIntegralOp_not_idempotent (g : PosDilationGroup) :
    ∃ (K_e : ℝ → ℝ → ℝ)
      (hK : MemLp (Function.uncurry K_e) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1))),
      hK.toLp (Function.uncurry K_e) =
          mercerKernelLp (TauCeti.gaussianHermiteHilbertBasis ℝ)
            (fun k ↦ (2⁻¹ : ℝ) ^ (k + 1)) ∧
        (twinIntegralOp (gaussianReal 0 1) g K_e hK).IsPositive ∧
        IsCompactOperator (twinIntegralOp (gaussianReal 0 1) g K_e hK) ∧
        twinIntegralOp (gaussianReal 0 1) g K_e hK ∘L
            twinIntegralOp (gaussianReal 0 1) g K_e hK ≠
          twinIntegralOp (gaussianReal 0 1) g K_e hK := by
  let L := mercerKernelLp (TauCeti.gaussianHermiteHilbertBasis ℝ) (fun k ↦ (2⁻¹ : ℝ) ^ (k + 1))
  let K_e : ℝ → ℝ → ℝ := fun x y ↦ L (x, y)
  have huncurry : Function.uncurry K_e = ⇑L := funext fun ⟨x, y⟩ ↦ rfl
  have hK : MemLp (Function.uncurry K_e) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    rw [huncurry]
    exact Lp.memLp L
  have hmercer : hK.toLp (Function.uncurry K_e) = L := by
    refine Lp.ext ?_
    filter_upwards [hK.coeFn_toLp] with z hz
    rw [hz, huncurry]
  refine ⟨K_e, hK, hmercer, ?_, isCompactOperator_twinIntegralOp _ g K_e hK,
    counterexample_prop_parzen_not_idempotent g hK hmercer⟩
  exact isPositive_twinIntegralOp g (isPositive_hsIntegralOp_of_mercer hK
    summable_sq_geometric_half_succ hmercer fun k ↦ by positivity)

/-- **RKHS empirical kernel mean embedding**
$\hat{\mu}_H = |\kappa|^{-1} \sum_{i \in \kappa} K(\cdot, X_i) \in H$ of a finite sample
`X : κ → E` in a complete real scalar reproducing kernel Hilbert space `H`. -/
def rkhsMeanEmbedding (H : Type*) {E κ : Type*} [Fintype κ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H E ℝ]
    (X : κ → E) : H :=
  ((Fintype.card κ : ℕ) : ℝ)⁻¹ • ∑ i, RKHS.kerFun H (X i) 1

/-- Definitional unfolding of `Papers.«arxiv-2512.13073».rkhsMeanEmbedding`. -/
theorem rkhsMeanEmbedding_def (H : Type*) {E κ : Type*} [Fintype κ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H E ℝ]
    (X : κ → E) :
    rkhsMeanEmbedding H X = ((Fintype.card κ : ℕ) : ℝ)⁻¹ • ∑ i, RKHS.kerFun H (X i) 1 := by rfl

/-- Pointwise evaluation of `rkhsMeanEmbedding` as the empirical kernel average
$|\kappa|^{-1} \sum_{i \in \kappa} K(x, X_i)$. -/
@[simp, grind =]
theorem rkhsMeanEmbedding_apply (H : Type*) {E κ : Type*} [Fintype κ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H E ℝ]
    (X : κ → E) (x : E) :
    (rkhsMeanEmbedding H X : E → ℝ) x =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, RKHS.kernel H x (X i) 1 := by
  rw [← RKHS.eval_apply (H := H) x, rkhsMeanEmbedding_def, map_smul, map_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RKHS.eval_apply, RKHS.kerFun_apply]

/-- **Riesz representation property of `rkhsMeanEmbedding`**: for every `f : H`, the RKHS inner
product `⟪f, rkhsMeanEmbedding H X⟫_ℝ` equals the empirical sample average
`(Fintype.card κ : ℝ)⁻¹ * ∑ i, f (X i)`. -/
@[simp, grind =]
theorem inner_rkhsMeanEmbedding (H : Type*) {E κ : Type*} [Fintype κ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H E ℝ]
    (X : κ → E) (f : H) :
    ⟪f, rkhsMeanEmbedding H X⟫_ℝ = ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, f (X i) := by
  rw [rkhsMeanEmbedding_def, real_inner_smul_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RKHS.inner_kerFun, RCLike.inner_apply, RCLike.conj_to_real, one_mul]

/-- **Uniqueness of the RKHS Riesz representative**: an element `u : H` equals
`rkhsMeanEmbedding H X` if and only if `⟪f, u⟫_ℝ = (|κ| : ℝ)⁻¹ * ∑ i, f (X i)` for every `f : H`. -/
theorem eq_rkhsMeanEmbedding_iff_forall_inner (H : Type*) {E κ : Type*} [Fintype κ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H E ℝ]
    (X : κ → E) (u : H) :
    u = rkhsMeanEmbedding H X ↔
      ∀ f : H, ⟪f, u⟫_ℝ = ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, f (X i) := by
  refine ⟨fun hu f ↦ by rw [hu, inner_rkhsMeanEmbedding], fun hu ↦ ?_⟩
  refine ext_inner_left ℝ fun f ↦ ?_
  rw [hu f, inner_rkhsMeanEmbedding]

/-- When the reproducing kernel of `H` on `ℝ` is given by `ProbabilityTheory.scaledKernel W h`
applied to differences `x - y`, `rkhsMeanEmbedding H X` coincides pointwise with
`ProbabilityTheory.parzenRosenblattKDE W h X`. -/
theorem rkhsMeanEmbedding_eq_parzenRosenblattKDE (H : Type*) {κ : Type*} [Fintype κ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℝ ℝ]
    {W : ℝ → ℝ} {h : ℝ}
    (hker : ∀ x y : ℝ, RKHS.kernel H x y 1 = ProbabilityTheory.scaledKernel W h (x - y))
    (X : κ → ℝ) :
    (rkhsMeanEmbedding H X : ℝ → ℝ) = ProbabilityTheory.parzenRosenblattKDE W h X := by
  ext x
  rw [rkhsMeanEmbedding_apply, ProbabilityTheory.parzenRosenblattKDE_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ hker x (X i)

end SpectralAttenuationAndRKHS

/-! ### Section 4: Equivariance of Kernel Smoothing and Bandwidth Scaling Laws -/

section KernelSmoothingEquivariance

/-- **$L^2(\mu)$ equivariance of kernel smoothing**: for every square-integrable base kernel
`K_e ∈ L²(μ ⊗ μ)`, group element `g : G`, and `f_emp : Lp ℝ 2 μ`, applying the transported
integral operator `twinIntegralOp μ g K_e hK` to `twinTransportOp μ g f_emp` equals transporting
`hsIntegralOp K_e hK f_emp` by `twinTransportOp μ g`. -/
theorem twinIntegralOp_equivariance {G E : Type*} [Group G] [MeasurableSpace E] [MulAction G E]
    [MeasurableConstSMul G E] {μ : Measure E} [SigmaFinite μ] [IsSMulQuasiInvariant G E μ]
    (g : G) (K_e : E → E → ℝ) (hK : MemLp (Function.uncurry K_e) 2 (μ.prod μ))
    (f_emp : Lp ℝ 2 μ) :
    twinIntegralOp μ g K_e hK (twinTransportOp μ g f_emp) =
      twinTransportOp μ g (hsIntegralOp K_e hK f_emp) := by
  rw [twinIntegralOp_apply_eq, LinearIsometryEquiv.symm_apply_apply]

/-- **Jacobian-weighted RKHS empirical kernel mean embedding**
$|\kappa|^{-1} \sum_{i \in \kappa} J(Y_i)^{-1/2} K_H(\cdot, Y_i) \in H$ compensating Radon–Nikodym
sample-point distortion under non-measure-preserving group transport. -/
def weightedRkhsMeanEmbedding (H : Type*) {E κ : Type*} [Fintype κ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H E ℝ]
    (J : E → ℝ) (Y : κ → E) : H :=
  ((Fintype.card κ : ℕ) : ℝ)⁻¹ • ∑ i, (Real.sqrt (J (Y i)))⁻¹ • RKHS.kerFun H (Y i) 1

/-- Definitional unfolding of `Papers.«arxiv-2512.13073».weightedRkhsMeanEmbedding`. -/
theorem weightedRkhsMeanEmbedding_def (H : Type*) {E κ : Type*} [Fintype κ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H E ℝ]
    (J : E → ℝ) (Y : κ → E) :
    weightedRkhsMeanEmbedding H J Y =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ • ∑ i, (Real.sqrt (J (Y i)))⁻¹ • RKHS.kerFun H (Y i) 1 := by
  rfl

@[simp, grind =]
theorem weightedRkhsMeanEmbedding_apply (H : Type*) {E κ : Type*} [Fintype κ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H E ℝ]
    (J : E → ℝ) (Y : κ → E) (x : E) :
    (weightedRkhsMeanEmbedding H J Y : E → ℝ) x =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, (Real.sqrt (J (Y i)))⁻¹ * RKHS.kernel H x (Y i) 1 := by
  rw [← RKHS.eval_apply (H := H) x, weightedRkhsMeanEmbedding_def, map_smul, map_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, RKHS.eval_apply, RKHS.kerFun_apply]

@[simp, grind =]
theorem inner_weightedRkhsMeanEmbedding (H : Type*) {E κ : Type*} [Fintype κ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H E ℝ]
    (J : E → ℝ) (Y : κ → E) (f : H) :
    ⟪f, weightedRkhsMeanEmbedding H J Y⟫_ℝ =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, (Real.sqrt (J (Y i)))⁻¹ * f (Y i) := by
  rw [weightedRkhsMeanEmbedding_def, real_inner_smul_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right, RKHS.inner_kerFun, RCLike.inner_apply, RCLike.conj_to_real, one_mul]

@[simp]
theorem weightedRkhsMeanEmbedding_const_one (H : Type*) {E κ : Type*} [Fintype κ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H E ℝ]
    (Y : κ → E) :
    weightedRkhsMeanEmbedding H (fun _ ↦ 1) Y = rkhsMeanEmbedding H Y := by
  rw [weightedRkhsMeanEmbedding_def, rkhsMeanEmbedding_def]
  simp only [Real.sqrt_one, inv_one, one_smul]

/-- **Pointwise RKHS equivariance of weighted kernel mean embeddings**: under
`mercerSpaceTransportEquiv` with strictly positive Jacobian `hJ : ∀ x, 0 < J x`, transporting the
base `rkhsMeanEmbedding` on `X` equals `weightedRkhsMeanEmbedding` in the transported `MercerSpace`
evaluated on the transported sample `fun i ↦ g • X i`. -/
theorem mercerSpaceTransportEquiv_rkhsMeanEmbedding {G E κ : Type*} [Group G] [MulAction G E]
    [Fintype κ] {J : E → ℝ} (hJ : ∀ x : E, 0 < J x) (g : G) {φ : ℕ → E → ℝ} {lam : ℕ → ℝ}
    (hpos : ∀ k, 0 < lam k)
    (hsumm : ∀ x : E, Summable (fun k ↦ lam k * (φ k x) ^ 2))
    (hinj : Function.Injective (mercerEval φ lam)) (X : κ → E) :
    mercerSpaceTransportEquiv hJ g hpos hsumm hinj
        (rkhsMeanEmbedding (MercerSpace φ lam hpos hsumm hinj) X) =
      weightedRkhsMeanEmbedding
        (MercerSpace (transportedFeature J g φ) lam hpos
          (fun x ↦ summable_transportedFeature (fun z ↦ (hJ z).le) g hsumm x)
          (injective_mercerEval_transportedFeature hJ g hinj))
        J (fun i ↦ g • X i) := by
  refine RKHS.ext fun x ↦ ?_
  rw [mercerSpaceTransportEquiv_apply, rkhsMeanEmbedding_apply, weightedRkhsMeanEmbedding_apply,
    mul_left_comm (Real.sqrt (J x)), Finset.mul_sum Finset.univ _ (Real.sqrt (J x))]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mercerSpace_transportedFeature_kernel_apply_one J g (hsumm := hsumm) (hinj := hinj) x
    (g • X i), inv_smul_smul]
  have hpos_i : Real.sqrt (J (g • X i)) ≠ 0 := (Real.sqrt_pos.mpr (hJ (g • X i))).ne'
  calc Real.sqrt (J x) *
        RKHS.kernel (MercerSpace φ lam hpos hsumm hinj) (g⁻¹ • x) (X i) 1
      = ((Real.sqrt (J (g • X i)))⁻¹ * Real.sqrt (J (g • X i))) * Real.sqrt (J x) *
          RKHS.kernel (MercerSpace φ lam hpos hsumm hinj) (g⁻¹ • x) (X i) 1 := by
        rw [inv_mul_cancel₀ hpos_i, one_mul]
    _ = (Real.sqrt (J (g • X i)))⁻¹ *
          (Real.sqrt (J x) * Real.sqrt (J (g • X i)) *
            RKHS.kernel (MercerSpace φ lam hpos hsumm hinj) (g⁻¹ • x) (X i) 1) := by ring

/-- **$L^1$ bandwidth scaling law for `ProbabilityTheory.parzenRosenblattKDE`**: for `0 < h`,
evaluating `parzenRosenblattKDE W h` on the dilated sample `fun i ↦ h * X i` at `x` equals
`h⁻¹ * parzenRosenblattKDE W 1 X (x / h)`. -/
theorem parzenRosenblattKDE_bandwidth_smul {κ : Type*} [Fintype κ] (W : ℝ → ℝ) {h : ℝ}
    (hh : 0 < h) (X : κ → ℝ) (x : ℝ) :
    ProbabilityTheory.parzenRosenblattKDE W h (fun i ↦ h * X i) x =
      h⁻¹ * ProbabilityTheory.parzenRosenblattKDE W 1 X (x / h) := by
  rw [ProbabilityTheory.parzenRosenblattKDE_apply, ProbabilityTheory.parzenRosenblattKDE_apply,
    mul_left_comm h⁻¹, Finset.mul_sum Finset.univ _ h⁻¹]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ProbabilityTheory.scaledKernel_apply, ProbabilityTheory.scaledKernel_apply, inv_one, one_mul,
    div_one, sub_div, mul_div_cancel_left₀ (X i) hh.ne']

/-- **$L^2$-unitary weighted bandwidth scaling law for `ProbabilityTheory.parzenRosenblattKDE`**:
multiplying `parzenRosenblattKDE W h (fun i ↦ h * X i) x` by the Jacobian sample-compensation
factor `(√h⁻¹)⁻¹ = √h` recovers the $L^2$-unitary dilation action
`√h⁻¹ * parzenRosenblattKDE W 1 X (x / h)`. -/
theorem parzenRosenblattKDE_bandwidth_unitary_smul {κ : Type*} [Fintype κ] (W : ℝ → ℝ) {h : ℝ}
    (hh : 0 < h) (X : κ → ℝ) (x : ℝ) :
    (Real.sqrt h⁻¹)⁻¹ * ProbabilityTheory.parzenRosenblattKDE W h (fun i ↦ h * X i) x =
      Real.sqrt h⁻¹ * ProbabilityTheory.parzenRosenblattKDE W 1 X (x / h) := by
  rw [parzenRosenblattKDE_bandwidth_smul W hh X x]
  have hsqrt_pos : Real.sqrt h⁻¹ ≠ 0 := (Real.sqrt_pos.mpr (inv_pos.mpr hh)).ne'
  have hinv : (Real.sqrt h⁻¹)⁻¹ * h⁻¹ = Real.sqrt h⁻¹ := by
    calc (Real.sqrt h⁻¹)⁻¹ * h⁻¹
        = (Real.sqrt h⁻¹)⁻¹ * (Real.sqrt h⁻¹ * Real.sqrt h⁻¹) := by
          rw [Real.mul_self_sqrt (inv_nonneg.mpr hh.le)]
      _ = Real.sqrt h⁻¹ := inv_mul_cancel_left₀ hsqrt_pos _
  rw [← mul_assoc, hinv]

/-- **Counterexample to unweighted fixed-sample $L^2$-unitary KDE scaling**: for the rectangular
density kernel `ProbabilityTheory.rectKernel`, bandwidth `h = 2`, and singleton sample
`X : Fin 1 → ℝ := fun _ ↦ 0` at `x = 0`, `parzenRosenblattKDE rectKernel 2 X 0 = 1 / 4` whereas
`√(2⁻¹) * parzenRosenblattKDE rectKernel 1 X (0 / 2) = √(2⁻¹) / 2` (`1 / 2 ≠ 1 / √2`). -/
theorem counterexample_parzenRosenblattKDE_fixed_sample_unitary :
    let X : Fin 1 → ℝ := fun _ ↦ 0
    ProbabilityTheory.parzenRosenblattKDE ProbabilityTheory.rectKernel 2 X 0 ≠
      Real.sqrt (2 : ℝ)⁻¹ *
        ProbabilityTheory.parzenRosenblattKDE ProbabilityTheory.rectKernel 1 X (0 / 2) := by
  intro X heq
  have hrect0 : ProbabilityTheory.rectKernel 0 = 1 / 2 := by
    rw [ProbabilityTheory.rectKernel_apply,
      Set.indicator_of_mem (by norm_num : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)]
  have hLHS : ProbabilityTheory.parzenRosenblattKDE ProbabilityTheory.rectKernel 2 X 0 = 1 / 4 := by
    rw [ProbabilityTheory.parzenRosenblattKDE_apply, Fintype.card_fin, Fin.sum_univ_one,
      ProbabilityTheory.scaledKernel_apply]
    dsimp only [X]
    rw [sub_zero, zero_div, hrect0]
    norm_num
  have hRHS :
      ProbabilityTheory.parzenRosenblattKDE ProbabilityTheory.rectKernel 1 X (0 / 2) = 1 / 2 := by
    rw [ProbabilityTheory.parzenRosenblattKDE_apply, Fintype.card_fin, Fin.sum_univ_one,
      ProbabilityTheory.scaledKernel_apply]
    dsimp only [X]
    have h0 : ((0 : ℝ) / 2 - 0) / 1 = 0 := by norm_num
    rw [h0, hrect0]
    norm_num
  rw [hLHS, hRHS] at heq
  have hsqrt : Real.sqrt (2 : ℝ)⁻¹ = 1 / 2 := by linarith
  have hsq := congrArg (· ^ 2) hsqrt
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2⁻¹)] at hsq
  norm_num at hsq

/-- **Counterexample to unscaled-sample KDE equivariance under any scalar prefactor**: for
`ProbabilityTheory.rectKernel`, `h = 2`, and `X : Fin 1 → ℝ := fun _ ↦ 2` at `x = 0`,
`parzenRosenblattKDE rectKernel 2 X 0 = 1 / 4` while
`parzenRosenblattKDE rectKernel 1 X (0 / 2) = 0`, so no scalar multiple `c` can relate the two
without also transporting the sample points `X i ↦ h * X i`. -/
theorem counterexample_parzenRosenblattKDE_unscaled_sample (c : ℝ) :
    let X : Fin 1 → ℝ := fun _ ↦ 2
    ProbabilityTheory.parzenRosenblattKDE ProbabilityTheory.rectKernel 2 X 0 ≠
      c * ProbabilityTheory.parzenRosenblattKDE ProbabilityTheory.rectKernel 1 X (0 / 2) := by
  intro X heq
  have hLHS : ProbabilityTheory.parzenRosenblattKDE ProbabilityTheory.rectKernel 2 X 0 = 1 / 4 := by
    rw [ProbabilityTheory.parzenRosenblattKDE_apply, Fintype.card_fin, Fin.sum_univ_one,
      ProbabilityTheory.scaledKernel_apply]
    dsimp only [X]; rw [show ((0 : ℝ) - 2) / 2 = -1 by norm_num, ProbabilityTheory.rectKernel_apply,
      Set.indicator_of_mem (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)]
    norm_num
  have hRHS :
      ProbabilityTheory.parzenRosenblattKDE ProbabilityTheory.rectKernel 1 X (0 / 2) = 0 := by
    rw [ProbabilityTheory.parzenRosenblattKDE_apply, Fintype.card_fin, Fin.sum_univ_one,
      ProbabilityTheory.scaledKernel_apply]
    dsimp only [X]
    rw [show ((0 : ℝ) / 2 - 2) / 1 = -2 by norm_num, ProbabilityTheory.rectKernel_apply,
      Set.indicator_of_notMem (by norm_num : (-2 : ℝ) ∉ Set.Icc (-1 : ℝ) 1), mul_zero, mul_zero]
  rw [hLHS, hRHS, mul_zero] at heq; norm_num at heq

end KernelSmoothingEquivariance

end Papers.arxiv_2512_13073

end
