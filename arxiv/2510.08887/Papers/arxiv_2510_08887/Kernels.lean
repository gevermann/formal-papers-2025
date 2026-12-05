/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Mingyao Cui, "Observation
   Matrix Design for Densifying MIMO Channel Estimation via 2D Ice Filling", arXiv:2510.08887
   (v1), https://arxiv.org/abs/2510.08887v1, DOI: https://doi.org/10.1109/TSP.2026.3657342. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_08887/README.md.
-/

public import PaperLib.Analysis.Matrix.ParameterSeparableGradient.Basic
public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
public import Papers.arxiv_2510_08887.ChannelModel
public import Papers.arxiv_2510_08887.Defs
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

import PaperLib.NumericalAnalysis.ScatteredData.PowerFunctionBound
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Statistical, Artificial, and Adaptive Spatial Kernels

Formalization of Section V.B (multi-realization statistical sample covariances, Laplace and Bessel
artificial spatial kernels, maximum-likelihood hyperparameter log-likelihood, and closed-loop 2DIF
+ LMMSE frame-recursive adaptive kernel training) of Zijian Zhang and Mingyao Cui, *Observation
Matrix Design for Densifying MIMO Channel Estimation via 2D Ice Filling* (`arXiv:2510.08887v1`,
DOI `10.1109/TSP.2026.3657342`), stated on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers inside `namespace Papers.arxiv_2510_08887` under standard Lean axioms.

## Main declarations

- **Statistical sample covariances & unbiasedness**: `empiricalChannelCov`, `empiricalTxCov`,
  `empiricalRxCov`, `empiricalChannelCov_posSemidef`, `empiricalTxCov_posSemidef`,
  `empiricalRxCov_posSemidef`, `integral_empiricalChannelCov`, `integral_empiricalTxCov`,
  `integral_empiricalRxCov`, `integral_correlatedChannelMatrix_transpose_mul_map_star`,
  `inv_card_smul_integral_correlatedChannelMatrix_transpose_mul_map_star`,
  `integral_correlatedChannelMatrix_mul_conjTranspose`,
  `inv_card_smul_integral_correlatedChannelMatrix_mul_conjTranspose`.
- **Artificial Laplace & Bessel kernels and ML log-likelihood**:
  `compositeCoupledKernel_posSemidef`, `laplaceSpatialKernel_isHermitian`,
  `laplaceSpatialKernel_posSemidef`, `besselSpatialKernel_isHermitian`,
  `besselSpatialKernel_posSemidef`, `compositeCoupledKernel_laplace_posSemidef`,
  `compositeCoupledKernel_bessel_posSemidef`,
  `exp_mlGaussianLogLik_eq_properComplexGaussianPDFReal`,
  `mlGaussianLogLik_eq_log_properComplexGaussianPDFReal`.
- **Frame-recursive & closed-loop 2DIF + LMMSE adaptive kernels**:
  `adaptiveTxKernelStep_posSemidef`, `adaptiveRxKernelStep_posSemidef`, `adaptiveTxKernelSeq`,
  `adaptiveRxKernelSeq`, `adaptiveTxKernelSeq_posSemidef`, `adaptiveRxKernelSeq_posSemidef`,
  `adaptiveTxKernelSeq_eq_avg`, `adaptiveRxKernelSeq_eq_avg`, `unvecChannel`, `hermPart`,
  `hermEigenvalues`, `hermEigenvectors`, `closedLoop2DIFPrecoder`, `closedLoop2DIFCombiner`,
  `closedLoop2DIFEstimate`, `closedLoopAdaptiveKernels`, `closedLoopFrameEstimate`,
  `vec_closedLoop2DIFEstimate`, `closedLoop2DIFObservation_orthonormal`,
  `closedLoopAdaptiveKernels_isHermitian`, `closedLoopAdaptiveKernels_posSemidef`,
  `closedLoopAdaptiveKernels_eq_adaptiveSeq`, `closedLoopAdaptiveKernels_eq_empiricalAvg`.

## Source correspondence

- Section V.B.1 (`subsec:kernel_sel`, Statistical Kernel, `(39)` and inline transmit/receive
  empirical second-moment estimators): `empiricalChannelCov`, `empiricalTxCov`, `empiricalRxCov`,
  `empiricalChannelCov_posSemidef`, `empiricalTxCov_posSemidef`, `empiricalRxCov_posSemidef`,
  `integral_empiricalChannelCov`, `integral_empiricalTxCov`, `integral_empiricalRxCov`.
- Section V.B.2 (`subsec:kernel_sel`, Artificial Kernels, `(40)`–`(43)` and `(44)`–`(45)`
  `eq:eta_opt`): `laplaceSpatialKernel_posSemidef`, `besselSpatialKernel_posSemidef`,
  `compositeCoupledKernel_laplace_posSemidef`, `compositeCoupledKernel_bessel_posSemidef`,
  `exp_mlGaussianLogLik_eq_properComplexGaussianPDFReal`,
  `mlGaussianLogLik_eq_log_properComplexGaussianPDFReal`.
- Section V.B.3 (`subsec:kernel_sel`, Adaptive Kernel, `(46)`–`(47)` `eq:flow` and `(48)`
  `eq:kernel_learning`): `adaptiveTxKernelSeq`, `adaptiveRxKernelSeq`, `closedLoop2DIFPrecoder`,
  `closedLoop2DIFCombiner`, `closedLoop2DIFEstimate`, `closedLoopAdaptiveKernels`,
  `vec_closedLoop2DIFEstimate`, `closedLoop2DIFObservation_orthonormal`,
  `closedLoopAdaptiveKernels_isHermitian`, `closedLoopAdaptiveKernels_posSemidef`,
  `closedLoopAdaptiveKernels_eq_adaptiveSeq`, `closedLoopAdaptiveKernels_eq_empiricalAvg`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Kronecker Matrix
  MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2510_08887

section Kernels

private lemma posSemidef_map_star {n : Type*} [Finite n] {M : Matrix n n ℂ}
    (hM : M.PosSemidef) : (M.map star).PosSemidef := by
  have : Fintype n := Fintype.ofFinite n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    have hij := congrArg star (hM.isHermitian.apply i j)
    simpa [Matrix.conjTranspose_apply] using hij
  · have hquad : star x ⬝ᵥ (M.map star) *ᵥ x = star (star (star x) ⬝ᵥ M *ᵥ (star x)) := by
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hquad]
    exact star_nonneg_iff.mpr (hM.dotProduct_mulVec_nonneg (star x))

private lemma posSemidef_map_ofReal {n : Type*} [Finite n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) : (M.map Complex.ofReal).PosSemidef := by
  have : Fintype n := Fintype.ofFinite n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
    exact congrArg Complex.ofReal (hM.isHermitian.apply i j)
  · rw [Complex.nonneg_iff]
    let xr : n → ℝ := fun i ↦ (x i).re
    let xi : n → ℝ := fun i ↦ (x i).im
    have hre : (star x ⬝ᵥ (M.map Complex.ofReal) *ᵥ x).re =
        xr ⬝ᵥ M *ᵥ xr + xi ⬝ᵥ M *ᵥ xi := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
        Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul, add_zero,
        xr, xi]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have him : (star x ⬝ᵥ (M.map Complex.ofReal) *ᵥ x).im = 0 := by
      have him_sum : (star x ⬝ᵥ (M.map Complex.ofReal) *ᵥ x).im =
          ∑ i : n, ∑ j : n, ((x i).re * (x j).im - (x i).im * (x j).re) * M i j := by
        simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
          Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hneg : ∑ i : n, ∑ j : n, ((x i).re * (x j).im - (x i).im * (x j).re) * M i j =
          -(∑ i : n, ∑ j : n, ((x i).re * (x j).im - (x i).im * (x j).re) * M i j) := by
        calc ∑ i : n, ∑ j : n, ((x i).re * (x j).im - (x i).im * (x j).re) * M i j
            = ∑ j : n, ∑ i : n, ((x i).re * (x j).im - (x i).im * (x j).re) * M i j :=
              Finset.sum_comm
          _ = ∑ j : n, ∑ i : n, -(((x j).re * (x i).im - (x j).im * (x i).re) * M j i) := by
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
              have hsym : M j i = M i j := by simpa using hM.isHermitian.apply i j
              rw [hsym]; ring
          _ = -(∑ i : n, ∑ j : n, ((x i).re * (x j).im - (x i).im * (x j).re) * M i j) := by
              simp only [Finset.sum_neg_distrib]
      linarith [him_sum]
    exact ⟨hre ▸ add_nonneg (hM.dotProduct_mulVec_nonneg xr) (hM.dotProduct_mulVec_nonneg xi),
      him.symm⟩

/-- Composite coupled kernel `compositeCoupledKernel C_tx R_T C_rx R_R` is positive semidefinite
whenever the spatial correlation matrices `R_T` and `R_R` are positive semidefinite. -/
theorem compositeCoupledKernel_posSemidef {N_T N_R : ℕ}
    (C_tx : Matrix (Fin N_T) (Fin N_T) ℂ) {R_T : Matrix (Fin N_T) (Fin N_T) ℂ}
    (C_rx : Matrix (Fin N_R) (Fin N_R) ℂ) {R_R : Matrix (Fin N_R) (Fin N_R) ℂ}
    (hR_T : R_T.PosSemidef) (hR_R : R_R.PosSemidef) :
    (compositeCoupledKernel C_tx R_T C_rx R_R).PosSemidef := by
  rw [compositeCoupledKernel_def]
  exact (txKernel_posSemidef C_tx hR_T).kronecker (rxKernel_posSemidef C_rx hR_R)

private lemma matrix_eq_sum_single {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] (A : Matrix a b ℂ) :
    A = ∑ i : a, ∑ j : b, (A i j) • Matrix.single i j (1 : ℂ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, ite_and]
  simp [Finset.sum_ite_eq']

private lemma integrable_matrix_of_apply {Ω a b : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype a] [Fintype b] (F : Ω → Matrix a b ℂ)
    (hF : ∀ i j, Integrable (fun ω ↦ F ω i j) μ) : Integrable F μ := by
  classical
  have hdec : F = fun ω ↦ ∑ i : a, ∑ j : b, (F ω i j) • Matrix.single i j (1 : ℂ) :=
    funext fun ω ↦ matrix_eq_sum_single (F ω)
  rw [hdec]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hF i j).smul_const _

private lemma integral_matrix_eq {Ω a b : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype a] [Fintype b] (F : Ω → Matrix a b ℂ) (A : Matrix a b ℂ)
    (hF : ∀ i j, Integrable (fun ω ↦ F ω i j) μ) (hA : ∀ i j, ∫ ω, F ω i j ∂μ = A i j) :
    ∫ ω, F ω ∂μ = A := by
  classical
  have hdec : F = fun ω ↦ ∑ i : a, ∑ j : b, (F ω i j) • Matrix.single i j (1 : ℂ) :=
    funext fun ω ↦ matrix_eq_sum_single (F ω)
  rw [hdec, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hF i j).smul_const _]
  have hsum : (∑ i : a, ∫ ω, ∑ j : b, (F ω i j) • Matrix.single i j (1 : ℂ) ∂μ) =
      ∑ i : a, ∑ j : b, (A i j) • Matrix.single i j (1 : ℂ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hF i j).smul_const _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_const, hA i j]
  exact hsum.trans (matrix_eq_sum_single A).symm

private lemma memLp_two_apply_stdComplexGaussianMatrix (M K : ℕ) (r : Fin M) (c : Fin K) :
    MemLp (fun X : Matrix (Fin M) (Fin K) ℂ ↦ X r c) 2 (stdComplexGaussianMatrix M K) := by
  have hrow := TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
    (0 : Fin K → ℂ) (1 : Matrix (Fin K) (Fin K) ℂ) c 2 (by simp)
  rw [← map_row_stdComplexGaussianMatrix M K r] at hrow
  have hmeas_row : Measurable (fun X : Matrix (Fin M) (Fin K) ℂ ↦ X r) :=
    Measurable.of_eval fun c' ↦ Matrix.measurable_apply
  exact (memLp_map_measure_iff (continuous_apply c).aestronglyMeasurable
    hmeas_row.aemeasurable).mp hrow

private lemma integrable_vec_mul_conj_correlatedChannelMatrix {N_R N_T : ℕ}
    (C_rx R_rx : Matrix (Fin N_R) (Fin N_R) ℂ) (C_tx R_tx : Matrix (Fin N_T) (Fin N_T) ℂ)
    (i j : Fin N_T × Fin N_R) :
    Integrable (fun X ↦ (correlatedChannelMatrix C_rx R_rx C_tx R_tx X).vec i *
      star ((correlatedChannelMatrix C_rx R_rx C_tx R_tx X).vec j))
      (stdComplexGaussianMatrix N_R N_T) := by
  let L := (CFC.sqrt R_tx * CFC.sqrt C_tx)ᵀ ⊗ₖ (CFC.sqrt C_rx * CFC.sqrt R_rx)
  have hint_pair : ∀ p q : Fin N_T × Fin N_R,
      Integrable (fun X : Matrix (Fin N_R) (Fin N_T) ℂ ↦ X.vec p * star (X.vec q))
        (stdComplexGaussianMatrix N_R N_T) := fun p q ↦
    (memLp_two_apply_stdComplexGaussianMatrix N_R N_T p.2 p.1).integrable_mul
      (memLp_two_apply_stdComplexGaussianMatrix N_R N_T q.2 q.1).star
  have hexp : ∀ X : Matrix (Fin N_R) (Fin N_T) ℂ,
      (correlatedChannelMatrix C_rx R_rx C_tx R_tx X).vec i *
        star ((correlatedChannelMatrix C_rx R_rx C_tx R_tx X).vec j) =
        ∑ p : Fin N_T × Fin N_R, ∑ q : Fin N_T × Fin N_R,
          (L i p * star (L j q)) * (X.vec p * star (X.vec q)) := fun X ↦ by
    simp only [correlatedChannelMatrix_vec, L, Matrix.mulVec, dotProduct, star_sum, star_mul',
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  simp_rw [hexp]
  exact integrable_finsetSum Finset.univ fun p _ ↦
    integrable_finsetSum Finset.univ fun q _ ↦ (hint_pair p q).const_mul _

/-- Integrability of `Hᵀ * H.map star` under `H_iid ~ stdComplexGaussianMatrix N_R N_T`. -/
theorem integrable_correlatedChannelMatrix_transpose_mul_map_star {N_R N_T : ℕ}
    (C_rx R_rx : Matrix (Fin N_R) (Fin N_R) ℂ) (C_tx R_tx : Matrix (Fin N_T) (Fin N_T) ℂ) :
    Integrable
      (fun H_iid ↦ (correlatedChannelMatrix C_rx R_rx C_tx R_tx H_iid)ᵀ *
        (correlatedChannelMatrix C_rx R_rx C_tx R_tx H_iid).map star)
      (stdComplexGaussianMatrix N_R N_T) := by
  refine integrable_matrix_of_apply _ fun i j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
  exact integrable_finsetSum Finset.univ fun r _ ↦
    integrable_vec_mul_conj_correlatedChannelMatrix C_rx R_rx C_tx R_tx (i, r) (j, r)

/-- Integrability of `H * Hᴴ` under `H_iid ~ stdComplexGaussianMatrix N_R N_T`. -/
theorem integrable_correlatedChannelMatrix_mul_conjTranspose {N_R N_T : ℕ}
    (C_rx R_rx : Matrix (Fin N_R) (Fin N_R) ℂ) (C_tx R_tx : Matrix (Fin N_T) (Fin N_T) ℂ) :
    Integrable
      (fun H_iid ↦ correlatedChannelMatrix C_rx R_rx C_tx R_tx H_iid *
        (correlatedChannelMatrix C_rx R_rx C_tx R_tx H_iid)ᴴ)
      (stdComplexGaussianMatrix N_R N_T) := by
  refine integrable_matrix_of_apply _ fun i j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact integrable_finsetSum Finset.univ fun t _ ↦
    integrable_vec_mul_conj_correlatedChannelMatrix C_rx R_rx C_tx R_tx (t, i) (t, j)

/-- Exact transmit second moment under the correlated Rayleigh channel model:
`𝔼[Hᵀ H^*] = Tr(Σ_R) • Σ_T`. -/
theorem integral_correlatedChannelMatrix_transpose_mul_map_star {N_R N_T : ℕ}
    (C_rx : Matrix (Fin N_R) (Fin N_R) ℂ) {R_rx : Matrix (Fin N_R) (Fin N_R) ℂ}
    (C_tx : Matrix (Fin N_T) (Fin N_T) ℂ) {R_tx : Matrix (Fin N_T) (Fin N_T) ℂ}
    (hR_rx : R_rx.PosSemidef) (hR_tx : R_tx.PosSemidef) :
    (∫ H_iid, (correlatedChannelMatrix C_rx R_rx C_tx R_tx H_iid)ᵀ *
        (correlatedChannelMatrix C_rx R_rx C_tx R_tx H_iid).map star
        ∂stdComplexGaussianMatrix N_R N_T) =
      (rxKernel C_rx R_rx).trace • txKernel C_tx R_tx := by
  refine integral_matrix_eq _ _ (fun i j ↦ ?_) fun i j ↦ ?_
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
    exact integrable_finsetSum Finset.univ fun r _ ↦
      integrable_vec_mul_conj_correlatedChannelMatrix C_rx R_rx C_tx R_tx (i, r) (j, r)
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul]
    change (∫ a, ∑ r : Fin N_R, (correlatedChannelMatrix C_rx R_rx C_tx R_tx a).vec (i, r) *
        star ((correlatedChannelMatrix C_rx R_rx C_tx R_tx a).vec (j, r))
        ∂stdComplexGaussianMatrix N_R N_T) = _
    rw [integral_finsetSum Finset.univ fun r _ ↦
      integrable_vec_mul_conj_correlatedChannelMatrix C_rx R_rx C_tx R_tx (i, r) (j, r)]
    have hterm : ∀ r : Fin N_R,
        (∫ a, (correlatedChannelMatrix C_rx R_rx C_tx R_tx a).vec (i, r) *
          star ((correlatedChannelMatrix C_rx R_rx C_tx R_tx a).vec (j, r))
          ∂stdComplexGaussianMatrix N_R N_T) =
          txKernel C_tx R_tx i j * rxKernel C_rx R_rx r r := fun r ↦
      integral_vec_mul_conj_correlatedChannelMatrix C_rx hR_rx C_tx hR_tx (i, r) (j, r)
    simp_rw [hterm, ← Finset.mul_sum, mul_comm (txKernel C_tx R_tx i j), Matrix.trace, Matrix.diag]

/-- Normalized transmit second moment recovering `Σ_T` when `Tr(Σ_R) = N_R` and `N_R ≠ 0`. -/
theorem inv_card_smul_integral_correlatedChannelMatrix_transpose_mul_map_star {N_R N_T : ℕ}
    (hNR : N_R ≠ 0) (C_rx : Matrix (Fin N_R) (Fin N_R) ℂ)
    {R_rx : Matrix (Fin N_R) (Fin N_R) ℂ} (C_tx : Matrix (Fin N_T) (Fin N_T) ℂ)
    {R_tx : Matrix (Fin N_T) (Fin N_T) ℂ}
    (hR_rx : R_rx.PosSemidef) (hR_tx : R_tx.PosSemidef)
    (htr : (rxKernel C_rx R_rx).trace = (N_R : ℂ)) :
    (N_R : ℂ)⁻¹ • (∫ H_iid, (correlatedChannelMatrix C_rx R_rx C_tx R_tx H_iid)ᵀ *
        (correlatedChannelMatrix C_rx R_rx C_tx R_tx H_iid).map star
        ∂stdComplexGaussianMatrix N_R N_T) =
      txKernel C_tx R_tx := by
  rw [integral_correlatedChannelMatrix_transpose_mul_map_star C_rx C_tx hR_rx hR_tx, htr,
    smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hNR), one_smul]

/-- Exact receive second moment under the correlated Rayleigh channel model:
`𝔼[H Hᴴ] = Tr(Σ_T) • Σ_R`. -/
theorem integral_correlatedChannelMatrix_mul_conjTranspose {N_R N_T : ℕ}
    (C_rx : Matrix (Fin N_R) (Fin N_R) ℂ) {R_rx : Matrix (Fin N_R) (Fin N_R) ℂ}
    (C_tx : Matrix (Fin N_T) (Fin N_T) ℂ) {R_tx : Matrix (Fin N_T) (Fin N_T) ℂ}
    (hR_rx : R_rx.PosSemidef) (hR_tx : R_tx.PosSemidef) :
    (∫ H_iid, correlatedChannelMatrix C_rx R_rx C_tx R_tx H_iid *
        (correlatedChannelMatrix C_rx R_rx C_tx R_tx H_iid)ᴴ
        ∂stdComplexGaussianMatrix N_R N_T) =
      (txKernel C_tx R_tx).trace • rxKernel C_rx R_rx := by
  refine integral_matrix_eq _ _ (fun i j ↦ ?_) fun i j ↦ ?_
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact integrable_finsetSum Finset.univ fun t _ ↦
      integrable_vec_mul_conj_correlatedChannelMatrix C_rx R_rx C_tx R_tx (t, i) (t, j)
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul]
    change (∫ a, ∑ t : Fin N_T, (correlatedChannelMatrix C_rx R_rx C_tx R_tx a).vec (t, i) *
        star ((correlatedChannelMatrix C_rx R_rx C_tx R_tx a).vec (t, j))
        ∂stdComplexGaussianMatrix N_R N_T) = _
    rw [integral_finsetSum Finset.univ fun t _ ↦
      integrable_vec_mul_conj_correlatedChannelMatrix C_rx R_rx C_tx R_tx (t, i) (t, j)]
    have hterm : ∀ t : Fin N_T,
        (∫ a, (correlatedChannelMatrix C_rx R_rx C_tx R_tx a).vec (t, i) *
          star ((correlatedChannelMatrix C_rx R_rx C_tx R_tx a).vec (t, j))
          ∂stdComplexGaussianMatrix N_R N_T) =
          txKernel C_tx R_tx t t * rxKernel C_rx R_rx i j := fun t ↦
      integral_vec_mul_conj_correlatedChannelMatrix C_rx hR_rx C_tx hR_tx (t, i) (t, j)
    simp_rw [hterm, ← Finset.sum_mul, Matrix.trace, Matrix.diag]

/-- Normalized receive second moment recovering `Σ_R` when `Tr(Σ_T) = N_T` and `N_T ≠ 0`. -/
theorem inv_card_smul_integral_correlatedChannelMatrix_mul_conjTranspose {N_R N_T : ℕ}
    (hNT : N_T ≠ 0) (C_rx : Matrix (Fin N_R) (Fin N_R) ℂ)
    {R_rx : Matrix (Fin N_R) (Fin N_R) ℂ} (C_tx : Matrix (Fin N_T) (Fin N_T) ℂ)
    {R_tx : Matrix (Fin N_T) (Fin N_T) ℂ}
    (hR_rx : R_rx.PosSemidef) (hR_tx : R_tx.PosSemidef)
    (htr : (txKernel C_tx R_tx).trace = (N_T : ℂ)) :
    (N_T : ℂ)⁻¹ • (∫ H_iid, correlatedChannelMatrix C_rx R_rx C_tx R_tx H_iid *
        (correlatedChannelMatrix C_rx R_rx C_tx R_tx H_iid)ᴴ
        ∂stdComplexGaussianMatrix N_R N_T) =
      rxKernel C_rx R_rx := by
  rw [integral_correlatedChannelMatrix_mul_conjTranspose C_rx C_tx hR_rx hR_tx, htr,
    smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hNT), one_smul]

/-- Empirical vectorized channel sample covariance `(1 / R) ∑_r vec(H_r) vec(H_r)ᴴ` over `R`
channel realizations. -/
noncomputable def empiricalChannelCov {N_T N_R R : ℕ}
    (H : Fin R → Matrix (Fin N_R) (Fin N_T) ℂ) :
    Matrix (Fin N_T × Fin N_R) (Fin N_T × Fin N_R) ℂ :=
  ((R : ℝ)⁻¹ : ℂ) • ∑ r : Fin R, Matrix.vecMulVec (H r).vec (star (H r).vec)

lemma empiricalChannelCov_def {N_T N_R R : ℕ}
    (H : Fin R → Matrix (Fin N_R) (Fin N_T) ℂ) :
    empiricalChannelCov H =
      ((R : ℝ)⁻¹ : ℂ) • ∑ r : Fin R, Matrix.vecMulVec (H r).vec (star (H r).vec) := by rfl

@[simp, grind =]
theorem empiricalChannelCov_apply {N_T N_R R : ℕ}
    (H : Fin R → Matrix (Fin N_R) (Fin N_T) ℂ) (i j : Fin N_T × Fin N_R) :
    empiricalChannelCov H i j =
      ((R : ℝ)⁻¹ : ℂ) * ∑ r : Fin R, (H r).vec i * star ((H r).vec j) := by
  simp [empiricalChannelCov_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Empirical transmit-side sample covariance `(1 / (R N_R)) ∑_r H_rᵀ H_r^*` over `R` channel
realizations. -/
noncomputable def empiricalTxCov {N_T N_R R : ℕ}
    (H : Fin R → Matrix (Fin N_R) (Fin N_T) ℂ) : Matrix (Fin N_T) (Fin N_T) ℂ :=
  ((1 / ((R : ℝ) * (N_R : ℝ)) : ℝ) : ℂ) • ∑ r : Fin R, (H r)ᵀ * (H r).map star

lemma empiricalTxCov_def {N_T N_R R : ℕ}
    (H : Fin R → Matrix (Fin N_R) (Fin N_T) ℂ) :
    empiricalTxCov H =
      ((1 / ((R : ℝ) * (N_R : ℝ)) : ℝ) : ℂ) • ∑ r : Fin R, (H r)ᵀ * (H r).map star := by rfl

/-- Empirical receive-side sample covariance `(1 / (R N_T)) ∑_r H_r H_rᴴ` over `R` channel
realizations. -/
noncomputable def empiricalRxCov {N_T N_R R : ℕ}
    (H : Fin R → Matrix (Fin N_R) (Fin N_T) ℂ) : Matrix (Fin N_R) (Fin N_R) ℂ :=
  ((1 / ((R : ℝ) * (N_T : ℝ)) : ℝ) : ℂ) • ∑ r : Fin R, H r * (H r)ᴴ

lemma empiricalRxCov_def {N_T N_R R : ℕ}
    (H : Fin R → Matrix (Fin N_R) (Fin N_T) ℂ) :
    empiricalRxCov H =
      ((1 / ((R : ℝ) * (N_T : ℝ)) : ℝ) : ℂ) • ∑ r : Fin R, H r * (H r)ᴴ := by rfl

/-- Empirical vectorized channel sample covariance `empiricalChannelCov H` is positive semidefinite
for all `R` and `H`. -/
theorem empiricalChannelCov_posSemidef {N_T N_R R : ℕ}
    (H : Fin R → Matrix (Fin N_R) (Fin N_T) ℂ) : (empiricalChannelCov H).PosSemidef := by
  rw [empiricalChannelCov_def, ← Complex.ofReal_inv]
  exact (Matrix.posSemidef_sum Finset.univ
    fun r _ ↦ Matrix.posSemidef_vecMulVec_self_star (H r).vec).smul
    (Complex.zero_le_real.mpr (by positivity))

/-- Empirical transmit-side sample covariance `empiricalTxCov H` is positive semidefinite for all
`R` and `H`. -/
theorem empiricalTxCov_posSemidef {N_T N_R R : ℕ}
    (H : Fin R → Matrix (Fin N_R) (Fin N_T) ℂ) : (empiricalTxCov H).PosSemidef := by
  rw [empiricalTxCov_def]
  refine (Matrix.posSemidef_sum Finset.univ fun r _ ↦ ?_).smul
    (Complex.zero_le_real.mpr (by positivity))
  have htr : (H r)ᵀ * (H r).map star = ((H r)ᴴ * H r).map star := by
    ext i j; simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply]
  rw [htr]
  exact posSemidef_map_star (Matrix.posSemidef_conjTranspose_mul_self (H r))

/-- Empirical receive-side sample covariance `empiricalRxCov H` is positive semidefinite for all
`R` and `H`. -/
theorem empiricalRxCov_posSemidef {N_T N_R R : ℕ}
    (H : Fin R → Matrix (Fin N_R) (Fin N_T) ℂ) : (empiricalRxCov H).PosSemidef := by
  rw [empiricalRxCov_def]
  exact (Matrix.posSemidef_sum Finset.univ
    fun r _ ↦ Matrix.posSemidef_self_mul_conjTranspose (H r)).smul
    (Complex.zero_le_real.mpr (by positivity))

private lemma integral_finset_sum_of_hasLaw {Ω α E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] [Module ℂ E]
    {μ : Measure Ω} {ν : Measure α} {R : ℕ}
    {X : Fin R → Ω → α} (hLaw : ∀ r, HasLaw (X r) ν μ) {f : α → E} (hf : Integrable f ν) :
    (∫ ω, ∑ r : Fin R, f (X r ω) ∂μ) = (R : ℂ) • ∫ x, f x ∂ν := by
  have hr : ∀ r : Fin R,
      Integrable (fun ω ↦ f (X r ω)) μ ∧ (∫ ω, f (X r ω) ∂μ) = ∫ x, f x ∂ν := fun r ↦ by
    have hmap := (hLaw r).map_eq
    have haesm : AEStronglyMeasurable f (Measure.map (X r) μ) := hmap.symm ▸ hf.aestronglyMeasurable
    exact ⟨(integrable_map_measure haesm (hLaw r).aemeasurable).mp (hmap.symm ▸ hf),
      (integral_map (hLaw r).aemeasurable haesm).symm.trans (by rw [hmap])⟩
  rw [integral_finsetSum Finset.univ fun r _ ↦ (hr r).1]
  simp_rw [(hr _).2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]

private lemma integrable_and_integral_vecMulVec_correlatedChannelMatrix {N_R N_T : ℕ}
    (C_rx : Matrix (Fin N_R) (Fin N_R) ℂ) {R_rx : Matrix (Fin N_R) (Fin N_R) ℂ}
    (C_tx : Matrix (Fin N_T) (Fin N_T) ℂ) {R_tx : Matrix (Fin N_T) (Fin N_T) ℂ}
    (hR_rx : R_rx.PosSemidef) (hR_tx : R_tx.PosSemidef) :
    Integrable
      (fun H_iid ↦ Matrix.vecMulVec (correlatedChannelMatrix C_rx R_rx C_tx R_tx H_iid).vec
        (star (correlatedChannelMatrix C_rx R_rx C_tx R_tx H_iid).vec))
      (stdComplexGaussianMatrix N_R N_T) ∧
      (∫ H_iid, Matrix.vecMulVec (correlatedChannelMatrix C_rx R_rx C_tx R_tx H_iid).vec
          (star (correlatedChannelMatrix C_rx R_rx C_tx R_tx H_iid).vec)
          ∂stdComplexGaussianMatrix N_R N_T) =
        txKernel C_tx R_tx ⊗ₖ rxKernel C_rx R_rx := by
  have hint_entry : ∀ i j : Fin N_T × Fin N_R,
      Integrable (fun X ↦ Matrix.vecMulVec (correlatedChannelMatrix C_rx R_rx C_tx R_tx X).vec
        (star (correlatedChannelMatrix C_rx R_rx C_tx R_tx X).vec) i j)
        (stdComplexGaussianMatrix N_R N_T) := fun i j ↦ by
    simpa [Matrix.vecMulVec_apply] using
      integrable_vec_mul_conj_correlatedChannelMatrix C_rx R_rx C_tx R_tx i j
  refine ⟨integrable_matrix_of_apply _ hint_entry,
    integral_matrix_eq _ _ hint_entry fun i j ↦ ?_⟩
  simpa [Matrix.vecMulVec_apply] using
    integral_vec_mul_conj_correlatedChannelMatrix C_rx hR_rx C_tx hR_tx i j

/-- Unbiasedness of the `R`-realization empirical channel covariance `empiricalChannelCov` (`R ≠ 0`)
under correlated Rayleigh realizations: its Bochner expectation equals
`txKernel C_tx R_tx ⊗ₖ rxKernel C_rx R_rx`. -/
theorem integral_empiricalChannelCov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N_T N_R R : ℕ} (hR : R ≠ 0)
    (C_rx : Matrix (Fin N_R) (Fin N_R) ℂ) {R_rx : Matrix (Fin N_R) (Fin N_R) ℂ}
    (C_tx : Matrix (Fin N_T) (Fin N_T) ℂ) {R_tx : Matrix (Fin N_T) (Fin N_T) ℂ}
    (hR_rx : R_rx.PosSemidef) (hR_tx : R_tx.PosSemidef)
    {H_iid : Fin R → Ω → Matrix (Fin N_R) (Fin N_T) ℂ}
    (hLaw : ∀ r, HasLaw (H_iid r) (stdComplexGaussianMatrix N_R N_T) μ) :
    (∫ ω, empiricalChannelCov
        (fun r ↦ correlatedChannelMatrix C_rx R_rx C_tx R_tx (H_iid r ω)) ∂μ) =
      txKernel C_tx R_tx ⊗ₖ rxKernel C_rx R_rx := by
  obtain ⟨hint0, hval0⟩ :=
    integrable_and_integral_vecMulVec_correlatedChannelMatrix C_rx C_tx hR_rx hR_tx
  simp_rw [empiricalChannelCov_def]
  rw [integral_smul, integral_finset_sum_of_hasLaw hLaw hint0, hval0, smul_smul,
    Complex.ofReal_natCast, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hR), one_smul]

/-- Unbiasedness of the `R`-realization empirical transmit covariance `empiricalTxCov` when `R ≠ 0`,
`N_R ≠ 0`, and `(rxKernel C_rx R_rx).trace = N_R`. -/
theorem integral_empiricalTxCov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N_T N_R R : ℕ} (hR : R ≠ 0) (hNR : N_R ≠ 0)
    (C_rx : Matrix (Fin N_R) (Fin N_R) ℂ) {R_rx : Matrix (Fin N_R) (Fin N_R) ℂ}
    (C_tx : Matrix (Fin N_T) (Fin N_T) ℂ) {R_tx : Matrix (Fin N_T) (Fin N_T) ℂ}
    (hR_rx : R_rx.PosSemidef) (hR_tx : R_tx.PosSemidef)
    (htr : (rxKernel C_rx R_rx).trace = (N_R : ℂ))
    {H_iid : Fin R → Ω → Matrix (Fin N_R) (Fin N_T) ℂ}
    (hLaw : ∀ r, HasLaw (H_iid r) (stdComplexGaussianMatrix N_R N_T) μ) :
    (∫ ω, empiricalTxCov
        (fun r ↦ correlatedChannelMatrix C_rx R_rx C_tx R_tx (H_iid r ω)) ∂μ) =
      txKernel C_tx R_tx := by
  have hsc : (((1 / ((R : ℝ) * (N_R : ℝ)) : ℝ) : ℂ) * ((R : ℂ) * (N_R : ℂ))) = 1 := by
    push_cast; exact one_div_mul_cancel (mul_ne_zero (Nat.cast_ne_zero.mpr hR)
      (Nat.cast_ne_zero.mpr hNR))
  simp_rw [empiricalTxCov_def]
  rw [integral_smul, integral_finset_sum_of_hasLaw hLaw
    (integrable_correlatedChannelMatrix_transpose_mul_map_star C_rx R_rx C_tx R_tx),
    integral_correlatedChannelMatrix_transpose_mul_map_star C_rx C_tx hR_rx hR_tx, htr,
    smul_smul, smul_smul, mul_assoc, hsc, one_smul]

/-- Unbiasedness of the `R`-realization empirical receive covariance `empiricalRxCov` when `R ≠ 0`,
`N_T ≠ 0`, and `(txKernel C_tx R_tx).trace = N_T`. -/
theorem integral_empiricalRxCov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N_T N_R R : ℕ} (hR : R ≠ 0) (hNT : N_T ≠ 0)
    (C_rx : Matrix (Fin N_R) (Fin N_R) ℂ) {R_rx : Matrix (Fin N_R) (Fin N_R) ℂ}
    (C_tx : Matrix (Fin N_T) (Fin N_T) ℂ) {R_tx : Matrix (Fin N_T) (Fin N_T) ℂ}
    (hR_rx : R_rx.PosSemidef) (hR_tx : R_tx.PosSemidef)
    (htr : (txKernel C_tx R_tx).trace = (N_T : ℂ))
    {H_iid : Fin R → Ω → Matrix (Fin N_R) (Fin N_T) ℂ}
    (hLaw : ∀ r, HasLaw (H_iid r) (stdComplexGaussianMatrix N_R N_T) μ) :
    (∫ ω, empiricalRxCov
        (fun r ↦ correlatedChannelMatrix C_rx R_rx C_tx R_tx (H_iid r ω)) ∂μ) =
      rxKernel C_rx R_rx := by
  have hsc : (((1 / ((R : ℝ) * (N_T : ℝ)) : ℝ) : ℂ) * ((R : ℂ) * (N_T : ℂ))) = 1 := by
    push_cast; exact one_div_mul_cancel (mul_ne_zero (Nat.cast_ne_zero.mpr hR)
      (Nat.cast_ne_zero.mpr hNT))
  simp_rw [empiricalRxCov_def]
  rw [integral_smul, integral_finset_sum_of_hasLaw hLaw
    (integrable_correlatedChannelMatrix_mul_conjTranspose C_rx R_rx C_tx R_tx),
    integral_correlatedChannelMatrix_mul_conjTranspose C_rx C_tx hR_rx hR_tx, htr,
    smul_smul, smul_smul, mul_assoc, hsc, one_smul]

/-- The Laplace spatial correlation kernel is Hermitian for all `η`, `dOverLambda`, and `u`. -/
theorem laplaceSpatialKernel_isHermitian {N : ℕ} (η dOverLambda : ℝ) (u : Fin N → ℝ) :
    (laplaceSpatialKernel η dOverLambda u).IsHermitian := by
  ext m n
  simp only [Matrix.conjTranspose_apply, laplaceSpatialKernel_apply, Complex.star_def,
    Complex.conj_ofReal]
  congr 2
  ring

/-- The Laplace spatial correlation kernel is positive semidefinite for all `η`, `dOverLambda`,
and `u : Fin N → ℝ`. -/
theorem laplaceSpatialKernel_posSemidef {N : ℕ} (η dOverLambda : ℝ) (u : Fin N → ℝ) :
    (laplaceSpatialKernel η dOverLambda u).PosSemidef := by
  by_cases h0 : η * dOverLambda = 0
  · have heq : laplaceSpatialKernel η dOverLambda u = Matrix.of fun _ _ ↦ (1 : ℂ) := by
      ext m n
      have hprod : -η ^ 2 * dOverLambda ^ 2 * (u m - u n) ^ 2 = 0 := by
        calc -η ^ 2 * dOverLambda ^ 2 * (u m - u n) ^ 2
            = -(η * dOverLambda) ^ 2 * (u m - u n) ^ 2 := by ring
          _ = 0 := by simp [h0]
      rw [laplaceSpatialKernel_apply, hprod, Real.exp_zero, Complex.ofReal_one]
      rfl
    rw [heq, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp [Matrix.conjTranspose_apply], fun x ↦ ?_⟩
    have hquad : star x ⬝ᵥ (Matrix.of fun _ _ ↦ (1 : ℂ)) *ᵥ x =
        star (∑ i : Fin N, x i) * ∑ i : Fin N, x i := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_sum, Finset.sum_mul,
        Finset.mul_sum, one_mul, Pi.star_apply]
      exact Finset.sum_comm
    rw [hquad]
    exact star_mul_self_nonneg _
  · have ht : 0 < (η * dOverLambda) ^ 2 := sq_pos_of_ne_zero h0
    let pts : Fin N → EuclideanSpace ℝ (Fin 1) := fun m ↦ WithLp.toLp 2 (fun _ ↦ u m)
    have hK_real :
        Matrix.PosSemidef (fun m n : Fin N ↦
          RadialBasis.gaussianKernel ((η * dOverLambda) ^ 2) (pts m) (pts n)) :=
      (RadialBasis.posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin 1)) ht).submatrix pts
    have hmat : laplaceSpatialKernel η dOverLambda u =
        (Matrix.of fun m n : Fin N ↦
          RadialBasis.gaussianKernel ((η * dOverLambda) ^ 2) (pts m) (pts n)).map
          Complex.ofReal := by
      ext m n
      have hdist : ‖pts m - pts n‖ ^ 2 = (u m - u n) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [pts]
      rw [Matrix.map_apply, Matrix.of_apply, laplaceSpatialKernel_apply,
        RadialBasis.gaussianKernel_def, hdist]
      congr 2
      ring
    rw [hmat]
    exact posSemidef_map_ofReal hK_real

private lemma intervalIntegral_finset_sum_complex {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℂ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have his : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume a b := by
      have hpi := IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      convert hpi using 1; ext x; simp
    have hfi := hf i (Finset.mem_insert_self i s)
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hfi his, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- The Bessel spatial correlation kernel is Hermitian for all `η`, `dOverLambda`, and `u`. -/
theorem besselSpatialKernel_isHermitian {N : ℕ} (η dOverLambda : ℝ) (u : Fin N → ℝ) :
    (besselSpatialKernel η dOverLambda u).IsHermitian := by
  ext m n
  simp [Matrix.conjTranspose_apply, abs_sub_comm]

/-- The Bessel spatial correlation kernel is positive semidefinite for all `η`, `dOverLambda`,
and `u : Fin N → ℝ`, proved via the Jacobi--Anger representation of `J₀`. -/
theorem besselSpatialKernel_posSemidef {N : ℕ} (η dOverLambda : ℝ) (u : Fin N → ℝ) :
    (besselSpatialKernel η dOverLambda u).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨besselSpatialKernel_isHermitian η dOverLambda u, fun x ↦ ?_⟩
  let a : ℝ := η * dOverLambda
  have hJ_even : ∀ m n : Fin N,
      Real.besselJ 0 (a * |u m - u n|) = Real.besselJ 0 (a * (u m - u n)) := fun m n ↦ by
    rcases le_total (u m) (u n) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), mul_neg]
      exact Real.even_besselJ_zero (a * (u m - u n))
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
  let S : ℝ → ℂ := fun θ ↦
    ∑ m : Fin N, x m * Complex.exp (-Complex.I * ((a * u m : ℝ) : ℂ) * (Real.cos θ : ℂ))
  have hS_cont : Continuous S := by dsimp only [S]; fun_prop
  have hquad_eq :
      (2 * Real.pi : ℂ) * (star x ⬝ᵥ (besselSpatialKernel η dOverLambda u *ᵥ x)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), star (S θ) * S θ := by
    have hpoint : ∀ θ : ℝ, star (S θ) * S θ =
        ∑ m : Fin N, ∑ n : Fin N,
          star (x m) * x n *
            Complex.exp (Complex.I * ((a * (u m - u n) : ℝ) : ℂ) * (Real.cos θ : ℂ)) := by
      intro θ
      have hstar_exp : ∀ m : Fin N,
          star (Complex.exp (-Complex.I * ((a * u m : ℝ) : ℂ) * (Real.cos θ : ℂ))) =
            Complex.exp (Complex.I * ((a * u m : ℝ) : ℂ) * (Real.cos θ : ℂ)) := fun m ↦ by
        rw [RCLike.star_def, ← Complex.exp_conj]
        congr 1; simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring
      have hSstar : star (S θ) = ∑ m : Fin N,
          star (x m) * Complex.exp (Complex.I * ((a * u m : ℝ) : ℂ) * (Real.cos θ : ℂ)) := by
        simp only [S, star_sum, star_mul, hstar_exp]
        exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
      rw [hSstar]; dsimp only [S]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      calc (star (x m) * Complex.exp (Complex.I * ((a * u m : ℝ) : ℂ) * (Real.cos θ : ℂ))) *
              (x n * Complex.exp (-Complex.I * ((a * u n : ℝ) : ℂ) * (Real.cos θ : ℂ)))
          = star (x m) * x n * (Complex.exp (Complex.I * ((a * u m : ℝ) : ℂ) * (Real.cos θ : ℂ)) *
              Complex.exp (-Complex.I * ((a * u n : ℝ) : ℂ) * (Real.cos θ : ℂ))) := by ring
        _ = star (x m) * x n *
              Complex.exp (Complex.I * ((a * (u m - u n) : ℝ) : ℂ) * (Real.cos θ : ℂ)) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
    have hint_pair : ∀ m n : Fin N,
        IntervalIntegrable
          (fun θ : ℝ ↦ star (x m) * x n *
            Complex.exp (Complex.I * ((a * (u m - u n) : ℝ) : ℂ) * (Real.cos θ : ℂ)))
          volume 0 (2 * Real.pi) := fun m n ↦
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
    have hint_row : ∀ m : Fin N,
        IntervalIntegrable
          (fun θ : ℝ ↦ ∑ n : Fin N, star (x m) * x n *
            Complex.exp (Complex.I * ((a * (u m - u n) : ℝ) : ℂ) * (Real.cos θ : ℂ)))
          volume 0 (2 * Real.pi) := fun m ↦ by
      have hpi := IntervalIntegrable.sum Finset.univ fun n _ ↦ hint_pair m n
      convert hpi using 1; ext θ; simp
    calc (2 * Real.pi : ℂ) * (star x ⬝ᵥ (besselSpatialKernel η dOverLambda u *ᵥ x))
        = ∑ m : Fin N, ∑ n : Fin N,
            star (x m) * x n *
              ((2 * Real.pi : ℂ) * (Real.besselJ 0 (a * (u m - u n)) : ℂ)) := by
          simp only [dotProduct, Matrix.mulVec, besselSpatialKernel_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
          change (2 * Real.pi : ℂ) * (star (x m) *
            ((Real.besselJ 0 (a * |u m - u n|) : ℂ) * x n)) = _
          rw [hJ_even m n]; ring
      _ = ∑ m : Fin N, ∑ n : Fin N,
            star (x m) * x n *
              ∫ θ in (0 : ℝ)..(2 * Real.pi),
                Complex.exp (Complex.I * ((a * (u m - u n) : ℝ) : ℂ) * (Real.cos θ : ℂ)) := by
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
          have hja := Real.integral_exp_I_mul_cos_sub (a * (u m - u n)) 0
          simp only [sub_zero] at hja; rw [hja]
      _ = ∑ m : Fin N, ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ∑ n : Fin N, star (x m) * x n *
              Complex.exp (Complex.I * ((a * (u m - u n) : ℝ) : ℂ) * (Real.cos θ : ℂ)) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp_rw [← intervalIntegral.integral_const_mul]
          exact (intervalIntegral_finset_sum_complex fun n _ ↦ hint_pair m n).symm
      _ = ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ∑ m : Fin N, ∑ n : Fin N,
              star (x m) * x n *
                Complex.exp (Complex.I * ((a * (u m - u n) : ℝ) : ℂ) * (Real.cos θ : ℂ)) :=
          (intervalIntegral_finset_sum_complex fun m _ ↦ hint_row m).symm
      _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), star (S θ) * S θ :=
          intervalIntegral.integral_congr fun θ _ ↦ (hpoint θ).symm
  have hreal_int :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), star (S θ) * S θ =
        ((∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S θ‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm : ∀ θ : ℝ, star (S θ) * S θ = ((‖S θ‖ ^ 2 : ℝ) : ℂ) := fun θ ↦ by
      rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
    simp_rw [hnorm]
    exact Complex.ofRealCLM.intervalIntegral_comp_comm
      ((Continuous.pow hS_cont.norm 2).intervalIntegrable 0 (2 * Real.pi))
  have hint_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S θ‖ ^ 2 :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦ sq_nonneg _
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by positivity
  have hsol : star x ⬝ᵥ (besselSpatialKernel η dOverLambda u *ᵥ x) =
      (((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S θ‖ ^ 2 : ℝ) : ℂ) := by
    rw [hreal_int] at hquad_eq
    have h1 := congrArg ((2 * Real.pi : ℂ)⁻¹ * ·) hquad_eq
    rw [← mul_assoc, inv_mul_cancel₀ h2pi_ne, one_mul] at h1
    exact h1.trans (by push_cast; rfl)
  rw [hsol]
  exact Complex.zero_le_real.mpr (mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) hint_nn)

/-- Real-valuedness under conjugation: `(laplaceSpatialKernel η dOverLambda u).map star` equals
`laplaceSpatialKernel η dOverLambda u`. -/
theorem laplaceSpatialKernel_map_star {N : ℕ} (η dOverLambda : ℝ) (u : Fin N → ℝ) :
    (laplaceSpatialKernel η dOverLambda u).map star = laplaceSpatialKernel η dOverLambda u := by
  ext m n
  rw [Matrix.map_apply, laplaceSpatialKernel_apply, Complex.star_def, Complex.conj_ofReal]

/-- Real-valuedness under conjugation: `(besselSpatialKernel η dOverLambda u).map star` equals
`besselSpatialKernel η dOverLambda u`. -/
theorem besselSpatialKernel_map_star {N : ℕ} (η dOverLambda : ℝ) (u : Fin N → ℝ) :
    (besselSpatialKernel η dOverLambda u).map star = besselSpatialKernel η dOverLambda u := by
  ext m n
  simp

/-- Positive semidefiniteness of the composite coupled kernel with Laplace spatial correlation
matrices on arbitrary coordinates `u_T`, `u_R` (in particular `ulaCenteredPos`). -/
theorem compositeCoupledKernel_laplace_posSemidef {N_T N_R : ℕ}
    (C_tx : Matrix (Fin N_T) (Fin N_T) ℂ) (C_rx : Matrix (Fin N_R) (Fin N_R) ℂ)
    (η dOverLambda : ℝ) (u_T : Fin N_T → ℝ) (u_R : Fin N_R → ℝ) :
    (compositeCoupledKernel C_tx (laplaceSpatialKernel η dOverLambda u_T)
      C_rx (laplaceSpatialKernel η dOverLambda u_R)).PosSemidef :=
  compositeCoupledKernel_posSemidef C_tx C_rx
    (laplaceSpatialKernel_posSemidef η dOverLambda u_T)
    (laplaceSpatialKernel_posSemidef η dOverLambda u_R)

/-- Positive semidefiniteness of the composite coupled kernel with Bessel spatial correlation
matrices on arbitrary coordinates `u_T`, `u_R` (in particular `ulaCenteredPos`). -/
theorem compositeCoupledKernel_bessel_posSemidef {N_T N_R : ℕ}
    (C_tx : Matrix (Fin N_T) (Fin N_T) ℂ) (C_rx : Matrix (Fin N_R) (Fin N_R) ℂ)
    (η dOverLambda : ℝ) (u_T : Fin N_T → ℝ) (u_R : Fin N_R → ℝ) :
    (compositeCoupledKernel C_tx (besselSpatialKernel η dOverLambda u_T)
      C_rx (besselSpatialKernel η dOverLambda u_R)).PosSemidef :=
  compositeCoupledKernel_posSemidef C_tx C_rx
    (besselSpatialKernel_posSemidef η dOverLambda u_T)
    (besselSpatialKernel_posSemidef η dOverLambda u_R)

/-- Equivalence between `exp (mlGaussianLogLik SigmaY y)` and the proper complex Gaussian density
`TauCeti.Probability.properComplexGaussianPDFReal 0 SigmaY y` when `SigmaY.PosDef`. -/
theorem exp_mlGaussianLogLik_eq_properComplexGaussianPDFReal {β : Type*} [Fintype β]
    [DecidableEq β] {SigmaY : Matrix β β ℂ} (hSigmaY : SigmaY.PosDef) (y : β → ℂ) :
    Real.exp (mlGaussianLogLik SigmaY y) =
      TauCeti.Probability.properComplexGaussianPDFReal 0 SigmaY y := by
  have hdet_pos : 0 < SigmaY.det.re := (Complex.pos_iff.mp hSigmaY.det_pos).1
  rw [mlGaussianLogLik_def, TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 y hSigmaY,
    sub_zero, Real.exp_sub, Real.exp_sub, Real.exp_nat_mul, Real.exp_log Real.pi_pos,
    Real.exp_log hdet_pos, div_div]

/-- Logarithmic likelihood identity `mlGaussianLogLik SigmaY y = log P(y | 0, SigmaY)` when
`SigmaY.PosDef`. -/
theorem mlGaussianLogLik_eq_log_properComplexGaussianPDFReal {β : Type*} [Fintype β]
    [DecidableEq β] {SigmaY : Matrix β β ℂ} (hSigmaY : SigmaY.PosDef) (y : β → ℂ) :
    mlGaussianLogLik SigmaY y =
      Real.log (TauCeti.Probability.properComplexGaussianPDFReal 0 SigmaY y) := by
  rw [← exp_mlGaussianLogLik_eq_properComplexGaussianPDFReal hSigmaY y, Real.log_exp]

/-- Outer-product sum form of `Hᵀ * H.map star` over receive rows. -/
theorem transpose_mul_map_star_eq_sum_vecMulVec {N_R N_T : ℕ}
    (H : Matrix (Fin N_R) (Fin N_T) ℂ) :
    Hᵀ * H.map star = ∑ n : Fin N_R, Matrix.vecMulVec (H n) (star (H n)) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Outer-product sum form of `H * Hᴴ` over transmit columns. -/
theorem mul_conjTranspose_eq_sum_vecMulVec {N_R N_T : ℕ}
    (H : Matrix (Fin N_R) (Fin N_T) ℂ) :
    H * Hᴴ = ∑ n : Fin N_T, Matrix.vecMulVec (fun r ↦ H r n) (star fun r ↦ H r n) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Single-step adaptive transmit kernel update preserves Hermiticity. -/
theorem adaptiveTxKernelStep_isHermitian {N_R N_T : ℕ} (t_f : ℕ)
    {SigmaT_prev : Matrix (Fin N_T) (Fin N_T) ℂ} (hS : SigmaT_prev.IsHermitian)
    (H_hat : Matrix (Fin N_R) (Fin N_T) ℂ) :
    (adaptiveTxKernelStep t_f SigmaT_prev H_hat).IsHermitian := by
  have htr : H_hatᵀ * H_hat.map star = (H_hatᴴ * H_hat).map star := by
    ext i j; simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply]
  rw [adaptiveTxKernelStep_def, htr]
  have hgram : ((H_hatᴴ * H_hat).map star).IsHermitian :=
    (posSemidef_map_star (Matrix.posSemidef_conjTranspose_mul_self H_hat)).isHermitian
  exact (hS.smul (Complex.conj_ofReal _)).add (hgram.smul (Complex.conj_ofReal _))

/-- Single-step adaptive transmit kernel update preserves positive semidefiniteness for
`1 ≤ t_f`. -/
theorem adaptiveTxKernelStep_posSemidef {N_R N_T : ℕ} {t_f : ℕ} (ht : 1 ≤ t_f)
    {SigmaT_prev : Matrix (Fin N_T) (Fin N_T) ℂ} (hS : SigmaT_prev.PosSemidef)
    (H_hat : Matrix (Fin N_R) (Fin N_T) ℂ) :
    (adaptiveTxKernelStep t_f SigmaT_prev H_hat).PosSemidef := by
  have htr : H_hatᵀ * H_hat.map star = (H_hatᴴ * H_hat).map star := by
    ext i j; simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply]
  rw [adaptiveTxKernelStep_def, htr]
  have hc1 : (0 : ℝ) ≤ (t_f - 1 : ℝ) / (t_f : ℝ) := by
    have ht1 : (1 : ℝ) ≤ (t_f : ℝ) := by exact_mod_cast ht
    exact div_nonneg (sub_nonneg.mpr ht1) (by positivity)
  have hc2 : (0 : ℝ) ≤ 1 / ((t_f : ℝ) * (N_R : ℝ)) := by positivity
  exact (hS.smul (Complex.zero_le_real.mpr hc1)).add
    ((posSemidef_map_star (Matrix.posSemidef_conjTranspose_mul_self H_hat)).smul
      (Complex.zero_le_real.mpr hc2))

/-- Single-step adaptive receive kernel update preserves Hermiticity. -/
theorem adaptiveRxKernelStep_isHermitian {N_R N_T : ℕ} (t_f : ℕ)
    {SigmaR_prev : Matrix (Fin N_R) (Fin N_R) ℂ} (hS : SigmaR_prev.IsHermitian)
    (H_hat : Matrix (Fin N_R) (Fin N_T) ℂ) :
    (adaptiveRxKernelStep t_f SigmaR_prev H_hat).IsHermitian := by
  rw [adaptiveRxKernelStep_def]
  have hgram : (H_hat * H_hatᴴ).IsHermitian := by
    have h := (Matrix.posSemidef_conjTranspose_mul_self H_hatᴴ).isHermitian
    simpa [Matrix.conjTranspose_conjTranspose] using h
  exact (hS.smul (Complex.conj_ofReal _)).add (hgram.smul (Complex.conj_ofReal _))

/-- Single-step adaptive receive kernel update preserves positive semidefiniteness for
`1 ≤ t_f`. -/
theorem adaptiveRxKernelStep_posSemidef {N_R N_T : ℕ} {t_f : ℕ} (ht : 1 ≤ t_f)
    {SigmaR_prev : Matrix (Fin N_R) (Fin N_R) ℂ} (hS : SigmaR_prev.PosSemidef)
    (H_hat : Matrix (Fin N_R) (Fin N_T) ℂ) :
    (adaptiveRxKernelStep t_f SigmaR_prev H_hat).PosSemidef := by
  rw [adaptiveRxKernelStep_def]
  have hc1 : (0 : ℝ) ≤ (t_f - 1 : ℝ) / (t_f : ℝ) := by
    have ht1 : (1 : ℝ) ≤ (t_f : ℝ) := by exact_mod_cast ht
    exact div_nonneg (sub_nonneg.mpr ht1) (by positivity)
  have hc2 : (0 : ℝ) ≤ 1 / ((t_f : ℝ) * (N_T : ℝ)) := by positivity
  have hgram : (H_hat * H_hatᴴ).PosSemidef := by
    simpa [Matrix.conjTranspose_conjTranspose] using
      Matrix.posSemidef_conjTranspose_mul_self H_hatᴴ
  exact (hS.smul (Complex.zero_le_real.mpr hc1)).add
    (hgram.smul (Complex.zero_le_real.mpr hc2))

/-- Adaptive transmit kernel trajectory `Σ̂_T^{(t)}` over frames `t = 0, 1, …`, updating at frame
`t + 1` via `adaptiveTxKernelStep (t + 1) _ (H_hat t)`. -/
noncomputable def adaptiveTxKernelSeq {N_R N_T : ℕ} (SigmaT_0 : Matrix (Fin N_T) (Fin N_T) ℂ)
    (H_hat : ℕ → Matrix (Fin N_R) (Fin N_T) ℂ) : ℕ → Matrix (Fin N_T) (Fin N_T) ℂ
  | 0 => SigmaT_0
  | t + 1 => adaptiveTxKernelStep (t + 1) (adaptiveTxKernelSeq SigmaT_0 H_hat t) (H_hat t)

lemma adaptiveTxKernelSeq_def {N_R N_T : ℕ} (SigmaT_0 : Matrix (Fin N_T) (Fin N_T) ℂ)
    (H_hat : ℕ → Matrix (Fin N_R) (Fin N_T) ℂ) :
    adaptiveTxKernelSeq SigmaT_0 H_hat = fun t ↦ match t with
      | 0 => SigmaT_0
      | m + 1 =>
          adaptiveTxKernelStep (m + 1) (adaptiveTxKernelSeq SigmaT_0 H_hat m) (H_hat m) := by
  funext t; cases t <;> rfl

@[simp, grind =]
theorem adaptiveTxKernelSeq_zero {N_R N_T : ℕ} (SigmaT_0 : Matrix (Fin N_T) (Fin N_T) ℂ)
    (H_hat : ℕ → Matrix (Fin N_R) (Fin N_T) ℂ) :
    adaptiveTxKernelSeq SigmaT_0 H_hat 0 = SigmaT_0 := by
  rw [adaptiveTxKernelSeq_def]

@[simp, grind =]
theorem adaptiveTxKernelSeq_succ {N_R N_T : ℕ} (SigmaT_0 : Matrix (Fin N_T) (Fin N_T) ℂ)
    (H_hat : ℕ → Matrix (Fin N_R) (Fin N_T) ℂ) (t : ℕ) :
    adaptiveTxKernelSeq SigmaT_0 H_hat (t + 1) =
      adaptiveTxKernelStep (t + 1) (adaptiveTxKernelSeq SigmaT_0 H_hat t) (H_hat t) :=
  congrFun (adaptiveTxKernelSeq_def SigmaT_0 H_hat) (t + 1)

/-- Adaptive receive kernel trajectory `Σ̂_R^{(t)}` over frames `t = 0, 1, …`, updating at frame
`t + 1` via `adaptiveRxKernelStep (t + 1) _ (H_hat t)`. -/
noncomputable def adaptiveRxKernelSeq {N_R N_T : ℕ} (SigmaR_0 : Matrix (Fin N_R) (Fin N_R) ℂ)
    (H_hat : ℕ → Matrix (Fin N_R) (Fin N_T) ℂ) : ℕ → Matrix (Fin N_R) (Fin N_R) ℂ
  | 0 => SigmaR_0
  | t + 1 => adaptiveRxKernelStep (t + 1) (adaptiveRxKernelSeq SigmaR_0 H_hat t) (H_hat t)

lemma adaptiveRxKernelSeq_def {N_R N_T : ℕ} (SigmaR_0 : Matrix (Fin N_R) (Fin N_R) ℂ)
    (H_hat : ℕ → Matrix (Fin N_R) (Fin N_T) ℂ) :
    adaptiveRxKernelSeq SigmaR_0 H_hat = fun t ↦ match t with
      | 0 => SigmaR_0
      | m + 1 =>
          adaptiveRxKernelStep (m + 1) (adaptiveRxKernelSeq SigmaR_0 H_hat m) (H_hat m) := by
  funext t; cases t <;> rfl

@[simp, grind =]
theorem adaptiveRxKernelSeq_zero {N_R N_T : ℕ} (SigmaR_0 : Matrix (Fin N_R) (Fin N_R) ℂ)
    (H_hat : ℕ → Matrix (Fin N_R) (Fin N_T) ℂ) :
    adaptiveRxKernelSeq SigmaR_0 H_hat 0 = SigmaR_0 := by
  rw [adaptiveRxKernelSeq_def]

@[simp, grind =]
theorem adaptiveRxKernelSeq_succ {N_R N_T : ℕ} (SigmaR_0 : Matrix (Fin N_R) (Fin N_R) ℂ)
    (H_hat : ℕ → Matrix (Fin N_R) (Fin N_T) ℂ) (t : ℕ) :
    adaptiveRxKernelSeq SigmaR_0 H_hat (t + 1) =
      adaptiveRxKernelStep (t + 1) (adaptiveRxKernelSeq SigmaR_0 H_hat t) (H_hat t) :=
  congrFun (adaptiveRxKernelSeq_def SigmaR_0 H_hat) (t + 1)

/-- Every iterate of `adaptiveTxKernelSeq` is positive semidefinite if `SigmaT_0.PosSemidef`. -/
theorem adaptiveTxKernelSeq_posSemidef {N_R N_T : ℕ}
    {SigmaT_0 : Matrix (Fin N_T) (Fin N_T) ℂ} (hS : SigmaT_0.PosSemidef)
    (H_hat : ℕ → Matrix (Fin N_R) (Fin N_T) ℂ) (t : ℕ) :
    (adaptiveTxKernelSeq SigmaT_0 H_hat t).PosSemidef := by
  induction t with
  | zero => exact hS
  | succ t ih => exact adaptiveTxKernelStep_posSemidef (Nat.succ_pos t) ih (H_hat t)

/-- Every iterate of `adaptiveRxKernelSeq` is positive semidefinite if `SigmaR_0.PosSemidef`. -/
theorem adaptiveRxKernelSeq_posSemidef {N_R N_T : ℕ}
    {SigmaR_0 : Matrix (Fin N_R) (Fin N_R) ℂ} (hS : SigmaR_0.PosSemidef)
    (H_hat : ℕ → Matrix (Fin N_R) (Fin N_T) ℂ) (t : ℕ) :
    (adaptiveRxKernelSeq SigmaR_0 H_hat t).PosSemidef := by
  induction t with
  | zero => exact hS
  | succ t ih => exact adaptiveRxKernelStep_posSemidef (Nat.succ_pos t) ih (H_hat t)

private lemma adaptive_avg_scalar_step (m : ℕ) (D : ℝ) :
    (((((m + 2 : ℕ) : ℝ) - 1) / ((m + 2 : ℕ) : ℝ)) * (1 / (((m + 1 : ℕ) : ℝ) * D))) =
      1 / (((m + 2 : ℕ) : ℝ) * D) := by
  by_cases hD : D = 0
  · simp [hD]
  · have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp [hD, hm1, hm2]
    ring

/-- Exact finite-frame empirical average formula for `adaptiveTxKernelSeq` (`1 ≤ T_f`),
independent of `SigmaT_0` (in particular `SigmaT_0 = 1`). -/
theorem adaptiveTxKernelSeq_eq_avg {N_R N_T T_f : ℕ} (hTf : 1 ≤ T_f)
    (SigmaT_0 : Matrix (Fin N_T) (Fin N_T) ℂ) (H_hat : ℕ → Matrix (Fin N_R) (Fin N_T) ℂ) :
    adaptiveTxKernelSeq SigmaT_0 H_hat T_f =
      ((1 / ((T_f : ℝ) * (N_R : ℝ)) : ℝ) : ℂ) •
        ∑ k : Fin T_f, (H_hat k)ᵀ * (H_hat k).map star := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T_f ≠ 0)
  clear hTf
  induction m with
  | zero =>
    rw [adaptiveTxKernelSeq_succ, adaptiveTxKernelSeq_zero, adaptiveTxKernelStep_def]
    simp
  | succ m ih =>
    rw [adaptiveTxKernelSeq_succ, ih, adaptiveTxKernelStep_def, smul_smul,
      Fin.sum_univ_castSucc (n := m + 1), smul_add, ← Complex.ofReal_mul,
      adaptive_avg_scalar_step]
    rfl

/-- Exact finite-frame empirical average formula for `adaptiveRxKernelSeq` (`1 ≤ T_f`),
independent of `SigmaR_0` (in particular `SigmaR_0 = 1`). -/
theorem adaptiveRxKernelSeq_eq_avg {N_R N_T T_f : ℕ} (hTf : 1 ≤ T_f)
    (SigmaR_0 : Matrix (Fin N_R) (Fin N_R) ℂ) (H_hat : ℕ → Matrix (Fin N_R) (Fin N_T) ℂ) :
    adaptiveRxKernelSeq SigmaR_0 H_hat T_f =
      ((1 / ((T_f : ℝ) * (N_T : ℝ)) : ℝ) : ℂ) •
        ∑ k : Fin T_f, H_hat k * (H_hat k)ᴴ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T_f ≠ 0)
  clear hTf
  induction m with
  | zero =>
    rw [adaptiveRxKernelSeq_succ, adaptiveRxKernelSeq_zero, adaptiveRxKernelStep_def]
    simp
  | succ m ih =>
    rw [adaptiveRxKernelSeq_succ, ih, adaptiveRxKernelStep_def, smul_smul,
      Fin.sum_univ_castSucc (n := m + 1), smul_add, ← Complex.ofReal_mul,
      adaptive_avg_scalar_step]
    rfl

/-- Inverse of column-major channel vectorization `Matrix.vec`, reshaping
`h : Fin N_T × Fin N_R → ℂ` into an `N_R × N_T` channel matrix. -/
def unvecChannel {N_T N_R : ℕ} (h : Fin N_T × Fin N_R → ℂ) : Matrix (Fin N_R) (Fin N_T) ℂ :=
  Matrix.of fun r t ↦ h (t, r)

lemma unvecChannel_def {N_T N_R : ℕ} (h : Fin N_T × Fin N_R → ℂ) :
    unvecChannel h = Matrix.of fun r t ↦ h (t, r) := by rfl

@[simp, grind =]
theorem unvecChannel_apply {N_T N_R : ℕ} (h : Fin N_T × Fin N_R → ℂ)
    (r : Fin N_R) (t : Fin N_T) : unvecChannel h r t = h (t, r) := by rfl

@[simp, grind =]
theorem vec_unvecChannel {N_T N_R : ℕ} (h : Fin N_T × Fin N_R → ℂ) :
    (unvecChannel h).vec = h := by ext ⟨t, r⟩; rfl

@[simp, grind =]
theorem unvecChannel_vec {N_T N_R : ℕ} (H : Matrix (Fin N_R) (Fin N_T) ℂ) :
    unvecChannel H.vec = H := by ext r t; rfl

/-- Hermitian part `(1 / 2) • (M + Mᴴ)` of a square complex matrix `M`. -/
noncomputable def hermPart {n : Type*} (M : Matrix n n ℂ) : Matrix n n ℂ :=
  ((2⁻¹ : ℝ) : ℂ) • (M + Mᴴ)

lemma hermPart_def {n : Type*} (M : Matrix n n ℂ) :
    hermPart M = ((2⁻¹ : ℝ) : ℂ) • (M + Mᴴ) := by rfl

/-- The Hermitian part `hermPart M` is Hermitian for every square complex matrix `M`. -/
theorem hermPart_isHermitian {n : Type*} (M : Matrix n n ℂ) : (hermPart M).IsHermitian := by
  ext i j
  simp only [hermPart_def, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul, star_mul', star_add, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  ring

/-- If `M` is already Hermitian, `hermPart M` equals `M`. -/
@[simp]
theorem hermPart_eq_self {n : Type*} {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    hermPart M = M := by
  rw [hermPart_def, hM.eq]
  ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring

/-- Descending real eigenvalues of `hermPart M` indexed on `Fin N`. -/
noncomputable def hermEigenvalues {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : Fin N → ℝ :=
  fun i ↦ (hermPart_isHermitian M).eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm i)

lemma hermEigenvalues_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    hermEigenvalues M =
      fun i ↦ (hermPart_isHermitian M).eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm i) := by
  rfl

/-- Orthonormal eigenvectors of `hermPart M` ordered to match descending `hermEigenvalues M`. -/
noncomputable def hermEigenvectors {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    Fin N → Fin N → ℂ :=
  let σ := (finCongr (Fintype.card_fin N).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))))
  fun i r ↦ ((hermPart_isHermitian M).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) r (σ i)

lemma hermEigenvectors_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    hermEigenvectors M =
      let σ := (finCongr (Fintype.card_fin N).symm).trans
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))))
      fun i r ↦
        ((hermPart_isHermitian M).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) r (σ i) := by
  rfl

/-- Orthonormality of `hermEigenvectors M`: `star (a i₁) ⬝ᵥ a i₂ = δ_{i₁, i₂}`. -/
theorem hermEigenvectors_orthonormal {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (i₁ i₂ : Fin N) :
    star (hermEigenvectors M i₁) ⬝ᵥ hermEigenvectors M i₂ = if i₁ = i₂ then 1 else 0 := by
  let hH := hermPart_isHermitian M
  let V : Matrix (Fin N) (Fin N) ℂ := hH.eigenvectorUnitary
  let σ := (finCongr (Fintype.card_fin N).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))))
  have hU : (Vᴴ * V) (σ i₁) (σ i₂) = (1 : Matrix (Fin N) (Fin N) ℂ) (σ i₁) (σ i₂) :=
    congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop) (σ i₁)) (σ i₂)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, σ.injective.eq_iff]
    at hU
  exact hU

private lemma hermPart_spectral_decomp {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    hermPart M = (Matrix.of fun r i ↦ hermEigenvectors M i r) *
      Matrix.diagonal (fun i ↦ (hermEigenvalues M i : ℂ)) *
      (Matrix.of fun r i ↦ hermEigenvectors M i r)ᴴ := by
  let hH := hermPart_isHermitian M
  let V : Matrix (Fin N) (Fin N) ℂ := hH.eigenvectorUnitary
  let σ := (finCongr (Fintype.card_fin N).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))))
  have hsp := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hsp
  conv_lhs => rw [hsp]
  ext r s
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine (σ.sum_comp (fun k ↦ V r k * ((RCLike.ofReal ∘ hH.eigenvalues) k : ℂ) *
    star (V s k))).symm.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hev : hH.eigenvalues (σ k) = hermEigenvalues M k := by
    simp [Matrix.IsHermitian.eigenvalues, hermEigenvalues_def, σ, Fin.cast]
  change V r (σ k) * (hH.eigenvalues (σ k) : ℂ) * star (V s (σ k)) =
    V r (σ k) * (hermEigenvalues M k : ℂ) * star (V s (σ k))
  rw [hev]

/-- Spectral decomposition of a Hermitian Kronecker kernel `SigmaT ⊗ₖ SigmaR` in terms of
`hermEigenvectors` and `hermEigenvalues`. -/
theorem hermEigenvectors_kronecker_evd {N_T N_R : ℕ}
    {SigmaT : Matrix (Fin N_T) (Fin N_T) ℂ} {SigmaR : Matrix (Fin N_R) (Fin N_R) ℂ}
    (hT : SigmaT.IsHermitian) (hR : SigmaR.IsHermitian) :
    SigmaT ⊗ₖ SigmaR =
      posteriorEigenKernel (hermEigenvectors SigmaT) (hermEigenvectors SigmaR)
        (fun i j ↦ hermEigenvalues SigmaT i * hermEigenvalues SigmaR j) := by
  have hST := (hermPart_eq_self hT).symm.trans (hermPart_spectral_decomp SigmaT)
  have hSR := (hermPart_eq_self hR).symm.trans (hermPart_spectral_decomp SigmaR)
  conv_lhs => rw [hST, hSR]
  rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, Matrix.diagonal_kronecker_diagonal,
    ← Matrix.conjTranspose_kronecker]
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.mul_apply, Matrix.kronecker_apply, Matrix.diagonal_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, posteriorEigenKernel_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fintype.sum_prod_type, star_mul']
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by push_cast; ring

/-- Greedy 2D ice-filling pilot precoder family across `Q` time slots constructed from the
Hermitian parts of prior kernels `(SigmaT, SigmaR)`. -/
noncomputable def closedLoop2DIFPrecoder {N_T N_R : ℕ} [NeZero N_T]
    (Q : ℕ) (P σsq : ℝ) (N_RF : ℕ)
    (SigmaT : Matrix (Fin N_T) (Fin N_T) ℂ) (SigmaR : Matrix (Fin N_R) (Fin N_R) ℂ) :
    Fin Q → Fin N_T → ℂ := fun q ↦
  greedy2DIFPrecoder P σsq N_RF (hermEigenvectors SigmaT)
    (fun i j ↦ hermEigenvalues SigmaT i * hermEigenvalues SigmaR j) q

lemma closedLoop2DIFPrecoder_def {N_T N_R : ℕ} [NeZero N_T]
    (Q : ℕ) (P σsq : ℝ) (N_RF : ℕ)
    (SigmaT : Matrix (Fin N_T) (Fin N_T) ℂ) (SigmaR : Matrix (Fin N_R) (Fin N_R) ℂ) :
    closedLoop2DIFPrecoder Q P σsq N_RF SigmaT SigmaR = fun q : Fin Q ↦
      greedy2DIFPrecoder P σsq N_RF (hermEigenvectors SigmaT)
        (fun i j ↦ hermEigenvalues SigmaT i * hermEigenvalues SigmaR j) q := by rfl

@[simp, grind =]
theorem closedLoop2DIFPrecoder_apply {N_T N_R : ℕ} [NeZero N_T]
    (Q : ℕ) (P σsq : ℝ) (N_RF : ℕ)
    (SigmaT : Matrix (Fin N_T) (Fin N_T) ℂ) (SigmaR : Matrix (Fin N_R) (Fin N_R) ℂ) (q : Fin Q) :
    closedLoop2DIFPrecoder Q P σsq N_RF SigmaT SigmaR q =
      greedy2DIFPrecoder P σsq N_RF (hermEigenvectors SigmaT)
        (fun i j ↦ hermEigenvalues SigmaT i * hermEigenvalues SigmaR j) q := by rfl

/-- Greedy 2D ice-filling analog combiner family across `Q` time slots constructed from the
Hermitian parts of prior kernels `(SigmaT, SigmaR)`. -/
noncomputable def closedLoop2DIFCombiner {N_T N_R N_RF : ℕ} [NeZero N_T]
    (Q : ℕ) (P σsq : ℝ) (hRF : N_RF ≤ N_R)
    (SigmaT : Matrix (Fin N_T) (Fin N_T) ℂ) (SigmaR : Matrix (Fin N_R) (Fin N_R) ℂ) :
    Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ := fun q ↦
  greedy2DIFCombiner P σsq (hermEigenvectors SigmaR)
    (fun i j ↦ hermEigenvalues SigmaT i * hermEigenvalues SigmaR j) q hRF

lemma closedLoop2DIFCombiner_def {N_T N_R N_RF : ℕ} [NeZero N_T]
    (Q : ℕ) (P σsq : ℝ) (hRF : N_RF ≤ N_R)
    (SigmaT : Matrix (Fin N_T) (Fin N_T) ℂ) (SigmaR : Matrix (Fin N_R) (Fin N_R) ℂ) :
    closedLoop2DIFCombiner Q P σsq hRF SigmaT SigmaR = fun q : Fin Q ↦
      greedy2DIFCombiner P σsq (hermEigenvectors SigmaR)
        (fun i j ↦ hermEigenvalues SigmaT i * hermEigenvalues SigmaR j) q hRF := by rfl

@[simp, grind =]
theorem closedLoop2DIFCombiner_apply {N_T N_R N_RF : ℕ} [NeZero N_T]
    (Q : ℕ) (P σsq : ℝ) (hRF : N_RF ≤ N_R)
    (SigmaT : Matrix (Fin N_T) (Fin N_T) ℂ) (SigmaR : Matrix (Fin N_R) (Fin N_R) ℂ) (q : Fin Q) :
    closedLoop2DIFCombiner Q P σsq hRF SigmaT SigmaR q =
      greedy2DIFCombiner P σsq (hermEigenvectors SigmaR)
        (fun i j ↦ hermEigenvalues SigmaT i * hermEigenvalues SigmaR j) q hRF := by rfl

/-- Single-frame closed-loop 2D ice-filling + LMMSE channel matrix estimate from prior kernels
`(SigmaT, SigmaR)` and received pilot vector `y : Fin Q × Fin N_RF → ℂ`. -/
noncomputable def closedLoop2DIFEstimate {N_T N_R N_RF : ℕ} [NeZero N_T]
    (Q : ℕ) (P σsq : ℝ) (hRF : N_RF ≤ N_R)
    (SigmaT : Matrix (Fin N_T) (Fin N_T) ℂ) (SigmaR : Matrix (Fin N_R) (Fin N_R) ℂ)
    (y : Fin Q × Fin N_RF → ℂ) : Matrix (Fin N_R) (Fin N_T) ℂ :=
  unvecChannel
    (lmmsePosteriorMean (SigmaT ⊗ₖ SigmaR)
      (obsBlockMatrix (closedLoop2DIFPrecoder Q P σsq N_RF SigmaT SigmaR)
        (closedLoop2DIFCombiner Q P σsq hRF SigmaT SigmaR))
      (noiseCovMatrix σsq (closedLoop2DIFCombiner Q P σsq hRF SigmaT SigmaR)) y)

lemma closedLoop2DIFEstimate_def {N_T N_R N_RF : ℕ} [NeZero N_T]
    (Q : ℕ) (P σsq : ℝ) (hRF : N_RF ≤ N_R)
    (SigmaT : Matrix (Fin N_T) (Fin N_T) ℂ) (SigmaR : Matrix (Fin N_R) (Fin N_R) ℂ)
    (y : Fin Q × Fin N_RF → ℂ) :
    closedLoop2DIFEstimate Q P σsq hRF SigmaT SigmaR y =
      unvecChannel
        (lmmsePosteriorMean (SigmaT ⊗ₖ SigmaR)
          (obsBlockMatrix (closedLoop2DIFPrecoder Q P σsq N_RF SigmaT SigmaR)
            (closedLoop2DIFCombiner Q P σsq hRF SigmaT SigmaR))
          (noiseCovMatrix σsq (closedLoop2DIFCombiner Q P σsq hRF SigmaT SigmaR)) y) := by rfl

/-- Vectorizing `closedLoop2DIFEstimate` recovers the exact LMMSE posterior mean under the greedy
2D ice-filling observation block matrix and colored noise covariance. -/
@[simp, grind =]
theorem vec_closedLoop2DIFEstimate {N_T N_R N_RF : ℕ} [NeZero N_T]
    (Q : ℕ) (P σsq : ℝ) (hRF : N_RF ≤ N_R)
    (SigmaT : Matrix (Fin N_T) (Fin N_T) ℂ) (SigmaR : Matrix (Fin N_R) (Fin N_R) ℂ)
    (y : Fin Q × Fin N_RF → ℂ) :
    (closedLoop2DIFEstimate Q P σsq hRF SigmaT SigmaR y).vec =
      lmmsePosteriorMean (SigmaT ⊗ₖ SigmaR)
        (obsBlockMatrix (closedLoop2DIFPrecoder Q P σsq N_RF SigmaT SigmaR)
          (closedLoop2DIFCombiner Q P σsq hRF SigmaT SigmaR))
        (noiseCovMatrix σsq (closedLoop2DIFCombiner Q P σsq hRF SigmaT SigmaR)) y := by
  simp [closedLoop2DIFEstimate_def]

/-- Within `closedLoop2DIFEstimate`, every combiner `W q` has orthonormal columns
`(W q)ᴴ * W q = 1`, the induced noise covariance simplifies to `(σsq : ℂ) • 1`, and for `0 ≤ P`
every precoder `v q` has power `P`. -/
theorem closedLoop2DIFObservation_orthonormal {N_T N_R N_RF : ℕ} [NeZero N_T]
    (Q : ℕ) (P σsq : ℝ) (hRF : N_RF ≤ N_R)
    (SigmaT : Matrix (Fin N_T) (Fin N_T) ℂ) (SigmaR : Matrix (Fin N_R) (Fin N_R) ℂ) :
    (∀ q : Fin Q,
        (closedLoop2DIFCombiner Q P σsq hRF SigmaT SigmaR q)ᴴ *
          closedLoop2DIFCombiner Q P σsq hRF SigmaT SigmaR q = 1) ∧
      noiseCovMatrix σsq (closedLoop2DIFCombiner Q P σsq hRF SigmaT SigmaR) = (σsq : ℂ) • 1 ∧
      (0 ≤ P → ∀ q : Fin Q,
        ∑ i : Fin N_T,
          Complex.normSq (closedLoop2DIFPrecoder Q P σsq N_RF SigmaT SigmaR q i) = P) := by
  let lam₀ : Fin N_T → Fin N_R → ℝ :=
    fun i j ↦ hermEigenvalues SigmaT i * hermEigenvalues SigmaR j
  have hWorth : ∀ q : Fin Q,
      (closedLoop2DIFCombiner Q P σsq hRF SigmaT SigmaR q)ᴴ *
        closedLoop2DIFCombiner Q P σsq hRF SigmaT SigmaR q = 1 := fun q ↦ by
    let prev := greedy2DIFState P σsq N_RF lam₀ q
    let nT := eigSelBestTx P σsq prev N_RF
    let lst := eigSelReceiveList prev N_RF nT
    have hlen : lst.length = N_RF := by
      simp [lst, eigSelReceiveList_def, eigSelRowOrderList_def, List.length_take,
        List.length_mergeSort, List.length_finRange, Nat.min_eq_left hRF]
    have hnodup : lst.Nodup :=
      (List.take_sublist N_RF _).nodup
        ((List.mergeSort_perm (List.finRange N_R) _).nodup_iff.mpr (List.nodup_finRange N_R))
    let s : Fin N_RF → Fin N_R := fun k ↦ lst[k.1]'(by rw [hlen]; exact k.2)
    have hs : Function.Injective s := fun k₁ k₂ h ↦
      Fin.ext ((hnodup.getElem_inj_iff
        (hi := by rw [hlen]; exact k₁.2) (hj := by rw [hlen]; exact k₂.2)).mp h)
    have hWq : closedLoop2DIFCombiner Q P σsq hRF SigmaT SigmaR q =
        Matrix.of fun r k ↦ hermEigenvectors SigmaR (s k) r := by
      ext r k
      have hk : k.1 < lst.length := by rw [hlen]; exact k.2
      simp [closedLoop2DIFCombiner_apply, greedy2DIFCombiner_def, lam₀, prev, nT, lst, hk, s]
    rw [hWq]
    ext k₁ k₂
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.one_apply, hs.eq_iff]
      using hermEigenvectors_orthonormal SigmaR (s k₁) (s k₂)
  have hXi : noiseCovMatrix σsq (closedLoop2DIFCombiner Q P σsq hRF SigmaT SigmaR) =
      (σsq : ℂ) • 1 := by
    ext ⟨q₁, k₁⟩ ⟨q₂, k₂⟩
    simp only [noiseCovMatrix_apply, hWorth, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Prod.ext_iff]
    split_ifs <;> simp_all
  refine ⟨hWorth, hXi, fun hP q ↦ ?_⟩
  let ch := eigSelChoice P σsq (greedy2DIFState P σsq N_RF lam₀ q) N_RF
  have hsum1 : ∑ i : Fin N_T, Complex.normSq (hermEigenvectors SigmaT ch.1 i) = 1 := by
    apply Complex.ofReal_injective
    push_cast
    have ht : ∀ i : Fin N_T, (Complex.normSq (hermEigenvectors SigmaT ch.1 i) : ℂ) =
        star (hermEigenvectors SigmaT ch.1 i) * hermEigenvectors SigmaT ch.1 i := fun i ↦ by
      rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
    simp_rw [ht]
    simpa [dotProduct] using hermEigenvectors_orthonormal SigmaT ch.1 ch.1
  simp only [closedLoop2DIFPrecoder_apply, greedy2DIFPrecoder_def, lam₀, ch, Complex.normSq_mul,
    Complex.normSq_ofReal, Complex.star_def, Complex.normSq_conj, ← Finset.mul_sum,
    Real.mul_self_sqrt hP, hsum1, mul_one]

/-- Closed-loop frame-recursive adaptive kernel trajectory `(Σ̂_T^{(t)}, Σ̂_R^{(t)})`
initialized at `(1, 1)` and updated at each frame via 2D ice-filling observation design,
LMMSE channel estimation, and empirical second-moment accumulation. -/
noncomputable def closedLoopAdaptiveKernels (N_T : ℕ) {N_R N_RF : ℕ} [NeZero N_T]
    (Q : ℕ) (P σsq : ℝ) (hRF : N_RF ≤ N_R) (y : ℕ → Fin Q × Fin N_RF → ℂ) :
    ℕ → Matrix (Fin N_T) (Fin N_T) ℂ × Matrix (Fin N_R) (Fin N_R) ℂ
  | 0 => (1, 1)
  | t + 1 =>
    let prev := closedLoopAdaptiveKernels N_T Q P σsq hRF y t
    let H_hat := closedLoop2DIFEstimate Q P σsq hRF prev.1 prev.2 (y t)
    (adaptiveTxKernelStep (t + 1) prev.1 H_hat, adaptiveRxKernelStep (t + 1) prev.2 H_hat)

lemma closedLoopAdaptiveKernels_def (N_T : ℕ) {N_R N_RF : ℕ} [NeZero N_T]
    (Q : ℕ) (P σsq : ℝ) (hRF : N_RF ≤ N_R) (y : ℕ → Fin Q × Fin N_RF → ℂ) :
    closedLoopAdaptiveKernels N_T Q P σsq hRF y = fun t ↦ match t with
      | 0 => (1, 1)
      | m + 1 =>
        let prev := closedLoopAdaptiveKernels N_T Q P σsq hRF y m
        let H_hat := closedLoop2DIFEstimate Q P σsq hRF prev.1 prev.2 (y m)
        (adaptiveTxKernelStep (m + 1) prev.1 H_hat,
          adaptiveRxKernelStep (m + 1) prev.2 H_hat) := by
  funext t; cases t <;> rfl

@[simp, grind =]
theorem closedLoopAdaptiveKernels_zero (N_T : ℕ) {N_R N_RF : ℕ} [NeZero N_T]
    (Q : ℕ) (P σsq : ℝ) (hRF : N_RF ≤ N_R) (y : ℕ → Fin Q × Fin N_RF → ℂ) :
    closedLoopAdaptiveKernels N_T Q P σsq hRF y 0 = (1, 1) := by rfl

@[simp, grind =]
theorem closedLoopAdaptiveKernels_succ (N_T : ℕ) {N_R N_RF : ℕ} [NeZero N_T]
    (Q : ℕ) (P σsq : ℝ) (hRF : N_RF ≤ N_R) (y : ℕ → Fin Q × Fin N_RF → ℂ) (t : ℕ) :
    closedLoopAdaptiveKernels N_T Q P σsq hRF y (t + 1) =
      let prev := closedLoopAdaptiveKernels N_T Q P σsq hRF y t
      let H_hat := closedLoop2DIFEstimate Q P σsq hRF prev.1 prev.2 (y t)
      (adaptiveTxKernelStep (t + 1) prev.1 H_hat,
        adaptiveRxKernelStep (t + 1) prev.2 H_hat) := by rfl

/-- Channel estimate produced at frame `t + 1` (0-indexed by `t : ℕ`) along the closed-loop
adaptive kernel trajectory. -/
noncomputable def closedLoopFrameEstimate (N_T : ℕ) {N_R N_RF : ℕ} [NeZero N_T]
    (Q : ℕ) (P σsq : ℝ) (hRF : N_RF ≤ N_R) (y : ℕ → Fin Q × Fin N_RF → ℂ) (t : ℕ) :
    Matrix (Fin N_R) (Fin N_T) ℂ :=
  let prev := closedLoopAdaptiveKernels N_T Q P σsq hRF y t
  closedLoop2DIFEstimate Q P σsq hRF prev.1 prev.2 (y t)

lemma closedLoopFrameEstimate_def (N_T : ℕ) {N_R N_RF : ℕ} [NeZero N_T]
    (Q : ℕ) (P σsq : ℝ) (hRF : N_RF ≤ N_R) (y : ℕ → Fin Q × Fin N_RF → ℂ) (t : ℕ) :
    closedLoopFrameEstimate N_T Q P σsq hRF y t =
      closedLoop2DIFEstimate Q P σsq hRF
        (closedLoopAdaptiveKernels N_T Q P σsq hRF y t).1
        (closedLoopAdaptiveKernels N_T Q P σsq hRF y t).2 (y t) := by rfl

/-- Every frame `t : ℕ` of `closedLoopAdaptiveKernels` maintains positive semidefinite transmit,
receive, and Kronecker-product kernels. -/
theorem closedLoopAdaptiveKernels_posSemidef (N_T : ℕ) {N_R N_RF : ℕ} [NeZero N_T]
    (Q : ℕ) (P σsq : ℝ) (hRF : N_RF ≤ N_R) (y : ℕ → Fin Q × Fin N_RF → ℂ) (t : ℕ) :
    (closedLoopAdaptiveKernels N_T Q P σsq hRF y t).1.PosSemidef ∧
      (closedLoopAdaptiveKernels N_T Q P σsq hRF y t).2.PosSemidef ∧
      ((closedLoopAdaptiveKernels N_T Q P σsq hRF y t).1 ⊗ₖ
        (closedLoopAdaptiveKernels N_T Q P σsq hRF y t).2).PosSemidef := by
  have h12 : (closedLoopAdaptiveKernels N_T Q P σsq hRF y t).1.PosSemidef ∧
      (closedLoopAdaptiveKernels N_T Q P σsq hRF y t).2.PosSemidef := by
    induction t with
    | zero => exact ⟨Matrix.PosSemidef.one, Matrix.PosSemidef.one⟩
    | succ m ih =>
      exact ⟨adaptiveTxKernelStep_posSemidef (Nat.succ_pos m) ih.1 _,
        adaptiveRxKernelStep_posSemidef (Nat.succ_pos m) ih.2 _⟩
  exact ⟨h12.1, h12.2, h12.1.kronecker h12.2⟩

/-- Every frame `t : ℕ` of `closedLoopAdaptiveKernels` maintains Hermitian transmit, receive, and
Kronecker-product kernels. -/
theorem closedLoopAdaptiveKernels_isHermitian (N_T : ℕ) {N_R N_RF : ℕ} [NeZero N_T]
    (Q : ℕ) (P σsq : ℝ) (hRF : N_RF ≤ N_R) (y : ℕ → Fin Q × Fin N_RF → ℂ) (t : ℕ) :
    (closedLoopAdaptiveKernels N_T Q P σsq hRF y t).1.IsHermitian ∧
      (closedLoopAdaptiveKernels N_T Q P σsq hRF y t).2.IsHermitian ∧
      ((closedLoopAdaptiveKernels N_T Q P σsq hRF y t).1 ⊗ₖ
        (closedLoopAdaptiveKernels N_T Q P σsq hRF y t).2).IsHermitian := by
  obtain ⟨h1, h2, h12⟩ := closedLoopAdaptiveKernels_posSemidef N_T Q P σsq hRF y t
  exact ⟨h1.isHermitian, h2.isHermitian, h12.isHermitian⟩

/-- The closed-loop trajectory `closedLoopAdaptiveKernels` coincides with
`(adaptiveTxKernelSeq 1 H_seq t, adaptiveRxKernelSeq 1 H_seq t)` driven by
`H_seq := closedLoopFrameEstimate N_T Q P σsq hRF y`. -/
theorem closedLoopAdaptiveKernels_eq_adaptiveSeq (N_T : ℕ) {N_R N_RF : ℕ} [NeZero N_T]
    (Q : ℕ) (P σsq : ℝ) (hRF : N_RF ≤ N_R) (y : ℕ → Fin Q × Fin N_RF → ℂ) (t : ℕ) :
    closedLoopAdaptiveKernels N_T Q P σsq hRF y t =
      (adaptiveTxKernelSeq 1 (closedLoopFrameEstimate N_T Q P σsq hRF y) t,
        adaptiveRxKernelSeq 1 (closedLoopFrameEstimate N_T Q P σsq hRF y) t) := by
  induction t with
  | zero => rfl
  | succ m ih =>
    rw [closedLoopAdaptiveKernels_succ, adaptiveTxKernelSeq_succ, adaptiveRxKernelSeq_succ]
    dsimp only
    rw [← closedLoopFrameEstimate_def, ih]

/-- For `1 ≤ T_f`, the `T_f`-th state of `closedLoopAdaptiveKernels` equals the empirical transmit
and receive sample covariances `(empiricalTxCov, empiricalRxCov)` of the closed-loop 2DIF + LMMSE
frame estimates. -/
theorem closedLoopAdaptiveKernels_eq_empiricalAvg (N_T : ℕ) {N_R N_RF T_f : ℕ} [NeZero N_T]
    (hTf : 1 ≤ T_f) (Q : ℕ) (P σsq : ℝ) (hRF : N_RF ≤ N_R) (y : ℕ → Fin Q × Fin N_RF → ℂ) :
    closedLoopAdaptiveKernels N_T Q P σsq hRF y T_f =
      (empiricalTxCov (fun k : Fin T_f ↦ closedLoopFrameEstimate N_T Q P σsq hRF y k),
        empiricalRxCov (fun k : Fin T_f ↦ closedLoopFrameEstimate N_T Q P σsq hRF y k)) := by
  rw [closedLoopAdaptiveKernels_eq_adaptiveSeq, adaptiveTxKernelSeq_eq_avg hTf,
    adaptiveRxKernelSeq_eq_avg hTf, empiricalTxCov_def, empiricalRxCov_def]

end Kernels
end Papers.arxiv_2510_08887
