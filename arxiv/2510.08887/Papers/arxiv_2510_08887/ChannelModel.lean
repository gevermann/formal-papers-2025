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

public import Papers.arxiv_2510_08887.Defs
public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Transceiver Signal Model, Correlated Rayleigh Channel, and Scattering Coupling

Formalization of the hybrid MIMO transceiver equations, colored post-combining noise covariance,
correlated Rayleigh-fading Kronecker channel covariance factorization, and spatial-scattering /
mutual-coupling models of Zhang and Cui, *Observation Matrix Design for Densifying MIMO Channel
Estimation via 2D Ice Filling*, `arXiv:2510.08887v1` (DOI `10.1109/TSP.2026.3657342`),
under standard Lean axioms.

## Main declarations

- **Transceiver & colored noise**: `obsMatrix_conjTranspose_mulVec_vec`,
  `perPilotReceivedSignal_eq`, `obsBlockMatrix_conjTranspose_mulVec_vec`, `stackedCombinerAdj`,
  `map_stackedCombinerAdj_mulVec`, `noiseCovMatrix_posSemidef`, `noiseCovMatrix_posDef`,
  `noiseCovMatrix_inv_apply`, `obsBlockMatrix_mul_noiseCovMatrix_inv_mul_conjTranspose`.
- **Correlated Rayleigh channel & kernel factorization**: `txKernel_posSemidef`,
  `rxKernel_posSemidef`, `txKernel_posDef`, `rxKernel_posDef`, `txKernel_one`, `rxKernel_one`,
  `txKernel_kronecker_rxKernel_posSemidef`, `txKernel_kronecker_rxKernel_posDef`,
  `correlatedChannelMatrix_vec`, `map_vec_stdComplexGaussianMatrix`,
  `map_vec_correlatedChannelMatrix`, `integral_vec_mul_conj_correlatedChannelMatrix`.
- **Spatial scattering & mutual coupling**: `scatteringWaveVector`, `scatteringSpatialCorr`,
  `scatteringSpatialCorr_integral_swap`, `scatteringSpatialCorr_isHermitian`,
  `scatteringSpatialCorr_posSemidef`, `mutualCouplingMatrix`, `mutualCouplingMatrix_posDef`.

## Source correspondence

- Section II.A (`eqn:y_p`, `eqn:y`): transceiver observation model and colored noise covariance.
- Section II.B (`eq:channel_model`, `eqn:R_rx_m_n`): correlated Rayleigh-fading model, Example 1
  angular scattering correlation integral, and electromagnetic mutual-coupling matrix.
- Section III.A & Appendix A (`lemma:Sigma_decomp`, `appendix:Sigma_decomp`): Lemma 1 Kronecker
  channel covariance decomposition and uncoupled specializations.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2510_08887

/-! ### 1. Transceiver Observation Equations & Colored Noise Covariance -/

section TransceiverAlgebra

/-- Per-pilot Kronecker observation identity: `(obsMatrix v W)ᴴ *ᵥ H.vec = Wᴴ *ᵥ (H *ᵥ v)`. -/
theorem obsMatrix_conjTranspose_mulVec_vec {N_T N_R N_RF : ℕ}
    (v : Fin N_T → ℂ) (W : Matrix (Fin N_R) (Fin N_RF) ℂ)
    (H : Matrix (Fin N_R) (Fin N_T) ℂ) :
    (obsMatrix v W)ᴴ *ᵥ H.vec = Wᴴ *ᵥ (H *ᵥ v) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, obsMatrix_apply,
    Matrix.vec, Fintype.sum_prod_type, Finset.mul_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Vectorized form of `(vᵀ ⊗ Wᴴ) *ᵥ H.vec` via `Matrix.replicateRow`. -/
theorem replicateRow_kronecker_conjTranspose_mulVec_vec {N_T N_R N_RF : ℕ}
    (v : Fin N_T → ℂ) (W : Matrix (Fin N_R) (Fin N_RF) ℂ)
    (H : Matrix (Fin N_R) (Fin N_T) ℂ) (k : Fin N_RF) :
    (((Matrix.replicateRow (Fin 1) v) ⊗ₖ Wᴴ) *ᵥ H.vec) (0, k) =
      ((obsMatrix v W)ᴴ *ᵥ H.vec) k := by
  rw [obsMatrix_conjTranspose_mulVec_vec]
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.replicateRow_apply,
    Matrix.vec, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Per-pilot received signal identity:
`s • (Wᴴ *ᵥ (H *ᵥ v)) + Wᴴ *ᵥ z = s • ((obsMatrix v W)ᴴ *ᵥ H.vec) + Wᴴ *ᵥ z`. -/
theorem perPilotReceivedSignal_eq {N_T N_R N_RF : ℕ}
    (s : ℂ) (v : Fin N_T → ℂ) (W : Matrix (Fin N_R) (Fin N_RF) ℂ)
    (H : Matrix (Fin N_R) (Fin N_T) ℂ) (z : Fin N_R → ℂ) :
    s • (Wᴴ *ᵥ (H *ᵥ v)) + Wᴴ *ᵥ z = s • ((obsMatrix v W)ᴴ *ᵥ H.vec) + Wᴴ *ᵥ z := by
  rw [obsMatrix_conjTranspose_mulVec_vec]

/-- Block-wise action of `(obsBlockMatrix v W)ᴴ` on a channel vector `h`. -/
theorem obsBlockMatrix_conjTranspose_mulVec {N_T N_R N_RF Q : ℕ}
    (v : Fin Q → Fin N_T → ℂ) (W : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ)
    (h : Fin N_T × Fin N_R → ℂ) (q : Fin Q) (k : Fin N_RF) :
    ((obsBlockMatrix v W)ᴴ *ᵥ h) (q, k) = ((obsMatrix (v q) (W q))ᴴ *ᵥ h) k := by
  rfl

/-- Stacked multi-pilot observation identity: for `h = H.vec`, the `q`-th block of
`(obsBlockMatrix v W)ᴴ *ᵥ H.vec` equals `(W q)ᴴ *ᵥ (H *ᵥ v q)`. -/
theorem obsBlockMatrix_conjTranspose_mulVec_vec {N_T N_R N_RF Q : ℕ}
    (v : Fin Q → Fin N_T → ℂ) (W : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ)
    (H : Matrix (Fin N_R) (Fin N_T) ℂ) (q : Fin Q) (k : Fin N_RF) :
    ((obsBlockMatrix v W)ᴴ *ᵥ H.vec) (q, k) = ((W q)ᴴ *ᵥ (H *ᵥ v q)) k := by
  rw [obsBlockMatrix_conjTranspose_mulVec, obsMatrix_conjTranspose_mulVec_vec]

/-- Stacked block-diagonal combiner adjoint `blkdiag(W₁ᴴ, …, W_Qᴴ)` mapping stacked raw AWGN
`z_raw : Fin Q × Fin N_R → ℂ` to the effective noise `z = [W₁ᴴ z₁; …; W_Qᴴ z_Q]`. -/
def stackedCombinerAdj {N_R N_RF Q : ℕ}
    (W : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ) :
    Matrix (Fin Q × Fin N_RF) (Fin Q × Fin N_R) ℂ :=
  Matrix.of fun qk q'r ↦ if qk.1 = q'r.1 then (W qk.1)ᴴ qk.2 q'r.2 else 0

lemma stackedCombinerAdj_def {N_R N_RF Q : ℕ} (W : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ) :
    stackedCombinerAdj W =
      Matrix.of fun qk q'r ↦ if qk.1 = q'r.1 then (W qk.1)ᴴ qk.2 q'r.2 else 0 := by
  rfl

@[simp, grind =]
theorem stackedCombinerAdj_apply {N_R N_RF Q : ℕ}
    (W : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ)
    (qk : Fin Q × Fin N_RF) (q'r : Fin Q × Fin N_R) :
    stackedCombinerAdj W qk q'r =
      if qk.1 = q'r.1 then (W qk.1)ᴴ qk.2 q'r.2 else 0 := by
  rfl

/-- Applying `stackedCombinerAdj W` to stacked noise `Function.uncurry z_q` produces
`(W q)ᴴ *ᵥ z_q q` in block `q`. -/
theorem stackedCombinerAdj_mulVec {N_R N_RF Q : ℕ}
    (W : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ) (z_q : Fin Q → Fin N_R → ℂ)
    (q : Fin Q) (k : Fin N_RF) :
    (stackedCombinerAdj W *ᵥ Function.uncurry z_q) (q, k) = ((W q)ᴴ *ᵥ z_q q) k := by
  simp only [Matrix.mulVec, dotProduct, stackedCombinerAdj_apply,
    Fintype.sum_prod_type, Function.uncurry_apply_pair]
  rw [Finset.sum_eq_single q]
  · simp
  · intro q' _ hq
    simp [hq.symm]
  · intro hq
    exact absurd (Finset.mem_univ q) hq

/-- Matrix covariance identity `σ² (blkdiag Wᴴ) (blkdiag Wᴴ)ᴴ = noiseCovMatrix σsq W`. -/
theorem smul_stackedCombinerAdj_mul_conjTranspose {N_R N_RF Q : ℕ} (σsq : ℝ)
    (W : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ) :
    (σsq : ℂ) • (stackedCombinerAdj W * (stackedCombinerAdj W)ᴴ) = noiseCovMatrix σsq W := by
  ext ⟨q₁, k₁⟩ ⟨q₂, k₂⟩
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    stackedCombinerAdj_apply, Fintype.sum_prod_type, noiseCovMatrix_apply, smul_eq_mul]
  by_cases hq : q₁ = q₂
  · subst hq
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single q₁]
    · simp
    · intro q' _ hq'
      simp [hq'.symm]
    · intro h
      exact absurd (Finset.mem_univ q₁) h
  · simp only [hq, ↓reduceIte, mul_eq_zero]
    right
    refine Finset.sum_eq_zero fun q' _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases h1 : q₁ = q'
    · subst h1; simp [Ne.symm hq]
    · simp [h1]

/-- Pushing i.i.d. stacked AWGN `CN(0, σ² I)` through `stackedCombinerAdj W` yields
`CN(0, noiseCovMatrix σsq W)`. -/
theorem map_stackedCombinerAdj_mulVec {N_R N_RF Q : ℕ} {σsq : ℝ} (hσ : 0 ≤ σsq)
    (W : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ) :
    (properComplexGaussianMeasure (0 : Fin Q × Fin N_R → ℂ) ((σsq : ℂ) • 1)).map
      (fun z_raw ↦ stackedCombinerAdj W *ᵥ z_raw) =
      properComplexGaussianMeasure 0 (noiseCovMatrix σsq W) := by
  have hcov : ((σsq : ℂ) • (1 : Matrix (Fin Q × Fin N_R) (Fin Q × Fin N_R) ℂ)).PosSemidef := by
    simpa only [← Complex.coe_smul] using Matrix.PosSemidef.one.smul (by exact_mod_cast hσ)
  have hmap := map_affine_properComplexGaussianMeasure (0 : Fin Q × Fin N_R → ℂ) hcov
    (stackedCombinerAdj W) 0
  have heq : stackedCombinerAdj W * ((σsq : ℂ) • (1 : Matrix (Fin Q × Fin N_R)
      (Fin Q × Fin N_R) ℂ)) * (stackedCombinerAdj W)ᴴ = noiseCovMatrix σsq W := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      smul_stackedCombinerAdj_mul_conjTranspose]
  simpa only [Matrix.mulVec_zero, add_zero, heq] using hmap

/-- The colored noise covariance `noiseCovMatrix σsq W` is always Hermitian. -/
theorem noiseCovMatrix_isHermitian {N_R N_RF Q : ℕ} (σsq : ℝ)
    (W : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ) : (noiseCovMatrix σsq W).IsHermitian := by
  rw [← smul_stackedCombinerAdj_mul_conjTranspose σsq W]
  ext ⟨q₁, k₁⟩ ⟨q₂, k₂⟩
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
    Complex.star_def, Complex.conj_ofReal]
  have hh := (Matrix.posSemidef_self_mul_conjTranspose (stackedCombinerAdj W)).isHermitian
  simpa [Matrix.conjTranspose_apply] using
    congrArg (fun z ↦ (σsq : ℂ) * z) (congrFun (congrFun hh.eq (q₁, k₁)) (q₂, k₂))

/-- For `0 ≤ σsq`, `noiseCovMatrix σsq W` is positive semidefinite. -/
theorem noiseCovMatrix_posSemidef {N_R N_RF Q : ℕ} {σsq : ℝ} (hσ : 0 ≤ σsq)
    (W : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ) : (noiseCovMatrix σsq W).PosSemidef := by
  rw [← smul_stackedCombinerAdj_mul_conjTranspose σsq W]
  simpa using (Matrix.posSemidef_self_mul_conjTranspose (stackedCombinerAdj W)).smul
    (show (0 : ℂ) ≤ (σsq : ℂ) from by exact_mod_cast hσ)

private lemma mul_nonsing_inv_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsUnit A) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

private lemma noiseCovMatrix_mul_invBlk {N_R N_RF Q : ℕ} {σsq : ℝ} (hσ : σsq ≠ 0)
    {W : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ} (hW : ∀ q, IsUnit ((W q)ᴴ * W q)) :
    noiseCovMatrix σsq W *
      (Matrix.of fun p₁ p₂ : Fin Q × Fin N_RF ↦
        if p₁.1 = p₂.1 then (σsq : ℂ)⁻¹ * ((W p₁.1)ᴴ * W p₁.1)⁻¹ p₁.2 p₂.2 else 0) = 1 := by
  ext ⟨q₁, k₁⟩ ⟨q₂, k₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, noiseCovMatrix_apply, Matrix.of_apply,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases hq : q₁ = q₂
  · subst hq
    simp only [true_and]
    rw [Finset.sum_eq_single q₁]
    · simp only [↓reduceIte]
      let M : Matrix (Fin N_RF) (Fin N_RF) ℂ := (W q₁)ᴴ * W q₁
      have hmul : (M * M⁻¹) k₁ k₂ = (1 : Matrix (Fin N_RF) (Fin N_RF) ℂ) k₁ k₂ :=
        congrFun (congrFun (mul_nonsing_inv_of_isUnit (hW q₁)) k₁) k₂
      calc ∑ x : Fin N_RF, ((σsq : ℂ) * M k₁ x) * ((σsq : ℂ)⁻¹ * M⁻¹ x k₂)
          = ((σsq : ℂ) * (σsq : ℂ)⁻¹) * (M * M⁻¹) k₁ k₂ := by
            simp only [Matrix.mul_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            ring
        _ = if k₁ = k₂ then 1 else 0 := by
            rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hσ), one_mul, hmul,
              Matrix.one_apply]
    · intro q' _ hq'; simp [hq'.symm]
    · intro h; exact absurd (Finset.mem_univ q₁) h
  · simp only [hq, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun q' _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases h1 : q₁ = q'
    · subst h1; simp [hq]
    · simp [h1]

/-- For `0 < σsq` and full-column-rank combiners (`IsUnit ((W q)ᴴ * W q)`), `noiseCovMatrix σsq W`
is positive definite. -/
theorem noiseCovMatrix_posDef {N_R N_RF Q : ℕ} {σsq : ℝ} (hσ : 0 < σsq)
    {W : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ} (hW : ∀ q, IsUnit ((W q)ᴴ * W q)) :
    (noiseCovMatrix σsq W).PosDef :=
  (noiseCovMatrix_posSemidef hσ.le W).posDef_iff_isUnit.mpr
    (isUnit_iff_exists_inv.mpr ⟨_, noiseCovMatrix_mul_invBlk hσ.ne' hW⟩)

/-- Entrywise formula for `(noiseCovMatrix σsq W)⁻¹` when `σsq ≠ 0` and each `(W q)ᴴ * W q` is
invertible. -/
theorem noiseCovMatrix_inv_apply {N_R N_RF Q : ℕ} {σsq : ℝ} (hσ : σsq ≠ 0)
    {W : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ} (hW : ∀ q, IsUnit ((W q)ᴴ * W q))
    (q₁ q₂ : Fin Q) (k₁ k₂ : Fin N_RF) :
    (noiseCovMatrix σsq W)⁻¹ (q₁, k₁) (q₂, k₂) =
      if q₁ = q₂ then (σsq : ℂ)⁻¹ * ((W q₁)ᴴ * W q₁)⁻¹ k₁ k₂ else 0 := by
  rw [Matrix.inv_eq_right_inv (noiseCovMatrix_mul_invBlk hσ hW)]
  rfl

/-- Block-sum Kronecker expansion of
`obsBlockMatrix v W * (noiseCovMatrix σsq W)⁻¹ * (obsBlockMatrix v W)ᴴ` into
`(σsq : ℂ)⁻¹ • ∑ q, (vecMulVec (star (v q)) (v q)) ⊗ₖ (W q * ((W q)ᴴ * W q)⁻¹ * (W q)ᴴ)`. -/
theorem obsBlockMatrix_mul_noiseCovMatrix_inv_mul_conjTranspose {N_T N_R N_RF Q : ℕ}
    {σsq : ℝ} (hσ : σsq ≠ 0) (v : Fin Q → Fin N_T → ℂ)
    {W : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ} (hW : ∀ q, IsUnit ((W q)ᴴ * W q)) :
    obsBlockMatrix v W * (noiseCovMatrix σsq W)⁻¹ * (obsBlockMatrix v W)ᴴ =
      (σsq : ℂ)⁻¹ • ∑ q : Fin Q,
        (Matrix.vecMulVec (star (v q)) (v q)) ⊗ₖ (W q * ((W q)ᴴ * W q)⁻¹ * (W q)ᴴ) := by
  ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    obsBlockMatrix_apply, obsMatrix_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
    star_mul', star_star, noiseCovMatrix_inv_apply hσ hW]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hcol : ∀ y : Fin N_RF,
      (∑ q' : Fin Q, ∑ k : Fin N_RF,
        star (v q' i₁) * W q' r₁ k *
          if q' = q then (σsq : ℂ)⁻¹ * ((W q')ᴴ * W q')⁻¹ k y else 0) =
      ∑ k : Fin N_RF,
        star (v q i₁) * W q r₁ k * ((σsq : ℂ)⁻¹ * ((W q)ᴴ * W q)⁻¹ k y) := by
    intro y
    rw [Finset.sum_eq_single q]
    · simp
    · intro q' _ hq'; simp [hq']
    · intro h; exact absurd (Finset.mem_univ q) h
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hcol y, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end TransceiverAlgebra

/-! ### 2. Correlated Rayleigh Channel (`eq:channel_model`, `lemma:Sigma_decomp`) -/

section CorrelatedChannel

private lemma cfc_sqrt_isHermitian {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℂ) : (CFC.sqrt M).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian

private lemma cfc_sqrt_posDef {N : ℕ}
    {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.PosDef) : (CFC.sqrt M).PosDef := by
  have hpsd : (CFC.sqrt M).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hsq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have hunit : IsUnit (CFC.sqrt M) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    have hdet : M.det = 0 := by rw [← hsq, Matrix.det_mul, h0, mul_zero]
    exact ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit).ne_zero hdet
  exact hpsd.posDef_iff_isUnit.mpr hunit

private lemma isUnit_vecMul_injective {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsUnit A) : Function.Injective A.vecMul := by
  rcases hA with ⟨u, rfl⟩
  intro x y h
  have h' := congrArg (fun v ↦ v ᵥ* (↑u⁻¹ : Matrix n n ℂ)) h
  simpa [Matrix.vecMul_vecMul] using h'

private lemma posSemidef_map_star {n : Type*} [Finite n] {M : Matrix n n ℂ}
    (hM : M.PosSemidef) : (M.map star).PosSemidef := by
  cases nonempty_fintype n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simpa [Matrix.conjTranspose_apply] using congrArg star (hM.1.apply i j)
  · have hx := hM.2 (star x)
    have heq : star (star x) ⬝ᵥ M *ᵥ star x = star (star x ⬝ᵥ M.map star *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, star_sum,
        star_mul', star_star, Finset.mul_sum]
    rw [heq, Complex.nonneg_iff, Complex.star_def, Complex.conj_re, Complex.conj_im] at hx
    exact Complex.nonneg_iff.mpr ⟨hx.1, (neg_eq_zero.mp hx.2.symm).symm⟩

/-- Transmit kernel `txKernel C_tx R_tx` is positive semidefinite whenever `R_tx.PosSemidef`. -/
theorem txKernel_posSemidef {N_T : ℕ} (C_tx : Matrix (Fin N_T) (Fin N_T) ℂ)
    {R_tx : Matrix (Fin N_T) (Fin N_T) ℂ} (hR : R_tx.PosSemidef) :
    (txKernel C_tx R_tx).PosSemidef := by
  rw [txKernel_def]
  have hconj : (CFC.sqrt C_tx)ᵀᴴ = (CFC.sqrt C_tx).map star := by ext i j; simp
  rw [← hconj]
  exact (posSemidef_map_star hR).mul_mul_conjTranspose_same (CFC.sqrt C_tx)ᵀ

/-- Receive kernel `rxKernel C_rx R_rx` is positive semidefinite whenever `R_rx.PosSemidef`. -/
theorem rxKernel_posSemidef {N_R : ℕ} (C_rx : Matrix (Fin N_R) (Fin N_R) ℂ)
    {R_rx : Matrix (Fin N_R) (Fin N_R) ℂ} (hR : R_rx.PosSemidef) :
    (rxKernel C_rx R_rx).PosSemidef := by
  rw [rxKernel_def]
  exact hR.mul_mul_conjTranspose_same (CFC.sqrt C_rx)

/-- Transmit kernel `txKernel C_tx R_tx` is positive definite when `C_tx.PosDef` and
`R_tx.PosDef`. -/
theorem txKernel_posDef {N_T : ℕ} {C_tx R_tx : Matrix (Fin N_T) (Fin N_T) ℂ}
    (hC : C_tx.PosDef) (hR : R_tx.PosDef) : (txKernel C_tx R_tx).PosDef := by
  refine (txKernel_posSemidef C_tx hR.posSemidef).posDef_iff_isUnit.mpr ?_
  have h1 : IsUnit (CFC.sqrt C_tx)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (cfc_sqrt_posDef hC).isUnit
  have h2 : IsUnit (R_tx.map star) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : ((starRingEnd ℂ).mapMatrix R_tx).det = starRingEnd ℂ R_tx.det :=
      (RingHom.map_det (starRingEnd ℂ) R_tx).symm
    change IsUnit ((starRingEnd ℂ).mapMatrix R_tx).det
    rw [hdet]
    exact ((Matrix.isUnit_iff_isUnit_det R_tx).mp hR.isUnit).star
  have h3 : IsUnit ((CFC.sqrt C_tx).map star) := by
    have hconj : (CFC.sqrt C_tx)ᵀᴴ = (CFC.sqrt C_tx).map star := by ext i j; simp
    rw [← hconj, Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp h1).star
  rw [txKernel_def]
  exact (h1.mul h2).mul h3

/-- Receive kernel `rxKernel C_rx R_rx` is positive definite when `C_rx.PosDef` and
`R_rx.PosDef`. -/
theorem rxKernel_posDef {N_R : ℕ} {C_rx R_rx : Matrix (Fin N_R) (Fin N_R) ℂ}
    (hC : C_rx.PosDef) (hR : R_rx.PosDef) : (rxKernel C_rx R_rx).PosDef := by
  rw [rxKernel_def]
  exact hR.mul_mul_conjTranspose_same (isUnit_vecMul_injective (cfc_sqrt_posDef hC).isUnit)

/-- Uncoupled transmit-correlation specialization: when `R_tx = 1` and `C_tx` is positive
semidefinite, `txKernel C_tx 1 = C_txᵀ`. -/
theorem txKernel_one {N_T : ℕ} {C_tx : Matrix (Fin N_T) (Fin N_T) ℂ} (hC : C_tx.PosSemidef) :
    txKernel C_tx 1 = C_txᵀ := by
  have hone : (1 : Matrix (Fin N_T) (Fin N_T) ℂ).map star = 1 := by
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hstar : (CFC.sqrt C_tx).map star = (CFC.sqrt C_tx)ᵀ := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using
      congrFun (congrFun (cfc_sqrt_isHermitian C_tx).eq j) i
  rw [txKernel_def, hone, Matrix.mul_one, hstar, ← Matrix.transpose_mul,
    CFC.sqrt_mul_sqrt_self C_tx hC.nonneg]

/-- Uncoupled receive-correlation specialization: when `R_rx = 1` and `C_rx` is positive
semidefinite, `rxKernel C_rx 1 = C_rx`. -/
theorem rxKernel_one {N_R : ℕ} {C_rx : Matrix (Fin N_R) (Fin N_R) ℂ} (hC : C_rx.PosSemidef) :
    rxKernel C_rx 1 = C_rx := by
  rw [rxKernel_def, Matrix.mul_one, (cfc_sqrt_isHermitian C_rx).eq,
    CFC.sqrt_mul_sqrt_self C_rx hC.nonneg]

/-- Kronecker channel covariance `txKernel C_tx R_tx ⊗ₖ rxKernel C_rx R_rx` is positive
semidefinite whenever `R_tx.PosSemidef` and `R_rx.PosSemidef`. -/
theorem txKernel_kronecker_rxKernel_posSemidef {N_T N_R : ℕ}
    (C_tx : Matrix (Fin N_T) (Fin N_T) ℂ) {R_tx : Matrix (Fin N_T) (Fin N_T) ℂ}
    (hR_tx : R_tx.PosSemidef) (C_rx : Matrix (Fin N_R) (Fin N_R) ℂ)
    {R_rx : Matrix (Fin N_R) (Fin N_R) ℂ} (hR_rx : R_rx.PosSemidef) :
    (txKernel C_tx R_tx ⊗ₖ rxKernel C_rx R_rx).PosSemidef :=
  (txKernel_posSemidef C_tx hR_tx).kronecker (rxKernel_posSemidef C_rx hR_rx)

/-- Kronecker channel covariance `txKernel C_tx R_tx ⊗ₖ rxKernel C_rx R_rx` is positive
definite when `C_tx`, `R_tx`, `C_rx`, and `R_rx` are positive definite. -/
theorem txKernel_kronecker_rxKernel_posDef {N_T N_R : ℕ}
    {C_tx R_tx : Matrix (Fin N_T) (Fin N_T) ℂ} {C_rx R_rx : Matrix (Fin N_R) (Fin N_R) ℂ}
    (hC_tx : C_tx.PosDef) (hR_tx : R_tx.PosDef)
    (hC_rx : C_rx.PosDef) (hR_rx : R_rx.PosDef) :
    (txKernel C_tx R_tx ⊗ₖ rxKernel C_rx R_rx).PosDef :=
  (txKernel_posDef hC_tx hR_tx).kronecker (rxKernel_posDef hC_rx hR_rx)

/-- Kronecker vectorization identity for the coupled channel matrix:
`vec(C_rx^{1/2} R_rx^{1/2} H_iid R_tx^{1/2} C_tx^{1/2}) =
((R_tx^{1/2} C_tx^{1/2})ᵀ ⊗ (C_rx^{1/2} R_rx^{1/2})) *ᵥ vec(H_iid)`. -/
theorem correlatedChannelMatrix_vec {N_R N_T : ℕ}
    (C_rx R_rx : Matrix (Fin N_R) (Fin N_R) ℂ)
    (C_tx R_tx : Matrix (Fin N_T) (Fin N_T) ℂ)
    (H_iid : Matrix (Fin N_R) (Fin N_T) ℂ) :
    (correlatedChannelMatrix C_rx R_rx C_tx R_tx H_iid).vec =
      ((CFC.sqrt R_tx * CFC.sqrt C_tx)ᵀ ⊗ₖ (CFC.sqrt C_rx * CFC.sqrt R_rx)) *ᵥ H_iid.vec := by
  rw [correlatedChannelMatrix_def]
  have hmul : CFC.sqrt C_rx * CFC.sqrt R_rx * H_iid * CFC.sqrt R_tx * CFC.sqrt C_tx =
      (CFC.sqrt C_rx * CFC.sqrt R_rx) * H_iid * ((CFC.sqrt R_tx * CFC.sqrt C_tx)ᵀ)ᵀ := by
    simp only [Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hmul, Matrix.kronecker_mulVec_vec]

private lemma map_star_properComplexGaussianMeasure_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (properComplexGaussianMeasure (0 : ι → ℂ) 1).map (fun z : ι → ℂ ↦ star z) =
      properComplexGaussianMeasure (0 : ι → ℂ) 1 := by
  let d : ι ⊕ ι → ℝ := Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ))
  let D : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.diagonal d
  have hDmap (z : ι → ℂ) :
      complexToRealEuclidean ι (star z) = D.toEuclideanLin (complexToRealEuclidean ι z) := by
    ext k; rcases k with i | i <;> simp [D, d, Matrix.mulVec_diagonal]
  have hDcov : D * complexGaussianRealCovariance (1 : Matrix ι ι ℂ) * D.transpose =
      complexGaussianRealCovariance (1 : Matrix ι ι ℂ) := by
    ext a b
    rw [show D.transpose = Matrix.diagonal d from Matrix.diagonal_transpose d,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    rcases a with i | i <;> rcases b with j | j <;>
      simp [d, Matrix.one_apply] <;> split_ifs <;> simp
  have hmap := map_affine_multivariateGaussian (complexToRealEuclidean ι 0)
    ((posSemidef_complexGaussianRealCovariance_iff (1 : Matrix ι ι ℂ)).2
      Matrix.PosDef.one.posSemidef) D 0
  rw [add_zero, hDcov] at hmap
  have he : Function.Injective (Measure.map (complexToRealEuclidean ι)) := fun μ ν h ↦ by
    have hid : ((complexToRealEuclidean ι).symm ∘ (complexToRealEuclidean ι)) = id :=
      funext (complexToRealEuclidean ι).left_inv
    rw [← Measure.map_id (μ := μ), ← Measure.map_id (μ := ν), ← hid,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop), h]
  apply he
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    show (complexToRealEuclidean ι ∘ fun z : ι → ℂ ↦ star z) =
      D.toEuclideanLin ∘ complexToRealEuclidean ι from funext hDmap,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    map_complexToRealEuclidean_properComplexGaussianMeasure]
  simpa only [map_zero, add_zero] using hmap

/-- Under `stdComplexGaussianMatrix M K`, the column-stacked vector `X.vec` has standard
proper complex Gaussian law `CN(0, I_{K × M})`. -/
@[simp]
theorem map_vec_stdComplexGaussianMatrix (M K : ℕ) :
    (stdComplexGaussianMatrix M K).map (fun X : Matrix (Fin M) (Fin K) ℂ ↦ X.vec) =
      properComplexGaussianMeasure (0 : Fin K × Fin M → ℂ) 1 := by
  have hcomp : (fun X : Matrix (Fin M) (Fin K) ℂ ↦ X.vec) =
      (fun z : Fin K × Fin M → ℂ ↦ star z) ∘
        ((fun z : Fin M × Fin K → ℂ ↦ z ∘ Prod.swap) ∘
          (fun X : Matrix (Fin M) (Fin K) ℂ ↦ (Xᴴ).vec)) := by
    funext X; ext ⟨c, r⟩; simp [Matrix.vec]
  have hswap : (properComplexGaussianMeasure (0 : Fin M × Fin K → ℂ) 1).map
      (fun z : Fin M × Fin K → ℂ ↦ z ∘ Prod.swap) =
      properComplexGaussianMeasure (0 : Fin K × Fin M → ℂ) 1 := by
    have h := map_comp_properComplexGaussianMeasure (0 : Fin M × Fin K → ℂ)
      Matrix.PosDef.one.posSemidef (Prod.swap : Fin K × Fin M → Fin M × Fin K)
    have h1 : (1 : Matrix (Fin M × Fin K) (Fin M × Fin K) ℂ).submatrix Prod.swap Prod.swap =
        1 := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Matrix.one_apply, and_comm]
    simpa [h1] using h
  have hm1 : Measurable (fun X : Matrix (Fin M) (Fin K) ℂ ↦ (Xᴴ).vec) :=
    Measurable.of_eval fun ⟨r, c⟩ ↦ by
      simp only [Matrix.vec, Matrix.conjTranspose_apply]
      exact continuous_star.measurable.comp ((measurable_pi_apply c).comp (measurable_pi_apply r))
  have hm_swap : Measurable (fun z : Fin M × Fin K → ℂ ↦ z ∘ Prod.swap) :=
    Measurable.of_eval fun p ↦ measurable_pi_apply p.swap
  have hm_star : Measurable (fun z : Fin K × Fin M → ℂ ↦ star z) :=
    continuous_star.measurable
  rw [hcomp, ← Measure.map_map hm_star (hm_swap.comp hm1),
    ← Measure.map_map hm_swap hm1,
    map_vec_conjTranspose_stdComplexGaussianMatrix, hswap,
    map_star_properComplexGaussianMeasure_one]

private lemma channelTransform_mul_conjTranspose {N_R N_T : ℕ}
    {C_rx R_rx : Matrix (Fin N_R) (Fin N_R) ℂ} (hR_rx : R_rx.PosSemidef)
    {C_tx R_tx : Matrix (Fin N_T) (Fin N_T) ℂ} (hR_tx : R_tx.PosSemidef) :
    let L := (CFC.sqrt R_tx * CFC.sqrt C_tx)ᵀ ⊗ₖ (CFC.sqrt C_rx * CFC.sqrt R_rx)
    L * 1 * Lᴴ = txKernel C_tx R_tx ⊗ₖ rxKernel C_rx R_rx := by
  intro L
  have hsqrtR_rx : CFC.sqrt R_rx * (CFC.sqrt R_rx)ᴴ = R_rx := by
    rw [(cfc_sqrt_isHermitian R_rx).eq, CFC.sqrt_mul_sqrt_self R_rx hR_rx.nonneg]
  have hT_eq : ∀ M : Matrix (Fin N_T) (Fin N_T) ℂ,
      (CFC.sqrt M)ᵀ = (CFC.sqrt M).map (starRingEnd ℂ) := fun M ↦ by
    ext i j
    simpa [Matrix.conjTranspose_apply] using
      (congrFun (congrFun (cfc_sqrt_isHermitian M).eq j) i).symm
  have hsqrtR_tx : (CFC.sqrt R_tx)ᵀ * (CFC.sqrt R_tx).map star = R_tx.map star := by
    change (CFC.sqrt R_tx)ᵀ * (CFC.sqrt R_tx).map (starRingEnd ℂ) = R_tx.map (starRingEnd ℂ)
    rw [hT_eq R_tx, ← Matrix.map_mul, CFC.sqrt_mul_sqrt_self R_tx hR_tx.nonneg]
  have htx : (CFC.sqrt R_tx * CFC.sqrt C_tx)ᵀ * (CFC.sqrt R_tx * CFC.sqrt C_tx)ᵀᴴ =
      txKernel C_tx R_tx := by
    have hstar : (CFC.sqrt R_tx * CFC.sqrt C_tx)ᵀᴴ =
        (CFC.sqrt R_tx).map star * (CFC.sqrt C_tx).map star := by
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.mul_apply,
        Matrix.map_apply, star_sum, star_mul']
    rw [hstar, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt R_tx)ᵀ,
      hsqrtR_tx, txKernel_def, Matrix.mul_assoc]
  have hrx : (CFC.sqrt C_rx * CFC.sqrt R_rx) * (CFC.sqrt C_rx * CFC.sqrt R_rx)ᴴ =
      rxKernel C_rx R_rx := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt R_rx),
      hsqrtR_rx, rxKernel_def, Matrix.mul_assoc]
  rw [Matrix.mul_one]
  dsimp only [L]
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, htx, hrx]

/-- Stochastic law of the vectorized correlated Rayleigh channel:
for `H_iid ~ stdComplexGaussianMatrix N_R N_T`, the vectorized correlated channel
`h = vec(correlatedChannelMatrix C_rx R_rx C_tx R_tx H_iid)` is proper complex Gaussian
`CN(0, Σ_T ⊗ Σ_R)`. -/
theorem map_vec_correlatedChannelMatrix {N_R N_T : ℕ}
    (C_rx : Matrix (Fin N_R) (Fin N_R) ℂ) {R_rx : Matrix (Fin N_R) (Fin N_R) ℂ}
    (hR_rx : R_rx.PosSemidef) (C_tx : Matrix (Fin N_T) (Fin N_T) ℂ)
    {R_tx : Matrix (Fin N_T) (Fin N_T) ℂ} (hR_tx : R_tx.PosSemidef) :
    (stdComplexGaussianMatrix N_R N_T).map
        (fun H_iid ↦ (correlatedChannelMatrix C_rx R_rx C_tx R_tx H_iid).vec) =
      properComplexGaussianMeasure 0 (txKernel C_tx R_tx ⊗ₖ rxKernel C_rx R_rx) := by
  let L := (CFC.sqrt R_tx * CFC.sqrt C_tx)ᵀ ⊗ₖ (CFC.sqrt C_rx * CFC.sqrt R_rx)
  have hfun : (fun H_iid : Matrix (Fin N_R) (Fin N_T) ℂ ↦
      (correlatedChannelMatrix C_rx R_rx C_tx R_tx H_iid).vec) =
      (fun v : Fin N_T × Fin N_R → ℂ ↦ L *ᵥ v + 0) ∘
        (fun H_iid : Matrix (Fin N_R) (Fin N_T) ℂ ↦ H_iid.vec) := by
    funext H_iid; simp [L, correlatedChannelMatrix_vec]
  have hmvec : Measurable (fun H_iid : Matrix (Fin N_R) (Fin N_T) ℂ ↦ H_iid.vec) :=
    Measurable.of_eval fun ⟨c, r⟩ ↦ (measurable_pi_apply c).comp (measurable_pi_apply r)
  rw [hfun, ← Measure.map_map (by fun_prop) hmvec, map_vec_stdComplexGaussianMatrix,
    map_affine_properComplexGaussianMeasure 0 Matrix.PosDef.one.posSemidef L 0,
    Matrix.mulVec_zero, add_zero, channelTransform_mul_conjTranspose hR_rx hR_tx]

/-- Entrywise second-moment expectation of the vectorized correlated Rayleigh channel:
`𝔼[h i * star (h j)] = (txKernel C_tx R_tx ⊗ₖ rxKernel C_rx R_rx) i j`. -/
theorem integral_vec_mul_conj_correlatedChannelMatrix {N_R N_T : ℕ}
    (C_rx : Matrix (Fin N_R) (Fin N_R) ℂ) {R_rx : Matrix (Fin N_R) (Fin N_R) ℂ}
    (hR_rx : R_rx.PosSemidef) (C_tx : Matrix (Fin N_T) (Fin N_T) ℂ)
    {R_tx : Matrix (Fin N_T) (Fin N_T) ℂ} (hR_tx : R_tx.PosSemidef)
    (i j : Fin N_T × Fin N_R) :
    ∫ H_iid, (correlatedChannelMatrix C_rx R_rx C_tx R_tx H_iid).vec i *
      star ((correlatedChannelMatrix C_rx R_rx C_tx R_tx H_iid).vec j)
      ∂stdComplexGaussianMatrix N_R N_T =
      (txKernel C_tx R_tx ⊗ₖ rxKernel C_rx R_rx) i j := by
  let L := (CFC.sqrt R_tx * CFC.sqrt C_tx)ᵀ ⊗ₖ (CFC.sqrt C_rx * CFC.sqrt R_rx)
  have hmvec : Measurable (fun H_iid : Matrix (Fin N_R) (Fin N_T) ℂ ↦ H_iid.vec) :=
    Measurable.of_eval fun ⟨c, r⟩ ↦ (measurable_pi_apply c).comp (measurable_pi_apply r)
  have hL : Measurable (fun v : Fin N_T × Fin N_R → ℂ ↦ L *ᵥ v) := by fun_prop
  have hmeas : Measurable
      (fun H_iid : Matrix (Fin N_R) (Fin N_T) ℂ ↦
        (correlatedChannelMatrix C_rx R_rx C_tx R_tx H_iid).vec) := by
    have hfun : (fun H_iid : Matrix (Fin N_R) (Fin N_T) ℂ ↦
        (correlatedChannelMatrix C_rx R_rx C_tx R_tx H_iid).vec) =
        (fun v : Fin N_T × Fin N_R → ℂ ↦ L *ᵥ v) ∘
          (fun H_iid : Matrix (Fin N_R) (Fin N_T) ℂ ↦ H_iid.vec) := by
      funext H_iid; simp [L, correlatedChannelMatrix_vec]
    rw [hfun]
    exact hL.comp hmvec
  have hcont : Continuous (fun z : Fin N_T × Fin N_R → ℂ ↦ z i * star (z j)) :=
    (continuous_apply i).mul (continuous_star.comp (continuous_apply j))
  rw [← integral_map hmeas.aemeasurable hcont.aestronglyMeasurable,
    map_vec_correlatedChannelMatrix C_rx hR_rx C_tx hR_tx]
  simpa using integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin N_T × Fin N_R → ℂ)
    (txKernel_kronecker_rxKernel_posSemidef C_tx hR_tx C_rx hR_rx) i j

end CorrelatedChannel

/-! ### 3. Spatial Scattering Integral & Mutual Coupling (`eqn:R_rx_m_n`) -/

section ExampleOne

/-- Three-dimensional wave vector `k(φ, θ) = (2π / λ) (cos θ cos φ, cos θ sin φ, sin θ)ᵀ`. -/
noncomputable def scatteringWaveVector (wavelength φ θ : ℝ) : Fin 3 → ℝ :=
  (2 * Real.pi / wavelength) •
    ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, Real.sin θ]

lemma scatteringWaveVector_def (wavelength φ θ : ℝ) :
    scatteringWaveVector wavelength φ θ =
      (2 * Real.pi / wavelength) •
        ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, Real.sin θ] := by
  rfl

@[simp, grind =]
theorem scatteringWaveVector_apply (wavelength φ θ : ℝ) (i : Fin 3) :
    scatteringWaveVector wavelength φ θ i =
      (2 * Real.pi / wavelength) *
        ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, Real.sin θ] i := by
  rfl

/-- Spatial correlation matrix defined by the 3D angular scattering integral
`R(m, n) = ∫_{φ₀}^{φ₁} ∫_{-π/2}^{π/2} f(φ, θ) exp(i k(φ, θ)ᵀ (r_m - r_n)) dθ dφ`. -/
noncomputable def scatteringSpatialCorr {N : ℕ} (f : ℝ → ℝ → ℝ) (wavelength : ℝ)
    (r : Fin N → Fin 3 → ℝ) (φ₀ φ₁ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun m n ↦
    ∫ φ in Set.Icc φ₀ φ₁, ∫ θ in Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
      (f φ θ : ℂ) * Complex.exp
        (((scatteringWaveVector wavelength φ θ ⬝ᵥ (r m - r n) : ℝ) : ℂ) * Complex.I)

lemma scatteringSpatialCorr_def {N : ℕ} (f : ℝ → ℝ → ℝ) (wavelength : ℝ)
    (r : Fin N → Fin 3 → ℝ) (φ₀ φ₁ : ℝ) :
    scatteringSpatialCorr f wavelength r φ₀ φ₁ =
      Matrix.of fun m n ↦
        ∫ φ in Set.Icc φ₀ φ₁, ∫ θ in Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
          (f φ θ : ℂ) * Complex.exp
            (((scatteringWaveVector wavelength φ θ ⬝ᵥ (r m - r n) : ℝ) : ℂ) * Complex.I) := by
  rfl

@[simp, grind =]
theorem scatteringSpatialCorr_apply {N : ℕ} (f : ℝ → ℝ → ℝ) (wavelength : ℝ)
    (r : Fin N → Fin 3 → ℝ) (φ₀ φ₁ : ℝ) (m n : Fin N) :
    scatteringSpatialCorr f wavelength r φ₀ φ₁ m n =
      ∫ φ in Set.Icc φ₀ φ₁, ∫ θ in Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
        (f φ θ : ℂ) * Complex.exp
          (((scatteringWaveVector wavelength φ θ ⬝ᵥ (r m - r n) : ℝ) : ℂ) * Complex.I) := by
  rfl

private lemma integrable_scatteringKernel {N : ℕ} {f : ℝ → ℝ → ℝ} (wavelength : ℝ)
    (r : Fin N → Fin 3 → ℝ) (φ₀ φ₁ : ℝ)
    (hf : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Icc φ₀ φ₁)).prod
        (volume.restrict (Set.Icc (-(Real.pi / 2)) (Real.pi / 2))))) (m n : Fin N) :
    Integrable (fun p : ℝ × ℝ ↦ (f p.1 p.2 : ℂ) *
      Complex.exp (((scatteringWaveVector wavelength p.1 p.2 ⬝ᵥ (r m - r n) : ℝ) : ℂ) *
        Complex.I))
      ((volume.restrict (Set.Icc φ₀ φ₁)).prod
        (volume.restrict (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)))) := by
  have hwave : Continuous fun p : ℝ × ℝ ↦ scatteringWaveVector wavelength p.1 p.2 :=
    continuous_pi fun i ↦ by fin_cases i <;> simp only [scatteringWaveVector_apply] <;> fun_prop
  have hexp : Continuous fun p : ℝ × ℝ ↦
      Complex.exp (((scatteringWaveVector wavelength p.1 p.2 ⬝ᵥ (r m - r n) : ℝ) : ℂ) *
        Complex.I) := by
    simp only [dotProduct]
    fun_prop
  refine hf.norm.mono'
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
      hexp.aestronglyMeasurable) (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact le_rfl

/-- Fubini symmetry for `scatteringSpatialCorr`: swapping `∫ φ` and `∫ θ` preserves entries. -/
theorem scatteringSpatialCorr_integral_swap {N : ℕ} {f : ℝ → ℝ → ℝ} (wavelength : ℝ)
    (r : Fin N → Fin 3 → ℝ) (φ₀ φ₁ : ℝ)
    (hf : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Icc φ₀ φ₁)).prod
        (volume.restrict (Set.Icc (-(Real.pi / 2)) (Real.pi / 2))))) (m n : Fin N) :
    scatteringSpatialCorr f wavelength r φ₀ φ₁ m n =
      ∫ θ in Set.Icc (-(Real.pi / 2)) (Real.pi / 2), ∫ φ in Set.Icc φ₀ φ₁,
        (f φ θ : ℂ) * Complex.exp
          (((scatteringWaveVector wavelength φ θ ⬝ᵥ (r m - r n) : ℝ) : ℂ) * Complex.I) := by
  have hint := integrable_scatteringKernel wavelength r φ₀ φ₁ hf m n
  rw [scatteringSpatialCorr_apply, ← integral_prod _ hint, integral_prod_symm _ hint]

/-- `scatteringSpatialCorr` is Hermitian for any integrable real scattering density `f`. -/
theorem scatteringSpatialCorr_isHermitian {N : ℕ} {f : ℝ → ℝ → ℝ} (wavelength : ℝ)
    (r : Fin N → Fin 3 → ℝ) (φ₀ φ₁ : ℝ)
    (hf : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Icc φ₀ φ₁)).prod
        (volume.restrict (Set.Icc (-(Real.pi / 2)) (Real.pi / 2))))) :
    (scatteringSpatialCorr f wavelength r φ₀ φ₁).IsHermitian := by
  ext m n
  have hint_nm := integrable_scatteringKernel wavelength r φ₀ φ₁ hf n m
  have hint_mn := integrable_scatteringKernel wavelength r φ₀ φ₁ hf m n
  simp only [Matrix.conjTranspose_apply, scatteringSpatialCorr_apply, Complex.star_def]
  rw [← integral_prod _ hint_nm, ← integral_prod _ hint_mn,
    ← Complex.conjCLE_apply, ← Complex.conjCLE.integral_comp_comm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [Complex.conjCLE_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    Complex.conj_I, mul_neg]
  congr 2
  rw [← neg_mul, ← Complex.ofReal_neg, ← dotProduct_neg, neg_sub]

private lemma integrable_and_integral_finset_sum {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {g : ι → α → ℂ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun p ↦ ∑ i ∈ s, g i p) μ ∧
      (∫ p, (∑ i ∈ s, g i p) ∂μ) = ∑ i ∈ s, ∫ p, g i p ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hit ih =>
    obtain ⟨hint, heq⟩ := ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    have hi := hg i (Finset.mem_insert_self i t)
    simp only [Finset.sum_insert hit]
    exact ⟨hi.add hint, by rw [integral_add hi hint, heq]⟩

/-- `scatteringSpatialCorr` is positive semidefinite whenever `0 ≤ f` and `f` is integrable. -/
theorem scatteringSpatialCorr_posSemidef {N : ℕ} {f : ℝ → ℝ → ℝ} (wavelength : ℝ)
    (r : Fin N → Fin 3 → ℝ) (φ₀ φ₁ : ℝ) (hf_nonneg : ∀ φ θ, 0 ≤ f φ θ)
    (hf : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Icc φ₀ φ₁)).prod
        (volume.restrict (Set.Icc (-(Real.pi / 2)) (Real.pi / 2))))) :
    (scatteringSpatialCorr f wavelength r φ₀ φ₁).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨scatteringSpatialCorr_isHermitian wavelength r φ₀ φ₁ hf, fun xv ↦ ?_⟩
  let μ := (volume.restrict (Set.Icc φ₀ φ₁)).prod
    (volume.restrict (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)))
  let F : Fin N → Fin N → ℝ × ℝ → ℂ := fun m n p ↦ star (xv m) * xv n * ((f p.1 p.2 : ℂ) *
    Complex.exp (((scatteringWaveVector wavelength p.1 p.2 ⬝ᵥ (r m - r n) : ℝ) : ℂ) * Complex.I))
  have hF_int : ∀ m n, Integrable (F m n) μ := fun m n ↦
    (integrable_scatteringKernel wavelength r φ₀ φ₁ hf m n).const_mul (star (xv m) * xv n)
  have hquad : star xv ⬝ᵥ (scatteringSpatialCorr f wavelength r φ₀ φ₁) *ᵥ xv =
      ∫ p, (∑ m : Fin N, ∑ n : Fin N, F m n p) ∂μ := by
    rw [dotProduct]
    simp only [Matrix.mulVec, dotProduct, scatteringSpatialCorr_apply, Pi.star_apply,
      Finset.mul_sum]
    have hterm : ∀ m n : Fin N, star (xv m) * ((∫ φ in Set.Icc φ₀ φ₁,
        ∫ θ in Set.Icc (-(Real.pi / 2)) (Real.pi / 2), (f φ θ : ℂ) * Complex.exp
          (((∑ k : Fin 3, scatteringWaveVector wavelength φ θ k * (r m - r n) k : ℝ) : ℂ) *
            Complex.I)) * xv n) =
        ∫ p, F m n p ∂μ := fun m n ↦ by
      have hint := integrable_scatteringKernel wavelength r φ₀ φ₁ hf m n
      simp only [dotProduct] at hint
      rw [← mul_assoc, ← integral_prod _ hint, ← integral_const_mul, ← integral_mul_const]
      exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by dsimp [F, dotProduct]; ring)
    simp_rw [hterm]
    have hinner : ∀ m : Fin N,
        (∑ n : Fin N, ∫ p, F m n p ∂μ) = ∫ p, (∑ n : Fin N, F m n p) ∂μ := fun m ↦
      (integrable_and_integral_finset_sum Finset.univ fun n _ ↦ hF_int m n).2.symm
    simp_rw [hinner]
    exact (integrable_and_integral_finset_sum Finset.univ fun m _ ↦
      (integrable_and_integral_finset_sum Finset.univ fun n _ ↦ hF_int m n).1).2.symm
  have hpoint : ∀ p : ℝ × ℝ, (∑ m : Fin N, ∑ n : Fin N, F m n p) =
      RCLike.ofReal (f p.1 p.2 * ‖∑ n : Fin N, xv n *
        Complex.exp (-((scatteringWaveVector wavelength p.1 p.2 ⬝ᵥ r n : ℝ) : ℂ) *
          Complex.I)‖ ^ 2) := fun p ↦ by
    let z : ℂ := ∑ n : Fin N, xv n *
      Complex.exp (-((scatteringWaveVector wavelength p.1 p.2 ⬝ᵥ r n : ℝ) : ℂ) * Complex.I)
    have hz_star : star z = ∑ m : Fin N, star (xv m) *
        Complex.exp (((scatteringWaveVector wavelength p.1 p.2 ⬝ᵥ r m : ℝ) : ℂ) * Complex.I) := by
      simp [z, star_sum, star_mul', ← Complex.exp_conj, map_mul, Complex.conj_I]
    have hnorm : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]
    change (∑ m : Fin N, ∑ n : Fin N, F m n p) = ((f p.1 p.2 * ‖z‖ ^ 2 : ℝ) : ℂ)
    rw [Complex.ofReal_mul, hnorm, hz_star, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp [F]
    have hexp : Complex.exp
        (((scatteringWaveVector wavelength p.1 p.2 ⬝ᵥ (r m - r n) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((scatteringWaveVector wavelength p.1 p.2 ⬝ᵥ r m : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-((scatteringWaveVector wavelength p.1 p.2 ⬝ᵥ r n : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, dotProduct_sub, Complex.ofReal_sub]; congr 1; ring
    rw [hexp]; ring
  rw [hquad, integral_congr_ae (Filter.Eventually.of_forall hpoint), integral_ofReal]
  exact RCLike.ofReal_nonneg.mpr
    (integral_nonneg fun p ↦ mul_nonneg (hf_nonneg p.1 p.2) (sq_nonneg _))

/-- Electromagnetic mutual coupling matrix `C = (Z + R • I)⁻¹` with impedance matrix `Z` and
antenna dissipation resistance `R`. -/
noncomputable def mutualCouplingMatrix {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℂ) (R : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (Z + (R : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹

lemma mutualCouplingMatrix_def {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℂ) (R : ℝ) :
    mutualCouplingMatrix Z R = (Z + (R : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ := by
  rfl

@[simp, grind =]
theorem mutualCouplingMatrix_apply {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℂ) (R : ℝ)
    (m n : Fin N) :
    mutualCouplingMatrix Z R m n =
      (Z + (R : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ m n := by
  rfl

/-- When `Z.PosSemidef` and `0 < R`, `mutualCouplingMatrix Z R` is positive definite (hence
invertible and Hermitian). -/
theorem mutualCouplingMatrix_posDef {N : ℕ} {Z : Matrix (Fin N) (Fin N) ℂ}
    (hZ : Z.PosSemidef) {R : ℝ} (hR : 0 < R) : (mutualCouplingMatrix Z R).PosDef := by
  have hRpos : ((R : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosDef := by
    simpa only [← Complex.coe_smul] using Matrix.PosDef.one.smul (by exact_mod_cast hR)
  rw [mutualCouplingMatrix_def, add_comm]
  exact (hRpos.add_posSemidef hZ).inv

end ExampleOne

end Papers.arxiv_2510_08887
