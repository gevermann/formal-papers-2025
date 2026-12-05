module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruohai Guo, Jiang Zhu, Xing Jiang,
   Fengzhong Qu, "Fast and Efficient Implementation of the Maximum Likelihood Estimation for the
   Linear Regression with Gaussian Model Uncertainty", arXiv:2507.11249 (v1),
   https://arxiv.org/abs/2507.11249v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2507_11249.Defs
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Gaussian Model Reduction, SVD Rotation, and Lifting Equivalence

This module formalizes the Gaussian equivalent-noise reduction, orthogonal SVD coordinate
invariance, economy residual norm splitting, and multi-step slack and squared-variable lifting
equivalences (`x̃ ↔ (u, t) ↔ (o, t) ↔ (w, z)`) of Ruohai Guo, Jiang Zhu, Xing Jiang, and Fengzhong
Qu, *"Fast and Efficient Implementation of the Maximum Likelihood Estimation for the Linear
Regression with Gaussian Model Uncertainty"*, `arXiv:2507.11249v1`.

## Main declarations

* `Papers.arxiv_2507_11249.eqNoiseVar_pos`, `posDef_eqNoiseCovMatrix`,
  `posSemidef_eqNoiseCovMatrix`, `integral_measurementLaw`, `covarianceBilin_measurementLaw`,
  `charFun_measurementLaw`, `hasLaw_measurementLaw_of_indep`, `measurementLaw_eq_withDensity`,
  `neg_log_multivariateGaussianPDFReal_measurementLaw`,
  `isMLE_iff_isMaxOn_multivariateGaussianPDFReal`: positivity of equivalent noise variance and
  covariance, mean/covariance/characteristic function of `measurementLaw`, exact marginal Gaussian
  law of `(H + E) x + ε`, Lebesgue density representation, exact negative log-density identity,
  and equivalence between `IsMLE` and global maximization of the Gaussian likelihood density.
* `Papers.arxiv_2507_11249.unrotVec_rotVec`, `rotVec_unrotVec`, `sum_sq_rotVec`,
  `norm_sq_unrotVec`, `prefixNormSq_add_tailNormSq`, `tailNormSq_eq_sub_prefixNormSq`,
  `rank_le_min`, `fullSVD_s_eq_zero_of_rank_le`, `mleNegLogLikelihood_eq_rotatedMleObj`,
  `isMLE_iff_isMinOn_rotatedMleObj`, `isMLE_iff_isMinOn_rotatedMleObj_rotVec`: orthogonal SVD
  invariance, economy residual norm identity, and equivalence between `IsMLE` and global
  minimization of `rotatedMleObj`.
* `Papers.arxiv_2507_11249.isSlackFeasible_div_sqrt`, `slackObjH_div_sqrt_eq_rotatedMleObj`,
  `eqNoiseVar_div_of_isSlackFeasible`, `rotatedMleObj_div_eq_slackObjH`,
  `isMinOn_rotatedMleObj_iff_slackObjH`, `isSlackFeasible_neg_iff`, `isSymSlackFeasible_abs`,
  `symObjG_abs_le_slackObjH`, `slackObjH_signAligned_eq_symObjG`, `isLiftedFeasible_sq`,
  `liftedObj_sq_eq_symObjG`, `isSymSlackFeasible_sqrt`, `symObjG_sqrt_eq_liftedObj`,
  `rotatedMleObj_recoverRotXFromLifted`, `liftedObj_div_le_rotatedMleObj`,
  `liftedOptimal_iff_rotatedMle_min`, `isLiftedOptimal_of_isMinOn_rotatedMleObj`,
  `isMLE_recoverRotXFromLifted_of_isLiftedOptimal`: complete reparameterization chain and primal
  recovery of global maximum likelihood estimators.

## Source correspondence

* `main_SP.tex`, Section 2: `eqNoiseVar_pos`,
  `posDef_eqNoiseCovMatrix`, `posSemidef_eqNoiseCovMatrix`, `integral_measurementLaw`,
  `covarianceBilin_measurementLaw`, `charFun_measurementLaw`, `hasLaw_measurementLaw_of_indep`,
  `measurementLaw_eq_withDensity`, `neg_log_multivariateGaussianPDFReal_measurementLaw`,
  `isMLE_iff_isMaxOn_multivariateGaussianPDFReal`.
* Section 3 (`\label{HSVD}`, line 246, line 700):
  `unrotVec_rotVec`, `rotVec_unrotVec`, `sum_sq_rotVec`, `norm_sq_unrotVec`,
  `prefixNormSq_add_tailNormSq`, `tailNormSq_eq_sub_prefixNormSq`, `rank_le_min`,
  `fullSVD_s_eq_zero_of_rank_le`, `mleNegLogLikelihood_eq_rotatedMleObj`,
  `isMLE_iff_isMinOn_rotatedMleObj`, `isMLE_iff_isMinOn_rotatedMleObj_rotVec`.
* Section 3:
  `isSlackFeasible_div_sqrt`, `slackObjH_div_sqrt_eq_rotatedMleObj`,
  `eqNoiseVar_div_of_isSlackFeasible`, `rotatedMleObj_div_eq_slackObjH`,
  `isMinOn_rotatedMleObj_iff_slackObjH`, `isSlackFeasible_neg_iff`, `isSymSlackFeasible_abs`,
  `symObjG_abs_le_slackObjH`, `slackObjH_signAligned_eq_symObjG`, `isLiftedFeasible_sq`,
  `liftedObj_sq_eq_symObjG`, `isSymSlackFeasible_sqrt`, `symObjG_sqrt_eq_liftedObj`,
  `rotatedMleObj_recoverRotXFromLifted`, `liftedObj_div_le_rotatedMleObj`,
  `liftedOptimal_iff_rotatedMle_min`, `isLiftedOptimal_of_isMinOn_rotatedMleObj`,
  `isMLE_recoverRotXFromLifted_of_isLiftedOptimal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_11249

open Matrix ProbabilityTheory MeasureTheory
open scoped BigOperators

/-! ### 1. Gaussian Model Properties and Economy SVD Reduction (`§2`, `§3`) -/

section GaussianModel

open scoped RealInnerProductSpace

/-- For nonnegative model-uncertainty variance `0 ≤ σeSq` and positive measurement-noise variance
`0 < σepsSq`, the equivalent scalar variance `σ_e^2 ‖x‖_2^2 + σ_ε^2` is strictly positive. -/
theorem eqNoiseVar_pos {N : ℕ} {σeSq σepsSq : ℝ} (hσe : 0 ≤ σeSq) (hσeps : 0 < σepsSq)
    (x : EuclideanSpace ℝ (Fin N)) :
    0 < eqNoiseVar σeSq σepsSq x := by
  rw [eqNoiseVar_def]
  positivity

/-- For `0 ≤ σeSq` and `0 < σepsSq`, the isotropic equivalent-noise covariance matrix
`(σ_e^2 ‖x‖_2^2 + σ_ε^2) I_M` is positive definite. -/
theorem posDef_eqNoiseCovMatrix {N : ℕ} (M : ℕ) {σeSq σepsSq : ℝ}
    (hσe : 0 ≤ σeSq) (hσeps : 0 < σepsSq) (x : EuclideanSpace ℝ (Fin N)) :
    (eqNoiseCovMatrix M σeSq σepsSq x).PosDef := by
  rw [eqNoiseCovMatrix_def]
  exact Matrix.PosDef.one.smul (eqNoiseVar_pos hσe hσeps x)

/-- For `0 ≤ σeSq` and `0 < σepsSq`, the isotropic equivalent-noise covariance matrix
`(σ_e^2 ‖x‖_2^2 + σ_ε^2) I_M` is positive semidefinite. -/
theorem posSemidef_eqNoiseCovMatrix {N : ℕ} (M : ℕ) {σeSq σepsSq : ℝ}
    (hσe : 0 ≤ σeSq) (hσeps : 0 < σepsSq) (x : EuclideanSpace ℝ (Fin N)) :
    (eqNoiseCovMatrix M σeSq σepsSq x).PosSemidef :=
  (posDef_eqNoiseCovMatrix M hσe hσeps x).posSemidef

/-- The Bochner mean of `measurementLaw H σeSq σepsSq x` equals `H x` in
`EuclideanSpace ℝ (Fin M)`. -/
theorem integral_measurementLaw {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (σeSq σepsSq : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ∫ y, y ∂(measurementLaw H σeSq σepsSq x) = toEuclideanLin H x := by
  rw [measurementLaw_def, integral_id_multivariateGaussian]

/-- Under `0 ≤ σeSq` and `0 < σepsSq`, the bilinear covariance form of
`measurementLaw H σeSq σepsSq x` is `(σ_e^2 ‖x‖_2^2 + σ_ε^2) ⟪u, v⟫`. -/
theorem covarianceBilin_measurementLaw {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    {σeSq σepsSq : ℝ} (hσe : 0 ≤ σeSq) (hσeps : 0 < σepsSq)
    (x : EuclideanSpace ℝ (Fin N)) (u v : EuclideanSpace ℝ (Fin M)) :
    covarianceBilin (measurementLaw H σeSq σepsSq x) u v =
      eqNoiseVar σeSq σepsSq x * ⟪u, v⟫ := by
  rw [measurementLaw_def,
    covarianceBilin_multivariateGaussian (posSemidef_eqNoiseCovMatrix M hσe hσeps x),
    eqNoiseCovMatrix_def, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    PiLp.inner_apply]
  congr 1
  simp only [dotProduct, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Under `0 ≤ σeSq` and `0 < σepsSq`, the characteristic function of
`measurementLaw H σeSq σepsSq x` at `u` is
`exp(⟪u, H x⟫ i - (σ_e^2 ‖x‖_2^2 + σ_ε^2) ‖u‖^2 / 2)`. -/
theorem charFun_measurementLaw {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    {σeSq σepsSq : ℝ} (hσe : 0 ≤ σeSq) (hσeps : 0 < σepsSq)
    (x : EuclideanSpace ℝ (Fin N)) (u : EuclideanSpace ℝ (Fin M)) :
    charFun (measurementLaw H σeSq σepsSq x) u =
      Complex.exp (↑⟪u, toEuclideanLin H x⟫ * Complex.I -
        ↑(eqNoiseVar σeSq σepsSq x * ‖u‖ ^ 2) / 2) := by
  rw [measurementLaw_def,
    charFun_multivariateGaussian (posSemidef_eqNoiseCovMatrix M hσe hσeps x),
    eqNoiseCovMatrix_def, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hnorm : u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [dotProduct, Real.norm_eq_abs, sq]
  rw [hnorm]

private lemma ofLp_toEuclideanLin {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    (toEuclideanLin H x).ofLp = H *ᵥ x.ofLp := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- If the entries `E m n ~ N(0, σ_e^2)` and noise coordinates `ε m ~ N(0, σ_ε^2)` are mutually
independent real Gaussian random variables, then the noisy measurement vector
`y(ω) = (H + E(ω)) x + ε(ω)` in `EuclideanSpace ℝ (Fin M)` has exact marginal distribution
`measurementLaw H σeSq σepsSq x`. -/
theorem hasLaw_measurementLaw_of_indep {M N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (H : Matrix (Fin M) (Fin N) ℝ)
    {σeSq σepsSq : ℝ} (hσe : 0 ≤ σeSq) (hσeps : 0 < σepsSq)
    (x : EuclideanSpace ℝ (Fin N))
    (E : Fin M → Fin N → Ω → ℝ) (ε : Fin M → Ω → ℝ)
    (hIndep : iIndepFun (Sum.elim (fun p : Fin M × Fin N ↦ E p.1 p.2) ε) P)
    (hE : ∀ m n, HasLaw (E m n) (gaussianReal 0 σeSq.toNNReal) P)
    (hε : ∀ m, HasLaw (ε m) (gaussianReal 0 σepsSq.toNNReal) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 ((H + Matrix.of fun m n ↦ E m n ω) *ᵥ x.ofLp + (ε · ω)))
      (measurementLaw H σeSq σepsSq x) P := by
  let g : (Fin M × Fin N) ⊕ Fin M → ℝ → EuclideanSpace ℝ (Fin M) :=
    Sum.elim
      (fun p r ↦ WithLp.toLp 2 fun m' ↦ if m' = p.1 then r * x p.2 else 0)
      (fun m r ↦ WithLp.toLp 2 fun m' ↦ if m' = m then r else 0)
  let ξ : (Fin M × Fin N) ⊕ Fin M → Ω → ℝ := Sum.elim (fun p ↦ E p.1 p.2) ε
  let Z : (Fin M × Fin N) ⊕ Fin M → Ω → EuclideanSpace ℝ (Fin M) := fun k ω ↦ g k (ξ k ω)
  have hg_meas : ∀ k, Measurable (g k) := by
    have htoLp : Measurable (WithLp.toLp 2 : (Fin M → ℝ) → EuclideanSpace ℝ (Fin M)) := by
      fun_prop
    rintro (p | m)
    · refine htoLp.comp (measurable_pi_iff.mpr fun m' ↦ ?_)
      by_cases h : m' = p.1 <;> simp only [h, ↓reduceIte] <;> fun_prop
    · refine htoLp.comp (measurable_pi_iff.mpr fun m' ↦ ?_)
      by_cases h : m' = m <;> simp only [h, ↓reduceIte] <;> fun_prop
  have hξ_aemeas : ∀ k, AEMeasurable (ξ k) P := by
    rintro (⟨m, n⟩ | m)
    · exact (hE m n).aemeasurable
    · exact (hε m).aemeasurable
  have hZ_indep : iIndepFun Z P := hIndep.comp g hg_meas
  have hZ_aemeas : ∀ k, AEMeasurable (Z k) P := fun k ↦ (hg_meas k).comp_aemeasurable (hξ_aemeas k)
  let Y : Ω → EuclideanSpace ℝ (Fin M) :=
    fun ω ↦ WithLp.toLp 2 ((H + Matrix.of fun m n ↦ E m n ω) *ᵥ x.ofLp + (ε · ω))
  have hY_eq : Y = (fun v ↦ toEuclideanLin H x + v) ∘ (fun ω ↦ ∑ k, Z k ω) := by
    ext ω m
    change ((H + Matrix.of fun m n ↦ E m n ω) *ᵥ x.ofLp + (ε · ω)) m =
      (toEuclideanLin H x).ofLp m + (∑ k, Z k ω).ofLp m
    rw [ofLp_toEuclideanLin, Pi.add_apply, Matrix.add_mulVec, Pi.add_apply, WithLp.ofLp_sum,
      Finset.sum_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have h1 : (∑ m' : Fin M, ∑ n : Fin N, (Z (Sum.inl (m', n)) ω).ofLp m) =
        (Matrix.of (fun m n ↦ E m n ω) *ᵥ x.ofLp) m := by
      rw [Finset.sum_eq_single m]
      · simp [Z, g, ξ, Matrix.mulVec, dotProduct]
      · intro m' _ hm'
        exact Finset.sum_eq_zero fun n _ ↦ by simp [Z, g, ξ, hm'.symm]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    have h2 : (∑ m' : Fin M, (Z (Sum.inr m') ω).ofLp m) = ε m ω := by
      rw [Finset.sum_eq_single m]
      · simp [Z, g, ξ]
      · intro m' _ hm'
        simp [Z, g, ξ, hm'.symm]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    rw [h1, h2, add_assoc]
  have hY_aemeas : AEMeasurable Y P := by
    rw [hY_eq]
    exact (measurable_const_add _).comp_aemeasurable (Finset.aemeasurable_fun_sum _ fun k _ ↦
      hZ_aemeas k)
  refine ⟨hY_aemeas, ?_⟩
  have : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hY_aemeas MeasurableSet.univ]; simp⟩
  have : IsProbabilityMeasure (measurementLaw H σeSq σepsSq x) := by
    rw [measurementLaw_def]
    infer_instance
  refine Measure.ext_of_charFun ?_
  ext u
  have hchar_Z : ∀ k, charFun (P.map (Z k)) u =
      match k with
      | Sum.inl (m, n) => Complex.exp (-↑(σeSq * (x n * u m) ^ 2) / 2)
      | Sum.inr m => Complex.exp (-↑(σepsSq * u m ^ 2) / 2) := by
    rintro (⟨m, n⟩ | m)
    · have hmap : P.map (Z (Sum.inl (m, n))) =
          (gaussianReal 0 σeSq.toNNReal).map (g (Sum.inl (m, n))) := by
        rw [← (hE m n).map_eq, AEMeasurable.map_map_of_aemeasurable (hg_meas _).aemeasurable
          (hE m n).aemeasurable]
        rfl
      rw [hmap, charFun_apply, integral_map (hg_meas _).aemeasurable (by fun_prop)]
      have hinner : ∀ r : ℝ, ⟪g (Sum.inl (m, n)) r, u⟫ = (x n * u m) * r := by
        intro r
        simp [g, PiLp.inner_apply]
        ring
      have hcf := charFun_gaussianReal (μ := 0) (v := σeSq.toNNReal) (x n * u m)
      rw [charFun_apply_real] at hcf
      simp_rw [hinner, Complex.ofReal_mul (x n * u m)]
      rw [hcf]
      congr 1
      rw [Real.coe_toNNReal σeSq hσe]
      push_cast
      ring
    · have hmap : P.map (Z (Sum.inr m)) =
          (gaussianReal 0 σepsSq.toNNReal).map (g (Sum.inr m)) := by
        rw [← (hε m).map_eq, AEMeasurable.map_map_of_aemeasurable (hg_meas _).aemeasurable
          (hε m).aemeasurable]
        rfl
      rw [hmap, charFun_apply, integral_map (hg_meas _).aemeasurable (by fun_prop)]
      have hinner : ∀ r : ℝ, ⟪g (Sum.inr m) r, u⟫ = u m * r := by
        intro r
        simp [g, PiLp.inner_apply, mul_comm]
      have hcf := charFun_gaussianReal (μ := 0) (v := σepsSq.toNNReal) (u m)
      rw [charFun_apply_real] at hcf
      simp_rw [hinner, Complex.ofReal_mul (u m)]
      rw [hcf]
      congr 1
      rw [Real.coe_toNNReal σepsSq hσeps.le]
      push_cast
      ring
  have hsum_meas : AEMeasurable (fun ω ↦ ∑ k, Z k ω) P :=
    Finset.aemeasurable_fun_sum _ fun k _ ↦ hZ_aemeas k
  have hchar_sum : charFun (P.map (fun ω ↦ ∑ k, Z k ω)) u =
      Complex.exp (-↑(eqNoiseVar σeSq σepsSq x * ‖u‖ ^ 2) / 2) := by
    have hprod := congrFun (hZ_indep.charFun_map_fun_sum_eq_prod hZ_aemeas) u
    rw [Finset.prod_apply] at hprod
    rw [hprod, Fintype.prod_sum_type, Fintype.prod_prod_type]
    simp only [hchar_Z, ← Complex.exp_sum]
    rw [← Complex.exp_add]
    congr 1
    have hu_sq : ‖u‖ ^ 2 = ∑ m : Fin M, u m ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp [Real.norm_eq_abs, sq_abs]
    rw [eqNoiseVar_apply, hu_sq]
    simp_rw [← Finset.sum_div]
    push_cast
    simp_rw [mul_pow, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.mul_sum]
    ring
  change charFun (P.map Y) u = charFun (measurementLaw H σeSq σepsSq x) u
  rw [charFun_measurementLaw H hσe hσeps x u, hY_eq,
    ← AEMeasurable.map_map_of_aemeasurable (measurable_const_add _).aemeasurable hsum_meas,
    charFun_apply, integral_map (measurable_const_add _).aemeasurable (by fun_prop)]
  have hshift : (fun z : EuclideanSpace ℝ (Fin M) ↦
      Complex.exp (↑⟪toEuclideanLin H x + z, u⟫ * Complex.I)) =
      fun z ↦ Complex.exp (↑⟪u, toEuclideanLin H x⟫ * Complex.I) *
        Complex.exp (↑⟪z, u⟫ * Complex.I) := by
    ext z
    rw [inner_add_left, real_inner_comm (toEuclideanLin H x) u, Complex.ofReal_add, add_mul,
      Complex.exp_add]
  rw [hshift, integral_const_mul, ← charFun_apply, hchar_sum, ← Complex.exp_add]
  congr 1
  ring

/-- Under `0 ≤ σeSq` and `0 < σepsSq`, the Gaussian measurement distribution
`measurementLaw H σeSq σepsSq x` is absolutely continuous with respect to Lebesgue measure with
density `TauCeti.Probability.multivariateGaussianPDF`. -/
theorem measurementLaw_eq_withDensity {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    {σeSq σepsSq : ℝ} (hσe : 0 ≤ σeSq) (hσeps : 0 < σepsSq)
    (x : EuclideanSpace ℝ (Fin N)) :
    measurementLaw H σeSq σepsSq x =
      volume.withDensity
        (TauCeti.Probability.multivariateGaussianPDF
          (toEuclideanLin H x) (eqNoiseCovMatrix M σeSq σepsSq x)) := by
  rw [measurementLaw_def]
  exact TauCeti.Probability.multivariateGaussian_eq_withDensity
    (posDef_eqNoiseCovMatrix M hσe hσeps x) (toEuclideanLin H x)

/-- The exact negative log-density of the marginalized Gaussian measurement law equals
`mleNegLogLikelihood H y σeSq σepsSq x` up to the `x`-independent constant
`(M / 2) log (2 π)`. -/
theorem neg_log_multivariateGaussianPDFReal_measurementLaw {M N : ℕ}
    (H : Matrix (Fin M) (Fin N) ℝ) (y : EuclideanSpace ℝ (Fin M))
    {σeSq σepsSq : ℝ} (hσe : 0 ≤ σeSq) (hσeps : 0 < σepsSq)
    (x : EuclideanSpace ℝ (Fin N)) :
    -Real.log (TauCeti.Probability.multivariateGaussianPDFReal
        (toEuclideanLin H x) (eqNoiseCovMatrix M σeSq σepsSq x) y) =
      mleNegLogLikelihood H y σeSq σepsSq x + ((M : ℝ) / 2) * Real.log (2 * Real.pi) := by
  set v : ℝ := eqNoiseVar σeSq σepsSq x
  have hv : 0 < v := eqNoiseVar_pos hσe hσeps x
  have hdet : (eqNoiseCovMatrix M σeSq σepsSq x).det = v ^ M := by
    rw [eqNoiseCovMatrix_def, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  have hinv : (eqNoiseCovMatrix M σeSq σepsSq x)⁻¹ = v⁻¹ • (1 : Matrix (Fin M) (Fin M) ℝ) := by
    rw [eqNoiseCovMatrix_def]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hv.ne', one_smul, mul_one]
  have hquad : ⟪y - toEuclideanLin H x,
      (eqNoiseCovMatrix M σeSq σepsSq x)⁻¹.toEuclideanLin (y - toEuclideanLin H x)⟫ =
      v⁻¹ * ‖y - toEuclideanLin H x‖ ^ 2 := by
    have hlin : (eqNoiseCovMatrix M σeSq σepsSq x)⁻¹.toEuclideanLin (y - toEuclideanLin H x) =
        v⁻¹ • (y - toEuclideanLin H x) := by
      ext i
      rw [hinv]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hlin, inner_smul_right, real_inner_self_eq_norm_sq]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hterm1_pos : (0 : ℝ) < (2 * Real.pi) ^ (-(M : ℝ) / 2) := Real.rpow_pos_of_pos h2pi_pos _
  have hterm2_pos : (0 : ℝ) < (v ^ M) ^ (-(1 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (pow_pos hv M) _
  have hterm3_pos : (0 : ℝ) < Real.exp (-(v⁻¹ * ‖y - toEuclideanLin H x‖ ^ 2) / 2) :=
    Real.exp_pos _
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [Fintype.card_fin, hdet, hquad, mleNegLogLikelihood_def]
  rw [Real.log_mul (mul_pos hterm1_pos hterm2_pos).ne' hterm3_pos.ne',
    Real.log_mul hterm1_pos.ne' hterm2_pos.ne',
    Real.log_rpow h2pi_pos, Real.log_rpow (pow_pos hv M), Real.log_pow, Real.log_exp]
  have hdiv : ‖y - toEuclideanLin H x‖ ^ 2 / (2 * v) = v⁻¹ * ‖y - toEuclideanLin H x‖ ^ 2 / 2 := by
    field_simp [hv.ne']
  rw [hdiv]
  ring

/-- Under `0 ≤ σeSq` and `0 < σepsSq`, global minimization of `mleNegLogLikelihood` (`IsMLE`)
is equivalent to global maximization of the multivariate Gaussian likelihood density
`TauCeti.Probability.multivariateGaussianPDFReal`. -/
theorem isMLE_iff_isMaxOn_multivariateGaussianPDFReal {M N : ℕ}
    (H : Matrix (Fin M) (Fin N) ℝ) (y : EuclideanSpace ℝ (Fin M))
    {σeSq σepsSq : ℝ} (hσe : 0 ≤ σeSq) (hσeps : 0 < σepsSq)
    (xHat : EuclideanSpace ℝ (Fin N)) :
    IsMLE H y σeSq σepsSq xHat ↔
      IsMaxOn
        (fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal
          (toEuclideanLin H x) (eqNoiseCovMatrix M σeSq σepsSq x) y)
        Set.univ xHat := by
  have hpos : ∀ x : EuclideanSpace ℝ (Fin N),
      0 < TauCeti.Probability.multivariateGaussianPDFReal
        (toEuclideanLin H x) (eqNoiseCovMatrix M σeSq σepsSq x) y :=
    fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal_pos
      (posDef_eqNoiseCovMatrix M hσe hσeps x).det_pos (toEuclideanLin H x) y
  rw [isMLE_iff, isMaxOn_iff]
  constructor
  · intro h x _
    rw [← Real.log_le_log_iff (hpos x) (hpos xHat), ← neg_le_neg_iff,
      neg_log_multivariateGaussianPDFReal_measurementLaw H y hσe hσeps xHat,
      neg_log_multivariateGaussianPDFReal_measurementLaw H y hσe hσeps x]
    exact (add_le_add_iff_right _).mpr (h x)
  · intro h x
    have hle := h x (Set.mem_univ x)
    rw [← Real.log_le_log_iff (hpos x) (hpos xHat), ← neg_le_neg_iff,
      neg_log_multivariateGaussianPDFReal_measurementLaw H y hσe hσeps xHat,
      neg_log_multivariateGaussianPDFReal_measurementLaw H y hσe hσeps x,
      add_le_add_iff_right] at hle
    exact hle

end GaussianModel

/-- Left-multiplying `rotVec Q v = Qᵀ v` by `Q` recovers `v` when `Q` is orthogonal. -/
@[simp]
theorem unrotVec_rotVec {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin K) ℝ) (v : EuclideanSpace ℝ (Fin K)) :
    unrotVec Q (rotVec Q v) = v := by
  ext i
  have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin K) ℝ).mp hQ
  rw [unrotVec_apply, rotVec_def, Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]

/-- Applying `rotVec Q` to `unrotVec Q vTilde` recovers `vTilde` when `Q` is orthogonal. -/
@[simp]
theorem rotVec_unrotVec {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin K) ℝ) (vTilde : Fin K → ℝ) :
    rotVec Q (unrotVec Q vTilde) = vTilde := by
  ext i
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin K) ℝ).mp hQ
  rw [rotVec_def, unrotVec_def, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec]

/-- Orthogonal coordinate rotation `rotVec Q` preserves the squared Euclidean norm. -/
theorem sum_sq_rotVec {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin K) ℝ) (v : EuclideanSpace ℝ (Fin K)) :
    ∑ i : Fin K, (rotVec Q v i) ^ 2 = ‖v‖ ^ 2 := by
  have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin K) ℝ).mp hQ
  have hdot : (Qᵀ *ᵥ v.ofLp) ⬝ᵥ (Qᵀ *ᵥ v.ofLp) = v.ofLp ⬝ᵥ v.ofLp := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hQQ,
      Matrix.one_mulVec]
  have hnorm : ‖v‖ ^ 2 = ∑ i : Fin K, (v.ofLp i) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  simpa only [rotVec_def, dotProduct, sq] using hdot

/-- Inverse orthogonal rotation `unrotVec Q` preserves the squared Euclidean norm. -/
theorem norm_sq_unrotVec {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin K) ℝ) (vTilde : Fin K → ℝ) :
    ‖unrotVec Q vTilde‖ ^ 2 = ∑ i : Fin K, vTilde i ^ 2 := by
  rw [← sum_sq_rotVec hQ (unrotVec Q vTilde), rotVec_unrotVec hQ]

/-- Splitting a vector `v : Fin K → ℝ` at `R ≤ K` decomposes its squared norm into
`prefixNormSq hRK v + tailNormSq R v`. -/
theorem prefixNormSq_add_tailNormSq {K R : ℕ} (hRK : R ≤ K) (v : Fin K → ℝ) :
    prefixNormSq hRK v + tailNormSq R v = ∑ i : Fin K, v i ^ 2 := by
  rw [prefixNormSq_def, tailNormSq_def]
  have hpref : (∑ j : Fin R, v (Fin.castLE hRK j) ^ 2) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) < R), v i ^ 2 := by
    refine Finset.sum_bij (fun j _ ↦ Fin.castLE hRK j)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun j₁ _ j₂ _ h ↦ (Fin.castLE_injective hRK) h)
      (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have htail : Finset.univ.filter (fun i : Fin K ↦ R ≤ (i : ℕ)) =
      Finset.univ.filter (fun i : Fin K ↦ ¬ (i : ℕ) < R) := by
    ext i
    simp
  rw [hpref, htail, Finset.sum_filter_add_sum_filter_not]

/-- Economy SVD residual norm identity: `tailNormSq R v = (∑ i, v i ^ 2) - prefixNormSq hRK v`. -/
theorem tailNormSq_eq_sub_prefixNormSq {K R : ℕ} (hRK : R ≤ K) (v : Fin K → ℝ) :
    tailNormSq R v = (∑ i : Fin K, v i ^ 2) - prefixNormSq hRK v := by
  linarith [prefixNormSq_add_tailNormSq hRK v]

/-- The matrix rank of an `M × N` real matrix is at most `min M N`. -/
theorem rank_le_min {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) :
    H.rank ≤ min M N :=
  le_min (by simpa only [Fintype.card_fin] using H.rank_le_card_height)
    (by simpa only [Fintype.card_fin] using H.rank_le_card_width)

/-- In any full SVD of `H`, every singular value at index `k ≥ H.rank` vanishes. -/
theorem fullSVD_s_eq_zero_of_rank_le {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {D : Matrix.FullSVD M N} (hD : D.IsFullSVD H) (k : Fin (min M N)) (hk : H.rank ≤ (k : ℕ)) :
    D.s k = 0 := by
  have hnotpos : ¬ 0 < D.s k := by
    have hiff := hD.toOrderedThinSVD.singularValues_pos_iff_lt_rank k
    rw [Matrix.FullSVD.toThin_s] at hiff
    rw [hiff]
    omega
  linarith [hD.2.2.1 k]

/-- Under a full SVD `H = U Σ Vᵀ` whose singular values vanish from index `R` onward, the negative
log-likelihood `mleNegLogLikelihood H y σeSq σepsSq x` equals `rotatedMleObj` evaluated at
`ỹ = Uᵀ y` and `x̃ = Vᵀ x`. -/
theorem mleNegLogLikelihood_eq_rotatedMleObj {M N R : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {D : Matrix.FullSVD M N} (hD : D.IsFullSVD H) (hRM : R ≤ M) (hRN : R ≤ N)
    (hs_zero : ∀ k : Fin (min M N), R ≤ (k : ℕ) → D.s k = 0)
    (y : EuclideanSpace ℝ (Fin M)) (σeSq σepsSq : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    mleNegLogLikelihood H y σeSq σepsSq x =
      rotatedMleObj hRM hRN
        (fun j : Fin R ↦ D.s ⟨j.1, Nat.lt_min.2 ⟨lt_of_lt_of_le j.2 hRM, lt_of_lt_of_le j.2 hRN⟩⟩)
        (rotVec D.U y) σeSq σepsSq (rotVec D.V x) := by
  let lam : Fin R → ℝ :=
    fun j ↦ D.s ⟨j.1, Nat.lt_min.2 ⟨lt_of_lt_of_le j.2 hRM, lt_of_lt_of_le j.2 hRN⟩⟩
  rw [mleNegLogLikelihood_def, rotatedMleObj_def]
  have hvar : eqNoiseVar σeSq σepsSq x = σeSq * (∑ i : Fin N, (rotVec D.V x i) ^ 2) + σepsSq := by
    rw [eqNoiseVar_def, sum_sq_rotVec hD.2.1 x]
  have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin M) ℝ).mp hD.1
  have hrot_res : rotVec D.U (y - toEuclideanLin H x) =
      rotVec D.U y - D.sigmaMatrix *ᵥ rotVec D.V x := by
    rw [rotVec_def, WithLp.ofLp_sub, Matrix.mulVec_sub, ofLp_toEuclideanLin,
      hD.2.2.2.2, Matrix.FullSVD.eval_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec _ D.Uᵀ D.U, hUtU, Matrix.one_mulVec, rotVec_def, rotVec_def]
  have hsigma : ∀ i : Fin M, (D.sigmaMatrix *ᵥ rotVec D.V x) i =
      if hi : (i : ℕ) < R then
        lam ⟨i.1, hi⟩ * rotVec D.V x (Fin.castLE hRN ⟨i.1, hi⟩)
      else 0 := by
    intro i
    rw [Matrix.mulVec, dotProduct]
    split_ifs with hi
    · rw [Finset.sum_eq_single (Fin.castLE hRN ⟨i.1, hi⟩)]
      · simp [Matrix.FullSVD.sigmaMatrix_apply, lam]
      · intro b _ hb
        have hne : i.1 ≠ b.1 := fun h ↦ hb (Fin.ext h.symm)
        simp [Matrix.FullSVD.sigmaMatrix_apply, hne]
      · intro hb; exact absurd (Finset.mem_univ _) hb
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases h : i.1 = b.1
      · have hge : R ≤ i.1 := not_lt.mp hi
        rw [Matrix.FullSVD.sigmaMatrix_apply, dite_eq_left h,
          hs_zero ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ b.2⟩⟩ hge, zero_mul]
      · simp [Matrix.FullSVD.sigmaMatrix_apply, h]
  have hres_sq : ‖y - toEuclideanLin H x‖ ^ 2 =
      (∑ j : Fin R,
          (rotVec D.U y (Fin.castLE hRM j) - lam j * rotVec D.V x (Fin.castLE hRN j)) ^ 2) +
        tailNormSq R (rotVec D.U y) := by
    rw [← sum_sq_rotVec hD.1 (y - toEuclideanLin H x),
      ← prefixNormSq_add_tailNormSq hRM (rotVec D.U (y - toEuclideanLin H x))]
    congr 1
    · rw [prefixNormSq_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hrot_res, Pi.sub_apply, hsigma (Fin.castLE hRM j)]
      simp [j.2]
    · rw [tailNormSq_def, tailNormSq_def]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hnotlt : ¬ (i : ℕ) < R := not_lt.mpr (Finset.mem_filter.mp hi).2
      rw [hrot_res, Pi.sub_apply, hsigma i]
      simp [hnotlt]
  rw [hvar, hres_sq]

/-- Equivalence between global maximum likelihood optimality (`IsMLE`) of `unrotVec D.V xTilde`
and global minimization of `rotatedMleObj` at `xTilde`. -/
theorem isMLE_iff_isMinOn_rotatedMleObj {M N R : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {D : Matrix.FullSVD M N} (hD : D.IsFullSVD H) (hRM : R ≤ M) (hRN : R ≤ N)
    (hs_zero : ∀ k : Fin (min M N), R ≤ (k : ℕ) → D.s k = 0)
    (y : EuclideanSpace ℝ (Fin M)) (σeSq σepsSq : ℝ) (xTilde : Fin N → ℝ) :
    IsMLE H y σeSq σepsSq (unrotVec D.V xTilde) ↔
      IsMinOn
        (rotatedMleObj hRM hRN
          (fun j : Fin R ↦
            D.s ⟨j.1, Nat.lt_min.2 ⟨lt_of_lt_of_le j.2 hRM, lt_of_lt_of_le j.2 hRN⟩⟩)
          (rotVec D.U y) σeSq σepsSq)
        Set.univ xTilde := by
  rw [isMLE_iff, isMinOn_iff]
  constructor
  · intro h x' _
    have h1 := h (unrotVec D.V x')
    rwa [mleNegLogLikelihood_eq_rotatedMleObj hD hRM hRN hs_zero,
      mleNegLogLikelihood_eq_rotatedMleObj hD hRM hRN hs_zero,
      rotVec_unrotVec hD.2.1, rotVec_unrotVec hD.2.1] at h1
  · intro h x
    have h1 := h (rotVec D.V x) (Set.mem_univ _)
    rwa [mleNegLogLikelihood_eq_rotatedMleObj hD hRM hRN hs_zero,
      mleNegLogLikelihood_eq_rotatedMleObj hD hRM hRN hs_zero,
      rotVec_unrotVec hD.2.1]

/-- Equivalence between `IsMLE H y σeSq σepsSq x` and global minimization of `rotatedMleObj` at
`rotVec D.V x`. -/
theorem isMLE_iff_isMinOn_rotatedMleObj_rotVec {M N R : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {D : Matrix.FullSVD M N} (hD : D.IsFullSVD H) (hRM : R ≤ M) (hRN : R ≤ N)
    (hs_zero : ∀ k : Fin (min M N), R ≤ (k : ℕ) → D.s k = 0)
    (y : EuclideanSpace ℝ (Fin M)) (σeSq σepsSq : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    IsMLE H y σeSq σepsSq x ↔
      IsMinOn
        (rotatedMleObj hRM hRN
          (fun j : Fin R ↦
            D.s ⟨j.1, Nat.lt_min.2 ⟨lt_of_lt_of_le j.2 hRM, lt_of_lt_of_le j.2 hRN⟩⟩)
          (rotVec D.U y) σeSq σepsSq)
        Set.univ (rotVec D.V x) := by
  simpa only [unrotVec_rotVec hD.2.1] using
    isMLE_iff_isMinOn_rotatedMleObj hD hRM hRN hs_zero y σeSq σepsSq (rotVec D.V x)

/-! ### 2. Reparameterization Chain (`x̃ ↔ (u, t) ↔ (o, t) ↔ (w, z)`, `§3`, Eqs. 9–17) -/

/-- Forward `(x̃) ↦ (u, t)` feasibility: for `0 ≤ σeSq` and `0 < σepsSq`, setting
`u_i = x̃_i / √(σ_e^2 ∑ x̃_k^2 + σ_ε^2)` and `t = 1 / √(σ_e^2 ∑ x̃_k^2 + σ_ε^2)` satisfies
`IsSlackFeasible`. -/
theorem isSlackFeasible_div_sqrt {N : ℕ} {σeSq σepsSq : ℝ}
    (hσe : 0 ≤ σeSq) (hσeps : 0 < σepsSq) (xTilde : Fin N → ℝ) :
    let var := σeSq * (∑ i : Fin N, xTilde i ^ 2) + σepsSq
    IsSlackFeasible σeSq σepsSq (fun i ↦ xTilde i / Real.sqrt var) (1 / Real.sqrt var) := by
  intro var
  have hvar : 0 < var := add_pos_of_nonneg_of_pos
    (mul_nonneg hσe (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hσeps
  have hsqrt : 0 < Real.sqrt var := Real.sqrt_pos.mpr hvar
  rw [isSlackFeasible_iff]
  refine ⟨by positivity, ?_⟩
  have hsq : Real.sqrt var ^ 2 = var := Real.sq_sqrt hvar.le
  calc
    (∑ i : Fin N, σeSq * (xTilde i / Real.sqrt var) ^ 2) + σepsSq * (1 / Real.sqrt var) ^ 2
        = (σeSq * (∑ i : Fin N, xTilde i ^ 2) + σepsSq) / Real.sqrt var ^ 2 := by
          simp_rw [div_pow, one_pow, ← mul_div_assoc, ← Finset.sum_div, ← Finset.mul_sum]
          ring
    _ = var / var := by rw [hsq]
    _ = 1 := div_self hvar.ne'

/-- Forward `(x̃) ↦ (u, t)` objective identity: `slackObjH` evaluated at
`(x̃ / √var, 1 / √var)` equals `rotatedMleObj` at `x̃`. -/
theorem slackObjH_div_sqrt_eq_rotatedMleObj {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) {σeSq σepsSq : ℝ}
    (hσe : 0 ≤ σeSq) (hσeps : 0 < σepsSq) (xTilde : Fin N → ℝ) :
    let var := σeSq * (∑ i : Fin N, xTilde i ^ 2) + σepsSq
    slackObjH hRM hRN lam yTilde (fun i ↦ xTilde i / Real.sqrt var) (1 / Real.sqrt var) =
      rotatedMleObj hRM hRN lam yTilde σeSq σepsSq xTilde := by
  intro var
  have hvar : 0 < var := add_pos_of_nonneg_of_pos
    (mul_nonneg hσe (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hσeps
  have hsq : Real.sqrt var ^ 2 = var := Real.sq_sqrt hvar.le
  have hlog : Real.log (1 / Real.sqrt var) = -(1 / 2 : ℝ) * Real.log var := by
    rw [one_div, Real.log_inv, Real.log_sqrt hvar.le]
    ring
  rw [slackObjH_def, rotatedMleObj_def]
  change (1 / 2 : ℝ) *
      (∑ j : Fin R,
        (yTilde (Fin.castLE hRM j) * (1 / Real.sqrt var) -
          lam j * (xTilde (Fin.castLE hRN j) / Real.sqrt var)) ^ 2) +
    (1 / 2 : ℝ) * tailNormSq R yTilde * (1 / Real.sqrt var) ^ 2 -
    (M : ℝ) * Real.log (1 / Real.sqrt var) =
    ((∑ j : Fin R, (yTilde (Fin.castLE hRM j) - lam j * xTilde (Fin.castLE hRN j)) ^ 2) +
        tailNormSq R yTilde) / (2 * var) + ((M : ℝ) / 2) * Real.log var
  have hsum : (∑ j : Fin R,
      (yTilde (Fin.castLE hRM j) * (1 / Real.sqrt var) -
        lam j * (xTilde (Fin.castLE hRN j) / Real.sqrt var)) ^ 2) =
      (∑ j : Fin R, (yTilde (Fin.castLE hRM j) - lam j * xTilde (Fin.castLE hRN j)) ^ 2) / var := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : yTilde (Fin.castLE hRM j) * (1 / Real.sqrt var) -
        lam j * (xTilde (Fin.castLE hRN j) / Real.sqrt var) =
        (yTilde (Fin.castLE hRM j) - lam j * xTilde (Fin.castLE hRN j)) / Real.sqrt var := by ring
    rw [h1, div_pow, hsq]
  rw [hsum, hlog, div_pow, one_pow, hsq]
  field_simp [hvar.ne']
  ring

/-- Inverse `(u, t) ↦ (x̃)` variance identity: for any slack-feasible `(u, t)`, setting
`x̃_i = u_i / t` gives `σ_e^2 ∑ x̃_i^2 + σ_ε^2 = 1 / t^2` and
`t = 1 / √(σ_e^2 ∑ x̃_i^2 + σ_ε^2)`. -/
theorem eqNoiseVar_div_of_isSlackFeasible {N : ℕ} {σeSq σepsSq : ℝ} {u : Fin N → ℝ} {t : ℝ}
    (hu : IsSlackFeasible σeSq σepsSq u t) :
    σeSq * (∑ i : Fin N, (u i / t) ^ 2) + σepsSq = 1 / t ^ 2 ∧
      t = 1 / Real.sqrt (σeSq * (∑ i : Fin N, (u i / t) ^ 2) + σepsSq) := by
  rw [isSlackFeasible_iff] at hu
  rcases hu with ⟨ht, hcons⟩
  have hvar : σeSq * (∑ i : Fin N, (u i / t) ^ 2) + σepsSq = 1 / t ^ 2 := by
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
    calc
      σeSq * (∑ i : Fin N, (u i / t) ^ 2) + σepsSq
          = ((∑ i : Fin N, σeSq * u i ^ 2) + σepsSq * t ^ 2) / t ^ 2 := by
            simp_rw [div_pow]
            rw [← Finset.sum_div, ← mul_div_assoc, ← Finset.mul_sum, add_div,
              mul_div_cancel_right₀ _ ht2]
      _ = 1 / t ^ 2 := by rw [hcons]
  refine ⟨hvar, ?_⟩
  rw [hvar, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq ht.le, one_div_one_div]

/-- Inverse `(u, t) ↦ (x̃)` objective identity: for any slack-feasible `(u, t)`,
`rotatedMleObj` at `x̃_i = u_i / t` equals `slackObjH` at `(u, t)`. -/
theorem rotatedMleObj_div_eq_slackObjH {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) {σeSq σepsSq : ℝ} {u : Fin N → ℝ} {t : ℝ}
    (hu : IsSlackFeasible σeSq σepsSq u t) :
    rotatedMleObj hRM hRN lam yTilde σeSq σepsSq (fun i ↦ u i / t) =
      slackObjH hRM hRN lam yTilde u t := by
  have ht : 0 < t := ((isSlackFeasible_iff σeSq σepsSq u t).mp hu).1
  have hvar := (eqNoiseVar_div_of_isSlackFeasible hu).1
  have hlog : Real.log (1 / t ^ 2) = -2 * Real.log t := by
    rw [one_div, Real.log_inv, Real.log_pow]
    ring
  rw [rotatedMleObj_def, slackObjH_def, hvar, hlog]
  have hsum : (∑ j : Fin R, (yTilde (Fin.castLE hRM j) - lam j * (u (Fin.castLE hRN j) / t)) ^ 2) =
      (∑ j : Fin R, (yTilde (Fin.castLE hRM j) * t - lam j * u (Fin.castLE hRN j)) ^ 2) /
        t ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have ht_ne : t ≠ 0 := ht.ne'
    field_simp [ht_ne]
  rw [hsum]
  set S := ∑ j : Fin R, (yTilde (Fin.castLE hRM j) * t - lam j * u (Fin.castLE hRN j)) ^ 2
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
  field_simp [ht2]
  ring

/-- Global minimization equivalence between `rotatedMleObj` on `Set.univ` and `slackObjH` on the
feasible set `{p | IsSlackFeasible σeSq σepsSq p.1 p.2}`. -/
theorem isMinOn_rotatedMleObj_iff_slackObjH {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) {σeSq σepsSq : ℝ}
    (hσe : 0 ≤ σeSq) (hσeps : 0 < σepsSq) (xTilde : Fin N → ℝ) :
    let var := σeSq * (∑ i : Fin N, xTilde i ^ 2) + σepsSq
    IsMinOn (rotatedMleObj hRM hRN lam yTilde σeSq σepsSq) Set.univ xTilde ↔
      IsMinOn (fun p : (Fin N → ℝ) × ℝ ↦ slackObjH hRM hRN lam yTilde p.1 p.2)
        {p | IsSlackFeasible σeSq σepsSq p.1 p.2}
        (fun i ↦ xTilde i / Real.sqrt var, 1 / Real.sqrt var) := by
  intro var
  rw [isMinOn_iff, isMinOn_iff]
  constructor
  · rintro h ⟨u, t⟩ hut
    rw [slackObjH_div_sqrt_eq_rotatedMleObj hRM hRN lam yTilde hσe hσeps xTilde,
      ← rotatedMleObj_div_eq_slackObjH hRM hRN lam yTilde hut]
    exact h (fun i ↦ u i / t) (Set.mem_univ _)
  · intro h x' _
    have hfeas := isSlackFeasible_div_sqrt hσe hσeps x'
    have hle := h (_, _) hfeas
    rwa [slackObjH_div_sqrt_eq_rotatedMleObj hRM hRN lam yTilde hσe hσeps xTilde,
      slackObjH_div_sqrt_eq_rotatedMleObj hRM hRN lam yTilde hσe hσeps x'] at hle

/-- Symmetry of the `(u, t)` slack constraint under sign negation `u ↦ -u`. -/
theorem isSlackFeasible_neg_iff {N : ℕ} (σeSq σepsSq : ℝ) (u : Fin N → ℝ) (t : ℝ) :
    IsSlackFeasible σeSq σepsSq (-u) t ↔ IsSlackFeasible σeSq σepsSq u t := by
  simp [isSlackFeasible_iff]

/-- Taking componentwise absolute values maps a slack-feasible pair `(u, t)` to a feasible pair
`(|u|, t)` of the nonnegative sign-aligned problem. -/
theorem isSymSlackFeasible_abs {N : ℕ} {σeSq σepsSq : ℝ} {u : Fin N → ℝ} {t : ℝ}
    (hu : IsSlackFeasible σeSq σepsSq u t) :
    IsSymSlackFeasible σeSq σepsSq (fun i ↦ |u i|) t := by
  rw [isSlackFeasible_iff] at hu
  rcases hu with ⟨ht, hcons⟩
  rw [isSymSlackFeasible_iff]
  refine ⟨fun i ↦ abs_nonneg _, ht, ?_⟩
  simpa only [sq_abs] using hcons

private lemma mul_realSign (r : ℝ) : r * realSign r = |r| := by
  calc
    r * realSign r = (|r| * realSign r) * realSign r := by rw [abs_mul_realSign]
    _ = |r| * realSign r ^ 2 := by ring
    _ = |r| := by rw [realSign_sq, mul_one]

/-- Sign-alignment inequality: for `0 < t` and `∀ j, 0 ≤ lam j`, replacing `u` by `|u|` and
aligning signs lowers `slackObjH` to `symObjG`, with equality when
`u_j = |u_j| * realSign(ỹ_j)` for all `j : Fin R`. -/
theorem symObjG_abs_le_slackObjH {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    {lam : Fin R → ℝ} (hlam : ∀ j : Fin R, 0 ≤ lam j) (yTilde : Fin M → ℝ)
    (u : Fin N → ℝ) {t : ℝ} (ht : 0 < t) :
    symObjG hRM hRN lam yTilde (fun i ↦ |u i|) t ≤ slackObjH hRM hRN lam yTilde u t ∧
      ((∀ j : Fin R,
          u (Fin.castLE hRN j) = |u (Fin.castLE hRN j)| * realSign (yTilde (Fin.castLE hRM j))) →
        symObjG hRM hRN lam yTilde (fun i ↦ |u i|) t = slackObjH hRM hRN lam yTilde u t) := by
  rw [symObjG_def, slackObjH_def, Finset.mul_sum]
  constructor
  · gcongr with j _
    rw [sq_abs]
    have habs : yTilde (Fin.castLE hRM j) * u (Fin.castLE hRN j) ≤
        |yTilde (Fin.castLE hRM j)| * |u (Fin.castLE hRN j)| := by
      rw [← abs_mul]
      exact le_abs_self _
    have hmul : t * lam j * (yTilde (Fin.castLE hRM j) * u (Fin.castLE hRN j)) ≤
        t * lam j * (|yTilde (Fin.castLE hRM j)| * |u (Fin.castLE hRN j)|) :=
      mul_le_mul_of_nonneg_left habs (mul_nonneg ht.le (hlam j))
    linarith
  · intro halign
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := halign j
    have hprod : yTilde (Fin.castLE hRM j) * u (Fin.castLE hRN j) =
        |yTilde (Fin.castLE hRM j)| * |u (Fin.castLE hRN j)| := by
      conv_lhs => rw [hj]
      calc
        yTilde (Fin.castLE hRM j) * (|u (Fin.castLE hRN j)| * realSign (yTilde (Fin.castLE hRM j)))
            = (yTilde (Fin.castLE hRM j) * realSign (yTilde (Fin.castLE hRM j))) *
                |u (Fin.castLE hRN j)| := by ring
        _ = |yTilde (Fin.castLE hRM j)| * |u (Fin.castLE hRN j)| := by rw [mul_realSign]
    rw [sq_abs]
    calc
      (1 / 2 : ℝ) * (yTilde (Fin.castLE hRM j) ^ 2 * t ^ 2 + lam j ^ 2 * u (Fin.castLE hRN j) ^ 2 -
          2 * t * |yTilde (Fin.castLE hRM j)| * lam j * |u (Fin.castLE hRN j)|)
          = (1 / 2 : ℝ) * (yTilde (Fin.castLE hRM j) ^ 2 * t ^ 2 +
              lam j ^ 2 * u (Fin.castLE hRN j) ^ 2 -
              2 * t * lam j * (|yTilde (Fin.castLE hRM j)| * |u (Fin.castLE hRN j)|)) := by ring
      _ = (1 / 2 : ℝ) * (yTilde (Fin.castLE hRM j) ^ 2 * t ^ 2 +
            lam j ^ 2 * u (Fin.castLE hRN j) ^ 2 -
            2 * t * lam j * (yTilde (Fin.castLE hRM j) * u (Fin.castLE hRN j))) := by rw [hprod]
      _ = (1 / 2 : ℝ) * (yTilde (Fin.castLE hRM j) * t - lam j * u (Fin.castLE hRN j)) ^ 2 := by
            ring

/-- Converse sign-aligned `(o, t) ↦ (u, t)` lift: for any feasible `(o, t)` and unit tail signs
`sgn_i^2 = 1` (`i ≥ R`), setting `u_j = o_j * realSign(ỹ_j)` (`j < R`) and `u_i = sgn_i * o_i`
(`i ≥ R`) satisfies `IsSlackFeasible` and achieves `slackObjH ... u t = symObjG ... o t`. -/
theorem slackObjH_signAligned_eq_symObjG {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) {σeSq σepsSq : ℝ}
    {o sgn : Fin N → ℝ} {t : ℝ}
    (ho : IsSymSlackFeasible σeSq σepsSq o t)
    (hsgn : ∀ i : Fin N, R ≤ (i : ℕ) → sgn i ^ 2 = 1) :
    let u : Fin N → ℝ := fun i ↦
      if hi : (i : ℕ) < R then o i * realSign (yTilde (Fin.castLE hRM ⟨i.1, hi⟩))
      else sgn i * o i
    IsSlackFeasible σeSq σepsSq u t ∧
      slackObjH hRM hRN lam yTilde u t = symObjG hRM hRN lam yTilde o t := by
  intro u
  rw [isSymSlackFeasible_iff] at ho
  rcases ho with ⟨_, ht, hcons⟩
  have hu_sq : ∀ i : Fin N, u i ^ 2 = o i ^ 2 := by
    intro i
    dsimp only [u]
    split_ifs with hi
    · rw [mul_pow, realSign_sq, mul_one]
    · rw [mul_pow, hsgn i (not_lt.mp hi), one_mul]
  refine ⟨(isSlackFeasible_iff _ _ _ _).mpr ⟨ht, by simpa only [hu_sq] using hcons⟩, ?_⟩
  rw [slackObjH_def, symObjG_def, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have huj : u (Fin.castLE hRN j) =
      o (Fin.castLE hRN j) * realSign (yTilde (Fin.castLE hRM j)) := by
    dsimp only [u]
    simp [j.2]
  rw [huj]
  have hprod : yTilde (Fin.castLE hRM j) * realSign (yTilde (Fin.castLE hRM j)) =
      |yTilde (Fin.castLE hRM j)| := mul_realSign _
  calc
    (1 / 2 : ℝ) *
        (yTilde (Fin.castLE hRM j) * t -
          lam j * (o (Fin.castLE hRN j) * realSign (yTilde (Fin.castLE hRM j)))) ^ 2
        = (1 / 2 : ℝ) * (yTilde (Fin.castLE hRM j) ^ 2 * t ^ 2 +
            lam j ^ 2 * o (Fin.castLE hRN j) ^ 2 * realSign (yTilde (Fin.castLE hRM j)) ^ 2 -
            2 * t * (yTilde (Fin.castLE hRM j) * realSign (yTilde (Fin.castLE hRM j))) *
              lam j * o (Fin.castLE hRN j)) := by ring
    _ = (1 / 2 : ℝ) * (yTilde (Fin.castLE hRM j) ^ 2 * t ^ 2 +
          lam j ^ 2 * o (Fin.castLE hRN j) ^ 2 -
          2 * t * |yTilde (Fin.castLE hRM j)| * lam j * o (Fin.castLE hRN j)) := by
        rw [realSign_sq, mul_one, hprod]

/-- Forward `(o, t) ↦ (w, z)` squaring feasibility: setting `w_i = o_i^2` and `z = t^2` maps
`IsSymSlackFeasible` to `IsLiftedFeasible`. -/
theorem isLiftedFeasible_sq {N : ℕ} {σeSq σepsSq : ℝ} {o : Fin N → ℝ} {t : ℝ}
    (ho : IsSymSlackFeasible σeSq σepsSq o t) :
    IsLiftedFeasible σeSq σepsSq (fun i ↦ o i ^ 2) (t ^ 2) := by
  rw [isSymSlackFeasible_iff] at ho
  rcases ho with ⟨_, ht, hcons⟩
  exact (isLiftedFeasible_iff _ _ _ _).mpr ⟨pow_pos ht 2, fun i ↦ sq_nonneg _, hcons⟩

/-- Forward `(o, t) ↦ (w, z)` objective identity: `liftedObj` at `(o^2, t^2)` equals `symObjG` at
`(o, t)` for any feasible `(o, t)`. -/
theorem liftedObj_sq_eq_symObjG {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) {σeSq σepsSq : ℝ} {o : Fin N → ℝ} {t : ℝ}
    (ho : IsSymSlackFeasible σeSq σepsSq o t) :
    liftedObj hRM hRN lam yTilde (fun i ↦ o i ^ 2) (t ^ 2) =
      symObjG hRM hRN lam yTilde o t := by
  rw [isSymSlackFeasible_iff] at ho
  rcases ho with ⟨ho_nonneg, ht, _⟩
  rw [liftedObj_def, symObjG_def, Real.log_pow]
  have hsum : (∑ j : Fin R,
      (1 / 2 : ℝ) * (yTilde (Fin.castLE hRM j) ^ 2 * t ^ 2 + lam j ^ 2 * o (Fin.castLE hRN j) ^ 2 -
        2 * |yTilde (Fin.castLE hRM j)| * lam j * Real.sqrt (o (Fin.castLE hRN j) ^ 2 * t ^ 2))) =
      ∑ j : Fin R,
        (1 / 2 : ℝ) * (yTilde (Fin.castLE hRM j) ^ 2 * t ^ 2 +
          lam j ^ 2 * o (Fin.castLE hRN j) ^ 2 -
          2 * t * |yTilde (Fin.castLE hRM j)| * lam j * o (Fin.castLE hRN j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : o (Fin.castLE hRN j) ^ 2 * t ^ 2 = (o (Fin.castLE hRN j) * t) ^ 2 := by ring
    rw [hmul, Real.sqrt_sq (mul_nonneg (ho_nonneg _) ht.le)]
    ring
  rw [hsum]
  push_cast
  ring

/-- Inverse `(w, z) ↦ (o, t)` square-root feasibility: setting `o_i = √w_i` and `t = √z` maps
`IsLiftedFeasible` to `IsSymSlackFeasible`. -/
theorem isSymSlackFeasible_sqrt {N : ℕ} {σeSq σepsSq : ℝ} {w : Fin N → ℝ} {z : ℝ}
    (hw : IsLiftedFeasible σeSq σepsSq w z) :
    IsSymSlackFeasible σeSq σepsSq (fun i ↦ Real.sqrt (w i)) (Real.sqrt z) := by
  rw [isLiftedFeasible_iff] at hw
  rcases hw with ⟨hz, hw_nonneg, hcons⟩
  rw [isSymSlackFeasible_iff]
  refine ⟨fun i ↦ Real.sqrt_nonneg _, Real.sqrt_pos.mpr hz, ?_⟩
  have hsq_w : ∀ i : Fin N, Real.sqrt (w i) ^ 2 = w i := fun i ↦ Real.sq_sqrt (hw_nonneg i)
  simpa only [hsq_w, Real.sq_sqrt hz.le] using hcons

/-- Inverse `(w, z) ↦ (o, t)` objective identity: `symObjG` at `(√w, √z)` equals `liftedObj` at
`(w, z)` for any lifted-feasible `(w, z)`. -/
theorem symObjG_sqrt_eq_liftedObj {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) {σeSq σepsSq : ℝ} {w : Fin N → ℝ} {z : ℝ}
    (hw : IsLiftedFeasible σeSq σepsSq w z) :
    symObjG hRM hRN lam yTilde (fun i ↦ Real.sqrt (w i)) (Real.sqrt z) =
      liftedObj hRM hRN lam yTilde w z := by
  have hsqrt := isSymSlackFeasible_sqrt hw
  have hw' := (isLiftedFeasible_iff σeSq σepsSq w z).mp hw
  rcases hw' with ⟨hz, hw_nonneg, _⟩
  rw [← liftedObj_sq_eq_symObjG hRM hRN lam yTilde hsqrt]
  have hw_eq : (fun i : Fin N ↦ Real.sqrt (w i) ^ 2) = w :=
    funext fun i ↦ Real.sq_sqrt (hw_nonneg i)
  rw [hw_eq, Real.sq_sqrt hz.le]

/-- Direct primal-recovery objective identity: for any lifted-feasible `(w, z)` and unit tail signs
`sgn_i^2 = 1` (`i ≥ R`), `rotatedMleObj` evaluated at `recoverRotXFromLifted hRM yTilde sgn w z`
equals `liftedObj` at `(w, z)`. -/
theorem rotatedMleObj_recoverRotXFromLifted {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) {σeSq σepsSq : ℝ}
    {sgn w : Fin N → ℝ} {z : ℝ}
    (hw : IsLiftedFeasible σeSq σepsSq w z)
    (hsgn : ∀ i : Fin N, R ≤ (i : ℕ) → sgn i ^ 2 = 1) :
    rotatedMleObj hRM hRN lam yTilde σeSq σepsSq (recoverRotXFromLifted hRM yTilde sgn w z) =
      liftedObj hRM hRN lam yTilde w z := by
  have ho : IsSymSlackFeasible σeSq σepsSq (fun i ↦ Real.sqrt (w i)) (Real.sqrt z) :=
    isSymSlackFeasible_sqrt hw
  obtain ⟨hu, hobj_u⟩ := slackObjH_signAligned_eq_symObjG hRM hRN lam yTilde ho hsgn
  have hrec : recoverRotXFromLifted hRM yTilde sgn w z =
      fun i : Fin N ↦ (if hi : (i : ℕ) < R then
          Real.sqrt (w i) * realSign (yTilde (Fin.castLE hRM ⟨i.1, hi⟩))
        else sgn i * Real.sqrt (w i)) / Real.sqrt z := by
    have hw_nonneg := ((isLiftedFeasible_iff σeSq σepsSq w z).mp hw).2.1
    ext i
    rw [recoverRotXFromLifted_def, Real.sqrt_div (hw_nonneg i)]
    split_ifs <;> ring
  rw [hrec, rotatedMleObj_div_eq_slackObjH hRM hRN lam yTilde hu, hobj_u,
    symObjG_sqrt_eq_liftedObj hRM hRN lam yTilde hw]

/-- Forward `(x̃) ↦ (w, z)` dominance: for `0 ≤ σeSq`, `0 < σepsSq`, and `∀ j, 0 ≤ lam j`, every
`xTilde : Fin N → ℝ` maps to a lifted-feasible pair `(x̃^2 / var, 1 / var)` whose `liftedObj` value
is at most `rotatedMleObj ... xTilde`. -/
theorem liftedObj_div_le_rotatedMleObj {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    {lam : Fin R → ℝ} (hlam : ∀ j : Fin R, 0 ≤ lam j) (yTilde : Fin M → ℝ)
    {σeSq σepsSq : ℝ} (hσe : 0 ≤ σeSq) (hσeps : 0 < σepsSq) (xTilde : Fin N → ℝ) :
    let var := σeSq * (∑ i : Fin N, xTilde i ^ 2) + σepsSq
    IsLiftedFeasible σeSq σepsSq (fun i ↦ xTilde i ^ 2 / var) (1 / var) ∧
      liftedObj hRM hRN lam yTilde (fun i ↦ xTilde i ^ 2 / var) (1 / var) ≤
        rotatedMleObj hRM hRN lam yTilde σeSq σepsSq xTilde := by
  intro var
  have hvar : 0 < var := add_pos_of_nonneg_of_pos
    (mul_nonneg hσe (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hσeps
  have hu := isSlackFeasible_div_sqrt hσe hσeps xTilde
  have ho := isSymSlackFeasible_abs hu
  have hw := isLiftedFeasible_sq ho
  have hw_eq : (fun i : Fin N ↦ |xTilde i / Real.sqrt var| ^ 2) = fun i ↦ xTilde i ^ 2 / var := by
    ext i
    rw [sq_abs, div_pow, Real.sq_sqrt hvar.le]
  have hz_eq : (1 / Real.sqrt var) ^ 2 = 1 / var := by
    rw [div_pow, one_pow, Real.sq_sqrt hvar.le]
  have hw' : IsLiftedFeasible σeSq σepsSq (fun i ↦ xTilde i ^ 2 / var) (1 / var) := by
    change IsLiftedFeasible σeSq σepsSq
      (fun i ↦ |xTilde i / Real.sqrt var| ^ 2) ((1 / Real.sqrt var) ^ 2) at hw
    rwa [hw_eq, hz_eq] at hw
  refine ⟨hw', ?_⟩
  rw [← hw_eq, ← hz_eq, liftedObj_sq_eq_symObjG hRM hRN lam yTilde ho,
    ← slackObjH_div_sqrt_eq_rotatedMleObj hRM hRN lam yTilde hσe hσeps xTilde]
  exact (symObjG_abs_le_slackObjH hRM hRN hlam yTilde _ (by positivity)).1

/-- Exact lifting equivalence: for any lifted-feasible `(wStar, zStar)` and unit tail signs,
`(wStar, zStar)` is globally optimal for `liftedObj` if and only if
`recoverRotXFromLifted hRM yTilde sgn wStar zStar` globally minimizes `rotatedMleObj`. -/
theorem liftedOptimal_iff_rotatedMle_min {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    {lam : Fin R → ℝ} (hlam : ∀ j : Fin R, 0 ≤ lam j) (yTilde : Fin M → ℝ)
    {σeSq σepsSq : ℝ} (hσe : 0 ≤ σeSq) (hσeps : 0 < σepsSq)
    {sgn wStar : Fin N → ℝ} {zStar : ℝ}
    (hwStar : IsLiftedFeasible σeSq σepsSq wStar zStar)
    (hsgn : ∀ i : Fin N, R ≤ (i : ℕ) → sgn i ^ 2 = 1) :
    IsLiftedOptimal hRM hRN lam yTilde σeSq σepsSq wStar zStar ↔
      IsMinOn (rotatedMleObj hRM hRN lam yTilde σeSq σepsSq) Set.univ
        (recoverRotXFromLifted hRM yTilde sgn wStar zStar) := by
  rw [isLiftedOptimal_iff, isMinOn_iff]
  constructor
  · rintro ⟨_, hopt⟩ xTilde _
    obtain ⟨hfeas, hle⟩ := liftedObj_div_le_rotatedMleObj hRM hRN hlam yTilde hσe hσeps xTilde
    rw [rotatedMleObj_recoverRotXFromLifted hRM hRN lam yTilde hwStar hsgn]
    exact (hopt _ _ hfeas).trans hle
  · intro hmin
    refine ⟨hwStar, fun w z hw ↦ ?_⟩
    have hones : ∀ i : Fin N, R ≤ (i : ℕ) → (1 : ℝ) ^ 2 = 1 := fun _ _ ↦ one_pow 2
    rw [← rotatedMleObj_recoverRotXFromLifted hRM hRN lam yTilde hwStar hsgn,
      ← rotatedMleObj_recoverRotXFromLifted hRM hRN lam yTilde hw hones]
    exact hmin _ (Set.mem_univ _)

/-- Converse optimal-value transfer: if `xTilde` globally minimizes `rotatedMleObj`, then
`(x̃^2 / var, 1 / var)` is lifted-optimal and attains the exact same objective value. -/
theorem isLiftedOptimal_of_isMinOn_rotatedMleObj {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    {lam : Fin R → ℝ} (hlam : ∀ j : Fin R, 0 ≤ lam j) (yTilde : Fin M → ℝ)
    {σeSq σepsSq : ℝ} (hσe : 0 ≤ σeSq) (hσeps : 0 < σepsSq)
    {xTilde : Fin N → ℝ}
    (hmin : IsMinOn (rotatedMleObj hRM hRN lam yTilde σeSq σepsSq) Set.univ xTilde) :
    let var := σeSq * (∑ i : Fin N, xTilde i ^ 2) + σepsSq
    IsLiftedOptimal hRM hRN lam yTilde σeSq σepsSq (fun i ↦ xTilde i ^ 2 / var) (1 / var) ∧
      liftedObj hRM hRN lam yTilde (fun i ↦ xTilde i ^ 2 / var) (1 / var) =
        rotatedMleObj hRM hRN lam yTilde σeSq σepsSq xTilde := by
  intro var
  obtain ⟨hfeas, hle⟩ := liftedObj_div_le_rotatedMleObj hRM hRN hlam yTilde hσe hσeps xTilde
  have hones : ∀ i : Fin N, R ≤ (i : ℕ) → (1 : ℝ) ^ 2 = 1 := fun _ _ ↦ one_pow 2
  have hge_any : ∀ w z, IsLiftedFeasible σeSq σepsSq w z →
      rotatedMleObj hRM hRN lam yTilde σeSq σepsSq xTilde ≤ liftedObj hRM hRN lam yTilde w z := by
    intro w z hw
    rw [← rotatedMleObj_recoverRotXFromLifted hRM hRN lam yTilde hw hones]
    exact isMinOn_iff.mp hmin _ (Set.mem_univ _)
  refine ⟨(isLiftedOptimal_iff _ _ _ _ _ _ _ _).mpr
    ⟨hfeas, fun w z hw ↦ hle.trans (hge_any w z hw)⟩,
    le_antisymm hle (hge_any _ _ hfeas)⟩

/-- Recovering `x̂ = V x̃*` from any optimal solution `(w*, z*)` of the lifted convex problem yields
a global maximum likelihood estimator (`IsMLE H y σeSq σepsSq x̂`). -/
theorem isMLE_recoverRotXFromLifted_of_isLiftedOptimal {M N R : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {D : Matrix.FullSVD M N} (hD : D.IsFullSVD H) (hRM : R ≤ M) (hRN : R ≤ N)
    (hs_zero : ∀ k : Fin (min M N), R ≤ (k : ℕ) → D.s k = 0)
    (y : EuclideanSpace ℝ (Fin M)) {σeSq σepsSq : ℝ} (hσe : 0 ≤ σeSq) (hσeps : 0 < σepsSq)
    {sgn wStar : Fin N → ℝ} {zStar : ℝ}
    (hopt : IsLiftedOptimal hRM hRN
      (fun j : Fin R ↦ D.s ⟨j.1, Nat.lt_min.2 ⟨lt_of_lt_of_le j.2 hRM, lt_of_lt_of_le j.2 hRN⟩⟩)
      (rotVec D.U y) σeSq σepsSq wStar zStar)
    (hsgn : ∀ i : Fin N, R ≤ (i : ℕ) → sgn i ^ 2 = 1) :
    IsMLE H y σeSq σepsSq
      (unrotVec D.V (recoverRotXFromLifted hRM (rotVec D.U y) sgn wStar zStar)) := by
  rw [isMLE_iff_isMinOn_rotatedMleObj hD hRM hRN hs_zero]
  have hlam : ∀ j : Fin R,
      0 ≤ D.s ⟨j.1, Nat.lt_min.2 ⟨lt_of_lt_of_le j.2 hRM, lt_of_lt_of_le j.2 hRN⟩⟩ :=
    fun j ↦ hD.2.2.1 _
  have hwStar := ((isLiftedOptimal_iff _ _ _ _ _ _ _ _).mp hopt).1
  exact (liftedOptimal_iff_rotatedMle_min hRM hRN hlam (rotVec D.U y) hσe hσeps
    hwStar hsgn).mp hopt

end Papers.arxiv_2507_11249
