module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentio Iverson, Gautam Kamath, Argyris
   Mouzakis, "Optimal Differentially Private Sampling of Unbounded Gaussians", arXiv:2503.01766
   (v1), https://arxiv.org/abs/2503.01766v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.Jacobian
public import TauCeti.Probability.Distributions.Chi.Gaussian
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Transformations, Sphere Rotational Invariance, and Gaussian Stability

This module formalizes the random-vector change-of-variables formula, rotational invariance and
Gaussian generation of the uniform sphere distribution, and spherical mixing of Gaussian samples
from Appendix B of *Optimal Differentially Private Sampling of Unbounded Gaussians*
(`arXiv:2503.01766v1`) under standard Lean axioms:
1. Transformation of random variables (`map_restrict_withDensity_of_inverse_fderivWithin`,
   `map_withDensity_of_inverse_fderiv`, `HasLaw.change_of_variables_withDensity`).
2. Rotational invariance of the uniform sphere distribution (`orthogonalLinearIsometryEquiv`,
   `orthogonalSphereMap`, `map_orthogonalSphereMap_uniformSphereMeasure`).
3. Gaussian generation of uniform random unit vectors (`iIndepFun.hasLaw_toLp_stdGaussian`,
   `iIndepFun.hasLaw_sphereDirection_uniformSphereMeasure`,
   `iIndepFun.hasLaw_norm_inv_smul_uniformSphereMeasure`).
4. Spherical mixing of independent Gaussian samples
   (`iIndepFun.hasLaw_sum_smul_multivariateGaussian`,
   `iIndepFun.hasLaw_random_unitSphere_sum_multivariateGaussian_zero`,
   `hasLaw_sampleMean_add_sphericalMix_multivariateGaussian`).

## Main declarations

- `Papers.arxiv_2503_01766.map_restrict_withDensity_of_inverse_fderivWithin`,
  `Papers.arxiv_2503_01766.map_withDensity_of_inverse_fderiv`,
  `Papers.arxiv_2503_01766.HasLaw.change_of_variables_withDensity`.
- `Papers.arxiv_2503_01766.orthogonalLinearIsometryEquiv`,
  `Papers.arxiv_2503_01766.orthogonalSphereMap`,
  `Papers.arxiv_2503_01766.map_orthogonalSphereMap_uniformSphereMeasure`.
- `Papers.arxiv_2503_01766.iIndepFun.hasLaw_norm_inv_smul_uniformSphereMeasure`,
  `Papers.arxiv_2503_01766.iIndepFun.hasLaw_random_unitSphere_sum_multivariateGaussian_zero`,
  `Papers.arxiv_2503_01766.hasLaw_sampleMean_add_sphericalMix_multivariateGaussian`.

## Source correspondence

`prob_facts.tex`: `\label{fact:transformations}`,
`\label{lem:stability_gaussian}`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Metric Matrix TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2503_01766

/-! ### 7. Transformation of Random Variables -/
section Transformations
/-- **Change-of-variables density formula on a domain**. -/
theorem map_restrict_withDensity_of_inverse_fderivWithin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure]
    {𝒴 : Set E} (h𝒴 : MeasurableSet 𝒴) {g h : E → E} {Jh : E → E →L[ℝ] E} {fX : E → ℝ}
    (hg_meas : Measurable g) (hh_inj : InjOn h 𝒴)
    (hh_deriv : ∀ y ∈ 𝒴, HasFDerivWithinAt h (Jh y) 𝒴 y) (hgh : ∀ y ∈ 𝒴, g (h y) = y) :
    ((volume.restrict (h '' 𝒴)).withDensity fun x ↦ ENNReal.ofReal (fX x)).map g =
      (volume.restrict 𝒴).withDensity fun y ↦ ENNReal.ofReal (fX (h y) * |(Jh y).det|) := by
  ext s hs
  have hpre : g ⁻¹' s ∩ h '' 𝒴 = h '' (𝒴 ∩ s) := by
    ext x; constructor
    · rintro ⟨hgs, y, hy, rfl⟩
      exact ⟨y, ⟨hy, by rwa [mem_preimage, hgh y hy] at hgs⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hys⟩, rfl⟩
      exact ⟨by simpa [mem_preimage, hgh y hy] using hys, y, hy, rfl⟩
  rw [Measure.map_apply hg_meas hs, withDensity_apply _ (hg_meas hs),
    Measure.restrict_restrict (hg_meas hs), hpre,
    withDensity_apply _ hs, Measure.restrict_restrict hs, inter_comm s 𝒴,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (h𝒴.inter hs)
      (fun y hy ↦ (hh_deriv y hy.1).mono inter_subset_left) (hh_inj.mono inter_subset_left)]
  refine setLIntegral_congr_fun (h𝒴.inter hs) fun y _ ↦ ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
/-- **Global change-of-variables density formula**. -/
theorem map_withDensity_of_inverse_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure]
    {g h : E → E} {Jh : E → E →L[ℝ] E} {fX : E → ℝ} (hg_meas : Measurable g)
    (hleft : Function.LeftInverse g h) (hright : Function.RightInverse g h)
    (hh_deriv : ∀ y, HasFDerivAt h (Jh y) y) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (fX x)).map g =
      volume.withDensity fun y ↦ ENNReal.ofReal (fX (h y) * |(Jh y).det|) := by
  have himg : h '' (univ : Set E) = univ := image_univ_of_surjective hright.surjective
  simpa only [Measure.restrict_univ, himg] using
    map_restrict_withDensity_of_inverse_fderivWithin (fX := fX) MeasurableSet.univ hg_meas
      hleft.injective.injOn (fun y _ ↦ (hh_deriv y).hasFDerivWithinAt) (fun y _ ↦ hleft y)
/-- **`HasLaw` wrapper for change of variables of continuous random variables on a domain**. -/
theorem HasLaw.change_of_variables_withDensity {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {X : Ω → E} {𝒴 : Set E} (h𝒴 : MeasurableSet 𝒴) {g h : E → E} {Jh : E → E →L[ℝ] E} {fX : E → ℝ}
    (hX : HasLaw X ((volume.restrict (h '' 𝒴)).withDensity fun x ↦ ENNReal.ofReal (fX x)) P)
    (hg_meas : Measurable g) (hh_inj : InjOn h 𝒴)
    (hh_deriv : ∀ y ∈ 𝒴, HasFDerivWithinAt h (Jh y) 𝒴 y) (hgh : ∀ y ∈ 𝒴, g (h y) = y) :
    HasLaw (fun ω ↦ g (X ω))
      ((volume.restrict 𝒴).withDensity fun y ↦ ENNReal.ofReal (fX (h y) * |(Jh y).det|)) P :=
  (HasLaw.mk hg_meas.aemeasurable
    (Papers.arxiv_2503_01766.map_restrict_withDensity_of_inverse_fderivWithin
      h𝒴 hg_meas hh_inj hh_deriv hgh)).fun_comp hX
end Transformations

/-! ### 8. Rotational Invariance of the Uniform Distribution on the Unit Sphere -/
section UniformRotationalInvariance
/-- Linear isometry equivalence on `EuclideanSpace ℝ ι` induced by `U ∈ Matrix.orthogonalGroup ι ℝ`.
-/
def orthogonalLinearIsometryEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.orthogonalGroup ι ℝ) : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
  { toLinearEquiv :=
      { toLinearMap := U.1.toEuclideanLin
        invFun := (star U.1).toEuclideanLin
        left_inv := fun x ↦ by
          ext i; change ((star U.1) *ᵥ (U.1 *ᵥ x.ofLp)) i = x i
          rw [Matrix.mulVec_mulVec, U.2.1, Matrix.one_mulVec]
        right_inv := fun x ↦ by
          ext i; change (U.1 *ᵥ ((star U.1) *ᵥ x.ofLp)) i = x i
          rw [Matrix.mulVec_mulVec, U.2.2, Matrix.one_mulVec] }
    norm_map' := fun x ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      have hdot : (U.1 *ᵥ x.ofLp) ⬝ᵥ (U.1 *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp := by
        have h1 : (U.1 *ᵥ x.ofLp) ⬝ᵥ (U.1 *ᵥ x.ofLp) = x.ofLp ⬝ᵥ ((U.1ᵀ * U.1) *ᵥ x.ofLp) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
            Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
        have hU : U.1ᵀ * U.1 = 1 := U.2.1; rw [h1, hU, Matrix.one_mulVec]
      change ∑ i : ι, ((U.1 *ᵥ x.ofLp) i) ^ 2 = ∑ i : ι, (x i) ^ 2
      simpa only [dotProduct, sq] using hdot }
/-- Action of an orthogonal matrix `U ∈ Matrix.orthogonalGroup ι ℝ` on the unit sphere. -/
def orthogonalSphereMap {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix.orthogonalGroup ι ℝ) :
    sphere (0 : EuclideanSpace ℝ ι) 1 → sphere (0 : EuclideanSpace ℝ ι) 1 :=
  Subtype.map (orthogonalLinearIsometryEquiv U) fun x hx ↦ by simpa using hx
/-- Coercion of `orthogonalSphereMap U z` to `EuclideanSpace ℝ ι` is `U.1.toEuclideanLin z.1`. -/
@[simp, grind =] theorem coe_orthogonalSphereMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.orthogonalGroup ι ℝ) (z : sphere (0 : EuclideanSpace ℝ ι) 1) :
    (orthogonalSphereMap U z : EuclideanSpace ℝ ι) = U.1.toEuclideanLin z.1 := rfl
/-- **Rotational invariance of the uniform distribution on the unit sphere**. -/
theorem map_orthogonalSphereMap_uniformSphereMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.orthogonalGroup ι ℝ) :
    (uniformSphereMeasure (EuclideanSpace ℝ ι)).map (orthogonalSphereMap U) =
      uniformSphereMeasure (EuclideanSpace ℝ ι) :=
  (orthogonalLinearIsometryEquiv U).map_uniformSphereMeasure
/-- **`HasLaw` wrapper for rotational invariance of the uniform sphere distribution**. -/
theorem HasLaw.orthogonalSphereMap_uniformSphereMeasure {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] (U : Matrix.orthogonalGroup ι ℝ)
    {z : Ω → sphere (0 : EuclideanSpace ℝ ι) 1}
    (hz : HasLaw z (uniformSphereMeasure (EuclideanSpace ℝ ι)) P) :
    HasLaw (fun ω ↦ orthogonalSphereMap U (z ω)) (uniformSphereMeasure (EuclideanSpace ℝ ι)) P :=
  (HasLaw.mk (((orthogonalLinearIsometryEquiv U).continuous.measurable.subtype_map _).aemeasurable)
    (map_orthogonalSphereMap_uniformSphereMeasure U)).fun_comp hz
end UniformRotationalInvariance

/-! ### 9. Generating a Uniform Random Unit Vector from i.i.d. Standard Gaussians -/
section RandomUnitVectorGeneration
/-- **Joint law of i.i.d. standard Gaussian coordinates in `EuclideanSpace ℝ ι`**. -/
theorem iIndepFun.hasLaw_toLp_stdGaussian {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ X i ω) (stdGaussian (EuclideanSpace ℝ ι)) P := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hmeas_pi : AEMeasurable (fun ω i ↦ X i ω) P :=
    AEMeasurable.of_eval fun i ↦ (hX i).aemeasurable
  have hpi : P.map (fun ω i ↦ X i ω) = Measure.pi fun _ : ι ↦ gaussianReal 0 1 := by
    rw [hindep.map_fun_eq_pi_map fun i ↦ (hX i).aemeasurable]
    congr 1; funext i; exact (hX i).map_eq
  refine ⟨(MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.comp_aemeasurable hmeas_pi, ?_⟩
  rw [show (fun ω ↦ WithLp.toLp 2 fun i ↦ X i ω) =
      (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) ∘ (fun ω i ↦ X i ω) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hmeas_pi, hpi, map_pi_eq_stdGaussian]
/-- **Gaussian generation of a uniform random unit vector**. -/
theorem iIndepFun.hasLaw_sphereDirection_uniformSphereMeasure {Ω ι : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (e : sphere (0 : EuclideanSpace ℝ ι) 1) :
    HasLaw (fun ω ↦ TauCeti.sphereDirection e (WithLp.toLp 2 fun i ↦ X i ω))
      (uniformSphereMeasure (EuclideanSpace ℝ ι)) P :=
  (iIndepFun.hasLaw_toLp_stdGaussian hindep hX).sphereDirection_stdGaussian e
/-- **Gaussian generation of a uniform random unit vector in ambient Euclidean space**. -/
theorem iIndepFun.hasLaw_norm_inv_smul_uniformSphereMeasure {Ω ι : Type*} [Fintype ι]
    [Nonempty ι] [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) : HasLaw (fun ω ↦
        ‖WithLp.toLp 2 fun i ↦ X i ω‖⁻¹ • (WithLp.toLp 2 fun i ↦ X i ω))
      ((uniformSphereMeasure (EuclideanSpace ℝ ι)).map Subtype.val) P := by
  classical
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let i₀ : ι := Classical.arbitrary ι
  let e : sphere (0 : EuclideanSpace ℝ ι) 1 := ⟨EuclideanSpace.single i₀ 1, by simp⟩
  have hY : HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ X i ω)
      (stdGaussian (EuclideanSpace ℝ ι)) P := iIndepFun.hasLaw_toLp_stdGaussian hindep hX
  have hdir : HasLaw (fun ω ↦ (TauCeti.sphereDirection e (WithLp.toLp 2 fun i ↦ X i ω) :
        EuclideanSpace ℝ ι))
      ((uniformSphereMeasure (EuclideanSpace ℝ ι)).map Subtype.val) P :=
    (HasLaw.mk measurable_subtype_coe.aemeasurable rfl).fun_comp
      (iIndepFun.hasLaw_sphereDirection_uniformSphereMeasure hindep hX e)
  have hzero : stdGaussian (EuclideanSpace ℝ ι) {0} = 0 := by
    have hsub : ({0} : Set (EuclideanSpace ℝ ι)) ⊆
        (fun y : EuclideanSpace ℝ ι ↦ y i₀) ⁻¹' ({0} : Set ℝ) := by
      intro y hy; simp [mem_singleton_iff.mp hy]
    have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι))
      (S := (1 : Matrix ι ι ℝ)) Matrix.PosSemidef.one (i := i₀)
    rw [multivariateGaussian_zero_one] at hmp
    have heval := hmp.measure_preimage (measurableSet_singleton (0 : ℝ)).nullMeasurableSet
    simp only [PiLp.zero_apply, Matrix.one_apply_eq, Real.toNNReal_one] at heval
    have hgauss0 : gaussianReal 0 1 {0} = 0 := by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ (measurableSet_singleton 0),
        setLIntegral_measure_zero _ _ (measure_singleton 0)]
    exact le_bot_iff.mp ((measure_mono hsub).trans (heval.trans hgauss0).le)
  have hae_ne : ∀ᵐ ω ∂P, (WithLp.toLp 2 fun i ↦ X i ω) ≠ 0 := by
    rw [ae_iff]
    have hpre : {ω | ¬(WithLp.toLp 2 fun i ↦ X i ω) ≠ 0} =
        (fun ω ↦ WithLp.toLp 2 fun i ↦ X i ω) ⁻¹' {0} := by ext ω; simp
    rw [hpre, ← Measure.map_apply_of_aemeasurable hY.aemeasurable (measurableSet_singleton 0),
      hY.map_eq, hzero]
  refine hdir.congr ?_
  filter_upwards [hae_ne] with ω hω using (TauCeti.coe_sphereDirection_of_ne_zero e hω).symm
end RandomUnitVectorGeneration

/-! ### 10. Spherical Mixing of Independent Gaussian Samples -/
section GaussianSphericalMixing
/-- **Linear combination of independent multivariate Gaussian vectors**. -/
theorem iIndepFun.hasLaw_sum_smul_multivariateGaussian {Ω κ d : Type*} [Fintype κ] [Fintype d]
    [DecidableEq d] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : κ → Ω → EuclideanSpace ℝ d} {μ : κ → EuclideanSpace ℝ d} {S : κ → Matrix d d ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (multivariateGaussian (μ i) (S i)) P)
    (hS : ∀ i, (S i).PosSemidef) (c : κ → ℝ) : HasLaw (fun ω ↦ ∑ i : κ, c i • X i ω)
      (multivariateGaussian (∑ i : κ, c i • μ i) (∑ i : κ, c i ^ 2 • S i)) P := by
  have hmeas_X : AEMeasurable (fun ω i ↦ X i ω) P :=
    AEMeasurable.of_eval fun i ↦ (hX i).aemeasurable
  have hlin_meas : Measurable (fun x : κ → EuclideanSpace ℝ d ↦ ∑ i : κ, c i • x i) := by fun_prop
  refine ⟨hlin_meas.comp_aemeasurable hmeas_X, ?_⟩
  have hpi : P.map (fun ω i ↦ X i ω) =
      Measure.pi fun i : κ ↦ multivariateGaussian (μ i) (S i) := by
    rw [hindep.map_fun_eq_pi_map fun i ↦ (hX i).aemeasurable]
    congr 1; funext i; exact (hX i).map_eq
  have hS_sum : (∑ i : κ, c i ^ 2 • S i).PosSemidef :=
    Finset.sum_induction (fun i : κ ↦ c i ^ 2 • S i) Matrix.PosSemidef (fun _ _ h1 h2 ↦ h1.add h2)
      Matrix.PosSemidef.zero (fun i _ ↦ (hS i).smul (sq_nonneg (c i)))
  apply Measure.ext_of_charFun; ext t
  rw [show (fun ω ↦ ∑ i : κ, c i • X i ω) =
      (fun x : κ → EuclideanSpace ℝ d ↦ ∑ i : κ, c i • x i) ∘ (fun ω i ↦ X i ω) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hlin_meas.aemeasurable hmeas_X, hpi,
    charFun_apply, integral_map hlin_meas.aemeasurable (by fun_prop)]
  have hprod_pt : ∀ x : κ → EuclideanSpace ℝ d,
      Complex.exp (↑⟪∑ i : κ, c i • x i, t⟫ * Complex.I) =
        ∏ i : κ, Complex.exp (↑⟪x i, c i • t⟫ * Complex.I) := fun x ↦ by
    rw [← Complex.exp_sum, sum_inner]; congr 1
    simp only [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [real_inner_smul_left, real_inner_smul_right]
  simp_rw [hprod_pt]
  rw [integral_fintype_prod_eq_prod (f := fun i (y : EuclideanSpace ℝ d) ↦
    Complex.exp (↑⟪y, c i • t⟫ * Complex.I))]
  have hfac : ∀ i : κ,
      (∫ y : EuclideanSpace ℝ d, Complex.exp (↑⟪y, c i • t⟫ * Complex.I)
        ∂multivariateGaussian (μ i) (S i)) =
      Complex.exp (↑⟪t, c i • μ i⟫ * Complex.I -
        ↑(t ⬝ᵥ (c i ^ 2 • S i) *ᵥ t) / 2) := fun i ↦ by
    change charFun (multivariateGaussian (μ i) (S i)) (c i • t) = _
    rw [charFun_multivariateGaussian (hS i)]; congr 2
    · rw [real_inner_smul_left, real_inner_smul_right]
    · congr 1
      have hdot :
          (c i • t).ofLp ⬝ᵥ S i *ᵥ (c i • t).ofLp = t.ofLp ⬝ᵥ (c i ^ 2 • S i) *ᵥ t.ofLp := by
        simp only [dotProduct, Matrix.mulVec, PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      exact congrArg Complex.ofReal hdot
  simp_rw [hfac, ← Complex.exp_sum, charFun_multivariateGaussian hS_sum]; congr 1
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, inner_sum]
  simp only [Complex.ofReal_sum, Finset.sum_mul, Matrix.sum_mulVec, dotProduct_sum]
/-- **Spherical linear combination of i.i.d. centered Gaussians (deterministic unit vector)**. -/
theorem iIndepFun.hasLaw_unitSphere_sum_multivariateGaussian_zero {Ω κ d : Type*} [Fintype κ]
    [Fintype d] [DecidableEq d] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : κ → Ω → EuclideanSpace ℝ d} {S₀ : Matrix d d ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (multivariateGaussian 0 S₀) P) (hS : S₀.PosSemidef)
    (z : sphere (0 : EuclideanSpace ℝ κ) 1) :
    HasLaw (fun ω ↦ ∑ i : κ, (z.1 i) • X i ω) (multivariateGaussian 0 S₀) P := by
  have h := iIndepFun.hasLaw_sum_smul_multivariateGaussian hindep hX (fun _ ↦ hS) (fun i ↦ z.1 i)
  have hz_sq : ∑ i : κ, (z.1 i) ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.mp z.2, one_pow]
  simpa only [smul_zero, Finset.sum_const_zero, ← Finset.sum_smul, hz_sq, one_smul] using h
/-- **Spherical linear combination of i.i.d. centered Gaussians with an independent random unit
vector**. -/
theorem iIndepFun.hasLaw_random_unitSphere_sum_multivariateGaussian_zero {Ω κ d : Type*}
    [Fintype κ] [Fintype d] [DecidableEq d] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : κ → Ω → EuclideanSpace ℝ d} {S₀ : Matrix d d ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (multivariateGaussian 0 S₀) P)
    (hS : S₀.PosSemidef) {z : Ω → sphere (0 : EuclideanSpace ℝ κ) 1}
    (hz_meas : AEMeasurable z P) (hzX : IndepFun z (fun ω i ↦ X i ω) P) :
    HasLaw (fun ω ↦ ∑ i : κ, ((z ω : EuclideanSpace ℝ κ) i) • X i ω)
      (multivariateGaussian 0 S₀) P := by
  have hX_meas : AEMeasurable (fun ω i ↦ X i ω) P :=
    AEMeasurable.of_eval fun i ↦ (hX i).aemeasurable
  let Φ : sphere (0 : EuclideanSpace ℝ κ) 1 × (κ → EuclideanSpace ℝ d) → EuclideanSpace ℝ d :=
    fun p ↦ ∑ i : κ, (p.1.1 i) • p.2 i
  have hΦ_meas : Measurable Φ := Finset.measurable_sum _ fun i _ ↦
    (((EuclideanSpace.proj i).continuous.measurable.comp
      (measurable_subtype_coe.comp measurable_fst)).smul
      ((measurable_pi_apply i).comp measurable_snd))
  refine ⟨hΦ_meas.comp_aemeasurable (hz_meas.prodMk hX_meas), ?_⟩
  have hprod : P.map (fun ω ↦ (z ω, fun i ↦ X i ω)) =
      (P.map z).prod (P.map (fun ω i ↦ X i ω)) :=
    (indepFun_iff_map_prod_eq_prod_map_map hz_meas hX_meas).mp hzX
  have hslice : ∀ u : sphere (0 : EuclideanSpace ℝ κ) 1,
      (P.map (fun ω i ↦ X i ω)).map (fun x : κ → EuclideanSpace ℝ d ↦ ∑ i : κ, (u.1 i) • x i) =
        multivariateGaussian 0 S₀ := fun u ↦ by
    have hu_meas : Measurable (fun x : κ → EuclideanSpace ℝ d ↦ ∑ i : κ, (u.1 i) • x i) := by
      fun_prop
    rw [AEMeasurable.map_map_of_aemeasurable hu_meas.aemeasurable hX_meas]
    exact (iIndepFun.hasLaw_unitSphere_sum_multivariateGaussian_zero hindep hX hS u).map_eq
  have _ : IsProbabilityMeasure (P.map z) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hz_meas MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  have _ : IsProbabilityMeasure (P.map (fun ω i ↦ X i ω)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX_meas MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  ext s hs
  rw [show (fun ω ↦ ∑ i : κ, ((z ω : EuclideanSpace ℝ κ) i) • X i ω) =
      Φ ∘ (fun ω ↦ (z ω, fun i ↦ X i ω)) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hΦ_meas.aemeasurable (hz_meas.prodMk hX_meas),
    hprod, Measure.map_apply hΦ_meas hs, Measure.prod_apply (hΦ_meas hs)]
  have hsec : ∀ u : sphere (0 : EuclideanSpace ℝ κ) 1,
      P.map (fun ω i ↦ X i ω) (Prod.mk u ⁻¹' (Φ ⁻¹' s)) = multivariateGaussian 0 S₀ s := fun u ↦ by
    have hu_meas : Measurable (fun x : κ → EuclideanSpace ℝ d ↦ ∑ i : κ, (u.1 i) • x i) := by
      fun_prop
    rw [← hslice u, Measure.map_apply hu_meas hs]; rfl
  simp_rw [hsec, lintegral_const, measure_univ, mul_one]
private lemma IndepFun.hasLaw_add_smul_multivariateGaussian {Ω d : Type*} [Fintype d]
    [DecidableEq d] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W₁ W₂ : Ω → EuclideanSpace ℝ d} {μ₁ μ₂ : EuclideanSpace ℝ d} {S₁ S₂ : Matrix d d ℝ}
    (hind : IndepFun W₁ W₂ P) (hW₁ : HasLaw W₁ (multivariateGaussian μ₁ S₁) P)
    (hW₂ : HasLaw W₂ (multivariateGaussian μ₂ S₂) P)
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) (c : ℝ) : HasLaw (fun ω ↦ W₁ ω + c • W₂ ω)
      (multivariateGaussian (μ₁ + c • μ₂) (S₁ + c ^ 2 • S₂)) P := by
  let ψ : EuclideanSpace ℝ d × EuclideanSpace ℝ d → EuclideanSpace ℝ d := fun p ↦ p.1 + c • p.2
  have hψ : Measurable ψ := by fun_prop
  refine ⟨hψ.comp_aemeasurable (hW₁.aemeasurable.prodMk hW₂.aemeasurable), ?_⟩
  have hprod : P.map (fun ω ↦ (W₁ ω, W₂ ω)) =
      (multivariateGaussian μ₁ S₁).prod (multivariateGaussian μ₂ S₂) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hW₁.aemeasurable hW₂.aemeasurable).mp hind,
      hW₁.map_eq, hW₂.map_eq]
  apply Measure.ext_of_charFun; ext t
  rw [show (fun ω ↦ W₁ ω + c • W₂ ω) = ψ ∘ (fun ω ↦ (W₁ ω, W₂ ω)) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hψ.aemeasurable
      (hW₁.aemeasurable.prodMk hW₂.aemeasurable),
    hprod, charFun_apply, integral_map hψ.aemeasurable (by fun_prop)]
  have hpt : ∀ p : EuclideanSpace ℝ d × EuclideanSpace ℝ d,
      Complex.exp (↑⟪ψ p, t⟫ * Complex.I) =
        Complex.exp (↑⟪p.1, t⟫ * Complex.I) * Complex.exp (↑⟪p.2, c • t⟫ * Complex.I) := fun p ↦ by
    dsimp [ψ]
    rw [← Complex.exp_add, inner_add_left, real_inner_smul_left, real_inner_smul_right,
      Complex.ofReal_add, add_mul]
  simp_rw [hpt]
  rw [integral_prod_mul (f := fun x : EuclideanSpace ℝ d ↦ Complex.exp (↑⟪x, t⟫ * Complex.I))
    (g := fun y : EuclideanSpace ℝ d ↦ Complex.exp (↑⟪y, c • t⟫ * Complex.I))]
  change charFun (multivariateGaussian μ₁ S₁) t * charFun (multivariateGaussian μ₂ S₂) (c • t) = _
  rw [charFun_multivariateGaussian hS₁, charFun_multivariateGaussian hS₂, ← Complex.exp_add,
    charFun_multivariateGaussian (hS₁.add (hS₂.smul (sq_nonneg c)))]
  congr 1
  have hdot : (c • t).ofLp ⬝ᵥ S₂ *ᵥ (c • t).ofLp = t.ofLp ⬝ᵥ (c ^ 2 • S₂) *ᵥ t.ofLp := by
    simp only [dotProduct, Matrix.mulVec, PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [real_inner_smul_left, ← real_inner_smul_right, inner_add_right, Matrix.add_mulVec,
    dotProduct_add, hdot]
  push_cast; ring
/-- **Spherical mixing of independent Gaussian samples**. -/
theorem hasLaw_sampleMean_add_sphericalMix_multivariateGaussian {Ω d : Type*} {n n' : ℕ}
    [Fintype d] [DecidableEq d] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hn : 1 ≤ n) {X : Fin n → Ω → EuclideanSpace ℝ d} {Y : Fin n' → Ω → EuclideanSpace ℝ d}
    {z : Ω → sphere (0 : EuclideanSpace ℝ (Fin n')) 1} {μ : EuclideanSpace ℝ d} {S₀ : Matrix d d ℝ}
    (hX_indep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (multivariateGaussian μ S₀) P)
    (hY_indep : iIndepFun Y P) (hY : ∀ j, HasLaw (Y j) (multivariateGaussian 0 S₀) P)
    (hz_meas : AEMeasurable z P) (hzY : IndepFun z (fun ω j ↦ Y j ω) P)
    (hX_zY : IndepFun (fun ω i ↦ X i ω) (fun ω ↦ (z ω, fun j ↦ Y j ω)) P) (hS : S₀.PosSemidef) :
    HasLaw (fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, X i ω + Real.sqrt (1 - 1 / (n : ℝ)) •
            ∑ j : Fin n', ((z ω : EuclideanSpace ℝ (Fin n')) j) • Y j ω)
      (multivariateGaussian μ S₀) P := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1n : 0 ≤ 1 - 1 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hn_pos]; exact Nat.one_le_cast.mpr hn
  let W₁ : Ω → EuclideanSpace ℝ d := fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, X i ω
  let U : Ω → EuclideanSpace ℝ d :=
    fun ω ↦ ∑ j : Fin n', ((z ω : EuclideanSpace ℝ (Fin n')) j) • Y j ω
  have hW₁_law : HasLaw W₁ (multivariateGaussian μ ((n : ℝ)⁻¹ • S₀)) P := by
    have h1 := iIndepFun.hasLaw_sum_smul_multivariateGaussian hX_indep hX (fun _ ↦ hS)
      (fun _ ↦ (n : ℝ)⁻¹)
    have hsum1 : ∑ _ : Fin n, (n : ℝ)⁻¹ • μ = μ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
    have hsum2 : ∑ _ : Fin n, ((n : ℝ)⁻¹) ^ 2 • S₀ = (n : ℝ)⁻¹ • S₀ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, sq, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    rw [hsum1, hsum2] at h1; simpa only [W₁, Finset.smul_sum] using h1
  have hU_law : HasLaw U (multivariateGaussian 0 S₀) P :=
    iIndepFun.hasLaw_random_unitSphere_sum_multivariateGaussian_zero hY_indep hY hS hz_meas hzY
  let Φ : sphere (0 : EuclideanSpace ℝ (Fin n')) 1 × (Fin n' → EuclideanSpace ℝ d) →
      EuclideanSpace ℝ d := fun p ↦ ∑ j : Fin n', (p.1.1 j) • p.2 j
  have hΦ_meas : Measurable Φ := Finset.measurable_sum _ fun j _ ↦
    (((EuclideanSpace.proj j).continuous.measurable.comp
      (measurable_subtype_coe.comp measurable_fst)).smul
      ((measurable_pi_apply j).comp measurable_snd))
  have hW₁_U_indep : IndepFun W₁ U P :=
    hX_zY.comp (by fun_prop : Measurable fun x : Fin n → EuclideanSpace ℝ d ↦
      (n : ℝ)⁻¹ • ∑ i : Fin n, x i) hΦ_meas
  have hcomb := IndepFun.hasLaw_add_smul_multivariateGaussian hW₁_U_indep hW₁_law hU_law
    (hS.smul (inv_nonneg.mpr hn_pos.le)) hS (Real.sqrt (1 - 1 / (n : ℝ)))
  have hcov : (n : ℝ)⁻¹ • S₀ + Real.sqrt (1 - 1 / (n : ℝ)) ^ 2 • S₀ = S₀ := by
    rw [Real.sq_sqrt h1n, ← add_smul, show (n : ℝ)⁻¹ + (1 - 1 / (n : ℝ)) = 1 by ring, one_smul]
  simpa only [smul_zero, add_zero, hcov] using hcomb
end GaussianSphericalMixing
end Papers.arxiv_2503_01766
end
