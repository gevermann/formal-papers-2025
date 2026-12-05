module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Veronica Montanaro, Lukas Netterdon, Manuel Torrilhon, and Hossein Gorji,
"Fisher entropic Fokker--Planck model of monatomic rarefied gases",
arXiv:2509.06610v1 (staged 2025-09-08 preprint), https://arxiv.org/abs/2509.06610v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannCollision
public import PaperLib.InformationTheory.Entropy.Euclidean
public import Papers.arxiv_2509_06610.LinearSystem
public import Papers.arxiv_2509_06610.Notation

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# Entropy Functional, Relative Fisher Information, 3D Integration by Parts, and Theorem 4.1

Sections 3, 4.1–4.2, and 5.1 of Montanaro–Netterdon–Torrilhon–Gorji (`arXiv:2509.06610`).
All results are proved under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2509_06610
open MeasureTheory Real
open scoped Gradient

section Bridges
/-- Any `IsVelocityProbDensity` is an `InformationTheory.IsProbabilityDensity`. -/
theorem IsVelocityProbDensity.isProbabilityDensity {fHat : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : IsVelocityProbDensity fHat) : InformationTheory.IsProbabilityDensity fHat :=
  ⟨hf.nonneg, hf.integrable, hf.integral_eq_one⟩
/-- Pointwise identification between `stdGaussian3D` and `isotropicGaussianPDF 1`. -/
theorem stdGaussian3D_eq_isotropicGaussianPDF (v : EuclideanSpace ℝ (Fin 3)) :
    stdGaussian3D v = InformationTheory.isotropicGaussianPDF 1 v := by
  rw [stdGaussian3D_def, InformationTheory.isotropicGaussianPDF_apply one_pos,
    finrank_euclideanSpace_fin]; norm_num [neg_div]
/-- Pointwise identification between `stdGaussian3D` and `globalMaxwellian 1 0 1`. -/
theorem stdGaussian3D_eq_globalMaxwellian (v : EuclideanSpace ℝ (Fin 3)) :
    stdGaussian3D v = MeasureTheory.globalMaxwellian 1 0 1 v := by
  rw [stdGaussian3D_def, MeasureTheory.globalMaxwellian_apply]; norm_num [neg_div]
end Bridges

/-! ### 1. Maxwell–Boltzmann equilibrium, moments, and H-theorem minimum -/

section MaxwellBoltzmannAndEntropy
/-- 3D Maxwell–Boltzmann equilibrium distribution `M_{ρ,U,θ}(v)`. -/
noncomputable def maxwellBoltzmann3D (ρ : ℝ) (U : EuclideanSpace ℝ (Fin 3)) (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ := MeasureTheory.globalMaxwellian ρ U θ v
theorem maxwellBoltzmann3D_def (ρ : ℝ) (U : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    maxwellBoltzmann3D ρ U θ = MeasureTheory.globalMaxwellian ρ U θ := by rfl
@[simp, grind =] theorem maxwellBoltzmann3D_apply (ρ : ℝ) (U : EuclideanSpace ℝ (Fin 3)) (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : maxwellBoltzmann3D ρ U θ v =
      ρ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v - U‖ ^ 2 / (2 * θ)) := by
  rw [maxwellBoltzmann3D_def, MeasureTheory.globalMaxwellian_apply]; norm_num
/-- Positivity of `maxwellBoltzmann3D ρ U θ` when `0 < ρ` and `0 < θ`. -/
theorem maxwellBoltzmann3D_pos {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    (U v : EuclideanSpace ℝ (Fin 3)) : 0 < maxwellBoltzmann3D ρ U θ v :=
  MeasureTheory.globalMaxwellian_pos hρ hθ U v
/-- Nonnegativity of `maxwellBoltzmann3D ρ U θ` when `0 ≤ ρ` and `0 < θ`. -/
theorem maxwellBoltzmann3D_nonneg {ρ θ : ℝ} (hρ : 0 ≤ ρ) (hθ : 0 < θ)
    (U v : EuclideanSpace ℝ (Fin 3)) : 0 ≤ maxwellBoltzmann3D ρ U θ v := by
  rw [maxwellBoltzmann3D_apply]; positivity
/-- Expresses `maxwellBoltzmann3D ρ U θ` as `ρ` times a shifted `isotropicGaussianPDF θ`. -/
theorem maxwellBoltzmann3D_eq_const_mul_isotropicGaussianPDF {ρ θ : ℝ} (hθ : 0 < θ)
    (U v : EuclideanSpace ℝ (Fin 3)) :
    maxwellBoltzmann3D ρ U θ v = ρ * InformationTheory.isotropicGaussianPDF θ (v - U) := by
  rw [maxwellBoltzmann3D_apply, InformationTheory.isotropicGaussianPDF_apply hθ,
    finrank_euclideanSpace_fin]; norm_num [mul_assoc]

private lemma integrable_fun_sub {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] {f g : α → F} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x - g x) μ := hf.sub hg
private lemma integral_sub_right_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : EuclideanSpace ℝ (Fin 3) → F) (U : EuclideanSpace ℝ (Fin 3)) :
    ∫ v : EuclideanSpace ℝ (Fin 3), g (v - U) = ∫ v : EuclideanSpace ℝ (Fin 3), g v :=
  (measurePreserving_sub_right volume U).integral_comp' (f := MeasurableEquiv.subRight U) g
private lemma gasDensity_pos_of_pos {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_pos : ∀ v, 0 < f v)
    (hf_int : Integrable f) : 0 < gasDensity f :=
  lt_of_le_of_ne (by rw [gasDensity_def]; exact integral_nonneg fun v ↦ (hf_pos v).le) fun h0 ↦
    by rw [gasDensity_def] at h0; obtain ⟨v, hv⟩ := ((integral_eq_zero_iff_of_nonneg
      (fun v ↦ (hf_pos v).le) hf_int).mp h0.symm).exists; exact (hf_pos v).ne' hv
private lemma integrable_norm_sq_sub_of_integrable {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (U : EuclideanSpace ℝ (Fin 3)) (hf : Integrable f) (hm2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v)) :
    Integrable (fun v ↦ ‖v - U‖ ^ 2 * f v) := by
  refine ((hm2.norm.const_mul 2).add (hf.norm.const_mul (2 * ‖U‖ ^ 2))).mono'
    (((continuous_id.sub continuous_const).norm.pow 2).aestronglyMeasurable.mul
      hf.aestronglyMeasurable) (Filter.Eventually.of_forall fun v ↦ ?_)
  have h1 : ‖v - U‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖U‖ ^ 2 := by
    nlinarith [norm_sub_le v U, norm_nonneg (v - U), norm_nonneg v, norm_nonneg U,
      sq_nonneg (‖v‖ - ‖U‖)]
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_pow, abs_norm]
  nlinarith [abs_nonneg (f v)]

/-- Smoothness (`ContDiff ℝ m`) of `maxwellBoltzmann3D ρ U θ` for `0 < θ`. -/
theorem contDiff_maxwellBoltzmann3D (ρ : ℝ) (U : EuclideanSpace ℝ (Fin 3)) {θ : ℝ} (hθ : 0 < θ)
    {m : WithTop ℕ∞} : ContDiff ℝ m (maxwellBoltzmann3D ρ U θ) :=
  (funext (maxwellBoltzmann3D_eq_const_mul_isotropicGaussianPDF hθ U)) ▸ contDiff_const.mul
    ((InformationTheory.contDiff_isotropicGaussianPDF θ).comp (contDiff_id.sub contDiff_const))
/-- Integrability of `maxwellBoltzmann3D ρ U θ` for `0 < θ`. -/
theorem integrable_maxwellBoltzmann3D (ρ : ℝ) (U : EuclideanSpace ℝ (Fin 3)) {θ : ℝ}
    (hθ : 0 < θ) : Integrable (maxwellBoltzmann3D ρ U θ) :=
  (funext (maxwellBoltzmann3D_eq_const_mul_isotropicGaussianPDF hθ U)) ▸
    ((InformationTheory.integrable_isotropicGaussianPDF θ).comp_sub_right U).const_mul ρ
/-- Integrability of `‖v - U‖² * maxwellBoltzmann3D ρ U θ v` for `0 < θ`. -/
theorem integrable_norm_sq_sub_mul_maxwellBoltzmann3D (ρ : ℝ) (U : EuclideanSpace ℝ (Fin 3))
    {θ : ℝ} (hθ : 0 < θ) : Integrable (fun v ↦ ‖v - U‖ ^ 2 * maxwellBoltzmann3D ρ U θ v) :=
  (show (fun v ↦ ‖v - U‖ ^ 2 * maxwellBoltzmann3D ρ U θ v) =
      fun v ↦ ρ * (‖v - U‖ ^ 2 * InformationTheory.isotropicGaussianPDF θ (v - U)) from
    funext fun v ↦ by rw [maxwellBoltzmann3D_eq_const_mul_isotropicGaussianPDF hθ U v]; ring) ▸
    ((InformationTheory.integrable_norm_sq_mul_isotropicGaussianPDF
      (E := EuclideanSpace ℝ (Fin 3)) θ).comp_sub_right U).const_mul ρ
/-- Integrability of `‖v‖² * maxwellBoltzmann3D ρ U θ v` for `0 < θ`. -/
theorem integrable_norm_sq_mul_maxwellBoltzmann3D (ρ : ℝ) (U : EuclideanSpace ℝ (Fin 3))
    {θ : ℝ} (hθ : 0 < θ) : Integrable (fun v ↦ ‖v‖ ^ 2 * maxwellBoltzmann3D ρ U θ v) := by
  refine (((integrable_norm_sq_sub_mul_maxwellBoltzmann3D ρ U hθ).norm.const_mul 2).add
    ((integrable_maxwellBoltzmann3D ρ U hθ).norm.const_mul (2 * ‖U‖ ^ 2))).mono'
    ((continuous_id.norm.pow 2).aestronglyMeasurable.mul
      (integrable_maxwellBoltzmann3D ρ U hθ).aestronglyMeasurable) (Filter.Eventually.of_forall
      fun v ↦ ?_)
  have h1 : ‖v‖ ^ 2 ≤ 2 * ‖v - U‖ ^ 2 + 2 * ‖U‖ ^ 2 := by
    have ha := norm_add_le (v - U) U; rw [sub_add_cancel] at ha
    nlinarith [norm_nonneg v, norm_nonneg (v - U), norm_nonneg U, sq_nonneg (‖v - U‖ - ‖U‖)]
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_pow, abs_norm]
  nlinarith [abs_nonneg (maxwellBoltzmann3D ρ U θ v)]
/-- Integrability of `M * log M` for `maxwellBoltzmann3D ρ U θ` (`0 < ρ`, `0 < θ`). -/
theorem integrable_mul_log_maxwellBoltzmann3D {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    (U : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun v ↦ maxwellBoltzmann3D ρ U θ v * Real.log (maxwellBoltzmann3D ρ U θ v)) := by
  set c := Real.log (ρ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2))
  have heq : (fun v ↦ maxwellBoltzmann3D ρ U θ v * Real.log (maxwellBoltzmann3D ρ U θ v)) =
      fun v ↦ c * maxwellBoltzmann3D ρ U θ v -
        (2 * θ)⁻¹ * (‖v - U‖ ^ 2 * maxwellBoltzmann3D ρ U θ v) := funext fun v ↦ by
    rw [maxwellBoltzmann3D_apply, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    ring
  exact heq ▸ ((integrable_maxwellBoltzmann3D ρ U hθ).const_mul c).sub
    ((integrable_norm_sq_sub_mul_maxwellBoltzmann3D ρ U hθ).const_mul _)

/-- Gas mass density of `maxwellBoltzmann3D ρ U θ` equals `ρ` for `0 < θ`. -/
theorem gasDensity_maxwellBoltzmann3D (ρ : ℝ) (U : EuclideanSpace ℝ (Fin 3)) {θ : ℝ}
    (hθ : 0 < θ) : gasDensity (maxwellBoltzmann3D ρ U θ) = ρ := by
  rw [gasDensity_def]; simp_rw [maxwellBoltzmann3D_eq_const_mul_isotropicGaussianPDF hθ U]
  rw [integral_const_mul, integral_sub_right_eq (InformationTheory.isotropicGaussianPDF θ) U,
    InformationTheory.integral_isotropicGaussianPDF hθ, mul_one]
/-- Mean velocity of `maxwellBoltzmann3D ρ U θ` equals `U` for `ρ ≠ 0` and `0 < θ`. -/
theorem meanVel_maxwellBoltzmann3D {ρ θ : ℝ} (hρ : ρ ≠ 0) (hθ : 0 < θ)
    (U : EuclideanSpace ℝ (Fin 3)) : meanVel (maxwellBoltzmann3D ρ U θ) = U := by
  have hg1 : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      InformationTheory.isotropicGaussianPDF θ w • w) := by
    refine ((InformationTheory.integrable_isotropicGaussianPDF θ).add
      (InformationTheory.integrable_norm_sq_mul_isotropicGaussianPDF θ)).mono'
      (((InformationTheory.contDiff_isotropicGaussianPDF θ (k := 1)).continuous).smul
        continuous_id).aestronglyMeasurable (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only [Pi.add_apply]; rw [norm_smul, Real.norm_of_nonneg
      (InformationTheory.isotropicGaussianPDF_nonneg θ w)]
    nlinarith [sq_nonneg (‖w‖ - 1), InformationTheory.isotropicGaussianPDF_nonneg θ w]
  have htr : (∫ v : EuclideanSpace ℝ (Fin 3),
      InformationTheory.isotropicGaussianPDF θ (v - U) • v) =
      ∫ w : EuclideanSpace ℝ (Fin 3), InformationTheory.isotropicGaussianPDF θ w • w +
        InformationTheory.isotropicGaussianPDF θ w • U := by
    rw [← (measurePreserving_add_right volume U).integral_comp' (f := MeasurableEquiv.addRight U)
      (fun v ↦ InformationTheory.isotropicGaussianPDF θ (v - U) • v)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
      simp [MeasurableEquiv.addRight, smul_add])
  rw [show maxwellBoltzmann3D ρ U θ = fun v ↦
      ρ * InformationTheory.isotropicGaussianPDF θ (v - U) from
        funext (maxwellBoltzmann3D_eq_const_mul_isotropicGaussianPDF hθ U),
    meanVel_const_mul hρ, meanVel_def,
    gasDensity_def, integral_sub_right_eq (InformationTheory.isotropicGaussianPDF θ) U,
    InformationTheory.integral_isotropicGaussianPDF hθ, inv_one, one_smul, htr, integral_add hg1
      ((InformationTheory.integrable_isotropicGaussianPDF θ).smul_const U), integral_smul_const,
    ← InformationTheory.densityFirstMoment_def,
    InformationTheory.densityFirstMoment_isotropicGaussianPDF θ,
    InformationTheory.integral_isotropicGaussianPDF hθ, zero_add, one_smul]
/-- Temperature parameter `θ` of `maxwellBoltzmann3D ρ U θ` equals `θ` (`ρ ≠ 0, 0 < θ`). -/
theorem thetaParam_maxwellBoltzmann3D {ρ θ : ℝ} (hρ : ρ ≠ 0) (hθ : 0 < θ)
    (U : EuclideanSpace ℝ (Fin 3)) : thetaParam (maxwellBoltzmann3D ρ U θ) = θ := by
  rw [thetaParam_def, meanVel_maxwellBoltzmann3D hρ hθ U, gasDensity_maxwellBoltzmann3D ρ U hθ]
  simp_rw [maxwellBoltzmann3D_eq_const_mul_isotropicGaussianPDF hθ U,
    show ∀ v, ‖v - U‖ ^ 2 * (ρ * InformationTheory.isotropicGaussianPDF θ (v - U)) =
      ρ * (‖v - U‖ ^ 2 * InformationTheory.isotropicGaussianPDF θ (v - U)) from fun _ ↦ by ring]
  rw [integral_const_mul, integral_sub_right_eq
      (fun w ↦ ‖w‖ ^ 2 * InformationTheory.isotropicGaussianPDF θ w) U,
    ← InformationTheory.densitySecondMoment_def,
    InformationTheory.densitySecondMoment_isotropicGaussianPDF hθ, finrank_euclideanSpace_fin]
  norm_num; field_simp [hρ]
/-- Pressure tensor of `maxwellBoltzmann3D ρ U θ` equals `ρ * θ * δ_{ij}` (`ρ ≠ 0, 0 < θ`). -/
theorem pressureTensor_maxwellBoltzmann3D {ρ θ : ℝ} (hρ : ρ ≠ 0) (hθ : 0 < θ)
    (U : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    pressureTensor (maxwellBoltzmann3D ρ U θ) i j = if i = j then ρ * θ else 0 := by
  set s : ℝ := √θ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hθ; have hs_sq : s ^ 2 = θ := Real.sq_sqrt hθ.le
  have hscale : ∀ z : EuclideanSpace ℝ (Fin 3),
      InformationTheory.isotropicGaussianPDF θ (s • z) = s⁻¹ ^ 3 * stdGaussian3D z := fun z ↦ by
    rw [InformationTheory.isotropicGaussianPDF_apply hθ, finrank_euclideanSpace_fin,
      stdGaussian3D_def, norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow, ← hs_sq,
      show -((3 : ℕ) : ℝ) / 2 = -(3 : ℝ) / 2 by norm_num,
      show (2 * Real.pi * s ^ 2) ^ (-(3 : ℝ) / 2) = s⁻¹ ^ 3 * (2 * Real.pi) ^ (-(3 / 2 : ℝ)) by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast s 2,
          ← Real.rpow_mul hs_pos.le, show ((2 : ℕ) : ℝ) * (-(3 : ℝ) / 2) = -((3 : ℕ) : ℝ) by
            norm_num, Real.rpow_neg hs_pos.le, Real.rpow_natCast, inv_pow]; norm_num [mul_comm],
      show -(s ^ 2 * ‖z‖ ^ 2) / (2 * s ^ 2) = -(‖z‖ ^ 2) / 2 by field_simp [hs_pos.ne']]; ring
  have hcov : ∫ w : EuclideanSpace ℝ (Fin 3),
      w i * w j * InformationTheory.isotropicGaussianPDF θ w = θ * if i = j then 1 else 0 := by
    have h1 := Measure.integral_comp_smul_of_nonneg volume
      (fun w : EuclideanSpace ℝ (Fin 3) ↦ w i * w j * InformationTheory.isotropicGaussianPDF θ w)
      s (hR := hs_pos.le)
    simp only [finrank_euclideanSpace_fin, smul_eq_mul, PiLp.smul_apply, hscale] at h1
    rw [show (fun z : EuclideanSpace ℝ (Fin 3) ↦
          s * z i * (s * z j) * (s⁻¹ ^ 3 * stdGaussian3D z)) =
        fun z ↦ (s ^ 2 * s⁻¹ ^ 3) * (z i * z j * stdGaussian3D z) from funext fun _ ↦ by ring,
      integral_const_mul] at h1
    have hpt := pressureTensor_stdGaussian3D i j
    rw [pressureTensor_def, meanVel_stdGaussian3D] at hpt; simp only [sub_zero] at hpt
    rw [hpt, hs_sq, ← inv_pow, mul_comm θ (s⁻¹ ^ 3), mul_assoc] at h1
    exact (mul_left_cancel₀ (pow_ne_zero 3 (inv_ne_zero hs_pos.ne')) h1).symm
  rw [pressureTensor_def, meanVel_maxwellBoltzmann3D hρ hθ U]
  simp_rw [maxwellBoltzmann3D_eq_const_mul_isotropicGaussianPDF hθ U,
    show ∀ v, (v - U) i * (v - U) j * (ρ * InformationTheory.isotropicGaussianPDF θ (v - U)) =
      ρ * ((v - U) i * (v - U) j * InformationTheory.isotropicGaussianPDF θ (v - U)) from
        fun _ ↦ by ring]
  rw [integral_const_mul, integral_sub_right_eq
    (fun w ↦ w i * w j * InformationTheory.isotropicGaussianPDF θ w) U, hcov]; split_ifs <;> simp
/-- Scalar pressure of `maxwellBoltzmann3D ρ U θ` equals `ρ * θ` (`ρ ≠ 0, 0 < θ`). -/
theorem scalarPressure_maxwellBoltzmann3D {ρ θ : ℝ} (hρ : ρ ≠ 0) (hθ : 0 < θ)
    (U : EuclideanSpace ℝ (Fin 3)) : scalarPressure (maxwellBoltzmann3D ρ U θ) = ρ * θ := by
  rw [scalarPressure_eq_gasDensity_mul_thetaParam (by simp [gasDensity_maxwellBoltzmann3D, hθ, hρ]),
    gasDensity_maxwellBoltzmann3D ρ U hθ, thetaParam_maxwellBoltzmann3D hρ hθ U]
/-- Stress tensor of `maxwellBoltzmann3D ρ U θ` vanishes identically (`ρ ≠ 0, 0 < θ`). -/
theorem stressTensor_maxwellBoltzmann3D {ρ θ : ℝ} (hρ : ρ ≠ 0) (hθ : 0 < θ)
    (U : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    stressTensor (maxwellBoltzmann3D ρ U θ) i j = 0 := by
  rw [stressTensor_def, pressureTensor_maxwellBoltzmann3D hρ hθ U i j,
    scalarPressure_maxwellBoltzmann3D hρ hθ U, sub_self]
/-- Heat-flux vector of `maxwellBoltzmann3D ρ U θ` vanishes identically (`ρ ≠ 0, 0 < θ`). -/
theorem heatFlux_maxwellBoltzmann3D {ρ θ : ℝ} (hρ : ρ ≠ 0) (hθ : 0 < θ)
    (U : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : heatFlux (maxwellBoltzmann3D ρ U θ) i = 0 := by
  let g : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun w ↦ w i * ‖w‖ ^ 2 * (ρ * InformationTheory.isotropicGaussianPDF θ w)
  have hodd : ∫ v, g v = 0 := by
    let e := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 3))
    have hneg : ∫ v, g v = -(∫ v, g v) := by
      conv_lhs => rw [← e.measurePreserving.integral_comp' (f := e.toMeasurableEquiv) g]
      exact (integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
        simp [e, g, InformationTheory.isotropicGaussianPDF_neg θ w])).trans (integral_neg g)
    linarith
  rw [heatFlux_def, meanVel_maxwellBoltzmann3D hρ hθ U]
  simp_rw [maxwellBoltzmann3D_eq_const_mul_isotropicGaussianPDF hθ U]
  rw [integral_sub_right_eq g U, hodd, zero_div]

/-- Boltzmann H-functional `H[f] = ∫ v, f v * log (f v)`. -/
noncomputable def entropyFunctional (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ v, f v * Real.log (f v)
theorem entropyFunctional_def :
    entropyFunctional = fun f : EuclideanSpace ℝ (Fin 3) → ℝ ↦ ∫ v, f v * Real.log (f v) := by rfl
@[simp, grind =] theorem entropyFunctional_apply (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    entropyFunctional f = ∫ v, f v * Real.log (f v) := by rfl
/-- Exact sign relation `H[f] = -h(f)` with `InformationTheory.shannonDiffEntropy`. -/
theorem entropyFunctional_eq_neg_shannonDiffEntropy (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    entropyFunctional f = -InformationTheory.shannonDiffEntropy f := by
  rw [entropyFunctional_apply, InformationTheory.shannonDiffEntropy_def, neg_neg]

private lemma entropy_gap_data {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (U : EuclideanSpace ℝ (Fin 3))
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_nn : ∀ v, 0 ≤ f v) (hgas : gasDensity f = ρ)
    (hmean : meanVel f = U) (htheta : thetaParam f = θ)
    (hlog : Integrable (fun v ↦ f v * Real.log (f v))) (hm2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v)) :
    let f₀ := maxwellBoltzmann3D ρ U θ
    let D := fun v ↦ f v * Real.log (f v) - f₀ v * Real.log (f₀ v) -
      (f v - f₀ v) * (Real.log (f₀ v) + 1)
    Integrable D ∧ (∫ v, D v = entropyFunctional f - entropyFunctional f₀) ∧ (∀ v, 0 ≤ D v) := by
  intro f₀ D
  have hf_int : Integrable f := by
    by_contra hnot; have h0 := integral_undef hnot; rw [← gasDensity_def, hgas] at h0; linarith
  have hmul0 : ∀ {g : EuclideanSpace ℝ (Fin 3) → ℝ}, Integrable g →
      Integrable (fun v ↦ ‖v - U‖ ^ 2 * g v) → gasDensity g = ρ → meanVel g = U →
      thetaParam g = θ → Integrable (fun v ↦ g v * Real.log (f₀ v)) ∧
        ∫ v, g v * Real.log (f₀ v) = Real.log (ρ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2)) * ρ -
          (2 * θ)⁻¹ * (3 * ρ * θ) := fun {g} hg_int hgm2_int hgg hgm hgt ↦ by
    have hlog0 : ∀ v, g v * Real.log (f₀ v) =
        Real.log (ρ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2)) * g v -
          (2 * θ)⁻¹ * (‖v - U‖ ^ 2 * g v) := fun v ↦ by
      simp only [f₀, maxwellBoltzmann3D_apply]
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]; ring
    have hm2v : ∫ v, ‖v - U‖ ^ 2 * g v = 3 * ρ * θ := by
      rw [thetaParam_def, hgm, hgg, div_eq_iff (by positivity)] at hgt; linarith
    refine ⟨by simp_rw [hlog0]; exact (hg_int.const_mul _).sub (hgm2_int.const_mul _), by
      simp_rw [hlog0]; rw [integral_sub (hg_int.const_mul _) (hgm2_int.const_mul _),
        integral_const_mul, integral_const_mul, ← gasDensity_def, hgg, hm2v]⟩
  obtain ⟨hf_log0_int, hf_log0_val⟩ := hmul0 hf_int (integrable_norm_sq_sub_of_integrable U
    hf_int hm2) hgas hmean htheta
  obtain ⟨_, hf0_log_val⟩ := hmul0 (integrable_maxwellBoltzmann3D ρ U hθ)
    (integrable_norm_sq_sub_mul_maxwellBoltzmann3D ρ U hθ) (gasDensity_maxwellBoltzmann3D ρ U hθ)
    (meanVel_maxwellBoltzmann3D hρ.ne' hθ U) (thetaParam_maxwellBoltzmann3D hρ.ne' hθ U)
  have hD_eq : D = fun v ↦ (f v * Real.log (f v) - f v * Real.log (f₀ v)) - (f v - f₀ v) :=
    funext fun v ↦ by dsimp only [D]; ring
  refine ⟨hD_eq ▸ integrable_fun_sub (integrable_fun_sub hlog hf_log0_int)
    (integrable_fun_sub hf_int (integrable_maxwellBoltzmann3D ρ U hθ)), ?_, fun v ↦
    (sq_nonneg _).trans (TauCeti.sq_sqrt_sub_sqrt_le_mul_log_sub_mul_log_sub
      (maxwellBoltzmann3D_pos hρ hθ U v) (hf_nn v))⟩
  rw [hD_eq]; dsimp only
  rw [integral_sub (integrable_fun_sub hlog hf_log0_int)
      (integrable_fun_sub hf_int (integrable_maxwellBoltzmann3D ρ U hθ)),
    integral_sub hlog hf_log0_int, integral_sub hf_int (integrable_maxwellBoltzmann3D ρ U hθ),
    ← gasDensity_def f, ← gasDensity_def f₀, hgas, gasDensity_maxwellBoltzmann3D ρ U hθ,
    entropyFunctional_apply, entropyFunctional_apply, hf_log0_val, hf0_log_val]; ring

/-- **Boltzmann H-theorem equilibrium minimum**: `maxwellBoltzmann3D ρ U θ` minimizes
`entropyFunctional` among nonnegative densities with matching `(ρ, U, θ)`. -/
theorem entropyFunctional_maxwellBoltzmann3D_le {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    (U : EuclideanSpace ℝ (Fin 3)) {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_nn : ∀ v, 0 ≤ f v)
    (hgas : gasDensity f = ρ) (hmean : meanVel f = U) (htheta : thetaParam f = θ)
    (hlog : Integrable (fun v ↦ f v * Real.log (f v)))
    (hm2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v)) :
    entropyFunctional (maxwellBoltzmann3D ρ U θ) ≤ entropyFunctional f := by
  obtain ⟨_, hD_eq, hD_nn⟩ := entropy_gap_data hρ hθ U hf_nn hgas hmean htheta hlog hm2
  have hnn : 0 ≤ ∫ v, f v * Real.log (f v) -
      maxwellBoltzmann3D ρ U θ v * Real.log (maxwellBoltzmann3D ρ U θ v) -
      (f v - maxwellBoltzmann3D ρ U θ v) * (Real.log (maxwellBoltzmann3D ρ U θ v) + 1) :=
    integral_nonneg fun v ↦ hD_nn v
  linarith

/-- **Equality characterization for the Boltzmann H-theorem**: equality holds iff
`f =ᵐ[volume] maxwellBoltzmann3D ρ U θ`. -/
theorem entropyFunctional_eq_maxwellBoltzmann3D_iff {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    (U : EuclideanSpace ℝ (Fin 3)) {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_nn : ∀ v, 0 ≤ f v)
    (hgas : gasDensity f = ρ) (hmean : meanVel f = U) (htheta : thetaParam f = θ)
    (hlog : Integrable (fun v ↦ f v * Real.log (f v)))
    (hm2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v)) :
    entropyFunctional f = entropyFunctional (maxwellBoltzmann3D ρ U θ) ↔
      f =ᵐ[volume] maxwellBoltzmann3D ρ U θ := by
  set f₀ := maxwellBoltzmann3D ρ U θ; refine ⟨fun heq ↦ ?_, fun hae ↦ ?_⟩
  · obtain ⟨hD_int, hD_eq, hD_nn⟩ := entropy_gap_data hρ hθ U hf_nn hgas hmean htheta hlog hm2
    refine ((integral_eq_zero_iff_of_nonneg hD_nn hD_int).mp (by linarith)).mono fun v hv ↦ ?_
    have hle0 : (√(f v) - √(f₀ v)) ^ 2 ≤ 0 := (TauCeti.sq_sqrt_sub_sqrt_le_mul_log_sub_mul_log_sub
      (maxwellBoltzmann3D_pos hρ hθ U v) (hf_nn v)).trans_eq hv
    exact (Real.sqrt_inj (hf_nn v) (maxwellBoltzmann3D_pos hρ hθ U v).le).mp
      (sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _))))
  · simp only [entropyFunctional_apply]
    exact integral_congr_ae (hae.mono fun v hv ↦ by simp [hv])
end MaxwellBoltzmannAndEntropy

/-! ### 2. Relative Fisher information, 3D integration by parts, and FP entropy dissipation -/

section FisherAndIBP
/-- Relative Fisher information `I(f | f₀) = ∫ v, ‖∇_v log (f / f₀)‖² * f(v)`. -/
noncomputable def fisherInfoRel (f f₀ : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ v, (∑ i : Fin 3, coordPartial i (fun w ↦ Real.log (f w / f₀ w)) v ^ 2) * f v
theorem fisherInfoRel_def : fisherInfoRel = fun f f₀ : EuclideanSpace ℝ (Fin 3) → ℝ ↦
    ∫ v, (∑ i : Fin 3, coordPartial i (fun w ↦ Real.log (f w / f₀ w)) v ^ 2) * f v := by rfl
@[simp, grind =] theorem fisherInfoRel_apply (f f₀ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    fisherInfoRel f f₀ =
      ∫ v, (∑ i : Fin 3, coordPartial i (fun w ↦ Real.log (f w / f₀ w)) v ^ 2) * f v := by rfl
/-- Pointwise agreement `coordPartial i g v = (∇ g v) i`. -/
theorem coordPartial_eq_gradient_apply (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : coordPartial i g v = (∇ g v) i := by
  simp [coordPartial_apply, ← inner_gradient_left, EuclideanSpace.inner_single_right]
/-- Euclidean identity `∑ i, (∂_{v_i} g v)² = ‖fderiv ℝ g v‖²`. -/
theorem sum_sq_coordPartial_eq_norm_sq_fderiv (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin 3, coordPartial i g v ^ 2) = ‖fderiv ℝ g v‖ ^ 2 := by
  simp_rw [coordPartial_eq_gradient_apply, ← EuclideanSpace.real_norm_sq_eq]
  rw [gradient, LinearIsometryEquiv.norm_map]
/-- Gradient-norm identity `∑ i, (∂_{v_i} g v)² = ‖∇ g v‖²`. -/
theorem sum_sq_coordPartial_eq_norm_sq_gradient (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : (∑ i : Fin 3, coordPartial i g v ^ 2) = ‖∇ g v‖ ^ 2 := by
  simp_rw [coordPartial_eq_gradient_apply, ← EuclideanSpace.real_norm_sq_eq]
/-- Expresses `fisherInfoRel f f₀` via the Euclidean gradient norm squared `‖∇ log(f / f₀)‖²`. -/
theorem fisherInfoRel_eq_integral_norm_sq_gradient (f f₀ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    fisherInfoRel f f₀ = ∫ v, ‖∇ (fun w ↦ Real.log (f w / f₀ w)) v‖ ^ 2 * f v := by
  simp only [fisherInfoRel_apply, sum_sq_coordPartial_eq_norm_sq_gradient]
/-- Taking `f₀ ≡ 1` recovers `InformationTheory.densityFisherInfo f`. -/
theorem fisherInfoRel_one_eq_densityFisherInfo (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    fisherInfoRel f (fun _ ↦ 1) = InformationTheory.densityFisherInfo f := by
  rw [fisherInfoRel_apply, InformationTheory.fisherInfo_apply]; congr 1; funext v
  simp only [div_one, sum_sq_coordPartial_eq_norm_sq_fderiv, mul_comm]
/-- Nonnegativity of `fisherInfoRel f f₀` for any nonnegative `f`. -/
theorem fisherInfoRel_nonneg {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ∀ v, 0 ≤ f v)
    (f₀ : EuclideanSpace ℝ (Fin 3) → ℝ) : 0 ≤ fisherInfoRel f f₀ :=
  integral_nonneg fun v ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hf v)
/-- Vanishing of `fisherInfoRel f f` for any `f`. -/
theorem fisherInfoRel_self_eq_zero (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    fisherInfoRel f f = 0 := by simp [fisherInfoRel_apply]

/-- **Definiteness of relative Fisher information**: `fisherInfoRel f f₀ = 0 ↔ f = f₀`. -/
theorem fisherInfoRel_eq_zero_iff {f f₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_c1 : ContDiff ℝ 1 f) (hf₀_c1 : ContDiff ℝ 1 f₀) (hf_pos : ∀ v, 0 < f v)
    (hf₀_pos : ∀ v, 0 < f₀ v) (hf₀_int : Integrable f₀) (hgas : gasDensity f = gasDensity f₀)
    (hint : Integrable
      (fun v ↦ (∑ i : Fin 3, coordPartial i (fun w ↦ Real.log (f w / f₀ w)) v ^ 2) * f v)) :
    fisherInfoRel f f₀ = 0 ↔ f = f₀ := by
  refine ⟨fun h0 ↦ ?_, fun heq ↦ heq ▸ fisherInfoRel_self_eq_zero f₀⟩
  set g : EuclideanSpace ℝ (Fin 3) → ℝ := fun w ↦ Real.log (f w / f₀ w)
  have hg_c1 : ContDiff ℝ 1 g := (hf_c1.div hf₀_c1 fun w ↦ (hf₀_pos w).ne').log
    fun w ↦ (div_pos (hf_pos w) (hf₀_pos w)).ne'
  have hae0 := (integral_eq_zero_iff_of_nonneg
    (fun v ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hf_pos v).le) hint).mp h0
  have hfd_eq : fderiv ℝ g = 0 :=
    ((hg_c1.continuous_fderiv one_ne_zero).ae_eq_iff_eq volume continuous_zero).mp <|
      hae0.mono fun v hv ↦ by
        have hz := (mul_eq_zero.mp hv).resolve_right (hf_pos v).ne'
        rw [sum_sq_coordPartial_eq_norm_sq_fderiv] at hz
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  have hconst := is_const_of_fderiv_eq_zero (hg_c1.differentiable one_ne_zero) (congrFun hfd_eq)
  set c : ℝ := Real.exp (g 0)
  have hfc : ∀ v, f v = c * f₀ v := fun v ↦ (div_eq_iff (hf₀_pos v).ne').mp <| by
    simpa [g, Real.exp_log (div_pos (hf_pos v) (hf₀_pos v))] using congrArg Real.exp (hconst v 0)
  have hc1 : c = 1 := mul_right_cancel₀ (gasDensity_pos_of_pos hf₀_pos hf₀_int).ne' <| by
    have hgd : gasDensity f = c * gasDensity f₀ := by
      simp_rw [gasDensity_def, hfc, integral_const_mul]
    linarith [hgd, hgas]
  exact funext fun v ↦ by rw [hfc v, hc1, one_mul]

/-- **Genuine 3D integration by parts for coordinate partial derivatives** via Fubini + 1D FTC. -/
theorem integral_coordPartial_eq_zero {g : EuclideanSpace ℝ (Fin 3) → ℝ} (i : Fin 3)
    (hg_diff : Differentiable ℝ g) (hg_int : Integrable g)
    (hg'_int : Integrable (coordPartial i g)) :
    ∫ v : EuclideanSpace ℝ (Fin 3), coordPartial i g v = 0 := by
  let e : ℝ × (Fin 2 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i).symm).trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  have he : MeasurePreserving e (volume.prod volume) volume := by
    rw [← Measure.volume_eq_prod]; exact (PiLp.volume_preserving_toLp (Fin 3)).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i).symm _)
  have hg_comp := (he.integrable_comp_emb e.measurableEmbedding).mpr hg_int
  have hg'_comp := (he.integrable_comp_emb e.measurableEmbedding).mpr hg'_int
  have hline : ∀ᵐ y : Fin 2 → ℝ ∂volume, ∫ t : ℝ, coordPartial i g (e (t, y)) = 0 := by
    filter_upwards [((integrable_prod_iff' hg_comp.aestronglyMeasurable).mp hg_comp).1,
      ((integrable_prod_iff' hg'_comp.aestronglyMeasurable).mp hg'_comp).1] with y hy0 hy1
    refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun t ↦ g (e (t, y)))
      (f' := fun t ↦ coordPartial i g (e (t, y))) (fun t ↦ ?_) hy1 hy0
    have heq : (fun s : ℝ ↦ e (s, y)) = fun s ↦ WithLp.toLp 2
        (i.insertNth (α := fun _ ↦ ℝ) 0 y) + s • EuclideanSpace.single i (1 : ℝ) :=
      funext fun s ↦ by
        ext j; change i.insertNth (α := fun _ ↦ ℝ) s y j = _
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
        by_cases hj : j = i
        · subst hj; simp
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; simp
    have hcurve : HasDerivAt (fun s : ℝ ↦ e (s, y)) (EuclideanSpace.single i (1 : ℝ)) t := by
      rw [heq]; simpa using ((hasDerivAt_id t).smul_const
        (EuclideanSpace.single i (1 : ℝ))).const_add (WithLp.toLp 2
          (i.insertNth (α := fun _ ↦ ℝ) 0 y))
    simpa only [Function.comp_def, coordPartial_apply] using
      (hg_diff (e (t, y))).hasFDerivAt.comp_hasDerivAt t hcurve
  rw [← he.integral_comp' (f := e) (coordPartial i g)]
  change ∫ x : ℝ × (Fin 2 → ℝ), (coordPartial i g ∘ e) x ∂(volume.prod volume) = 0
  rw [integral_prod_symm _ hg'_comp]
  exact integral_eq_zero_of_ae (hline.mono fun y hy ↦ by simpa [Function.comp_def] using hy)

/-- **3D divergence theorem (zero boundary integral)**: `∫ v, vecDiv F v = 0`. -/
theorem integral_vecDiv_eq_zero {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF_diff : Differentiable ℝ F) (hF_int : Integrable F)
    (hdiv_int : ∀ i : Fin 3, Integrable (coordPartial i (fun w ↦ F w i))) :
    ∫ v : EuclideanSpace ℝ (Fin 3), vecDiv F v = 0 := by
  simp_rw [vecDiv_apply]; rw [integral_finsetSum Finset.univ fun i _ ↦ hdiv_int i]
  exact Finset.sum_eq_zero fun i _ ↦ integral_coordPartial_eq_zero i
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.comp hF_diff)
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hF_int) (hdiv_int i)

/-- Fokker–Planck entropy production functional `∫ v, S^{FP}[f](v) * (1 + log f(v))`. -/
noncomputable def fpEntropyProduction (A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (D : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ v, fpOperator A (fun _ ↦ D) f v * (1 + Real.log (f v))
theorem fpEntropyProduction_def : fpEntropyProduction = fun A D f ↦
    ∫ v, fpOperator A (fun _ ↦ D) f v * (1 + Real.log (f v)) := by rfl
@[simp, grind =] theorem fpEntropyProduction_apply
    (A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (D : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    fpEntropyProduction A D f = ∫ v, fpOperator A (fun _ ↦ D) f v * (1 + Real.log (f v)) := by rfl

private lemma coordPartial_log {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ∀ w, 0 < f w)
    (hfd : Differentiable ℝ f) (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    coordPartial i (fun w ↦ Real.log (f w)) v = (f v)⁻¹ * coordPartial i f v := by
  rw [coordPartial_apply, ((hfd v).hasFDerivAt.log (hf v).ne').fderiv, smul_apply, smul_eq_mul,
    coordPartial_apply]
private lemma diff_coordPartial_of_contDiff2 {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ContDiff ℝ 2 f) (i : Fin 3) : Differentiable ℝ (coordPartial i f) := by
  have hfd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero
  simpa [coordPartial_def] using hfd.clm_apply (differentiable_const (EuclideanSpace.single i 1))

/-- **Fokker–Planck entropy dissipation identity**. -/
theorem fpEntropyProduction_eq {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {D : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_c2 : ContDiff ℝ 2 f) (hf_pos : ∀ v, 0 < f v)
    (hA_c1 : ContDiff ℝ 1 A)
    (hFA_int : ∀ i : Fin 3, Integrable (fun w ↦ f w * Real.log (f w) * A w i))
    (hdFA_int : ∀ i : Fin 3, Integrable (coordPartial i (fun w ↦ f w * Real.log (f w) * A w i)))
    (hfg_int : ∀ i : Fin 3, Integrable (fun w ↦ (1 + Real.log (f w)) * coordPartial i f w))
    (hdfg_int : ∀ i : Fin 3,
      Integrable (coordPartial i (fun w ↦ (1 + Real.log (f w)) * coordPartial i f w)))
    (hrhs_int : Integrable (fun v ↦
      (-vecDiv A v - D * ∑ i : Fin 3, coordPartial i (fun w ↦ Real.log (f w)) v ^ 2) * f v)) :
    fpEntropyProduction A D f = ∫ v,
      (-vecDiv A v - D * ∑ i : Fin 3, coordPartial i (fun w ↦ Real.log (f w)) v ^ 2) * f v := by
  have hf_diff := (hf_c2.of_le (by norm_num)).differentiable one_ne_zero
  have hA_diff := hA_c1.differentiable one_ne_zero
  have hlog_diff : Differentiable ℝ (fun w ↦ Real.log (f w)) :=
    fun v ↦ (hf_diff v).log (hf_pos v).ne'
  have hmul_log_diff := hf_diff.fun_mul hlog_diff
  have hpt : ∀ v, fpOperator A (fun _ ↦ D) f v * (1 + Real.log (f v)) =
      ((-vecDiv A v - D * ∑ i : Fin 3, coordPartial i (fun w ↦ Real.log (f w)) v ^ 2) * f v -
        ∑ i : Fin 3, coordPartial i (fun w ↦ f w * Real.log (f w) * A w i) v) + D *
          ∑ i : Fin 3, coordPartial i (fun w ↦ (1 + Real.log (f w)) * coordPartial i f w) v := by
    intro v
    have hdrift : ∀ i, coordPartial i (fun w ↦ (f w • A w) i) v * (1 + Real.log (f v)) =
        coordPartial i (fun w ↦ f w * Real.log (f w) * A w i) v +
          coordPartial i (fun w ↦ A w i) v * f v := fun i ↦ by
      have hAi : DifferentiableAt ℝ (fun w ↦ A w i) v :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp v (hA_diff v)
      have hml : coordPartial i (fun w ↦ f w * Real.log (f w)) v =
          coordPartial i f v * (1 + Real.log (f v)) := by
        rw [coordPartial_mul i (hf_diff v) ((hf_diff v).log (hf_pos v).ne'),
          coordPartial_log hf_pos hf_diff i v, ← mul_assoc, mul_inv_cancel₀ (hf_pos v).ne', one_mul]
        ring
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [coordPartial_mul i (hf_diff v) hAi, coordPartial_mul i (hmul_log_diff v) hAi, hml]; ring
    have hdiff_pt : ∀ i, coordPartial i (coordPartial i f) v * (1 + Real.log (f v)) =
        coordPartial i (fun w ↦ (1 + Real.log (f w)) * coordPartial i f w) v -
          coordPartial i (fun w ↦ Real.log (f w)) v ^ 2 * f v := fun i ↦ by
      have h1 := coordPartial_mul i ((differentiableAt_const (1 : ℝ)).fun_add (hlog_diff v))
        (diff_coordPartial_of_contDiff2 hf_c2 i v)
      rw [coordPartial_add i (differentiableAt_const (1 : ℝ)) (hlog_diff v), coordPartial_const,
        zero_add, coordPartial_log hf_pos hf_diff] at h1
      rw [h1, coordPartial_log hf_pos hf_diff]; field_simp [(hf_pos v).ne']; ring
    have hsum1 : -(∑ i : Fin 3, coordPartial i (fun w ↦ (f w • A w) i) v) * (1 + Real.log (f v)) =
        -(∑ i : Fin 3, coordPartial i (fun w ↦ f w * Real.log (f w) * A w i) v) -
          vecDiv A v * f v := by
      rw [neg_mul, Finset.sum_mul]
      simp_rw [hdrift, Finset.sum_add_distrib, ← Finset.sum_mul, ← vecDiv_apply]; ring
    have hsum2 : (D * ∑ i : Fin 3, coordPartial i (coordPartial i f) v) * (1 + Real.log (f v)) =
        D * ∑ i : Fin 3, coordPartial i (fun w ↦ (1 + Real.log (f w)) * coordPartial i f w) v -
          D * (∑ i : Fin 3, coordPartial i (fun w ↦ Real.log (f w)) v ^ 2) * f v := by
      rw [mul_assoc, Finset.sum_mul]; simp_rw [hdiff_pt, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    rw [fpOperator_const_diff, vecDiv_apply, vecLaplacian_apply, add_mul, hsum1, hsum2]; ring
  have hibp1 : (∑ i : Fin 3, ∫ v, coordPartial i (fun w ↦ f w * Real.log (f w) * A w i) v) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ integral_coordPartial_eq_zero i
      (hmul_log_diff.fun_mul ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.comp hA_diff))
      (hFA_int i) (hdFA_int i)
  have hibp2 : (∑ i : Fin 3,
      ∫ v, coordPartial i (fun w ↦ (1 + Real.log (f w)) * coordPartial i f w) v) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ integral_coordPartial_eq_zero i
      (((differentiable_const (1 : ℝ)).fun_add hlog_diff).fun_mul
        (diff_coordPartial_of_contDiff2 hf_c2 i)) (hfg_int i) (hdfg_int i)
  have hint1 := integrable_finsetSum Finset.univ fun i _ ↦ hdFA_int i
  have hint2 := (integrable_finsetSum Finset.univ fun i _ ↦ hdfg_int i).const_mul D
  rw [fpEntropyProduction_apply]; simp_rw [hpt]
  rw [integral_add (integrable_fun_sub hrhs_int hint1) hint2, integral_sub hrhs_int hint1,
    integral_finsetSum Finset.univ (fun i _ ↦ hdFA_int i), hibp1, sub_zero, integral_const_mul,
    integral_finsetSum Finset.univ (fun i _ ↦ hdfg_int i), hibp2, mul_zero, add_zero]

/-- **Time-derivative link for the H-functional**: `d/dt H[f(t)] = fpEntropyProduction`. -/
theorem hasDerivAt_entropyFunctional {f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {A : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {D : ℝ → ℝ}
    {t : ℝ} {s : Set ℝ} (hs : s ∈ nhds t) (hf_meas : ∀ r ∈ s, Measurable (f r))
    (hf_pos : ∀ r ∈ s, ∀ v, 0 < f r v) (hF_int : Integrable (fun v ↦ f t v * Real.log (f t v)))
    (hF'_meas : AEStronglyMeasurable
      (fun v ↦ fpOperator (A t) (fun _ ↦ D t) (f t) v * (1 + Real.log (f t v))))
    {bound : EuclideanSpace ℝ (Fin 3) → ℝ} (hbound_int : Integrable bound)
    (hbound : ∀ᵐ v ∂volume, ∀ r ∈ s,
      ‖fpOperator (A r) (fun _ ↦ D r) (f r) v * (1 + Real.log (f r v))‖ ≤ bound v)
    (hsolve : ∀ v, ∀ r ∈ s,
      HasDerivAt (fun y ↦ f y v) (fpOperator (A r) (fun _ ↦ D r) (f r) v) r) :
    HasDerivAt (fun r ↦ entropyFunctional (f r)) (fpEntropyProduction (A t) (D t) (f t)) t := by
  have hF_meas : ∀ᶠ r in nhds t, AEStronglyMeasurable (fun v ↦ f r v * Real.log (f r v)) volume :=
    Filter.eventually_of_mem hs fun r hr ↦
      ((hf_meas r hr).mul (hf_meas r hr).log).aestronglyMeasurable
  have hdiff : ∀ᵐ v ∂volume, ∀ r ∈ s, HasDerivAt (fun y ↦ f y v * Real.log (f y v))
      (fpOperator (A r) (fun _ ↦ D r) (f r) v * (1 + Real.log (f r v))) r :=
    Filter.Eventually.of_forall fun v r hr ↦ by
      have h1 := hsolve v r hr
      have h3 := h1.mul ((hasDerivAt_log (hf_pos r hr v).ne').comp r h1)
      simp only [Function.comp_def] at h3; convert h3 using 1; field_simp [(hf_pos r hr v).ne']
      ring
  simpa [entropyFunctional_def, fpEntropyProduction_def] using
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas hbound
      hbound_int hdiff).2

private lemma coordPartial_comp_sub (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (U v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    coordPartial i (fun w ↦ g (w - U)) v = coordPartial i g (v - U) := by
  by_cases hg : DifferentiableAt ℝ g (v - U)
  · have hc : HasFDerivAt (fun w ↦ g (w - U))
        ((fderiv ℝ g (v - U)).comp (ContinuousLinearMap.id ℝ _)) v :=
      hg.hasFDerivAt.comp v ((hasFDerivAt_id v).sub_const U)
    rw [coordPartial_apply, hc.fderiv, ContinuousLinearMap.comp_id, coordPartial_apply]
  · have hnd : ¬ DifferentiableAt ℝ (fun w ↦ g (w - U)) v := fun h ↦ hg <| by
      have h' : DifferentiableAt ℝ (fun w ↦ g (w - U)) ((v - U) + U) := by simpa using h
      simpa [Function.comp_def, add_sub_cancel_right] using
        DifferentiableAt.comp (v - U) h' ((differentiableAt_id (𝕜 := ℝ)).add_const U)
    simp [coordPartial_apply, fderiv_zero_of_not_differentiableAt hg,
      fderiv_zero_of_not_differentiableAt hnd]

/-- Bridges `-(θ / τ) * fisherInfoRel f (maxwellBoltzmann3D ρ U θ)` to the score-norm form. -/
theorem fisherInfoRel_maxwellBoltzmann3D_eq {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (τ : ℝ)
    (U : EuclideanSpace ℝ (Fin 3)) {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_c1 : ContDiff ℝ 1 f)
    (hf_pos : ∀ v, 0 < f v) (hf_int : Integrable f) (hmean : meanVel f = U)
    (htheta : thetaParam f = θ) (hm2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hI_int : Integrable
      (fun v ↦ (∑ i : Fin 3, coordPartial i (fun w ↦ Real.log (f w)) v ^ 2) * f v)) :
    -(θ / τ) * fisherInfoRel f (maxwellBoltzmann3D ρ U θ) = (3 * τ⁻¹) * gasDensity f -
      (θ / τ) * ∫ v, (∑ i : Fin 3, coordPartial i (fun w ↦ Real.log (f w)) v ^ 2) * f v := by
  set f₀ := maxwellBoltzmann3D ρ U θ; have hf_diff := hf_c1.differentiable one_ne_zero
  have hf₀_diff := (contDiff_maxwellBoltzmann3D ρ U hθ (m := 1)).differentiable one_ne_zero
  have hlog_diff : Differentiable ℝ (fun w ↦ Real.log (f w)) :=
    fun v ↦ (hf_diff v).log (hf_pos v).ne'
  have hm2U := integrable_norm_sq_sub_of_integrable U hf_int hm2
  have hxf_int : ∀ i : Fin 3, Integrable (fun v ↦ (v i - U i) * f v) := fun i ↦ by
    refine (hf_int.fun_add hm2U).mono' ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub
      continuous_const).aestronglyMeasurable).mul hf_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun v ↦ ?_)
    have hc : |v i - U i| ≤ ‖v - U‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - U) i
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hf_pos v)]
    nlinarith [sq_nonneg (‖v - U‖ - 1), norm_nonneg (v - U), (hf_pos v).le]
  have hxd_int : ∀ i : Fin 3, Integrable (fun v ↦ (v i - U i) * coordPartial i f v) := fun i ↦ by
    refine ((hm2U.fun_add hI_int).div_const 2).mono' (Continuous.aestronglyMeasurable (by
      simp_rw [coordPartial_def]; exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub
        continuous_const).mul ((hf_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const)))
      (Filter.Eventually.of_forall fun v ↦ ?_)
    have hrew : (v i - U i) * coordPartial i f v =
        ((v i - U i) * coordPartial i (fun w ↦ Real.log (f w)) v) * f v := by
      rw [coordPartial_log hf_pos hf_diff]; field_simp [(hf_pos v).ne']
    have hcs : |v i - U i| ≤ ‖v - U‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - U) i
    have hle := Finset.single_le_sum (fun j _ ↦
      sq_nonneg (coordPartial j (fun w ↦ Real.log (f w)) v)) (Finset.mem_univ i)
    rw [Real.norm_eq_abs, hrew, abs_mul, abs_mul, abs_of_pos (hf_pos v)]
    nlinarith [sq_nonneg (|v i - U i| - |coordPartial i (fun w ↦ Real.log (f w)) v|),
      sq_abs (v i - U i), sq_abs (coordPartial i (fun w ↦ Real.log (f w)) v),
      mul_self_le_mul_self (abs_nonneg _) hcs, (hf_pos v).le]
  have hibp : ∀ i : Fin 3, ∫ v, (v i - U i) * coordPartial i f v = -gasDensity f := fun i ↦ by
    have hlin : Differentiable ℝ (fun w : EuclideanSpace ℝ (Fin 3) ↦ w i - U i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.sub (differentiable_const (U i))
    have hpt : coordPartial i (fun w ↦ (w i - U i) * f w) =
        fun v ↦ f v + (v i - U i) * coordPartial i f v := funext fun v ↦ by
      have hd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ w i - U i)
          (EuclideanSpace.proj (𝕜 := ℝ) i) v :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.sub_const (U i)
      rw [coordPartial_mul i (hlin v) (hf_diff v), show coordPartial i (fun w ↦ w i - U i) v = 1
        from by rw [coordPartial_apply, hd.fderiv]; simp, one_mul]
    have h0 := integral_coordPartial_eq_zero i (hlin.fun_mul hf_diff) (hxf_int i)
      (hpt.symm ▸ (hf_int.fun_add (hxd_int i)))
    rw [hpt, integral_add hf_int (hxd_int i), ← gasDensity_def] at h0; linarith
  have hlog_quot : ∀ i v, coordPartial i (fun w ↦ Real.log (f w / f₀ w)) v =
      coordPartial i (fun w ↦ Real.log (f w)) v + (v i - U i) / θ := fun i v ↦ by
    have hgauss_d : Differentiable ℝ (fun w ↦ InformationTheory.isotropicGaussianPDF θ (w - U)) :=
      ((InformationTheory.contDiff_isotropicGaussianPDF θ (k := 1)).differentiable
        one_ne_zero).comp (differentiable_id.sub_const U)
    have hlog0_d : coordPartial i (fun w ↦ Real.log (f₀ w)) v = -(v i - U i) / θ := by
      have heq : (fun w ↦ Real.log (f₀ w)) = fun w ↦ Real.log ρ +
          Real.log (InformationTheory.isotropicGaussianPDF θ (w - U)) := funext fun w ↦ by
        rw [show f₀ w = ρ * InformationTheory.isotropicGaussianPDF θ (w - U) from
          maxwellBoltzmann3D_eq_const_mul_isotropicGaussianPDF hθ U w,
          Real.log_mul hρ.ne' (InformationTheory.isotropicGaussianPDF_pos hθ (w - U)).ne']
      rw [heq, coordPartial_add i (differentiableAt_const _)
          ((hgauss_d v).log (InformationTheory.isotropicGaussianPDF_pos hθ (v - U)).ne'),
        coordPartial_const, zero_add, coordPartial_comp_sub
          (fun z ↦ Real.log (InformationTheory.isotropicGaussianPDF θ z)) U v i,
        coordPartial_apply, InformationTheory.fderiv_log_isotropicGaussianPDF hθ (v - U)]
      simp [EuclideanSpace.inner_single_right]; ring
    rw [show (fun w ↦ Real.log (f w / f₀ w)) = fun w ↦ Real.log (f w) + (-Real.log (f₀ w)) from
      funext fun w ↦ by rw [Real.log_div (hf_pos w).ne'
        (maxwellBoltzmann3D_pos hρ hθ U w).ne', sub_eq_add_neg], coordPartial_add i (hlog_diff v)
      ((hf₀_diff v).log (maxwellBoltzmann3D_pos hρ hθ U v).ne').fun_neg, coordPartial_neg,
      hlog0_d]; ring
  have hexp : ∀ v, (∑ i : Fin 3, coordPartial i (fun w ↦ Real.log (f w / f₀ w)) v ^ 2) * f v =
      ((∑ i : Fin 3, coordPartial i (fun w ↦ Real.log (f w)) v ^ 2) * f v +
        (2 / θ) * (∑ i : Fin 3, (v i - U i) * coordPartial i f v)) +
        (θ ^ 2)⁻¹ * (‖v - U‖ ^ 2 * f v) := fun v ↦ by
    have hnorm : ∑ i : Fin 3, (v i - U i) ^ 2 = ‖v - U‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; rfl
    simp_rw [hlog_quot, add_sq, Finset.sum_add_distrib, add_mul, Finset.sum_mul]
    rw [show (∑ i : Fin 3, 2 * coordPartial i (fun w ↦ Real.log (f w)) v *
        ((v i - U i) / θ) * f v) = (2 / θ) * ∑ i : Fin 3, (v i - U i) * coordPartial i f v by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [coordPartial_log hf_pos hf_diff]; field_simp [(hf_pos v).ne'],
      show (∑ i : Fin 3, ((v i - U i) / θ) ^ 2 * f v) = (θ ^ 2)⁻¹ * (‖v - U‖ ^ 2 * f v) by
        rw [← hnorm, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
  have hm2_val : ∫ v, ‖v - U‖ ^ 2 * f v = 3 * θ * gasDensity f := by
    have ht := htheta; rw [thetaParam_def, hmean,
      div_eq_iff (mul_ne_zero three_ne_zero (gasDensity_pos_of_pos hf_pos hf_int).ne')] at ht
    linarith
  have hcross_int := (integrable_finsetSum Finset.univ fun i _ ↦ hxd_int i).const_mul (2 / θ)
  have hfish_val : fisherInfoRel f f₀ =
      (∫ v, (∑ i : Fin 3, coordPartial i (fun w ↦ Real.log (f w)) v ^ 2) * f v) -
        (3 / θ) * gasDensity f := by
    rw [fisherInfoRel_apply]; simp_rw [hexp]
    rw [integral_add (hI_int.fun_add hcross_int) (hm2U.const_mul _),
      integral_add hI_int hcross_int, integral_const_mul, integral_const_mul,
      integral_finsetSum Finset.univ fun i _ ↦ hxd_int i]
    simp_rw [hibp]
    rw [hm2_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hθ.ne']; ring
  rw [hfish_val]; field_simp [hθ.ne']; ring

/-- **Linear-drift FP entropy dissipation identity**. -/
theorem fpEntropyProduction_linearFpDrift {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (τ : ℝ)
    (U : EuclideanSpace ℝ (Fin 3)) {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_c2 : ContDiff ℝ 2 f)
    (hf_pos : ∀ v, 0 < f v) (hf_int : Integrable f) (hmean : meanVel f = U)
    (htheta : thetaParam f = θ) (hm2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hI_int : Integrable
      (fun v ↦ (∑ i : Fin 3, coordPartial i (fun w ↦ Real.log (f w)) v ^ 2) * f v))
    (hFA_int : ∀ i : Fin 3, Integrable (fun w ↦ f w * Real.log (f w) * linearFpDrift τ U w i))
    (hdFA_int : ∀ i : Fin 3,
      Integrable (coordPartial i (fun w ↦ f w * Real.log (f w) * linearFpDrift τ U w i)))
    (hfg_int : ∀ i : Fin 3, Integrable (fun w ↦ (1 + Real.log (f w)) * coordPartial i f w))
    (hdfg_int : ∀ i : Fin 3,
      Integrable (coordPartial i (fun w ↦ (1 + Real.log (f w)) * coordPartial i f w))) :
    fpEntropyProduction (linearFpDrift τ U) (θ / τ) f =
      -(θ / τ) * fisherInfoRel f (maxwellBoltzmann3D ρ U θ) := by
  have hA_c1 : ContDiff ℝ 1 (linearFpDrift τ U) :=
    (show linearFpDrift τ U = fun w ↦ (-(τ⁻¹)) • (w - U) from
      funext fun w ↦ linearFpDrift_def τ U w) ▸ (contDiff_id.sub contDiff_const).const_smul _
  have hpt : ∀ v, (-vecDiv (linearFpDrift τ U) v -
      (θ / τ) * ∑ i : Fin 3, coordPartial i (fun w ↦ Real.log (f w)) v ^ 2) * f v =
      (3 * τ⁻¹) * f v - (θ / τ) *
        ((∑ i : Fin 3, coordPartial i (fun w ↦ Real.log (f w)) v ^ 2) * f v) := fun v ↦ by
    rw [vecDiv_linearFpDrift]; ring
  have hrhs_int : Integrable (fun v ↦ (-vecDiv (linearFpDrift τ U) v -
      (θ / τ) * ∑ i : Fin 3, coordPartial i (fun w ↦ Real.log (f w)) v ^ 2) * f v) := by
    simp_rw [hpt]; exact (hf_int.const_mul _).sub (hI_int.const_mul _)
  rw [fpEntropyProduction_eq hf_c2 hf_pos hA_c1 hFA_int hdFA_int hfg_int hdfg_int hrhs_int]
  simp_rw [hpt]
  rw [integral_sub (hf_int.const_mul _) (hI_int.const_mul _), integral_const_mul,
    integral_const_mul, ← gasDensity_def, ← fisherInfoRel_maxwellBoltzmann3D_eq hρ hθ τ U
      (hf_c2.of_le (by norm_num)) hf_pos hf_int hmean htheta hm2 hI_int]
end FisherAndIBP

/-! ### 3. FE-FP potential, drift, stabilization coefficient, and Theorem 4.1 -/

section FEFPAndTheorem41
/-- Polynomial potential `Φ^{(r)}[f](v - U) = ∑ α, c_α H_α(v - U)`. -/
noncomputable def fefpPotential {ι : Type*} [Fintype ι] (H : ι → MvPolynomial (Fin 3) ℝ)
    (c : ι → ℝ) (U v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ α : ι, c α * MvPolynomial.eval (v - U).ofLp (H α)
theorem fefpPotential_def {ι : Type*} [Fintype ι] (H : ι → MvPolynomial (Fin 3) ℝ) (c : ι → ℝ)
    (U : EuclideanSpace ℝ (Fin 3)) :
    fefpPotential H c U = fun v ↦ ∑ α : ι, c α * MvPolynomial.eval (v - U).ofLp (H α) := by rfl
@[simp, grind =] theorem fefpPotential_apply {ι : Type*} [Fintype ι]
    (H : ι → MvPolynomial (Fin 3) ℝ) (c : ι → ℝ) (U v : EuclideanSpace ℝ (Fin 3)) :
    fefpPotential H c U v = ∑ α : ι, c α * MvPolynomial.eval (v - U).ofLp (H α) := by rfl
/-- Polynomial gradient field `A^{HO}[f](v) = ∑ α, c_α ∇_v H_α(v - U)`. -/
noncomputable def fefpGradPotential {ι : Type*} [Fintype ι] (H : ι → MvPolynomial (Fin 3) ℝ)
    (c : ι → ℝ) (U v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ∑ α : ι, c α • polyGrad (H α) (v - U)
theorem fefpGradPotential_def {ι : Type*} [Fintype ι] (H : ι → MvPolynomial (Fin 3) ℝ)
    (c : ι → ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    fefpGradPotential H c U = fun v ↦ ∑ α : ι, c α • polyGrad (H α) (v - U) := by rfl
@[simp, grind =] theorem fefpGradPotential_apply {ι : Type*} [Fintype ι]
    (H : ι → MvPolynomial (Fin 3) ℝ) (c : ι → ℝ) (U v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    fefpGradPotential H c U v i = ∑ α : ι, c α * polyGrad (H α) (v - U) i := by
  rw [fefpGradPotential_def]; simp [Finset.sum_apply, smul_eq_mul]

/-- Componentwise identity `∂_{v_i} Φ(v) = (∇_v Φ)(v)_i`. -/
theorem coordPartial_fefpPotential {ι : Type*} [Fintype ι] (H : ι → MvPolynomial (Fin 3) ℝ)
    (c : ι → ℝ) (U v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    coordPartial i (fefpPotential H c U) v = fefpGradPotential H c U v i := by
  have h1 : fefpPotential H c U =
      fun w : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval (w - U).ofLp (∑ α : ι, c α • H α) :=
    funext fun w ↦ by simp [fefpPotential_apply, map_sum, MvPolynomial.smul_eq_C_mul]
  have h2 : fefpGradPotential H c U v = polyGrad (∑ α : ι, c α • H α) (v - U) := by
    ext j; simp [fefpGradPotential_apply, polyGrad_sum, Finset.sum_apply]
  rw [h1, coordPartial_comp_sub (fun z : EuclideanSpace ℝ (Fin 3) ↦
    MvPolynomial.eval z.ofLp (∑ α : ι, c α • H α)) U v i, ← polyGrad_apply_eq_coordPartial, h2]
/-- Divergence of `fefpGradPotential H c U` equals `∑ α, c_α (Δ_{v,v} H_α)(v - U)`. -/
theorem vecDiv_fefpGradPotential {ι : Type*} [Fintype ι] (H : ι → MvPolynomial (Fin 3) ℝ)
    (c : ι → ℝ) (U v : EuclideanSpace ℝ (Fin 3)) :
    vecDiv (fefpGradPotential H c U) v =
      ∑ α : ι, c α * MvPolynomial.eval (v - U).ofLp (polyLap (H α)) := by
  let P := ∑ α : ι, c α • H α
  have he : fefpPotential H c U =
      fun w : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval (w - U).ofLp P :=
    funext fun w ↦ by simp [P, fefpPotential_apply, map_sum, MvPolynomial.smul_eq_C_mul]
  have h1 : ∀ i, coordPartial i (fun w ↦ fefpGradPotential H c U w i) v = coordPartial i
      (coordPartial i (fun w : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval (w - U).ofLp P)) v :=
    fun i ↦ by congr 1; funext w; rw [← coordPartial_fefpPotential, he]
  have h2 : vecLaplacian (fun w : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval (w - U).ofLp P) v =
      vecLaplacian (fun w : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval w.ofLp P) (v - U) := by
    rw [vecLaplacian_apply, vecLaplacian_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc : coordPartial i (fun w : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval (w - U).ofLp P) =
        fun w ↦ coordPartial i (fun z : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval z.ofLp P)
          (w - U) :=
      funext fun w ↦ coordPartial_comp_sub
        (fun z : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval z.ofLp P) U w i
    rw [hc, coordPartial_comp_sub
      (coordPartial i (fun z : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval z.ofLp P))]
  rw [vecDiv_apply]; simp_rw [h1, ← vecLaplacian_apply, h2, ← polyLap_eval_eq_vecLaplacian]
  dsimp only [P]; rw [polyLap_sum, map_sum]; simp_rw [polyLap_smul]
  simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]

/-- Stabilization coefficient `c_d[f]` (`def:stab-coeff`). -/
noncomputable def stabCoeff (ε₀ θ₀ : ℝ) (r : ℕ) (f f₀ : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ε₀ * √((2 * θ₀) ^ r) * (centralMoment 0 r f - centralMoment 0 r f₀) ^ 2 /
    (centralMoment 0 r f₀) ^ 2
theorem stabCoeff_def :
    stabCoeff = fun ε₀ θ₀ r f f₀ ↦ ε₀ * √((2 * θ₀) ^ r) *
      (centralMoment 0 r f - centralMoment 0 r f₀) ^ 2 / (centralMoment 0 r f₀) ^ 2 := by rfl
@[simp, grind =] theorem stabCoeff_apply (ε₀ θ₀ : ℝ) (r : ℕ)
    (f f₀ : EuclideanSpace ℝ (Fin 3) → ℝ) : stabCoeff ε₀ θ₀ r f f₀ = ε₀ * √((2 * θ₀) ^ r) *
      (centralMoment 0 r f - centralMoment 0 r f₀) ^ 2 / (centralMoment 0 r f₀) ^ 2 := by rfl
/-- Nonnegativity of `stabCoeff ε₀ θ₀ r f f₀` whenever `0 ≤ ε₀`. -/
theorem stabCoeff_nonneg {ε₀ : ℝ} (hε : 0 ≤ ε₀) (θ₀ : ℝ) (r : ℕ)
    (f f₀ : EuclideanSpace ℝ (Fin 3) → ℝ) : 0 ≤ stabCoeff ε₀ θ₀ r f f₀ := by
  rw [stabCoeff_apply]
  exact div_nonneg (mul_nonneg (mul_nonneg hε (Real.sqrt_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
/-- Vanishing of `stabCoeff` at equilibrium `f = f₀`. -/
theorem stabCoeff_self (ε₀ θ₀ : ℝ) (r : ℕ) (f₀ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    stabCoeff ε₀ θ₀ r f₀ f₀ = 0 := by simp [stabCoeff_apply]
/-- FE-FP drift functional `A[f](v) = -τ⁻¹ (v - U) + A^{HO}[f](v) - c_d ∇_v ‖v - U‖^{2k+2}`. -/
noncomputable def fefpDrift {ι : Type*} [Fintype ι] (τ : ℝ) (U : EuclideanSpace ℝ (Fin 3))
    (H : ι → MvPolynomial (Fin 3) ℝ) (c : ι → ℝ) (cd : ℝ) (k : ℕ)
    (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  linearFpDrift τ U v + fefpGradPotential H c U v - cd • polyGrad (radialEvenPoly (k + 1)) (v - U)
theorem fefpDrift_def {ι : Type*} [Fintype ι] (τ : ℝ) (U : EuclideanSpace ℝ (Fin 3))
    (H : ι → MvPolynomial (Fin 3) ℝ) (c : ι → ℝ) (cd : ℝ) (k : ℕ) :
    fefpDrift τ U H c cd k = fun v ↦ linearFpDrift τ U v + fefpGradPotential H c U v -
      cd • polyGrad (radialEvenPoly (k + 1)) (v - U) := by rfl
@[simp, grind =] theorem fefpDrift_apply {ι : Type*} [Fintype ι] (τ : ℝ)
    (U : EuclideanSpace ℝ (Fin 3)) (H : ι → MvPolynomial (Fin 3) ℝ) (c : ι → ℝ) (cd : ℝ)
    (k : ℕ) (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    fefpDrift τ U H c cd k v i = linearFpDrift τ U v i + fefpGradPotential H c U v i -
      cd * polyGrad (radialEvenPoly (k + 1)) (v - U) i := by rw [fefpDrift_def]; simp

private lemma contDiff_mvPoly_eval (p : MvPolynomial (Fin 3) ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun w : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval w.ofLp p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p j hp => exact (show (fun w : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval w.ofLp
      (p * MvPolynomial.X j)) = fun w ↦ MvPolynomial.eval w.ofLp p *
      EuclideanSpace.proj (𝕜 := ℝ) j w from funext fun w ↦ by simp [MvPolynomial.eval_X]) ▸
      (hp.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)
private lemma contDiff_polyGrad (p : MvPolynomial (Fin 3) ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (polyGrad p) :=
  (show polyGrad p = fun w : EuclideanSpace ℝ (Fin 3) ↦ ∑ i : Fin 3,
      (MvPolynomial.eval w.ofLp (MvPolynomial.pderiv i p)) • EuclideanSpace.single i (1 : ℝ) from
      funext fun w ↦ by ext j; simp [Finset.sum_apply, Pi.single_apply, polyGrad_apply]) ▸
    ContDiff.sum fun i _ ↦ (contDiff_mvPoly_eval (MvPolynomial.pderiv i p)).smul contDiff_const
private lemma contDiff_fefpDrift {ι : Type*} [Fintype ι] (τ : ℝ) (U : EuclideanSpace ℝ (Fin 3))
    (H : ι → MvPolynomial (Fin 3) ℝ) (c : ι → ℝ) (cd : ℝ) (k : ℕ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fefpDrift τ U H c cd k) := by
  have h1 : ContDiff ℝ m (linearFpDrift τ U) :=
    (show linearFpDrift τ U = fun w ↦ (-(τ⁻¹)) • (w - U) from
      funext fun w ↦ linearFpDrift_def τ U w) ▸ (contDiff_id.sub contDiff_const).const_smul _
  have h2 : ContDiff ℝ m (fefpGradPotential H c U) := by
    rw [fefpGradPotential_def]; exact ContDiff.sum fun α _ ↦
      ((contDiff_polyGrad (H α) (m := m)).comp (contDiff_id.sub contDiff_const)).const_smul (c α)
  have h3 : ContDiff ℝ m (fun w ↦ cd • polyGrad (radialEvenPoly (k + 1)) (w - U)) :=
    ((contDiff_polyGrad (radialEvenPoly (k + 1)) (m := m)).comp
      (contDiff_id.sub contDiff_const)).const_smul cd
  rw [fefpDrift_def]; exact (h1.add h2).sub h3
private lemma vecDiv_polyGrad_sub (p : MvPolynomial (Fin 3) ℝ) (U v : EuclideanSpace ℝ (Fin 3)) :
    vecDiv (fun w ↦ polyGrad p (w - U)) v = MvPolynomial.eval (v - U).ofLp (polyLap p) := by
  have h1 : ∀ i, coordPartial i (fun w ↦ polyGrad p (w - U) i) v =
      coordPartial i (coordPartial i (fun z : EuclideanSpace ℝ (Fin 3) ↦
        MvPolynomial.eval z.ofLp p)) (v - U) := fun i ↦ by
    rw [show (fun w ↦ polyGrad p (w - U) i) = fun w ↦ coordPartial i
      (fun z : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval z.ofLp p) (w - U) from
        funext fun w ↦ polyGrad_apply_eq_coordPartial p (w - U) i, coordPartial_comp_sub]
  rw [vecDiv_apply]; simp_rw [h1, ← vecLaplacian_apply, ← polyLap_eval_eq_vecLaplacian]
private lemma vecDiv_add_sub {F₁ F₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} (d₁ : DifferentiableAt ℝ F₁ v) (d₂ : DifferentiableAt ℝ F₂ v) :
    vecDiv (fun w ↦ F₁ w + F₂ w) v = vecDiv F₁ v + vecDiv F₂ v ∧
      vecDiv (fun w ↦ F₁ w - F₂ w) v = vecDiv F₁ v - vecDiv F₂ v := by
  have p₁ : ∀ i, DifferentiableAt ℝ (fun w ↦ F₁ w i) v :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp v d₁
  have p₂ : ∀ i, DifferentiableAt ℝ (fun w ↦ F₂ w i) v :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp v d₂
  simp only [vecDiv_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_congr rfl fun i _ ↦ coordPartial_add i (p₁ i) (p₂ i),
    Finset.sum_congr rfl fun i _ ↦ ?_⟩
  simpa [sub_eq_add_neg] using coordPartial_add i (p₁ i) (p₂ i).fun_neg

/-- Exact divergence of `fefpDrift τ U H c cd k`. -/
theorem vecDiv_fefpDrift {ι : Type*} [Fintype ι] (τ : ℝ) (U : EuclideanSpace ℝ (Fin 3))
    (H : ι → MvPolynomial (Fin 3) ℝ) (c : ι → ℝ) (cd : ℝ) (k : ℕ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    vecDiv (fefpDrift τ U H c cd k) v =
      -3 * τ⁻¹ + (∑ α : ι, c α * MvPolynomial.eval (v - U).ofLp (polyLap (H α))) -
        ((2 * k + 2 : ℝ) * (2 * k + 3 : ℝ)) * cd * ‖v - U‖ ^ (2 * k) := by
  have hlin : Differentiable ℝ (linearFpDrift τ U) :=
    (show linearFpDrift τ U = fun w ↦ (-(τ⁻¹)) • (w - U) from
      funext fun w ↦ linearFpDrift_def τ U w) ▸
      (differentiable_id.sub_const U).const_smul (-(τ⁻¹))
  have hho : Differentiable ℝ (fefpGradPotential H c U) := by
    rw [fefpGradPotential_def]; exact Differentiable.fun_sum fun α _ ↦
      ((contDiff_polyGrad (H α) (m := 1)).differentiable one_ne_zero |>.comp
        (differentiable_id.sub_const U)).const_smul (c α)
  have hst : Differentiable ℝ (fun w ↦ cd • polyGrad (radialEvenPoly (k + 1)) (w - U)) :=
    ((contDiff_polyGrad (radialEvenPoly (k + 1)) (m := 1)).differentiable one_ne_zero |>.comp
      (differentiable_id.sub_const U)).const_smul cd
  rw [fefpDrift_def]
  change vecDiv (fun w ↦ (linearFpDrift τ U w + fefpGradPotential H c U w) -
      cd • polyGrad (radialEvenPoly (k + 1)) (w - U)) v = _
  rw [(vecDiv_add_sub ((hlin v).fun_add (hho v)) (hst v)).2, (vecDiv_add_sub (hlin v) (hho v)).1,
    vecDiv_linearFpDrift, vecDiv_fefpGradPotential, vecDiv_const_smul, vecDiv_polyGrad_sub,
    polyLap_radialEvenPoly_succ k, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
    eval_radialEvenPoly]; ring

section FEFPTheorems
variable {ι : Type*} [Fintype ι] {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (τ : ℝ)
  (U : EuclideanSpace ℝ (Fin 3)) (H : ι → MvPolynomial (Fin 3) ℝ) (c : ι → ℝ) (cd : ℝ) (k : ℕ)
  {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_c2 : ContDiff ℝ 2 f) (hf_pos : ∀ v, 0 < f v)
  (hf_int : Integrable f) (hmean : meanVel f = U) (htheta : thetaParam f = θ)
  (hm2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
  (hQ_int : ∀ α : ι, Integrable (fun v ↦ MvPolynomial.eval (v - U).ofLp (polyLap (H α)) * f v))
  (hm2k_int : Integrable (fun v ↦ ‖v - U‖ ^ (2 * k) * f v))
  (hI_int : Integrable
    (fun v ↦ (∑ i : Fin 3, coordPartial i (fun w ↦ Real.log (f w)) v ^ 2) * f v))
  (hFA_int : ∀ i : Fin 3, Integrable (fun w ↦ f w * Real.log (f w) * fefpDrift τ U H c cd k w i))
  (hdFA_int : ∀ i : Fin 3,
    Integrable (coordPartial i (fun w ↦ f w * Real.log (f w) * fefpDrift τ U H c cd k w i)))
  (hfg_int : ∀ i : Fin 3, Integrable (fun w ↦ (1 + Real.log (f w)) * coordPartial i f w))
  (hdfg_int : ∀ i : Fin 3,
    Integrable (coordPartial i (fun w ↦ (1 + Real.log (f w)) * coordPartial i f w)))
include hρ hθ hf_c2 hf_pos hf_int hmean htheta hm2 hQ_int hm2k_int hI_int hFA_int hdFA_int
  hfg_int hdfg_int

/-- **Exact FE-FP entropy production formula**. -/
theorem fpEntropyProduction_fefpDrift_eq :
    fpEntropyProduction (fefpDrift τ U H c cd k) (θ / τ) f =
      -(θ / τ) * fisherInfoRel f (maxwellBoltzmann3D ρ U θ) -
        (∑ α : ι, c α * laplacianVec H U f α) +
        entropyRhs k cd (centralMomentAt U 0 (2 * k) f) := by
  have hQsum_int : Integrable (fun v ↦
      (∑ α : ι, c α * MvPolynomial.eval (v - U).ofLp (polyLap (H α))) * f v) := by
    simp_rw [Finset.sum_mul, mul_assoc]
    exact integrable_finsetSum Finset.univ fun α _ ↦ (hQ_int α).const_mul (c α)
  have hpt : ∀ v, (-vecDiv (fefpDrift τ U H c cd k) v -
      (θ / τ) * ∑ i : Fin 3, coordPartial i (fun w ↦ Real.log (f w)) v ^ 2) * f v =
      ((3 * τ⁻¹) * f v - (θ / τ) *
        ((∑ i : Fin 3, coordPartial i (fun w ↦ Real.log (f w)) v ^ 2) * f v)) -
        ((∑ α : ι, c α * MvPolynomial.eval (v - U).ofLp (polyLap (H α))) * f v) +
        ((2 * k + 2 : ℝ) * (2 * k + 3 : ℝ) * cd) * (‖v - U‖ ^ (2 * k) * f v) := fun v ↦ by
    rw [vecDiv_fefpDrift]; ring
  have hmain_int := integrable_fun_sub
    (integrable_fun_sub (hf_int.const_mul (3 * τ⁻¹)) (hI_int.const_mul (θ / τ))) hQsum_int
  have hrhs_int : Integrable (fun v ↦ (-vecDiv (fefpDrift τ U H c cd k) v -
      (θ / τ) * ∑ i : Fin 3, coordPartial i (fun w ↦ Real.log (f w)) v ^ 2) * f v) := by
    simp_rw [hpt]; exact Integrable.fun_add hmain_int (hm2k_int.const_mul _)
  rw [fpEntropyProduction_eq hf_c2 hf_pos (contDiff_fefpDrift τ U H c cd k)
      hFA_int hdFA_int hfg_int hdfg_int hrhs_int]
  simp_rw [hpt]
  rw [integral_add hmain_int (hm2k_int.const_mul _), integral_sub
      (integrable_fun_sub (hf_int.const_mul (3 * τ⁻¹)) (hI_int.const_mul (θ / τ))) hQsum_int,
    integral_sub (hf_int.const_mul (3 * τ⁻¹)) (hI_int.const_mul (θ / τ)), integral_const_mul,
    integral_const_mul, integral_const_mul, ← gasDensity_def,
    ← fisherInfoRel_maxwellBoltzmann3D_eq hρ hθ τ U (hf_c2.of_le (by norm_num))
      hf_pos hf_int hmean htheta hm2 hI_int]
  rw [show (∫ v, (∑ α : ι, c α * MvPolynomial.eval (v - U).ofLp (polyLap (H α))) * f v) =
      ∑ α : ι, c α * laplacianVec H U f α by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum Finset.univ fun α _ ↦ (hQ_int α).const_mul (c α)]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [integral_const_mul, laplacianVec_apply],
    show (2 * k + 2 : ℝ) * (2 * k + 3 : ℝ) * cd * ∫ v, ‖v - U‖ ^ (2 * k) * f v =
      entropyRhs k cd (centralMomentAt U 0 (2 * k) f) by
    rw [entropyRhs_def, centralMomentAt_def]
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul]]

/-- **Theorem 4.1 (Fisher entropic constraint, repaired)**. -/
theorem entropy_constraint_repaired
    (hcon : ∑ α : ι, c α * laplacianVec H U f α =
      entropyRhs k cd (centralMomentAt U 0 (2 * k) f)) :
    fpEntropyProduction (fefpDrift τ U H c cd k) (θ / τ) f =
      -(θ / τ) * fisherInfoRel f (maxwellBoltzmann3D ρ U θ) := by
  rw [fpEntropyProduction_fefpDrift_eq hρ hθ τ U H c cd k hf_c2 hf_pos hf_int hmean htheta
    hm2 hQ_int hm2k_int hI_int hFA_int hdFA_int hfg_int hdfg_int, hcon]; ring

/-- Nonpositivity `fpEntropyProduction ≤ 0` under `0 < τ` and the repaired constraint. -/
theorem fpEntropyProduction_fefpDrift_nonpos (hτ : 0 < τ)
    (hcon : ∑ α : ι, c α * laplacianVec H U f α =
      entropyRhs k cd (centralMomentAt U 0 (2 * k) f)) :
    fpEntropyProduction (fefpDrift τ U H c cd k) (θ / τ) f ≤ 0 := by
  rw [entropy_constraint_repaired hρ hθ τ U H c cd k hf_c2 hf_pos hf_int hmean htheta
    hm2 hQ_int hm2k_int hI_int hFA_int hdFA_int hfg_int hdfg_int hcon]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hθ.le hτ.le))
    (fisherInfoRel_nonneg (fun v ↦ (hf_pos v).le) _)

/-- **Erratum residual theorem**: literal Eq. (19) leaves a positive excess
`2 * (2k + 2) * cd * ⟨‖v - U‖^{2k}, f⟩ > 0`, violating the Fisher entropy dissipation law. -/
theorem source_entropy_constraint_residual_of_literal (hcd : 0 < cd)
    (hm2k_pos : 0 < centralMomentAt U 0 (2 * k) f)
    (hlit : ∑ α : ι, c α * laplacianVec H U f α =
      ((2 * k + 2 : ℝ) * (2 * k + 1 : ℝ)) * cd * centralMomentAt U 0 (2 * k) f) :
    fpEntropyProduction (fefpDrift τ U H c cd k) (θ / τ) f =
      -(θ / τ) * fisherInfoRel f (maxwellBoltzmann3D ρ U θ) +
        2 * (2 * k + 2 : ℝ) * cd * centralMomentAt U 0 (2 * k) f ∧
      -(θ / τ) * fisherInfoRel f (maxwellBoltzmann3D ρ U θ) <
        fpEntropyProduction (fefpDrift τ U H c cd k) (θ / τ) f := by
  have heq : fpEntropyProduction (fefpDrift τ U H c cd k) (θ / τ) f =
      -(θ / τ) * fisherInfoRel f (maxwellBoltzmann3D ρ U θ) +
        2 * (2 * k + 2 : ℝ) * cd * centralMomentAt U 0 (2 * k) f := by
    rw [fpEntropyProduction_fefpDrift_eq hρ hθ τ U H c cd k hf_c2 hf_pos hf_int hmean htheta
      hm2 hQ_int hm2k_int hI_int hFA_int hdFA_int hfg_int hdfg_int, hlit, entropyRhs_def]; ring
  have hres : 0 < 2 * (2 * k + 2 : ℝ) * cd * centralMomentAt U 0 (2 * k) f := by positivity
  exact ⟨heq, by linarith⟩
end FEFPTheorems

/-- **Time-derivative form of Theorem 4.1**: `d/dt H[f(t)] = -(θ / τ) * I(f(t) | M_{ρ,U,θ})`. -/
theorem hasDerivAt_entropyFunctional_fefp {ι : Type*} [Fintype ι] {ρ θ : ℝ} (hρ : 0 < ρ)
    (hθ : 0 < θ) (τ : ℝ) (U : EuclideanSpace ℝ (Fin 3)) (H : ι → MvPolynomial (Fin 3) ℝ)
    (c : ℝ → ι → ℝ) (cd : ℝ → ℝ) (k : ℕ) (D : ℝ → ℝ)
    {f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {t : ℝ} {s : Set ℝ} (hDt : D t = θ / τ)
    (hs : s ∈ nhds t) (hf_meas : ∀ r ∈ s, Measurable (f r)) (hf_pos : ∀ r ∈ s, ∀ v, 0 < f r v)
    (hF_int : Integrable (fun v ↦ f t v * Real.log (f t v)))
    (hF'_meas : AEStronglyMeasurable (fun v ↦
      fpOperator (fefpDrift τ U H (c t) (cd t) k) (fun _ ↦ D t) (f t) v * (1 + Real.log (f t v))))
    {bound : EuclideanSpace ℝ (Fin 3) → ℝ} (hbound_int : Integrable bound)
    (hbound : ∀ᵐ v ∂volume, ∀ r ∈ s,
      ‖fpOperator (fefpDrift τ U H (c r) (cd r) k) (fun _ ↦ D r) (f r) v *
        (1 + Real.log (f r v))‖ ≤ bound v)
    (hsolve : ∀ v, ∀ r ∈ s, HasDerivAt (fun y ↦ f y v)
      (fpOperator (fefpDrift τ U H (c r) (cd r) k) (fun _ ↦ D r) (f r) v) r)
    (hft_c2 : ContDiff ℝ 2 (f t)) (hft_int : Integrable (f t)) (hmean : meanVel (f t) = U)
    (htheta : thetaParam (f t) = θ) (hm2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f t v))
    (hQ_int : ∀ α, Integrable (fun v ↦ MvPolynomial.eval (v - U).ofLp (polyLap (H α)) * f t v))
    (hm2k_int : Integrable (fun v ↦ ‖v - U‖ ^ (2 * k) * f t v))
    (hI_int : Integrable
      (fun v ↦ (∑ i : Fin 3, coordPartial i (fun w ↦ Real.log (f t w)) v ^ 2) * f t v))
    (hFA_int : ∀ i,
      Integrable (fun w ↦ f t w * Real.log (f t w) * fefpDrift τ U H (c t) (cd t) k w i))
    (hdFA_int : ∀ i, Integrable
      (coordPartial i (fun w ↦ f t w * Real.log (f t w) * fefpDrift τ U H (c t) (cd t) k w i)))
    (hfg_int : ∀ i, Integrable (fun w ↦ (1 + Real.log (f t w)) * coordPartial i (f t) w))
    (hdfg_int : ∀ i, Integrable
      (coordPartial i (fun w ↦ (1 + Real.log (f t w)) * coordPartial i (f t) w)))
    (hcon : ∑ α : ι, c t α * laplacianVec H U (f t) α =
      entropyRhs k (cd t) (centralMomentAt U 0 (2 * k) (f t))) :
    HasDerivAt (fun r ↦ entropyFunctional (f r))
      (-(θ / τ) * fisherInfoRel (f t) (maxwellBoltzmann3D ρ U θ)) t := by
  have hd := hasDerivAt_entropyFunctional (A := fun r ↦ fefpDrift τ U H (c r) (cd r) k)
    (D := D) hs hf_meas hf_pos hF_int hF'_meas hbound_int hbound hsolve
  rwa [hDt, entropy_constraint_repaired hρ hθ τ U H (c t) (cd t) k hft_c2
    (hf_pos t (mem_of_mem_nhds hs)) hft_int hmean htheta hm2 hQ_int hm2k_int hI_int hFA_int
    hdFA_int hfg_int hdfg_int hcon] at hd

private lemma integrable_mvPoly_mul_stdGaussian3D (P : MvPolynomial (Fin 3) ℝ) :
    Integrable
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval v.ofLp P * stdGaussian3D v) := by
  have hdens : ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3)) =
      volume.withDensity fun v ↦ ((stdGaussian3D v).toNNReal : ENNReal) := by
    rw [TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin 3)]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_); dsimp only
    conv_lhs => rw [show (2 * Real.pi) ^ (-(Fintype.card (Fin 3) : ℝ) / 2) *
        Real.exp (-‖v‖ ^ 2 / 2) = stdGaussian3D v by simp [stdGaussian3D_def, neg_div],
      ← Real.coe_toNNReal _ (isVelocityProbDensity_stdGaussian3D.nonneg v)]
    exact ENNReal.ofReal_coe_nnreal
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => simpa only [map_add, add_mul] using hp.fun_add hq
  | monomial s a =>
    have hprod : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ ∏ i : Fin 3, v i ^ s i)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3))) :=
      (ProbabilityTheory.IsGaussian.integrable_prod_clm
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3)))
        (Finset.univ : Finset (Σ i : Fin 3, Fin (s i)))
        (fun p ↦ EuclideanSpace.proj p.1) (fun _ ↦ 0)).congr
        (Filter.Eventually.of_forall fun v ↦ by simp [Fintype.prod_sigma])
    have hmon : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
        MvPolynomial.eval v.ofLp (MvPolynomial.monomial s a))
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3))) :=
      (hprod.const_mul a).congr (Filter.Eventually.of_forall fun v ↦ by
        simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)])
    rw [hdens, integrable_withDensity_iff_integrable_coe_smul
      isVelocityProbDensity_stdGaussian3D.measurable.real_toNNReal] at hmon
    refine hmon.congr (Filter.Eventually.of_forall fun v ↦ ?_); dsimp only
    rw [Real.coe_toNNReal _ (isVelocityProbDensity_stdGaussian3D.nonneg v), smul_eq_mul, mul_comm]

private lemma coordPartial_stdGaussian3D (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    coordPartial i stdGaussian3D v = -(v i) * stdGaussian3D v := by
  have heq : stdGaussian3D = fun w ↦
      (2 * Real.pi) ^ (-(3 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * ‖w‖ ^ 2) :=
    funext fun w ↦ by rw [stdGaussian3D_def]; ring_nf
  have hd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-(1 / 2 : ℝ) * ‖w‖ ^ 2))
      (Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2) • (-(1 / 2 : ℝ) • (2 • innerSL ℝ v))) v :=
    ((hasFDerivAt_id v).norm_sq.const_mul (-(1 / 2 : ℝ))).exp
  rw [heq, coordPartial_const_mul, coordPartial_apply, hd.fderiv]
  simp only [smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
    RCLike.conj_to_real, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring_nf

private lemma integrable_both_eval_stdGaussian3D (P : MvPolynomial (Fin 3) ℝ) (i : Fin 3) :
    Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval w.ofLp P * stdGaussian3D w) ∧
      Integrable (coordPartial i (fun w : EuclideanSpace ℝ (Fin 3) ↦
        MvPolynomial.eval w.ofLp P * stdGaussian3D w)) := by
  have hcp : ∀ v, coordPartial i (fun w : EuclideanSpace ℝ (Fin 3) ↦
        MvPolynomial.eval w.ofLp P * stdGaussian3D w) v =
      MvPolynomial.eval v.ofLp (MvPolynomial.pderiv i P - MvPolynomial.X i * P) *
        stdGaussian3D v := fun v ↦ by
    have hQ := (contDiff_mvPoly_eval P (m := 1)).differentiable one_ne_zero v
    have hg := ((show stdGaussian3D = maxwellBoltzmann3D 1 0 1 from funext fun w ↦ by
      rw [stdGaussian3D_eq_globalMaxwellian, maxwellBoltzmann3D_def]).symm ▸
      (contDiff_maxwellBoltzmann3D 1 0 one_pos (m := 1)).differentiable one_ne_zero v)
    rw [coordPartial_mul i hQ hg, ← polyGrad_apply_eq_coordPartial, polyGrad_apply,
      coordPartial_stdGaussian3D]; simp only [map_sub, map_mul, MvPolynomial.eval_X]; ring
  exact ⟨integrable_mvPoly_mul_stdGaussian3D P, (integrable_mvPoly_mul_stdGaussian3D
    (MvPolynomial.pderiv i P - MvPolynomial.X i * P)).congr
    (Filter.Eventually.of_forall fun v ↦ (hcp v).symm)⟩

private lemma stdGaussian3D_erratum_and_repaired :
    (let H : Fin 1 → MvPolynomial (Fin 3) ℝ := ![radialEvenPoly 1]
    let c : Fin 1 → ℝ := ![1 / 3]
    (∑ α : Fin 1, c α * laplacianVec H 0 stdGaussian3D α =
      ((2 * (0 : ℕ) + 2 : ℝ) * (2 * (0 : ℕ) + 1 : ℝ)) * 1 *
        centralMomentAt 0 0 (2 * 0) stdGaussian3D) ∧
      (-(1 / 1 : ℝ) * fisherInfoRel stdGaussian3D (maxwellBoltzmann3D 1 0 1) = 0) ∧
      fpEntropyProduction (fefpDrift 1 0 H c 1 0) (1 / 1) stdGaussian3D = 4 ∧
      -(1 / 1 : ℝ) * fisherInfoRel stdGaussian3D (maxwellBoltzmann3D 1 0 1) <
        fpEntropyProduction (fefpDrift 1 0 H c 1 0) (1 / 1) stdGaussian3D) ∧
    (let H : Fin 1 → MvPolynomial (Fin 3) ℝ := ![radialEvenPoly 1]
    let c : Fin 1 → ℝ := ![1]
    ∑ α : Fin 1, c α * laplacianVec H 0 stdGaussian3D α =
        entropyRhs 0 1 (centralMomentAt 0 0 (2 * 0) stdGaussian3D) ∧
      fpEntropyProduction (fefpDrift 1 0 H c 1 0) (1 / 1) stdGaussian3D = 0) := by
  let H : Fin 1 → MvPolynomial (Fin 3) ℝ := ![radialEvenPoly 1]
  have hmb : stdGaussian3D = maxwellBoltzmann3D 1 0 1 := funext fun w ↦ by
    rw [stdGaussian3D_eq_globalMaxwellian, maxwellBoltzmann3D_def]
  have hc2 : ContDiff ℝ 2 stdGaussian3D := hmb ▸ contDiff_maxwellBoltzmann3D 1 0 one_pos
  have hpos : ∀ v, 0 < stdGaussian3D v := fun v ↦ by rw [stdGaussian3D_def]; positivity
  have hint := isVelocityProbDensity_stdGaussian3D.integrable
  have hm2 : Integrable (fun v ↦ ‖v‖ ^ 2 * stdGaussian3D v) :=
    hmb ▸ integrable_norm_sq_mul_maxwellBoltzmann3D 1 0 one_pos
  set LP : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.C (Real.log ((2 * Real.pi) ^ (-(3 / 2 : ℝ)))) - (1 / 2 : ℝ) • radialEvenPoly 1
  have hlogP : ∀ w : EuclideanSpace ℝ (Fin 3), Real.log (stdGaussian3D w) =
      MvPolynomial.eval w.ofLp LP := fun w ↦ by
    rw [stdGaussian3D_def, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    simp [LP, MvPolynomial.smul_eq_C_mul]; ring
  have hI_int : Integrable (fun v ↦ (∑ i : Fin 3,
      coordPartial i (fun w ↦ Real.log (stdGaussian3D w)) v ^ 2) * stdGaussian3D v) := by
    have heq : (fun v : EuclideanSpace ℝ (Fin 3) ↦ (∑ i : Fin 3,
          coordPartial i (fun w ↦ Real.log (stdGaussian3D w)) v ^ 2) * stdGaussian3D v) =
        fun v ↦ MvPolynomial.eval v.ofLp (radialEvenPoly 1) * stdGaussian3D v := funext fun v ↦ by
      have hd := (hc2.of_le (by norm_num)).differentiable one_ne_zero
      simp_rw [coordPartial_log hpos hd, coordPartial_stdGaussian3D,
        show ∀ i : Fin 3, ((stdGaussian3D v)⁻¹ * (-(v i) * stdGaussian3D v)) ^ 2 = v i ^ 2 from
          fun i ↦ by field_simp [(hpos v).ne'],
        eval_radialEvenPoly, pow_mul, pow_one, EuclideanSpace.real_norm_sq_eq]
    exact heq ▸ integrable_mvPoly_mul_stdGaussian3D _
  have hFA_both : ∀ c0 : ℝ, ∀ i : Fin 3,
      Integrable (fun w ↦ stdGaussian3D w * Real.log (stdGaussian3D w) *
        fefpDrift 1 0 H ![c0] 1 0 w i) ∧
      Integrable (coordPartial i (fun w ↦ stdGaussian3D w * Real.log (stdGaussian3D w) *
        fefpDrift 1 0 H ![c0] 1 0 w i)) := fun c0 i ↦ by
    let P := -(MvPolynomial.X i) + c0 • MvPolynomial.pderiv i (radialEvenPoly 1) -
      MvPolynomial.pderiv i (radialEvenPoly 1)
    have hP : (fun w : EuclideanSpace ℝ (Fin 3) ↦ fefpDrift 1 0 H ![c0] 1 0 w i) =
        fun w ↦ MvPolynomial.eval w.ofLp P := funext fun w ↦ by
      simp [P, fefpDrift_apply, linearFpDrift_apply, fefpGradPotential_apply, H,
        MvPolynomial.smul_eq_C_mul]
    have heq : (fun w : EuclideanSpace ℝ (Fin 3) ↦ stdGaussian3D w * Real.log (stdGaussian3D w) *
        fefpDrift 1 0 H ![c0] 1 0 w i) =
        fun w ↦ MvPolynomial.eval w.ofLp (LP * P) * stdGaussian3D w :=
      funext fun w ↦ by rw [hlogP w, congrFun hP w]; simp only [map_mul]; ring
    simpa only [heq] using integrable_both_eval_stdGaussian3D (LP * P) i
  have hfg_both : ∀ i : Fin 3, Integrable (fun w ↦ (1 + Real.log (stdGaussian3D w)) *
      coordPartial i stdGaussian3D w) ∧ Integrable (coordPartial i (fun w ↦
      (1 + Real.log (stdGaussian3D w)) * coordPartial i stdGaussian3D w)) := fun i ↦ by
    have heq : (fun w ↦ (1 + Real.log (stdGaussian3D w)) * coordPartial i stdGaussian3D w) =
        fun w : EuclideanSpace ℝ (Fin 3) ↦
          MvPolynomial.eval w.ofLp ((1 + LP) * (-(MvPolynomial.X i))) * stdGaussian3D w :=
      funext fun w ↦ by rw [coordPartial_stdGaussian3D, hlogP w]; simp [MvPolynomial.eval_X]; ring
    simpa only [heq] using integrable_both_eval_stdGaussian3D ((1 + LP) * (-(MvPolynomial.X i))) i
  have hQ0 : laplacianVec H 0 stdGaussian3D 0 = 6 := by
    have hlap : polyLap (radialEvenPoly 1) = 6 := by
      have h := polyLap_radialEvenPoly_succ 0; rw [radialEvenPoly_def 0, pow_zero] at h
      simp only [Nat.cast_zero, mul_zero, zero_add, mul_one, Algebra.smul_def,
        MvPolynomial.algebraMap_eq] at h; norm_num at h; exact h
    rw [laplacianVec_apply]; simp only [H, Matrix.cons_val_zero, hlap, map_ofNat,
      integral_const_mul, isVelocityProbDensity_stdGaussian3D.integral_eq_one, mul_one]
  have hcm0 : centralMomentAt 0 0 (2 * 0) stdGaussian3D = 1 := by
    rw [centralMomentAt_def]; simp [isVelocityProbDensity_stdGaussian3D.integral_eq_one]
  have hfish0 : -(1 / 1 : ℝ) * fisherInfoRel stdGaussian3D (maxwellBoltzmann3D 1 0 1) = 0 := by
    rw [← hmb, fisherInfoRel_self_eq_zero, mul_zero]
  have hQ_int : ∀ α : Fin 1, Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      MvPolynomial.eval (v - 0).ofLp (polyLap (H α)) * stdGaussian3D v) := fun α ↦ by
    fin_cases α; simp only [H, sub_zero]; exact integrable_mvPoly_mul_stdGaussian3D _
  have hm2k_int : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      ‖v - 0‖ ^ (2 * 0) * stdGaussian3D v) := by
    simpa only [sub_zero, mul_zero, pow_zero, one_mul] using hint
  have hlit : ∑ α : Fin 1, (![(1 / 3 : ℝ)] α) * laplacianVec H 0 stdGaussian3D α =
      ((2 * (0 : ℕ) + 2 : ℝ) * (2 * (0 : ℕ) + 1 : ℝ)) * 1 *
        centralMomentAt 0 0 (2 * 0) stdGaussian3D := by
    rw [Fin.sum_univ_one, Matrix.cons_val_zero, hQ0, hcm0]; norm_num
  obtain ⟨heq, hlt⟩ := source_entropy_constraint_residual_of_literal one_pos one_pos 1 0 H ![1 / 3]
    1 0 hc2 hpos hint meanVel_stdGaussian3D thetaParam_stdGaussian3D hm2 hQ_int hm2k_int hI_int
    (fun i ↦ (hFA_both (1 / 3) i).1) (fun i ↦ (hFA_both (1 / 3) i).2)
    (fun i ↦ (hfg_both i).1) (fun i ↦ (hfg_both i).2) one_pos (by rw [hcm0]; exact one_pos) hlit
  have hcon : ∑ α : Fin 1, (![(1 : ℝ)] α) * laplacianVec H 0 stdGaussian3D α =
      entropyRhs 0 1 (centralMomentAt 0 0 (2 * 0) stdGaussian3D) := by
    rw [Fin.sum_univ_one, Matrix.cons_val_zero, hQ0, hcm0, entropyRhs_def]; norm_num
  exact ⟨⟨hlit, hfish0, by rw [heq, hfish0, hcm0]; norm_num, hlt⟩,
    ⟨hcon, by rw [entropy_constraint_repaired one_pos one_pos 1 0 H ![1] 1 0 hc2 hpos hint
      meanVel_stdGaussian3D thetaParam_stdGaussian3D hm2 hQ_int hm2k_int hI_int
      (fun i ↦ (hFA_both 1 i).1) (fun i ↦ (hFA_both 1 i).2)
      (fun i ↦ (hfg_both i).1) (fun i ↦ (hfg_both i).2) hcon, hfish0]⟩⟩

/-- **Erratum witness (Eq. (19) numerical factor)**: on `stdGaussian3D`, the literal Eq. (19)
constraint gives `fpEntropyProduction = 4 > 0`. -/
theorem source_entropy_constraint_factor_counterexample :
    let H : Fin 1 → MvPolynomial (Fin 3) ℝ := ![radialEvenPoly 1]
    let c : Fin 1 → ℝ := ![1 / 3]
    (∑ α : Fin 1, c α * laplacianVec H 0 stdGaussian3D α =
      ((2 * (0 : ℕ) + 2 : ℝ) * (2 * (0 : ℕ) + 1 : ℝ)) * 1 *
        centralMomentAt 0 0 (2 * 0) stdGaussian3D) ∧
      (-(1 / 1 : ℝ) * fisherInfoRel stdGaussian3D (maxwellBoltzmann3D 1 0 1) = 0) ∧
      fpEntropyProduction (fefpDrift 1 0 H c 1 0) (1 / 1) stdGaussian3D = 4 ∧
      -(1 / 1 : ℝ) * fisherInfoRel stdGaussian3D (maxwellBoltzmann3D 1 0 1) <
        fpEntropyProduction (fefpDrift 1 0 H c 1 0) (1 / 1) stdGaussian3D :=
  stdGaussian3D_erratum_and_repaired.1

/-- **Non-vacuity witness for `entropy_constraint_repaired`** on `stdGaussian3D`. -/
theorem entropy_constraint_repaired_witness_stdGaussian3D :
    let H : Fin 1 → MvPolynomial (Fin 3) ℝ := ![radialEvenPoly 1]
    let c : Fin 1 → ℝ := ![1]
    ∑ α : Fin 1, c α * laplacianVec H 0 stdGaussian3D α =
        entropyRhs 0 1 (centralMomentAt 0 0 (2 * 0) stdGaussian3D) ∧
      fpEntropyProduction (fefpDrift 1 0 H c 1 0) (1 / 1) stdGaussian3D = 0 :=
  stdGaussian3D_erratum_and_repaired.2

end FEFPAndTheorem41
end Papers.arxiv_2509_06610
