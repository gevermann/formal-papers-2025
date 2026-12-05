module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Barkman, "From Kinetic
   Nonequilibrium to Deviatoric Stress: An Operator Formulation of the First-Order
   Chapman--Enskog Transport Map", arXiv:2511.05514, https://arxiv.org/abs/2511.05514, DOI:
   https://doi.org/10.1515/tp-2026-0121. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannCollision
public import TauCeti.MeasureTheory.Function.WeightL2Isometry
public import TauCeti.Probability.Distributions.Gaussian.Density

import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.OddMoments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Local Maxwellian, Centered Gaussian Moments, and Weighted Velocity Space

Velocity-space foundation for the Chapman--Enskog transport map (`arXiv:2511.05514`) around a
local Maxwellian `M(v) = ρ (2π R T)^(-d/2) exp(-‖v - u‖² / (2 R T))` on
`EuclideanSpace ℝ (Fin d)` (`R > 0`, `ρ > 0`, `u ∈ ℝ^d`, `T > 0`), proved under standard Lean
axioms:

1. **Local Maxwellian & Gaussian bridge**: `maxwellianRT` (parameterizing canonical
   `MeasureTheory.globalMaxwellian ρ u (R * T)`),
   `withDensity_maxwellianRT_eq_smul_multivariateGaussian`.
2. **Gaussian velocity moments (0th--6th)**: polynomial/norm integrability, vanishing odd centered
   moments, and exact 0th, 2nd, 4th, and 6th moments.
3. **Weighted Hilbert space `L²_v(M⁻¹ dv)`**: `velWeightMeasure`, `WeightedVelL2`,
   `velWeightedToL2Vol`, inner-product bridge `⟨g, ψ M⟩_{L²(M⁻¹)} = ∫ g ψ dv`, and
   Cauchy--Schwarz bounds.

## Main declarations

* `Papers.arxiv_2511_05514.maxwellianRT`: local Maxwellian with specific gas constant `R`.
* `Papers.arxiv_2511_05514.velWeightMeasure`: velocity measure `M(v)⁻¹ dv`.
* `Papers.arxiv_2511_05514.WeightedVelL2`: weighted Hilbert space `L²_v(M⁻¹ dv)`.
* `Papers.arxiv_2511_05514.velWeightedToL2Vol`: unitary equivalence `L²_v(M⁻¹ dv) ≃ₗᵢ[ℝ] L²_v`.
* `Papers.arxiv_2511_05514.maxwellianMulLp`: embedding `ψ ↦ ψ M` into `L²_v(M⁻¹ dv)`.

## Source correspondence (`Molecular_Seeds_of_Shear_final.tex`)

* `\label{eq:maxwell}`: `maxwellianRT`, `integral_maxwellianRT`, `integral_smul_maxwellianRT`,
  `integral_half_norm_sq_mul_maxwellianRT`.
* `\label{eq:gauss-moments-2}`: `integral_sub_coord_mul_sub_coord_mul_maxwellianRT`.
* `\label{eq:gauss-moments-4}`: `integral_sub_coord_four_mul_maxwellianRT`.
* `\label{eq:Ldef}`, `\label{eq:nullspace-structure}` (`L²_v(M⁻¹ dv)` carrier):
  `velWeightMeasure`, `WeightedVelL2`, `velWeightedToL2Vol`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_05514

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal InnerProductSpace Nat MatrixOrder

/-! ### 1. Local Maxwellian and Gaussian Measure Identification -/

section MaxwellianDef

/-- Local Maxwellian `M(v) = ρ (2π R T)^(-d/2) exp(-‖v - u‖² / (2 R T))`, defined via canonical
`MeasureTheory.globalMaxwellian ρ u (R * T)`. -/
def maxwellianRT {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  MeasureTheory.globalMaxwellian ρ u (R * T) v

/-- Identification of `maxwellianRT R ρ u T` with `MeasureTheory.globalMaxwellian ρ u (R * T)`. -/
theorem maxwellianRT_eq_globalMaxwellian {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    maxwellianRT R ρ u T v = MeasureTheory.globalMaxwellian ρ u (R * T) v := by rfl

/-- Pointwise evaluation of `maxwellianRT`. -/
@[grind =] theorem maxwellianRT_apply {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : maxwellianRT R ρ u T v =
      ρ * (2 * Real.pi * R * T) ^ (-(d : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 * R * T)) := by
  simp only [maxwellianRT_eq_globalMaxwellian, MeasureTheory.globalMaxwellian_apply]
  congr 2 <;> ring

/-- Defining formula for `maxwellianRT`. -/
theorem maxwellianRT_def {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    maxwellianRT R ρ u T = fun v ↦
      ρ * (2 * Real.pi * R * T) ^ (-(d : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 * R * T)) :=
  funext (maxwellianRT_apply R ρ u T)

/-- Scaling density scales `maxwellianRT` linearly. -/
theorem maxwellianRT_eq_mul_one {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : maxwellianRT R ρ u T v = ρ * maxwellianRT R 1 u T v := by
  simp only [maxwellianRT_apply, one_mul, mul_assoc]

/-- `maxwellianRT` is strictly positive everywhere when `R > 0`, `ρ > 0`, `T > 0`. -/
theorem maxwellianRT_pos {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (v : EuclideanSpace ℝ (Fin d)) :
    0 < maxwellianRT R ρ u T v :=
  MeasureTheory.globalMaxwellian_pos hρ (mul_pos hR hT) u v

/-- `maxwellianRT` is nonzero everywhere when `R > 0`, `ρ > 0`, `T > 0`. -/
theorem maxwellianRT_ne_zero {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (v : EuclideanSpace ℝ (Fin d)) :
    maxwellianRT R ρ u T v ≠ 0 := (maxwellianRT_pos hR hρ hT v).ne'

/-- `maxwellianRT` is nonnegative when `R ≥ 0`, `ρ ≥ 0`, `T ≥ 0`. -/
theorem maxwellianRT_nonneg {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (hT : 0 ≤ T) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ maxwellianRT R ρ u T v := by
  rw [maxwellianRT_apply]
  exact mul_nonneg (mul_nonneg hρ (Real.rpow_nonneg (by positivity) _)) (Real.exp_nonneg _)

/-- `maxwellianRT R ρ u T` is continuous in velocity. -/
@[fun_prop] theorem continuous_maxwellianRT {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (T : ℝ) : Continuous (maxwellianRT R ρ u T) := by rw [maxwellianRT_def]; fun_prop

/-- `maxwellianRT R ρ u T` is Borel measurable in velocity. -/
@[fun_prop] theorem measurable_maxwellianRT {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (T : ℝ) : Measurable (maxwellianRT R ρ u T) := (continuous_maxwellianRT R ρ u T).measurable

end MaxwellianDef

section GaussianBridge

private lemma posDef_smul_one {d : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by simpa using Matrix.PosDef.one.smul hc

private lemma inv_smul_one {d : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- `maxwellianRT R ρ u T v` equals `ρ` times the Gaussian PDF `N(u, (R * T) • 1)`. -/
theorem maxwellianRT_eq_mul_multivariateGaussianPDFReal {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (v : EuclideanSpace ℝ (Fin d)) : maxwellianRT R ρ u T v =
      ρ * TauCeti.Probability.multivariateGaussianPDFReal u
        ((R * T) • (1 : Matrix (Fin d) (Fin d) ℝ)) v := by
  have hRT : 0 < R * T := mul_pos hR hT
  have hdet : ((R * T) • (1 : Matrix (Fin d) (Fin d) ℝ)).det = (R * T) ^ d := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hquad : ⟪v - u, ((R * T)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin (v - u)⟫_ℝ =
      (R * T)⁻¹ * ‖v - u‖ ^ 2 := by
    rw [map_smul, LinearMap.smul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hr1 : ((R * T) ^ d) ^ (-(1 : ℝ) / 2) = (R * T) ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_natCast (R * T) d, ← Real.rpow_mul hRT.le]; congr 1; ring
  have hr2 : (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * (R * T) ^ (-(d : ℝ) / 2) =
      (2 * Real.pi * R * T) ^ (-(d : ℝ) / 2) := by
    rw [Fintype.card_fin, ← Real.mul_rpow (by positivity) hRT.le]; congr 1; ring
  rw [maxwellianRT_apply, TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
  rw [hdet, inv_smul_one hRT.ne', hquad, hr1,
    show ρ * ((2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * (R * T) ^ (-(d : ℝ) / 2) *
      Real.exp (-((R * T)⁻¹ * ‖v - u‖ ^ 2) / 2)) =
      ρ * ((2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * (R * T) ^ (-(d : ℝ) / 2)) *
        Real.exp (-((R * T)⁻¹ * ‖v - u‖ ^ 2) / 2) by ring, hr2,
    show -((R * T)⁻¹ * ‖v - u‖ ^ 2) / 2 = -‖v - u‖ ^ 2 / (2 * R * T) by field_simp, mul_assoc]

/-- `volume.withDensity (ofReal ∘ maxwellianRT)` equals `ofReal ρ • N(u, (R * T) • 1)`. -/
theorem withDensity_maxwellianRT_eq_smul_multivariateGaussian {d : ℕ} {R ρ : ℝ}
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ) (hT : 0 < T) :
    volume.withDensity (fun v ↦ ENNReal.ofReal (maxwellianRT R ρ u T v)) =
      ENNReal.ofReal ρ •
        ProbabilityTheory.multivariateGaussian u ((R * T) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have hpdf : (fun v ↦ ENNReal.ofReal (maxwellianRT R ρ u T v)) = ENNReal.ofReal ρ •
      TauCeti.Probability.multivariateGaussianPDF u ((R * T) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    ext v; rw [Pi.smul_apply, smul_eq_mul, maxwellianRT_eq_mul_multivariateGaussianPDFReal ρ u
      hR hT v, TauCeti.Probability.multivariateGaussianPDF_def, ENNReal.ofReal_mul hρ]
  rw [hpdf, withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    TauCeti.Probability.multivariateGaussian_eq_withDensity (posDef_smul_one (mul_pos hR hT)) u]

/-- Integrability of `f * M` under `volume` iff integrability of `f` under `N(u, (R * T) • 1)`. -/
theorem integrable_mul_maxwellianRT_iff {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : ρ ≠ 0) (hT : 0 < T) {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    Integrable (fun v ↦ f v * maxwellianRT R ρ u T v) volume ↔ Integrable f
      (ProbabilityTheory.multivariateGaussian u ((R * T) • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  rw [show (fun v ↦ f v * maxwellianRT R ρ u T v) = fun v ↦ ρ * (f v * maxwellianRT R 1 u T v) by
        ext v; rw [maxwellianRT_eq_mul_one]; ring,
    integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hρ)]
  have hwd : (volume.withDensity fun v ↦ ENNReal.ofReal (maxwellianRT R 1 u T v)) =
      ProbabilityTheory.multivariateGaussian u ((R * T) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    simpa using withDensity_maxwellianRT_eq_smul_multivariateGaussian u hR zero_le_one hT
  rw [← hwd, integrable_withDensity_iff (measurable_maxwellianRT R 1 u T).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (maxwellianRT_nonneg hR.le zero_le_one hT.le _)]

/-- For `R > 0`, `T > 0`, `∫ f(v) M(v) dv = ρ * ∫ f ∂N(u, (R * T) • 1)`. -/
theorem integral_mul_maxwellianRT_eq {d : ℕ} {R : ℝ} (ρ : ℝ) {u : EuclideanSpace ℝ (Fin d)}
    {T : ℝ} (hR : 0 < R) (hT : 0 < T) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ v, f v * maxwellianRT R ρ u T v = ρ * ∫ v, f v ∂ProbabilityTheory.multivariateGaussian u
      ((R * T) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [show (fun v ↦ f v * maxwellianRT R ρ u T v) = fun v ↦ ρ * (f v * maxwellianRT R 1 u T v) by
      ext v; rw [maxwellianRT_eq_mul_one]; ring, integral_const_mul]; congr 1
  have hwd : (volume.withDensity fun v ↦ ENNReal.ofReal (maxwellianRT R 1 u T v)) =
      ProbabilityTheory.multivariateGaussian u ((R * T) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    simpa using withDensity_maxwellianRT_eq_smul_multivariateGaussian u hR zero_le_one hT
  rw [← hwd, integral_withDensity_eq_integral_toReal_smul
    (measurable_maxwellianRT R 1 u T).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_); dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (maxwellianRT_nonneg hR.le zero_le_one hT.le v), mul_comm]

private lemma integral_multivariateGaussian_isotropic_eq_pi {d : ℕ} {c : ℝ} (hc : 0 < c)
    (u : EuclideanSpace ℝ (Fin d)) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : AEStronglyMeasurable g
      (ProbabilityTheory.multivariateGaussian u (c • (1 : Matrix (Fin d) (Fin d) ℝ)))) :
    ∫ v, g v ∂ProbabilityTheory.multivariateGaussian u (c • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      ∫ x : Fin d → ℝ, g (u + √c • WithLp.toLp 2 x)
        ∂Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) := by
  have hsqrt : CFC.sqrt (c • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      √c • (1 : Matrix (Fin d) (Fin d) ℝ) := CFC.sqrt_unique (by
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, Real.mul_self_sqrt hc.le])
    (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg _)).nonneg
  have hlaw : ProbabilityTheory.multivariateGaussian u (c • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (fun x ↦ u + √c • WithLp.toLp 2 x) := by
    rw [ProbabilityTheory.multivariateGaussian, hsqrt, ← ProbabilityTheory.map_pi_eq_stdGaussian,
      Measure.map_map (by fun_prop) (by fun_prop)]; congr 1; ext x i; simp
  rw [hlaw] at hg ⊢
  exact integral_map (by fun_prop : Measurable fun x : Fin d → ℝ ↦ _).aemeasurable hg

end GaussianBridge

/-! ### 2. Polynomial Integrability and Exact Gaussian Velocity Moments (0th--6th) -/

section PolynomialIntegrability

private lemma prod_pow_ite_eq {d : ℕ} (f : Fin d → ℝ) (a : Fin d) (r : ℕ) :
    (∏ m : Fin d, f m ^ (if m = a then r else 0)) = f a ^ r := by
  rw [Finset.prod_eq_single a (fun m _ hm ↦ by simp [hm]) (fun h ↦ absurd (Finset.mem_univ a) h)]
  simp

/-- Every centered coordinate monomial times `maxwellianRT R ρ u T` is integrable. -/
theorem integrable_prod_pow_sub_mul_maxwellianRT {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T) (n : Fin d → ℕ) :
    Integrable (fun v ↦ (∏ i, (v i - u i) ^ n i) * maxwellianRT R ρ u T v) volume := by
  by_cases hρ : ρ = 0; · subst hρ; simp [maxwellianRT_apply]
  rw [integrable_mul_maxwellianRT_iff hR hρ hT]
  exact TauCeti.Probability.integrable_prod_pow_sub_multivariateGaussian u u
    ((R * T) • (1 : Matrix (Fin d) (Fin d) ℝ)) n

/-- `maxwellianRT R ρ u T` is Lebesgue integrable when `R > 0`, `T > 0`. -/
theorem integrable_maxwellianRT {d : ℕ} {R : ℝ} (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hR : 0 < R) (hT : 0 < T) : Integrable (maxwellianRT R ρ u T) volume := by
  simpa using integrable_prod_pow_sub_mul_maxwellianRT ρ u hR hT 0

/-- Every power of `‖v - u‖` times `maxwellianRT R ρ u T` is integrable. -/
theorem integrable_norm_sub_pow_mul_maxwellianRT {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T) (n : ℕ) :
    Integrable (fun v ↦ ‖v - u‖ ^ n * maxwellianRT R ρ u T v) volume := by
  by_cases hρ : ρ = 0; · subst hρ; simp [maxwellianRT_apply]
  rw [integrable_mul_maxwellianRT_iff hR hρ hT]; rcases eq_or_ne n 0 with rfl | hn; · simp
  exact ((IsGaussian.memLp_id (μ := ProbabilityTheory.multivariateGaussian u
    ((R * T) • (1 : Matrix (Fin d) (Fin d) ℝ))) n (by simp)).sub
      (memLp_const u)).integrable_norm_pow hn

/-- Every power of `‖v‖` times `maxwellianRT R ρ u T` is integrable. -/
theorem integrable_norm_pow_mul_maxwellianRT {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T) (n : ℕ) :
    Integrable (fun v ↦ ‖v‖ ^ n * maxwellianRT R ρ u T v) volume := by
  by_cases hρ : ρ = 0; · subst hρ; simp [maxwellianRT_apply]
  rw [integrable_mul_maxwellianRT_iff hR hρ hT]; rcases eq_or_ne n 0 with rfl | hn; · simp
  exact (IsGaussian.memLp_id (μ := ProbabilityTheory.multivariateGaussian u
    ((R * T) • (1 : Matrix (Fin d) (Fin d) ℝ))) n (by simp)).integrable_norm_pow hn

/-- Any measurable function bounded polynomially in `‖v - u‖` times `M` is integrable. -/
theorem integrable_of_poly_bound_mul_maxwellianRT {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψm : AEStronglyMeasurable ψ volume)
    {C : ℝ} {m : ℕ} (hbound : ∀ v, |ψ v| ≤ C * (1 + ‖v - u‖ ^ m)) :
    Integrable (fun v ↦ ψ v * maxwellianRT R ρ u T v) volume := by
  let M1 := maxwellianRT R 1 u T
  refine (((integrable_maxwellianRT 1 u hR hT).add
    (integrable_norm_sub_pow_mul_maxwellianRT 1 u hR hT m)).const_mul (|ρ| * |C|)).mono'
    (hψm.mul (measurable_maxwellianRT R ρ u T).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun v ↦ ?_)
  have hM1 : 0 ≤ M1 v := maxwellianRT_nonneg hR.le zero_le_one hT.le v
  rw [Real.norm_eq_abs, abs_mul, maxwellianRT_eq_mul_one, abs_mul, abs_of_nonneg hM1]
  calc |ψ v| * (|ρ| * M1 v) ≤ (|C| * (1 + ‖v - u‖ ^ m)) * (|ρ| * M1 v) := by
        gcongr; exact (hbound v).trans (by gcongr; exact le_abs_self C)
    _ = |ρ| * |C| * (M1 v + ‖v - u‖ ^ m * M1 v) := by ring

/-- Any product `(v k - u k)^a * (v i - u i)^b * M(v)` is Lebesgue integrable. -/
theorem integrable_sub_coord_pair_mul_maxwellianRT {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T) (k i : Fin d) (a b : ℕ) :
    Integrable (fun v ↦ (v k - u k) ^ a * (v i - u i) ^ b * maxwellianRT R ρ u T v) volume :=
  (integrable_prod_pow_sub_mul_maxwellianRT ρ u hR hT
    (fun m ↦ (if m = k then a else 0) + (if m = i then b else 0))).congr
    (Filter.Eventually.of_forall fun v ↦ by
      dsimp only; simp_rw [pow_add, Finset.prod_mul_distrib, prod_pow_ite_eq])

/-- Any product `‖v - u‖^m * (v i - u i) * (v j - u j) * M(v)` is Lebesgue integrable. -/
theorem integrable_sub_coord_pow_mul_norm_sub_pow_mul_maxwellianRT {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T) (m : ℕ) (i j : Fin d) :
    Integrable (fun v ↦ ‖v - u‖ ^ m * (v i - u i) * (v j - u j) * maxwellianRT R ρ u T v)
      volume :=
  integrable_of_poly_bound_mul_maxwellianRT ρ u hR hT (by fun_prop) (C := 1) (m := m + 2)
    fun v ↦ by
      have hle : ‖v - u‖ ^ m * |v i - u i| * |v j - u j| ≤ ‖v - u‖ ^ (m + 2) := by
        rw [pow_add, pow_two, ← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (v - u) i) (by positivity))
          (PiLp.norm_apply_le (v - u) j) (abs_nonneg _) (by positivity)
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg _) m), one_mul]
      linarith [pow_nonneg (norm_nonneg (v - u)) (m + 2)]

/-- Integrability of `(v i)^2 * M(v)` against Lebesgue measure. -/
theorem integrable_coord_sq_mul_maxwellianRT {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T) (i : Fin d) :
    Integrable (fun v ↦ (v i) ^ 2 * maxwellianRT R ρ u T v) volume :=
  ((integrable_norm_pow_mul_maxwellianRT 1 u hR hT 2).const_mul |ρ|).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun v ↦ by
      have hM1 := maxwellianRT_nonneg (u := u) hR.le zero_le_one hT.le v
      have hsq : |(v i) ^ 2| ≤ ‖v‖ ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; gcongr; exact PiLp.norm_apply_le v i
      calc ‖(v i) ^ 2 * maxwellianRT R ρ u T v‖
          = |(v i) ^ 2| * (|ρ| * maxwellianRT R 1 u T v) := by
              simp only [Real.norm_eq_abs, abs_mul]
              rw [maxwellianRT_eq_mul_one, abs_mul, abs_of_nonneg hM1]
        _ ≤ ‖v‖ ^ 2 * (|ρ| * maxwellianRT R 1 u T v) :=
              mul_le_mul_of_nonneg_right hsq (mul_nonneg (abs_nonneg ρ) hM1)
        _ = |ρ| * (‖v‖ ^ 2 * maxwellianRT R 1 u T v) := by ring)

end PolynomialIntegrability

section GaussianMoments

private lemma integral_pi_prod_pow_eq_zero_of_odd_coord {d : ℕ} (n : Fin d → ℕ)
    {i : Fin d} (hi : Odd (n i)) :
    ∫ x : Fin d → ℝ, ∏ m : Fin d, x m ^ n m ∂Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) = 0 := by
  rw [integral_fintype_prod_eq_prod (fun m t ↦ t ^ n m)]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_; obtain ⟨k, hk⟩ := hi
  have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal (0 : ℝ) 1 k
  simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
    sub_zero] at h
  simpa [hk] using h

/-- **0th moment**: `∫ M(v) dv = ρ`. -/
theorem integral_maxwellianRT {d : ℕ} {R : ℝ} (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hR : 0 < R) (hT : 0 < T) : ∫ v, maxwellianRT R ρ u T v = ρ := by
  simpa using integral_mul_maxwellianRT_eq ρ hR hT (fun _ ↦ 1)

/-- **All odd centered moments vanish**. -/
theorem integral_prod_pow_sub_mul_maxwellianRT_eq_zero_of_odd {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (n : Fin d → ℕ) (hn : Odd (∑ i, n i)) :
    (∫ v, (∏ i, (v i - u i) ^ n i) * maxwellianRT R ρ u T v) = 0 := by
  rw [integral_mul_maxwellianRT_eq ρ hR hT,
    TauCeti.Probability.integral_prod_pow_sub_multivariateGaussian_eq_zero_of_odd u _ n hn,
    mul_zero]

/-- **1st centered moment**: `∫ (v i - u i) * M(v) dv = 0`. -/
theorem integral_sub_coord_mul_maxwellianRT {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T) (i : Fin d) :
    ∫ v, (v i - u i) * maxwellianRT R ρ u T v = 0 := by
  let n : Fin d → ℕ := fun k ↦ if k = i then 1 else 0
  have hodd : Odd (∑ k : Fin d, n k) := by
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [n, hk])
      (fun h ↦ absurd (Finset.mem_univ i) h)]; simp [n]
  rw [show (fun v : EuclideanSpace ℝ (Fin d) ↦ (v i - u i) * maxwellianRT R ρ u T v) =
      fun v ↦ (∏ k, (v k - u k) ^ n k) * maxwellianRT R ρ u T v by
      ext v; simp only [n]; rw [prod_pow_ite_eq (fun k ↦ v k - u k) i 1, pow_one]]
  exact integral_prod_pow_sub_mul_maxwellianRT_eq_zero_of_odd ρ u hR hT n hodd

/-- **3rd centered moment**: `∫ (v i - u i)(v j - u j)(v k - u k) * M(v) dv = 0`. -/
theorem integral_sub_coord_mul_three_maxwellianRT {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T) (i j k : Fin d) :
    ∫ v, (v i - u i) * (v j - u j) * (v k - u k) * maxwellianRT R ρ u T v = 0 := by
  rw [integral_mul_maxwellianRT_eq ρ hR hT]
  let idx : Fin 3 → Fin d := ![i, j, k]
  have h := TauCeti.Probability.integral_prod_sub_multivariateGaussian_eq_zero_of_odd u
    ((R * T) • (1 : Matrix (Fin d) (Fin d) ℝ)) Finset.univ idx (by decide)
  simp only [Fin.prod_univ_three, idx, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one] at h
  rw [h, mul_zero]

/-- **Odd radial-coordinate centered moments vanish**. -/
theorem integral_sub_coord_mul_norm_sub_pow_mul_maxwellianRT {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T) (i : Fin d) (m : ℕ) :
    ∫ v, (v i - u i) * ‖v - u‖ ^ (2 * m) * maxwellianRT R ρ u T v = 0 := by
  rw [integral_mul_maxwellianRT_eq ρ hR hT, integral_multivariateGaussian_isotropic_eq_pi
      (mul_pos hR hT) u (by fun_prop : Continuous _).aestronglyMeasurable,
    show ∫ x : Fin d → ℝ, ((u + √(R * T) • WithLp.toLp 2 x) i - u i) *
        ‖u + √(R * T) • WithLp.toLp 2 x - u‖ ^ (2 * m)
      ∂Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) =
      ∫ x : Fin d → ℝ, (√(R * T) * x i) * (R * T * ∑ j, x j ^ 2) ^ m
      ∂Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) from
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [add_sub_cancel_left]; simp [pow_mul, EuclideanSpace.real_norm_sq_eq,
        norm_smul, mul_pow, Real.sq_sqrt (mul_pos hR hT).le])]
  have hm_flip : Measurable (fun (x : Fin d → ℝ) j ↦ -x j) :=
    measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).neg
  have hsym : (Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)).map
      (fun (x : Fin d → ℝ) j ↦ -x j) = Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) := by
    rw [Measure.pi_map_pi (fun _ ↦ measurable_neg.aemeasurable)]; congr 1; funext j; simp
  have hint_neg : ∫ x : Fin d → ℝ, (√(R * T) * x i) * (R * T * ∑ j, x j ^ 2) ^ m
      ∂Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) =
      -(∫ x : Fin d → ℝ, (√(R * T) * x i) * (R * T * ∑ j, x j ^ 2) ^ m
      ∂Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)) := by
    calc _ = ∫ x : Fin d → ℝ, (√(R * T) * x i) * (R * T * ∑ j, x j ^ 2) ^ m
            ∂(Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)).map
              (fun (x : Fin d → ℝ) j ↦ -x j) := by rw [hsym]
      _ = ∫ x : Fin d → ℝ, -((√(R * T) * x i) * (R * T * ∑ j, x j ^ 2) ^ m)
            ∂Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) := by
          rw [integral_map hm_flip.aemeasurable (by fun_prop)]
          exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp only [neg_sq]; ring)
      _ = _ := integral_neg _
  rw [show ∫ x : Fin d → ℝ, (√(R * T) * x i) * (R * T * ∑ j, x j ^ 2) ^ m
    ∂Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) = 0 by linarith, mul_zero]

/-- **2nd centered moment**: `∫ (v i - u i)(v j - u j) * M(v) dv = ρ R T δ_{ij}`. -/
theorem integral_sub_coord_mul_sub_coord_mul_maxwellianRT {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T) (i j : Fin d) :
    ∫ v, (v i - u i) * (v j - u j) * maxwellianRT R ρ u T v =
      if i = j then ρ * R * T else 0 := by
  let S : Matrix (Fin d) (Fin d) ℝ := (R * T) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hcov : cov[fun v : EuclideanSpace ℝ (Fin d) ↦ v i, fun v ↦ v j;
      ProbabilityTheory.multivariateGaussian u S] = S i j :=
    ProbabilityTheory.covariance_eval_multivariateGaussian
      (posDef_smul_one (mul_pos hR hT)).posSemidef i j
  rw [ProbabilityTheory.covariance, TauCeti.Probability.integral_eval_multivariateGaussian u S i,
    TauCeti.Probability.integral_eval_multivariateGaussian u S j] at hcov
  rw [integral_mul_maxwellianRT_eq ρ hR hT, hcov]; by_cases hij : i = j <;> simp [S, hij]; ring

/-- **2nd centered isotropic moment**: `∫ ‖v - u‖^2 * M(v) dv = d * ρ * R * T`. -/
theorem integral_norm_sub_sq_mul_maxwellianRT {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    ∫ v, ‖v - u‖ ^ 2 * maxwellianRT R ρ u T v = (d : ℝ) * ρ * R * T := by
  rw [show (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v - u‖ ^ 2 * maxwellianRT R ρ u T v) =
      fun v ↦ ∑ i : Fin d, (v i - u i) * (v i - u i) * maxwellianRT R ρ u T v by
      ext v; rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [PiLp.sub_apply, sq],
    integral_finsetSum _ fun i _ ↦ by
      simpa [sq] using integrable_sub_coord_pair_mul_maxwellianRT ρ u hR hT i i 1 1]
  simp [integral_sub_coord_mul_sub_coord_mul_maxwellianRT ρ u hR hT]; ring

/-- **1st raw coordinate moment**: `∫ v i * M(v) dv = ρ * u i`. -/
theorem integral_coord_mul_maxwellianRT {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T) (i : Fin d) :
    ∫ v, v i * maxwellianRT R ρ u T v = ρ * u i := by
  have hint1 : Integrable (fun v ↦ (v i - u i) * maxwellianRT R ρ u T v) volume := by
    simpa using integrable_sub_coord_pair_mul_maxwellianRT ρ u hR hT i i 1 0
  rw [show (fun v : EuclideanSpace ℝ (Fin d) ↦ v i * maxwellianRT R ρ u T v) =
      fun v ↦ (v i - u i) * maxwellianRT R ρ u T v + u i * maxwellianRT R ρ u T v by ext v; ring,
    integral_add hint1 ((integrable_maxwellianRT ρ u hR hT).const_mul (u i)),
    integral_sub_coord_mul_maxwellianRT ρ u hR hT i, zero_add,
    integral_const_mul, integral_maxwellianRT ρ u hR hT, mul_comm]

/-- **1st raw vector moment**: `∫ v * M(v) dv = ρ • u`. -/
theorem integral_smul_maxwellianRT {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    (∫ v, maxwellianRT R ρ u T v • v) = ρ • u := by
  have hint : Integrable (fun v ↦ maxwellianRT R ρ u T v • v) volume :=
    ((integrable_norm_pow_mul_maxwellianRT 1 u hR hT 1).const_mul |ρ|).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun v ↦ by
        have hM1 := maxwellianRT_nonneg (u := u) hR.le zero_le_one hT.le v
        rw [norm_smul, Real.norm_eq_abs, pow_one, maxwellianRT_eq_mul_one, abs_mul,
          abs_of_nonneg hM1]; ring_nf; rfl)
  ext i
  change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ v, maxwellianRT R ρ u T v • v) = (ρ • u).ofLp i
  rw [← ContinuousLinearMap.integral_comp_comm _ hint]
  simp only [EuclideanSpace.proj, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul]
  simpa only [mul_comm] using integral_coord_mul_maxwellianRT ρ u hR hT i

/-- Any coordinate times `maxwellianRT` is Lebesgue integrable. -/
theorem integrable_coord_mul_maxwellianRT {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T) (i : Fin d) :
    Integrable (fun v ↦ v i * maxwellianRT R ρ u T v) volume :=
  ((integrable_norm_pow_mul_maxwellianRT 1 u hR hT 1).const_mul |ρ|).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun v ↦ by
      have hM1 := maxwellianRT_nonneg (u := u) hR.le zero_le_one hT.le v
      rw [Real.norm_eq_abs, abs_mul, maxwellianRT_eq_mul_one, abs_mul, abs_of_nonneg hM1, pow_one]
      exact (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v i)
        (mul_nonneg (abs_nonneg ρ) hM1)).trans_eq (by ring))

/-- **2nd raw coordinate moment**: `∫ v i * v j * M(v) dv = ρ * (u i * u j + R * T * δ_{ij})`. -/
theorem integral_coord_mul_coord_mul_maxwellianRT {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T) (i j : Fin d) :
    ∫ v, v i * v j * maxwellianRT R ρ u T v = ρ * (u i * u j + if i = j then R * T else 0) := by
  have h1 : Integrable (fun v ↦ (v i - u i) * (v j - u j) * maxwellianRT R ρ u T v) volume := by
    simpa [one_mul] using integrable_sub_coord_pow_mul_norm_sub_pow_mul_maxwellianRT ρ u hR hT 0 i j
  have h2 := (integrable_coord_mul_maxwellianRT ρ u hR hT j).const_mul (u i)
  have h3 := (integrable_coord_mul_maxwellianRT ρ u hR hT i).const_mul (u j)
  have h4 := (integrable_maxwellianRT ρ u hR hT).const_mul (u i * u j)
  have h23 : Integrable (fun v ↦ u i * (v j * maxwellianRT R ρ u T v) +
      u j * (v i * maxwellianRT R ρ u T v)) volume := h2.add h3
  have h234 : Integrable (fun v ↦ u i * (v j * maxwellianRT R ρ u T v) +
      u j * (v i * maxwellianRT R ρ u T v) - (u i * u j) * maxwellianRT R ρ u T v) volume :=
    h23.sub h4
  rw [show (fun v : EuclideanSpace ℝ (Fin d) ↦ v i * v j * maxwellianRT R ρ u T v) =
      fun v ↦ (v i - u i) * (v j - u j) * maxwellianRT R ρ u T v +
        (u i * (v j * maxwellianRT R ρ u T v) + u j * (v i * maxwellianRT R ρ u T v) -
          (u i * u j) * maxwellianRT R ρ u T v) by ext v; ring,
    integral_add h1 h234, integral_sub h23 h4, integral_add h2 h3, integral_const_mul,
    integral_const_mul, integral_const_mul,
    integral_sub_coord_mul_sub_coord_mul_maxwellianRT ρ u hR hT i j,
    integral_coord_mul_maxwellianRT ρ u hR hT j, integral_coord_mul_maxwellianRT ρ u hR hT i,
    integral_maxwellianRT ρ u hR hT]
  by_cases hij : i = j <;> simp [hij] <;> ring

/-- **2nd raw kinetic energy moment**: `∫ ‖v‖^2 * M(v) dv = ρ * (‖u‖^2 + d * R * T)`. -/
theorem integral_norm_sq_mul_maxwellianRT {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    ∫ v, ‖v‖ ^ 2 * maxwellianRT R ρ u T v = ρ * (‖u‖ ^ 2 + (d : ℝ) * R * T) := by
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun v ↦ v i * v i * maxwellianRT R ρ u T v) volume := fun i _ ↦
    (integrable_coord_sq_mul_maxwellianRT ρ u hR hT i).congr
      (Filter.Eventually.of_forall fun v ↦ by dsimp only; ring)
  rw [show (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2 * maxwellianRT R ρ u T v) =
      fun v ↦ ∑ i : Fin d, v i * v i * maxwellianRT R ρ u T v by
      ext v; rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [sq], integral_finsetSum _ hint]
  simp only [integral_coord_mul_coord_mul_maxwellianRT ρ u hR hT, ↓reduceIte,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_fin]
  simp_rw [← sq]; rw [← EuclideanSpace.real_norm_sq_eq u]; ring

/-- **Mean kinetic energy**: `∫ (1/2)‖v‖² M(v) dv = (1/2)ρ‖u‖² + (d/2)ρRT`. -/
theorem integral_half_norm_sq_mul_maxwellianRT {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    ∫ v, (1 / 2 : ℝ) * ‖v‖ ^ 2 * maxwellianRT R ρ u T v =
      (1 / 2 : ℝ) * ρ * ‖u‖ ^ 2 + ((d : ℝ) / 2) * ρ * R * T := by
  rw [show (fun v : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 * maxwellianRT R ρ u T v) =
      fun v ↦ (1 / 2 : ℝ) * (‖v‖ ^ 2 * maxwellianRT R ρ u T v) by ext v; ring,
    integral_const_mul, integral_norm_sq_mul_maxwellianRT ρ u hR hT]; ring

/-- **4th centered tensor moment** (Isserlis' identity). -/
theorem integral_sub_coord_four_mul_maxwellianRT {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T) (i j k l : Fin d) :
    ∫ v, (v i - u i) * (v j - u j) * (v k - u k) * (v l - u l) * maxwellianRT R ρ u T v =
      ρ * (R * T) ^ 2 *
        ((if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0) +
         (if i = k then (1 : ℝ) else 0) * (if j = l then 1 else 0) +
         (if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0)) := by
  have h4 := TauCeti.Probability.integral_mul_mul_mul_sub_multivariateGaussian u
    (posDef_smul_one (mul_pos hR hT)).posSemidef i j k l
  rw [integral_mul_maxwellianRT_eq ρ hR hT, h4]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs <;> ring

private lemma integral_pi_gaussian_sq_triple {d : ℕ} (i j k : Fin d) :
    ∫ x : Fin d → ℝ, x i ^ 2 * x j ^ 2 * x k ^ 2
      ∂Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) =
      1 + 2 * (if i = j then (1 : ℝ) else 0) + 2 * (if i = k then (1 : ℝ) else 0) +
        2 * (if j = k then (1 : ℝ) else 0) + 8 * (if i = j ∧ j = k then (1 : ℝ) else 0) := by
  let n : Fin d → ℕ := fun m ↦
    (if m = i then 1 else 0) + (if m = j then 1 else 0) + (if m = k then 1 else 0)
  have h2r (x : Fin d → ℝ) (a : Fin d) :
      (∏ m : Fin d, x m ^ (2 * (if m = a then 1 else 0))) = x a ^ 2 := by
    rw [show (fun m : Fin d ↦ x m ^ (2 * (if m = a then 1 else 0))) =
        fun m ↦ x m ^ (if m = a then 2 else 0) by ext m; split_ifs <;> simp, prod_pow_ite_eq]
  have hprod : (∫ x : Fin d → ℝ, x i ^ 2 * x j ^ 2 * x k ^ 2
      ∂Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)) =
      ∏ m : Fin d, ((2 * n m - 1 : ℕ)‼ : ℝ) := by
    rw [show (fun x : Fin d → ℝ ↦ x i ^ 2 * x j ^ 2 * x k ^ 2) = fun x ↦ ∏ m, x m ^ (2 * n m) by
        ext x; simp_rw [n, mul_add, pow_add, Finset.prod_mul_distrib, h2r],
      integral_fintype_prod_eq_prod (fun m t ↦ t ^ (2 * n m))]
    exact Finset.prod_congr rfl fun m _ ↦ by
      simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal (0 : ℝ) 1 (n m)
  rw [hprod, ← Finset.prod_subset (Finset.subset_univ ({i, j, k} : Finset (Fin d))) fun m _ hm ↦ by
    have hne : m ≠ i ∧ m ≠ j ∧ m ≠ k := by simpa [Finset.mem_insert, Finset.mem_singleton] using hm
    simp [n, hne.1, hne.2.1, hne.2.2, Nat.doubleFactorial]]
  by_cases hij : i = j
  · subst hij
    by_cases hik : i = k
    · subst hik
      rw [show ({i, i, i} : Finset (Fin d)) = {i} by ext; simp, Finset.prod_singleton]
      simp [n]; norm_num [Nat.doubleFactorial]
    · rw [show ({i, i, k} : Finset (Fin d)) = {i, k} by ext; simp,
        Finset.prod_insert (by simp [hik]), Finset.prod_singleton]
      simp [n, hik, Ne.symm hik]; norm_num [Nat.doubleFactorial]
  · by_cases hjk : j = k
    · subst hjk
      rw [show ({i, j, j} : Finset (Fin d)) = {i, j} by ext; simp,
        Finset.prod_insert (by simp [hij]), Finset.prod_singleton]
      simp [n, hij, Ne.symm hij]; norm_num [Nat.doubleFactorial]
    · by_cases hik : i = k
      · subst hik
        rw [show ({i, j, i} : Finset (Fin d)) = {i, j} by ext x; simp [or_comm],
          Finset.prod_insert (by simp [hij]), Finset.prod_singleton]
        simp [n, hij, Ne.symm hij]; norm_num [Nat.doubleFactorial]
      · rw [Finset.prod_insert (by simp [hij, hik]), Finset.prod_insert (by simp [hjk]),
          Finset.prod_singleton]
        simp [n, hij, hik, hjk, Ne.symm hij, Ne.symm hik, Ne.symm hjk]

/-- **4th centered mixed radial-coordinate moment**:
`∫ ‖v - u‖^2 * (v i - u i)(v j - u j) * M(v) dv = (d + 2) * ρ * (R * T)^2 * δ_{ij}`. -/
theorem integral_norm_sub_sq_mul_sub_coord_sq_mul_maxwellianRT {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T) (i j : Fin d) :
    ∫ v, ‖v - u‖ ^ 2 * (v i - u i) * (v j - u j) * maxwellianRT R ρ u T v =
      if i = j then ((d : ℝ) + 2) * ρ * (R * T) ^ 2 else 0 := by
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin d)), Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (v k - u k) * (v k - u k) * (v i - u i) * (v j - u j) * maxwellianRT R ρ u T v) volume :=
    fun k _ ↦ (integrable_prod_pow_sub_mul_maxwellianRT ρ u hR hT (fun m ↦
      (if m = k then 2 else 0) + (if m = i then 1 else 0) + (if m = j then 1 else 0))).congr
      (Filter.Eventually.of_forall fun v ↦ by
        dsimp only; simp_rw [pow_add, Finset.prod_mul_distrib, prod_pow_ite_eq, pow_one]; ring)
  rw [show (fun v : EuclideanSpace ℝ (Fin d) ↦
      ‖v - u‖ ^ 2 * (v i - u i) * (v j - u j) * maxwellianRT R ρ u T v) =
      fun v ↦ ∑ k : Fin d, (v k - u k) * (v k - u k) * (v i - u i) * (v j - u j) *
        maxwellianRT R ρ u T v by
      ext v; rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [PiLp.sub_apply]; ring,
    integral_finsetSum _ hint]
  simp_rw [integral_sub_coord_four_mul_maxwellianRT ρ u hR hT]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, mul_one]
    have hterm (k : Fin d) : (1 : ℝ) + (if k = i then (1 : ℝ) else 0) * (if k = i then 1 else 0) +
        (if k = i then (1 : ℝ) else 0) * (if k = i then 1 else 0) =
        1 + 2 * (if k = i then 1 else 0) := by split_ifs <;> ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]; simp [Finset.sum_ite_eq']; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k = i; · subst hki; simp [hij]
    · simp [hki, hij]

/-- **4th centered isotropic moment**: `∫ ‖v - u‖^4 * M(v) dv = d * (d + 2) * ρ * (R * T)^2`. -/
theorem integral_norm_sub_pow_four_mul_maxwellianRT {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    ∫ v, ‖v - u‖ ^ 4 * maxwellianRT R ρ u T v = (d : ℝ) * ((d : ℝ) + 2) * ρ * (R * T) ^ 2 := by
  rw [show (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v - u‖ ^ 4 * maxwellianRT R ρ u T v) =
      fun v ↦ ∑ i : Fin d, ‖v - u‖ ^ 2 * (v i - u i) * (v i - u i) * maxwellianRT R ρ u T v by
      ext v; rw [show ‖v - u‖ ^ 4 = ‖v - u‖ ^ 2 * ‖v - u‖ ^ 2 by ring,
        EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [PiLp.sub_apply]; ring,
    integral_finsetSum _ fun i _ ↦
      integrable_sub_coord_pow_mul_norm_sub_pow_mul_maxwellianRT ρ u hR hT 2 i i]
  simp [integral_norm_sub_sq_mul_sub_coord_sq_mul_maxwellianRT ρ u hR hT]; ring

/-- **6th centered mixed radial-coordinate moment**:
`∫ ‖v - u‖^4 * (v i - u i)(v j - u j) * M(v) dv = (d + 2) * (d + 4) * ρ * (R * T)^3 * δ_{ij}`. -/
theorem integral_norm_sub_pow_four_mul_sub_coord_sq_mul_maxwellianRT {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T) (i j : Fin d) :
    ∫ v, ‖v - u‖ ^ 4 * (v i - u i) * (v j - u j) * maxwellianRT R ρ u T v =
      if i = j then ((d : ℝ) + 2) * ((d : ℝ) + 4) * ρ * (R * T) ^ 3 else 0 := by
  have hc : 0 < R * T := mul_pos hR hT
  rw [integral_mul_maxwellianRT_eq ρ hR hT, integral_multivariateGaussian_isotropic_eq_pi hc u
    (by fun_prop : Continuous _).aestronglyMeasurable]
  have hpi : ∫ x : Fin d → ℝ, ‖u + √(R * T) • WithLp.toLp 2 x - u‖ ^ 4 *
        ((u + √(R * T) • WithLp.toLp 2 x) i - u i) * ((u + √(R * T) • WithLp.toLp 2 x) j - u j)
      ∂Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) =
      (R * T) ^ 3 * ∫ x : Fin d → ℝ, (∑ k : Fin d, x k ^ 2) ^ 2 * x i * x j
        ∂Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) := by
    rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [add_sub_cancel_left]
    have hn : ‖√(R * T) • WithLp.toLp 2 x‖ ^ 2 = (R * T) * ∑ k : Fin d, x k ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hc.le,
        EuclideanSpace.real_norm_sq_eq]
    have h4 : ‖√(R * T) • WithLp.toLp 2 x‖ ^ 4 = (R * T) ^ 2 * (∑ k : Fin d, x k ^ 2) ^ 2 := by
      rw [show ‖√(R * T) • WithLp.toLp 2 x‖ ^ 4 =
        (‖√(R * T) • WithLp.toLp 2 x‖ ^ 2) ^ 2 by ring, hn, mul_pow]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left, h4]
    calc (R * T) ^ 2 * (∑ k : Fin d, x k ^ 2) ^ 2 * (√(R * T) * x i) * (√(R * T) * x j)
        = (R * T) ^ 2 * (√(R * T) * √(R * T)) *
            ((∑ k : Fin d, x k ^ 2) ^ 2 * x i * x j) := by ring
      _ = (R * T) ^ 3 * ((∑ k : Fin d, x k ^ 2) ^ 2 * x i * x j) := by
            rw [Real.mul_self_sqrt hc.le]; ring
  rw [hpi]
  have hexp : (fun x : Fin d → ℝ ↦ (∑ k : Fin d, x k ^ 2) ^ 2 * x i * x j) =
      fun x ↦ ∑ k : Fin d, ∑ l : Fin d, x k ^ 2 * x l ^ 2 * x i * x j := by
    ext x; rw [sq, Finset.sum_mul_sum]; simp_rw [Finset.sum_mul]
  have hmon (k l : Fin d) (x : Fin d → ℝ) : x k ^ 2 * x l ^ 2 * x i * x j = ∏ m : Fin d, x m ^
      ((if m = k then 2 else 0) + (if m = l then 2 else 0) +
        (if m = i then 1 else 0) + (if m = j then 1 else 0)) := by
    simp only [pow_add, Finset.prod_mul_distrib, prod_pow_ite_eq, pow_one]
  have hint (k l : Fin d) : Integrable (fun x : Fin d → ℝ ↦ x k ^ 2 * x l ^ 2 * x i * x j)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
    simp_rw [hmon k l]
    exact Integrable.fintype_prod fun m ↦ TauCeti.integrable_pow_gaussianReal 0 1 _
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    have hsum : ∫ x : Fin d → ℝ, (∑ k : Fin d, x k ^ 2) ^ 2 * x i * x i
        ∂Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) =
        ∑ k : Fin d, ∑ l : Fin d, (1 + 2 * (if k = l then (1 : ℝ) else 0) +
          2 * (if k = i then (1 : ℝ) else 0) + 2 * (if l = i then (1 : ℝ) else 0) +
          8 * (if k = l ∧ l = i then (1 : ℝ) else 0)) := by
      rw [hexp, integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint k l]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_finsetSum _ fun l _ ↦ hint k l]
      exact Finset.sum_congr rfl fun l _ ↦ by
        simpa [mul_assoc, sq] using integral_pi_gaussian_sq_triple k l i
    have h4 : ∑ k : Fin d, ∑ l : Fin d, (if k = l ∧ l = i then (1 : ℝ) else 0) = 1 := by
      have hk (k : Fin d) : ∑ l : Fin d, (if k = l ∧ l = i then (1 : ℝ) else 0) =
          if k = i then 1 else 0 := by
        by_cases hki : k = i; · subst hki; simp [eq_comm]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hki]
          exact Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h.1.trans h.2) hki
      simp_rw [hk]; simp
    rw [hsum]; simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, ← Finset.mul_sum, Fintype.card_fin]
    rw [h4]; simp [Finset.sum_ite_eq, Finset.sum_ite_eq']; ring
  · simp only [hij, ↓reduceIte]
    have hzero : ∫ x : Fin d → ℝ, (∑ k : Fin d, x k ^ 2) ^ 2 * x i * x j
        ∂Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) = 0 := by
      rw [hexp, integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint k l]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [integral_finsetSum _ fun l _ ↦ hint k l]
      refine Finset.sum_eq_zero fun l _ ↦ ?_; simp_rw [hmon k l]
      refine integral_pi_prod_pow_eq_zero_of_odd_coord _ (i := i) ?_
      by_cases hik : i = k
      · subst hik; by_cases hil : i = l; · subst hil; exact ⟨2, by simp [hij]⟩
        · exact ⟨1, by simp [hij, hil]⟩
      · by_cases hil : i = l; · subst hil; exact ⟨1, by simp [hij, hik]⟩
        · exact ⟨0, by simp [hij, hik, hil]⟩
    rw [hzero, mul_zero, mul_zero]

/-- **6th centered isotropic moment**:
`∫ ‖v - u‖^6 * M(v) dv = d * (d + 2) * (d + 4) * ρ * (R * T)^3`. -/
theorem integral_norm_sub_pow_six_mul_maxwellianRT {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    ∫ v, ‖v - u‖ ^ 6 * maxwellianRT R ρ u T v =
      (d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4) * ρ * (R * T) ^ 3 := by
  rw [show (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v - u‖ ^ 6 * maxwellianRT R ρ u T v) =
      fun v ↦ ∑ i : Fin d, ‖v - u‖ ^ 4 * (v i - u i) * (v i - u i) * maxwellianRT R ρ u T v by
      ext v; rw [show ‖v - u‖ ^ 6 = ‖v - u‖ ^ 4 * ‖v - u‖ ^ 2 by ring,
        EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [PiLp.sub_apply]; ring,
    integral_finsetSum _ fun i _ ↦
      integrable_sub_coord_pow_mul_norm_sub_pow_mul_maxwellianRT ρ u hR hT 4 i i]
  simp [integral_norm_sub_pow_four_mul_sub_coord_sq_mul_maxwellianRT ρ u hR hT]; ring

end GaussianMoments

/-! ### 3. Maxwellian-Weighted Velocity Space `L²_v(M⁻¹ dv)` -/

section WeightedSpace

/-- The Maxwellian-weighted velocity measure `M(v)⁻¹ dv` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def velWeightMeasure {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity (fun v ↦ ENNReal.ofReal (maxwellianRT R ρ u T v)⁻¹)

/-- Defining formula for `velWeightMeasure`. -/
theorem velWeightMeasure_def {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    velWeightMeasure R ρ u T =
      volume.withDensity (fun v ↦ ENNReal.ofReal (maxwellianRT R ρ u T v)⁻¹) := rfl

/-- The Maxwellian-weighted Hilbert space `L²_v(M⁻¹ dv)` on `EuclideanSpace ℝ (Fin d)`. -/
abbrev WeightedVelL2 {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) : Type :=
  Lp ℝ 2 (velWeightMeasure R ρ u T)

/-- `velWeightMeasure R ρ u T` is absolutely continuous with respect to `volume`. -/
theorem velWeightMeasure_absolutelyContinuous_volume {d : ℕ} (R ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) : velWeightMeasure R ρ u T ≪ volume :=
  withDensity_absolutelyContinuous _ _

/-- When `R > 0`, `ρ > 0`, `T > 0`, `volume ≪ velWeightMeasure R ρ u T`. -/
theorem volume_absolutelyContinuous_velWeightMeasure {d : ℕ} {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    volume ≪ velWeightMeasure R ρ u T := by
  rw [velWeightMeasure_def]
  exact absolutelyContinuous_withDensity_ofReal (measurable_maxwellianRT R ρ u T).inv.aemeasurable
    (Filter.Eventually.of_forall fun v ↦ inv_pos.mpr (maxwellianRT_pos hR hρ hT v))

/-- Almost-everywhere predicates agree between `velWeightMeasure R ρ u T` and `volume`. -/
theorem ae_velWeightMeasure_iff {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) {P : EuclideanSpace ℝ (Fin d) → Prop} :
    (∀ᵐ v ∂velWeightMeasure R ρ u T, P v) ↔ (∀ᵐ v ∂volume, P v) :=
  ⟨fun h ↦ h.filter_mono (volume_absolutelyContinuous_velWeightMeasure hR hρ hT).ae_le,
   fun h ↦ h.filter_mono (velWeightMeasure_absolutelyContinuous_volume R ρ u T).ae_le⟩

/-- Almost-everywhere equality agrees between `velWeightMeasure R ρ u T` and `volume`. -/
theorem ae_eq_velWeightMeasure_iff {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) {f g : EuclideanSpace ℝ (Fin d) → ℝ} :
    (f =ᵐ[velWeightMeasure R ρ u T] g) ↔ (f =ᵐ[volume] g) := ae_velWeightMeasure_iff hR hρ hT

/-- Unitary equivalence `L²_v(M⁻¹ dv) ≃ₗᵢ[ℝ] L²_v(dv)` given by multiplying by `M⁻¹/²`. -/
def velWeightedToL2Vol {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    WeightedVelL2 R ρ u T ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  TauCeti.weightL2Isometry ℝ volume (fun v ↦ (maxwellianRT R ρ u T v)⁻¹)
    (Filter.Eventually.of_forall fun v ↦ inv_pos.mpr (maxwellianRT_pos hR hρ hT v))
    (measurable_maxwellianRT R ρ u T).inv.aemeasurable

/-- Defining formula for `velWeightedToL2Vol`. -/
theorem velWeightedToL2Vol_def {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    velWeightedToL2Vol hR hρ hT = TauCeti.weightL2Isometry ℝ volume
      (fun v ↦ (maxwellianRT R ρ u T v)⁻¹)
      (Filter.Eventually.of_forall fun v ↦ inv_pos.mpr (maxwellianRT_pos hR hρ hT v))
      (measurable_maxwellianRT R ρ u T).inv.aemeasurable := by rfl

/-- Almost-everywhere formula for `velWeightedToL2Vol`: multiplication by `√(M⁻¹)`. -/
theorem coeFn_velWeightedToL2Vol {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (g : WeightedVelL2 R ρ u T) :
    velWeightedToL2Vol hR hρ hT g =ᵐ[volume] fun v ↦ √(maxwellianRT R ρ u T v)⁻¹ * g v := by
  have h1 : velWeightedToL2Vol hR hρ hT g =ᵐ[volume] fun v ↦ √(maxwellianRT R ρ u T v)⁻¹ • g v :=
    TauCeti.coeFn_weightL2Isometry ℝ volume (fun v ↦ (maxwellianRT R ρ u T v)⁻¹)
      (Filter.Eventually.of_forall fun v ↦ inv_pos.mpr (maxwellianRT_pos hR hρ hT v))
      (measurable_maxwellianRT R ρ u T).inv.aemeasurable g
  exact h1.mono fun v hv ↦ by simpa [smul_eq_mul] using hv

/-- Almost-everywhere formula for `(velWeightedToL2Vol hR hρ hT).symm`: multiplication by `√M`. -/
theorem coeFn_velWeightedToL2Vol_symm {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (h : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (velWeightedToL2Vol (u := u) hR hρ hT).symm h =ᵐ[volume]
      fun v ↦ √(maxwellianRT R ρ u T v) * h v := by
  have h1 : (velWeightedToL2Vol (u := u) hR hρ hT).symm h =ᵐ[volume]
      fun v ↦ (√(maxwellianRT R ρ u T v)⁻¹)⁻¹ • h v :=
    TauCeti.coeFn_weightL2Isometry_symm ℝ volume (fun v ↦ (maxwellianRT R ρ u T v)⁻¹)
      (Filter.Eventually.of_forall fun v ↦ inv_pos.mpr (maxwellianRT_pos hR hρ hT v))
      (measurable_maxwellianRT R ρ u T).inv.aemeasurable h
  exact h1.mono fun v hv ↦ by dsimp only at hv ⊢; rw [hv, smul_eq_mul, Real.sqrt_inv, inv_inv]

/-- `ψ * M` belongs to `L²(M⁻¹ dv)` whenever `ψ` is measurable and `ψ² * M` is integrable. -/
theorem memLp_mul_maxwellianRT_velWeightMeasure {d : ℕ} {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψm : AEStronglyMeasurable ψ volume)
    (hψ2 : Integrable (fun v ↦ ψ v ^ 2 * maxwellianRT R ρ u T v) volume) :
    MemLp (fun v ↦ ψ v * maxwellianRT R ρ u T v) 2 (velWeightMeasure R ρ u T) := by
  have hmeas : AEStronglyMeasurable (fun v ↦ ψ v * maxwellianRT R ρ u T v)
      (velWeightMeasure R ρ u T) := (hψm.mul (measurable_maxwellianRT R ρ u T).aestronglyMeasurable
    ).mono_ac (velWeightMeasure_absolutelyContinuous_volume R ρ u T)
  have hm_inv : Measurable (fun v ↦ ENNReal.ofReal (maxwellianRT R ρ u T v)⁻¹) :=
    (measurable_maxwellianRT R ρ u T).inv.ennreal_ofReal
  rw [memLp_two_iff_integrable_sq hmeas, velWeightMeasure_def,
    integrable_withDensity_iff hm_inv (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine hψ2.congr (Filter.Eventually.of_forall fun v ↦ ?_); dsimp only
  have hM := maxwellianRT_ne_zero (u := u) hR hρ hT v
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (maxwellianRT_nonneg hR.le hρ.le hT.le v))]; field_simp

/-- The element of `WeightedVelL2 R ρ u T` represented by `v ↦ ψ v * maxwellianRT R ρ u T v`. -/
def maxwellianMulLp {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm : AEStronglyMeasurable ψ volume)
    (hψ2 : Integrable (fun v ↦ ψ v ^ 2 * maxwellianRT R ρ u T v) volume) :
    WeightedVelL2 R ρ u T := (memLp_mul_maxwellianRT_velWeightMeasure hR hρ hT hψm hψ2).toLp _

/-- Defining formula for `maxwellianMulLp`. -/
theorem maxwellianMulLp_def {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm : AEStronglyMeasurable ψ volume)
    (hψ2 : Integrable (fun v ↦ ψ v ^ 2 * maxwellianRT R ρ u T v) volume) :
    maxwellianMulLp hR hρ hT hψm hψ2 =
      (memLp_mul_maxwellianRT_velWeightMeasure hR hρ hT hψm hψ2).toLp _ := by rfl

/-- Pointwise a.e. representative of `maxwellianMulLp` with respect to Lebesgue measure. -/
theorem coeFn_maxwellianMulLp {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm : AEStronglyMeasurable ψ volume)
    (hψ2 : Integrable (fun v ↦ ψ v ^ 2 * maxwellianRT R ρ u T v) volume) :
    maxwellianMulLp hR hρ hT hψm hψ2 =ᵐ[volume] fun v ↦ ψ v * maxwellianRT R ρ u T v :=
  (ae_eq_velWeightMeasure_iff hR hρ hT).mp (MemLp.coeFn_toLp _)

/-- For any `g ∈ L²(M⁻¹ dv)` and `ψ` with `ψ² * M ∈ L¹(dv)`, `g * ψ` is Lebesgue integrable. -/
theorem integrable_mul_of_weightedVelL2 {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)}
    {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (g : WeightedVelL2 R ρ u T)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψm : AEStronglyMeasurable ψ volume)
    (hψ2 : Integrable (fun v ↦ ψ v ^ 2 * maxwellianRT R ρ u T v) volume) :
    Integrable (fun v ↦ g v * ψ v) volume := by
  have hcongr : Integrable (fun v ↦ g v * (ψ v * maxwellianRT R ρ u T v))
      (volume.withDensity fun v ↦ ENNReal.ofReal (maxwellianRT R ρ u T v)⁻¹) := by
    change Integrable (fun v ↦ g v * (ψ v * maxwellianRT R ρ u T v)) (velWeightMeasure R ρ u T)
    refine (L2.integrable_inner g (maxwellianMulLp hR hρ hT hψm hψ2)).congr ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_mul_maxwellianRT_velWeightMeasure hR hρ hT hψm hψ2)]
      with v hv
    change ⟪g v, (memLp_mul_maxwellianRT_velWeightMeasure hR hρ hT hψm hψ2).toLp _ v⟫_ℝ = _
    rw [hv, RCLike.inner_apply, conj_trivial, mul_comm]
  have hm_inv : Measurable (fun v ↦ ENNReal.ofReal (maxwellianRT R ρ u T v)⁻¹) :=
    (measurable_maxwellianRT R ρ u T).inv.ennreal_ofReal
  rw [integrable_withDensity_iff hm_inv
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hcongr
  refine hcongr.congr (Filter.Eventually.of_forall fun v ↦ ?_); dsimp only
  have hM := maxwellianRT_ne_zero (u := u) hR hρ hT v
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (maxwellianRT_nonneg hR.le hρ.le hT.le v))]; field_simp

/-- Inner product of `g ∈ L²(M⁻¹ dv)` with `ψ * M` on the right equals `∫ g(v) ψ(v) dv`. -/
theorem inner_maxwellianMulLp_right {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)}
    {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (g : WeightedVelL2 R ρ u T)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψm : AEStronglyMeasurable ψ volume)
    (hψ2 : Integrable (fun v ↦ ψ v ^ 2 * maxwellianRT R ρ u T v) volume) :
    ⟪g, maxwellianMulLp hR hρ hT hψm hψ2⟫_ℝ = ∫ v, g v * ψ v := by
  have hcoe : (fun v ↦ ⟪g v, maxwellianMulLp hR hρ hT hψm hψ2 v⟫_ℝ) =ᵐ[velWeightMeasure R ρ u T]
      fun v ↦ (ψ v * maxwellianRT R ρ u T v) * g v := by
    filter_upwards [MemLp.coeFn_toLp
      (memLp_mul_maxwellianRT_velWeightMeasure hR hρ hT hψm hψ2)] with v hv
    change ⟪g v, (memLp_mul_maxwellianRT_velWeightMeasure hR hρ hT hψm hψ2).toLp _ v⟫_ℝ = _
    rw [hv, real_inner_comm, RCLike.inner_apply, conj_trivial]; ring
  have hwd : ∫ v, (ψ v * maxwellianRT R ρ u T v) * g v ∂velWeightMeasure R ρ u T =
      ∫ v, (ψ v * maxwellianRT R ρ u T v) * g v
        ∂(volume.withDensity fun v ↦ ENNReal.ofReal (maxwellianRT R ρ u T v)⁻¹) := rfl
  have hm_inv : Measurable (fun v ↦ ENNReal.ofReal (maxwellianRT R ρ u T v)⁻¹) :=
    (measurable_maxwellianRT R ρ u T).inv.ennreal_ofReal
  rw [L2.inner_def, integral_congr_ae hcoe, hwd, integral_withDensity_eq_integral_toReal_smul hm_inv
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_); dsimp only
  have hM := maxwellianRT_ne_zero (u := u) hR hρ hT v
  rw [smul_eq_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (maxwellianRT_nonneg hR.le hρ.le hT.le v))]
  field_simp

/-- Inner product of two Maxwellian-weighted modes `ψ₁ * M` and `ψ₂ * M` in `L²(M⁻¹ dv)`. -/
theorem inner_maxwellianMulLp_maxwellianMulLp {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)}
    {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ₁m : AEStronglyMeasurable ψ₁ volume)
    (hψ₁2 : Integrable (fun v ↦ ψ₁ v ^ 2 * maxwellianRT R ρ u T v) volume)
    (hψ₂m : AEStronglyMeasurable ψ₂ volume)
    (hψ₂2 : Integrable (fun v ↦ ψ₂ v ^ 2 * maxwellianRT R ρ u T v) volume) :
    ⟪maxwellianMulLp hR hρ hT hψ₁m hψ₁2, maxwellianMulLp hR hρ hT hψ₂m hψ₂2⟫_ℝ =
      ∫ v, ψ₁ v * ψ₂ v * maxwellianRT R ρ u T v := by
  rw [inner_maxwellianMulLp_right hR hρ hT _ hψ₂m hψ₂2]; refine integral_congr_ae ?_
  filter_upwards [coeFn_maxwellianMulLp hR hρ hT hψ₁m hψ₁2] with v hv; rw [hv]; ring

/-- Squared `L²(M⁻¹ dv)` norm of `ψ * M` equals `∫ ψ(v)² M(v) dv`. -/
theorem norm_sq_maxwellianMulLp {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm : AEStronglyMeasurable ψ volume)
    (hψ2 : Integrable (fun v ↦ ψ v ^ 2 * maxwellianRT R ρ u T v) volume) :
    ‖maxwellianMulLp hR hρ hT hψm hψ2‖ ^ 2 = ∫ v, ψ v ^ 2 * maxwellianRT R ρ u T v := by
  rw [← real_inner_self_eq_norm_sq, inner_maxwellianMulLp_maxwellianMulLp]
  exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by ring)

/-- Sharp Cauchy--Schwarz `L¹` moment bound:
`∫ |g(v) * ψ(v)| dv ≤ ‖g‖_{L²(M⁻¹)} * √(∫ ψ(v)² M(v) dv)`. -/
theorem integral_abs_mul_le_norm_mul_sqrt {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)}
    {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (g : WeightedVelL2 R ρ u T)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψm : AEStronglyMeasurable ψ volume)
    (hψ2 : Integrable (fun v ↦ ψ v ^ 2 * maxwellianRT R ρ u T v) volume) :
    ∫ v, |g v * ψ v| ≤ ‖g‖ * √(∫ v, ψ v ^ 2 * maxwellianRT R ρ u T v) := by
  have hgabs_mem : MemLp (fun v ↦ ‖g v‖) 2 (velWeightMeasure R ρ u T) := (Lp.memLp g).norm
  let gabs : WeightedVelL2 R ρ u T := hgabs_mem.toLp _
  have hgabs_norm : ‖gabs‖ = ‖g‖ := by
    rw [Lp.norm_toLp _ hgabs_mem, Lp.norm_def, eLpNorm_norm (⇑g) (Lp.aestronglyMeasurable g),
      ← Lp.norm_def]
  let f := maxwellianMulLp hR hρ hT hψm.norm (by simpa only [Real.norm_eq_abs, sq_abs] using hψ2)
  have hcs : ⟪gabs, f⟫_ℝ ≤ ‖gabs‖ * ‖f‖ := real_inner_le_norm gabs f
  have hlhs : ⟪gabs, f⟫_ℝ = ∫ v, |g v * ψ v| := by
    rw [inner_maxwellianMulLp_right hR hρ hT gabs hψm.norm]; refine integral_congr_ae ?_
    filter_upwards [(ae_eq_velWeightMeasure_iff hR hρ hT).mp hgabs_mem.coeFn_toLp] with v hv
    rw [hv, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  have hrhs_f : ‖f‖ = √(∫ v, ψ v ^ 2 * maxwellianRT R ρ u T v) := by
    rw [← Real.sqrt_sq (norm_nonneg f), norm_sq_maxwellianMulLp]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [hlhs, hgabs_norm, hrhs_f] at hcs; exact hcs

/-- Moment bound `|∫ g(v) * ψ(v) dv| ≤ ‖g‖_{L²(M⁻¹)} * √(∫ ψ(v)² M(v) dv)`. -/
theorem abs_integral_mul_le_norm_mul_sqrt {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)}
    {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (g : WeightedVelL2 R ρ u T)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψm : AEStronglyMeasurable ψ volume)
    (hψ2 : Integrable (fun v ↦ ψ v ^ 2 * maxwellianRT R ρ u T v) volume) :
    |∫ v, g v * ψ v| ≤ ‖g‖ * √(∫ v, ψ v ^ 2 * maxwellianRT R ρ u T v) := by
  calc |∫ v, g v * ψ v| = ‖∫ v, g v * ψ v‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ v, ‖g v * ψ v‖ := norm_integral_le_integral_norm _
    _ = ∫ v, |g v * ψ v| := by simp_rw [Real.norm_eq_abs]
    _ ≤ ‖g‖ * √(∫ v, ψ v ^ 2 * maxwellianRT R ρ u T v) :=
      integral_abs_mul_le_norm_mul_sqrt hR hρ hT g hψm hψ2

end WeightedSpace

end Papers.arxiv_2511_05514
