module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Brunello, Vsevolod Chestnov, Giulio
   Crisanti, Mathieu Giroux, Sid Smith, "Gravitational waveforms from restriction theory and
   rapid-decay homology", arXiv:2510.26874 (v1), https://arxiv.org/abs/2510.26874. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Soft and Post-Newtonian Boundary Integrals and Companion Tensor Algebra

Formalizes Appendices A and C (`Sections/appA_BoundarySoft.tex`, `Sections/appC_method.tex`)
and matching Section 5 boundary constants (`Sections/Soft_expansion.tex:231, 318, 324`) of
`arXiv:2510.26874v1`.

## Source correspondence

* `Sections/appA_BoundarySoft.tex`: `integral_inv_sq_sub_sub_one`,
  `artanh_inv_sqrt_five_eq_log_phi`, `softBoundaryConstApp`, `hardBoundaryConstApp`,
  `tendsto_softBoundaryConstApp_add_hardBoundaryConstApp`,
  `tendsto_mul_softBoundaryConstApp_add_hardBoundaryConstApp`, `schwinger_inv_pow`,
  `gaussian_fourier_2d`, `integrableOn_schwinger_besselK_zero`, `integral_schwinger_besselK_zero`,
  `integrableOn_schwinger_besselK_one`, `integral_schwinger_besselK_one`,
  `deriv_neg_besselK_zero`, `mul_deriv_neg_besselK_zero`, `deriv_mul_besselK_one`,
  `mul_deriv_mul_besselK_one`, `fourier_2d_inv_sq_add_one_sq`.
* `Sections/Soft_expansion.tex`: `integral_inv_sq_sub_sub_one_eq_log_phi`, `softBoundaryConst`,
  `hardBoundaryConst`, `softBoundaryConst_add_hardBoundaryConst_ofReal`,
  `tendsto_softBoundaryConst_add_hardBoundaryConst`.
* `Sections/appC_method.tex`: `compVar`, `compDeriv`, `compInvVar`,
  `compVar_mulVec`, `compDeriv_mulVec`, `compInvVar_mulVec`, `compVar_pow_apply`,
  `compVar_nilpotent`, `compInvVar_mul_compVar`, `comp_weyl_commutator`, `comp_denom_isUnit`,
  `compDerivPrinted`, `compDeriv_erratum_counterexample`, `compDerivBlock`,
  `companionLinearSystem`, `companionLinearSystem_mulVec_eq_zero_iff`.
-/

namespace Papers.arxiv_2510_26874

open Filter Set MeasureTheory
open scoped Real Topology InnerProductSpace RealInnerProductSpace Matrix

public section

/-! ## Appendix A (Part 1): Soft Feynman Integral and Pole Cancellation -/

private lemma one_lt_sqrt_five : (1 : ℝ) < √5 := by rw [Real.lt_sqrt zero_le_one]; norm_num

/-- Soft Feynman-parameter boundary integral (`appA_BoundarySoft.tex:44, 49`). -/
theorem integral_inv_sq_sub_sub_one :
    ∫ x in (0 : ℝ)..1, (x ^ 2 - x - 1)⁻¹ = -(4 / √5) * Real.artanh (1 / √5) := by
  have h5pos : (0 : ℝ) < √5 := by positivity
  have h5sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1lt : (1 : ℝ) < √5 := one_lt_sqrt_five
  let F : ℝ → ℝ := fun x ↦ -(2 / √5) * Real.artanh ((2 * x - 1) / √5)
  have hmem : ∀ x ∈ uIcc (0 : ℝ) 1, (2 * x - 1) / √5 ∈ Ioo (-1 : ℝ) 1 := by
    intro x hx; rw [uIcc_of_le zero_le_one] at hx
    exact ⟨(lt_div_iff₀ h5pos).mpr (by linarith [hx.1, hx.2]),
      (div_lt_one h5pos).mpr (by linarith [hx.1, hx.2])⟩
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F (x ^ 2 - x - 1)⁻¹ x := by
    intro x hx
    have hg : HasDerivAt (fun t : ℝ ↦ (2 * t - 1) / √5) (2 / √5) x := by
      simpa using (((hasDerivAt_id x).const_mul 2).sub_const 1).div_const √5
    refine ((hg.artanh (hmem x hx)).const_mul (-(2 / √5))).congr_deriv ?_
    have hid : 1 - ((2 * x - 1) / √5) ^ 2 = -(4 / 5) * (x ^ 2 - x - 1) := by
      field_simp [h5pos.ne']; rw [h5sq]; ring
    have hcoeff : -(2 / √5) * (2 / √5) * (-(4 / 5))⁻¹ = 1 := by
      field_simp [h5pos.ne']; rw [h5sq]; norm_num
    rw [hid, show -(2 / √5) * ((-(4 / 5) * (x ^ 2 - x - 1))⁻¹ * (2 / √5)) =
      (-(2 / √5) * (2 / √5) * (-(4 / 5))⁻¹) * (x ^ 2 - x - 1)⁻¹ by rw [mul_inv]; ring,
      hcoeff, one_mul]
  have hint : IntervalIntegrable (fun x : ℝ ↦ (x ^ 2 - x - 1)⁻¹) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le zero_le_one]; exact ContinuousOn.inv₀ (by fun_prop) fun x hx ↦
        (by nlinarith [hx.1, hx.2] : x ^ 2 - x - 1 < 0).ne)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; dsimp only [F]
  rw [show (2 * (0 : ℝ) - 1) / √5 = -(1 / √5) by ring,
    show (2 * (1 : ℝ) - 1) / √5 = 1 / √5 by ring, Real.artanh_neg_eq_neg_artanh]; ring

/-- `Real.artanh (1 / √5) = Real.log Real.goldenRatio` (`appA_BoundarySoft.tex:49`). -/
theorem artanh_inv_sqrt_five_eq_log_phi : Real.artanh (1 / √5) = Real.log Real.goldenRatio := by
  rw [Real.artanh]; have h5pos : (0 : ℝ) < √5 := by positivity
  have h5sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne : √5 - 1 ≠ 0 := by linarith [one_lt_sqrt_five]
  have hquot : (1 + 1 / √5) / (1 - 1 / √5) = Real.goldenRatio ^ 2 := by
    rw [Real.goldenRatio]; field_simp [h5pos.ne', hne]
    rw [show (1 + √5) ^ 2 = 6 + 2 * √5 by linear_combination h5sq]
    linear_combination -2 * h5sq
  rw [hquot, Real.sqrt_sq Real.goldenRatio_pos.le]

/-- Logarithmic form of the soft Feynman-parameter integral (`Soft_expansion.tex:318`). -/
theorem integral_inv_sq_sub_sub_one_eq_log_phi :
    ∫ x in (0 : ℝ)..1, (x ^ 2 - x - 1)⁻¹ = -(4 / √5) * Real.log Real.goldenRatio := by
  rw [integral_inv_sq_sub_sub_one, artanh_inv_sqrt_five_eq_log_phi]

/-- Soft-region boundary constant `-Γ(ε) / (4π)^{1 - ε}` (`appA_BoundarySoft.tex:21`). -/
noncomputable def softBoundaryConstApp (ε : ℝ) : ℝ := -Real.Gamma ε / (4 * Real.pi) ^ (1 - ε)

/-- Explicit defining formula for `softBoundaryConstApp`. -/
theorem softBoundaryConstApp_def (ε : ℝ) :
    softBoundaryConstApp ε = -Real.Gamma ε / (4 * Real.pi) ^ (1 - ε) := by rfl

/-- Hard-region boundary constant `-Γ(-ε) / (4 π^{1 - ε})` (`appA_BoundarySoft.tex:21`). -/
noncomputable def hardBoundaryConstApp (ε : ℝ) : ℝ := -Real.Gamma (-ε) / (4 * Real.pi ^ (1 - ε))

/-- Explicit defining formula for `hardBoundaryConstApp`. -/
theorem hardBoundaryConstApp_def (ε : ℝ) :
    hardBoundaryConstApp ε = -Real.Gamma (-ε) / (4 * Real.pi ^ (1 - ε)) := by rfl

/-- Soft-region boundary constant `i (-1)^ε Γ(ε) / (4π)^{1 - ε}` (`Soft_expansion.tex:324`). -/
noncomputable def softBoundaryConst (ε : ℂ) : ℂ :=
  Complex.I * (-1 : ℂ) ^ ε * Complex.Gamma ε / (4 * (Real.pi : ℂ)) ^ (1 - ε)

/-- Explicit defining formula for `softBoundaryConst`. -/
theorem softBoundaryConst_def (ε : ℂ) : softBoundaryConst ε =
    Complex.I * (-1 : ℂ) ^ ε * Complex.Gamma ε / (4 * (Real.pi : ℂ)) ^ (1 - ε) := by rfl

/-- Hard-region boundary constant `i (-1)^ε Γ(-ε) / (4 π^{1 - ε})` (`Soft_expansion.tex:231`). -/
noncomputable def hardBoundaryConst (ε : ℂ) : ℂ :=
  Complex.I * (-1 : ℂ) ^ ε * Complex.Gamma (-ε) / (4 * (Real.pi : ℂ) ^ (1 - ε))

/-- Explicit defining formula for `hardBoundaryConst`. -/
theorem hardBoundaryConst_def (ε : ℂ) : hardBoundaryConst ε =
    Complex.I * (-1 : ℂ) ^ ε * Complex.Gamma (-ε) / (4 * (Real.pi : ℂ) ^ (1 - ε)) := by rfl

/-- Relation between `Soft_expansion.tex:231, 324` and `appA_BoundarySoft.tex:21`. -/
theorem softBoundaryConst_add_hardBoundaryConst_ofReal (ε : ℝ) :
    softBoundaryConst (ε : ℂ) + hardBoundaryConst (ε : ℂ) =
      -Complex.I * (-1 : ℂ) ^ (ε : ℂ) *
        ((softBoundaryConstApp ε + hardBoundaryConstApp ε : ℝ) : ℂ) := by
  have h4pi : (0 : ℝ) ≤ 4 * Real.pi := by positivity
  rw [softBoundaryConst_def, hardBoundaryConst_def, softBoundaryConstApp_def,
    hardBoundaryConstApp_def, show (1 : ℂ) - (ε : ℂ) = ((1 - ε : ℝ) : ℂ) by push_cast; ring,
    show -(ε : ℂ) = ((-ε : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    show (4 * (Real.pi : ℂ)) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow h4pi, ← Complex.ofReal_cpow Real.pi_pos.le]
  push_cast; ring

private lemma hasDerivAt_const_rpow_sub_one {c : ℝ} (hc : 0 < c) :
    HasDerivAt (fun ε : ℝ ↦ c ^ (ε - 1)) (c⁻¹ * Real.log c) 0 := by
  rw [show (fun ε : ℝ ↦ c ^ (ε - 1)) = fun ε ↦ Real.exp (Real.log c * (ε - 1)) from
    funext fun ε ↦ Real.rpow_def_of_pos hc (ε - 1)]
  refine (((hasDerivAt_id (0 : ℝ)).sub_const 1).const_mul (Real.log c) |>.congr_deriv
    (by ring)).exp.congr_deriv ?_
  rw [id, zero_sub, mul_neg_one, Real.exp_neg, Real.exp_log hc]

/-- Pole cancellation (`appA_BoundarySoft.tex:23`):
`softBoundaryConstApp ε + hardBoundaryConstApp ε` has a finite limit as `ε → 0`. -/
theorem tendsto_softBoundaryConstApp_add_hardBoundaryConstApp :
    Tendsto (fun ε : ℝ ↦ softBoundaryConstApp ε + hardBoundaryConstApp ε)
      (𝓝[≠] 0) (𝓝 (-(2 * deriv Real.Gamma 1 + Real.log 4) / (4 * Real.pi))) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos; have h4pi : (0 : ℝ) < 4 * Real.pi := by positivity
  let f₁ : ℝ → ℝ := fun ε ↦ -Real.Gamma (1 + ε) * (4 * Real.pi) ^ (ε - 1)
  let f₂ : ℝ → ℝ := fun ε ↦ Real.Gamma (1 - ε) * (Real.pi ^ (ε - 1) / 4)
  have hG1 : HasDerivAt Real.Gamma (deriv Real.Gamma 1) 1 :=
    (Real.hasDerivAt_Gamma_of_pos zero_lt_one).differentiableAt.hasDerivAt
  have hGp : HasDerivAt (fun ε : ℝ ↦ -Real.Gamma (1 + ε)) (-deriv Real.Gamma 1) 0 :=
    (((show HasDerivAt Real.Gamma (deriv Real.Gamma 1) (1 + 0) by simpa using hG1).comp 0
      ((hasDerivAt_id (0 : ℝ)).const_add 1)).congr_deriv (by ring)).neg
  have hGm : HasDerivAt (fun ε : ℝ ↦ Real.Gamma (1 - ε)) (-deriv Real.Gamma 1) 0 :=
    ((show HasDerivAt Real.Gamma (deriv Real.Gamma 1) (1 - 0) by simpa using hG1).comp 0
      (by simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1)).congr_deriv (by ring)
  have hlog : Real.log (4 * Real.pi) = Real.log 4 + Real.log Real.pi :=
    Real.log_mul (by norm_num) hpi.ne'
  have hsum : HasDerivAt (f₁ + f₂) (-(2 * deriv Real.Gamma 1 + Real.log 4) / (4 * Real.pi)) 0 := by
    refine ((hGp.mul (hasDerivAt_const_rpow_sub_one h4pi)).add
      (hGm.mul ((hasDerivAt_const_rpow_sub_one hpi).div_const 4))).congr_deriv ?_
    simp only [zero_sub, add_zero, sub_zero, Real.Gamma_one, Real.rpow_neg_one, hlog]
    field_simp [hpi.ne']; ring
  have h0 : (f₁ + f₂) 0 = 0 := by
    simp only [Pi.add_apply, f₁, f₂, add_zero, sub_zero, zero_sub, Real.Gamma_one,
      Real.rpow_neg_one]; field_simp [hpi.ne']; ring
  refine hsum.tendsto_slope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
  rw [slope_def_field, sub_zero, h0, sub_zero, softBoundaryConstApp_def, hardBoundaryConstApp_def]
  have hGpos : Real.Gamma (1 + ε) = ε * Real.Gamma ε := by
    rw [add_comm]; exact Real.Gamma_add_one hε
  have hGneg : Real.Gamma (1 - ε) = (-ε) * Real.Gamma (-ε) := by
    rw [sub_eq_add_neg, add_comm]; exact Real.Gamma_add_one (neg_ne_zero.mpr hε)
  dsimp only [Pi.add_apply, f₁, f₂]
  rw [hGpos, hGneg, div_eq_mul_inv (-(Real.Gamma ε)), div_eq_mul_inv (-(Real.Gamma (-ε))),
    mul_inv, show (Real.pi ^ (1 - ε))⁻¹ = Real.pi ^ (ε - 1) by rw [← Real.rpow_neg hpi.le, neg_sub],
    show ((4 * Real.pi) ^ (1 - ε))⁻¹ = (4 * Real.pi) ^ (ε - 1) by
      rw [← Real.rpow_neg h4pi.le, neg_sub]]
  field_simp [hε]

/-- Residue cancellation: `ε * (softBoundaryConstApp ε + hardBoundaryConstApp ε) → 0`. -/
theorem tendsto_mul_softBoundaryConstApp_add_hardBoundaryConstApp :
    Tendsto (fun ε : ℝ ↦ ε * (softBoundaryConstApp ε + hardBoundaryConstApp ε))
      (𝓝 0) (𝓝 0) := by
  have hlim : Tendsto (fun ε : ℝ ↦ ε * (softBoundaryConstApp ε + hardBoundaryConstApp ε))
      (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).mul
      tendsto_softBoundaryConstApp_add_hardBoundaryConstApp
  have hf0 : (fun ε : ℝ ↦ ε * (softBoundaryConstApp ε + hardBoundaryConstApp ε)) 0 = 0 :=
    zero_mul _
  have hca : ContinuousAt
      (fun ε : ℝ ↦ ε * (softBoundaryConstApp ε + hardBoundaryConstApp ε)) 0 :=
    continuousAt_iff_punctured_nhds.mpr (by simpa [hf0] using hlim)
  simpa [hf0] using hca.tendsto

/-- Pole cancellation for the `Soft_expansion.tex:231, 324` boundary constants as `ε → 0`. -/
theorem tendsto_softBoundaryConst_add_hardBoundaryConst :
    Tendsto (fun ε : ℝ ↦ softBoundaryConst (ε : ℂ) + hardBoundaryConst (ε : ℂ)) (𝓝[≠] 0)
      (𝓝 (Complex.I * (((2 * deriv Real.Gamma 1 + Real.log 4) / (4 * Real.pi) : ℝ) : ℂ))) := by
  have hpow : Tendsto (fun ε : ℝ ↦ (-1 : ℂ) ^ (ε : ℂ)) (𝓝[≠] 0) (𝓝 1) := by
    rw [show (fun ε : ℝ ↦ (-1 : ℂ) ^ (ε : ℂ)) =
      fun ε : ℝ ↦ Complex.exp (Complex.log (-1) * (ε : ℂ)) from
        funext fun ε ↦ Complex.cpow_def_of_ne_zero (by norm_num) (ε : ℂ)]
    have hcont : Continuous fun ε : ℝ ↦ Complex.exp (Complex.log (-1) * (ε : ℂ)) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmul := ((tendsto_const_nhds (x := -Complex.I)).mul hpow).mul
    ((Complex.continuous_ofReal.tendsto _).comp
      tendsto_softBoundaryConstApp_add_hardBoundaryConstApp)
  rw [show (-Complex.I * 1) * ((-(2 * deriv Real.Gamma 1 + Real.log 4) / (4 * Real.pi) : ℝ) : ℂ) =
    Complex.I * (((2 * deriv Real.Gamma 1 + Real.log 4) / (4 * Real.pi) : ℝ) : ℂ) by
      push_cast; ring] at hmul
  exact hmul.congr' (Eventually.of_forall fun ε ↦
    (softBoundaryConst_add_hardBoundaryConst_ofReal ε).symm)

/-! ## Appendix A (Part 2): Post-Newtonian Schwinger Integrals and Bessel Identities -/

/-- Schwinger parameterization `A⁻¹ ^ n = (Γ(n))⁻¹ ∫_{0}^{∞} α^{n - 1} e^{-α A} dα`
(`appA_BoundarySoft.tex:58`). -/
theorem schwinger_inv_pow {n : ℕ} (hn : 1 ≤ n) {A : ℝ} (hA : 0 < A) :
    (A : ℝ)⁻¹ ^ n =
      (Real.Gamma n)⁻¹ * ∫ α in Ioi (0 : ℝ), α ^ ((n : ℝ) - 1) * Real.exp (-α * A) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [show (∫ α in Ioi (0 : ℝ), α ^ ((n : ℝ) - 1) * Real.exp (-α * A)) =
      ∫ α in Ioi (0 : ℝ), α ^ ((n : ℝ) - 1) * Real.exp (-(A * α)) from
    setIntegral_congr_fun measurableSet_Ioi fun α _ ↦ by ring_nf,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hn0 hA, ← mul_assoc, mul_right_comm,
    inv_mul_cancel₀ (Real.Gamma_pos_of_pos hn0).ne', one_mul, one_div, Real.rpow_natCast]

/-- 2D Gaussian Fourier transform (`appA_BoundarySoft.tex:75-80`) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem gaussian_fourier_2d {α : ℝ} (hα : 0 < α) (b : EuclideanSpace ℝ (Fin 2)) :
    ((2 * Real.pi : ℂ)⁻¹ ^ 2) * ∫ q : EuclideanSpace ℝ (Fin 2),
        Complex.exp (-Complex.I * (⟪b, q⟫ : ℂ) - (α : ℂ) * ‖q‖ ^ 2) =
      (4 * (Real.pi : ℂ) * (α : ℂ))⁻¹ * Complex.exp (-((‖b‖ ^ 2 : ℝ) / (4 * α) : ℂ)) := by
  rw [show (∫ q : EuclideanSpace ℝ (Fin 2),
      Complex.exp (-Complex.I * (⟪b, q⟫ : ℂ) - (α : ℂ) * ‖q‖ ^ 2)) =
      ∫ q : EuclideanSpace ℝ (Fin 2), Complex.exp (-(α : ℂ) * ‖q‖ ^ 2 + (-Complex.I) * ⟪b, q⟫) from
      integral_congr_ae (Eventually.of_forall fun q ↦ congrArg Complex.exp (by ring)),
    GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
      (by simpa using hα) (-Complex.I) b,
    show (Fintype.card (Fin 2) / 2 : ℂ) = 1 by norm_num, Complex.cpow_one,
    show (-Complex.I) ^ 2 * (‖b‖ ^ 2 : ℂ) / (4 * (α : ℂ)) = -((‖b‖ ^ 2 : ℝ) / (4 * α) : ℂ) by
      rw [neg_sq, Complex.I_sq]; push_cast; ring]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr hα.ne']
  norm_num

private lemma schwinger_bessel_arg {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    -(r / 2 * u) - r ^ 2 / (4 * (r / 2 * u)) = -(r / 2) * (u + u⁻¹) := by
  field_simp [hr.ne', hu.ne']; ring

private lemma integrableOn_Ioi_comp_mul_left_iff {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x ↦ f (c * x)) (Ioi 0) ↔ IntegrableOn f (Ioi 0) := by
  rw [← integrable_indicator_iff measurableSet_Ioi, ← integrable_indicator_iff measurableSet_Ioi,
    show (Ioi (0 : ℝ)).indicator (fun x ↦ f (c * x)) =
      fun x : ℝ ↦ (Ioi (0 : ℝ)).indicator f (c * x) from funext fun x ↦ by
        by_cases hx : 0 < x
        · simp [Set.indicator_of_mem, hx, mul_pos hc hx]
        · simp [Set.indicator_of_notMem, hx, show ¬ (0 < c * x) by nlinarith]]
  exact MeasureTheory.integrable_comp_mul_left_iff ((Ioi (0 : ℝ)).indicator f) hc.ne'

/-- Integrability of the `K_0` Schwinger integrand on `(0, ∞)` for `0 < r`. -/
theorem integrableOn_schwinger_besselK_zero {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun α : ℝ ↦ α⁻¹ * Real.exp (-α - r ^ 2 / (4 * α))) (Ioi 0) := by
  rw [← integrableOn_Ioi_comp_mul_left_iff (half_pos hr)]
  refine ((Real.integrableOn_bassetMacdonald 0 hr).const_mul (r / 2)⁻¹).congr
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_)
  dsimp only; rw [zero_sub, Real.rpow_neg_one u, schwinger_bessel_arg hr hu]
  field_simp [hr.ne', hu.ne']

/-- Schwinger representation of `K_0` (`appA_BoundarySoft.tex:80-83`) for `0 < r`. -/
theorem integral_schwinger_besselK_zero {r : ℝ} (hr : 0 < r) :
    ∫ α in Ioi (0 : ℝ), α⁻¹ * Real.exp (-α - r ^ 2 / (4 * α)) = 2 * Real.besselK 0 r := by
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi'
    (fun α : ℝ ↦ α⁻¹ * Real.exp (-α - r ^ 2 / (4 * α))) 0 (half_pos hr)
  rw [mul_zero] at hsub
  rw [← hsub, Real.besselK_eq_basset_integral 0 hr, smul_eq_mul, ← integral_const_mul,
    show (∫ u in Ioi (0 : ℝ), (r / 2) * ((r / 2 * u)⁻¹ *
        Real.exp (-(r / 2 * u) - r ^ 2 / (4 * (r / 2 * u))))) =
      ∫ u in Ioi (0 : ℝ), u ^ ((0 : ℝ) - 1) * Real.exp (-(r / 2) * (u + u⁻¹)) from
    setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ by
      rw [zero_sub, Real.rpow_neg_one u, schwinger_bessel_arg hr hu]; field_simp [hr.ne', hu.ne']]
  ring

/-- Integrability of the `K_1` Schwinger integrand on `(0, ∞)` for `0 < r`. -/
theorem integrableOn_schwinger_besselK_one {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun α : ℝ ↦ Real.exp (-α - r ^ 2 / (4 * α))) (Ioi 0) := by
  rw [← integrableOn_Ioi_comp_mul_left_iff (half_pos hr)]
  refine (Real.integrableOn_bassetMacdonald 1 hr).congr
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_)
  dsimp only; rw [sub_self, Real.rpow_zero, one_mul, schwinger_bessel_arg hr hu]

/-- Schwinger representation of `K_1` (`appA_BoundarySoft.tex:107-108`) for `0 < r`. -/
theorem integral_schwinger_besselK_one {r : ℝ} (hr : 0 < r) :
    ∫ α in Ioi (0 : ℝ), Real.exp (-α - r ^ 2 / (4 * α)) = r * Real.besselK 1 r := by
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi'
    (fun α : ℝ ↦ Real.exp (-α - r ^ 2 / (4 * α))) 0 (half_pos hr)
  rw [mul_zero] at hsub
  rw [← hsub, Real.besselK_eq_basset_integral 1 hr, smul_eq_mul,
    show ∫ u in Ioi (0 : ℝ), Real.exp (-(r / 2 * u) - r ^ 2 / (4 * (r / 2 * u))) =
      ∫ u in Ioi (0 : ℝ), u ^ ((1 : ℝ) - 1) * Real.exp (-(r / 2) * (u + u⁻¹)) from
    setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ by
      rw [sub_self, Real.rpow_zero, one_mul, schwinger_bessel_arg hr hu]]
  ring

/-- Derivative identity corresponding to `J₂ = b · ∂_b J₁` (`appA_BoundarySoft.tex:92`). -/
theorem deriv_neg_besselK_zero {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ ↦ -(1 / (2 * Real.pi)) * Real.besselK 0 t)
      ((1 / (2 * Real.pi)) * Real.besselK 1 r) r := by
  refine ((Real.hasDerivAt_besselK 0 hr).const_mul (-(1 / (2 * Real.pi)))).congr_deriv ?_
  rw [zero_sub, zero_add, Real.besselK_neg_left 1 r]; ring

/-- Radial Euler operator `r * ∂_r` on `-(1 / (2π)) * K_0(r)` (`appA_BoundarySoft.tex:92`). -/
theorem mul_deriv_neg_besselK_zero {r : ℝ} (hr : 0 < r) :
    r * deriv (fun t : ℝ ↦ -(1 / (2 * Real.pi)) * Real.besselK 0 t) r =
      r * Real.besselK 1 r / (2 * Real.pi) := by
  rw [(deriv_neg_besselK_zero hr).deriv]; ring

/-- Derivative identity corresponding to `J₆ = b · ∂_b J₅` (`appA_BoundarySoft.tex:109-110`). -/
theorem deriv_mul_besselK_one {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ ↦ (1 / (4 * Real.pi)) * t * Real.besselK 1 t)
      (-(1 / (4 * Real.pi)) * r * Real.besselK 0 r) r := by
  have ht : HasDerivAt (fun t : ℝ ↦ (1 / (4 * Real.pi)) * t) (1 / (4 * Real.pi)) r := by
    simpa using (hasDerivAt_id r).const_mul (1 / (4 * Real.pi))
  refine (ht.mul (Real.hasDerivAt_besselK 1 hr)).congr_deriv ?_
  have hrec := Real.besselK_add_one_sub_besselK_sub_one 1 hr
  rw [sub_self, show (1 + 1 : ℝ) = 2 by norm_num] at hrec ⊢
  rw [show Real.besselK 2 r = Real.besselK 0 r + 2 / r * Real.besselK 1 r by linarith]
  field_simp [hr.ne']; ring

/-- Radial Euler operator `r * ∂_r` on `(1 / (4π)) * r * K_1(r)` (`appA_BoundarySoft.tex:110`). -/
theorem mul_deriv_mul_besselK_one {r : ℝ} (hr : 0 < r) :
    r * deriv (fun t : ℝ ↦ (1 / (4 * Real.pi)) * t * Real.besselK 1 t) r =
      -r ^ 2 * Real.besselK 0 r / (4 * Real.pi) := by
  rw [(deriv_mul_besselK_one hr).deriv]; ring

/-- Full 2D Schwinger-Fubini evaluation of `J₅` (`appA_BoundarySoft.tex:105-108`) for `b ≠ 0`. -/
theorem fourier_2d_inv_sq_add_one_sq {b : EuclideanSpace ℝ (Fin 2)} (hb : b ≠ 0) :
    ((2 * Real.pi : ℂ)⁻¹ ^ 2) * ∫ q : EuclideanSpace ℝ (Fin 2),
        Complex.exp (-Complex.I * (⟪b, q⟫ : ℂ)) / ((‖q‖ ^ 2 + 1 : ℂ) ^ 2) =
      ((‖b‖ * Real.besselK 1 ‖b‖ / (4 * Real.pi) : ℝ) : ℂ) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ := fun q α ↦
    (α : ℂ) * Complex.exp (-Complex.I * (⟪b, q⟫ : ℂ) - (α : ℂ) * ((‖q‖ ^ 2 + 1 : ℝ) : ℂ))
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod ν) :=
    (show Continuous (Function.uncurry F) by
      unfold Function.uncurry; dsimp only [F]; fun_prop).aestronglyMeasurable
  have hint_q : ∀ᵐ α ∂ν, Integrable (fun q ↦ F q α) μ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with α (hα : 0 < α)
    refine ((GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
      (by simpa using hα : 0 < (α : ℂ).re) (-Complex.I) b).const_mul
        ((α : ℂ) * Complex.exp (-(α : ℂ)))).congr (Eventually.of_forall fun q ↦ ?_)
    dsimp only [F]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hnorm_int : ∀ α, 0 < α →
      ∫ q : EuclideanSpace ℝ (Fin 2), ‖F q α‖ ∂μ = Real.pi * Real.exp (-α) := by
    intro α hα
    have hnorm : ∀ q : EuclideanSpace ℝ (Fin 2),
        ‖F q α‖ = α * Real.exp (-α) * Real.exp (-α * ‖q‖ ^ 2) := by
      intro q; dsimp only [F]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα, Complex.norm_exp,
        show (-Complex.I * (⟪b, q⟫ : ℂ) - (α : ℂ) * ((‖q‖ ^ 2 + 1 : ℝ) : ℂ)).re =
          -α + -α * ‖q‖ ^ 2 by
          simp only [neg_mul, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.I_re,
            Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring, Real.exp_add]
      ring
    dsimp only [μ]
    rw [show (fun q : EuclideanSpace ℝ (Fin 2) ↦ ‖F q α‖) =
        fun q ↦ α * Real.exp (-α) * Real.exp (-α * ‖q‖ ^ 2) from funext hnorm,
      integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hα,
      show (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) / 2 : ℝ) = 1 by
        rw [finrank_euclideanSpace_fin]; norm_num, Real.rpow_one]
    field_simp [hα.ne']
  have hint_outer : Integrable (fun α ↦ ∫ q, ‖F q α‖ ∂μ) ν := by
    have hcongr : IntegrableOn (fun α : ℝ ↦ Real.pi * Real.exp (-α)) (Ioi 0) :=
      ((Real.GammaIntegral_convergent zero_lt_one).congr_fun
        (fun α _ ↦ by simp) measurableSet_Ioi).const_mul Real.pi
    exact hcongr.congr_fun (fun α (hα : 0 < α) ↦ (hnorm_int α hα).symm) measurableSet_Ioi
  have hswap := MeasureTheory.integral_integral_swap
    ((MeasureTheory.integrable_prod_iff' hF_meas).mpr ⟨hint_q, hint_outer⟩)
  have hlhs : (∫ q, ∫ α in Ioi (0 : ℝ), F q α) = ∫ q : EuclideanSpace ℝ (Fin 2),
      Complex.exp (-Complex.I * (⟪b, q⟫ : ℂ)) / ((‖q‖ ^ 2 + 1 : ℂ) ^ 2) := by
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    have hschw := schwinger_inv_pow (n := 2) (by norm_num) (by positivity : 0 < ‖q‖ ^ 2 + 1)
    rw [show (Real.Gamma (2 : ℕ) : ℝ) = 1 by simp, inv_one, one_mul] at hschw
    have hofR : (∫ α in Ioi (0 : ℝ), ((α * Real.exp (-α * (‖q‖ ^ 2 + 1)) : ℝ) : ℂ)) =
        ((∫ α in Ioi (0 : ℝ), α * Real.exp (-α * (‖q‖ ^ 2 + 1)) : ℝ) : ℂ) := integral_ofReal
    have hinner : (∫ α in Ioi (0 : ℝ), F q α) = Complex.exp (-Complex.I * (⟪b, q⟫ : ℂ)) *
        ∫ α in Ioi (0 : ℝ), ((α * Real.exp (-α * (‖q‖ ^ 2 + 1)) : ℝ) : ℂ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun α _ ↦ ?_; dsimp only [F]
      have hexp : Complex.exp (-((α : ℂ) * ((‖q‖ ^ 2 + 1 : ℝ) : ℂ))) =
          ((Real.exp (-α * (‖q‖ ^ 2 + 1)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; exact congrArg Complex.exp (by push_cast; ring)
      rw [sub_eq_add_neg, Complex.exp_add, Complex.ofReal_mul, hexp]; ring
    dsimp only; rw [hinner, hofR,
      show (∫ α in Ioi (0 : ℝ), α * Real.exp (-α * (‖q‖ ^ 2 + 1))) = (‖q‖ ^ 2 + 1 : ℝ)⁻¹ ^ 2 by
        rw [hschw]; exact setIntegral_congr_fun measurableSet_Ioi fun α _ ↦ by
          rw [show (((2 : ℕ) : ℝ) - 1) = 1 by norm_num, Real.rpow_one], div_eq_mul_inv]
    push_cast; rw [inv_pow]
  have hrhs : ((2 * Real.pi : ℂ)⁻¹ ^ 2) * (∫ α in Ioi (0 : ℝ), ∫ q, F q α) =
      ((‖b‖ * Real.besselK 1 ‖b‖ / (4 * Real.pi) : ℝ) : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2pi : (2 * (Real.pi : ℂ))⁻¹ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (inv_ne_zero (mul_ne_zero two_ne_zero hpi))
    have hinner : ∫ α in Ioi (0 : ℝ), ∫ q, F q α = ∫ α in Ioi (0 : ℝ),
        ((2 * Real.pi : ℂ)⁻¹ ^ 2)⁻¹ * ((4 * (Real.pi : ℂ))⁻¹ *
          ((Real.exp (-α - ‖b‖ ^ 2 / (4 * α)) : ℝ) : ℂ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun α (hα : 0 < α) ↦ ?_
      have hqeq : (∫ q, F q α) = (α : ℂ) * Complex.exp (-(α : ℂ)) *
          ∫ q : EuclideanSpace ℝ (Fin 2),
            Complex.exp (-Complex.I * (⟪b, q⟫ : ℂ) - (α : ℂ) * ‖q‖ ^ 2) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
        dsimp only [F]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      have hgf : ∫ q : EuclideanSpace ℝ (Fin 2),
          Complex.exp (-Complex.I * (⟪b, q⟫ : ℂ) - (α : ℂ) * ‖q‖ ^ 2) =
          ((2 * Real.pi : ℂ)⁻¹ ^ 2)⁻¹ * ((4 * (Real.pi : ℂ) * (α : ℂ))⁻¹ *
            Complex.exp (-((‖b‖ ^ 2 : ℝ) / (4 * α) : ℂ))) := by
        rw [← gaussian_fourier_2d hα b, inv_mul_cancel_left₀ h2pi]
      have hexp : Complex.exp (-(α : ℂ)) * Complex.exp (-((‖b‖ ^ 2 : ℝ) / (4 * α) : ℂ)) =
          ((Real.exp (-α - ‖b‖ ^ 2 / (4 * α)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hqeq, hgf, show (α : ℂ) * Complex.exp (-(α : ℂ)) * (((2 * Real.pi : ℂ)⁻¹ ^ 2)⁻¹ *
          ((4 * (Real.pi : ℂ) * (α : ℂ))⁻¹ * Complex.exp (-((‖b‖ ^ 2 : ℝ) / (4 * α) : ℂ)))) =
          ((2 * Real.pi : ℂ)⁻¹ ^ 2)⁻¹ * ((4 * (Real.pi : ℂ))⁻¹ *
            (Complex.exp (-(α : ℂ)) * Complex.exp (-((‖b‖ ^ 2 : ℝ) / (4 * α) : ℂ)))) by
        field_simp [h2pi, hpi, Complex.ofReal_ne_zero.mpr hα.ne'], hexp]
    have hofR : (∫ α in Ioi (0 : ℝ), ((Real.exp (-α - ‖b‖ ^ 2 / (4 * α)) : ℝ) : ℂ)) =
        ((∫ α in Ioi (0 : ℝ), Real.exp (-α - ‖b‖ ^ 2 / (4 * α)) : ℝ) : ℂ) := integral_ofReal
    rw [hinner, integral_const_mul, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ h2pi, one_mul,
      hofR, integral_schwinger_besselK_one (norm_pos_iff.mpr hb)]; push_cast; ring
  rw [← hlhs, hswap, hrhs]

/-! ## Appendix C: Truncated Companion Matrices and Block Linear System -/

section CompanionAlgebra

/-- Truncated multiplication companion matrix `L[z₁]` (`appC_method.tex:172-193`). -/
def compVar (R : Type*) [Semiring R] (ord : ℕ) :
    Matrix (Fin (ord + 1)) (Fin (ord + 1)) R :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) + 1 then 1 else 0

/-- Explicit defining formula for `compVar`. -/
theorem compVar_def (R : Type*) [Semiring R] (ord : ℕ) : compVar R ord =
    Matrix.of fun (i j : Fin (ord + 1)) ↦ if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by rfl

/-- Entrywise evaluation formula for `compVar`. -/
@[simp] theorem compVar_apply (R : Type*) [Semiring R] (ord : ℕ) (i j : Fin (ord + 1)) :
    compVar R ord i j = if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by rfl

/-- Truncated differentiation companion matrix `L[∂₁]` (`appC_method.tex:215-236`). -/
def compDeriv (R : Type*) [Semiring R] (ord : ℕ) :
    Matrix (Fin (ord + 1)) (Fin (ord + 1)) R :=
  Matrix.of fun i j ↦ if (j : ℕ) = (i : ℕ) + 1 then ((i : ℕ) + 1 : R) else 0

/-- Explicit defining formula for `compDeriv`. -/
theorem compDeriv_def (R : Type*) [Semiring R] (ord : ℕ) : compDeriv R ord =
    Matrix.of fun (i j : Fin (ord + 1)) ↦
      if (j : ℕ) = (i : ℕ) + 1 then ((i : ℕ) + 1 : R) else 0 := by rfl

/-- Entrywise evaluation formula for `compDeriv`. -/
@[simp] theorem compDeriv_apply (R : Type*) [Semiring R] (ord : ℕ) (i j : Fin (ord + 1)) :
    compDeriv R ord i j = if (j : ℕ) = (i : ℕ) + 1 then ((i : ℕ) + 1 : R) else 0 := by rfl

/-- Truncated inverse-variable companion matrix `L[z₁⁻¹]` (`appC_method.tex:299-330`). -/
def compInvVar (R : Type*) [Semiring R] (ord : ℕ) :
    Matrix (Fin (ord + 1)) (Fin (ord + 1)) R :=
  Matrix.of fun i j ↦ if (j : ℕ) = (i : ℕ) + 1 then 1 else 0

/-- Explicit defining formula for `compInvVar`. -/
theorem compInvVar_def (R : Type*) [Semiring R] (ord : ℕ) : compInvVar R ord =
    Matrix.of fun (i j : Fin (ord + 1)) ↦ if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 := by rfl

/-- Entrywise evaluation formula for `compInvVar`. -/
@[simp] theorem compInvVar_apply (R : Type*) [Semiring R] (ord : ℕ) (i j : Fin (ord + 1)) :
    compInvVar R ord i j = if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 := by rfl

private lemma mul_apply_eq_mulVec {R : Type*} [Semiring R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (i j : Fin n) : (A * B) i j = (A *ᵥ fun m ↦ B m j) i := rfl

private lemma mulVec_eq_single_of {R : Type*} [Semiring R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (i k : Fin n)
    (hz : ∀ j : Fin n, j ≠ k → M i j = 0) : (M *ᵥ v) i = M i k * v k := by
  rw [Matrix.mulVec_apply_eq_sum, Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  intro j _ hj; rw [hz j hj, zero_mul]

/-- Action of `compVar R ord` on a truncated coefficient vector `v`. -/
theorem compVar_mulVec {R : Type*} [Semiring R] {ord : ℕ} (v : Fin (ord + 1) → R)
    (i : Fin (ord + 1)) :
    (compVar R ord *ᵥ v) i = if h : 0 < (i : ℕ) then v ⟨(i : ℕ) - 1, by omega⟩ else 0 := by
  split_ifs with hi
  · rw [mulVec_eq_single_of _ _ _ ⟨(i : ℕ) - 1, by omega⟩ fun j hj ↦ by
        rw [compVar_apply, ite_eq_right_iff.mpr fun h ↦
          False.elim (hj (Fin.ext (by dsimp only [Fin.val_mk]; omega)))],
      compVar_apply, ite_eq_left_iff.mpr fun h ↦
        False.elim (h (by dsimp only [Fin.val_mk]; omega)), one_mul]
  · rw [Matrix.mulVec_apply_eq_sum]; exact Finset.sum_eq_zero fun j _ ↦ by
      rw [compVar_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), zero_mul]

/-- Action of `compDeriv R ord` on a truncated coefficient vector `v`. -/
theorem compDeriv_mulVec {R : Type*} [Semiring R] {ord : ℕ} (v : Fin (ord + 1) → R)
    (i : Fin (ord + 1)) : (compDeriv R ord *ᵥ v) i =
      if h : (i : ℕ) < ord then ((i : ℕ) + 1 : R) * v ⟨(i : ℕ) + 1, by omega⟩ else 0 := by
  split_ifs with hi
  · rw [mulVec_eq_single_of _ _ _ ⟨(i : ℕ) + 1, by omega⟩ fun j hj ↦ by
        rw [compDeriv_apply, ite_eq_right_iff.mpr fun h ↦
          False.elim (hj (Fin.ext (by dsimp only [Fin.val_mk]; omega)))],
      compDeriv_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
  · rw [Matrix.mulVec_apply_eq_sum]; exact Finset.sum_eq_zero fun j _ ↦ by
      rw [compDeriv_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), zero_mul]

/-- Action of `compInvVar R ord` on a truncated coefficient vector `v`. -/
theorem compInvVar_mulVec {R : Type*} [Semiring R] {ord : ℕ} (v : Fin (ord + 1) → R)
    (i : Fin (ord + 1)) : (compInvVar R ord *ᵥ v) i =
      if h : (i : ℕ) < ord then v ⟨(i : ℕ) + 1, by omega⟩ else 0 := by
  split_ifs with hi
  · rw [mulVec_eq_single_of _ _ _ ⟨(i : ℕ) + 1, by omega⟩ fun j hj ↦ by
        rw [compInvVar_apply, ite_eq_right_iff.mpr fun h ↦
          False.elim (hj (Fin.ext (by dsimp only [Fin.val_mk]; omega)))],
      compInvVar_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), one_mul]
  · rw [Matrix.mulVec_apply_eq_sum]; exact Finset.sum_eq_zero fun j _ ↦ by
      rw [compInvVar_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), zero_mul]

/-- Exact entrywise formula for the `k`-th power of `compVar R ord`. -/
theorem compVar_pow_apply {R : Type*} [Semiring R] (ord k : ℕ) (i j : Fin (ord + 1)) :
    ((compVar R ord) ^ k) i j = if (i : ℕ) = (j : ℕ) + k then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply, add_zero]
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_mulVec, compVar_mulVec]; split_ifs with hi hij
    · rw [ih]; dsimp only; exact ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega)))
    · rw [ih]; dsimp only; exact ite_eq_right_iff.mpr (fun h ↦ False.elim (hij (by omega)))
    · exfalso; omega
    · rfl

/-- Nilpotency of `compVar R ord`: `(compVar R ord) ^ (ord + 1) = 0`. -/
theorem compVar_nilpotent (R : Type*) [Semiring R] (ord : ℕ) : (compVar R ord) ^ (ord + 1) = 0 := by
  ext i j
  rw [compVar_pow_apply, Matrix.zero_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]

/-- Left-inverse shift identity `L[z₁⁻¹] * L[z₁] = diag(1, ..., 1, 0)` (`appC_method.tex`). -/
theorem compInvVar_mul_compVar (R : Type*) [Semiring R] (ord : ℕ) :
    compInvVar R ord * compVar R ord =
      Matrix.diagonal fun i : Fin (ord + 1) ↦ if (i : ℕ) < ord then 1 else 0 := by
  ext i j; rw [mul_apply_eq_mulVec, compInvVar_mulVec, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    split_ifs with hi
    · rw [compVar_apply, Fin.val_mk, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    · rfl
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h))]
    have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    split_ifs with hi
    · rw [compVar_apply, Fin.val_mk, ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]
    · rfl

/-- Truncated Weyl commutator `[L[∂₁], L[z₁]] = diag(1, ..., 1, -ord)` (`appC_method.tex`). -/
theorem comp_weyl_commutator (R : Type*) [Ring R] (ord : ℕ) :
    compDeriv R ord * compVar R ord - compVar R ord * compDeriv R ord =
      Matrix.diagonal fun i : Fin (ord + 1) ↦ if (i : ℕ) < ord then 1 else -(ord : R) := by
  ext i j; rw [Matrix.sub_apply, mul_apply_eq_mulVec, mul_apply_eq_mulVec, compDeriv_mulVec,
    compVar_mulVec, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]; split_ifs with hi hi0
    · have hc : (((i : ℕ) - 1 : ℕ) : R) + 1 = ((i : ℕ) : R) := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          congrArg (Nat.cast (R := R)) (Nat.sub_add_cancel hi0)
      rw [compVar_apply, compDeriv_apply]; dsimp only
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega))), mul_one, hc]; abel
    · rw [compVar_apply]; dsimp only
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), mul_one, sub_zero,
        show (i : ℕ) = 0 by omega, Nat.cast_zero, zero_add]
    · have hc : (((i : ℕ) - 1 : ℕ) : R) + 1 = (ord : R) := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          congrArg (Nat.cast (R := R)) (show (i : ℕ) - 1 + 1 = ord by omega)
      rw [compDeriv_apply]; dsimp only
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega))), zero_sub, hc]
    · rw [sub_zero, show ord = 0 by omega, Nat.cast_zero, neg_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h))]
    have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h); split_ifs with h1 h2
    · rw [compVar_apply, compDeriv_apply]; dsimp only
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), mul_zero, sub_self]
    · rw [compVar_apply]; dsimp only
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), mul_zero, sub_self]
    · rw [compDeriv_apply]; dsimp only
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), sub_self]
    · exact sub_self 0

/-- Any polynomial `∑ j, g j • L[z₁]^j` in `compVar R ord` is lower triangular. -/
theorem comp_denom_isLowerTriangular {R : Type*} [Semiring R] (ord : ℕ) (g : Fin (ord + 1) → R) :
    (∑ j : Fin (ord + 1), g j • compVar R ord ^ (j : ℕ)).IsLowerTriangular := by
  intro i k hik; have hlt : (i : ℕ) < (k : ℕ) := hik
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [compVar_pow_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), mul_zero]

/-- Diagonal entries of `∑ j, g j • L[z₁]^j` all equal `g 0`. -/
theorem comp_denom_diag {R : Type*} [Semiring R] (ord : ℕ) (g : Fin (ord + 1) → R)
    (i : Fin (ord + 1)) : (∑ j : Fin (ord + 1), g j • compVar R ord ^ (j : ℕ)) i i = g 0 := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · rw [Fin.val_zero, compVar_pow_apply, add_zero,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), mul_one]
  · intro j _ hj; have hne : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
    rw [compVar_pow_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), mul_zero]

/-- Denominator invertibility (`appC_method.tex:334-343`): `IsUnit (g 0)` implies invertibility. -/
theorem comp_denom_isUnit {R : Type*} [CommRing R] (ord : ℕ) (g : Fin (ord + 1) → R)
    (hg0 : IsUnit (g 0)) : IsUnit (∑ j : Fin (ord + 1), g j • compVar R ord ^ (j : ℕ)) := by
  rw [Matrix.isUnit_iff_isUnit_det,
    Matrix.det_of_isLowerTriangular _ (comp_denom_isLowerTriangular ord g)]
  have hdiag : (∏ i : Fin (ord + 1), (∑ j : Fin (ord + 1), g j • compVar R ord ^ (j : ℕ)) i i) =
      g 0 ^ (ord + 1) := by simp_rw [comp_denom_diag, Finset.prod_const, Finset.card_fin]
  rw [hdiag]; exact hg0.pow (ord + 1)

/-- Printed truncated derivative companion matrix (`appC_method.tex:232`) with misprinted
entry `(ord - 1, ord)` equal to `ord - 1` instead of `ord`. -/
def compDerivPrinted (R : Type*) [Semiring R] (ord : ℕ) :
    Matrix (Fin (ord + 1)) (Fin (ord + 1)) R :=
  Matrix.of fun i j ↦ if (j : ℕ) = (i : ℕ) + 1 then
    (if (j : ℕ) = ord then ((ord - 1 : ℕ) : R) else ((i : ℕ) + 1 : R)) else 0

/-- Entrywise evaluation formula for `compDerivPrinted`. -/
@[simp] theorem compDerivPrinted_apply (R : Type*) [Semiring R] (ord : ℕ) (i j : Fin (ord + 1)) :
    compDerivPrinted R ord i j = if (j : ℕ) = (i : ℕ) + 1 then
      (if (j : ℕ) = ord then ((ord - 1 : ℕ) : R) else ((i : ℕ) + 1 : R)) else 0 := by rfl

/-- Action of `compDeriv R ord` on the top monomial `z₁^ord` gives `ord * z₁^{ord - 1}`. -/
theorem compDeriv_mulVec_top {R : Type*} [Semiring R] {ord : ℕ} (hord : 1 ≤ ord) :
    (compDeriv R ord *ᵥ fun i : Fin (ord + 1) ↦ if (i : ℕ) = ord then (1 : R) else 0)
        ⟨ord - 1, by omega⟩ = (ord : R) := by
  rw [compDeriv_mulVec]; split_ifs with hlt hval
  · rw [mul_one]; simpa only [Nat.cast_add, Nat.cast_one] using
      congrArg (Nat.cast (R := R)) (show ((⟨ord - 1, by omega⟩ : Fin (ord + 1)) : ℕ) + 1 = ord by
        dsimp only; omega)
  · exfalso; apply hval; dsimp only; omega
  · exfalso; apply hlt; dsimp only; omega

/-- Formula discrepancy witness (`appC_method.tex:232`): the printed `(ord - 1, ord)` entry
`ord - 1` disagrees with `ord` on `z₁^2` at `ord = 2` (`1 ≠ 2`) and for every `ord ≥ 1` over `ℤ`. -/
theorem compDeriv_erratum_counterexample :
    ((compDeriv ℤ 2 *ᵥ fun i : Fin 3 ↦ if (i : ℕ) = 2 then (1 : ℤ) else 0) ⟨1, by decide⟩ = 2 ∧
      (compDerivPrinted ℤ 2 *ᵥ fun i : Fin 3 ↦ if (i : ℕ) = 2 then (1 : ℤ) else 0)
        ⟨1, by decide⟩ = 1 ∧ (1 : ℤ) ≠ 2) ∧
    ∀ ord : ℕ, 1 ≤ ord →
      (compDerivPrinted ℤ ord *ᵥ fun i : Fin (ord + 1) ↦ if (i : ℕ) = ord then (1 : ℤ) else 0)
          ⟨ord - 1, by omega⟩ ≠
        (compDeriv ℤ ord *ᵥ fun i : Fin (ord + 1) ↦ if (i : ℕ) = ord then (1 : ℤ) else 0)
          ⟨ord - 1, by omega⟩ := by
  refine ⟨⟨?_, ?_, by decide⟩, ?_⟩
  · simpa using compDeriv_mulVec_top (R := ℤ) (ord := 2) (by decide)
  · rw [mulVec_eq_single_of _ _ _ ⟨2, by decide⟩ fun j hj ↦ by
        simp [compDerivPrinted_apply, show (j : ℕ) ≠ 2 from fun h ↦ hj (Fin.ext h)]]
    simp [compDerivPrinted_apply]
  · intro ord hord
    rw [compDeriv_mulVec_top (R := ℤ) hord, mulVec_eq_single_of _ _ _ ⟨ord, by omega⟩ fun j hj ↦ by
        rw [compDerivPrinted_apply, ite_eq_right_iff.mpr fun h ↦
          False.elim (hj (Fin.ext (by dsimp only at h ⊢; omega)))]]
    simp only [compDerivPrinted_apply, Nat.sub_add_cancel hord, ↓reduceIte, mul_one]; omega

/-- Block-diagonal derivative companion operator `L[∂₁] ⊗ 1_ν` (`appC_method.tex:358, 371`). -/
def compDerivBlock (R : Type*) [Semiring R] (ν ord : ℕ) :
    Matrix (Fin ν × Fin (ord + 1)) (Fin ν × Fin (ord + 1)) R :=
  Matrix.of fun (a, i) (b, j) ↦ if a = b then compDeriv R ord i j else 0

/-- Explicit defining formula for `compDerivBlock`. -/
theorem compDerivBlock_def (R : Type*) [Semiring R] (ν ord : ℕ) : compDerivBlock R ν ord =
    Matrix.of fun (a, i) (b, j) ↦ if a = b then compDeriv R ord i j else 0 := by rfl

/-- Entrywise evaluation formula for `compDerivBlock`. -/
@[simp] theorem compDerivBlock_apply (R : Type*) [Semiring R] (ν ord : ℕ) (a b : Fin ν)
    (i j : Fin (ord + 1)) :
    compDerivBlock R ν ord (a, i) (b, j) = if a = b then compDeriv R ord i j else 0 := by rfl

/-- Componentwise action of `compDerivBlock R ν ord` on `F : Fin ν × Fin (ord + 1) → R`. -/
theorem compDerivBlock_mulVec {R : Type*} [Semiring R] {ν ord : ℕ}
    (F : Fin ν × Fin (ord + 1) → R) (a : Fin ν) (i : Fin (ord + 1)) :
    (compDerivBlock R ν ord *ᵥ F) (a, i) = (compDeriv R ord *ᵥ fun j ↦ F (a, j)) i := by
  rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum, Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [compDerivBlock_apply]
  · intro b _ hb; exact Finset.sum_eq_zero fun j _ ↦ by simp [compDerivBlock_apply, hb.symm]

/-- Block linear system matrix (`appC_method.tex:365-407`) acting on `(W^{(0)}, F)`. -/
def companionLinearSystem {R : Type*} [Ring R] {μ ν ord : ℕ}
    (LA : Matrix (Fin μ × Fin (ord + 1)) (Fin ν × Fin (ord + 1)) R)
    (LOmega : Matrix (Fin ν × Fin (ord + 1)) (Fin ν × Fin (ord + 1)) R) :
    Matrix ((Fin μ × Fin (ord + 1)) ⊕ (Fin ν × Fin (ord + 1)))
      ((Fin μ × Fin (ord + 1)) ⊕ (Fin ν × Fin (ord + 1))) R :=
  Matrix.fromBlocks 1 (-LA) 0 (compDerivBlock R ν ord - LOmega)

/-- Explicit defining formula for `companionLinearSystem`. -/
theorem companionLinearSystem_def {R : Type*} [Ring R] {μ ν ord : ℕ}
    (LA : Matrix (Fin μ × Fin (ord + 1)) (Fin ν × Fin (ord + 1)) R)
    (LOmega : Matrix (Fin ν × Fin (ord + 1)) (Fin ν × Fin (ord + 1)) R) :
    companionLinearSystem LA LOmega =
      Matrix.fromBlocks 1 (-LA) 0 (compDerivBlock R ν ord - LOmega) := by rfl

/-- Block equivalence (`appC_method.tex:355-406`): the homogeneous companion linear system
holds iff `W - LA *ᵥ F = 0` and `(L[∂₁] 1_ν - L[Ω₁]) *ᵥ F = 0`. -/
theorem companionLinearSystem_mulVec_eq_zero_iff {R : Type*} [Ring R] {μ ν ord : ℕ}
    (LA : Matrix (Fin μ × Fin (ord + 1)) (Fin ν × Fin (ord + 1)) R)
    (LOmega : Matrix (Fin ν × Fin (ord + 1)) (Fin ν × Fin (ord + 1)) R)
    (W : Fin μ × Fin (ord + 1) → R) (F : Fin ν × Fin (ord + 1) → R) :
    companionLinearSystem LA LOmega *ᵥ Sum.elim W F = 0 ↔
      W - LA *ᵥ F = 0 ∧ (compDerivBlock R ν ord - LOmega) *ᵥ F = 0 := by
  rw [companionLinearSystem_def, Matrix.fromBlocks_mulVec,
    show Sum.elim W F ∘ Sum.inl = W from rfl, show Sum.elim W F ∘ Sum.inr = F from rfl,
    Matrix.one_mulVec, Matrix.zero_mulVec, zero_add, Matrix.neg_mulVec, ← sub_eq_add_neg]
  exact ⟨fun h ↦ ⟨funext fun x ↦ by simpa using congrFun h (Sum.inl x),
      funext fun x ↦ by simpa using congrFun h (Sum.inr x)⟩,
    fun ⟨h1, h2⟩ ↦ funext fun x ↦ match x with
      | Sum.inl y => by simpa using congrFun h1 y
      | Sum.inr y => by simpa using congrFun h2 y⟩

/-- Algebraic-equation form: `W = LA *ᵥ F` and `compDerivBlock R ν ord *ᵥ F = LOmega *ᵥ F`. -/
theorem companionLinearSystem_mulVec_eq_zero_iff' {R : Type*} [Ring R] {μ ν ord : ℕ}
    (LA : Matrix (Fin μ × Fin (ord + 1)) (Fin ν × Fin (ord + 1)) R)
    (LOmega : Matrix (Fin ν × Fin (ord + 1)) (Fin ν × Fin (ord + 1)) R)
    (W : Fin μ × Fin (ord + 1) → R) (F : Fin ν × Fin (ord + 1) → R) :
    companionLinearSystem LA LOmega *ᵥ Sum.elim W F = 0 ↔
      W = LA *ᵥ F ∧ compDerivBlock R ν ord *ᵥ F = LOmega *ᵥ F := by
  rw [companionLinearSystem_mulVec_eq_zero_iff, sub_eq_zero, Matrix.sub_mulVec, sub_eq_zero]

end CompanionAlgebra

end

end Papers.arxiv_2510_26874
