module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Duc Trong, Bui Thanh Duy, Nguyen Dang
   Minh, "A Source Identification Problem for the Bi-Parabolic Equation Containing a
   Poly-harmonic Operator", arXiv:2509.24470 (arXiv:2509.24470v1),
   https://arxiv.org/abs/2509.24470, DOI: https://doi.org/10.1016/j.bulsci.2025.103736.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.Sobolev
public import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.Analysis.Fourier.HausdorffYoung
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Unitary Fourier Transform, Bounded Multipliers, and Hausdorff–Young Inequality

This module develops the paper-normalized unitary Fourier transform, bounded `L²(ℝ^d)` Fourier
multipliers, and the Hausdorff–Young inequality on `EuclideanSpace ℝ (Fin d)` under standard Lean
axioms for `arXiv:2509.24470v1`.

## Main declarations

* `unitaryFourier`, `unitaryFourierInv`: the unitary Fourier transform
  `ℱ(f)(z) = (√(2π))^{-d} ∫ f(x) exp(-i ⟪x, z⟫) dx` on `L²(ℝ^d)` and its inverse.
* `coeFn_unitaryFourier_of_integrable`, `coeFn_unitaryFourierInv_of_integrable`: pointwise Fourier
  and inverse Fourier integral formulas on `L¹(ℝ^d) ∩ L²(ℝ^d)`.
* `freqMultiplierLpCLM`: bounded `L²` Fourier multipliers in paper frequency coordinates, with norm
  bounds, linearity, composition, and dominated convergence.
* `eLpNorm_unitaryFourier_le`, `memLp_unitaryFourier_of_mem_Ioo`,
  `lpNorm_unitaryFourier_le_of_mem_Ioo`: the Hausdorff–Young inequality in paper coordinates.

## Source correspondence

Formalizes the Fourier transform and multiplier preliminaries from `arXiv:2509.24470v1`
(`DDT-source_bulletin-Duy-04-09-20h30.tex`):
* Unitary Fourier transform normalization: Section 1, line 146.
* Hausdorff–Young theorem in paper coordinates: Section 5, lines 910–916.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_24470

open MeasureTheory Filter Module
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform Topology SchwartzMap
open scoped ComplexInnerProductSpace

/-! ### 1. Paper-normalized unitary Fourier transform -/

private lemma memLp_comp_smul {d : ℕ} {p : ℝ≥0∞} {r : ℝ} (hr : r ≠ 0)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : MemLp g p volume) :
    MemLp (fun ξ ↦ g (r • ξ)) p volume := by
  have hinv : (fun ξ ↦ g (r • ξ)) = fun ξ ↦ g ((r⁻¹)⁻¹ • ξ) := by simp [inv_inv]
  rw [MemLp, hinv, Measure.eLpNorm_comp_inv_smul volume g (inv_ne_zero hr)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top

/-- Upgrades `MeasureTheory.Measure.dilateLp` on `L²(ℝ^d; ℂ)` to `ℂ`-linear. -/
private def dilateLpComplex (d : ℕ) (r : ℝ) (hr : 0 < r) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) where
  toFun := MeasureTheory.Measure.dilateLp (F := ℂ) volume 2 r hr
  invFun := (MeasureTheory.Measure.dilateLp (F := ℂ) volume 2 r hr).symm
  left_inv := (MeasureTheory.Measure.dilateLp (F := ℂ) volume 2 r hr).left_inv
  right_inv := (MeasureTheory.Measure.dilateLp (F := ℂ) volume 2 r hr).right_inv
  map_add' := (MeasureTheory.Measure.dilateLp (F := ℂ) volume 2 r hr).map_add
  map_smul' c f := by
    refine Lp.ext ?_
    have hqmp := Measure.quasiMeasurePreserving_smul
      (volume : Measure (EuclideanSpace ℝ (Fin d))) (inv_ne_zero hr.ne')
    filter_upwards [Measure.coeFn_dilateLp (μ := volume) (p := 2) hr (c • f),
      Lp.coeFn_smul c (Measure.dilateLp (F := ℂ) volume 2 r hr f),
      Measure.coeFn_dilateLp (μ := volume) (p := 2) hr f,
      hqmp.ae_eq_comp (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
    simp only [Function.comp_apply, Pi.smul_apply] at h4
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, smul_comm]
  norm_map' := (MeasureTheory.Measure.dilateLp (F := ℂ) volume 2 r hr).norm_map

/-- The paper-normalized unitary Fourier transform on `L²(ℝ^d; ℂ)`, given on `L¹ ∩ L²` by
`z ↦ (√(2π))^{-d} ∫ f(x) exp(-i ⟪x, z⟫) dx`. -/
def unitaryFourier (d : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).trans
    (dilateLpComplex d (2 * Real.pi) Real.two_pi_pos)

/-- The inverse of `unitaryFourier`. -/
def unitaryFourierInv (d : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (unitaryFourier d).symm

/-- Definitional expansion of `unitaryFourier` in terms of `Lp.fourierTransformₗᵢ` and
`Measure.dilateLp`. -/
theorem unitaryFourier_def (d : ℕ) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    unitaryFourier d f =
      MeasureTheory.Measure.dilateLp (F := ℂ) volume 2 (2 * Real.pi) Real.two_pi_pos
        (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f) := by
  rw [unitaryFourier]; rfl

/-- Definitional identity `unitaryFourierInv d = (unitaryFourier d).symm`. -/
theorem unitaryFourierInv_def (d : ℕ) : unitaryFourierInv d = (unitaryFourier d).symm := by
  rw [unitaryFourierInv]

/-- The adjoint/inverse of `unitaryFourier` is `unitaryFourierInv`. -/
@[simp]
theorem unitaryFourier_symm (d : ℕ) : (unitaryFourier d).symm = unitaryFourierInv d := by
  rw [unitaryFourierInv]

/-- The inverse of `unitaryFourierInv` is `unitaryFourier`. -/
@[simp]
theorem unitaryFourierInv_symm (d : ℕ) : (unitaryFourierInv d).symm = unitaryFourier d := by
  rw [unitaryFourierInv]; rfl

/-- Left inverse identity `unitaryFourierInv d (unitaryFourier d f) = f`. -/
@[simp]
theorem unitaryFourierInv_unitaryFourier (d : ℕ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    unitaryFourierInv d (unitaryFourier d f) = f := by
  rw [unitaryFourierInv_def, LinearIsometryEquiv.symm_apply_apply]

/-- Right inverse identity `unitaryFourier d (unitaryFourierInv d f) = f`. -/
@[simp]
theorem unitaryFourier_unitaryFourierInv (d : ℕ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    unitaryFourier d (unitaryFourierInv d f) = f := by
  rw [unitaryFourierInv_def, LinearIsometryEquiv.apply_symm_apply]

/-- Plancherel isometry for `unitaryFourier`: `‖unitaryFourier d f‖ = ‖f‖`. -/
theorem norm_unitaryFourier (d : ℕ) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖unitaryFourier d f‖ = ‖f‖ :=
  (unitaryFourier d).norm_map f

/-- Plancherel isometry for `unitaryFourierInv`: `‖unitaryFourierInv d f‖ = ‖f‖`. -/
theorem norm_unitaryFourierInv (d : ℕ) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖unitaryFourierInv d f‖ = ‖f‖ :=
  (unitaryFourierInv d).norm_map f

/-- Parseval identity for `unitaryFourier`: `⟪unitaryFourier d f, unitaryFourier d g⟫ = ⟪f, g⟫`. -/
theorem inner_unitaryFourier (d : ℕ)
    (f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    inner ℂ (unitaryFourier d f) (unitaryFourier d g) = inner ℂ f g :=
  (unitaryFourier d).inner_map_map f g

/-- Parseval identity for `unitaryFourierInv`. -/
theorem inner_unitaryFourierInv (d : ℕ)
    (f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    inner ℂ (unitaryFourierInv d f) (unitaryFourierInv d g) = inner ℂ f g :=
  (unitaryFourierInv d).inner_map_map f g

private theorem two_pi_rpow_neg_half_eq (d : ℕ) :
    (2 * Real.pi) ^
      (-((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / (2 : ℝ≥0∞).toReal)) =
      ((Real.sqrt (2 * Real.pi)) ^ d : ℝ)⁻¹ := by
  rw [finrank_euclideanSpace_fin, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast ((2 * Real.pi) ^ (1 / 2 : ℝ)) d,
    ← Real.rpow_mul Real.two_pi_pos.le, ← Real.rpow_neg Real.two_pi_pos.le]
  congr 1; ring

private theorem two_pi_inv_rpow_neg_half_eq (d : ℕ) :
    ((2 * Real.pi)⁻¹) ^
      (-((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / (2 : ℝ≥0∞).toReal)) =
      (Real.sqrt (2 * Real.pi)) ^ d := by
  rw [finrank_euclideanSpace_fin, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast ((2 * Real.pi) ^ (1 / 2 : ℝ)) d,
    ← Real.rpow_mul Real.two_pi_pos.le, Real.inv_rpow Real.two_pi_pos.le,
    ← Real.rpow_neg Real.two_pi_pos.le, neg_neg]
  congr 1; ring

/-- Almost-everywhere formula relating `unitaryFourier` to `Lp.fourierTransformₗᵢ` via dilation by
`2π`. -/
theorem coeFn_unitaryFourier (d : ℕ) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⇑(unitaryFourier d f) =ᵐ[volume]
      fun z ↦ (((Real.sqrt (2 * Real.pi)) ^ d : ℝ)⁻¹ : ℝ) •
        ⇑(MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f)
          ((2 * Real.pi)⁻¹ • z) := by
  rw [unitaryFourier_def]
  filter_upwards [Measure.coeFn_dilateLp (μ := volume) (p := 2) Real.two_pi_pos
    (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f)] with z hz
  rw [hz, two_pi_rpow_neg_half_eq]

/-- Almost-everywhere formula relating `unitaryFourierInv` to Mathlib's inverse `L²` Fourier
transform via dilation by `(2π)⁻¹`. -/
theorem coeFn_unitaryFourierInv (d : ℕ) (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⇑(unitaryFourierInv d g) =ᵐ[volume]
      ⇑((MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm
        (Measure.dilateLp (F := ℂ) volume 2 (2 * Real.pi)⁻¹
          (inv_pos.2 Real.two_pi_pos) g)) := by
  have h : unitaryFourierInv d g =
      (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm
        (Measure.dilateLp (F := ℂ) volume 2 (2 * Real.pi)⁻¹
          (inv_pos.2 Real.two_pi_pos) g) := by
    apply (unitaryFourier d).injective
    rw [unitaryFourier_unitaryFourierInv, unitaryFourier_def, LinearIsometryEquiv.apply_symm_apply,
      ← Measure.dilateLp_symm Real.two_pi_pos, LinearIsometryEquiv.apply_symm_apply]
  rw [h]

/-- On `L¹(ℝ^d) ∩ L²(ℝ^d)`, `unitaryFourier` agrees almost everywhere with the paper Fourier
integral `(√(2π))^{-d} ∫ f(x) exp(-i ⟪x, z⟫) dx`. -/
theorem coeFn_unitaryFourier_of_integrable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ⇑(unitaryFourier d (hf₂.toLp f)) =ᵐ[volume]
      fun z ↦ (((Real.sqrt (2 * Real.pi)) ^ d : ℝ)⁻¹ : ℝ) •
        ∫ x, Complex.exp (-Complex.I * (inner ℝ x z : ℝ)) • f x := by
  have hqmp := Measure.quasiMeasurePreserving_smul
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (inv_ne_zero Real.two_pi_pos.ne')
  have hcoe : ⇑(MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
      (hf₂.toLp f)) =ᵐ[volume] 𝓕 f :=
    hf₁.coeFn_fourier_toLp hf₂
  filter_upwards [coeFn_unitaryFourier d (hf₂.toLp f), hqmp.ae_eq_comp hcoe] with z hz hfz
  simp only [Function.comp_apply] at hfz
  rw [hz, hfz, Real.fourier_eq']
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [real_inner_smul_right]
  congr 2
  push_cast
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  field_simp

/-- On `L¹(ℝ^d) ∩ L²(ℝ^d)`, `unitaryFourierInv` agrees almost everywhere with the paper inverse
Fourier integral `(√(2π))^{-d} ∫ g(z) exp(i ⟪x, z⟫) dz`. -/
theorem coeFn_unitaryFourierInv_of_integrable {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    ⇑(unitaryFourierInv d (hg₂.toLp g)) =ᵐ[volume]
      fun x ↦ (((Real.sqrt (2 * Real.pi)) ^ d : ℝ)⁻¹ : ℝ) •
        ∫ z, Complex.exp (Complex.I * (inner ℝ x z : ℝ)) • g z := by
  set h : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun ξ ↦ (Real.sqrt (2 * Real.pi)) ^ d • g ((2 * Real.pi) • ξ)
  have hh₁ : Integrable h volume := by
    rw [← memLp_one_iff_integrable]
    exact (memLp_comp_smul Real.two_pi_pos.ne' (memLp_one_iff_integrable.2 hg₁)).const_smul
      ((Real.sqrt (2 * Real.pi)) ^ d : ℝ)
  have hh₂ : MemLp h 2 volume :=
    (memLp_comp_smul Real.two_pi_pos.ne' hg₂).const_smul ((Real.sqrt (2 * Real.pi)) ^ d : ℝ)
  have hdil : Measure.dilateLp (F := ℂ) volume 2 (2 * Real.pi)⁻¹
      (inv_pos.2 Real.two_pi_pos) (hg₂.toLp g) = hh₂.toLp h := by
    refine Lp.ext ?_
    have hqmp := Measure.quasiMeasurePreserving_smul
      (volume : Measure (EuclideanSpace ℝ (Fin d))) Real.two_pi_pos.ne'
    filter_upwards [Measure.coeFn_dilateLp (μ := volume) (p := 2) (inv_pos.2 Real.two_pi_pos)
        (hg₂.toLp g), hh₂.coeFn_toLp, hqmp.ae_eq_comp hg₂.coeFn_toLp] with ξ h1 h2 h3
    simp only [Function.comp_apply] at h3
    rw [h1, h2, two_pi_inv_rpow_neg_half_eq, inv_inv, h3]
  have hinv_ae : ⇑((MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm
      (hh₂.toLp h)) =ᵐ[volume] 𝓕⁻ h := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hh₁.continuous_fourierInv.locallyIntegrable
      fun φ ↦ ?_
    change ((𝓕⁻ (hh₂.toLp h) : Lp ℂ 2 volume) : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) φ = _
    rw [← Lp.fourierInv_toTemperedDistribution_eq]
    exact Lp.fourierInv_toTemperedDistribution_apply (hh₂.toLp h) hh₁ hh₂.coeFn_toLp φ
  filter_upwards [coeFn_unitaryFourierInv d (hg₂.toLp g), hinv_ae] with x hx hfx
  rw [hx, hdil, hfx, Real.fourierInv_eq']
  have hcov := Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (fun z ↦ Complex.exp (↑(2 * Real.pi * ⟪(2 * Real.pi)⁻¹ • z, x⟫) * Complex.I) •
      ((Real.sqrt (2 * Real.pi)) ^ d • g z)) (2 * Real.pi)
  simp only [finrank_euclideanSpace_fin] at hcov
  have h1 : (fun ξ ↦ Complex.exp (↑(2 * Real.pi * ⟪ξ, x⟫) * Complex.I) • h ξ) =
      fun ξ ↦ Complex.exp (↑(2 * Real.pi * ⟪(2 * Real.pi)⁻¹ • ((2 * Real.pi) • ξ), x⟫) *
        Complex.I) • ((Real.sqrt (2 * Real.pi)) ^ d • g ((2 * Real.pi) • ξ)) := by
    ext ξ; dsimp only [h]; rw [inv_smul_smul₀ Real.two_pi_pos.ne']
  rw [h1, hcov]
  have hconst : ∫ z : EuclideanSpace ℝ (Fin d),
      Complex.exp (↑(2 * Real.pi * ⟪(2 * Real.pi)⁻¹ • z, x⟫) * Complex.I) •
        ((Real.sqrt (2 * Real.pi)) ^ d • g z) =
      ((Real.sqrt (2 * Real.pi)) ^ d : ℝ) •
        ∫ z, Complex.exp (Complex.I * (inner ℝ x z : ℝ)) • g z := by
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only; rw [smul_comm (Complex.exp _)]
    congr 2; rw [real_inner_smul_left, real_inner_comm x z]; push_cast
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
    field_simp
  rw [hconst, smul_smul, abs_inv, abs_of_pos (pow_pos Real.two_pi_pos d)]
  congr 1
  have hsq : ((Real.sqrt (2 * Real.pi)) ^ d) ^ 2 = (2 * Real.pi) ^ d := by
    rw [← pow_mul, mul_comm d 2, pow_mul, Real.sq_sqrt Real.two_pi_pos.le]
  have hne : Real.sqrt (2 * Real.pi) ^ d ≠ 0 := pow_ne_zero d (Real.sqrt_pos.2 Real.two_pi_pos).ne'
  field_simp [hne]; rw [hsq]

/-! ### 2. Bounded `L²` Fourier multipliers in paper frequency coordinates -/

/-- Bounded Fourier multiplier on `L²(ℝ^d; ℂ)` with symbol `m ∈ L^∞(ℝ^d; ℂ)` in paper frequency
coordinates: `f ↦ ℱ⁻¹ (m • ℱ f)`. -/
def freqMultiplierLpCLM (d : ℕ) (m : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (unitaryFourierInv d).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL volume ∞ 2 2 m ∘L
      (unitaryFourier d).toContinuousLinearEquiv.toContinuousLinearMap

/-- Definitional formula for `freqMultiplierLpCLM`. -/
theorem freqMultiplierLpCLM_def (d : ℕ)
    (m : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    freqMultiplierLpCLM d m =
      (unitaryFourierInv d).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL volume ∞ 2 2 m ∘L
          (unitaryFourier d).toContinuousLinearEquiv.toContinuousLinearMap := by
  rw [freqMultiplierLpCLM]

/-- Application formula `freqMultiplierLpCLM d m f = ℱ⁻¹ (m • ℱ f)`. -/
theorem freqMultiplierLpCLM_apply (d : ℕ)
    (m : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    freqMultiplierLpCLM d m f =
      unitaryFourierInv d (m • unitaryFourier d f : Lp ℂ 2 volume) := by
  rw [freqMultiplierLpCLM_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  refine congrArg (unitaryFourierInv d) (Lp.ext ?_)
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder (r := 2)
      m (unitaryFourier d f), Lp.coeFn_lpSMul (r := 2) m (unitaryFourier d f)] with z h1 h2
  simp [h1, h2]

/-- On the paper Fourier side, `freqMultiplierLpCLM d m` acts as multiplication by `m`. -/
@[simp]
theorem unitaryFourier_freqMultiplierLpCLM (d : ℕ)
    (m : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    unitaryFourier d (freqMultiplierLpCLM d m f) = (m • unitaryFourier d f : Lp ℂ 2 volume) := by
  rw [freqMultiplierLpCLM_apply, unitaryFourier_unitaryFourierInv]

/-- A bounded operator on `L²` equals `freqMultiplierLpCLM d m` iff it acts as multiplication by
`m` in paper frequency coordinates. -/
theorem eq_freqMultiplierLpCLM_iff {d : ℕ}
    {m : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {T : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} :
    T = freqMultiplierLpCLM d m ↔
      ∀ f, unitaryFourier d (T f) = (m • unitaryFourier d f : Lp ℂ 2 volume) := by
  refine ⟨fun h f ↦ h ▸ unitaryFourier_freqMultiplierLpCLM d m f, fun h ↦ ?_⟩
  ext1 f
  exact (unitaryFourier d).injective ((h f).trans (unitaryFourier_freqMultiplierLpCLM d m f).symm)

/-- Pointwise `L²` norm bound `‖T_m f‖ ≤ ‖m‖_∞ * ‖f‖`. -/
theorem norm_freqMultiplierLpCLM_apply_le (d : ℕ)
    (m : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖freqMultiplierLpCLM d m f‖ ≤ ‖m‖ * ‖f‖ := by
  rw [← norm_unitaryFourier d, unitaryFourier_freqMultiplierLpCLM, ← norm_unitaryFourier d f]
  exact Lp.norm_smul_le m (unitaryFourier d f)

/-- Operator norm bound `‖T_m‖ ≤ ‖m‖_∞`. -/
theorem norm_freqMultiplierLpCLM_le (d : ℕ)
    (m : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖freqMultiplierLpCLM d m‖ ≤ ‖m‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg m) (norm_freqMultiplierLpCLM_apply_le d m)

/-- The Fourier multiplier with zero symbol vanishes. -/
@[simp]
theorem freqMultiplierLpCLM_zero (d : ℕ) :
    freqMultiplierLpCLM d (0 : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) = 0 := by
  ext1 f; simp [freqMultiplierLpCLM_apply]

/-- Additivity of `freqMultiplierLpCLM` in the symbol. -/
theorem freqMultiplierLpCLM_add (d : ℕ)
    (m₁ m₂ : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    freqMultiplierLpCLM d (m₁ + m₂) = freqMultiplierLpCLM d m₁ + freqMultiplierLpCLM d m₂ := by
  ext1 f; simp [freqMultiplierLpCLM_apply, Lp.smul_add]

/-- Negation compatibility of `freqMultiplierLpCLM` in the symbol. -/
theorem freqMultiplierLpCLM_neg (d : ℕ)
    (m : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    freqMultiplierLpCLM d (-m) = -freqMultiplierLpCLM d m := by
  ext1 f; simp [freqMultiplierLpCLM_apply]

/-- Subtractivity of `freqMultiplierLpCLM` in the symbol. -/
theorem freqMultiplierLpCLM_sub (d : ℕ)
    (m₁ m₂ : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    freqMultiplierLpCLM d (m₁ - m₂) = freqMultiplierLpCLM d m₁ - freqMultiplierLpCLM d m₂ := by
  rw [sub_eq_add_neg, freqMultiplierLpCLM_add, freqMultiplierLpCLM_neg, ← sub_eq_add_neg]

/-- Complex linearity of `freqMultiplierLpCLM` in the symbol. -/
theorem freqMultiplierLpCLM_smul (d : ℕ) (c : ℂ)
    (m : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    freqMultiplierLpCLM d (c • m) = c • freqMultiplierLpCLM d m := by
  ext1 f; simp [freqMultiplierLpCLM_apply, Lp.smul_assoc]

/-- A multiplier with almost everywhere constant symbol `c` is scalar multiplication by `c`. -/
theorem freqMultiplierLpCLM_of_ae_eq_const {d : ℕ}
    {m : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))} {c : ℂ}
    (hm : m =ᵐ[volume] fun _ ↦ c) :
    freqMultiplierLpCLM d m =
      c • ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  ext1 f
  have hsmul : (m • unitaryFourier d f : Lp ℂ 2 volume) = c • unitaryFourier d f := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_lpSMul (r := 2) m (unitaryFourier d f),
      Lp.coeFn_smul c (unitaryFourier d f), hm] with z h1 h2 h3
    simp [h1, h2, h3]
  simp [freqMultiplierLpCLM_apply, hsmul]

/-- Composition of two Fourier multipliers is the multiplier with the product symbol. -/
theorem freqMultiplierLpCLM_compL_freqMultiplierLpCLM (d : ℕ)
    (m₁ m₂ : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    freqMultiplierLpCLM d m₁ ∘L freqMultiplierLpCLM d m₂ =
      freqMultiplierLpCLM d (m₁ • m₂ : Lp ℂ ∞ volume) := by
  refine eq_freqMultiplierLpCLM_iff.2 fun f ↦ Lp.ext ?_
  simp only [ContinuousLinearMap.comp_apply, unitaryFourier_freqMultiplierLpCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) m₁ (m₂ • unitaryFourier d f : Lp ℂ 2 volume),
    Lp.coeFn_lpSMul (r := 2) m₂ (unitaryFourier d f),
    Lp.coeFn_lpSMul (r := 2) (m₁ • m₂ : Lp ℂ ∞ volume) (unitaryFourier d f),
    Lp.coeFn_lpSMul (r := ∞) m₁ m₂] with z h1 h2 h3 h4
  simp only [h1, h2, h3, h4, Pi.smul_apply', smul_eq_mul, mul_assoc]

/-- Applying two Fourier multipliers in succession applies the product multiplier. -/
theorem freqMultiplierLpCLM_freqMultiplierLpCLM_apply (d : ℕ)
    (m₁ m₂ : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    freqMultiplierLpCLM d m₁ (freqMultiplierLpCLM d m₂ f) =
      freqMultiplierLpCLM d (m₁ • m₂ : Lp ℂ ∞ volume) f := by
  rw [← freqMultiplierLpCLM_compL_freqMultiplierLpCLM, ContinuousLinearMap.comp_apply]

/-- Inner-product pairing for a Fourier multiplier on the paper Fourier side. -/
theorem inner_freqMultiplierLpCLM_apply (d : ℕ)
    (m : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    inner ℂ g (freqMultiplierLpCLM d m f) =
      ∫ z, m z * inner ℂ (unitaryFourier d g z) (unitaryFourier d f z) := by
  rw [← inner_unitaryFourier d, unitaryFourier_freqMultiplierLpCLM, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_lpSMul (r := 2) m (unitaryFourier d f)] with z hz
  rw [hz, Pi.smul_apply', inner_smul_right]

/-- Dominated convergence for `L²` Fourier multipliers along a countably generated filter. -/
theorem tendsto_freqMultiplierLpCLM_apply {d : ℕ} {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated]
    {m : ι → Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {m₀ : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))} {C : ℝ}
    (hC : ∀ᶠ i in l, ‖m i‖ ≤ C) (hm : ∀ᵐ z, Tendsto (fun i ↦ m i z) l (𝓝 (m₀ z)))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Tendsto (fun i ↦ freqMultiplierLpCLM d (m i) f) l (𝓝 (freqMultiplierLpCLM d m₀ f)) := by
  refine tendsto_iff_seq_tendsto.2 fun s hs ↦ ?_
  replace hC := hs.eventually hC
  replace hm := hm.mono fun z hz ↦ hz.comp hs
  simp only [Function.comp_def, freqMultiplierLpCLM_apply] at hm ⊢
  refine ((unitaryFourierInv d).continuous.tendsto _).comp ?_
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hmb (g : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
      ∀ᵐ z, ‖g z‖ₑ ≤ ‖g‖ₑ := by
    rw [Lp.eNorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable g)]
    exact ae_le_eLpNormEssSup
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (by simp)
    (Eventually.of_forall fun _ ↦ Lp.aestronglyMeasurable _) (Lp.memLp (unitaryFourier d f))
    (C := C.toNNReal + ‖m₀‖₊) (hC.mono fun n hn ↦ ?_) ?_
  · filter_upwards [Lp.coeFn_lpSMul (r := 2) (m (s n)) (unitaryFourier d f),
      Lp.coeFn_lpSMul (r := 2) m₀ (unitaryFourier d f),
      hmb (m (s n)), hmb m₀] with z h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply', Pi.smul_apply', ← sub_smul, eNorm_smul, ENNReal.coe_add,
      ← eNorm_eq_nnNorm]
    gcongr
    exact eNorm_sub_le.trans (add_le_add (h3.trans ((ofReal_norm (m (s n))).symm.trans_le
      (ENNReal.ofReal_le_ofReal hn))) h4)
  · filter_upwards [ae_all_iff.2 fun n ↦ Lp.coeFn_lpSMul (r := 2) (m (s n))
        (unitaryFourier d f),
      Lp.coeFn_lpSMul (r := 2) m₀ (unitaryFourier d f), hm] with z h1 h2 h3
    simp only [h1, h2, Pi.smul_apply']
    exact h3.smul_const _

/-! ### 3. Hausdorff–Young inequality in paper frequency coordinates -/

private theorem eLpNorm_fourierTransform_le {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    eLpNorm (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f)
      p.conjExponent volume ≤ eLpNorm f p volume := by
  let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ Metric.ball 0 (n : ℝ)
  let g : ℕ → EuclideanSpace ℝ (Fin d) → ℂ := fun n ↦ (B n).indicator f
  have hg₁ (n : ℕ) : Integrable (g n) volume := by
    have hB_lt : (volume : Measure (EuclideanSpace ℝ (Fin d))) (B n) ≠ ⊤ :=
      (measure_ball_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))).ne
    have hfin : IsFiniteMeasure (volume.restrict (B n)) := isFiniteMeasure_restrict.2 hB_lt
    exact (integrable_indicator_iff (measurableSet_ball : MeasurableSet (B n))).2
      (((Lp.memLp f).restrict (B n)).integrable one_le_two)
  have hg₂ (n : ℕ) : MemLp (g n) 2 volume :=
    (Lp.memLp f).indicator (measurableSet_ball : MeasurableSet (B n)).nullMeasurableSet
  have hgn : Tendsto (fun n ↦ eLpNorm (g n - ⇑f) 2 volume) atTop (𝓝 0) := by
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (by simp)
      (Eventually.of_forall fun n ↦ (hg₂ n).aestronglyMeasurable) (Lp.memLp f) (C := 1) ?_ ?_
    · refine Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦ ?_
      rw [ENNReal.coe_one, one_mul]
      by_cases hx : x ∈ B n <;> simp [g, hx]
    · refine Eventually.of_forall fun x ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
      have hx : x ∈ B n := by
        rw [Metric.mem_ball, dist_zero_right]
        exact hN.trans_le (by exact_mod_cast hn)
      simp [g, hx]
  have hLp : Tendsto (fun n ↦ (hg₂ n).toLp (g n)) atTop (𝓝 f) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine hgn.congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [(hg₂ n).coeFn_toLp] with x hx; simp [hx]
  have hFLp : Tendsto
      (fun n ↦ MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
        ((hg₂ n).toLp (g n)))
      atTop (𝓝 (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f)) :=
    ((MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).continuous.tendsto
      f).comp hLp
  obtain ⟨φ, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hFLp).exists_seq_tendsto_ae
  have hcoe : ∀ᵐ z ∂volume, ∀ k : ℕ,
      ⇑(MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
        ((hg₂ (φ k)).toLp (g (φ k)))) z = 𝓕 (g (φ k)) z :=
    ae_all_iff.2 fun k ↦ (hg₁ (φ k)).coeFn_fourier_toLp (hg₂ (φ k))
  have hlim : ∀ᵐ z ∂volume, Tendsto (fun k ↦ 𝓕 (g (φ k)) z) atTop
      (𝓝 (⇑(MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f) z)) := by
    filter_upwards [hae, hcoe] with z hz hcz; exact hz.congr (fun k ↦ hcz k)
  calc eLpNorm (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f)
        p.conjExponent volume
      ≤ atTop.liminf fun k ↦ eLpNorm (𝓕 (g (φ k))) p.conjExponent volume :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm
          (fun k ↦ (hg₁ (φ k)).continuous_fourier.aestronglyMeasurable)
          _ (Lp.aestronglyMeasurable _) hlim
    _ ≤ atTop.liminf fun _ : ℕ ↦ eLpNorm f p volume := by
        refine liminf_le_liminf (Eventually.of_forall fun k ↦ ?_)
        refine ((hg₁ (φ k)).eLpNorm_fourier_le hp₁ hp₂).trans ?_
        refine eLpNorm_mono_eNorm (hg₂ (φ k)).aestronglyMeasurable fun x ↦ ?_
        by_cases hx : x ∈ B (φ k) <;> simp [g, hx]
    _ = eLpNorm f p volume := liminf_const _

/-- **Hausdorff–Young inequality in paper coordinates**: for `1 ≤ p ≤ 2` and `f ∈ L²(ℝ^d; ℂ)`,
`‖ℱ f‖_{p'} ≤ ‖f‖_p`, where `p' = p.conjExponent`. -/
theorem eLpNorm_unitaryFourier_le {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    eLpNorm (unitaryFourier d f) p.conjExponent volume ≤ eLpNorm f p volume := by
  let F := ⇑(MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f)
  let c : ℝ := (2 * Real.pi) ^
    (-((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / (2 : ℝ≥0∞).toReal))
  have hdil : ⇑(unitaryFourier d f) =ᵐ[volume] fun z ↦ c • F ((2 * Real.pi)⁻¹ • z) := by
    rw [unitaryFourier_def]; exact Measure.coeFn_dilateLp (μ := volume) (p := 2) Real.two_pi_pos _
  have h1 : eLpNorm (unitaryFourier d f) p.conjExponent volume =
      ENNReal.ofReal ((2 * Real.pi) ^ ((d : ℝ) / p.conjExponent.toReal - (d : ℝ) / 2)) *
        eLpNorm F p.conjExponent volume := by
    have hc_smul : (fun z ↦ c • F ((2 * Real.pi)⁻¹ • z)) =
        c • fun z ↦ F ((2 * Real.pi)⁻¹ • z) := rfl
    rw [eLpNorm_congr_ae hdil, hc_smul, eLpNorm_const_smul,
      Measure.eLpNorm_comp_inv_smul volume F Real.two_pi_pos.ne', ← mul_assoc]
    congr 1
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos Real.two_pi_pos _),
      abs_of_pos Real.two_pi_pos, ← ENNReal.ofReal_mul (Real.rpow_nonneg Real.two_pi_pos.le _),
      ← Real.rpow_add Real.two_pi_pos, finrank_euclideanSpace_fin, ENNReal.toReal_ofNat]
    congr 2; ring
  have hexp : (d : ℝ) / p.conjExponent.toReal - (d : ℝ) / 2 ≤ 0 := by
    rw [sub_nonpos]
    by_cases hqtop : p.conjExponent = ∞
    · simp only [hqtop, ENNReal.toReal_top, div_zero]; positivity
    · have h2q : (2 : ℝ≥0∞) ≤ p.conjExponent := by
        rw [← ENNReal.HolderConjugate.conjExponent_eq (p := 2) (q := 2), ENNReal.conjExponent,
          ENNReal.conjExponent]
        gcongr
      have h2q' : (2 : ℝ) ≤ p.conjExponent.toReal := by
        simpa [ENNReal.toReal_ofNat] using ENNReal.toReal_mono hqtop h2q
      have hdiv : 1 / p.conjExponent.toReal ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) h2q'
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg d)
  have hfac : ENNReal.ofReal
      ((2 * Real.pi) ^ ((d : ℝ) / p.conjExponent.toReal - (d : ℝ) / 2)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) hexp)
  rw [h1]
  calc ENNReal.ofReal ((2 * Real.pi) ^ ((d : ℝ) / p.conjExponent.toReal - (d : ℝ) / 2)) *
        eLpNorm F p.conjExponent volume
      ≤ 1 * eLpNorm F p.conjExponent volume := by gcongr
    _ = eLpNorm F p.conjExponent volume := one_mul _
    _ ≤ eLpNorm f p volume := eLpNorm_fourierTransform_le f hp₁ hp₂

private lemma conjExponent_ofReal_of_mem_Ioo {p : ℝ} (hp : p ∈ Set.Ioo (1 : ℝ) 2) :
    (ENNReal.ofReal p).conjExponent = ENNReal.ofReal (p / (p - 1)) :=
  (((Real.holderConjugate_iff_eq_conjExponent hp.1).2 rfl).ennrealOfReal).conjExponent_eq

/-- For `1 < p < 2` and `f ∈ L² ∩ L^p`, `unitaryFourier d f ∈ L^q` with `q = p / (p - 1)`. -/
theorem memLp_unitaryFourier_of_mem_Ioo {d : ℕ}
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {p : ℝ} (hp : p ∈ Set.Ioo (1 : ℝ) 2) (hf : MemLp f (ENNReal.ofReal p) volume) :
    MemLp (unitaryFourier d f) (ENNReal.ofReal (p / (p - 1))) volume := by
  rw [← conjExponent_ofReal_of_mem_Ioo hp]
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.1.le
  have hp2 : ENNReal.ofReal p ≤ 2 := by simpa using ENNReal.ofReal_le_ofReal hp.2.le
  exact (eLpNorm_unitaryFourier_le f hp1 hp2).trans_lt hf.eLpNorm_lt_top

/-- For `1 < p < 2` and `f ∈ L² ∩ L^p`, the `L^q` norm (`q = p / (p - 1)`) of `unitaryFourier d f`
is at most the `L^p` norm of `f`. -/
theorem lpNorm_unitaryFourier_le_of_mem_Ioo {d : ℕ}
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {p : ℝ} (hp : p ∈ Set.Ioo (1 : ℝ) 2) (hf : MemLp f (ENNReal.ofReal p) volume) :
    (eLpNorm (unitaryFourier d f) (ENNReal.ofReal (p / (p - 1))) volume).toReal ≤
      (eLpNorm f (ENNReal.ofReal p) volume).toReal := by
  rw [← conjExponent_ofReal_of_mem_Ioo hp]
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.1.le
  have hp2 : ENNReal.ofReal p ≤ 2 := by simpa using ENNReal.ofReal_le_ofReal hp.2.le
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_unitaryFourier_le f hp1 hp2)


end Papers.arxiv_2509_24470

end
