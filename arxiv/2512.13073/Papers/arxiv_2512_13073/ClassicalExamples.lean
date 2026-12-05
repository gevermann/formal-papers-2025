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

public import Papers.arxiv_2512_13073.SpectralEquivariance
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis

import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Classical Orthogonal Polynomial Examples, Counterexamples, and Multimodal Transport

This module formalizes the classical Hermite–Gaussian and Legendre–affine specializations of
spectral equivariance together with the multimodal transport illustration from Jocelyn Nembé,
*Spectral Equivariance and Geometric Transport in Reproducing Kernel Hilbert Spaces: A Unified
Framework for Orthogonal Polynomial and Kernel Estimation* (`arXiv:2512.13073v1`), along with
counterexamples and sharp repairs for two statement discrepancies in the preprint:

1. **Gaussian Dilation Twin Spaces, Counterexamples, and Repaired Mehler–Hermite Equivariance**:
   - Exact Radon–Nikodym Jacobian $J_\alpha(x) = \alpha^{-1} \exp(\frac{1}{2}(1 - \alpha^{-2}) x^2)$
     (`Papers.«arxiv-2512.13073».pushforwardJacobian_posDilationGroup_gaussian`) of the standard
     Gaussian measure `gaussianReal 0 1` under `Papers.«arxiv-2512.13073».PosDilationGroup`
     (using `Papers.«arxiv-2512.13073».instIsSMulQuasiInvariantPosDilationGroupGaussianReal` from
     `Papers.«arxiv-2512.13073».SpectralEquivariance`).
   - Counterexamples
     `Papers.«arxiv-2512.13073».counterexample_cor_classical_literal_hermite_not_unit_norm` and
     `Papers.«arxiv-2512.13073».counterexample_sec7_literal_gaussian_jacobian_and_hermite` at
     $\alpha = 2$,
     $k = 0$ demonstrating that the literal expressions in `\label{cor:classical}` and
     `\label{sec:examples}` have $L^2(\gamma)$ squared integral $1/2 \neq 1$ (and Gaussian integral
     $1/2 \neq 1$ for the literal Jacobian).
   - Repaired dilated Hermite basis `Papers.«arxiv-2512.13073».transportedHermiteBasis`, its
     explicit almost-
     everywhere formula `Papers.«arxiv-2512.13073».coeFn_transportedHermiteBasis`, the Mehler kernel
     `Papers.«arxiv-2512.13073».mehlerKernelLp` / `Papers.«arxiv-2512.13073».mehlerBaseKernel` for
     $|\rho| < 1$, the repaired
     Mehler spectral equivariance theorem `Papers.«arxiv-2512.13073».spectral_equivariance_mehler`,
     and a concrete
     joint non-vacuity witness
     `Papers.«arxiv-2512.13073».spectral_equivariance_mehler_nonvacuity_witness` at
     $\rho = 1/2$ and $\alpha = 2$.
2. **Affine Twin Spaces, Interval Non-Invariance Counterexample, and Repaired Legendre Transport**:
   - Counterexample `Papers.«arxiv-2512.13073».counterexample_posAffine_not_mapsTo_unitIcc` showing
     that
     nontrivial elements of `Papers.«arxiv-2512.13073».PosAffineGroup` do not preserve $[-1, 1]$.
   - Ambient $L^2(\mathbb{R})$ indicator-extended Legendre system
     `Papers.«arxiv-2512.13073».legendreAmbientFun` /
     `Papers.«arxiv-2512.13073».legendreAmbientLp`, transported formula
     `Papers.«arxiv-2512.13073».coeFn_twinTransportOp_legendreAmbientLp` supported on $[b - a, b +
     a]$, and
     ambient Mercer spectral expansion and eigenfunction diagonalization
     `Papers.«arxiv-2512.13073».spectral_equivariance_legendre_ambient`.
   - Interval $L^2$ unitary equivalence `Papers.«arxiv-2512.13073».affineLegendreEquiv` from $(-1,
     1]$ onto
     $(b - a, b + a]$ carrying `Polynomial.jacobiHilbertBasis` to a complete orthonormal basis
     `Papers.«arxiv-2512.13073».affineLegendreHilbertBasis` on $(b - a, b + a]$.
3. **Multimodal Gaussian Transport (`\label{sec:examples}`, Section 7.3)**:
   - Exact Cameron–Martin translation Radon–Nikodym Jacobian $\exp(b x - b^2 / 2)$
     (`Papers.«arxiv-2512.13073».pushforwardJacobian_realTranslationGroup_gaussian`) for
     `Papers.«arxiv-2512.13073».RealTranslationGroup` on `gaussianReal 0 1` (using
     `Papers.«arxiv-2512.13073».instIsSMulQuasiInvariantRealTranslationGroupGaussianReal` from
     `Papers.«arxiv-2512.13073».SpectralEquivariance`).
   - Bimodal Gaussian mixture density `Papers.«arxiv-2512.13073».bimodalGaussianDensity` with
     nonnegativity, unit
     total mass, and $L^2(\mathbb{R})$ membership.
   - Mode translations `Papers.«arxiv-2512.13073».modeShiftPos` ($x \mapsto x + 2$) and
     `Papers.«arxiv-2512.13073».modeShiftNeg`
     ($x \mapsto x - 2$), transported Hermite bases on both $L^2(\mathbb{R})$ and $L^2(\gamma)$,
     two-mode $L^2(\mathbb{R})$ convergence
     `Papers.«arxiv-2512.13073».tendsto_bimodalGaussian_spectralTruncation_atTop`, and
     mode-shift-invariant
     approximation error bound
     `Papers.«arxiv-2512.13073».norm_bimodalGaussian_sub_twoMode_truncation_le`.

## Main declarations

* `Papers.«arxiv-2512.13073».pushforwardJacobian_posDilationGroup_gaussian`,
  `Papers.«arxiv-2512.13073».counterexample_cor_classical_literal_hermite_not_unit_norm`,
  `Papers.«arxiv-2512.13073».counterexample_sec7_literal_gaussian_jacobian_and_hermite`.
* `Papers.«arxiv-2512.13073».transportedHermiteBasis`,
  `Papers.«arxiv-2512.13073».coeFn_transportedHermiteBasis`,
  `Papers.«arxiv-2512.13073».coeFn_transportedHermiteBasis_rpow`,
  `Papers.«arxiv-2512.13073».summable_mehler_sq`,
  `Papers.«arxiv-2512.13073».mehlerKernelLp`, `Papers.«arxiv-2512.13073».mehlerBaseKernel`,
  `Papers.«arxiv-2512.13073».memLp_mehlerBaseKernel`,
  `Papers.«arxiv-2512.13073».toLp_mehlerBaseKernel`,
  `Papers.«arxiv-2512.13073».spectral_equivariance_mehler`,
  `Papers.«arxiv-2512.13073».not_smulInvariantMeasure_posDilation_gaussian`,
  `Papers.«arxiv-2512.13073».spectral_equivariance_mehler_nonvacuity_witness`.
* `Papers.«arxiv-2512.13073».counterexample_posAffine_not_mapsTo_unitIcc`,
  `Papers.«arxiv-2512.13073».legendreAmbientFun`,
  `Papers.«arxiv-2512.13073».memLp_legendreAmbientFun`,
  `Papers.«arxiv-2512.13073».legendreAmbientLp`,
  `Papers.«arxiv-2512.13073».orthonormal_legendreAmbientLp`,
  `Papers.«arxiv-2512.13073».coeFn_twinTransportOp_legendreAmbientLp`,
  `Papers.«arxiv-2512.13073».support_transported_legendreAmbientFun_subset`,
  `Papers.«arxiv-2512.13073».coeFn_twinTransportOp_legendreAmbientLp_indicator`,
  `Papers.«arxiv-2512.13073».orthonormal_twinTransportOp_legendreAmbientLp`,
  `Papers.«arxiv-2512.13073».legendreAmbientKernelLp`,
  `Papers.«arxiv-2512.13073».legendreAmbientBaseKernel`,
  `Papers.«arxiv-2512.13073».spectral_equivariance_legendre_ambient`,
  `Papers.«arxiv-2512.13073».jacobiMeasure_zero_zero_eq_restrict_Ioc`,
  `Papers.«arxiv-2512.13073».affineLegendreEquiv`,
  `Papers.«arxiv-2512.13073».coeFn_affineLegendreEquiv`,
  `Papers.«arxiv-2512.13073».coeFn_affineLegendreEquiv_symm`,
  `Papers.«arxiv-2512.13073».affineLegendreHilbertBasis`,
  `Papers.«arxiv-2512.13073».coeFn_affineLegendreHilbertBasis`.
* `Papers.«arxiv-2512.13073».pushforwardJacobian_realTranslationGroup_gaussian`,
  `Papers.«arxiv-2512.13073».bimodalGaussianDensity`,
  `Papers.«arxiv-2512.13073».bimodalGaussianDensity_nonneg`,
  `Papers.«arxiv-2512.13073».integrable_bimodalGaussianDensity`,
  `Papers.«arxiv-2512.13073».integral_bimodalGaussianDensity_eq_one`,
  `Papers.«arxiv-2512.13073».memLp_two_gaussianPDFReal_add`,
  `Papers.«arxiv-2512.13073».memLp_two_bimodalGaussianDensity`,
  `Papers.«arxiv-2512.13073».modeShiftPos`,
  `Papers.«arxiv-2512.13073».modeShiftNeg`,
  `Papers.«arxiv-2512.13073».coeFn_transportedHermiteFunBasis`,
  `Papers.«arxiv-2512.13073».coeFn_transportedGaussianHermiteBasis_translation`,
  `Papers.«arxiv-2512.13073».standardGaussianLp`, `Papers.«arxiv-2512.13073».bimodalModeNegLp`,
  `Papers.«arxiv-2512.13073».bimodalModePosLp`,
  `Papers.«arxiv-2512.13073».toLp_bimodalGaussianDensity_eq`,
  `Papers.«arxiv-2512.13073».tendsto_twoMode_spectralTruncation_atTop`,
  `Papers.«arxiv-2512.13073».tendsto_bimodalGaussian_spectralTruncation_atTop`,
  `Papers.«arxiv-2512.13073».norm_bimodalGaussian_sub_twoMode_truncation_le`.

## Source correspondence

* `\label{cor:classical}` (classical Hermite and Legendre spectral equivariance):
  `Papers.«arxiv-2512.13073».pushforwardJacobian_posDilationGroup_gaussian` through
  `Papers.«arxiv-2512.13073».affineLegendreHilbertBasis`.
* `\label{sec:examples}` (Gaussian/Mehler/Hermite, affine/Legendre, and multimodal Gaussian
  transport examples): `Papers.«arxiv-2512.13073».transportedHermiteBasis` through
  `Papers.«arxiv-2512.13073».norm_bimodalGaussian_sub_twoMode_truncation_le`.
-/

public section
noncomputable section

open Filter Finset Function MeasureTheory Polynomial ProbabilityTheory Set Submodule
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2512_13073

/-! ### Section 1: Gaussian Dilation Quasi-Invariance, Counterexamples, and Mehler Equivariance -/

section GaussianQuasiInvarianceHelpers

private theorem gaussianReal_zero_one_eq_withDensity :
    (gaussianReal 0 1 : Measure ℝ) =
      (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x)) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]

private theorem gaussianReal_zero_one_ac_volume :
    (gaussianReal 0 1 : Measure ℝ) ≪ (volume : Measure ℝ) := by
  rw [gaussianReal_zero_one_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

private theorem volume_ac_gaussianReal_zero_one :
    (volume : Measure ℝ) ≪ (gaussianReal 0 1 : Measure ℝ) := by
  rw [gaussianReal_zero_one_eq_withDensity]
  exact withDensity_absolutelyContinuous' (by fun_prop)
    (.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (gaussianPDFReal_pos 0 1 x one_ne_zero)).ne')

private theorem gaussianPDFReal_zero_one_div (y x : ℝ) :
    gaussianPDFReal 0 1 y / gaussianPDFReal 0 1 x = Real.exp ((x ^ 2 - y ^ 2) / 2) := by
  have hc : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [TauCeti.Probability.gaussianPDFReal_zero_one y,
    TauCeti.Probability.gaussianPDFReal_zero_one x, mul_div_mul_left _ _ hc, ← Real.exp_sub]
  congr 1
  ring

private theorem pushforwardJacobian_gaussianReal_ae {G : Type*} [Group G] [MulAction G ℝ]
    [MeasurableConstSMul G ℝ] [IsSMulQuasiInvariant G ℝ (volume : Measure ℝ)] (g : G) :
    MeasureTheory.pushforwardJacobian (gaussianReal 0 1) g =ᵐ[gaussianReal 0 1]
      fun x ↦ MeasureTheory.pushforwardJacobian (volume : Measure ℝ) g x *
        Real.exp ((x ^ 2 - (g⁻¹ • x) ^ 2) / 2) := by
  let w : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x)
  have hw : Measurable w := by fun_prop
  have hw0 : ∀ᵐ x ∂(volume : Measure ℝ), w x ≠ 0 :=
    .of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (gaussianPDFReal_pos 0 1 x one_ne_zero)).ne'
  have hwt : ∀ᵐ x ∂(volume : Measure ℝ), w x < ⊤ := .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hcoc := MeasureTheory.smulRNCocycle_withDensity (volume : Measure ℝ) hw hw0 hwt g⁻¹
  rw [← gaussianReal_zero_one_eq_withDensity] at hcoc
  filter_upwards [hcoc.filter_mono gaussianReal_zero_one_ac_volume.ae_le] with x hx
  have hreal := congrArg ENNReal.toReal hx
  have hw_toReal : ∀ z, (w z).toReal = gaussianPDFReal 0 1 z := fun z ↦
    ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z)
  simp only [ENNReal.toReal_mul, hw_toReal, ← MeasureTheory.pushforwardJacobian_apply] at hreal
  have hpos : gaussianPDFReal 0 1 x ≠ 0 := (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
  rw [← gaussianPDFReal_zero_one_div (g⁻¹ • x) x]
  field_simp [hpos]
  linarith [hreal]

end GaussianQuasiInvarianceHelpers

section GaussianDilationAndMehler

/-- Exact Radon–Nikodym Jacobian of `gaussianReal 0 1` under `g : PosDilationGroup`:
$J_g(x) = g.\mathrm{scale}^{-1} \exp(\frac{1}{2}(1 - (g.\mathrm{scale}^2)^{-1}) x^2)$ almost
everywhere. -/
theorem pushforwardJacobian_posDilationGroup_gaussian (g : PosDilationGroup) :
    MeasureTheory.pushforwardJacobian (gaussianReal 0 1) g =ᵐ[gaussianReal 0 1]
      fun x ↦ g.scale⁻¹ * Real.exp ((1 / 2) * (1 - (g.scale ^ 2)⁻¹) * x ^ 2) := by
  filter_upwards [pushforwardJacobian_gaussianReal_ae g,
    (pushforwardJacobian_posDilationGroup_volume g).filter_mono
      gaussianReal_zero_one_ac_volume.ae_le] with x hjac hvol
  rw [hjac, hvol, PosDilationGroup.smul_apply, PosDilationGroup.scale_inv]
  congr 2
  ring

private theorem eval_orthonormalHermitePoly_zero (y : ℝ) :
    (orthonormalHermitePoly 0).eval y = 1 := by
  rw [eval_orthonormalHermitePoly, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, inv_one,
    one_mul, TauCeti.eval_hermiteℝ, Polynomial.hermite_zero]
  exact _root_.map_one (aeval y)

/-- **Counterexample to the un-weighted dilated Hermite formula**: at dilation scale $\alpha = 2$
and degree $k = 0$, the function $x \mapsto 2^{-1/2} H_0(2^{-1} x)$ has squared
$L^2(\mathrm{gaussianReal}\ 0\ 1)$ integral equal to $1/2 \neq 1$, so the un-weighted dilated
Hermite family is neither unit-norm at $k = 0$ nor orthonormal in
$L^2(\mathrm{gaussianReal}\ 0\ 1)$. -/
theorem counterexample_cor_classical_literal_hermite_not_unit_norm :
    (∫ x, ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (orthonormalHermitePoly 0).eval ((2 : ℝ)⁻¹ * x)) ^ 2
        ∂(gaussianReal 0 1)) = 1 / 2 ∧
    (∫ x, ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (orthonormalHermitePoly 0).eval ((2 : ℝ)⁻¹ * x)) ^ 2
        ∂(gaussianReal 0 1)) ≠ 1 ∧
    ∃ hmem : ∀ k : ℕ, MemLp (fun x ↦ (2 : ℝ) ^ (-(1 / 2 : ℝ)) *
        (orthonormalHermitePoly k).eval ((2 : ℝ)⁻¹ * x)) 2 (gaussianReal 0 1),
      ¬ Orthonormal ℝ (fun k ↦ (hmem k).toLp _) := by
  have hrpow_sq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hint : (∫ x, ((2 : ℝ) ^ (-(1 / 2 : ℝ)) *
        (orthonormalHermitePoly 0).eval ((2 : ℝ)⁻¹ * x)) ^ 2 ∂(gaussianReal 0 1)) = 1 / 2 := by
    simp_rw [eval_orthonormalHermitePoly_zero, mul_one, hrpow_sq]
    rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hmem : ∀ k : ℕ, MemLp (fun x ↦ (2 : ℝ) ^ (-(1 / 2 : ℝ)) *
      (orthonormalHermitePoly k).eval ((2 : ℝ)⁻¹ * x)) 2 (gaussianReal 0 1) := fun k ↦ by
    let q : ℝ[X] := C ((2 : ℝ) ^ (-(1 / 2 : ℝ))) *
      (orthonormalHermitePoly k).comp (C (2 : ℝ)⁻¹ * X)
    refine (memLp_two_eval_of_hasFiniteMoments hasFiniteMoments_gaussianReal_zero_one q).congr_norm
      (by fun_prop) (.of_forall fun x ↦ ?_)
    simp [q]
  refine ⟨hint, by linarith, hmem, fun horth ↦ ?_⟩
  have hnorm1 := horth.1 0
  have hsq : ‖(hmem 0).toLp _‖ ^ 2 = 1 / 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine (integral_congr_ae ?_).trans hint
    filter_upwards [(hmem 0).coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, RCLike.conj_to_real, ← sq]
  rw [hnorm1, one_pow] at hsq
  norm_num at hsq

/-- **Counterexample to the un-normalized Gaussian dilation Jacobian and basis formula**: at
$\alpha = 2$ and $k = 0$, the function $x \mapsto \exp(\frac{1}{2}(1 - 2^2) x^2)$ has integral
$1/2 \neq 1$ under `gaussianReal 0 1` (hence cannot agree almost everywhere with
`pushforwardJacobian (gaussianReal 0 1) ⟨2, _⟩`), and the literal basis candidate
$x \mapsto \exp(\frac{1}{4}(1 - 2^2) x^2) H_0(2^{-1} x)$ has squared
$L^2(\mathrm{gaussianReal}\ 0\ 1)$ integral $1/2 \neq 1$. -/
theorem counterexample_sec7_literal_gaussian_jacobian_and_hermite :
    let g : PosDilationGroup := ⟨2, by norm_num⟩
    (∫ x, Real.exp ((1 / 2) * (1 - (2 : ℝ) ^ 2) * x ^ 2) ∂(gaussianReal 0 1)) = 1 / 2 ∧
    (∫ x, Real.exp ((1 / 2) * (1 - (2 : ℝ) ^ 2) * x ^ 2) ∂(gaussianReal 0 1)) ≠ 1 ∧
    ¬ ((fun x ↦ Real.exp ((1 / 2) * (1 - (2 : ℝ) ^ 2) * x ^ 2)) =ᵐ[gaussianReal 0 1]
        MeasureTheory.pushforwardJacobian (gaussianReal 0 1) g) ∧
    (∫ x, (Real.exp ((1 / 4) * (1 - (2 : ℝ) ^ 2) * x ^ 2) *
        (orthonormalHermitePoly 0).eval ((2 : ℝ)⁻¹ * x)) ^ 2 ∂(gaussianReal 0 1)) = 1 / 2 ∧
    (∫ x, (Real.exp ((1 / 4) * (1 - (2 : ℝ) ^ 2) * x ^ 2) *
        (orthonormalHermitePoly 0).eval ((2 : ℝ)⁻¹ * x)) ^ 2 ∂(gaussianReal 0 1)) ≠ 1 := by
  intro g
  have hint_jac : (∫ x, Real.exp ((1 / 2) * (1 - (2 : ℝ) ^ 2) * x ^ 2) ∂(gaussianReal 0 1)) =
      1 / 2 := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hpt : (fun x : ℝ ↦ gaussianPDFReal 0 1 x •
          Real.exp ((1 / 2) * (1 - (2 : ℝ) ^ 2) * x ^ 2)) =
        fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(2 : ℝ) * x ^ 2) := funext fun x ↦ by
      rw [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hpt, integral_const_mul, integral_gaussian (2 : ℝ)]
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [Real.sqrt_div hpi.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [(Real.sqrt_pos.mpr hpi).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hnot_ae : ¬ ((fun x ↦ Real.exp ((1 / 2) * (1 - (2 : ℝ) ^ 2) * x ^ 2)) =ᵐ[gaussianReal 0 1]
      MeasureTheory.pushforwardJacobian (gaussianReal 0 1) g) := fun hae ↦ by
    have hint1 : ∫ x, MeasureTheory.pushforwardJacobian (gaussianReal 0 1) g x
        ∂(gaussianReal 0 1) = 1 := by
      simpa using MeasureTheory.integral_pushforwardJacobian_smul (gaussianReal 0 1) g
        (fun _ ↦ (1 : ℝ))
    have heq := (integral_congr_ae hae).symm.trans hint_jac
    rw [hint1] at heq
    norm_num at heq
  have hint_sq : (∫ x, (Real.exp ((1 / 4) * (1 - (2 : ℝ) ^ 2) * x ^ 2) *
      (orthonormalHermitePoly 0).eval ((2 : ℝ)⁻¹ * x)) ^ 2 ∂(gaussianReal 0 1)) = 1 / 2 := by
    refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans hint_jac
    rw [eval_orthonormalHermitePoly_zero, mul_one, sq, ← Real.exp_add]
    congr 1
    ring
  exact ⟨hint_jac, by linarith, hnot_ae, hint_sq, by linarith⟩

/-- Repaired dilated Hermite Hilbert basis $H^{(g)} = U_g H$ of `Lp ℝ 2 (gaussianReal 0 1)` for
`g : PosDilationGroup`. -/
def transportedHermiteBasis (g : PosDilationGroup) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (gaussianReal 0 1)) :=
  transportedBasis (TauCeti.gaussianHermiteHilbertBasis ℝ) g

/-- Definitional unfolding of `Papers.«arxiv-2512.13073».transportedHermiteBasis`. -/
theorem transportedHermiteBasis_def (g : PosDilationGroup) :
    transportedHermiteBasis g = transportedBasis (TauCeti.gaussianHermiteHilbertBasis ℝ) g := by
  rfl

@[simp, grind =]
theorem transportedHermiteBasis_apply (g : PosDilationGroup) (k : ℕ) :
    transportedHermiteBasis g k =
      twinTransportOp (gaussianReal 0 1) g (TauCeti.gaussianHermiteHilbertBasis ℝ k) := by
  rw [transportedHermiteBasis_def, transportedBasis_apply]

/-- Explicit `gaussianReal 0 1`-almost-everywhere formula for the repaired dilated Hermite basis:
$H_k^{(g)}(x) = \sqrt{g.\mathrm{scale}^{-1}} \exp(\frac{1}{4}(1 - (g.\mathrm{scale}^2)^{-1}) x^2)
H_k(g.\mathrm{scale}^{-1} x)$. -/
theorem coeFn_transportedHermiteBasis (g : PosDilationGroup) (k : ℕ) :
    ⇑(transportedHermiteBasis g k) =ᵐ[gaussianReal 0 1]
      fun x ↦ Real.sqrt g.scale⁻¹ *
        Real.exp ((1 / 4) * (1 - (g.scale ^ 2)⁻¹) * x ^ 2) *
          (orthonormalHermitePoly k).eval (g.scale⁻¹ * x) := by
  rw [transportedHermiteBasis_apply]
  have hpull : (fun x : ℝ ↦ TauCeti.gaussianHermiteHilbertBasis ℝ k (g⁻¹ • x)) =ᵐ[gaussianReal 0 1]
      fun x ↦ (orthonormalHermitePoly k).eval (g⁻¹ • x) :=
    (coeFn_gaussianHermiteHilbertBasis_eq_orthonormalHermitePoly k).comp_tendsto
      (IsSMulQuasiInvariant.tendsto_smul_ae g⁻¹)
  filter_upwards [coeFn_twinTransportOp (gaussianReal 0 1) g
      (TauCeti.gaussianHermiteHilbertBasis ℝ k),
    pushforwardJacobian_posDilationGroup_gaussian g, hpull] with x hU hjac hk
  rw [hU, hjac, hk, PosDilationGroup.smul_apply, PosDilationGroup.scale_inv,
    Real.sqrt_mul (inv_nonneg.mpr g.scale_pos.le)]
  have hexp : Real.sqrt (Real.exp ((1 / 2) * (1 - (g.scale ^ 2)⁻¹) * x ^ 2)) =
      Real.exp ((1 / 4) * (1 - (g.scale ^ 2)⁻¹) * x ^ 2) := by
    have hsplit : (1 / 2 : ℝ) * (1 - (g.scale ^ 2)⁻¹) * x ^ 2 =
        (1 / 4) * (1 - (g.scale ^ 2)⁻¹) * x ^ 2 +
          (1 / 4) * (1 - (g.scale ^ 2)⁻¹) * x ^ 2 := by ring
    rw [hsplit, Real.exp_add]
    exact Real.sqrt_mul_self (Real.exp_pos _).le
  rw [hexp]

/-- Real-power prefactor form of `Papers.«arxiv-2512.13073».coeFn_transportedHermiteBasis` writing
$\sqrt{g.\mathrm{scale}^{-1}} = g.\mathrm{scale}^{-1/2}$. -/
theorem coeFn_transportedHermiteBasis_rpow (g : PosDilationGroup) (k : ℕ) :
    ⇑(transportedHermiteBasis g k) =ᵐ[gaussianReal 0 1]
      fun x ↦ g.scale ^ (-(1 / 2 : ℝ)) *
        Real.exp ((1 / 4) * (1 - (g.scale ^ 2)⁻¹) * x ^ 2) *
          (orthonormalHermitePoly k).eval (g.scale⁻¹ * x) := by
  have hrpow : Real.sqrt g.scale⁻¹ = g.scale ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg g.scale_pos.le, ← Real.sqrt_eq_rpow, Real.sqrt_inv]
  filter_upwards [coeFn_transportedHermiteBasis g k] with x hx
  rw [hx, hrpow]

/-- Square-summability $\sum_{k \ge 0} (\rho^k)^2 < \infty$ of the Mehler eigenvalue sequence for
$|\rho| < 1$. -/
theorem summable_mehler_sq {ρ : ℝ} (hρ : |ρ| < 1) :
    Summable (fun k : ℕ ↦ (ρ ^ k) ^ 2) := by
  have hρ2 : ρ ^ 2 < 1 := by
    calc ρ ^ 2 = |ρ| ^ 2 := (sq_abs ρ).symm
      _ < 1 ^ 2 := pow_lt_pow_left₀ hρ (abs_nonneg ρ) two_ne_zero
      _ = 1 := one_pow 2
  exact (summable_geometric_of_lt_one (sq_nonneg ρ) hρ2).congr fun k ↦ by ring

/-- The Mehler spectral kernel $\sum_{k \ge 0} \rho^k (H_k \otimes H_k)$ in
`Lp ℝ 2 ((gaussianReal 0 1).prod (gaussianReal 0 1))`. -/
def mehlerKernelLp (ρ : ℝ) : Lp ℝ 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  mercerKernelLp (TauCeti.gaussianHermiteHilbertBasis ℝ) (fun k ↦ ρ ^ k)

/-- Definitional unfolding of `Papers.«arxiv-2512.13073».mehlerKernelLp`. -/
theorem mehlerKernelLp_def (ρ : ℝ) :
    mehlerKernelLp ρ = mercerKernelLp (TauCeti.gaussianHermiteHilbertBasis ℝ) (fun k ↦ ρ ^ k) := by
  rfl

/-- Curried two-variable representative of `mehlerKernelLp ρ` for Hilbert–Schmidt operator
construction. -/
def mehlerBaseKernel (ρ : ℝ) (x y : ℝ) : ℝ :=
  Function.curry (⇑(mehlerKernelLp ρ)) x y

/-- Definitional unfolding of `Papers.«arxiv-2512.13073».mehlerBaseKernel`. -/
theorem mehlerBaseKernel_def (ρ : ℝ) :
    mehlerBaseKernel ρ = Function.curry (⇑(mehlerKernelLp ρ)) := by
  rfl

@[simp, grind =]
theorem mehlerBaseKernel_apply (ρ x y : ℝ) :
    mehlerBaseKernel ρ x y = mehlerKernelLp ρ (x, y) := by
  rfl

/-- `Function.uncurry (mehlerBaseKernel ρ)` belongs to
`L²((gaussianReal 0 1).prod (gaussianReal 0 1))`. -/
theorem memLp_mehlerBaseKernel (ρ : ℝ) :
    MemLp (Function.uncurry (mehlerBaseKernel ρ)) 2
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  Lp.memLp (mehlerKernelLp ρ)

/-- Projecting `Function.uncurry (mehlerBaseKernel ρ)` into `Lp` recovers `mehlerKernelLp ρ`. -/
@[simp]
theorem toLp_mehlerBaseKernel (ρ : ℝ) :
    (memLp_mehlerBaseKernel ρ).toLp (Function.uncurry (mehlerBaseKernel ρ)) = mehlerKernelLp ρ :=
  Lp.toLp_coeFn (mehlerKernelLp ρ) (memLp_mehlerBaseKernel ρ)

/-- **Repaired Spectral Equivariance for Gaussian Dilations and the Mehler Kernel**: for every
dilation `g : PosDilationGroup` and every correlation parameter $|\rho| < 1$,
`transportedHermiteBasis g` is a complete orthonormal basis of `Lp ℝ 2 (gaussianReal 0 1)`
diagonalizing the transported Mehler integral operator with eigenvalues $\rho^k$, preserving the
real spectrum, and expanding the transported Mehler kernel unconditionally in
`Lp ℝ 2 ((gaussianReal 0 1).prod (gaussianReal 0 1))`. -/
theorem spectral_equivariance_mehler (g : PosDilationGroup) {ρ : ℝ} (hρ : |ρ| < 1) :
    (Orthonormal ℝ (transportedHermiteBasis g) ∧
      (Submodule.span ℝ (Set.range (transportedHermiteBasis g))).topologicalClosure = ⊤) ∧
    ((∀ k : ℕ,
        twinIntegralOp (gaussianReal 0 1) g (mehlerBaseKernel ρ) (memLp_mehlerBaseKernel ρ)
          (transportedHermiteBasis g k) =
          ρ ^ k • transportedHermiteBasis g k) ∧
      spectrum ℝ
          (twinIntegralOp (gaussianReal 0 1) g (mehlerBaseKernel ρ) (memLp_mehlerBaseKernel ρ)) =
        spectrum ℝ (hsIntegralOp (mehlerBaseKernel ρ) (memLp_mehlerBaseKernel ρ))) ∧
    HasSum (fun k ↦ ρ ^ k • outerLp (transportedHermiteBasis g k) (transportedHermiteBasis g k))
      ((MeasureTheory.memLp_two_transportedKernel (gaussianReal 0 1) g
          (memLp_mehlerBaseKernel ρ)).toLp
        (Function.uncurry
          (MeasureTheory.transportedKernel (gaussianReal 0 1) g (mehlerBaseKernel ρ)))) := by
  simpa only [← transportedHermiteBasis_def] using
    spectral_equivariance g (memLp_mehlerBaseKernel ρ) (summable_mehler_sq hρ)
      (toLp_mehlerBaseKernel ρ)

/-- `gaussianReal 0 1` is quasi-invariant under `PosDilationGroup` without being invariant. -/
theorem not_smulInvariantMeasure_posDilation_gaussian :
    ¬ SMulInvariantMeasure PosDilationGroup ℝ (gaussianReal 0 1) := by
  intro hinv
  let g : PosDilationGroup := ⟨2, by norm_num⟩
  have hae : (fun x : ℝ ↦ g.scale⁻¹ * Real.exp ((1 / 2) * (1 - (g.scale ^ 2)⁻¹) * x ^ 2)) =ᵐ[volume]
      (1 : ℝ → ℝ) :=
    ((pushforwardJacobian_posDilationGroup_gaussian g).symm.trans
      (MeasureTheory.pushforwardJacobian_of_invariant_ae (gaussianReal 0 1) g)).filter_mono
      volume_ac_gaussianReal_zero_one.ae_le
  have hcont : Continuous
      (fun x : ℝ ↦ g.scale⁻¹ * Real.exp ((1 / 2) * (1 - (g.scale ^ 2)⁻¹) * x ^ 2)) := by fun_prop
  have hopen : IsOpen {x : ℝ |
      g.scale⁻¹ * Real.exp ((1 / 2) * (1 - (g.scale ^ 2)⁻¹) * x ^ 2) ≠ 1} :=
    isOpen_compl_singleton.preimage hcont
  have h0 : (0 : ℝ) ∈ {x : ℝ |
      g.scale⁻¹ * Real.exp ((1 / 2) * (1 - (g.scale ^ 2)⁻¹) * x ^ 2) ≠ 1} := by
    simp [g]
  exact (hopen.measure_pos (volume : Measure ℝ) ⟨0, h0⟩).ne' (mem_ae_iff.mp hae)

/-- **Joint intended-domain non-vacuity witness for `spectral_equivariance`**: at $\rho = 1/2$ and
dilation $g = 2 \in \mathrm{PosDilationGroup}$ on `(ℝ, gaussianReal 0 1)`, the action is genuinely
non-measure-preserving ($(g \cdot \_)_\# \gamma \neq \gamma$ and `¬ SMulInvariantMeasure`), the
base Mehler integral operator is nonzero, and all conclusions of spectral equivariance hold
simultaneously. -/
theorem spectral_equivariance_mehler_nonvacuity_witness :
    let g : PosDilationGroup := ⟨2, by norm_num⟩
    ¬ SMulInvariantMeasure PosDilationGroup ℝ (gaussianReal 0 1) ∧
    Measure.map (g • ·) (gaussianReal 0 1) ≠ gaussianReal 0 1 ∧
    hsIntegralOp (mehlerBaseKernel (1 / 2)) (memLp_mehlerBaseKernel (1 / 2)) ≠ 0 ∧
    ((Orthonormal ℝ (transportedHermiteBasis g) ∧
      (Submodule.span ℝ (Set.range (transportedHermiteBasis g))).topologicalClosure = ⊤) ∧
    ((∀ k : ℕ,
        twinIntegralOp (gaussianReal 0 1) g (mehlerBaseKernel (1 / 2))
          (memLp_mehlerBaseKernel (1 / 2)) (transportedHermiteBasis g k) =
          (1 / 2 : ℝ) ^ k • transportedHermiteBasis g k) ∧
      spectrum ℝ (twinIntegralOp (gaussianReal 0 1) g (mehlerBaseKernel (1 / 2))
          (memLp_mehlerBaseKernel (1 / 2))) =
        spectrum ℝ (hsIntegralOp (mehlerBaseKernel (1 / 2)) (memLp_mehlerBaseKernel (1 / 2)))) ∧
    HasSum (fun k ↦ (1 / 2 : ℝ) ^ k •
        outerLp (transportedHermiteBasis g k) (transportedHermiteBasis g k))
      ((MeasureTheory.memLp_two_transportedKernel (gaussianReal 0 1) g
          (memLp_mehlerBaseKernel (1 / 2))).toLp
        (Function.uncurry
          (MeasureTheory.transportedKernel (gaussianReal 0 1) g (mehlerBaseKernel (1 / 2)))))) := by
  intro g
  have hmap_ne : Measure.map (g • ·) (gaussianReal 0 1) ≠ gaussianReal 0 1 := fun hmap ↦ by
    have hrn : MeasureTheory.pushforwardJacobian (gaussianReal 0 1) g =ᵐ[gaussianReal 0 1] 1 := by
      filter_upwards [Measure.rnDeriv_self (gaussianReal 0 1)] with x hx
      rw [MeasureTheory.pushforwardJacobian_eq_toReal_rnDeriv, hmap, hx, Pi.one_apply,
        ENNReal.toReal_one]
    have hae := ((pushforwardJacobian_posDilationGroup_gaussian g).symm.trans hrn).filter_mono
      volume_ac_gaussianReal_zero_one.ae_le
    have hcont : Continuous
        (fun x : ℝ ↦ g.scale⁻¹ * Real.exp ((1 / 2) * (1 - (g.scale ^ 2)⁻¹) * x ^ 2)) := by fun_prop
    have hopen : IsOpen {x : ℝ |
        g.scale⁻¹ * Real.exp ((1 / 2) * (1 - (g.scale ^ 2)⁻¹) * x ^ 2) ≠ 1} :=
      isOpen_compl_singleton.preimage hcont
    have h0 : (0 : ℝ) ∈ {x : ℝ |
        g.scale⁻¹ * Real.exp ((1 / 2) * (1 - (g.scale ^ 2)⁻¹) * x ^ 2) ≠ 1} := by simp [g]
    exact (hopen.measure_pos (volume : Measure ℝ) ⟨0, h0⟩).ne' (mem_ae_iff.mp hae)
  have hop_ne : hsIntegralOp (mehlerBaseKernel (1 / 2)) (memLp_mehlerBaseKernel (1 / 2)) ≠ 0 := by
    intro h0
    have heig := hsIntegralOp_apply_basis (memLp_mehlerBaseKernel (1 / 2))
      (summable_mehler_sq (by norm_num : |(1 / 2 : ℝ)| < 1)) (toLp_mehlerBaseKernel (1 / 2)) 0
    rw [h0, zero_apply, pow_zero, one_smul] at heig
    have hnorm := (TauCeti.gaussianHermiteHilbertBasis ℝ).orthonormal.1 0
    rw [← heig, norm_zero] at hnorm
    exact zero_ne_one hnorm
  exact ⟨not_smulInvariantMeasure_posDilation_gaussian, hmap_ne, hop_ne,
    spectral_equivariance_mehler g (by norm_num : |(1 / 2 : ℝ)| < 1)⟩

end GaussianDilationAndMehler

/-! ### Section 2: Affine Twin Spaces, Counterexample, and Repaired Legendre Equivariance -/

section AffineLegendre

/-- **Counterexample to unit-interval invariance under `PosAffineGroup`**: there exists a
non-identity positive affine transformation $g \in \mathrm{PosAffineGroup}$ (namely $x \mapsto 2 x$)
that does not map $[-1, 1]$ into $[-1, 1]$. -/
theorem counterexample_posAffine_not_mapsTo_unitIcc :
    ∃ g : PosAffineGroup, g ≠ 1 ∧
      ¬ Set.MapsTo (g • ·) (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) := by
  refine ⟨⟨2, by norm_num, 0⟩, fun h ↦ ?_, fun hmaps ↦ ?_⟩
  · have hs := congrArg PosAffineGroup.scale h
    norm_num at hs
  · have hmem := hmaps (by norm_num : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
    simp only [PosAffineGroup.smul_apply, Set.mem_Icc] at hmem
    linarith

/-- Indicator-extended orthonormal Legendre polynomial on `ℝ`, equal to
`(orthonormalLegendreUnitPoly k).eval x` on `[-1, 1]` and `0` outside `[-1, 1]`. -/
def legendreAmbientFun (k : ℕ) (x : ℝ) : ℝ :=
  (Set.Icc (-1 : ℝ) 1).indicator (fun t ↦ (orthonormalLegendreUnitPoly k).eval t) x

/-- Definitional unfolding of `Papers.«arxiv-2512.13073».legendreAmbientFun`. -/
theorem legendreAmbientFun_def (k : ℕ) :
    legendreAmbientFun k =
      (Set.Icc (-1 : ℝ) 1).indicator (fun t ↦ (orthonormalLegendreUnitPoly k).eval t) := by
  rfl

@[simp, grind =]
theorem legendreAmbientFun_apply (k : ℕ) (x : ℝ) :
    legendreAmbientFun k x =
      (Set.Icc (-1 : ℝ) 1).indicator (fun t ↦ (orthonormalLegendreUnitPoly k).eval t) x := by
  rfl

/-- Every `legendreAmbientFun k` belongs to `L²(ℝ)` with respect to Lebesgue `volume`. -/
theorem memLp_legendreAmbientFun (k : ℕ) :
    MemLp (legendreAmbientFun k) 2 (volume : Measure ℝ) :=
  (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr
    (isOrthonormalPolySystem_orthonormalLegendreUnitPoly_restrict.memLp k)

/-- Ambient `Lp ℝ 2 volume` representative of the `k`-th indicator-extended Legendre polynomial. -/
def legendreAmbientLp (k : ℕ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_legendreAmbientFun k).toLp (legendreAmbientFun k)

/-- Definitional unfolding of `Papers.«arxiv-2512.13073».legendreAmbientLp`. -/
theorem legendreAmbientLp_def (k : ℕ) :
    legendreAmbientLp k = (memLp_legendreAmbientFun k).toLp (legendreAmbientFun k) := by
  rfl

/-- Almost-everywhere evaluation of `legendreAmbientLp k` against Lebesgue `volume`. -/
theorem coeFn_legendreAmbientLp (k : ℕ) :
    ⇑(legendreAmbientLp k) =ᵐ[volume] legendreAmbientFun k :=
  (memLp_legendreAmbientFun k).coeFn_toLp

/-- `(legendreAmbientLp k)_{k ∈ ℕ}` is an orthonormal sequence in `Lp ℝ 2 (volume : Measure ℝ)`. -/
theorem orthonormal_legendreAmbientLp : Orthonormal ℝ legendreAmbientLp := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [L2.inner_def]
  have hcongr : ∫ x, inner ℝ (legendreAmbientLp m x) (legendreAmbientLp n x) =
      ∫ x, (Set.Icc (-1 : ℝ) 1).indicator
        (fun x ↦ (orthonormalLegendreUnitPoly m).eval x *
          (orthonormalLegendreUnitPoly n).eval x) x := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_legendreAmbientLp m, coeFn_legendreAmbientLp n] with x hm hn
    rw [hm, hn, RCLike.inner_apply, RCLike.conj_to_real, legendreAmbientFun_apply,
      legendreAmbientFun_apply]
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hx, mul_comm]
  rw [hcongr, integral_indicator measurableSet_Icc, ← polyInner_def]
  exact isOrthonormalPolySystem_orthonormalLegendreUnitPoly_restrict.polyInner_eq m n

/-- **Repaired ambient affine transport of Legendre polynomials**: for any `g : PosAffineGroup` and
`k : ℕ`, `twinTransportOp volume g (legendreAmbientLp k)` is represented almost everywhere by
$x \mapsto \sqrt{g.\mathrm{scale}^{-1}}\,\mathrm{legendreAmbientFun}\ k((x - g.\mathrm{shift}) /
g.\mathrm{scale})$. -/
theorem coeFn_twinTransportOp_legendreAmbientLp (g : PosAffineGroup) (k : ℕ) :
    ⇑(twinTransportOp (volume : Measure ℝ) g (legendreAmbientLp k)) =ᵐ[volume]
      fun x ↦ Real.sqrt g.scale⁻¹ * legendreAmbientFun k ((x - g.shift) / g.scale) := by
  have hpull : (fun x : ℝ ↦ legendreAmbientLp k (g⁻¹ • x)) =ᵐ[volume]
      fun x ↦ legendreAmbientFun k (g⁻¹ • x) :=
    (coeFn_legendreAmbientLp k).comp_tendsto (IsSMulQuasiInvariant.tendsto_smul_ae g⁻¹)
  filter_upwards [coeFn_twinTransportOp (volume : Measure ℝ) g (legendreAmbientLp k),
    pushforwardJacobian_posAffineGroup_volume g, hpull] with x hU hjac hk
  rw [hU, hjac, hk, PosAffineGroup.inv_smul_eq_sub_div]

private theorem sub_div_mem_unitIcc_iff (g : PosAffineGroup) (x : ℝ) :
    (x - g.shift) / g.scale ∈ Set.Icc (-1 : ℝ) 1 ↔
      x ∈ Set.Icc (g.shift - g.scale) (g.shift + g.scale) := by
  rw [Set.mem_Icc, Set.mem_Icc, le_div_iff₀ g.scale_pos, div_le_iff₀ g.scale_pos]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The transported ambient Legendre function $x \mapsto a^{-1/2} P_k((x - b) / a)$ is supported
inside the affine image interval $[b - a, b + a]$. -/
theorem support_transported_legendreAmbientFun_subset (g : PosAffineGroup) (k : ℕ) :
    Function.support (fun x ↦ Real.sqrt g.scale⁻¹ * legendreAmbientFun k ((x - g.shift) / g.scale))
      ⊆ Set.Icc (g.shift - g.scale) (g.shift + g.scale) := by
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hnot
  have hnot0 : (x - g.shift) / g.scale ∉ Set.Icc (-1 : ℝ) 1 :=
    fun hm ↦ hnot ((sub_div_mem_unitIcc_iff g x).mp hm)
  exact hx (by simp [legendreAmbientFun_apply, hnot0])

/-- Explicit shifted-interval indicator representation of `twinTransportOp volume g
(legendreAmbientLp k)` on $[g.\mathrm{shift} - g.\mathrm{scale}, g.\mathrm{shift} +
g.\mathrm{scale}]$. -/
theorem coeFn_twinTransportOp_legendreAmbientLp_indicator (g : PosAffineGroup) (k : ℕ) :
    ⇑(twinTransportOp (volume : Measure ℝ) g (legendreAmbientLp k)) =ᵐ[volume]
      (Set.Icc (g.shift - g.scale) (g.shift + g.scale)).indicator
        (fun x ↦ Real.sqrt g.scale⁻¹ *
          (orthonormalLegendreUnitPoly k).eval ((x - g.shift) / g.scale)) := by
  filter_upwards [coeFn_twinTransportOp_legendreAmbientLp g k] with x hx
  rw [hx, legendreAmbientFun_apply]
  by_cases hm : x ∈ Set.Icc (g.shift - g.scale) (g.shift + g.scale)
  · have hm0 : (x - g.shift) / g.scale ∈ Set.Icc (-1 : ℝ) 1 :=
      (sub_div_mem_unitIcc_iff g x).mpr hm
    simp [hm, hm0]
  · have hm0 : (x - g.shift) / g.scale ∉ Set.Icc (-1 : ℝ) 1 :=
      fun h0 ↦ hm ((sub_div_mem_unitIcc_iff g x).mp h0)
    simp [hm, hm0]

/-- For every `g : PosAffineGroup`, the transported ambient Legendre family is orthonormal in
`Lp ℝ 2 (volume : Measure ℝ)`. -/
theorem orthonormal_twinTransportOp_legendreAmbientLp (g : PosAffineGroup) :
    Orthonormal ℝ (fun k ↦ twinTransportOp (volume : Measure ℝ) g (legendreAmbientLp k)) :=
  (twinTransportOp (volume : Measure ℝ) g).toLinearIsometry.orthonormal_comp_iff.mpr
    orthonormal_legendreAmbientLp

private theorem orthonormal_outerLp_legendreAmbientLp :
    Orthonormal ℝ (fun k : ℕ ↦ outerLp (legendreAmbientLp k) (legendreAmbientLp k)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_outerLp, orthonormal_iff_ite.mp orthonormal_legendreAmbientLp i j]
  split_ifs <;> ring

/-- Ambient Legendre Mercer kernel $\sum_{k \ge 0} \lambda_k (P_k \otimes P_k)$ in
`Lp ℝ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ))`. -/
def legendreAmbientKernelLp (lam : ℕ → ℝ) :
    Lp ℝ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
  ∑' k, lam k • outerLp (legendreAmbientLp k) (legendreAmbientLp k)

/-- Definitional unfolding of `Papers.«arxiv-2512.13073».legendreAmbientKernelLp`. -/
theorem legendreAmbientKernelLp_def (lam : ℕ → ℝ) :
    legendreAmbientKernelLp lam =
      ∑' k, lam k • outerLp (legendreAmbientLp k) (legendreAmbientLp k) := by
  rfl

private theorem hasSum_legendreAmbientKernelLp {lam : ℕ → ℝ}
    (hlam : Summable (fun k ↦ (lam k) ^ 2)) :
    HasSum (fun k ↦ lam k • outerLp (legendreAmbientLp k) (legendreAmbientLp k))
      (legendreAmbientKernelLp lam) := by
  have hmem : Memℓp lam 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa [Real.norm_eq_abs, sq_abs] using hlam
  let w : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨lam, hmem⟩
  have hortho := orthonormal_outerLp_legendreAmbientLp.orthogonalFamily
  have hsum : HasSum
      (fun k ↦ lam k • outerLp (legendreAmbientLp k) (legendreAmbientLp k))
      (hortho.linearIsometry w) := by
    simpa [w] using hortho.hasSum_linearIsometry w
  rwa [legendreAmbientKernelLp_def, hsum.tsum_eq]

/-- Curried two-variable representative of `legendreAmbientKernelLp lam` on `ℝ × ℝ`. -/
def legendreAmbientBaseKernel (lam : ℕ → ℝ) (x y : ℝ) : ℝ :=
  Function.curry (⇑(legendreAmbientKernelLp lam)) x y

/-- Definitional unfolding of `Papers.«arxiv-2512.13073».legendreAmbientBaseKernel`. -/
theorem legendreAmbientBaseKernel_def (lam : ℕ → ℝ) :
    legendreAmbientBaseKernel lam = Function.curry (⇑(legendreAmbientKernelLp lam)) := by
  rfl

@[simp, grind =]
theorem legendreAmbientBaseKernel_apply (lam : ℕ → ℝ) (x y : ℝ) :
    legendreAmbientBaseKernel lam x y = legendreAmbientKernelLp lam (x, y) := by
  rfl

/-- `Function.uncurry (legendreAmbientBaseKernel lam)` belongs to
`L²((volume : Measure ℝ).prod (volume : Measure ℝ))`. -/
theorem memLp_legendreAmbientBaseKernel (lam : ℕ → ℝ) :
    MemLp (Function.uncurry (legendreAmbientBaseKernel lam)) 2
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
  Lp.memLp (legendreAmbientKernelLp lam)

@[simp]
theorem toLp_legendreAmbientBaseKernel (lam : ℕ → ℝ) :
    (memLp_legendreAmbientBaseKernel lam).toLp
      (Function.uncurry (legendreAmbientBaseKernel lam)) = legendreAmbientKernelLp lam :=
  Lp.toLp_coeFn (legendreAmbientKernelLp lam) (memLp_legendreAmbientBaseKernel lam)

private theorem hsIntegralOp_legendreAmbientBaseKernel_apply {lam : ℕ → ℝ}
    (hlam : Summable (fun k ↦ (lam k) ^ 2)) (k : ℕ) :
    hsIntegralOp (legendreAmbientBaseKernel lam) (memLp_legendreAmbientBaseKernel lam)
        (legendreAmbientLp k) =
      lam k • legendreAmbientLp k := by
  apply ext_inner_left ℝ
  intro v
  rw [inner_hsIntegralOp_eq_inner_outerLp, toLp_legendreAmbientBaseKernel, real_inner_comm]
  have hsum := ((hasSum_legendreAmbientKernelLp hlam).mapL
    (innerSL ℝ (outerLp v (legendreAmbientLp k))))
  refine hsum.unique ?_
  convert hasSum_ite_eq k ⟪v, lam k • legendreAmbientLp k⟫_ℝ using 1
  ext j
  rw [innerSL_apply_apply, real_inner_smul_right,
    real_inner_comm (outerLp (legendreAmbientLp j) (legendreAmbientLp j)), inner_outerLp,
    orthonormal_iff_ite.mp orthonormal_legendreAmbientLp j k]
  split_ifs with hjk
  · subst hjk
    rw [mul_one, real_inner_smul_right, real_inner_comm]
  · ring

/-- **Repaired Ambient Legendre Spectral Equivariance**: for any `g : PosAffineGroup` and
square-summable eigenvalue sequence `lam : ℕ → ℝ`, the affine-transported Legendre sequence
`(twinTransportOp volume g (legendreAmbientLp k))_{k ∈ ℕ}` is orthonormal in `L²(ℝ)`, diagonalizes
`twinIntegralOp volume g (legendreAmbientBaseKernel lam) _` with eigenvalues `lam k`, preserves the
operator spectrum, and expands the transported Legendre kernel in `L²(ℝ × ℝ)`. -/
theorem spectral_equivariance_legendre_ambient (g : PosAffineGroup) {lam : ℕ → ℝ}
    (hlam : Summable (fun k ↦ (lam k) ^ 2)) :
    Orthonormal ℝ (fun k ↦ twinTransportOp (volume : Measure ℝ) g (legendreAmbientLp k)) ∧
    ((∀ k : ℕ,
        twinIntegralOp (volume : Measure ℝ) g (legendreAmbientBaseKernel lam)
          (memLp_legendreAmbientBaseKernel lam)
          (twinTransportOp (volume : Measure ℝ) g (legendreAmbientLp k)) =
          lam k • twinTransportOp (volume : Measure ℝ) g (legendreAmbientLp k)) ∧
      spectrum ℝ (twinIntegralOp (volume : Measure ℝ) g (legendreAmbientBaseKernel lam)
          (memLp_legendreAmbientBaseKernel lam)) =
        spectrum ℝ (hsIntegralOp (legendreAmbientBaseKernel lam)
          (memLp_legendreAmbientBaseKernel lam))) ∧
    HasSum (fun k ↦ lam k •
        outerLp (twinTransportOp (volume : Measure ℝ) g (legendreAmbientLp k))
          (twinTransportOp (volume : Measure ℝ) g (legendreAmbientLp k)))
      ((MeasureTheory.memLp_two_transportedKernel (volume : Measure ℝ) g
          (memLp_legendreAmbientBaseKernel lam)).toLp
        (Function.uncurry
          (MeasureTheory.transportedKernel (volume : Measure ℝ) g
            (legendreAmbientBaseKernel lam)))) := by
  refine ⟨orthonormal_twinTransportOp_legendreAmbientLp g, ⟨fun k ↦ ?_,
    spectrum_twinIntegralOp_eq (volume : Measure ℝ) g (legendreAmbientBaseKernel lam)
      (memLp_legendreAmbientBaseKernel lam)⟩, ?_⟩
  · rw [twinIntegralOp_apply_eq, LinearIsometryEquiv.symm_apply_apply,
      hsIntegralOp_legendreAmbientBaseKernel_apply hlam k, map_smul]
  · rw [MeasureTheory.toLp_transportedKernel (𝕜 := ℝ) (volume : Measure ℝ) g
      (memLp_legendreAmbientBaseKernel lam), toLp_legendreAmbientBaseKernel]
    let U := (MeasureTheory.koopmanUnitary ℝ ((volume : Measure ℝ).prod (volume : Measure ℝ))
      g).toLinearIsometry.toContinuousLinearMap
    refine ((hasSum_legendreAmbientKernelLp hlam).mapL U).congr_fun fun k ↦ ?_
    symm
    change MeasureTheory.koopmanUnitary ℝ ((volume : Measure ℝ).prod (volume : Measure ℝ)) g
      (lam k • outerLp (legendreAmbientLp k) (legendreAmbientLp k)) = _
    rw [map_smul, koopmanUnitary_prod_outerLp]

/-- Exact measure identity `Polynomial.jacobiMeasure 0 0 = volume.restrict (Set.Ioc (-1) 1)`. -/
theorem jacobiMeasure_zero_zero_eq_restrict_Ioc :
    Polynomial.jacobiMeasure 0 0 = (volume : Measure ℝ).restrict (Set.Ioc (-1 : ℝ) 1) := by
  rw [Polynomial.jacobiMeasure_def]
  have hw : (fun x : ℝ ↦ ENNReal.ofReal (Polynomial.jacobiWeight 0 0 x)) = 1 := funext fun x ↦ by
    rw [Polynomial.jacobiWeight_def, Real.rpow_zero, Real.rpow_zero, mul_one, ENNReal.ofReal_one]
    rfl
  rw [hw, withDensity_one]

private theorem smul_mem_shiftedIoc_iff (g : PosAffineGroup) (x : ℝ) :
    g • x ∈ Set.Ioc (g.shift - g.scale) (g.shift + g.scale) ↔ x ∈ Set.Ioc (-1 : ℝ) 1 := by
  rw [PosAffineGroup.smul_apply, Set.mem_Ioc, Set.mem_Ioc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨lt_of_mul_lt_mul_left (a := g.scale) (by linarith) g.scale_pos.le,
      le_of_mul_le_mul_left (a := g.scale) (by linarith) g.scale_pos⟩
  · rintro ⟨h1, h2⟩
    have hmul1 : -g.scale < g.scale * x := by
      have := mul_lt_mul_of_pos_left h1 g.scale_pos; linarith
    have hmul2 : g.scale * x ≤ g.scale := by
      have := mul_le_mul_of_nonneg_left h2 g.scale_pos.le; linarith
    exact ⟨by linarith, by linarith⟩

private theorem map_smul_restrict_unitIoc (g : PosAffineGroup) :
    Measure.map (g • ·) ((volume : Measure ℝ).restrict (Set.Ioc (-1 : ℝ) 1)) =
      ENNReal.ofReal g.scale⁻¹ •
        (volume : Measure ℝ).restrict (Set.Ioc (g.shift - g.scale) (g.shift + g.scale)) := by
  ext s hs
  rw [Measure.map_apply (measurable_const_smul g) hs,
    Measure.restrict_apply (hs.preimage (measurable_const_smul g)), smul_apply,
    Measure.restrict_apply hs, smul_eq_mul]
  have hset : (g • ·) ⁻¹' s ∩ Set.Ioc (-1 : ℝ) 1 =
      (g • ·) ⁻¹' (s ∩ Set.Ioc (g.shift - g.scale) (g.shift + g.scale)) := by
    ext x
    rw [Set.mem_inter_iff, Set.mem_preimage, Set.mem_preimage, Set.mem_inter_iff,
      smul_mem_shiftedIoc_iff]
  rw [hset, ← Measure.map_apply (measurable_const_smul g) (hs.inter measurableSet_Ioc),
    map_smul_posAffineGroup_volume g, smul_apply, smul_eq_mul]

private theorem measurePreserving_posAffine_unitIoc (g : PosAffineGroup) :
    MeasurePreserving (g • ·) ((volume : Measure ℝ).restrict (Set.Ioc (-1 : ℝ) 1))
      (ENNReal.ofReal g.scale⁻¹ •
        (volume : Measure ℝ).restrict (Set.Ioc (g.shift - g.scale) (g.shift + g.scale))) :=
  ⟨measurable_const_smul g, map_smul_restrict_unitIoc g⟩

private theorem measurePreserving_posAffine_inv_shiftedIoc (g : PosAffineGroup) :
    MeasurePreserving (g⁻¹ • ·)
      (ENNReal.ofReal g.scale⁻¹ •
        (volume : Measure ℝ).restrict (Set.Ioc (g.shift - g.scale) (g.shift + g.scale)))
      ((volume : Measure ℝ).restrict (Set.Ioc (-1 : ℝ) 1)) := by
  refine ⟨measurable_const_smul g⁻¹, ?_⟩
  rw [← map_smul_restrict_unitIoc g,
    Measure.map_map (measurable_const_smul g⁻¹) (measurable_const_smul g),
    show ((g⁻¹ • ·) ∘ (g • · : ℝ → ℝ)) = id from funext (inv_smul_smul g), Measure.map_id]

/-- **Interval Hilbert-space unitary equivalence**: for any `g : PosAffineGroup`, scaling and
translating $f \mapsto (x \mapsto a^{-1/2} f((x - b) / a))$ defines a linear isometric equivalence
between `L²(volume.restrict (-1, 1])` and `L²(volume.restrict (b - a, b + a])`. -/
def affineLegendreEquiv (g : PosAffineGroup) :
    Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioc (-1 : ℝ) 1)) ≃ₗᵢ[ℝ]
      Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioc (g.shift - g.scale) (g.shift + g.scale))) :=
  let νg := (volume : Measure ℝ).restrict (Set.Ioc (g.shift - g.scale) (g.shift + g.scale))
  (Lp.compMeasurePreservingₗᵢEquiv ℝ
      (measurePreserving_posAffine_inv_shiftedIoc g)
      (measurePreserving_posAffine_unitIoc g)
      (.of_forall fun x ↦ inv_smul_smul g x)).trans <|
    (TauCeti.castLpₗᵢ (𝕜 := ℝ) (withDensity_const (μ := νg) (ENNReal.ofReal g.scale⁻¹)).symm).trans
      (TauCeti.weightL2Isometry ℝ νg (fun _ ↦ g.scale⁻¹)
        (.of_forall fun _ ↦ inv_pos.mpr g.scale_pos) aemeasurable_const)

/-- Almost-everywhere evaluation formula
`(affineLegendreEquiv g f)(x) = √(g.scale⁻¹) * f ((x - g.shift) / g.scale)` on
`(g.shift - g.scale, g.shift + g.scale]`. -/
theorem coeFn_affineLegendreEquiv (g : PosAffineGroup)
    (f : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioc (-1 : ℝ) 1))) :
    ⇑(affineLegendreEquiv g f) =ᵐ[(volume : Measure ℝ).restrict
        (Set.Ioc (g.shift - g.scale) (g.shift + g.scale))]
      fun x ↦ Real.sqrt g.scale⁻¹ * f ((x - g.shift) / g.scale) := by
  let νg := (volume : Measure ℝ).restrict (Set.Ioc (g.shift - g.scale) (g.shift + g.scale))
  have hc_ne : ENNReal.ofReal g.scale⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr g.scale_pos)).ne'
  let f₀ := Lp.compMeasurePreservingₗᵢEquiv ℝ
    (measurePreserving_posAffine_inv_shiftedIoc g)
    (measurePreserving_posAffine_unitIoc g)
    (.of_forall fun x ↦ inv_smul_smul g x) f
  let f₁ := TauCeti.castLpₗᵢ (𝕜 := ℝ)
    (withDensity_const (μ := νg) (ENNReal.ofReal g.scale⁻¹)).symm f₀
  have hpull : ∀ᵐ x ∂νg, (f₀ : ℝ → ℝ) x = (⇑f ∘ (g⁻¹ • ·)) x :=
    (Measure.ae_ennreal_smul_measure_iff hc_ne).mp
      (Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ
        (measurePreserving_posAffine_inv_shiftedIoc g)
        (measurePreserving_posAffine_unitIoc g)
        (.of_forall fun x ↦ inv_smul_smul g x) f)
  filter_upwards [TauCeti.coeFn_weightL2Isometry ℝ νg (fun _ ↦ g.scale⁻¹)
      (.of_forall fun _ ↦ inv_pos.mpr g.scale_pos) aemeasurable_const f₁,
    hpull] with x hw hcomp
  change (TauCeti.weightL2Isometry ℝ νg (fun _ ↦ g.scale⁻¹)
    (.of_forall fun _ ↦ inv_pos.mpr g.scale_pos) aemeasurable_const f₁ : ℝ → ℝ) x = _
  rw [hw, smul_eq_mul]
  dsimp only [f₁]
  rw [TauCeti.coeFn_castLpₗᵢ, hcomp, Function.comp_apply, PosAffineGroup.inv_smul_eq_sub_div]

/-- Inverse almost-everywhere evaluation formula
`((affineLegendreEquiv g).symm h)(x) = √g.scale * h (g.scale * x + g.shift)` on `(-1, 1]`. -/
theorem coeFn_affineLegendreEquiv_symm (g : PosAffineGroup)
    (h : Lp ℝ 2 ((volume : Measure ℝ).restrict
      (Set.Ioc (g.shift - g.scale) (g.shift + g.scale)))) :
    ⇑((affineLegendreEquiv g).symm h) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioc (-1 : ℝ) 1)]
      fun x ↦ Real.sqrt g.scale * h (g.scale * x + g.shift) := by
  let f := (affineLegendreEquiv g).symm h
  have hfwd : ⇑h =ᵐ[(volume : Measure ℝ).restrict
      (Set.Ioc (g.shift - g.scale) (g.shift + g.scale))]
      fun y ↦ Real.sqrt g.scale⁻¹ * f ((y - g.shift) / g.scale) := by
    simpa only [f, LinearIsometryEquiv.apply_symm_apply] using coeFn_affineLegendreEquiv g f
  have hc_ne : ENNReal.ofReal g.scale⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr g.scale_pos)).ne'
  have hsmul : ⇑h =ᵐ[ENNReal.ofReal g.scale⁻¹ •
      (volume : Measure ℝ).restrict (Set.Ioc (g.shift - g.scale) (g.shift + g.scale))]
      fun y ↦ Real.sqrt g.scale⁻¹ * f ((y - g.shift) / g.scale) :=
    (Measure.ae_ennreal_smul_measure_iff hc_ne).mpr hfwd
  filter_upwards [(measurePreserving_posAffine_unitIoc g).quasiMeasurePreserving.ae_eq_comp
    hsmul] with x hx
  dsimp only [Function.comp_def] at hx
  rw [← PosAffineGroup.inv_smul_eq_sub_div, inv_smul_smul, PosAffineGroup.smul_apply] at hx
  rw [hx, ← mul_assoc, ← Real.sqrt_mul g.scale_pos.le, mul_inv_cancel₀ g.scale_pos.ne',
    Real.sqrt_one, one_mul]

/-- Complete orthonormal `HilbertBasis` on `L²(volume.restrict (b - a, b + a])` obtained by
transporting `Polynomial.jacobiHilbertBasis ℝ` (`α = β = 0`) across `affineLegendreEquiv g`. -/
def affineLegendreHilbertBasis (g : PosAffineGroup) :
    HilbertBasis ℕ ℝ
      (Lp ℝ 2 ((volume : Measure ℝ).restrict
        (Set.Ioc (g.shift - g.scale) (g.shift + g.scale)))) :=
  HilbertBasis.ofRepr <|
    (affineLegendreEquiv g).symm.trans <|
      (TauCeti.castLpₗᵢ (𝕜 := ℝ) jacobiMeasure_zero_zero_eq_restrict_Ioc).symm.trans
        (Polynomial.jacobiHilbertBasis ℝ (by norm_num : (-1 : ℝ) < 0)
          (by norm_num : (-1 : ℝ) < 0)).repr

/-- Definitional unfolding of `Papers.«arxiv-2512.13073».affineLegendreHilbertBasis`. -/
theorem affineLegendreHilbertBasis_def (g : PosAffineGroup) :
    affineLegendreHilbertBasis g =
      HilbertBasis.ofRepr
        ((affineLegendreEquiv g).symm.trans
          ((TauCeti.castLpₗᵢ (𝕜 := ℝ) jacobiMeasure_zero_zero_eq_restrict_Ioc).symm.trans
            (Polynomial.jacobiHilbertBasis ℝ (by norm_num : (-1 : ℝ) < 0)
              (by norm_num : (-1 : ℝ) < 0)).repr)) := by
  rfl

@[simp, grind =]
theorem affineLegendreHilbertBasis_apply (g : PosAffineGroup) (k : ℕ) :
    affineLegendreHilbertBasis g k =
      affineLegendreEquiv g
        (TauCeti.castLpₗᵢ (𝕜 := ℝ) jacobiMeasure_zero_zero_eq_restrict_Ioc
          (Polynomial.jacobiHilbertBasis ℝ (by norm_num : (-1 : ℝ) < 0)
            (by norm_num : (-1 : ℝ) < 0) k)) := by
  rw [← (affineLegendreHilbertBasis g).repr_symm_single k,
    ← (Polynomial.jacobiHilbertBasis ℝ (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (-1 : ℝ) < 0)).repr_symm_single k]
  rfl

/-- Almost-everywhere evaluation of `affineLegendreHilbertBasis g k` on `(b - a, b + a]`:
$P_k^{(g)}(x) = a^{-1/2} P_k((x - b) / a)$. -/
theorem coeFn_affineLegendreHilbertBasis (g : PosAffineGroup) (k : ℕ) :
    ⇑(affineLegendreHilbertBasis g k) =ᵐ[(volume : Measure ℝ).restrict
        (Set.Ioc (g.shift - g.scale) (g.shift + g.scale))]
      fun x ↦ Real.sqrt g.scale⁻¹ *
        (orthonormalLegendreUnitPoly k).eval ((x - g.shift) / g.scale) := by
  rw [affineLegendreHilbertBasis_apply]
  let b₀ := TauCeti.castLpₗᵢ (𝕜 := ℝ) jacobiMeasure_zero_zero_eq_restrict_Ioc
    (Polynomial.jacobiHilbertBasis ℝ (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (-1 : ℝ) < 0) k)
  have hb₀ : ⇑b₀ =ᵐ[(volume : Measure ℝ).restrict (Set.Ioc (-1 : ℝ) 1)]
      fun t ↦ (orthonormalLegendreUnitPoly k).eval t := by
    have hjac := Polynomial.coeFn_jacobiHilbertBasis ℝ (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (-1 : ℝ) < 0) k
    filter_upwards [hjac.filter_mono (jacobiMeasure_zero_zero_eq_restrict_Ioc ▸ le_rfl)] with t ht
    rw [TauCeti.coeFn_castLpₗᵢ, ht, Algebra.algebraMap_self, RingHom.id_apply,
      eval_orthonormalLegendreUnitPoly]
  have hpull : (fun x : ℝ ↦ b₀ ((x - g.shift) / g.scale)) =ᵐ[(volume : Measure ℝ).restrict
        (Set.Ioc (g.shift - g.scale) (g.shift + g.scale))]
      fun x ↦ (orthonormalLegendreUnitPoly k).eval ((x - g.shift) / g.scale) := by
    have hc_ne : ENNReal.ofReal g.scale⁻¹ ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr g.scale_pos)).ne'
    have hqmp := (Measure.ae_ennreal_smul_measure_iff hc_ne).mp
      ((measurePreserving_posAffine_inv_shiftedIoc g).quasiMeasurePreserving.ae_eq_comp hb₀)
    filter_upwards [hqmp] with x hx
    dsimp only [Function.comp_def] at hx
    rwa [← PosAffineGroup.inv_smul_eq_sub_div]
  filter_upwards [coeFn_affineLegendreEquiv g b₀, hpull] with x heq hp
  rw [heq, hp]

end AffineLegendre

/-! ### Section 3: Multimodal Gaussian Transport -/

section MultimodalGaussianTransport

/-- Exact Cameron–Martin Radon–Nikodym Jacobian of `gaussianReal 0 1` under
`g : RealTranslationGroup`: $J_g(x) = \exp(b x - b^2 / 2)$ almost everywhere. -/
theorem pushforwardJacobian_realTranslationGroup_gaussian (g : RealTranslationGroup) :
    MeasureTheory.pushforwardJacobian (gaussianReal 0 1) g =ᵐ[gaussianReal 0 1]
      fun x ↦ Real.exp (g.shift * x - g.shift ^ 2 / 2) := by
  filter_upwards [pushforwardJacobian_gaussianReal_ae g,
    (pushforwardJacobian_realTranslationGroup_volume g).filter_mono
      gaussianReal_zero_one_ac_volume.ae_le] with x hjac hvol
  rw [hjac, hvol, Pi.one_apply, one_mul, RealTranslationGroup.smul_apply,
    RealTranslationGroup.shift_inv]
  congr 1
  ring

/-- Symmetric bimodal Gaussian mixture density
$f(x) = \frac{1}{2} \varphi(x + 2) + \frac{1}{2} \varphi(x - 2)$ on `ℝ`, where
$\varphi = \mathrm{gaussianPDFReal}\ 0\ 1$. -/
def bimodalGaussianDensity (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * gaussianPDFReal 0 1 (x + 2) + (1 / 2 : ℝ) * gaussianPDFReal 0 1 (x - 2)

/-- Definitional unfolding of `Papers.«arxiv-2512.13073».bimodalGaussianDensity`. -/
theorem bimodalGaussianDensity_def :
    bimodalGaussianDensity =
      fun x ↦ (1 / 2 : ℝ) * gaussianPDFReal 0 1 (x + 2) +
        (1 / 2 : ℝ) * gaussianPDFReal 0 1 (x - 2) := by
  rfl

@[simp, grind =]
theorem bimodalGaussianDensity_apply (x : ℝ) :
    bimodalGaussianDensity x =
      (1 / 2 : ℝ) * gaussianPDFReal 0 1 (x + 2) +
        (1 / 2 : ℝ) * gaussianPDFReal 0 1 (x - 2) := by
  rfl

/-- `bimodalGaussianDensity` is nonnegative everywhere on `ℝ`. -/
theorem bimodalGaussianDensity_nonneg (x : ℝ) : 0 ≤ bimodalGaussianDensity x :=
  add_nonneg (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg 0 1 (x + 2)))
    (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg 0 1 (x - 2)))

private theorem integrable_gaussianPDFReal_add (c : ℝ) :
    Integrable (fun x ↦ gaussianPDFReal 0 1 (x + c)) (volume : Measure ℝ) :=
  (integrable_gaussianPDFReal 0 1).comp_add_right c

/-- `bimodalGaussianDensity` is integrable on `ℝ` with respect to Lebesgue `volume`. -/
theorem integrable_bimodalGaussianDensity :
    Integrable bimodalGaussianDensity (volume : Measure ℝ) := by
  rw [bimodalGaussianDensity_def]
  exact ((integrable_gaussianPDFReal_add 2).const_mul (1 / 2)).add
    ((integrable_gaussianPDFReal_add (-2)).const_mul (1 / 2))

/-- `bimodalGaussianDensity` integrates to `1` over `ℝ`. -/
theorem integral_bimodalGaussianDensity_eq_one :
    ∫ x, bimodalGaussianDensity x = 1 := by
  have h1 : Integrable (fun x ↦ (1 / 2 : ℝ) * gaussianPDFReal 0 1 (x + 2)) volume :=
    (integrable_gaussianPDFReal_add 2).const_mul (1 / 2)
  have h2 : Integrable (fun x ↦ (1 / 2 : ℝ) * gaussianPDFReal 0 1 (x - 2)) volume := by
    simpa only [sub_eq_add_neg] using (integrable_gaussianPDFReal_add (-2)).const_mul (1 / 2)
  rw [bimodalGaussianDensity_def, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_add_right_eq_self (gaussianPDFReal 0 1) 2,
    integral_sub_right_eq_self (gaussianPDFReal 0 1) 2,
    integral_gaussianPDFReal_eq_one 0 one_ne_zero]
  norm_num

/-- Every translated standard Gaussian density `x ↦ gaussianPDFReal 0 1 (x + c)` belongs to
`L²(ℝ)`. -/
theorem memLp_two_gaussianPDFReal_add (c : ℝ) :
    MemLp (fun x ↦ gaussianPDFReal 0 1 (x + c)) 2 (volume : Measure ℝ) := by
  have hint := integrable_gaussianPDFReal_add c
  rw [memLp_two_iff_integrable_sq hint.aestronglyMeasurable]
  refine (hint.const_mul (Real.sqrt (2 * Real.pi))⁻¹).mono'
    (hint.aestronglyMeasurable.pow 2) (.of_forall fun x ↦ ?_)
  have hnn := gaussianPDFReal_nonneg 0 1 (x + c)
  have hbd : gaussianPDFReal 0 1 (x + c) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right hbd hnn

/-- `bimodalGaussianDensity` belongs to `L²(ℝ)` with respect to Lebesgue `volume`. -/
theorem memLp_two_bimodalGaussianDensity :
    MemLp bimodalGaussianDensity 2 (volume : Measure ℝ) := by
  have hrew : bimodalGaussianDensity =
      fun x ↦ (1 / 2 : ℝ) * gaussianPDFReal 0 1 (x + 2) +
        (1 / 2 : ℝ) * gaussianPDFReal 0 1 (x + -2) :=
    funext fun x ↦ by simp [bimodalGaussianDensity_apply, sub_eq_add_neg]
  rw [hrew]
  exact ((memLp_two_gaussianPDFReal_add 2).const_mul (1 / 2)).add
    ((memLp_two_gaussianPDFReal_add (-2)).const_mul (1 / 2))

/-- Positive mode translation $g_1 : x \mapsto x + 2$ in `RealTranslationGroup`. -/
def modeShiftPos : RealTranslationGroup := ⟨2⟩

/-- Definitional unfolding of `Papers.«arxiv-2512.13073».modeShiftPos`. -/
theorem modeShiftPos_def : modeShiftPos = ⟨2⟩ := by rfl

@[simp, grind =] theorem shift_modeShiftPos : modeShiftPos.shift = 2 := by rfl

theorem smul_modeShiftPos (x : ℝ) : modeShiftPos • x = x + 2 := by rfl

/-- Negative mode translation $g_2 : x \mapsto x - 2$ in `RealTranslationGroup`. -/
def modeShiftNeg : RealTranslationGroup := ⟨-2⟩

/-- Definitional unfolding of `Papers.«arxiv-2512.13073».modeShiftNeg`. -/
theorem modeShiftNeg_def : modeShiftNeg = ⟨-2⟩ := by rfl

@[simp, grind =] theorem shift_modeShiftNeg : modeShiftNeg.shift = -2 := by rfl

theorem smul_modeShiftNeg (x : ℝ) : modeShiftNeg • x = x - 2 := by
  rw [RealTranslationGroup.smul_apply, shift_modeShiftNeg, ← sub_eq_add_neg]

@[simp]
theorem inv_modeShiftPos : modeShiftPos⁻¹ = modeShiftNeg := by
  ext
  simp

@[simp]
theorem inv_modeShiftNeg : modeShiftNeg⁻¹ = modeShiftPos := by
  ext
  simp

/-- Transporting `TauCeti.hermiteHilbertBasis ℝ` on `L²(ℝ)` along `g : RealTranslationGroup` yields
shifted Hermite functions `x ↦ hermiteFunction k (x - g.shift)` almost everywhere. -/
theorem coeFn_transportedHermiteFunBasis (g : RealTranslationGroup) (k : ℕ) :
    ⇑(transportedBasis (TauCeti.hermiteHilbertBasis ℝ) g k) =ᵐ[volume]
      fun x ↦ TauCeti.hermiteFunction k (x - g.shift) := by
  rw [transportedBasis_apply]
  have hbase : ⇑(TauCeti.hermiteHilbertBasis ℝ k) =ᵐ[volume] TauCeti.hermiteFunction k := by
    rw [TauCeti.coe_hermiteHilbertBasis]
    filter_upwards [TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℝ) k] with x hx
    simpa using hx
  have hpull : (fun x : ℝ ↦ TauCeti.hermiteHilbertBasis ℝ k (g⁻¹ • x)) =ᵐ[volume]
      fun x ↦ TauCeti.hermiteFunction k (g⁻¹ • x) :=
    hbase.comp_tendsto (IsSMulQuasiInvariant.tendsto_smul_ae g⁻¹)
  filter_upwards [coeFn_twinTransportOp (volume : Measure ℝ) g (TauCeti.hermiteHilbertBasis ℝ k),
    pushforwardJacobian_realTranslationGroup_volume g, hpull] with x hU hjac hk
  rw [hU, hjac, Pi.one_apply, Real.sqrt_one, one_mul, hk, RealTranslationGroup.smul_apply,
    RealTranslationGroup.shift_inv, ← sub_eq_add_neg]

/-- Transporting `TauCeti.gaussianHermiteHilbertBasis ℝ` on `L²(gaussianReal 0 1)` along
`g : RealTranslationGroup` yields Cameron–Martin-tilted shifted Hermite polynomials
$x \mapsto \exp(b x / 2 - b^2 / 4) H_k(x - b)$ almost everywhere. -/
theorem coeFn_transportedGaussianHermiteBasis_translation (g : RealTranslationGroup) (k : ℕ) :
    ⇑(transportedBasis (TauCeti.gaussianHermiteHilbertBasis ℝ) g k) =ᵐ[gaussianReal 0 1]
      fun x ↦ Real.exp (g.shift * x / 2 - g.shift ^ 2 / 4) *
        (orthonormalHermitePoly k).eval (x - g.shift) := by
  rw [transportedBasis_apply]
  have hpull : (fun x : ℝ ↦ TauCeti.gaussianHermiteHilbertBasis ℝ k (g⁻¹ • x)) =ᵐ[gaussianReal 0 1]
      fun x ↦ (orthonormalHermitePoly k).eval (g⁻¹ • x) :=
    (coeFn_gaussianHermiteHilbertBasis_eq_orthonormalHermitePoly k).comp_tendsto
      (IsSMulQuasiInvariant.tendsto_smul_ae g⁻¹)
  filter_upwards [coeFn_twinTransportOp (gaussianReal 0 1) g
      (TauCeti.gaussianHermiteHilbertBasis ℝ k),
    pushforwardJacobian_realTranslationGroup_gaussian g, hpull] with x hU hjac hk
  rw [hU, hjac, hk, RealTranslationGroup.smul_apply, RealTranslationGroup.shift_inv,
    ← sub_eq_add_neg]
  have hexp : Real.sqrt (Real.exp (g.shift * x - g.shift ^ 2 / 2)) =
      Real.exp (g.shift * x / 2 - g.shift ^ 2 / 4) := by
    have hsplit : g.shift * x - g.shift ^ 2 / 2 =
        (g.shift * x / 2 - g.shift ^ 2 / 4) + (g.shift * x / 2 - g.shift ^ 2 / 4) := by ring
    rw [hsplit, Real.exp_add]
    exact Real.sqrt_mul_self (Real.exp_pos _).le
  rw [hexp]

/-- Standard centered Gaussian density `gaussianPDFReal 0 1` as an element of `Lp ℝ 2 volume`. -/
def standardGaussianLp : Lp ℝ 2 (volume : Measure ℝ) :=
  (by simpa only [add_zero] using memLp_two_gaussianPDFReal_add 0 :
    MemLp (gaussianPDFReal 0 1) 2 (volume : Measure ℝ)).toLp (gaussianPDFReal 0 1)

/-- Definitional unfolding of `Papers.«arxiv-2512.13073».standardGaussianLp`. -/
theorem standardGaussianLp_def :
    standardGaussianLp =
      (by simpa only [add_zero] using memLp_two_gaussianPDFReal_add 0 :
        MemLp (gaussianPDFReal 0 1) 2 (volume : Measure ℝ)).toLp (gaussianPDFReal 0 1) := by
  rfl

/-- Left mode component `x ↦ gaussianPDFReal 0 1 (x + 2)` (centered at `-2`) in `Lp ℝ 2 volume`. -/
def bimodalModeNegLp : Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_two_gaussianPDFReal_add 2).toLp (fun x ↦ gaussianPDFReal 0 1 (x + 2))

/-- Definitional unfolding of `Papers.«arxiv-2512.13073».bimodalModeNegLp`. -/
theorem bimodalModeNegLp_def :
    bimodalModeNegLp =
      (memLp_two_gaussianPDFReal_add 2).toLp (fun x ↦ gaussianPDFReal 0 1 (x + 2)) := by
  rfl

/-- Right mode component `x ↦ gaussianPDFReal 0 1 (x - 2)` (centered at `+2`) in `Lp ℝ 2 volume`.
-/
def bimodalModePosLp : Lp ℝ 2 (volume : Measure ℝ) :=
  (by simpa only [← sub_eq_add_neg] using memLp_two_gaussianPDFReal_add (-2) :
    MemLp (fun x ↦ gaussianPDFReal 0 1 (x - 2)) 2 (volume : Measure ℝ)).toLp
      (fun x ↦ gaussianPDFReal 0 1 (x - 2))

/-- Definitional unfolding of `Papers.«arxiv-2512.13073».bimodalModePosLp`. -/
theorem bimodalModePosLp_def :
    bimodalModePosLp =
      (by simpa only [← sub_eq_add_neg] using memLp_two_gaussianPDFReal_add (-2) :
        MemLp (fun x ↦ gaussianPDFReal 0 1 (x - 2)) 2 (volume : Measure ℝ)).toLp
          (fun x ↦ gaussianPDFReal 0 1 (x - 2)) := by
  rfl

/-- Decomposition of `bimodalGaussianDensity` in `Lp ℝ 2 volume` into its two translated Gaussian
mode components. -/
theorem toLp_bimodalGaussianDensity_eq :
    memLp_two_bimodalGaussianDensity.toLp bimodalGaussianDensity =
      (1 / 2 : ℝ) • bimodalModeNegLp + (1 / 2 : ℝ) • bimodalModePosLp := by
  rw [Lp.ext_iff]
  filter_upwards [memLp_two_bimodalGaussianDensity.coeFn_toLp,
    Lp.coeFn_add ((1 / 2 : ℝ) • bimodalModeNegLp) ((1 / 2 : ℝ) • bimodalModePosLp),
    Lp.coeFn_smul (1 / 2 : ℝ) bimodalModeNegLp,
    Lp.coeFn_smul (1 / 2 : ℝ) bimodalModePosLp,
    (memLp_two_gaussianPDFReal_add 2).coeFn_toLp,
    (by simpa only [← sub_eq_add_neg] using memLp_two_gaussianPDFReal_add (-2) :
      MemLp (fun x ↦ gaussianPDFReal 0 1 (x - 2)) 2 (volume : Measure ℝ)).coeFn_toLp] with
    x hf hadd hsm1 hsm2 hm1 hm2
  rw [hf, hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    bimodalModeNegLp_def, bimodalModePosLp_def, hm1, hm2, bimodalGaussianDensity_apply]

/-- **Two-mode $L^2(\mathbb{R})$ spectral approximation**: for any two components
`f₁, f₂ : Lp ℝ 2 volume`, the equal-weight sum of mode-adapted Hermite spectral truncations centered
at `-2` (`modeShiftNeg`) and `+2` (`modeShiftPos`) converges strongly in `L²(ℝ)` to
`(1 / 2) • f₁ + (1 / 2) • f₂` as `K → ∞`. -/
theorem tendsto_twoMode_spectralTruncation_atTop (f₁ f₂ : Lp ℝ 2 (volume : Measure ℝ)) :
    Tendsto
      (fun K ↦
        (1 / 2 : ℝ) •
            spectralTruncation (transportedBasis (TauCeti.hermiteHilbertBasis ℝ) modeShiftNeg) K
              f₁ +
          (1 / 2 : ℝ) •
            spectralTruncation (transportedBasis (TauCeti.hermiteHilbertBasis ℝ) modeShiftPos) K
              f₂)
      atTop (𝓝 ((1 / 2 : ℝ) • f₁ + (1 / 2 : ℝ) • f₂)) :=
  ((tendsto_spectralTruncation_atTop
      (transportedBasis (TauCeti.hermiteHilbertBasis ℝ) modeShiftNeg) f₁).const_smul
    (1 / 2 : ℝ)).add
    ((tendsto_spectralTruncation_atTop
      (transportedBasis (TauCeti.hermiteHilbertBasis ℝ) modeShiftPos) f₂).const_smul
      (1 / 2 : ℝ))

/-- **Concrete bimodal Gaussian $L^2(\mathbb{R})$ convergence**: the two-mode transported Hermite
approximation converges in `Lp ℝ 2 volume` to `memLp_two_bimodalGaussianDensity.toLp
bimodalGaussianDensity` as `K → ∞`. -/
theorem tendsto_bimodalGaussian_spectralTruncation_atTop :
    Tendsto
      (fun K ↦
        (1 / 2 : ℝ) •
            spectralTruncation (transportedBasis (TauCeti.hermiteHilbertBasis ℝ) modeShiftNeg) K
              bimodalModeNegLp +
          (1 / 2 : ℝ) •
            spectralTruncation (transportedBasis (TauCeti.hermiteHilbertBasis ℝ) modeShiftPos) K
              bimodalModePosLp)
      atTop (𝓝 (memLp_two_bimodalGaussianDensity.toLp bimodalGaussianDensity)) := by
  rw [toLp_bimodalGaussianDensity_eq]
  exact tendsto_twoMode_spectralTruncation_atTop bimodalModeNegLp bimodalModePosLp

private theorem bimodalModeNegLp_eq_transport :
    bimodalModeNegLp = twinTransportOp (volume : Measure ℝ) modeShiftNeg standardGaussianLp := by
  rw [Lp.ext_iff]
  have hbase : ⇑standardGaussianLp =ᵐ[volume] gaussianPDFReal 0 1 := MemLp.coeFn_toLp _
  have hpull : (fun x : ℝ ↦ standardGaussianLp (modeShiftNeg⁻¹ • x)) =ᵐ[volume]
      fun x ↦ gaussianPDFReal 0 1 (modeShiftNeg⁻¹ • x) :=
    hbase.comp_tendsto (IsSMulQuasiInvariant.tendsto_smul_ae modeShiftNeg⁻¹)
  filter_upwards [(memLp_two_gaussianPDFReal_add 2).coeFn_toLp,
    coeFn_twinTransportOp (volume : Measure ℝ) modeShiftNeg standardGaussianLp,
    pushforwardJacobian_realTranslationGroup_volume modeShiftNeg, hpull] with x hL hU hjac hp
  rw [bimodalModeNegLp_def, hL, hU, hjac, Pi.one_apply, Real.sqrt_one, one_mul, hp,
    inv_modeShiftNeg, smul_modeShiftPos]

private theorem bimodalModePosLp_eq_transport :
    bimodalModePosLp = twinTransportOp (volume : Measure ℝ) modeShiftPos standardGaussianLp := by
  rw [Lp.ext_iff]
  have hbase : ⇑standardGaussianLp =ᵐ[volume] gaussianPDFReal 0 1 := MemLp.coeFn_toLp _
  have hpull : (fun x : ℝ ↦ standardGaussianLp (modeShiftPos⁻¹ • x)) =ᵐ[volume]
      fun x ↦ gaussianPDFReal 0 1 (modeShiftPos⁻¹ • x) :=
    hbase.comp_tendsto (IsSMulQuasiInvariant.tendsto_smul_ae modeShiftPos⁻¹)
  filter_upwards [(by simpa only [← sub_eq_add_neg] using memLp_two_gaussianPDFReal_add (-2) :
      MemLp (fun x ↦ gaussianPDFReal 0 1 (x - 2)) 2 (volume : Measure ℝ)).coeFn_toLp,
    coeFn_twinTransportOp (volume : Measure ℝ) modeShiftPos standardGaussianLp,
    pushforwardJacobian_realTranslationGroup_volume modeShiftPos, hpull] with x hL hU hjac hp
  rw [bimodalModePosLp_def, hL, hU, hjac, Pi.one_apply, Real.sqrt_one, one_mul, hp,
    inv_modeShiftPos, smul_modeShiftNeg]

/-- **Mode-shift-invariant approximation error bound**: at every truncation order `K : ℕ`, the
`L²(ℝ)` error of the two-mode transported Hermite expansion of `bimodalGaussianDensity` is bounded
by the single-mode base Hermite truncation error of a centered `N(0, 1)` Gaussian. -/
theorem norm_bimodalGaussian_sub_twoMode_truncation_le (K : ℕ) :
    ‖memLp_two_bimodalGaussianDensity.toLp bimodalGaussianDensity -
        ((1 / 2 : ℝ) •
            spectralTruncation (transportedBasis (TauCeti.hermiteHilbertBasis ℝ) modeShiftNeg) K
              bimodalModeNegLp +
          (1 / 2 : ℝ) •
            spectralTruncation (transportedBasis (TauCeti.hermiteHilbertBasis ℝ) modeShiftPos) K
              bimodalModePosLp)‖ ≤
      ‖standardGaussianLp -
        spectralTruncation (TauCeti.hermiteHilbertBasis ℝ) K standardGaussianLp‖ := by
  rw [toLp_bimodalGaussianDensity_eq, bimodalModeNegLp_eq_transport, bimodalModePosLp_eq_transport,
    spectralTruncation_transportedBasis_transport, spectralTruncation_transportedBasis_transport]
  let err := standardGaussianLp -
    spectralTruncation (TauCeti.hermiteHilbertBasis ℝ) K standardGaussianLp
  have hrew : ((1 / 2 : ℝ) • twinTransportOp (volume : Measure ℝ) modeShiftNeg standardGaussianLp +
        (1 / 2 : ℝ) • twinTransportOp (volume : Measure ℝ) modeShiftPos standardGaussianLp) -
      ((1 / 2 : ℝ) • twinTransportOp (volume : Measure ℝ) modeShiftNeg
          (spectralTruncation (TauCeti.hermiteHilbertBasis ℝ) K standardGaussianLp) +
        (1 / 2 : ℝ) • twinTransportOp (volume : Measure ℝ) modeShiftPos
          (spectralTruncation (TauCeti.hermiteHilbertBasis ℝ) K standardGaussianLp)) =
      (1 / 2 : ℝ) • twinTransportOp (volume : Measure ℝ) modeShiftNeg err +
        (1 / 2 : ℝ) • twinTransportOp (volume : Measure ℝ) modeShiftPos err := by
    simp only [err, map_sub, smul_sub]
    abel
  rw [hrew]
  calc ‖(1 / 2 : ℝ) • twinTransportOp (volume : Measure ℝ) modeShiftNeg err +
          (1 / 2 : ℝ) • twinTransportOp (volume : Measure ℝ) modeShiftPos err‖
      ≤ ‖(1 / 2 : ℝ) • twinTransportOp (volume : Measure ℝ) modeShiftNeg err‖ +
          ‖(1 / 2 : ℝ) • twinTransportOp (volume : Measure ℝ) modeShiftPos err‖ :=
        norm_add_le _ _
    _ = |(1 / 2 : ℝ)| * ‖err‖ + |(1 / 2 : ℝ)| * ‖err‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, LinearIsometryEquiv.norm_map,
          LinearIsometryEquiv.norm_map]
    _ = ‖err‖ := by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        ring

end MultimodalGaussianTransport

end Papers.arxiv_2512_13073

end
