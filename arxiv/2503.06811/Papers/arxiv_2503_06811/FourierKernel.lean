module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Messoud Efendiev, Vitali Vougalter, "On the
   well-posedness of a certain model with the bi-Laplacian appearing in the Mathematical
   Biology", arXiv:2503.06811, https://arxiv.org/abs/2503.06811. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.06811/README.md.
-/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.SmoothDensity

/-!
# Angular-Frequency Fourier Transform, Convolution, and Kernel Regularity

This module formalizes the one-dimensional angular-frequency Fourier transform, its
$L^1 \to L^\infty$ and Plancherel $L^2$ properties, the $L^1 \ast L^2 \to L^2$ convolution
estimate together with the Fourier multiplication rule for convolutions, and the
$W^{4,1}(\mathbb{R})$ regularity assumptions on the nonlocal interaction kernel $G$ from Efendiev
and Vougalter (`arXiv:2503.06811`, Section 1).

## Main declarations

* `Papers.«arxiv-2503.06811».paperFourier`, `Papers.«arxiv-2503.06811».paperFourierReal`:
  pointwise unitary angular-frequency Fourier transforms on $\mathbb{R}$ for complex- and
  real-valued functions, with normalization $(2\pi)^{-1/2} \int_{\mathbb{R}} e^{-ipx} \phi(x)\,dx$.
* `Papers.«arxiv-2503.06811».realToComplexLp`, `Papers.«arxiv-2503.06811».paperFourierLp`:
  canonical real-to-complex isometric embedding
  $L^2(\mathbb{R}; \mathbb{R}) \to L^2(\mathbb{R}; \mathbb{C})$ and the unitary Plancherel
  equivalence on $L^2(\mathbb{R}; \mathbb{C})$.
* `Papers.«arxiv-2503.06811».norm_paperFourier_le`,
  `Papers.«arxiv-2503.06811».norm_paperFourierReal_le`: $L^1 \to L^\infty$ supremum bounds.
* `Papers.«arxiv-2503.06811».convolution_memLp_two`,
  `Papers.«arxiv-2503.06811».norm_convolution_toLp_le`,
  `Papers.«arxiv-2503.06811».paperFourierLp_convolution_ae`: Young's $L^1 \ast L^2 \to L^2$
  convolution bound and the Fourier convolution product identity
  $\widehat{G \ast \psi}(p) = \sqrt{2\pi}\,\widehat{G}(p)\,\widehat{\psi}(p)$ almost everywhere.
* `Papers.«arxiv-2503.06811».kernelVal`, `Papers.«arxiv-2503.06811».kernelFourthDeriv`:
  canonical $L^1(\mathbb{R})$ representatives of an element $G \in W^{4,1}(\mathbb{R})$ and its
  fourth weak derivative, satisfying $\widehat{G^{(4)}}(p) = p^4 \widehat{G}(p)$.
* `Papers.«arxiv-2503.06811».KernelAssumptions`, `Papers.«arxiv-2503.06811».kernelConst`,
  `Papers.«arxiv-2503.06811».kernelConst_pos`,
  `Papers.«arxiv-2503.06811».norm_pow_four_mul_paperFourierReal_le`,
  `Papers.«arxiv-2503.06811».kernelOfContDiff`: nontriviality condition on
  $G \in W^{4,1}(\mathbb{R})$, positivity of the kernel constant $g$, the $p^4 \widehat{G}(p)$
  supremum bound, and construction from classical $C^4$ functions with integrable derivatives
  through order four.

## Source correspondence

* `main.tex` (Section 1):
  * Equation `\label{ft}`: `paperFourier`, `paperFourierReal`,
    `paperFourier_eq_inv_sqrt_two_pi_mul_integral`, `paperFourierLp`,
    `ae_eq_paperFourierLp_of_integrable`.
  * Equation `\label{fub}`: `norm_paperFourier_le`, `norm_paperFourierReal_le`.
  * Equation `\label{fub1}`: `paperFourierReal_kernelFourthDeriv`,
    `norm_pow_four_mul_paperFourierReal_le`.
  * Assumption 1.1: `KernelAssumptions`, `kernelVal`, `kernelFourthDeriv`,
    `integrable_kernelVal`, `integrable_kernelFourthDeriv`, `kernelOfContDiff`.
  * Equation `\label{g}`: `kernelConst`, `kernelConst_pos`,
    `integral_abs_kernelVal_le_kernelConst`, `integral_abs_kernelFourthDeriv_le_kernelConst`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff Convolution ENNReal FourierTransform InnerProductSpace

namespace Papers.arxiv_2503_06811

section FourierTransform

/-- The unitary angular-frequency Fourier transform on `ℝ` for complex-valued functions, defined as
`(2π)^(-1/2) ∫ x, exp (-i * p * x) * ϕ x`. -/
@[expose]
def paperFourier (ϕ : ℝ → ℂ) (p : ℝ) : ℂ :=
  MeasureTheory.bochnerFourier ϕ p

/-- Definitional unfolding of `paperFourier`. -/
theorem paperFourier_def (ϕ : ℝ → ℂ) (p : ℝ) :
    paperFourier ϕ p = MeasureTheory.bochnerFourier ϕ p :=
  rfl

/-- Evaluation formula for `paperFourier`. -/
@[simp, grind =]
theorem paperFourier_apply (ϕ : ℝ → ℂ) (p : ℝ) :
    paperFourier ϕ p = MeasureTheory.bochnerFourier ϕ p :=
  rfl

/-- The unitary angular-frequency Fourier transform on `ℝ` for real-valued functions, computed by
embedding `ℝ` into `ℂ`. -/
@[expose]
def paperFourierReal (ϕ : ℝ → ℝ) (p : ℝ) : ℂ :=
  paperFourier (fun x ↦ (ϕ x : ℂ)) p

/-- Definitional unfolding of `paperFourierReal`. -/
theorem paperFourierReal_def (ϕ : ℝ → ℝ) (p : ℝ) :
    paperFourierReal ϕ p = paperFourier (fun x ↦ (ϕ x : ℂ)) p :=
  rfl

/-- Evaluation formula for `paperFourierReal`. -/
@[simp, grind =]
theorem paperFourierReal_apply (ϕ : ℝ → ℝ) (p : ℝ) :
    paperFourierReal ϕ p = paperFourier (fun x ↦ (ϕ x : ℂ)) p :=
  rfl

private theorem two_pi_rpow_neg_half_eq_inv_sqrt :
    ((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) = (Real.sqrt (2 * Real.pi))⁻¹ := by
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [Module.finrank_self, Nat.cast_one, neg_div, Real.rpow_neg hpi.le, Real.sqrt_eq_rpow]

/-- Explicit integral representation of `paperFourier` with prefactor `(√(2π))⁻¹` and phase
`exp (-I * p * x)`. -/
theorem paperFourier_eq_inv_sqrt_two_pi_mul_integral (ϕ : ℝ → ℂ) (p : ℝ) :
    paperFourier ϕ p =
      (Real.sqrt (2 * Real.pi))⁻¹ • ∫ x : ℝ, Complex.exp (-Complex.I * p * x) * ϕ x := by
  rw [paperFourier_def, MeasureTheory.bochnerFourier_def, two_pi_rpow_neg_half_eq_inv_sqrt]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul]
  congr 2
  rw [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

/-- Explicit integral representation of `paperFourierReal` with prefactor `(√(2π))⁻¹` and phase
`exp (-I * p * x)`. -/
theorem paperFourierReal_eq_inv_sqrt_two_pi_mul_integral (ϕ : ℝ → ℝ) (p : ℝ) :
    paperFourierReal ϕ p =
      (Real.sqrt (2 * Real.pi))⁻¹ • ∫ x : ℝ, Complex.exp (-Complex.I * p * x) * (ϕ x : ℂ) :=
  paperFourier_eq_inv_sqrt_two_pi_mul_integral (fun x ↦ (ϕ x : ℂ)) p

/-- Relation between `paperFourier` and Mathlib's `𝓕` (`Real.fourierIntegral`). -/
theorem paperFourier_eq_inv_sqrt_two_pi_mul_fourier (ϕ : ℝ → ℂ) (p : ℝ) :
    paperFourier ϕ p = (Real.sqrt (2 * Real.pi))⁻¹ • 𝓕 ϕ ((2 * Real.pi)⁻¹ • p) := by
  rw [paperFourier_def, MeasureTheory.bochnerFourier_eq_smul_fourier,
    two_pi_rpow_neg_half_eq_inv_sqrt]

/-- `paperFourier` sends the zero function to zero. -/
theorem paperFourier_zero (p : ℝ) : paperFourier (0 : ℝ → ℂ) p = 0 := by
  simp

/-- `paperFourierReal` sends the zero function to zero. -/
theorem paperFourierReal_zero (p : ℝ) : paperFourierReal (0 : ℝ → ℝ) p = 0 := by
  simp

private theorem integrable_cexp_neg_I_mul (p : ℝ) {ϕ : ℝ → ℂ} (hϕ : Integrable ϕ volume) :
    Integrable (fun x : ℝ ↦ Complex.exp (-Complex.I * p * x) * ϕ x) volume := by
  have hphase : Continuous fun x : ℝ ↦ Complex.exp (-Complex.I * p * x) := by fun_prop
  refine hϕ.norm.mono' (hphase.aestronglyMeasurable.mul hϕ.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  simp [Complex.norm_exp]

/-- Additivity of `paperFourier` for integrable functions. -/
theorem paperFourier_add {ϕ₁ ϕ₂ : ℝ → ℂ} (h₁ : Integrable ϕ₁ volume) (h₂ : Integrable ϕ₂ volume)
    (p : ℝ) :
    paperFourier (ϕ₁ + ϕ₂) p = paperFourier ϕ₁ p + paperFourier ϕ₂ p := by
  rw [paperFourier_eq_inv_sqrt_two_pi_mul_integral, paperFourier_eq_inv_sqrt_two_pi_mul_integral,
    paperFourier_eq_inv_sqrt_two_pi_mul_integral, ← smul_add]
  congr 1
  rw [← integral_add (integrable_cexp_neg_I_mul p h₁) (integrable_cexp_neg_I_mul p h₂)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [mul_add]

/-- Additivity of `paperFourierReal` for integrable functions. -/
theorem paperFourierReal_add {ϕ₁ ϕ₂ : ℝ → ℝ} (h₁ : Integrable ϕ₁ volume)
    (h₂ : Integrable ϕ₂ volume) (p : ℝ) :
    paperFourierReal (ϕ₁ + ϕ₂) p = paperFourierReal ϕ₁ p + paperFourierReal ϕ₂ p := by
  have h1c : Integrable (fun x ↦ (ϕ₁ x : ℂ)) volume := Complex.ofRealCLM.integrable_comp h₁
  have h2c : Integrable (fun x ↦ (ϕ₂ x : ℂ)) volume := Complex.ofRealCLM.integrable_comp h₂
  have hsum : (fun x : ℝ ↦ ((ϕ₁ + ϕ₂) x : ℂ)) =
      (fun x ↦ (ϕ₁ x : ℂ)) + (fun x ↦ (ϕ₂ x : ℂ)) := by
    ext x
    simp
  rw [paperFourierReal_def, hsum, paperFourier_add h1c h2c, paperFourierReal_def,
    paperFourierReal_def]

/-- Scalar multiplication law for `paperFourierReal`. -/
theorem paperFourierReal_smul (c : ℝ) (ϕ : ℝ → ℝ) (p : ℝ) :
    paperFourierReal (c • ϕ) p = (c : ℂ) * paperFourierReal ϕ p := by
  rw [paperFourierReal_eq_inv_sqrt_two_pi_mul_integral,
    paperFourierReal_eq_inv_sqrt_two_pi_mul_integral, Complex.real_smul, Complex.real_smul,
    ← mul_assoc, mul_comm (c : ℂ) _, mul_assoc, ← integral_const_mul (r := (c : ℂ))]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

/-- Subtraction law for `paperFourierReal` on integrable functions. -/
theorem paperFourierReal_sub {ϕ₁ ϕ₂ : ℝ → ℝ} (h₁ : Integrable ϕ₁ volume)
    (h₂ : Integrable ϕ₂ volume) (p : ℝ) :
    paperFourierReal (ϕ₁ - ϕ₂) p = paperFourierReal ϕ₁ p - paperFourierReal ϕ₂ p := by
  have hsub : ϕ₁ - ϕ₂ = ϕ₁ + (-1 : ℝ) • ϕ₂ := by
    ext x
    simp [sub_eq_add_neg]
  rw [hsub, paperFourierReal_add h₁ (h₂.smul (-1 : ℝ)), paperFourierReal_smul]
  push_cast
  ring

/-- Embedding a real-valued `L²(ℝ)` function into `L²(ℝ; ℂ)` preserves `MemLp · 2 volume`. -/
theorem memLp_ofReal {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    MemLp (fun x ↦ (f x : ℂ)) 2 volume := by
  have heq : eLpNorm (fun x : ℝ ↦ (f x : ℂ)) 2 volume = eLpNorm f 2 volume := by
    refine eLpNorm_congr_norm_ae
      (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      hf.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    simp
  change eLpNorm (fun x : ℝ ↦ (f x : ℂ)) 2 volume < ⊤
  rw [heq]
  exact hf.eLpNorm_lt_top

private local instance instNormedSpaceRealLpComplex :
    NormedSpace ℝ (MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) where
  norm_smul_le r f := by
    rw [← algebraMap_smul ℂ r f]
    simpa using norm_smul_le (algebraMap ℝ ℂ r) f

/-- Canonical `ℝ`-linear isometric embedding of `L²(ℝ; ℝ)` into `L²(ℝ; ℂ)`. -/
def realToComplexLp :
    MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) where
  toFun f := Complex.ofRealCLM.compLp f
  map_add' f g := by
    apply Lp.ext_iff.mpr
    let cf : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) := Complex.ofRealCLM.compLp f
    let cg : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) := Complex.ofRealCLM.compLp g
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (f + g),
      Lp.coeFn_add cf cg,
      Complex.ofRealCLM.coeFn_compLp f, Complex.ofRealCLM.coeFn_compLp g,
      Lp.coeFn_add f g] with x hx1 hx2 hx3 hx4 hx5
    rw [hx1, hx2, Pi.add_apply, hx3, hx4, hx5, Pi.add_apply, map_add]
  map_smul' c f := by
    apply Lp.ext_iff.mpr
    let cf : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) := Complex.ofRealCLM.compLp f
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (c • f),
      Lp.coeFn_smul c cf,
      Complex.ofRealCLM.coeFn_compLp f, Lp.coeFn_smul c f] with x hx1 hx2 hx3 hx4
    rw [RingHom.id_apply, hx1, hx2, Pi.smul_apply, hx3, hx4, Pi.smul_apply, map_smul]
  norm_map' f := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae
      (Lp.aestronglyMeasurable (Complex.ofRealCLM.compLp f))
      (Lp.aestronglyMeasurable f) ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with x hx
    simp [hx]

/-- Almost-everywhere evaluation formula for `realToComplexLp`. -/
theorem coeFn_realToComplexLp (f : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    (⇑(realToComplexLp f) : ℝ → ℂ) =ᵐ[volume] fun x ↦ (f x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLp f

/-- `realToComplexLp` commutes with `MemLp.toLp`. -/
theorem realToComplexLp_toLp {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    realToComplexLp (hf.toLp f) = (memLp_ofReal hf).toLp (fun x ↦ (f x : ℂ)) := by
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_realToComplexLp (hf.toLp f), hf.coeFn_toLp,
    (memLp_ofReal hf).coeFn_toLp] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3]

/-- The unitary angular-frequency Plancherel equivalence on `L²(ℝ; ℂ)`. -/
@[expose]
def paperFourierLp :
    MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) :=
  MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ

/-- Definitional unfolding of `paperFourierLp`. -/
theorem paperFourierLp_def :
    paperFourierLp = MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ :=
  rfl

/-- Plancherel $L^2$ norm preservation for `paperFourierLp`. -/
theorem norm_paperFourierLp (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    ‖paperFourierLp f‖ = ‖f‖ :=
  paperFourierLp.norm_map f

/-- Parseval $L^2$ inner-product preservation for `paperFourierLp`. -/
theorem inner_paperFourierLp (f g : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪paperFourierLp f, paperFourierLp g⟫_ℂ = ⟪f, g⟫_ℂ :=
  paperFourierLp.inner_map_map f g

/-- Plancherel $L^2$ norm preservation on real-valued `L²` functions. -/
theorem norm_paperFourierLp_realToComplexLp (f : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    ‖paperFourierLp (realToComplexLp f)‖ = ‖f‖ := by
  rw [norm_paperFourierLp, realToComplexLp.norm_map]

/-- On `L¹(ℝ; ℂ) ∩ L²(ℝ; ℂ)`, `paperFourierLp` agrees almost everywhere with `paperFourier`. -/
theorem ae_eq_paperFourierLp_of_integrable {ϕ : ℝ → ℂ} (hϕ₁ : Integrable ϕ volume)
    (hϕ₂ : MemLp ϕ 2 volume) :
    (⇑(paperFourierLp (hϕ₂.toLp ϕ)) : ℝ → ℂ) =ᵐ[volume] paperFourier ϕ :=
  hϕ₁.coeFn_bochnerPlancherelEquiv_toLp hϕ₂

/-- On `L¹(ℝ; ℝ) ∩ L²(ℝ; ℝ)`, `paperFourierLp ∘ realToComplexLp` agrees almost everywhere with
`paperFourierReal`. -/
theorem ae_eq_paperFourierLp_realToComplexLp_of_integrable {ϕ : ℝ → ℝ} (hϕ₁ : Integrable ϕ volume)
    (hϕ₂ : MemLp ϕ 2 volume) :
    (⇑(paperFourierLp (realToComplexLp (hϕ₂.toLp ϕ))) : ℝ → ℂ) =ᵐ[volume] paperFourierReal ϕ := by
  rw [realToComplexLp_toLp hϕ₂]
  exact ae_eq_paperFourierLp_of_integrable (Complex.ofRealCLM.integrable_comp hϕ₁)
    (memLp_ofReal hϕ₂)

end FourierTransform

section L1ToLInftyBound

/-- $L^1 \to L^\infty$ pointwise bound for `paperFourier`:
`‖paperFourier ϕ p‖ ≤ (√(2π))⁻¹ * ∫ x, ‖ϕ x‖`. -/
theorem norm_paperFourier_le (ϕ : ℝ → ℂ) (p : ℝ) :
    ‖paperFourier ϕ p‖ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, ‖ϕ x‖ := by
  rw [paperFourier_eq_inv_sqrt_two_pi_mul_integral, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  gcongr
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [Complex.norm_exp]

/-- $L^1 \to L^\infty$ pointwise bound for `paperFourierReal`:
`‖paperFourierReal ϕ p‖ ≤ (√(2π))⁻¹ * ∫ x, |ϕ x|`. -/
theorem norm_paperFourierReal_le (ϕ : ℝ → ℝ) (p : ℝ) :
    ‖paperFourierReal ϕ p‖ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, |ϕ x| := by
  simpa only [paperFourierReal_def, Complex.norm_real, Real.norm_eq_abs] using
    norm_paperFourier_le (fun x ↦ (ϕ x : ℂ)) p

end L1ToLInftyBound

section Convolution

/-- Pointwise identity identifying `x ↦ ∫ y, G (x - y) * ψ y` with Mathlib's convolution
`G ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ψ`. -/
private theorem convolution_eq_fun (G ψ : ℝ → ℝ) :
    (fun x ↦ ∫ y : ℝ, G (x - y) * ψ y) = G ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ψ := by
  ext x
  rw [MeasureTheory.convolution_eq_swap]
  rfl

private theorem opENorm_mul_real_le_one : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by
  rw [show (1 : ℝ≥0∞) = ‖(1 : ℝ)‖ₑ by simp, eNorm_le_iff_norm_le]
  simp

/-- Young's $L^1 \ast L^2 \to L^2$ membership theorem on `ℝ`: if `G ∈ L¹(ℝ)` and `ψ ∈ L²(ℝ)`, then
`x ↦ ∫ y, G (x - y) * ψ y` belongs to `L²(ℝ)`. -/
theorem convolution_memLp_two {G ψ : ℝ → ℝ} (hG : Integrable G volume) (hψ : MemLp ψ 2 volume) :
    MemLp (fun x ↦ ∫ y : ℝ, G (x - y) * ψ y) 2 volume := by
  rw [convolution_eq_fun]
  have hyoung := MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.mul ℝ ℝ)
    hG.aestronglyMeasurable hψ.aestronglyMeasurable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hG1 : eLpNorm G 1 volume < ⊤ := (memLp_one_iff_integrable.mpr hG).eLpNorm_lt_top
  refine hyoung.trans_lt ?_
  calc ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * eLpNorm G 1 volume * eLpNorm ψ 2 volume
      ≤ 1 * eLpNorm G 1 volume * eLpNorm ψ 2 volume := by gcongr; exact opENorm_mul_real_le_one
    _ = eLpNorm G 1 volume * eLpNorm ψ 2 volume := by rw [one_mul]
    _ < ⊤ := ENNReal.mul_lt_top hG1 hψ.eLpNorm_lt_top

/-- Young's $L^1 \ast L^2 \to L^2$ norm bound on `ℝ`:
`‖G ∗ ψ‖_{L²} ≤ (∫ x, ‖G x‖) * ‖ψ‖_{L²}`. -/
theorem norm_convolution_toLp_le {G ψ : ℝ → ℝ} (hG : Integrable G volume) (hψ : MemLp ψ 2 volume) :
    ‖(convolution_memLp_two hG hψ).toLp _‖ ≤ (∫ x, ‖G x‖) * ‖hψ.toLp ψ‖ := by
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae ((convolution_memLp_two hG hψ).coeFn_toLp),
    eLpNorm_congr_ae hψ.coeFn_toLp, convolution_eq_fun]
  have hyoung := MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.mul ℝ ℝ)
    hG.aestronglyMeasurable hψ.aestronglyMeasurable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hle : eLpNorm (G ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ψ) 2 volume ≤
      eLpNorm G 1 volume * eLpNorm ψ 2 volume := by
    calc eLpNorm (G ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ψ) 2 volume
        ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * eLpNorm G 1 volume * eLpNorm ψ 2 volume := hyoung
      _ ≤ 1 * eLpNorm G 1 volume * eLpNorm ψ 2 volume := by gcongr; exact opENorm_mul_real_le_one
      _ = eLpNorm G 1 volume * eLpNorm ψ 2 volume := by rw [one_mul]
  have hG1_ne : eLpNorm G 1 volume ≠ ⊤ := (memLp_one_iff_integrable.mpr hG).eLpNorm_ne_top
  have hψ2_ne : eLpNorm ψ 2 volume ≠ ⊤ := hψ.eLpNorm_ne_top
  calc (eLpNorm (G ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ψ) 2 volume).toReal
      ≤ (eLpNorm G 1 volume * eLpNorm ψ 2 volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hG1_ne hψ2_ne) hle
    _ = (eLpNorm G 1 volume).toReal * (eLpNorm ψ 2 volume).toReal := ENNReal.toReal_mul
    _ = (∫ x, ‖G x‖) * (eLpNorm ψ 2 volume).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm hG.aestronglyMeasurable,
          integral_norm_eq_lintegral_eNorm hG.aestronglyMeasurable]

/-- For `G ∈ L¹(ℝ)` and `ϕ ∈ L²(ℝ)`, the convolution slice `y ↦ G (x - y) * ϕ y` is integrable
for almost every `x ∈ ℝ`. -/
private theorem ae_integrable_convolution_slice {G ϕ : ℝ → ℝ}
    (hG : Integrable G volume) (hϕ : MemLp ϕ 2 volume) :
    ∀ᵐ x ∂volume, Integrable (fun y : ℝ ↦ G (x - y) * ϕ y) volume := by
  have hϕ_enorm : AEMeasurable (fun y : ℝ ↦ ‖ϕ y‖ₑ) volume := hϕ.aestronglyMeasurable.eNorm
  have hsq : ∫⁻ x : ℝ, ((fun y ↦ ‖G y‖ₑ) ⋆ₗ[volume] (fun y ↦ ‖ϕ y‖ₑ)) x ^ 2 ∂volume ≤
      (∫⁻ y : ℝ, ‖G y‖ₑ ∂volume) ^ 2 * ∫⁻ x : ℝ, ‖ϕ x‖ₑ ^ 2 ∂volume :=
    MeasureTheory.lintegral_lconvolution_sq_le hG.eNorm.aemeasurable hϕ_enorm
  have hG_fin : ∫⁻ y : ℝ, ‖G y‖ₑ ∂volume ≠ ⊤ := by
    rw [← eLpNorm_one_eq_lintegral_eNorm hG.aestronglyMeasurable]
    exact (memLp_one_iff_integrable.mpr hG).eLpNorm_ne_top
  have hϕ_fin : ∫⁻ x : ℝ, ‖ϕ x‖ₑ ^ 2 ∂volume ≠ ⊤ := by
    have h2 : eLpNorm ϕ 2 volume ≠ ⊤ := hϕ.eLpNorm_ne_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hϕ.aestronglyMeasurable] at h2
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at h2
    intro htop
    rw [htop] at h2
    simp at h2
  have hlt : ∫⁻ x : ℝ, ((fun y ↦ ‖G y‖ₑ) ⋆ₗ[volume] (fun y ↦ ‖ϕ y‖ₑ)) x ^ 2 ∂volume < ⊤ :=
    hsq.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top hG_fin.lt_top) hϕ_fin.lt_top)
  have hae_fin : ∀ᵐ x ∂volume, ((fun y ↦ ‖G y‖ₑ) ⋆ₗ[volume] (fun y ↦ ‖ϕ y‖ₑ)) x < ⊤ := by
    filter_upwards [ae_lt_top'
      ((aemeasurable_lconvolution hG.eNorm.aemeasurable hϕ_enorm).pow_const 2) hlt.ne] with x hx
    by_contra hnot
    rw [not_lt, top_le_iff] at hnot
    rw [hnot] at hx
    simp at hx
  filter_upwards [hae_fin] with x hx
  have hsub_meas : AEStronglyMeasurable (fun y : ℝ ↦ G (x - y)) volume :=
    hG.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
  refine ⟨hsub_meas.mul hϕ.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : ∫⁻ y : ℝ, ‖G (x - y) * ϕ y‖ₑ ∂volume =
      ((fun y ↦ ‖G y‖ₑ) ⋆ₗ[volume] (fun y ↦ ‖ϕ y‖ₑ)) x := by
    rw [lconvolution_def,
      ← lintegral_sub_left_eq_self (fun y : ℝ ↦ ‖G (x - y) * ϕ y‖ₑ) (μ := volume) x]
    refine lintegral_congr fun y ↦ ?_
    simp [eNorm_mul, sub_eq_add_neg, add_comm]
  rw [heq]
  exact hx

/-- Pointwise Fourier convolution identity when both factors are in `L¹(ℝ; ℝ)`:
`paperFourierReal (G ∗ ψ) p = √(2π) * paperFourierReal G p * paperFourierReal ψ p`. -/
private theorem paperFourierReal_convolution_of_integrable {G ψ : ℝ → ℝ}
    (hG : Integrable G volume) (hψ : Integrable ψ volume) (p : ℝ) :
    paperFourierReal (fun x ↦ ∫ y : ℝ, G (x - y) * ψ y) p =
      (Real.sqrt (2 * Real.pi) : ℂ) * paperFourierReal G p * paperFourierReal ψ p := by
  let Gc : ℝ → ℂ := fun x ↦ (G x : ℂ)
  let ψc : ℝ → ℂ := fun x ↦ (ψ x : ℂ)
  have hGc : Integrable Gc volume := Complex.ofRealCLM.integrable_comp hG
  have hψc : Integrable ψc volume := Complex.ofRealCLM.integrable_comp hψ
  have hconv_coe : (fun x ↦ ((∫ y : ℝ, G (x - y) * ψ y : ℝ) : ℂ)) =
      Gc ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] ψc := by
    ext x
    rw [MeasureTheory.convolution_eq_swap]
    simp only [ContinuousLinearMap.mul_apply', Gc, ψc, ← Complex.ofReal_mul]
    exact (integral_ofReal (μ := volume)).symm
  rw [paperFourierReal_def, hconv_coe, paperFourier_eq_inv_sqrt_two_pi_mul_fourier,
    Real.fourier_mul_convolution_eq hGc hψc, paperFourierReal_def, paperFourierReal_def,
    paperFourier_eq_inv_sqrt_two_pi_mul_fourier, paperFourier_eq_inv_sqrt_two_pi_mul_fourier,
    Complex.real_smul, Complex.real_smul, Complex.real_smul]
  have hsqrt : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne'
  push_cast
  field_simp
  rfl

/-- Almost-everywhere Fourier convolution identity when `G ∈ L¹(ℝ)` and `ψ ∈ L¹(ℝ) ∩ L²(ℝ)`. -/
private theorem paperFourierLp_convolution_ae_of_integrable {G ψ : ℝ → ℝ}
    (hG : Integrable G volume) (hψ₁ : Integrable ψ volume) (hψ₂ : MemLp ψ 2 volume) :
    ∀ᵐ p ∂volume,
      paperFourierLp (realToComplexLp ((convolution_memLp_two hG hψ₂).toLp _)) p =
        (Real.sqrt (2 * Real.pi) : ℂ) * paperFourierReal G p *
          paperFourierLp (realToComplexLp (hψ₂.toLp ψ)) p := by
  have hconv₁ : Integrable (fun x ↦ ∫ y : ℝ, G (x - y) * ψ y) volume := by
    rw [convolution_eq_fun]
    exact hG.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hψ₁
  filter_upwards [ae_eq_paperFourierLp_realToComplexLp_of_integrable hconv₁
      (convolution_memLp_two hG hψ₂),
    ae_eq_paperFourierLp_realToComplexLp_of_integrable hψ₁ hψ₂] with p hp1 hp2
  rw [hp1, hp2, paperFourierReal_convolution_of_integrable hG hψ₁ p]

/-- **Fourier multiplication rule for 1D convolutions in `L¹ * L² → L²`**: for `G ∈ L¹(ℝ)` and
`ψ ∈ L²(ℝ)`, the unitary angular-frequency Plancherel transform of `G ∗ ψ` equals
`√(2π) * paperFourierReal G p * paperFourierLp ψ p` almost everywhere. -/
theorem paperFourierLp_convolution_ae {G ψ : ℝ → ℝ}
    (hG : Integrable G volume) (hψ : MemLp ψ 2 volume) :
    ∀ᵐ p ∂volume,
      paperFourierLp (realToComplexLp ((convolution_memLp_two hG hψ).toLp _)) p =
        (Real.sqrt (2 * Real.pi) : ℂ) * paperFourierReal G p *
          paperFourierLp (realToComplexLp (hψ.toLp ψ)) p := by
  let ψn : ℕ → ℝ → ℝ := fun n ↦ (Metric.ball (0 : ℝ) ((n : ℝ) + 1)).indicator ψ
  have hball_meas : ∀ n : ℕ, MeasurableSet (Metric.ball (0 : ℝ) ((n : ℝ) + 1)) :=
    fun _ ↦ Metric.isOpen_ball.measurableSet
  have hψn_two : ∀ n : ℕ, MemLp (ψn n) 2 volume :=
    fun n ↦ hψ.indicator (hball_meas n).nullMeasurableSet
  have hψn_one : ∀ n : ℕ, Integrable (ψn n) volume := by
    intro n
    have hball_lt : volume (Metric.ball (0 : ℝ) ((n : ℝ) + 1)) < ⊤ :=
      (Metric.isBounded_ball (α := ℝ)).measure_lt_top
    have hfin : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℝ) ((n : ℝ) + 1))) :=
      ⟨by simpa using hball_lt⟩
    have hon : IntegrableOn ψ (Metric.ball (0 : ℝ) ((n : ℝ) + 1)) volume :=
      (hψ.restrict _).integrable (by norm_num)
    exact hon.integrable_indicator (hball_meas n)
  have hψn_tendsto :
      Tendsto (fun n ↦ (hψn_two n).toLp (ψn n)) atTop (nhds (hψ.toLp ψ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sq : ∀ n : ℕ, ‖(hψn_two n).toLp (ψn n) - hψ.toLp ψ‖ ^ 2 =
        ∫ x : ℝ, |ψn n x - ψ x| ^ 2 := by
      intro n
      have hsub_mem : MemLp (ψn n - ψ) 2 volume := (hψn_two n).sub hψ
      rw [← (hψn_two n).toLp_sub hψ, Lp.norm_def,
        eLpNorm_congr_ae hsub_mem.coeFn_toLp,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
          hsub_mem.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, Pi.sub_apply]
      have h_rpow : ((∫⁻ x : ℝ, ‖ψn n x - ψ x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ))).toReal ^ 2 =
          (∫⁻ x : ℝ, ‖ψn n x - ψ x‖ₑ ^ (2 : ℝ) ∂volume).toReal := by
        rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
        norm_num
      rw [h_rpow]
      have h_abs_norm : ∀ x : ℝ, |ψn n x - ψ x| ^ 2 = ‖((ψn n - ψ) ^ 2) x‖ := by
        intro x
        simp only [Pi.pow_apply, Pi.sub_apply, Real.norm_of_nonneg (sq_nonneg _), sq_abs]
      simp_rw [h_abs_norm]
      rw [integral_norm_eq_lintegral_eNorm (hsub_mem.aestronglyMeasurable.pow 2)]
      congr 1
      refine lintegral_congr fun x ↦ ?_
      simp only [Pi.pow_apply, Pi.sub_apply, ENNReal.rpow_two, eNorm_pow]
    have hdom : Integrable (fun x : ℝ ↦ 4 * ‖ψ x‖ ^ 2) volume := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (hψ.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top).const_mul 4
    have hlim_int : Tendsto (fun n ↦ ‖(hψn_two n).toLp (ψn n) - hψ.toLp ψ‖ ^ 2) atTop (nhds 0) := by
      simp_rw [hnorm_sq]
      let F : ℕ → ℝ → ℝ := fun n x ↦ |ψn n x - ψ x| ^ 2
      have hdom_conv := tendsto_integral_filter_of_dominated_convergence (l := atTop)
        (F := F) (f := fun _ : ℝ ↦ (0 : ℝ))
        (fun x : ℝ ↦ 4 * ‖ψ x‖ ^ 2)
        (.of_forall fun n ↦ ((hψn_two n).sub hψ).aestronglyMeasurable.norm.pow 2)
        (.of_forall fun n ↦ .of_forall fun x ↦ ?_) hdom (.of_forall fun x ↦ ?_)
      · simpa only [integral_zero] using hdom_conv
      · dsimp only [F]
        have h1 : |ψn n x - ψ x| ≤ |ψn n x| + |ψ x| := abs_sub _ _
        have h2 : |ψn n x| ≤ |ψ x| := norm_indicator_le_norm_self ψ x
        have h3 : |ψn n x - ψ x| ≤ 2 * ‖ψ x‖ := by
          rw [Real.norm_eq_abs]
          linarith
        calc ‖|ψn n x - ψ x| ^ 2‖ = |ψn n x - ψ x| ^ 2 := Real.norm_of_nonneg (sq_nonneg _)
          _ ≤ (2 * ‖ψ x‖) ^ 2 := sq_le_sq' (by linarith [abs_nonneg (ψn n x - ψ x)]) h3
          _ = 4 * ‖ψ x‖ ^ 2 := by ring
      · refine tendsto_atTop_of_eventually_const (i₀ := ⌊|x|⌋₊ + 1) fun n hn ↦ ?_
        have hx : x ∈ Metric.ball (0 : ℝ) ((n : ℝ) + 1) := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero]
          have h1 : |x| < (⌊|x|⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one |x|
          have h2 : ((⌊|x|⌋₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          push_cast at h2
          linarith
        dsimp only [F, ψn]
        rw [indicator_of_mem hx, sub_self, abs_zero]
        norm_num
    have hsqrt_lim := (Real.continuous_sqrt.tendsto 0).comp hlim_int
    rw [Real.sqrt_zero] at hsqrt_lim
    exact hsqrt_lim.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  let m : ℝ → ℂ := fun p ↦ (Real.sqrt (2 * Real.pi) : ℂ) * paperFourierReal G p
  have hm_cont : Continuous m := by
    have hGc : Integrable (fun x : ℝ ↦ (G x : ℂ)) volume := Complex.ofRealCLM.integrable_comp hG
    have hm_eq : m = fun p ↦ 𝓕 (fun x : ℝ ↦ (G x : ℂ)) ((2 * Real.pi)⁻¹ • p) := by
      ext p
      dsimp only [m]
      rw [paperFourierReal_def, paperFourier_eq_inv_sqrt_two_pi_mul_fourier, Complex.real_smul]
      have hsqrt : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne'
      push_cast
      field_simp
    rw [hm_eq]
    exact hGc.continuous_fourier.comp (continuous_const_smul _)
  have hm_bound : ∀ p : ℝ, ‖m p‖ ≤ ∫ x : ℝ, |G x| := by
    intro p
    dsimp only [m]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    calc Real.sqrt (2 * Real.pi) * ‖paperFourierReal G p‖
        ≤ Real.sqrt (2 * Real.pi) * ((Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, |G x|) := by
          gcongr
          exact norm_paperFourierReal_le G p
      _ = ∫ x : ℝ, |G x| := by
          rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
  have hm_top : MemLp m ∞ volume :=
    memLp_top_of_bound hm_cont.aestronglyMeasurable (∫ x : ℝ, |G x|) (.of_forall hm_bound)
  let mulOp : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) →L[ℂ]
      MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) :=
    (ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ 2 2 (hm_top.toLp m)
  have hmulOp_ae : ∀ w : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ),
      (⇑(mulOp w) : ℝ → ℂ) =ᵐ[volume] fun p ↦ m p * w p := by
    intro w
    change (⇑(ContinuousLinearMap.holder 2 (ContinuousLinearMap.lsmul ℂ ℂ) (hm_top.toLp m) w) :
        ℝ → ℂ) =ᵐ[volume] fun p ↦ m p * w p
    filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (r := 2) (hm_top.toLp m) w,
      hm_top.coeFn_toLp] with p hp1 hp2
    rw [hp1, ContinuousLinearMap.lsmul_apply, smul_eq_mul, hp2]
  have hconv_sub : ∀ n : ℕ,
      (convolution_memLp_two hG (hψn_two n)).toLp _ - (convolution_memLp_two hG hψ).toLp _ =
        (convolution_memLp_two hG ((hψn_two n).sub hψ)).toLp _ := by
    intro n
    apply Lp.ext_iff.mpr
    filter_upwards [Lp.coeFn_sub ((convolution_memLp_two hG (hψn_two n)).toLp _)
        ((convolution_memLp_two hG hψ).toLp _),
      (convolution_memLp_two hG (hψn_two n)).coeFn_toLp,
      (convolution_memLp_two hG hψ).coeFn_toLp,
      (convolution_memLp_two hG ((hψn_two n).sub hψ)).coeFn_toLp,
      ae_integrable_convolution_slice hG (hψn_two n),
      ae_integrable_convolution_slice hG hψ] with x hsub hcn hc hcs hint1 hint2
    rw [hsub, Pi.sub_apply, hcn, hc, hcs, ← integral_sub hint1 hint2]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp [mul_sub]
  have hconv_tendsto :
      Tendsto (fun n ↦ (convolution_memLp_two hG (hψn_two n)).toLp _)
        atTop (nhds ((convolution_memLp_two hG hψ).toLp _)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero
      (g := fun n ↦ (∫ x : ℝ, ‖G x‖) * ‖(hψn_two n).toLp (ψn n) - hψ.toLp ψ‖)
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · rw [hconv_sub n, ← (hψn_two n).toLp_sub hψ]
      exact norm_convolution_toLp_le hG ((hψn_two n).sub hψ)
    · simpa using (tendsto_const_nhds (x := ∫ x : ℝ, ‖G x‖)).mul
        (tendsto_iff_norm_sub_tendsto_zero.mp hψn_tendsto)
  have hL :
      Tendsto
        (fun n ↦ paperFourierLp (realToComplexLp ((convolution_memLp_two hG (hψn_two n)).toLp _)))
        atTop (nhds (paperFourierLp (realToComplexLp ((convolution_memLp_two hG hψ).toLp _)))) :=
    (paperFourierLp.continuous.comp realToComplexLp.continuous).continuousAt.tendsto.comp
      hconv_tendsto
  have hR :
      Tendsto (fun n ↦ mulOp (paperFourierLp (realToComplexLp ((hψn_two n).toLp (ψn n)))))
        atTop (nhds (mulOp (paperFourierLp (realToComplexLp (hψ.toLp ψ))))) :=
    (mulOp.continuous.comp (paperFourierLp.continuous.comp
      realToComplexLp.continuous)).continuousAt.tendsto.comp hψn_tendsto
  have hLR_eq : ∀ n : ℕ,
      paperFourierLp (realToComplexLp ((convolution_memLp_two hG (hψn_two n)).toLp _)) =
        mulOp (paperFourierLp (realToComplexLp ((hψn_two n).toLp (ψn n)))) := by
    intro n
    apply Lp.ext_iff.mpr
    filter_upwards [paperFourierLp_convolution_ae_of_integrable hG (hψn_one n) (hψn_two n),
      hmulOp_ae (paperFourierLp (realToComplexLp ((hψn_two n).toLp (ψn n))))] with p hp1 hp2
    rw [hp1, hp2]
  have hlim_eq :
      paperFourierLp (realToComplexLp ((convolution_memLp_two hG hψ).toLp _)) =
        mulOp (paperFourierLp (realToComplexLp (hψ.toLp ψ))) :=
    tendsto_nhds_unique (hL.congr hLR_eq) hR
  filter_upwards [Lp.ext_iff.mp hlim_eq,
    hmulOp_ae (paperFourierLp (realToComplexLp (hψ.toLp ψ)))] with p hp1 hp2
  rw [hp1, hp2]

end Convolution

section KernelRegularity

private theorem ae_restrict_top_iff_ae_volume {E : Type*} {f g : ℝ → E} :
    (f =ᵐ[(volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)] g) ↔ (f =ᵐ[volume] g) := by
  have h : (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  rw [h]

private theorem integrable_restrict_top_iff_volume {F : Type*} [NormedAddCommGroup F] {f : ℝ → F} :
    Integrable f ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) ↔
      Integrable f volume := by
  have h : (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  rw [h]

private theorem lintegral_restrict_top_eq_volume (f : ℝ → ℝ≥0∞) :
    ∫⁻ x : ℝ in ((⊤ : Opens ℝ) : Set ℝ), f x ∂volume = ∫⁻ x : ℝ, f x ∂volume := by
  have h : (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  rw [h]

/-- Evaluation of a 3-times iterated gradient on `ℝ` at `(1, 1, 1)`, yielding a continuous
linear functional `TauCeti.IteratedGradient ℝ 3 →L[ℝ] ℝ`. -/
private def evalIteratedGradient3 : TauCeti.IteratedGradient ℝ 3 →L[ℝ] ℝ :=
  ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp
    (ContinuousLinearMap.apply ℝ (ℝ →L[ℝ] ℝ) (1 : ℝ))).comp
    (ContinuousLinearMap.apply ℝ (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) (1 : ℝ))

private theorem norm_evalIteratedGradient3_apply_le (A : TauCeti.IteratedGradient ℝ 3) :
    |evalIteratedGradient3 A| ≤ ‖A‖ := by
  change ‖A 1 1 1‖ ≤ ‖A‖
  calc ‖A 1 1 1‖ ≤ ‖A 1 1‖ * ‖(1 : ℝ)‖ := (A 1 1).le_opNorm 1
    _ ≤ ‖A 1‖ * ‖(1 : ℝ)‖ * ‖(1 : ℝ)‖ := by gcongr; exact (A 1).le_opNorm 1
    _ ≤ ‖A‖ * ‖(1 : ℝ)‖ * ‖(1 : ℝ)‖ * ‖(1 : ℝ)‖ := by gcongr; exact A.le_opNorm 1
    _ = ‖A‖ := by simp

/-- Canonical `L¹(ℝ)` representative of an element `G ∈ W^{4,1}(ℝ)`. -/
@[expose]
def kernelVal (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4) : ℝ → ℝ :=
  (TauCeti.Wkp.value 4 G : ℝ → ℝ)

/-- Canonical `L¹(ℝ)` representative of the fourth weak derivative of `G ∈ W^{4,1}(ℝ)`. -/
@[expose]
def kernelFourthDeriv (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4) : ℝ → ℝ :=
  fun x ↦ (TauCeti.Wkp.iteratedGradient 3 G : ℝ → TauCeti.IteratedGradient ℝ 3) x 1 1 1

/-- The `L¹(ℝ)` representative `kernelVal G` is integrable on `ℝ`. -/
theorem integrable_kernelVal (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4) :
    Integrable (kernelVal G) volume :=
  integrable_restrict_top_iff_volume.mp
    (memLp_one_iff_integrable.mp (Lp.memLp (TauCeti.Wkp.value 4 G)))

/-- The fourth weak derivative representative `kernelFourthDeriv G` is integrable on `ℝ`. -/
theorem integrable_kernelFourthDeriv (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4) :
    Integrable (kernelFourthDeriv G) volume := by
  let g3 : MeasureTheory.Lp (TauCeti.IteratedGradient ℝ 3) 1
      ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
    TauCeti.Wkp.iteratedGradient 3 G
  have h : Integrable (g3 : ℝ → TauCeti.IteratedGradient ℝ 3) volume :=
    integrable_restrict_top_iff_volume.mp (memLp_one_iff_integrable.mp (Lp.memLp g3))
  exact evalIteratedGradient3.integrable_comp h

private theorem iteratedGradientChain_three_eval_one (f : ℝ → ℝ) (x : ℝ) :
    TauCeti.iteratedGradientChain f 3 x 1 1 1 = iteratedDeriv 4 f x := by
  have h0 : TauCeti.iteratedGradientChain f 0 = deriv f := by
    ext y
    simp [TauCeti.iteratedGradientChain_zero, gradient_eq_deriv]
  have h1 : (fun y ↦ TauCeti.iteratedGradientChain f 1 y 1) = deriv (deriv f) := by
    ext y
    rw [TauCeti.iteratedGradientChain_succ, h0]
    rfl
  have h2 : (fun y ↦ TauCeti.iteratedGradientChain f 2 y 1 1) = deriv (deriv (deriv f)) := by
    ext y
    rw [TauCeti.iteratedGradientChain_succ]
    have hclm : fderiv ℝ (TauCeti.iteratedGradientChain f 1) y 1 1 =
        fderiv ℝ (fun z ↦ TauCeti.iteratedGradientChain f 1 z 1) y 1 := by
      by_cases hd : DifferentiableAt ℝ (TauCeti.iteratedGradientChain f 1) y
      · have hcl := DFunLike.congr_fun
          (fderiv_clm_apply hd (differentiableAt_const (1 : ℝ))) 1
        rw [fderiv_const_apply, ContinuousLinearMap.comp_zero, add_apply,
          zero_apply, zero_add, ContinuousLinearMap.flip_apply] at hcl
        exact hcl.symm
      · have hnd : ¬ DifferentiableAt ℝ (fun z ↦ TauCeti.iteratedGradientChain f 1 z 1) y := by
          intro h1d
          apply hd
          have hlin : TauCeti.iteratedGradientChain f 1 =
              fun z ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight
                (TauCeti.iteratedGradientChain f 1 z 1) := by
            funext z
            apply ContinuousLinearMap.ext
            intro t
            have hzt : TauCeti.iteratedGradientChain f 1 z t =
                t • TauCeti.iteratedGradientChain f 1 z 1 := by
              simpa only [smul_eq_mul, mul_one] using
                (TauCeti.iteratedGradientChain f 1 z).map_smul t (1 : ℝ)
            rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, hzt]
          rw [hlin]
          exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ
            (ContinuousLinearMap.id ℝ ℝ)).differentiableAt.comp y h1d
        rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]
        simp
    rw [hclm, h1]
    rfl
  rw [TauCeti.iteratedGradientChain_succ]
  have hclm3 : fderiv ℝ (TauCeti.iteratedGradientChain f 2) x 1 1 1 =
      fderiv ℝ (fun z ↦ TauCeti.iteratedGradientChain f 2 z 1 1) x 1 := by
    by_cases hd : DifferentiableAt ℝ (TauCeti.iteratedGradientChain f 2) x
    · have h1' : fderiv ℝ (fun z ↦ TauCeti.iteratedGradientChain f 2 z 1) x 1 =
          fderiv ℝ (TauCeti.iteratedGradientChain f 2) x 1 1 := by
        have hcl := DFunLike.congr_fun
          (fderiv_clm_apply hd (differentiableAt_const (1 : ℝ))) 1
        rw [fderiv_const_apply, ContinuousLinearMap.comp_zero, add_apply,
          zero_apply, zero_add, ContinuousLinearMap.flip_apply] at hcl
        exact hcl
      have hd1 : DifferentiableAt ℝ (fun z ↦ TauCeti.iteratedGradientChain f 2 z 1) x :=
        (ContinuousLinearMap.apply ℝ (ℝ →L[ℝ] ℝ) (1 : ℝ)).differentiableAt.comp x hd
      have h2' : fderiv ℝ (fun z ↦ TauCeti.iteratedGradientChain f 2 z 1 1) x 1 =
          fderiv ℝ (fun z ↦ TauCeti.iteratedGradientChain f 2 z 1) x 1 1 := by
        have hcl := DFunLike.congr_fun
          (fderiv_clm_apply hd1 (differentiableAt_const (1 : ℝ))) 1
        rw [fderiv_const_apply, ContinuousLinearMap.comp_zero, add_apply,
          zero_apply, zero_add, ContinuousLinearMap.flip_apply] at hcl
        exact hcl
      rw [h2', h1']
    · have hnd : ¬ DifferentiableAt ℝ (fun z ↦ TauCeti.iteratedGradientChain f 2 z 1 1) x := by
        intro h2d
        apply hd
        have hlin : TauCeti.iteratedGradientChain f 2 =
            fun z ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight
              ((ContinuousLinearMap.id ℝ ℝ).smulRight
                (TauCeti.iteratedGradientChain f 2 z 1 1)) := by
          funext z
          apply ContinuousLinearMap.ext
          intro t
          apply ContinuousLinearMap.ext
          intro s
          have hz1 : TauCeti.iteratedGradientChain f 2 z t =
              t • TauCeti.iteratedGradientChain f 2 z 1 := by
            simpa only [smul_eq_mul, mul_one] using
              (TauCeti.iteratedGradientChain f 2 z).map_smul t (1 : ℝ)
          have hz2 : TauCeti.iteratedGradientChain f 2 z 1 s =
              s • TauCeti.iteratedGradientChain f 2 z 1 1 := by
            simpa only [smul_eq_mul, mul_one] using
              (TauCeti.iteratedGradientChain f 2 z 1).map_smul s (1 : ℝ)
          rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
            smul_apply, ContinuousLinearMap.smulRight_apply,
            ContinuousLinearMap.id_apply, hz1, smul_apply, hz2]
        rw [hlin]
        exact ((ContinuousLinearMap.smulRightL ℝ ℝ (ℝ →L[ℝ] ℝ)
          (ContinuousLinearMap.id ℝ ℝ)).differentiableAt.comp x
          ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ
            (ContinuousLinearMap.id ℝ ℝ)).differentiableAt.comp x h2d))
      rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]
      simp
  rw [hclm3, h2]
  change deriv (deriv (deriv (deriv f))) x = iteratedDeriv 4 f x
  rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ',
    iteratedDeriv_zero]

private theorem paperFourierReal_iteratedDeriv_four {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    (hf_int : ∀ i ≤ 4, Integrable (iteratedFDeriv ℝ i f) volume) (p : ℝ) :
    paperFourierReal (iteratedDeriv 4 f) p = (p : ℂ) ^ 4 * paperFourierReal f p := by
  let d : ℕ → ℝ → ℂ := fun k x ↦ ((iteratedDeriv k f x : ℝ) : ℂ)
  have hd_int : ∀ k ≤ 4, Integrable (d k) volume := by
    intro k hk
    have hcont : Continuous (iteratedDeriv k f) :=
      hf.continuous_iteratedDeriv k (by exact_mod_cast hk)
    have hnorm_int : Integrable (iteratedDeriv k f) volume := by
      refine (hf_int k hk).norm.mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact Complex.ofRealCLM.integrable_comp hnorm_int
  have hd_step : ∀ k < 4, ∀ w : ℝ,
      𝓕 (d (k + 1)) w = (2 * Real.pi * Complex.I * (w : ℂ)) * 𝓕 (d k) w := by
    intro k hk w
    have hdiff_r : Differentiable ℝ (iteratedDeriv k f) :=
      hf.differentiable_iteratedDeriv k (by exact_mod_cast hk)
    have hdiff_c : Differentiable ℝ (d k) := Complex.ofRealCLM.differentiable.comp hdiff_r
    have hfderiv_eq : (fun x : ℝ ↦ fderiv ℝ (d k) x 1) = d (k + 1) := by
      ext x
      have hfd : fderiv ℝ (d k) x =
          Complex.ofRealCLM.comp (fderiv ℝ (iteratedDeriv k f) x) :=
        (Complex.ofRealCLM.hasFDerivAt.comp x (hdiff_r x).hasFDerivAt).fderiv
      rw [hfd, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
      dsimp only [d]
      rw [iteratedDeriv_succ]
      rfl
    have hfderiv_int : Integrable (fderiv ℝ (d k)) volume := by
      have hclm : fderiv ℝ (d k) =
          fun x ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (d (k + 1) x) := by
        funext x
        apply ContinuousLinearMap.ext
        intro t
        have hxt : fderiv ℝ (d k) x t = t • fderiv ℝ (d k) x 1 := by
          simpa only [smul_eq_mul, mul_one] using (fderiv ℝ (d k) x).map_smul t (1 : ℝ)
        rw [hxt, congrFun hfderiv_eq x]
        simp [Complex.real_smul]
      rw [hclm]
      exact (ContinuousLinearMap.smulRightL ℝ ℝ ℂ (ContinuousLinearMap.id ℝ ℝ)).integrable_comp
        (hd_int (k + 1) (by omega))
    have hfourier := TauCeti.fourier_fderiv_apply (hd_int k (by omega)) hdiff_c hfderiv_int 1 w
    rw [hfderiv_eq] at hfourier
    simpa [RCLike.inner_apply, conj_trivial, smul_eq_mul] using hfourier
  let w : ℝ := (2 * Real.pi)⁻¹ • p
  have h4 : 𝓕 (d 4) w = (2 * Real.pi * Complex.I * (w : ℂ)) ^ 4 * 𝓕 (d 0) w := by
    rw [hd_step 3 (by norm_num) w, hd_step 2 (by norm_num) w,
      hd_step 1 (by norm_num) w, hd_step 0 (by norm_num) w]
    ring
  have hcoeff : (2 * Real.pi * Complex.I * (w : ℂ)) ^ 4 = (p : ℂ) ^ 4 := by
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    have hw : (2 * Real.pi * Complex.I * (w : ℂ)) = Complex.I * (p : ℂ) := by
      dsimp only [w]
      rw [smul_eq_mul]
      push_cast
      field_simp
    rw [hw, mul_pow]
    have hI4 : Complex.I ^ 4 = 1 := by
      calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = (-1 : ℂ) ^ 2 := by rw [Complex.I_sq]
        _ = 1 := by norm_num
    rw [hI4, one_mul]
  have hd0 : d 0 = fun x ↦ (f x : ℂ) := by
    ext x
    simp [d]
  have hd4 : d 4 = fun x ↦ ((iteratedDeriv 4 f x : ℝ) : ℂ) := rfl
  rw [paperFourierReal_def, paperFourierReal_def,
    paperFourier_eq_inv_sqrt_two_pi_mul_fourier, paperFourier_eq_inv_sqrt_two_pi_mul_fourier,
    ← hd4, ← hd0]
  change (Real.sqrt (2 * Real.pi))⁻¹ • 𝓕 (d 4) w =
    (p : ℂ) ^ 4 * ((Real.sqrt (2 * Real.pi))⁻¹ • 𝓕 (d 0) w)
  rw [h4, hcoeff, Complex.real_smul, Complex.real_smul]
  ring

/-- **Integration-by-parts Fourier identity on `W^{4,1}(ℝ)`**:
`paperFourierReal (kernelFourthDeriv G) p = p ^ 4 * paperFourierReal (kernelVal G) p`. -/
theorem paperFourierReal_kernelFourthDeriv
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4) (p : ℝ) :
    paperFourierReal (kernelFourthDeriv G) p = (p : ℂ) ^ 4 * paperFourierReal (kernelVal G) p := by
  obtain ⟨v, f, hf, hae, hv⟩ :=
    TauCeti.Wkp.exists_contDiff_approximation (mu := volume) (p := 1) (by simp) 4 G
  have hae_vol : ∀ j : ℕ, kernelVal (v j) =ᵐ[volume] f j := fun j ↦
    ae_restrict_top_iff_ae_volume.mp (hae j)
  have hsmooth_id : ∀ j : ℕ,
      paperFourierReal (kernelFourthDeriv (v j)) p =
        (p : ℂ) ^ 4 * paperFourierReal (kernelVal (v j)) p := by
    intro j
    have hf4 : ContDiff ℝ 4 (f j) := (hf j).of_le (by simp)
    have hf_int : ∀ i ≤ 4, Integrable (iteratedFDeriv ℝ i (f j)) volume := fun i hi ↦
      integrable_restrict_top_iff_volume.mp (memLp_one_iff_integrable.mp
        (TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn 4 (v j) hf4.contDiffOn (hae j) i hi))
    have hgrad_ae : kernelFourthDeriv (v j) =ᵐ[volume] iteratedDeriv 4 (f j) := by
      have hg : (TauCeti.Wkp.iteratedGradient 3 (v j) : ℝ → TauCeti.IteratedGradient ℝ 3) =ᵐ[volume]
          TauCeti.iteratedGradientChain (f j) 3 :=
        ae_restrict_top_iff_ae_volume.mp
          (TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 3 (v j) hf4.contDiffOn (hae j))
      filter_upwards [hg] with x hx
      dsimp only [kernelFourthDeriv]
      rw [hx, iteratedGradientChain_three_eval_one]
    have hF4 : paperFourierReal (kernelFourthDeriv (v j)) p =
        paperFourierReal (iteratedDeriv 4 (f j)) p := by
      rw [paperFourierReal_eq_inv_sqrt_two_pi_mul_integral,
        paperFourierReal_eq_inv_sqrt_two_pi_mul_integral]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hgrad_ae] with x hx
      rw [hx]
    have hF0 : paperFourierReal (kernelVal (v j)) p = paperFourierReal (f j) p := by
      rw [paperFourierReal_eq_inv_sqrt_two_pi_mul_integral,
        paperFourierReal_eq_inv_sqrt_two_pi_mul_integral]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hae_vol j] with x hx
      rw [hx]
    rw [hF4, hF0, paperFourierReal_iteratedDeriv_four hf4 hf_int p]
  have hval_lim :
      Tendsto (fun j ↦ paperFourierReal (kernelVal (v j)) p)
        atTop (nhds (paperFourierReal (kernelVal G) p)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero
      (g := fun j ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
        ‖TauCeti.Wkp.value 4 (v j) - TauCeti.Wkp.value 4 G‖)
      (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) ?_
    · rw [← paperFourierReal_sub (integrable_kernelVal (v j)) (integrable_kernelVal G) p]
      calc ‖paperFourierReal (kernelVal (v j) - kernelVal G) p‖
          ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, |kernelVal (v j) x - kernelVal G x| :=
            norm_paperFourierReal_le _ p
        _ = (Real.sqrt (2 * Real.pi))⁻¹ *
              ‖TauCeti.Wkp.value 4 (v j) - TauCeti.Wkp.value 4 G‖ := by
            congr 1
            simp_rw [← Real.norm_eq_abs]
            change (∫ x : ℝ, ‖(kernelVal (v j) - kernelVal G) x‖) = _
            rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
              lintegral_restrict_top_eq_volume,
              integral_norm_eq_lintegral_eNorm
                ((integrable_kernelVal (v j)).sub (integrable_kernelVal G)).aestronglyMeasurable]
            congr 1
            have hsub_ae : (⇑(TauCeti.Wkp.value 4 (v j) - TauCeti.Wkp.value 4 G) : ℝ → ℝ) =ᵐ[volume]
                kernelVal (v j) - kernelVal G :=
              ae_restrict_top_iff_ae_volume.mp
                (Lp.coeFn_sub (TauCeti.Wkp.value 4 (v j)) (TauCeti.Wkp.value 4 G))
            refine lintegral_congr_ae (hsub_ae.symm.mono fun x hx ↦ ?_)
            dsimp only
            rw [hx]
    · have hval_cont :
          Continuous (TauCeti.Wkp.valueL (E := ℝ) (mu := volume) (Omega := ⊤) (p := 1) 4) :=
        (TauCeti.Wkp.valueL 4).continuous
      have hsub_tendsto :
          Tendsto (fun j ↦ ‖TauCeti.Wkp.value 4 (v j) - TauCeti.Wkp.value 4 G‖) atTop (nhds 0) := by
        have hcomp := tendsto_iff_norm_sub_tendsto_zero.mp (hval_cont.continuousAt.tendsto.comp hv)
        simpa only [Function.comp_def, TauCeti.Wkp.valueL_apply (Omega := ⊤)] using hcomp
      simpa using (tendsto_const_nhds (x := (Real.sqrt (2 * Real.pi))⁻¹)).mul hsub_tendsto
  have hfourth_lim :
      Tendsto (fun j ↦ paperFourierReal (kernelFourthDeriv (v j)) p)
        atTop (nhds (paperFourierReal (kernelFourthDeriv G) p)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero
      (g := fun j ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
        ‖TauCeti.Wkp.iteratedGradient 3 (v j) - TauCeti.Wkp.iteratedGradient 3 G‖)
      (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) ?_
    · rw [← paperFourierReal_sub (integrable_kernelFourthDeriv (v j))
        (integrable_kernelFourthDeriv G) p]
      let d3 : MeasureTheory.Lp (TauCeti.IteratedGradient ℝ 3) 1
          ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
        TauCeti.Wkp.iteratedGradient 3 (v j) - TauCeti.Wkp.iteratedGradient 3 G
      calc ‖paperFourierReal (kernelFourthDeriv (v j) - kernelFourthDeriv G) p‖
          ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
              ∫ x : ℝ, |(kernelFourthDeriv (v j) - kernelFourthDeriv G) x| :=
            norm_paperFourierReal_le (kernelFourthDeriv (v j) - kernelFourthDeriv G) p
        _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ‖d3‖ := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
            simp_rw [← Real.norm_eq_abs]
            rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable d3),
              lintegral_restrict_top_eq_volume,
              integral_norm_eq_lintegral_eNorm
                ((integrable_kernelFourthDeriv (v j)).sub
                  (integrable_kernelFourthDeriv G)).aestronglyMeasurable]
            have hg3_fin : ∫⁻ x : ℝ, ‖(⇑d3 : ℝ → TauCeti.IteratedGradient ℝ 3) x‖ₑ ≠ ⊤ := by
              have hne := Lp.eLpNorm_ne_top d3
              rwa [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable d3),
                lintegral_restrict_top_eq_volume] at hne
            refine ENNReal.toReal_mono hg3_fin (lintegral_mono_ae ?_)
            have hsub_ae :
                (⇑d3 : ℝ → TauCeti.IteratedGradient ℝ 3) =ᵐ[volume]
                (TauCeti.Wkp.iteratedGradient 3 (v j) : ℝ → TauCeti.IteratedGradient ℝ 3) -
                  (TauCeti.Wkp.iteratedGradient 3 G : ℝ → TauCeti.IteratedGradient ℝ 3) :=
              ae_restrict_top_iff_ae_volume.mp
                (Lp.coeFn_sub (TauCeti.Wkp.iteratedGradient (E := ℝ) 3 (v j))
                  (TauCeti.Wkp.iteratedGradient (E := ℝ) 3 G))
            refine hsub_ae.mono fun x hx ↦ ?_
            have hdiff :
                (TauCeti.Wkp.iteratedGradient 3 (v j) : ℝ → TauCeti.IteratedGradient ℝ 3) x 1 1 1 -
                  (TauCeti.Wkp.iteratedGradient 3 G : ℝ → TauCeti.IteratedGradient ℝ 3) x 1 1 1 =
                evalIteratedGradient3 ((⇑d3 : ℝ → TauCeti.IteratedGradient ℝ 3) x) := by
              rw [hx]
              rfl
            change
              ‖(TauCeti.Wkp.iteratedGradient 3 (v j) : ℝ → TauCeti.IteratedGradient ℝ 3) x 1 1 1 -
                (TauCeti.Wkp.iteratedGradient 3 G : ℝ → TauCeti.IteratedGradient ℝ 3) x 1 1 1‖ₑ ≤ _
            rw [hdiff]
            exact eNorm_le_iff_norm_le.mpr
              (by simpa [Real.norm_eq_abs] using norm_evalIteratedGradient3_apply_le _)
    · have hgrad_cont :
          Continuous
            (TauCeti.Wkp.iteratedGradientL (E := ℝ) (mu := volume) (Omega := ⊤) (p := 1) 3) :=
        (TauCeti.Wkp.iteratedGradientL 3).continuous
      have hsub_tendsto :
          Tendsto (fun j ↦ ‖TauCeti.Wkp.iteratedGradient 3 (v j) -
            TauCeti.Wkp.iteratedGradient 3 G‖) atTop (nhds 0) := by
        have hcomp := tendsto_iff_norm_sub_tendsto_zero.mp (hgrad_cont.continuousAt.tendsto.comp hv)
        simpa only [Function.comp_def, TauCeti.Wkp.iteratedGradientL_apply (Omega := ⊤)] using hcomp
      simpa using (tendsto_const_nhds (x := (Real.sqrt (2 * Real.pi))⁻¹)).mul hsub_tendsto
  exact tendsto_nhds_unique (hfourth_lim.congr hsmooth_id)
    ((tendsto_const_nhds (x := (p : ℂ) ^ 4)).mul hval_lim)

/-- Nontriviality hypothesis on an interaction kernel `G ∈ W^{4,1}(ℝ)`: `G` is not identically
zero in `L¹(ℝ)`. -/
@[expose]
def KernelAssumptions (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4) : Prop :=
  TauCeti.Wkp.value 4 G ≠ 0

/-- Definitional unfolding of `KernelAssumptions`. -/
theorem KernelAssumptions_def (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4) :
    KernelAssumptions G ↔ TauCeti.Wkp.value 4 G ≠ 0 :=
  Iff.rfl

/-- Characterization of `KernelAssumptions G` in terms of `kernelVal G`. -/
theorem KernelAssumptions_iff (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4) :
    KernelAssumptions G ↔ ¬ (kernelVal G =ᵐ[volume] 0) := by
  rw [KernelAssumptions_def, ne_eq, Lp.ext_iff, ae_restrict_top_iff_ae_volume]
  refine not_congr ?_
  have hz : (⇑(0 : MeasureTheory.Lp ℝ 1 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ))) :
      ℝ → ℝ) =ᵐ[volume] 0 :=
    ae_restrict_top_iff_ae_volume.mp
      (Lp.coeFn_zero ℝ 1 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)))
  exact ⟨fun h ↦ h.trans hz, fun h ↦ h.trans hz.symm⟩

/-- The auxiliary kernel constant `g = √(‖G‖_{L¹}² + ‖G^{(4)}‖_{L¹}²)` associated with
`G ∈ W^{4,1}(ℝ)`. -/
@[expose]
def kernelConst (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4) : ℝ :=
  Real.sqrt ((∫ x, |kernelVal G x|) ^ 2 + (∫ x, |kernelFourthDeriv G x|) ^ 2)

/-- Definitional unfolding of `kernelConst`. -/
theorem kernelConst_def (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4) :
    kernelConst G =
      Real.sqrt ((∫ x, |kernelVal G x|) ^ 2 + (∫ x, |kernelFourthDeriv G x|) ^ 2) :=
  rfl

/-- Nonnegativity of `kernelConst G`. -/
theorem kernelConst_nonneg (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4) :
    0 ≤ kernelConst G :=
  Real.sqrt_nonneg _

/-- Positivity of `kernelConst G` when `G` is nontrivial (`KernelAssumptions G`). -/
theorem kernelConst_pos {G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4}
    (hG : KernelAssumptions G) : 0 < kernelConst G := by
  have hnorm_pos : 0 < ‖TauCeti.Wkp.value 4 G‖ := norm_pos_iff.mpr hG
  have hnorm_eq : ‖TauCeti.Wkp.value 4 G‖ = ∫ x : ℝ, |kernelVal G x| := by
    simp_rw [← Real.norm_eq_abs]
    rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      lintegral_restrict_top_eq_volume,
      integral_norm_eq_lintegral_eNorm (integrable_kernelVal G).aestronglyMeasurable]
    rfl
  rw [hnorm_eq] at hnorm_pos
  rw [kernelConst_def, Real.sqrt_pos]
  have hsq_pos : 0 < (∫ x : ℝ, |kernelVal G x|) ^ 2 := sq_pos_of_pos hnorm_pos
  linarith [sq_nonneg (∫ x : ℝ, |kernelFourthDeriv G x|)]

/-- The `L¹` norm of `kernelVal G` is bounded above by `kernelConst G`. -/
theorem integral_abs_kernelVal_le_kernelConst (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4) :
    ∫ x, |kernelVal G x| ≤ kernelConst G := by
  rw [kernelConst_def]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

/-- The `L¹` norm of `kernelFourthDeriv G` is bounded above by `kernelConst G`. -/
theorem integral_abs_kernelFourthDeriv_le_kernelConst
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4) :
    ∫ x, |kernelFourthDeriv G x| ≤ kernelConst G := by
  rw [kernelConst_def]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

/-- $L^\infty$ bound on `p ^ 4 * paperFourierReal (kernelVal G) p` in terms of the $L^1$ norm of
the fourth weak derivative of `G`. -/
theorem norm_pow_four_mul_paperFourierReal_le
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4) (p : ℝ) :
    ‖(p : ℂ) ^ 4 * paperFourierReal (kernelVal G) p‖ ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x, |kernelFourthDeriv G x| := by
  rw [← paperFourierReal_kernelFourthDeriv G p]
  exact norm_paperFourierReal_le (kernelFourthDeriv G) p

/-- $L^\infty$ bound on `paperFourierReal (kernelVal G) p` in terms of `kernelConst G`. -/
theorem norm_paperFourierReal_kernelVal_le
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4) (p : ℝ) :
    ‖paperFourierReal (kernelVal G) p‖ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * kernelConst G := by
  calc ‖paperFourierReal (kernelVal G) p‖
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x, |kernelVal G x| :=
        norm_paperFourierReal_le (kernelVal G) p
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * kernelConst G := by
        gcongr
        exact integral_abs_kernelVal_le_kernelConst G

/-- $L^\infty$ bound on `p ^ 4 * paperFourierReal (kernelVal G) p` in terms of `kernelConst G`. -/
theorem norm_pow_four_mul_paperFourierReal_le_kernelConst
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4) (p : ℝ) :
    ‖(p : ℂ) ^ 4 * paperFourierReal (kernelVal G) p‖ ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * kernelConst G := by
  calc ‖(p : ℂ) ^ 4 * paperFourierReal (kernelVal G) p‖
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x, |kernelFourthDeriv G x| :=
        norm_pow_four_mul_paperFourierReal_le G p
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * kernelConst G := by
        gcongr
        exact integral_abs_kernelFourthDeriv_le_kernelConst G

/-- Existence of a `W^{4,1}(ℝ)` element representing a classical `C^4` function with integrable
derivatives through order `4`. -/
theorem exists_wkp_four_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    (hf_int : ∀ i ≤ 4, Integrable (iteratedDeriv i f) volume) :
    ∃ u : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4,
      (TauCeti.Wkp.value 4 u : ℝ → ℝ) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] f := by
  refine TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn 4 hf.contDiffOn fun i hi ↦ ?_
  rw [Opens.coe_top, Measure.restrict_univ, memLp_one_iff_integrable]
  have hcont := hf.continuous_iteratedFDeriv (by exact_mod_cast hi)
  refine (hf_int i hi).norm.mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]

/-- Construct an element of `W^{4,1}(ℝ)` from a classical `C^4` function `f : ℝ → ℝ` whose
derivatives of orders `0` through `4` are integrable on `ℝ`. -/
@[expose]
def kernelOfContDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    (hf_int : ∀ i ≤ 4, Integrable (iteratedDeriv i f) volume) :
    TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4 :=
  Classical.choose (exists_wkp_four_of_contDiff hf hf_int)

/-- `kernelVal (kernelOfContDiff hf hf_int)` agrees almost everywhere on `ℝ` with `f`. -/
theorem kernelVal_kernelOfContDiff_ae {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    (hf_int : ∀ i ≤ 4, Integrable (iteratedDeriv i f) volume) :
    kernelVal (kernelOfContDiff hf hf_int) =ᵐ[volume] f :=
  ae_restrict_top_iff_ae_volume.mp (Classical.choose_spec (exists_wkp_four_of_contDiff hf hf_int))

/-- `kernelFourthDeriv (kernelOfContDiff hf hf_int)` agrees almost everywhere on `ℝ` with
`iteratedDeriv 4 f`. -/
theorem kernelFourthDeriv_kernelOfContDiff_ae {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    (hf_int : ∀ i ≤ 4, Integrable (iteratedDeriv i f) volume) :
    kernelFourthDeriv (kernelOfContDiff hf hf_int) =ᵐ[volume] iteratedDeriv 4 f := by
  have hval := Classical.choose_spec (exists_wkp_four_of_contDiff hf hf_int)
  have hg : (TauCeti.Wkp.iteratedGradient 3 (kernelOfContDiff hf hf_int) :
      ℝ → TauCeti.IteratedGradient ℝ 3) =ᵐ[volume] TauCeti.iteratedGradientChain f 3 :=
    ae_restrict_top_iff_ae_volume.mp (TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 3
      (kernelOfContDiff hf hf_int) hf.contDiffOn hval)
  filter_upwards [hg] with x hx
  dsimp only [kernelFourthDeriv]
  rw [hx, iteratedGradientChain_three_eval_one]

/-- Any `C^4` function `f` with integrable derivatives through order `4` that is nonzero at some
point `x₀ : ℝ` yields a nontrivial kernel satisfying `KernelAssumptions`. -/
theorem kernelAssumptions_kernelOfContDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    (hf_int : ∀ i ≤ 4, Integrable (iteratedDeriv i f) volume)
    {x₀ : ℝ} (hx₀ : f x₀ ≠ 0) :
    KernelAssumptions (kernelOfContDiff hf hf_int) := by
  rw [KernelAssumptions_iff]
  intro hae
  have hfae : f =ᵐ[volume] 0 := (kernelVal_kernelOfContDiff_ae hf hf_int).symm.trans hae
  have hopen : IsOpen {x : ℝ | f x ≠ 0} := isOpen_ne_fun hf.continuous continuous_const
  have hpos : 0 < volume {x : ℝ | f x ≠ 0} := hopen.measure_pos volume ⟨x₀, hx₀⟩
  rw [Filter.EventuallyEq, ae_iff] at hfae
  change 0 < volume {x : ℝ | ¬ f x = 0} at hpos
  exact hpos.ne' hfae

end KernelRegularity

end Papers.arxiv_2503_06811
