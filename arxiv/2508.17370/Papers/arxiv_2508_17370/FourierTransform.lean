/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florian Kogelbauer and Ilya Karlin, "A Note on Non-Hydrodynamic Solutions of Kinetic Systems",
arXiv:2508.17370 (staged 2025-10-21), https://arxiv.org/abs/2508.17370. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Fourier.BandLimited
public import Papers.arxiv_2508_17370.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Fourier.Decay

/-!
# 1D Bochner--Fourier Calculus and Forward PDE-to-ODE Reduction

This module formalizes the physical-space Fourier transform calculus and the forward reduction of
the 1D linear Grad and acoustic Euler PDEs to frequency-space ODEs in Section 2 of
Kogelbauer--Karlin (`arXiv:2508.17370`, lines 80--96):

1. **1D Bochner--Fourier calculus and reality/Plancherel lemmas**:
   * `bochnerFourier_eq_integral`, `bochnerFourierInv_eq_integral`: explicit 1D angular-frequency
     integrals with prefactor `(2π)^{-1/2}`.
   * `bochnerFourier_hasDerivAt`: differentiation rule `\widehat{f'}(k) = i k \hat{f}(k)`.
   * `hasDerivAt_bochnerFourierInv`: differentiation under the inverse Fourier integral sign.
   * `bochnerFourierInv_im_eq_zero_of_conj_symm`, `ofReal_re_bochnerFourierInv_of_conj_symm`:
     Hermitian symmetry `g(-k) = \overline{g(k)}` forces the inverse Fourier transform to be real.
   * `isRealBandLimited_of_compactSupport_conj_symm`, `integral_bochnerFourierInv_re_sq_eq`:
     compactly supported Hermitian `L²` spectra synthesize real band-limited functions satisfying
     the Plancherel energy identity.
2. **Forward PDE-to-ODE reduction (`IsComplexGradPDESolution` / `IsGradPDESolution` →
   `IsGradFreqODESolution`)**:
   * `gradFreqVecOfFunctions`, `isGradFreqODESolution_of_isComplexGradPDESolution`, and
     `isGradFreqODESolution_of_isGradPDESolution`.
   * Analogous Euler forward reduction `eulerFreqVecOfFunctions`,
     `isEulerFreqODESolution_of_isComplexEulerPDESolution`, and
     `isEulerFreqODESolution_of_isEulerPDESolution`.

## Main declarations

* `Papers.arxiv_2508_17370.bochnerFourier_eq_integral`,
  `Papers.arxiv_2508_17370.bochnerFourierInv_eq_integral`,
  `Papers.arxiv_2508_17370.bochnerFourier_hasDerivAt`,
  `Papers.arxiv_2508_17370.hasDerivAt_bochnerFourierInv`,
  `Papers.arxiv_2508_17370.bochnerFourierInv_im_eq_zero_of_conj_symm`,
  `Papers.arxiv_2508_17370.ofReal_re_bochnerFourierInv_of_conj_symm`,
  `Papers.arxiv_2508_17370.integrable_of_memLp_two_of_vanish`,
  `Papers.arxiv_2508_17370.memLp_two_of_bdd_of_vanish`,
  `Papers.arxiv_2508_17370.isRealBandLimited_of_compactSupport_conj_symm`,
  `Papers.arxiv_2508_17370.integral_bochnerFourierInv_re_sq_eq`
* `Papers.arxiv_2508_17370.gradFreqVecOfFunctions`,
  `Papers.arxiv_2508_17370.hasDerivAt_bochnerFourier_of_dominated`,
  `Papers.arxiv_2508_17370.isGradFreqODESolution_of_isComplexGradPDESolution`,
  `Papers.arxiv_2508_17370.isGradFreqODESolution_of_isGradPDESolution`,
  `Papers.arxiv_2508_17370.eulerFreqVecOfFunctions`,
  `Papers.arxiv_2508_17370.isEulerFreqODESolution_of_isComplexEulerPDESolution`,
  `Papers.arxiv_2508_17370.isEulerFreqODESolution_of_isEulerPDESolution`

## Source correspondence

* `main.tex` (`arXiv:2508.17370`, staged 2025-10-21):
  - Unnumbered Fourier transform display (lines 81--84): `bochnerFourier_eq_integral`,
    `bochnerFourierInv_eq_integral`, `bochnerFourier_hasDerivAt`, `hasDerivAt_bochnerFourierInv`,
    `integral_bochnerFourierInv_re_sq_eq`
  - `\eqref{eqGrad}` → `\eqref{eqGradk}` (lines 73--96):
    `isGradFreqODESolution_of_isComplexGradPDESolution`,
  `isGradFreqODESolution_of_isGradPDESolution`

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open MeasureTheory Complex Matrix
open scoped Filter Topology InnerProductSpace

namespace Papers.arxiv_2508_17370

/-! ### 1. 1D Bochner--Fourier Calculus, Reality, and Plancherel Lemmas -/

section OneDFourier

/-- Explicit 1D integral formula for `MeasureTheory.bochnerFourier` on `ℝ → ℂ`. -/
theorem bochnerFourier_eq_integral (f : ℝ → ℂ) (k : ℝ) :
    MeasureTheory.bochnerFourier f k =
      ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) *
        ∫ x : ℝ, Complex.exp (-(x * k : ℂ) * Complex.I) * f x := by
  rw [MeasureTheory.bochnerFourier_def, Module.finrank_self ℝ, Complex.real_smul]
  congr 1
  · congr 1; norm_num
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [smul_eq_mul]; congr 2
    rw [RCLike.inner_apply, conj_trivial]; push_cast; ring

/-- Explicit 1D integral formula for `MeasureTheory.bochnerFourierInv` on `ℝ → ℂ`. -/
theorem bochnerFourierInv_eq_integral (g : ℝ → ℂ) (x : ℝ) :
    MeasureTheory.bochnerFourierInv g x =
      ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) *
        ∫ k : ℝ, Complex.exp ((k * x : ℂ) * Complex.I) * g k := by
  rw [MeasureTheory.bochnerFourierInv_def, Module.finrank_self ℝ, Complex.real_smul]
  congr 1
  · congr 1; norm_num
  · refine integral_congr_ae (.of_forall fun k ↦ ?_)
    dsimp only; rw [smul_eq_mul]; congr 2
    rw [RCLike.inner_apply, conj_trivial]; push_cast; ring

/-- Differentiation rule for the 1D Bochner--Fourier transform:
if `f` and `f'` are integrable and `∀ x, HasDerivAt f (f' x) x`, then
`bochnerFourier f' k = (Complex.I * k) * bochnerFourier f k`. -/
theorem bochnerFourier_hasDerivAt {f f' : ℝ → ℂ} (hf : Integrable f)
    (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x) (hf' : Integrable f') (k : ℝ) :
    MeasureTheory.bochnerFourier f' k =
      (Complex.I * (k : ℂ)) * MeasureTheory.bochnerFourier f k := by
  have hdiff : Differentiable ℝ f := fun x ↦ (hderiv x).differentiableAt
  have hderiv_eq : deriv f = f' := funext fun x ↦ (hderiv x).deriv
  have hfderiv_eq : (fun x : ℝ ↦ fderiv ℝ f x (1 : ℝ)) = f' := by
    ext x
    rw [fderiv_apply_one_eq_deriv, hderiv_eq]
  have hfderiv_int : Integrable (fderiv ℝ f) := by
    have hclm : fderiv ℝ f =
        fun x : ℝ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' x) := by
      funext x
      apply ContinuousLinearMap.ext
      intro y
      rw [fderiv_eq_smul_deriv, hderiv_eq, ContinuousLinearMap.smulRight_apply]
      rfl
    rw [hclm]
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℂ (1 : ℝ →L[ℝ] ℝ)).integrable_comp hf'
  have hfour := TauCeti.fourier_fderiv_apply hf hdiff hfderiv_int (1 : ℝ) ((2 * Real.pi)⁻¹ • k)
  rw [hfderiv_eq] at hfour
  rw [MeasureTheory.bochnerFourier_eq_smul_fourier, MeasureTheory.bochnerFourier_eq_smul_fourier,
    hfour, Complex.real_smul, Complex.real_smul, smul_eq_mul]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hinner : (2 * (Real.pi : ℂ) * Complex.I *
      (⟪(2 * Real.pi)⁻¹ • k, (1 : ℝ)⟫_ℝ : ℂ)) = Complex.I * (k : ℂ) := by
    rw [smul_eq_mul, RCLike.inner_apply, conj_trivial, one_mul]
    push_cast
    have hpiC : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi
    field_simp [hpiC]
  rw [hinner]; ring

private lemma integrable_exp_mul_I_mul {g : ℝ → ℂ} (hg : Integrable g) (a : ℝ) :
    Integrable (fun k : ℝ ↦ Complex.exp ((k * a : ℂ) * Complex.I) * g k) := by
  have hcont : Continuous (fun k : ℝ ↦ Complex.exp (((k * a : ℝ) : ℂ) * Complex.I)) := by
    fun_prop
  have hmeas : AEStronglyMeasurable
      (fun k : ℝ ↦ Complex.exp ((k * a : ℂ) * Complex.I) * g k) volume := by
    have heq : (fun k : ℝ ↦ Complex.exp ((k * a : ℂ) * Complex.I) * g k) =
        fun k : ℝ ↦ Complex.exp (((k * a : ℝ) : ℂ) * Complex.I) * g k := by
      ext k; push_cast; rfl
    rw [heq]
    exact hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable
  refine hg.norm.mono' hmeas (.of_forall fun k ↦ ?_)
  rw [norm_mul, show ((k : ℂ) * (a : ℂ)) * Complex.I = ((k * a : ℝ) : ℂ) * Complex.I by
    push_cast; rfl, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Spatial differentiation under the 1D inverse Bochner--Fourier integral sign:
if `g` and `k ↦ k * g k` are integrable, then `bochnerFourierInv g` is everywhere differentiable
with derivative `bochnerFourierInv (fun k ↦ (Complex.I * k) * g k)`. -/
theorem hasDerivAt_bochnerFourierInv {g : ℝ → ℂ} (hg : Integrable g)
    (hkg : Integrable (fun k : ℝ ↦ (k : ℂ) * g k)) (x : ℝ) :
    HasDerivAt (MeasureTheory.bochnerFourierInv g)
      (MeasureTheory.bochnerFourierInv (fun k : ℝ ↦ (Complex.I * (k : ℂ)) * g k) x) x := by
  let F : ℝ → ℝ → ℂ := fun y k ↦ Complex.exp (((k : ℂ) * (y : ℂ)) * Complex.I) * g k
  let F' : ℝ → ℝ → ℂ := fun y k ↦
    Complex.exp (((k : ℂ) * (y : ℂ)) * Complex.I) * ((Complex.I * (k : ℂ)) * g k)
  have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) volume :=
    .of_forall fun y ↦ (integrable_exp_mul_I_mul hg y).aestronglyMeasurable
  have hF_int : Integrable (F x) volume := integrable_exp_mul_I_mul hg x
  have hF'_meas : AEStronglyMeasurable (F' x) volume :=
    (integrable_exp_mul_I_mul (hkg.const_mul Complex.I) x).congr (.of_forall fun k ↦ by
      dsimp only [F']
      ring) |>.aestronglyMeasurable
  have hbound : ∀ᵐ k : ℝ ∂volume, ∀ y ∈ (Set.univ : Set ℝ), ‖F' y k‖ ≤ ‖(k : ℂ) * g k‖ := by
    refine .of_forall fun k y _ ↦ ?_
    dsimp only [F']
    rw [norm_mul, show ((k : ℂ) * (y : ℂ)) * Complex.I = ((k * y : ℝ) : ℂ) * Complex.I by
      push_cast; rfl, Complex.norm_exp_ofReal_mul_I, one_mul, mul_assoc, norm_mul,
      Complex.norm_I, one_mul]
  have hdiff : ∀ᵐ k : ℝ ∂volume, ∀ y ∈ (Set.univ : Set ℝ), HasDerivAt (F · k) (F' y k) y := by
    refine .of_forall fun k y _ ↦ ?_
    have hlin : HasDerivAt (fun r : ℝ ↦ ((k : ℂ) * (r : ℂ)) * Complex.I)
        ((k : ℂ) * Complex.I) y := by
      simpa using ((Complex.ofRealCLM.hasDerivAt).const_mul (k : ℂ)).mul_const Complex.I
    have hexp : HasDerivAt (fun r : ℝ ↦ Complex.exp (((k : ℂ) * (r : ℂ)) * Complex.I))
        (Complex.exp (((k : ℂ) * (y : ℂ)) * Complex.I) * ((k : ℂ) * Complex.I)) y :=
      (Complex.hasDerivAt_exp _).comp y hlin
    convert hexp.mul_const (g k) using 1
    dsimp only [F']
    ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
    hF_meas hF_int hF'_meas hbound hkg.norm hdiff).2
  have hfun : MeasureTheory.bochnerFourierInv g =
      fun y : ℝ ↦ ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) * ∫ k : ℝ, F y k :=
    funext fun y ↦ bochnerFourierInv_eq_integral g y
  rw [hfun, bochnerFourierInv_eq_integral]
  simpa using hmain.const_mul (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)

/-- If `g : ℝ → ℂ` is integrable and satisfies Hermitian reflection symmetry
`g (-k) = starRingEnd ℂ (g k)`, then `bochnerFourierInv g x` is real (`im = 0`) everywhere. -/
theorem bochnerFourierInv_im_eq_zero_of_conj_symm {g : ℝ → ℂ} (hg : Integrable g)
    (hconj : ∀ k : ℝ, g (-k) = starRingEnd ℂ (g k)) (x : ℝ) :
    (MeasureTheory.bochnerFourierInv g x).im = 0 := by
  have hint : Integrable (fun k : ℝ ↦ Complex.exp ((k * x : ℂ) * Complex.I) * g k) :=
    integrable_exp_mul_I_mul hg x
  have hconj_int :
      starRingEnd ℂ (∫ k : ℝ, Complex.exp ((k * x : ℂ) * Complex.I) * g k) =
        ∫ k : ℝ, Complex.exp ((k * x : ℂ) * Complex.I) * g k := by
    have hcomm : starRingEnd ℂ (∫ k : ℝ, Complex.exp ((k * x : ℂ) * Complex.I) * g k) =
        ∫ k : ℝ, starRingEnd ℂ (Complex.exp ((k * x : ℂ) * Complex.I) * g k) :=
      (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint).symm
    rw [hcomm]
    have hrew : (fun k : ℝ ↦ starRingEnd ℂ (Complex.exp ((k * x : ℂ) * Complex.I) * g k)) =
        fun k : ℝ ↦ Complex.exp ((((-k : ℝ) : ℂ) * (x : ℂ)) * Complex.I) * g (-k) := by
      ext k
      rw [map_mul, ← Complex.exp_conj, hconj k]
      congr 2
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [hrew]
    exact integral_neg_eq_self
      (fun k : ℝ ↦ Complex.exp ((k * x : ℂ) * Complex.I) * g k) volume
  have hself : starRingEnd ℂ (MeasureTheory.bochnerFourierInv g x) =
      MeasureTheory.bochnerFourierInv g x := by
    rw [bochnerFourierInv_eq_integral, map_mul, Complex.conj_ofReal, hconj_int]
  have him : -(MeasureTheory.bochnerFourierInv g x).im =
      (MeasureTheory.bochnerFourierInv g x).im := by
    simpa [Complex.conj_im] using congrArg Complex.im hself
  linarith

/-- Under `Integrable g` and Hermitian symmetry `g (-k) = starRingEnd ℂ (g k)`,
the real part of `bochnerFourierInv g x` coerces back to `bochnerFourierInv g x`. -/
theorem ofReal_re_bochnerFourierInv_of_conj_symm {g : ℝ → ℂ} (hg : Integrable g)
    (hconj : ∀ k : ℝ, g (-k) = starRingEnd ℂ (g k)) (x : ℝ) :
    (((MeasureTheory.bochnerFourierInv g x).re : ℝ) : ℂ) =
      MeasureTheory.bochnerFourierInv g x := by
  apply Complex.ext
  · simp
  · rw [Complex.ofReal_im, bochnerFourierInv_im_eq_zero_of_conj_symm hg hconj x]

/-- Every `L²` function on `ℝ` vanishing outside `[-R, R]` belongs to `L¹(ℝ)`. -/
theorem integrable_of_memLp_two_of_vanish {F : Type*} [NormedAddCommGroup F] {R : ℝ} {f : ℝ → F}
    (hf₂ : MemLp f 2 volume) (hsupp : ∀ k : ℝ, R < |k| → f k = 0) :
    Integrable f volume := by
  let s : Set ℝ := Set.Icc (-max R 0) (max R 0)
  have hs_fin : Fact (volume s < ⊤) :=
    ⟨(isCompact_Icc (a := -max R 0) (b := max R 0)).measure_lt_top⟩
  have hintOn : IntegrableOn f s volume := (hf₂.restrict s).integrable one_le_two
  refine (hintOn.integrable_indicator measurableSet_Icc).congr (.of_forall fun k ↦ ?_)
  by_cases hk : k ∈ s
  · exact Set.indicator_of_mem hk f
  · rw [Set.indicator_of_notMem hk]
    have hnot : ¬ |k| ≤ max R 0 := by simpa [s, abs_le] using hk
    exact (hsupp k (lt_of_le_of_lt (le_max_left R 0) (lt_of_not_ge hnot))).symm

/-- Every `AEStronglyMeasurable` uniformly bounded function on `ℝ` vanishing outside `[-R, R]`
belongs to `L²(ℝ)`. -/
theorem memLp_two_of_bdd_of_vanish {F : Type*} [NormedAddCommGroup F] {R C : ℝ} {f : ℝ → F}
    (hf_meas : AEStronglyMeasurable f volume) (hbdd : ∀ k : ℝ, ‖f k‖ ≤ C)
    (hsupp : ∀ k : ℝ, R < |k| → f k = 0) :
    MemLp f 2 volume := by
  let s : Set ℝ := Set.Icc (-max R 0) (max R 0)
  have hs_fin : volume s < ⊤ := (isCompact_Icc (a := -max R 0) (b := max R 0)).measure_lt_top
  have hsq_int : Integrable (fun k : ℝ ↦ ‖f k‖ ^ 2) volume := by
    have hconst : Integrable (s.indicator (fun _ : ℝ ↦ C ^ 2)) volume :=
      (integrableOn_const (hs := hs_fin.ne)).integrable_indicator measurableSet_Icc
    refine hconst.mono' (hf_meas.norm.pow 2) (.of_forall fun k ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hk : k ∈ s
    · rw [Set.indicator_of_mem hk]
      have h0 : 0 ≤ ‖f k‖ := norm_nonneg _
      nlinarith [hbdd k]
    · rw [Set.indicator_of_notMem hk]
      have hnot : ¬ |k| ≤ max R 0 := by simpa [s, abs_le] using hk
      rw [hsupp k (lt_of_le_of_lt (le_max_left R 0) (lt_of_not_ge hnot))]
      simp
  exact (memLp_two_iff_integrable_sq_norm hf_meas).mpr hsq_int

/-- Compactly supported Hermitian `L²` spectra synthesize real `R`-band-limited functions. -/
theorem isRealBandLimited_of_compactSupport_conj_symm {R : ℝ} {g : ℝ → ℂ}
    (hR : 0 ≤ R) (hg₂ : MemLp g 2 volume) (hsupp : ∀ k : ℝ, R < |k| → g k = 0)
    (hconj : ∀ k : ℝ, g (-k) = starRingEnd ℂ (g k)) :
    MeasureTheory.IsRealBandLimited R
      (fun x : ℝ ↦ (MeasureTheory.bochnerFourierInv g x).re) := by
  have hg_int : Integrable g volume := integrable_of_memLp_two_of_vanish hg₂ hsupp
  let gHat : Lp (α := ℝ) ℂ 2 volume := hg₂.toLp g
  have hvan : ∀ᵐ k : ℝ ∂volume, R < ‖k‖ → gHat k = 0 := by
    filter_upwards [hg₂.coeFn_toLp] with k hk hlt
    rw [hk]
    exact hsupp k (by simpa [Real.norm_eq_abs] using hlt)
  have hae : (⇑((Lp.bochnerPlancherelEquiv ℝ ℂ).symm gHat) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ ((MeasureTheory.bochnerFourierInv g x).re : ℂ) := by
    filter_upwards [hg_int.coeFn_bochnerPlancherelEquiv_symm_toLp hg₂] with x hx
    rw [hx, ofReal_re_bochnerFourierInv_of_conj_symm hg_int hconj x]
  have hmax : max R 0 = R := max_eq_left hR
  rw [MeasureTheory.isRealBandLimited_def, MeasureTheory.isBandLimited_def]
  exact ⟨gHat, hmax ▸ hvan, hae⟩

private lemma lp_norm_sq_eq_integral {E H : Type*} [MeasureSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (f : Lp (α := E) H 2 volume) :
    ‖f‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 := by
  have hre : ‖f‖ ^ 2 = RCLike.re ⟪f, f⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (f x))

/-- Plancherel energy identity for real-valued inverse Bochner--Fourier transforms of
`L¹ ∩ L²` Hermitian spectra. -/
theorem integral_bochnerFourierInv_re_sq_eq {g : ℝ → ℂ} (hg : Integrable g volume)
    (hg₂ : MemLp g 2 volume) (hconj : ∀ k : ℝ, g (-k) = starRingEnd ℂ (g k)) :
    ∫ x : ℝ, (MeasureTheory.bochnerFourierInv g x).re ^ 2 = ∫ k : ℝ, ‖g k‖ ^ 2 := by
  let gHat : Lp (α := ℝ) ℂ 2 volume := hg₂.toLp g
  have hL : ‖(Lp.bochnerPlancherelEquiv ℝ ℂ).symm gHat‖ ^ 2 =
      ∫ x : ℝ, (MeasureTheory.bochnerFourierInv g x).re ^ 2 := by
    rw [lp_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_bochnerPlancherelEquiv_symm_toLp hg₂] with x hx
    rw [hx]
    conv_lhs =>
      rw [← ofReal_re_bochnerFourierInv_of_conj_symm hg hconj x, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
  have hR : ‖gHat‖ ^ 2 = ∫ k : ℝ, ‖g k‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral]
    exact integral_congr_ae (hg₂.coeFn_toLp.mono fun k hk ↦ by dsimp only; rw [hk])
  rw [← hL, (Lp.bochnerPlancherelEquiv ℝ ℂ).symm.norm_map gHat, hR]

end OneDFourier

/-! ### 2. Forward Fourier-Transform Reduction of the Grad and Euler PDEs -/

section ForwardPDEtoODE

/-- Three-component frequency-space vector `(p̂(t, k), û(t, k), σ̂(t, k))` formed by taking the
spatial 1D Bochner--Fourier transform of `(p, u, σ)`. -/
def gradFreqVecOfFunctions (p u σ : ℝ → ℝ → ℂ) (t k : ℝ) : Fin 3 → ℂ :=
  fun i ↦
    match i with
    | 0 => MeasureTheory.bochnerFourier (p t) k
    | 1 => MeasureTheory.bochnerFourier (u t) k
    | 2 => MeasureTheory.bochnerFourier (σ t) k

/-- Definitional formula for `gradFreqVecOfFunctions`. -/
theorem gradFreqVecOfFunctions_def (p u σ : ℝ → ℝ → ℂ) (t k : ℝ) :
    gradFreqVecOfFunctions p u σ t k = fun i ↦
      match i with
      | 0 => MeasureTheory.bochnerFourier (p t) k
      | 1 => MeasureTheory.bochnerFourier (u t) k
      | 2 => MeasureTheory.bochnerFourier (σ t) k := rfl

/-- Componentwise evaluation of `gradFreqVecOfFunctions`. -/
@[simp, grind =]
theorem gradFreqVecOfFunctions_apply (p u σ : ℝ → ℝ → ℂ) (t k : ℝ) (i : Fin 3) :
    gradFreqVecOfFunctions p u σ t k i =
      match i with
      | 0 => MeasureTheory.bochnerFourier (p t) k
      | 1 => MeasureTheory.bochnerFourier (u t) k
      | 2 => MeasureTheory.bochnerFourier (σ t) k := rfl

/-- Two-component Euler frequency-space vector `(p̂(t, k), û(t, k))` formed by taking the spatial
1D Bochner--Fourier transform of `(p, u)`. -/
def eulerFreqVecOfFunctions (p u : ℝ → ℝ → ℂ) (t k : ℝ) : Fin 2 → ℂ :=
  fun i ↦
    match i with
    | 0 => MeasureTheory.bochnerFourier (p t) k
    | 1 => MeasureTheory.bochnerFourier (u t) k

/-- Definitional formula for `eulerFreqVecOfFunctions`. -/
theorem eulerFreqVecOfFunctions_def (p u : ℝ → ℝ → ℂ) (t k : ℝ) :
    eulerFreqVecOfFunctions p u t k = fun i ↦
      match i with
      | 0 => MeasureTheory.bochnerFourier (p t) k
      | 1 => MeasureTheory.bochnerFourier (u t) k := rfl

/-- Componentwise evaluation of `eulerFreqVecOfFunctions`. -/
@[simp, grind =]
theorem eulerFreqVecOfFunctions_apply (p u : ℝ → ℝ → ℂ) (t k : ℝ) (i : Fin 2) :
    eulerFreqVecOfFunctions p u t k i =
      match i with
      | 0 => MeasureTheory.bochnerFourier (p t) k
      | 1 => MeasureTheory.bochnerFourier (u t) k := rfl

private lemma integrable_exp_neg_mul_I_mul {f : ℝ → ℂ} (hf : Integrable f) (k : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (-(x * k : ℂ) * Complex.I) * f x) := by
  have heq : (fun x : ℝ ↦ Complex.exp (-(x * k : ℂ) * Complex.I) * f x) =
      fun x : ℝ ↦ Complex.exp (((-(x * k) : ℝ) : ℂ) * Complex.I) * f x := by
    ext x; push_cast; ring_nf
  rw [heq]
  have hcont : Continuous (fun x : ℝ ↦ Complex.exp (((-(x * k) : ℝ) : ℂ) * Complex.I)) := by
    fun_prop
  refine hf.norm.mono' (hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Differentiating `t ↦ bochnerFourier (f t) k` under the integral sign given spatial
integrability and a locally uniform integrable domination bound on `∂_t f`. -/
theorem hasDerivAt_bochnerFourier_of_dominated {f ft : ℝ → ℝ → ℂ}
    (hf_int : ∀ t : ℝ, Integrable (f t)) (hft_int : ∀ t : ℝ, Integrable (ft t))
    (hderiv : ∀ t x : ℝ, HasDerivAt (fun s ↦ f s x) (ft t x) t)
    (hdom : ∀ t₀ : ℝ, ∃ s ∈ 𝓝 t₀, ∃ B : ℝ → ℝ, Integrable B ∧
      ∀ᵐ x : ℝ ∂volume, ∀ t ∈ s, ‖ft t x‖ ≤ B x)
    (t k : ℝ) :
    HasDerivAt (fun s ↦ MeasureTheory.bochnerFourier (f s) k)
      (MeasureTheory.bochnerFourier (ft t) k) t := by
  obtain ⟨s, hs, B, hB_int, hB⟩ := hdom t
  let F : ℝ → ℝ → ℂ := fun r x ↦ Complex.exp (-(x * k : ℂ) * Complex.I) * f r x
  let F' : ℝ → ℝ → ℂ := fun r x ↦ Complex.exp (-(x * k : ℂ) * Complex.I) * ft r x
  have hF_meas : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (F r) volume :=
    .of_forall fun r ↦ (integrable_exp_neg_mul_I_mul (hf_int r) k).aestronglyMeasurable
  have hF_int : Integrable (F t) volume := integrable_exp_neg_mul_I_mul (hf_int t) k
  have hF'_meas : AEStronglyMeasurable (F' t) volume :=
    (integrable_exp_neg_mul_I_mul (hft_int t) k).aestronglyMeasurable
  have hbound : ∀ᵐ x : ℝ ∂volume, ∀ r ∈ s, ‖F' r x‖ ≤ B x := by
    filter_upwards [hB] with x hx r hr
    dsimp only [F']
    rw [norm_mul, show -(x * k : ℂ) * Complex.I = ((-(x * k) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hx r hr
  have hdiff : ∀ᵐ x : ℝ ∂volume, ∀ r ∈ s, HasDerivAt (F · x) (F' r x) r :=
    .of_forall fun x r _ ↦ (hderiv r x).const_mul _
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    hbound hB_int hdiff).2
  have hfun : (fun r ↦ MeasureTheory.bochnerFourier (f r) k) =
      fun r ↦ ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) * ∫ x : ℝ, F r x :=
    funext fun r ↦ bochnerFourier_eq_integral (f r) k
  rw [hfun, bochnerFourier_eq_integral]
  exact hmain.const_mul (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)

private lemma bochnerFourier_const_mul (c : ℂ) (f : ℝ → ℂ) (k : ℝ) :
    MeasureTheory.bochnerFourier (fun x ↦ c * f x) k = c * MeasureTheory.bochnerFourier f k := by
  rw [bochnerFourier_eq_integral, bochnerFourier_eq_integral,
    show (fun x : ℝ ↦ Complex.exp (-(x * k : ℂ) * Complex.I) * (c * f x)) =
      fun x : ℝ ↦ c * (Complex.exp (-(x * k : ℂ) * Complex.I) * f x) from funext fun x ↦ by ring,
    integral_const_mul]
  ring

private lemma bochnerFourier_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (k : ℝ) :
    MeasureTheory.bochnerFourier (fun x ↦ f x - g x) k =
      MeasureTheory.bochnerFourier f k - MeasureTheory.bochnerFourier g k := by
  rw [bochnerFourier_eq_integral, bochnerFourier_eq_integral, bochnerFourier_eq_integral,
    show (fun x : ℝ ↦ Complex.exp (-(x * k : ℂ) * Complex.I) * (f x - g x)) =
      fun x : ℝ ↦ Complex.exp (-(x * k : ℂ) * Complex.I) * f x -
        Complex.exp (-(x * k : ℂ) * Complex.I) * g x from funext fun x ↦ by ring,
    integral_sub (integrable_exp_neg_mul_I_mul hf k) (integrable_exp_neg_mul_I_mul hg k)]
  ring

private lemma bochnerFourier_neg (f : ℝ → ℂ) (k : ℝ) :
    MeasureTheory.bochnerFourier (fun x ↦ -f x) k = -MeasureTheory.bochnerFourier f k := by
  rw [bochnerFourier_eq_integral, bochnerFourier_eq_integral,
    show (fun x : ℝ ↦ Complex.exp (-(x * k : ℂ) * Complex.I) * -f x) =
      fun x : ℝ ↦ -(Complex.exp (-(x * k : ℂ) * Complex.I) * f x) from funext fun x ↦ by ring,
    integral_neg]
  ring

/-- Forward Fourier-transform reduction of the complex linear Grad PDE to the frequency-space ODE:
if `(p, u, σ)` solves `IsComplexGradPDESolution ε p u σ` with spatial `L¹` integrability of the
fields and their `x`-derivatives and local integrable domination in `t`, then for every wave number
`k : ℝ`, `t ↦ gradFreqVecOfFunctions p u σ t k` solves `IsGradFreqODESolution ε k`. -/
theorem isGradFreqODESolution_of_isComplexGradPDESolution
    {ε : ℝ} {p u σ : ℝ → ℝ → ℂ}
    (hpde : IsComplexGradPDESolution ε p u σ)
    (hp_int : ∀ t : ℝ, Integrable (p t))
    (hu_int : ∀ t : ℝ, Integrable (u t))
    (hσ_int : ∀ t : ℝ, Integrable (σ t))
    (hpx_int : ∀ t : ℝ, Integrable (deriv (p t)))
    (hux_int : ∀ t : ℝ, Integrable (deriv (u t)))
    (hσx_int : ∀ t : ℝ, Integrable (deriv (σ t)))
    (hdom : ∀ t₀ : ℝ, ∃ s ∈ 𝓝 t₀, ∃ B : ℝ → ℝ, Integrable B ∧
      ∀ᵐ x : ℝ ∂volume, ∀ t ∈ s,
        ‖deriv (p t) x‖ ≤ B x ∧ ‖deriv (u t) x‖ ≤ B x ∧
          ‖deriv (σ t) x‖ ≤ B x ∧ ‖σ t x‖ ≤ B x)
    (k : ℝ) :
    IsGradFreqODESolution ε k (fun t ↦ gradFreqVecOfFunctions p u σ t k) := by
  rw [isGradFreqODESolution_def]
  rw [isComplexGradPDESolution_def] at hpde
  have hp_xderiv : ∀ t x : ℝ, HasDerivAt (p t) (deriv (p t) x) x := fun t x ↦ by
    obtain ⟨px, _, _, hpx, _⟩ := hpde t x; rwa [hpx.deriv]
  have hu_xderiv : ∀ t x : ℝ, HasDerivAt (u t) (deriv (u t) x) x := fun t x ↦ by
    obtain ⟨_, ux, _, _, hux, _⟩ := hpde t x; rwa [hux.deriv]
  have hσ_xderiv : ∀ t x : ℝ, HasDerivAt (σ t) (deriv (σ t) x) x := fun t x ↦ by
    obtain ⟨_, _, σx, _, _, hσx, _⟩ := hpde t x; rwa [hσx.deriv]
  let pt : ℝ → ℝ → ℂ := fun t x ↦ -(5 / 3 : ℂ) * deriv (u t) x
  let ut : ℝ → ℝ → ℂ := fun t x ↦ -deriv (p t) x - deriv (σ t) x
  let σt : ℝ → ℝ → ℂ := fun t x ↦ -(4 / 3 : ℂ) * deriv (u t) x - ((ε⁻¹ : ℝ) : ℂ) * σ t x
  have hpt_deriv : ∀ t x : ℝ, HasDerivAt (fun s ↦ p s x) (pt t x) t := fun t x ↦ by
    obtain ⟨_, _, _, _, hux, _, hpt, _⟩ := hpde t x
    simpa [pt, hux.deriv] using hpt
  have hut_deriv : ∀ t x : ℝ, HasDerivAt (fun s ↦ u s x) (ut t x) t := fun t x ↦ by
    obtain ⟨_, _, _, hpx, _, hσx, _, hut, _⟩ := hpde t x
    simpa [ut, hpx.deriv, hσx.deriv] using hut
  have hσt_deriv : ∀ t x : ℝ, HasDerivAt (fun s ↦ σ s x) (σt t x) t := fun t x ↦ by
    obtain ⟨_, _, _, _, hux, _, _, _, hσt⟩ := hpde t x
    simpa [σt, hux.deriv] using hσt
  have hpt_int : ∀ t : ℝ, Integrable (pt t) := fun t ↦ (hux_int t).const_mul _
  have hut_int : ∀ t : ℝ, Integrable (ut t) := fun t ↦ (hpx_int t).neg.sub (hσx_int t)
  have hσt_int : ∀ t : ℝ, Integrable (σt t) :=
    fun t ↦ ((hux_int t).const_mul _).sub ((hσ_int t).const_mul _)
  have hdom_p : ∀ t₀ : ℝ, ∃ s ∈ 𝓝 t₀, ∃ B : ℝ → ℝ, Integrable B ∧
      ∀ᵐ x : ℝ ∂volume, ∀ t ∈ s, ‖pt t x‖ ≤ B x := by
    intro t₀
    obtain ⟨s, hs, B, hB_int, hB⟩ := hdom t₀
    refine ⟨s, hs, fun x ↦ (5 / 3 : ℝ) * B x, hB_int.const_mul _, ?_⟩
    filter_upwards [hB] with x hx t ht
    dsimp only [pt]
    rw [norm_mul, show (‖-(5 / 3 : ℂ)‖ : ℝ) = 5 / 3 by norm_num]
    exact mul_le_mul_of_nonneg_left (hx t ht).2.1 (by norm_num)
  have hdom_u : ∀ t₀ : ℝ, ∃ s ∈ 𝓝 t₀, ∃ B : ℝ → ℝ, Integrable B ∧
      ∀ᵐ x : ℝ ∂volume, ∀ t ∈ s, ‖ut t x‖ ≤ B x := by
    intro t₀
    obtain ⟨s, hs, B, hB_int, hB⟩ := hdom t₀
    refine ⟨s, hs, fun x ↦ 2 * B x, hB_int.const_mul _, ?_⟩
    filter_upwards [hB] with x hx t ht
    dsimp only [ut]
    have hle := norm_sub_le (-deriv (p t) x) (deriv (σ t) x)
    rw [norm_neg] at hle
    linarith [(hx t ht).1, (hx t ht).2.2.1]
  have hdom_σ : ∀ t₀ : ℝ, ∃ s ∈ 𝓝 t₀, ∃ B : ℝ → ℝ, Integrable B ∧
      ∀ᵐ x : ℝ ∂volume, ∀ t ∈ s, ‖σt t x‖ ≤ B x := by
    intro t₀
    obtain ⟨s, hs, B, hB_int, hB⟩ := hdom t₀
    refine ⟨s, hs, fun x ↦ ((4 / 3 : ℝ) + |ε⁻¹|) * B x, hB_int.const_mul _, ?_⟩
    filter_upwards [hB] with x hx t ht
    dsimp only [σt]
    have hle := norm_sub_le (-(4 / 3 : ℂ) * deriv (u t) x) (((ε⁻¹ : ℝ) : ℂ) * σ t x)
    rw [norm_mul, norm_mul, show (‖-(4 / 3 : ℂ)‖ : ℝ) = 4 / 3 by norm_num,
      Complex.norm_real, Real.norm_eq_abs] at hle
    have h1 : (4 / 3 : ℝ) * ‖deriv (u t) x‖ ≤ (4 / 3 : ℝ) * B x :=
      mul_le_mul_of_nonneg_left (hx t ht).2.1 (by norm_num)
    have h2 : |ε⁻¹| * ‖σ t x‖ ≤ |ε⁻¹| * B x :=
      mul_le_mul_of_nonneg_left (hx t ht).2.2.2 (abs_nonneg _)
    linarith
  intro t
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · have hd := hasDerivAt_bochnerFourier_of_dominated hp_int hpt_int hpt_deriv hdom_p t k
    have hrhs : MeasureTheory.bochnerFourier (pt t) k =
        (gradMatrix ε k *ᵥ gradFreqVecOfFunctions p u σ t k) 0 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp only [gradMatrix_apply, gradFreqVecOfFunctions_apply, zero_mul, zero_add, add_zero]
      have hfu := bochnerFourier_hasDerivAt (hu_int t) (hu_xderiv t) (hux_int t) k
      dsimp only [pt]
      rw [bochnerFourier_const_mul, hfu]
      ring
    exact hrhs ▸ hd
  · have hd := hasDerivAt_bochnerFourier_of_dominated hu_int hut_int hut_deriv hdom_u t k
    have hrhs : MeasureTheory.bochnerFourier (ut t) k =
        (gradMatrix ε k *ᵥ gradFreqVecOfFunctions p u σ t k) 1 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp only [gradMatrix_apply, gradFreqVecOfFunctions_apply, zero_mul, add_zero]
      have hfp := bochnerFourier_hasDerivAt (hp_int t) (hp_xderiv t) (hpx_int t) k
      have hfσ := bochnerFourier_hasDerivAt (hσ_int t) (hσ_xderiv t) (hσx_int t) k
      dsimp only [ut]
      rw [bochnerFourier_sub ((hpx_int t).neg : Integrable (fun x ↦ -deriv (p t) x)) (hσx_int t),
        bochnerFourier_neg, hfp, hfσ]
      ring
    exact hrhs ▸ hd
  · have hd := hasDerivAt_bochnerFourier_of_dominated hσ_int hσt_int hσt_deriv hdom_σ t k
    have hrhs : MeasureTheory.bochnerFourier (σt t) k =
        (gradMatrix ε k *ᵥ gradFreqVecOfFunctions p u σ t k) 2 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp only [gradMatrix_apply, gradFreqVecOfFunctions_apply, zero_mul, zero_add]
      have hfu := bochnerFourier_hasDerivAt (hu_int t) (hu_xderiv t) (hux_int t) k
      dsimp only [σt]
      rw [bochnerFourier_sub ((hux_int t).const_mul _) ((hσ_int t).const_mul _),
        bochnerFourier_const_mul, bochnerFourier_const_mul, hfu]
      ring
    exact hrhs ▸ hd

private lemma deriv_ofReal_apply {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    deriv (fun y ↦ (f y : ℂ)) x = ((deriv f x : ℝ) : ℂ) :=
  (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).deriv

private lemma integrable_deriv_ofReal {f : ℝ → ℝ → ℝ}
    (hf_diff : ∀ t x : ℝ, DifferentiableAt ℝ (f t) x) (hf_int : ∀ t : ℝ, Integrable (deriv (f t)))
    (t : ℝ) :
    Integrable (deriv (fun x ↦ (f t x : ℂ))) := by
  rw [show deriv (fun x ↦ (f t x : ℂ)) = fun x ↦ ((deriv (f t) x : ℝ) : ℂ) from
    funext fun x ↦ deriv_ofReal_apply (hf_diff t x)]
  exact Complex.ofRealCLM.integrable_comp (hf_int t)

/-- Real-valued corollary of `isGradFreqODESolution_of_isComplexGradPDESolution`: if `(p, u, σ)`
solves `IsGradPDESolution ε p u σ` with spatial `L¹` integrability and local `t`-domination, then
the spatial Bochner--Fourier transform solves `IsGradFreqODESolution ε k` for every `k : ℝ`. -/
theorem isGradFreqODESolution_of_isGradPDESolution
    {ε : ℝ} {p u σ : ℝ → ℝ → ℝ} (hpde : IsGradPDESolution ε p u σ)
    (hp_int : ∀ t : ℝ, Integrable (p t)) (hu_int : ∀ t : ℝ, Integrable (u t))
    (hσ_int : ∀ t : ℝ, Integrable (σ t)) (hpx_int : ∀ t : ℝ, Integrable (deriv (p t)))
    (hux_int : ∀ t : ℝ, Integrable (deriv (u t))) (hσx_int : ∀ t : ℝ, Integrable (deriv (σ t)))
    (hdom : ∀ t₀ : ℝ, ∃ s ∈ 𝓝 t₀, ∃ B : ℝ → ℝ, Integrable B ∧
      ∀ᵐ x : ℝ ∂volume, ∀ t ∈ s,
        ‖deriv (p t) x‖ ≤ B x ∧ ‖deriv (u t) x‖ ≤ B x ∧
          ‖deriv (σ t) x‖ ≤ B x ∧ ‖σ t x‖ ≤ B x) (k : ℝ) :
    IsGradFreqODESolution ε k
      (fun t ↦ gradFreqVecOfFunctions
        (fun s x ↦ (p s x : ℂ)) (fun s x ↦ (u s x : ℂ)) (fun s x ↦ (σ s x : ℂ)) t k) := by
  have hpdeC := (isGradPDESolution_iff_ofReal ε p u σ).mp hpde
  rw [isGradPDESolution_def] at hpde
  have hp_diff : ∀ t x, DifferentiableAt ℝ (p t) x := fun t x ↦
    let ⟨_, _, _, h, _⟩ := hpde t x; h.differentiableAt
  have hu_diff : ∀ t x, DifferentiableAt ℝ (u t) x := fun t x ↦
    let ⟨_, _, _, _, h, _⟩ := hpde t x; h.differentiableAt
  have hσ_diff : ∀ t x, DifferentiableAt ℝ (σ t) x := fun t x ↦
    let ⟨_, _, _, _, _, h, _⟩ := hpde t x; h.differentiableAt
  refine isGradFreqODESolution_of_isComplexGradPDESolution hpdeC
    (fun t ↦ Complex.ofRealCLM.integrable_comp (hp_int t))
    (fun t ↦ Complex.ofRealCLM.integrable_comp (hu_int t))
    (fun t ↦ Complex.ofRealCLM.integrable_comp (hσ_int t))
    (integrable_deriv_ofReal hp_diff hpx_int) (integrable_deriv_ofReal hu_diff hux_int)
    (integrable_deriv_ofReal hσ_diff hσx_int) (fun t₀ ↦ ?_) k
  obtain ⟨s, hs, B, hB_int, hB⟩ := hdom t₀
  refine ⟨s, hs, B, hB_int, ?_⟩
  filter_upwards [hB] with x hx t ht
  rw [deriv_ofReal_apply (hp_diff t x), deriv_ofReal_apply (hu_diff t x),
    deriv_ofReal_apply (hσ_diff t x)]
  simpa [Complex.norm_real] using hx t ht

/-- Forward Fourier-transform reduction of the complex linear Euler PDE to the frequency-space
Euler ODE. -/
theorem isEulerFreqODESolution_of_isComplexEulerPDESolution
    {p u : ℝ → ℝ → ℂ} (hpde : IsComplexEulerPDESolution p u)
    (hp_int : ∀ t : ℝ, Integrable (p t)) (hu_int : ∀ t : ℝ, Integrable (u t))
    (hpx_int : ∀ t : ℝ, Integrable (deriv (p t))) (hux_int : ∀ t : ℝ, Integrable (deriv (u t)))
    (hdom : ∀ t₀ : ℝ, ∃ s ∈ 𝓝 t₀, ∃ B : ℝ → ℝ, Integrable B ∧
      ∀ᵐ x : ℝ ∂volume, ∀ t ∈ s, ‖deriv (p t) x‖ ≤ B x ∧ ‖deriv (u t) x‖ ≤ B x)
    (k : ℝ) :
    IsEulerFreqODESolution k (fun t ↦ eulerFreqVecOfFunctions p u t k) := by
  rw [isEulerFreqODESolution_def]
  rw [isComplexEulerPDESolution_def] at hpde
  have hp_xderiv : ∀ t x, HasDerivAt (p t) (deriv (p t) x) x := fun t x ↦
    let ⟨_, _, hpx, _⟩ := hpde t x; hpx.deriv ▸ hpx
  have hu_xderiv : ∀ t x, HasDerivAt (u t) (deriv (u t) x) x := fun t x ↦
    let ⟨_, _, _, hux, _⟩ := hpde t x; hux.deriv ▸ hux
  let pt : ℝ → ℝ → ℂ := fun t x ↦ -(5 / 3 : ℂ) * deriv (u t) x
  let ut : ℝ → ℝ → ℂ := fun t x ↦ -deriv (p t) x
  have hpt_deriv : ∀ t x, HasDerivAt (fun s ↦ p s x) (pt t x) t := fun t x ↦
    let ⟨_, _, _, hux, hpt, _⟩ := hpde t x; by simpa [pt, hux.deriv] using hpt
  have hut_deriv : ∀ t x, HasDerivAt (fun s ↦ u s x) (ut t x) t := fun t x ↦
    let ⟨_, _, hpx, _, _, hut⟩ := hpde t x; by simpa [ut, hpx.deriv] using hut
  have hdom_p : ∀ t₀, ∃ s ∈ 𝓝 t₀, ∃ B : ℝ → ℝ, Integrable B ∧
      ∀ᵐ x : ℝ ∂volume, ∀ t ∈ s, ‖pt t x‖ ≤ B x := fun t₀ ↦ by
    obtain ⟨s, hs, B, hB_int, hB⟩ := hdom t₀
    refine ⟨s, hs, fun x ↦ (5 / 3 : ℝ) * B x, hB_int.const_mul _, ?_⟩
    filter_upwards [hB] with x hx t ht
    dsimp only [pt]; rw [norm_mul, show (‖-(5 / 3 : ℂ)‖ : ℝ) = 5 / 3 by norm_num]
    exact mul_le_mul_of_nonneg_left (hx t ht).2 (by norm_num)
  have hdom_u : ∀ t₀, ∃ s ∈ 𝓝 t₀, ∃ B : ℝ → ℝ, Integrable B ∧
      ∀ᵐ x : ℝ ∂volume, ∀ t ∈ s, ‖ut t x‖ ≤ B x := fun t₀ ↦ by
    obtain ⟨s, hs, B, hB_int, hB⟩ := hdom t₀
    refine ⟨s, hs, B, hB_int, hB.mono fun x hx t ht ↦ ?_⟩
    dsimp only [ut]; rw [norm_neg]; exact (hx t ht).1
  intro t; rw [hasDerivAt_pi]; intro i; fin_cases i
  · have hd := hasDerivAt_bochnerFourier_of_dominated hp_int
      (fun t ↦ (hux_int t).const_mul _) hpt_deriv hdom_p t k
    have hrhs : MeasureTheory.bochnerFourier (pt t) k =
        (eulerMatrix k *ᵥ eulerFreqVecOfFunctions p u t k) 0 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp only [eulerMatrix_apply, eulerFreqVecOfFunctions_apply, zero_mul, zero_add]
      rw [show pt t = fun x ↦ -(5 / 3 : ℂ) * deriv (u t) x from rfl,
        bochnerFourier_const_mul, bochnerFourier_hasDerivAt (hu_int t) (hu_xderiv t) (hux_int t) k]
      ring
    exact hrhs ▸ hd
  · have hd := hasDerivAt_bochnerFourier_of_dominated hu_int
      (fun t ↦ (hpx_int t).neg) hut_deriv hdom_u t k
    have hrhs : MeasureTheory.bochnerFourier (ut t) k =
        (eulerMatrix k *ᵥ eulerFreqVecOfFunctions p u t k) 1 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp only [eulerMatrix_apply, eulerFreqVecOfFunctions_apply, zero_mul, add_zero]
      rw [show ut t = fun x ↦ -deriv (p t) x from rfl,
        bochnerFourier_neg, bochnerFourier_hasDerivAt (hp_int t) (hp_xderiv t) (hpx_int t) k]
      ring
    exact hrhs ▸ hd

/-- Real-valued corollary of `isEulerFreqODESolution_of_isComplexEulerPDESolution`. -/
theorem isEulerFreqODESolution_of_isEulerPDESolution
    {p u : ℝ → ℝ → ℝ} (hpde : IsEulerPDESolution p u)
    (hp_int : ∀ t : ℝ, Integrable (p t)) (hu_int : ∀ t : ℝ, Integrable (u t))
    (hpx_int : ∀ t : ℝ, Integrable (deriv (p t))) (hux_int : ∀ t : ℝ, Integrable (deriv (u t)))
    (hdom : ∀ t₀ : ℝ, ∃ s ∈ 𝓝 t₀, ∃ B : ℝ → ℝ, Integrable B ∧
      ∀ᵐ x : ℝ ∂volume, ∀ t ∈ s, ‖deriv (p t) x‖ ≤ B x ∧ ‖deriv (u t) x‖ ≤ B x)
    (k : ℝ) :
    IsEulerFreqODESolution k
      (fun t ↦ eulerFreqVecOfFunctions
        (fun s x ↦ (p s x : ℂ)) (fun s x ↦ (u s x : ℂ)) t k) := by
  rw [isEulerPDESolution_def] at hpde
  have hp_diff : ∀ t x, DifferentiableAt ℝ (p t) x := fun t x ↦
    let ⟨_, _, h, _⟩ := hpde t x; h.differentiableAt
  have hu_diff : ∀ t x, DifferentiableAt ℝ (u t) x := fun t x ↦
    let ⟨_, _, _, h, _⟩ := hpde t x; h.differentiableAt
  have hpdeC : IsComplexEulerPDESolution
      (fun s x ↦ (p s x : ℂ)) (fun s x ↦ (u s x : ℂ)) := by
    rw [isComplexEulerPDESolution_def]
    intro t x
    obtain ⟨px, ux, hpx, hux, hpt, hut⟩ := hpde t x
    refine ⟨px, ux, Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hpx,
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hux, ?_, ?_⟩
    · simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hpt
    · simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hut
  refine isEulerFreqODESolution_of_isComplexEulerPDESolution hpdeC
    (fun t ↦ Complex.ofRealCLM.integrable_comp (hp_int t))
    (fun t ↦ Complex.ofRealCLM.integrable_comp (hu_int t))
    (integrable_deriv_ofReal hp_diff hpx_int) (integrable_deriv_ofReal hu_diff hux_int)
    (fun t₀ ↦ ?_) k
  obtain ⟨s, hs, B, hB_int, hB⟩ := hdom t₀
  refine ⟨s, hs, B, hB_int, ?_⟩
  filter_upwards [hB] with x hx t ht
  rw [deriv_ofReal_apply (hp_diff t x), deriv_ofReal_apply (hu_diff t x)]
  simpa [Complex.norm_real] using hx t ht

end ForwardPDEtoODE


end Papers.arxiv_2508_17370
