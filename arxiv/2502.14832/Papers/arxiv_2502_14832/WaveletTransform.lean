module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akira Lee, Shinya Moritoh,
   "Pandey-Upadhyay's wavelet transform and microlocal Sobolev singularities of functions",
   arXiv:2502.14832, https://arxiv.org/abs/2502.14832. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.Microlocal.AngularFourier
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.L2Multiplier

/-!
# Pandey-Upadhyay's Continuous Wavelet Transform

Formalizes the Section 1 definitions and frequency-side identities of Akira Lee and Shinya Moritoh,
*Pandey-Upadhyay's wavelet transform and microlocal Sobolev singularities of functions*
(`arXiv:2502.14832v1`):

* Pandey–Upadhyay's wavelet transform `waveletTransform ψ f x ξ` on `ℝⁿ × (ℝ \ {0})ⁿ`;
* Admissibility constant `admissibilityConst ψ` and its positivity/finiteness on nontrivial
  Schwartz wavelets whose angular Fourier transform is supported in `[1/2, 2]ⁿ`;
* Fourier-transform formula `(W_ψ f(·, ξ))^ (τ) = f^(τ) * star (ψ^(ξ₁⁻¹ τ₁, ..., ξₙ⁻¹ τₙ))`
  and frequency support in `∏ i, [(1/2) ξᵢ, 2 ξᵢ]` (`Icc` / `uIcc`);
* Parseval slice pairing against wavelet atoms (`integral_lp_mul_waveletAtom`);
* Explicit non-degenerate `ℂ`-valued Schwartz admissibility witness in every dimension `n ≥ 1`.

## Main declarations

* `Papers.«arxiv-2502.14832».waveletTransform`: Pandey–Upadhyay's wavelet transform `W_ψ f x ξ`.
* `Papers.«arxiv-2502.14832».admissibilityConst`: admissibility constant `C_ψ`.
* `Papers.«arxiv-2502.14832».waveletCube`: unit frequency box `[1/2, 2]ⁿ`.
* `Papers.«arxiv-2502.14832».waveletFrequencyBox`: dilated frequency box
  `∏ i, [(1/2) ξᵢ, 2 ξᵢ]`.
* `Papers.«arxiv-2502.14832».angularFourierEuclidean_waveletTransform`,
  `Papers.«arxiv-2502.14832».unnormalizedFourierLp_waveletTransform_ae`:
  frequency identity for `W_ψ f(·, ξ)`.
* `Papers.«arxiv-2502.14832».angularFourierEuclidean_waveletTransform_eq_zero_of_not_mem`,
  `Papers.«arxiv-2502.14832».unnormalizedFourierLp_waveletTransform_ae_zero_of_not_mem`: frequency
  support vanishing outside `waveletFrequencyBox ξ`.
* `Papers.«arxiv-2502.14832».integral_lp_mul_waveletAtom`: Parseval slice pairing on `L²`.
* `Papers.«arxiv-2502.14832».exists_admissible_wavelet`: explicit non-degenerate Schwartz wavelet
  in `[1/2, 2]ⁿ` with `0 < C_ψ < ∞` for all `n`.

## Source correspondence

* `CA_Lee_Moritoh.tex`:
  * Section 1 (`155–209`): `W_ψ f`, admissibility `C_ψ`, frequency formula, and support in
    `∏ i, [(1/2) ξᵢ, 2 ξᵢ]`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped Convolution ENNReal FourierTransform InnerProductSpace Real RealInnerProductSpace
  SchwartzMap

namespace Papers.arxiv_2502_14832

/-! ### Wavelet Transform, Boxes, and Admissibility Constant -/

/-- The standard wavelet Fourier-support cube `[1/2, 2]ⁿ` inside `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def waveletCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  WithLp.ofLp ⁻¹' Set.univ.pi fun _ : Fin n ↦ Set.Icc (1 / 2 : ℝ) 2

/-- Definitional equation for `waveletCube`. -/
theorem waveletCube_def (n : ℕ) :
    waveletCube n = WithLp.ofLp ⁻¹' Set.univ.pi fun _ : Fin n ↦ Set.Icc (1 / 2 : ℝ) 2 := rfl

/-- Membership characterization for `waveletCube`. -/
@[simp, grind =]
theorem mem_waveletCube {n : ℕ} {ω : EuclideanSpace ℝ (Fin n)} :
    ω ∈ waveletCube n ↔ ∀ i : Fin n, (1 / 2 : ℝ) ≤ ω i ∧ ω i ≤ 2 := by
  simp only [waveletCube, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc]

/-- The dilated rectangular parallelepiped `∏ i, [(1/2) ξᵢ, 2 ξᵢ]` in frequency space,
expressed using `Set.uIcc` so negative coordinates `ξᵢ < 0` are handled uniformly alongside
positive coordinates `ξᵢ > 0`. -/
@[expose] def waveletFrequencyBox {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  WithLp.ofLp ⁻¹' Set.univ.pi fun i : Fin n ↦ Set.uIcc ((1 / 2 : ℝ) * ξ i) (2 * ξ i)

/-- Definitional equation for `waveletFrequencyBox`. -/
theorem waveletFrequencyBox_def {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    waveletFrequencyBox ξ =
      WithLp.ofLp ⁻¹' Set.univ.pi fun i : Fin n ↦ Set.uIcc ((1 / 2 : ℝ) * ξ i) (2 * ξ i) := rfl

/-- Membership characterization for `waveletFrequencyBox`. -/
@[simp, grind =]
theorem mem_waveletFrequencyBox {n : ℕ} {ξ τ : EuclideanSpace ℝ (Fin n)} :
    τ ∈ waveletFrequencyBox ξ ↔ ∀ i : Fin n, τ i ∈ Set.uIcc ((1 / 2 : ℝ) * ξ i) (2 * ξ i) := by
  simp only [waveletFrequencyBox, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]

/-- Pandey–Upadhyay's continuous wavelet transform `W_ψ f(x, ξ)`:
`∫ t, f t * |∏ i, ξ i| * star (ψ (ξ₁ (t₁ - x₁), ..., ξₙ (tₙ - xₙ)))`. -/
@[expose] def waveletTransform {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (x ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ t, f t * ((|∏ i : Fin n, ξ i| : ℝ) : ℂ) *
    star (ψ (WithLp.toLp 2 fun i : Fin n ↦ ξ i * (t i - x i)))

/-- Definitional equation for `waveletTransform`. -/
theorem waveletTransform_def {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (x ξ : EuclideanSpace ℝ (Fin n)) :
    waveletTransform ψ f x ξ =
      ∫ t, f t * ((|∏ i : Fin n, ξ i| : ℝ) : ℂ) *
        star (ψ (WithLp.toLp 2 fun i : Fin n ↦ ξ i * (t i - x i))) := rfl

/-- Admissibility constant
`C_ψ = ∫ ω, ‖angularFourierEuclidean ψ ω‖^2 * |∏ i, ω i|⁻¹` of a wavelet `ψ`. -/
@[expose] def admissibilityConst {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : ℝ :=
  ∫ ω : EuclideanSpace ℝ (Fin n),
    ‖MeasureTheory.angularFourierEuclidean ψ ω‖ ^ 2 * |∏ i : Fin n, ω i|⁻¹

/-- Definitional equation for `admissibilityConst`. -/
theorem admissibilityConst_def {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    admissibilityConst ψ =
      ∫ ω : EuclideanSpace ℝ (Fin n),
        ‖MeasureTheory.angularFourierEuclidean ψ ω‖ ^ 2 * |∏ i : Fin n, ω i|⁻¹ := rfl

/-- A Schwartz wavelet `ψ` is admissible with `[1/2, 2]ⁿ` frequency support if
`tsupport (angularFourierEuclidean ψ) ⊆ [1/2, 2]ⁿ` and `ψ ≠ 0`. -/
@[expose] def IsBoxSupportedWavelet {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : Prop :=
  tsupport (MeasureTheory.angularFourierEuclidean ψ) ⊆ waveletCube n ∧ ψ ≠ 0

/-- Definitional equation for `IsBoxSupportedWavelet`. -/
theorem isBoxSupportedWavelet_def {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    IsBoxSupportedWavelet ψ =
      (tsupport (MeasureTheory.angularFourierEuclidean ψ) ⊆ waveletCube n ∧ ψ ≠ 0) := rfl

/-- Characterization of `IsBoxSupportedWavelet`. -/
@[simp, grind =]
theorem isBoxSupportedWavelet_iff {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    IsBoxSupportedWavelet ψ ↔
      tsupport (MeasureTheory.angularFourierEuclidean ψ) ⊆ waveletCube n ∧ ψ ≠ 0 := Iff.rfl

/-! ### Coordinate-Dilation Helper Wavelets -/

private def coordScaleCLE {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (hξ : ∀ i, ξ i ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearEquiv :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ ξ i * x i
      invFun := fun y ↦ WithLp.toLp 2 fun i ↦ (ξ i)⁻¹ * y i
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun c x ↦ by ext i; simp; ring
      left_inv := fun x ↦ by ext i; simp [inv_mul_cancel_left₀ (hξ i)]
      right_inv := fun y ↦ by ext i; simp [mul_inv_cancel_left₀ (hξ i)] }
  continuous_toFun := by
    apply (PiLp.continuous_toLp 2 fun _ : Fin n ↦ ℝ).comp
    refine continuous_pi fun i ↦ continuous_const.mul (PiLp.continuous_apply 2 _ i)
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 fun _ : Fin n ↦ ℝ).comp
    refine continuous_pi fun i ↦ continuous_const.mul (PiLp.continuous_apply 2 _ i)

private def coordWavelet {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (ξ : EuclideanSpace ℝ (Fin n)) (hξ : ∀ i, ξ i ≠ 0) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  ((|∏ i : Fin n, ξ i| : ℝ) : ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (coordScaleCLE ξ hξ) ψ

@[simp]
private theorem coe_coordWavelet {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (ξ : EuclideanSpace ℝ (Fin n)) (hξ : ∀ i, ξ i ≠ 0) (t : EuclideanSpace ℝ (Fin n)) :
    coordWavelet ψ ξ hξ t =
      ((|∏ i : Fin n, ξ i| : ℝ) : ℂ) * ψ (WithLp.toLp 2 fun i : Fin n ↦ ξ i * t i) := rfl

private theorem angularFourierEuclidean_coordWavelet {n : ℕ}
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (ξ : EuclideanSpace ℝ (Fin n)) (hξ : ∀ i, ξ i ≠ 0)
    (τ : EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.angularFourierEuclidean (coordWavelet ψ ξ hξ) τ =
      MeasureTheory.angularFourierEuclidean ψ (WithLp.toLp 2 fun i ↦ (ξ i)⁻¹ * τ i) := by
  have hfn : (coordWavelet ψ ξ hξ : EuclideanSpace ℝ (Fin n) → ℂ) =
      fun x ↦ ((|∏ i : Fin n, ξ i| : ℝ) : ℂ) *
        ψ (WithLp.toLp 2 fun i ↦ (ξ i) * x i) := by
    ext x
    simp
  rw [hfn]
  exact MeasureTheory.angularFourierEuclidean_comp_coordMul ψ (fun i ↦ ξ i) hξ τ

private def starSchwartz {n : ℕ} (σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.postcompCLM (Complex.conjCLE.toContinuousLinearMap) σ

@[simp]
private theorem coe_starSchwartz {n : ℕ} (σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    starSchwartz σ x = star (σ x) := rfl

private theorem starSchwartz_flip_angularFourierEuclidean {n : ℕ}
    (σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (τ : EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.angularFourierEuclidean (fun x ↦ star (σ (-x))) τ =
      star (MeasureTheory.angularFourierEuclidean σ τ) := by
  rw [MeasureTheory.angularFourierEuclidean_apply, MeasureTheory.angularFourierEuclidean_apply,
    RCLike.star_def, ← integral_conj]
  have hneg : (∫ x, (starRingEnd ℂ) (σ (-x)) * Complex.exp (-Complex.I * ⟪x, τ⟫_ℝ)) =
      ∫ y, (starRingEnd ℂ) (σ y) * Complex.exp (-Complex.I * ⟪-y, τ⟫_ℝ) := by
    simpa only [neg_neg] using integral_neg_eq_self
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        (starRingEnd ℂ) (σ y) * Complex.exp (-Complex.I * ⟪-y, τ⟫_ℝ)) (μ := volume)
  change (∫ x, (starRingEnd ℂ) (σ (-x)) * Complex.exp (-Complex.I * ⟪x, τ⟫_ℝ)) =
      ∫ x, (starRingEnd ℂ) (σ x * Complex.exp (-Complex.I * ⟪x, τ⟫_ℝ))
  rw [hneg]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  have hinner : ⟪-y, τ⟫_ℝ = -⟪y, τ⟫_ℝ := inner_neg_left y τ
  rw [hinner, Complex.ofReal_neg, neg_mul_neg, map_mul, ← Complex.exp_conj]
  simp [Complex.conj_I, Complex.conj_ofReal]

/-! ### Admissibility Constant Positivity & Finiteness -/

/-- For any admissible wavelet `ψ` with `tsupport (angularFourierEuclidean ψ) ⊆ [1/2, 2]ⁿ` and
`ψ ≠ 0`, the admissibility constant `admissibilityConst ψ` is finite, strictly positive, and the
admissibility integrand is integrable. -/
theorem IsBoxSupportedWavelet.integrable_admissibility {n : ℕ}
    {ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} (hψ : IsBoxSupportedWavelet ψ) :
    Integrable (fun ω : EuclideanSpace ℝ (Fin n) ↦
      ‖MeasureTheory.angularFourierEuclidean ψ ω‖ ^ 2 * |∏ i : Fin n, ω i|⁻¹) := by
  let σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    SchwartzMap.unnormalizedFourierCLE (EuclideanSpace ℝ (Fin n)) ℂ ψ
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun ω ↦ ‖σ ω‖ ^ 2
  have hg_cont : Continuous g := σ.continuous.norm.pow 2
  have hg_int : Integrable g := (σ.memLp 2).integrable_norm_pow two_ne_zero
  have hfeq : (fun ω : EuclideanSpace ℝ (Fin n) ↦
      ‖MeasureTheory.angularFourierEuclidean ψ ω‖ ^ 2 * |∏ i : Fin n, ω i|⁻¹) =
      fun ω ↦ g ω * |∏ i : Fin n, ω i|⁻¹ := by
    ext ω
    dsimp only [g, σ]
    rw [SchwartzMap.coeFn_unnormalizedFourierCLE,
      ← MeasureTheory.angularFourierEuclidean_eq_unnormalizedFourier]
  rw [hfeq]
  refine (hg_int.const_mul (2 ^ n)).mono' ?_ (.of_forall fun ω ↦ ?_)
  · have hprod_cont : Continuous (fun ω : EuclideanSpace ℝ (Fin n) ↦ ∏ i : Fin n, ω i) := by
      fun_prop
    exact hg_cont.aestronglyMeasurable.mul hprod_cont.abs.measurable.inv.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    by_cases hω : ω ∈ waveletCube n
    · rw [mem_waveletCube] at hω
      have hprod_lb : (1 / 2 : ℝ) ^ n ≤ |∏ i : Fin n, ω i| := by
        have hpos : ∀ i : Fin n, (1 / 2 : ℝ) ≤ |ω i| := fun i ↦ by
          rw [abs_of_nonneg (by linarith [(hω i).1])]
          exact (hω i).1
        rw [Finset.abs_prod]
        calc (1 / 2 : ℝ) ^ n = ∏ _i : Fin n, (1 / 2 : ℝ) := by simp
          _ ≤ ∏ i : Fin n, |ω i| := Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun i _ ↦ hpos i
      have hinv : |∏ i : Fin n, ω i|⁻¹ ≤ (2 : ℝ) ^ n := by
        calc |∏ i : Fin n, ω i|⁻¹ ≤ ((1 / 2 : ℝ) ^ n)⁻¹ :=
              inv_anti₀ (by positivity) hprod_lb
          _ = 2 ^ n := by rw [← inv_pow]; norm_num
      calc g ω * |∏ i : Fin n, ω i|⁻¹
          ≤ g ω * (2 ^ n) := by gcongr
        _ = 2 ^ n * g ω := by ring
    · have hzero : MeasureTheory.angularFourierEuclidean ψ ω = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hmem ↦ hω (hψ.1 hmem))
      have hgz : g ω = 0 := by
        dsimp only [g, σ]
        rw [SchwartzMap.coeFn_unnormalizedFourierCLE,
          ← MeasureTheory.angularFourierEuclidean_eq_unnormalizedFourier, hzero, norm_zero, sq,
          mul_zero]
      simp [hgz]

/-- Positivity `0 < admissibilityConst ψ` for any nonzero box-supported Schwartz wavelet `ψ`. -/
theorem IsBoxSupportedWavelet.admissibilityConst_pos {n : ℕ}
    {ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} (hψ : IsBoxSupportedWavelet ψ) :
    0 < admissibilityConst ψ := by
  let σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    SchwartzMap.unnormalizedFourierCLE (EuclideanSpace ℝ (Fin n)) ℂ ψ
  have hσ_ne : σ ≠ 0 := by
    intro h0
    exact hψ.2 ((SchwartzMap.unnormalizedFourierCLE (EuclideanSpace ℝ (Fin n)) ℂ).injective
      (by simpa [σ] using h0))
  obtain ⟨ω₀, hω₀⟩ : ∃ ω₀, σ ω₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hσ_ne (by ext ω; exact h ω)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun ω ↦ ‖σ ω‖ ^ 2
  have hg_cont : Continuous g := σ.continuous.norm.pow 2
  have hg_int : Integrable g := (σ.memLp 2).integrable_norm_pow two_ne_zero
  have hg_pos : 0 < ∫ ω, g ω := by
    refine (integral_pos_iff_support_of_nonneg (fun ω ↦ sq_nonneg _) hg_int).2 ?_
    have hgω₀ : 0 < g ω₀ := sq_pos_of_pos (norm_pos_iff.2 hω₀)
    have hopen : IsOpen {ω | 0 < g ω} := isOpen_lt continuous_const hg_cont
    have hpos_meas : 0 < volume {ω | 0 < g ω} :=
      hopen.measure_pos volume ⟨ω₀, hgω₀⟩
    have hsub : {ω | 0 < g ω} ⊆ Function.support g := fun ω hω ↦ hω.ne'
    exact hpos_meas.trans_le (measure_mono hsub)
  have hbound : ∀ ω : EuclideanSpace ℝ (Fin n),
      (2 : ℝ)⁻¹ ^ n * g ω ≤
        ‖MeasureTheory.angularFourierEuclidean ψ ω‖ ^ 2 * |∏ i : Fin n, ω i|⁻¹ := by
    intro ω
    by_cases hω : ω ∈ waveletCube n
    · rw [mem_waveletCube] at hω
      have hprod_ub : |∏ i : Fin n, ω i| ≤ (2 : ℝ) ^ n := by
        have hpos : ∀ i : Fin n, |ω i| ≤ 2 := fun i ↦ by
          rw [abs_of_nonneg (by linarith [(hω i).1])]
          exact (hω i).2
        rw [Finset.abs_prod]
        calc ∏ i : Fin n, |ω i| ≤ ∏ _i : Fin n, (2 : ℝ) :=
              Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ hpos i
          _ = 2 ^ n := by simp
      have hprod_pos : 0 < |∏ i : Fin n, ω i| := by
        rw [abs_pos, Finset.prod_ne_zero_iff]
        intro i _
        linarith [(hω i).1]
      have hinv : (2 : ℝ)⁻¹ ^ n ≤ |∏ i : Fin n, ω i|⁻¹ := by
        rw [inv_pow]
        exact inv_anti₀ hprod_pos hprod_ub
      have hgeq : g ω = ‖MeasureTheory.angularFourierEuclidean ψ ω‖ ^ 2 := by
        dsimp only [g, σ]
        rw [SchwartzMap.coeFn_unnormalizedFourierCLE,
          ← MeasureTheory.angularFourierEuclidean_eq_unnormalizedFourier]
      rw [← hgeq]
      calc (2 : ℝ)⁻¹ ^ n * g ω = g ω * (2 : ℝ)⁻¹ ^ n := by ring
        _ ≤ g ω * |∏ i : Fin n, ω i|⁻¹ := by gcongr
    · have hzero : MeasureTheory.angularFourierEuclidean ψ ω = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hmem ↦ hω (hψ.1 hmem))
      have hgz : g ω = 0 := by
        dsimp only [g, σ]
        rw [SchwartzMap.coeFn_unnormalizedFourierCLE,
          ← MeasureTheory.angularFourierEuclidean_eq_unnormalizedFourier, hzero, norm_zero, sq,
          mul_zero]
      rw [hgz, hzero, norm_zero, zero_pow two_ne_zero, zero_mul, mul_zero]
  have hint_const : Integrable (fun ω ↦ (2 : ℝ)⁻¹ ^ n * g ω) := hg_int.const_mul _
  have hint_adm := hψ.integrable_admissibility
  have hmono := integral_mono hint_const hint_adm hbound
  rw [integral_const_mul] at hmono
  exact lt_of_lt_of_le (mul_pos (pow_pos (by norm_num) n) hg_pos) hmono

/-! ### Frequency Formula, Box Support, Plancherel, and Inversion -/

/-- Convolution representation `x ↦ W_ψ f x ξ` for `ξ ∈ (ℝ \ {0})ⁿ`. -/
private theorem waveletTransform_eq_convolution {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (f : EuclideanSpace ℝ (Fin n) → ℂ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ∀ i, ξ i ≠ 0) :
    (fun x ↦ waveletTransform ψ f x ξ) =
      f ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun y ↦ star (coordWavelet ψ ξ hξ (-y))) := by
  ext x
  rw [waveletTransform_def, MeasureTheory.convolution_def]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have hneg : -(x - t) = t - x := by abel
  have hsub : (fun i : Fin n ↦ ξ i * (t - x) i) = fun i ↦ ξ i * (t i - x i) := by
    ext i
    simp
  have hcoe : coordWavelet ψ ξ hξ (t - x) = ((|∏ i : Fin n, ξ i| : ℝ) : ℂ) *
      ψ (WithLp.toLp 2 fun i : Fin n ↦ ξ i * (t i - x i)) := by
    rw [coe_coordWavelet, hsub]
  simp only [ContinuousLinearMap.mul_apply', hneg, hcoe, star_mul, Complex.star_def,
    Complex.conj_ofReal]
  ring

/-- For any Schwartz `ψ`, `f ∈ L²(ℝⁿ)`, and `ξ ∈ (ℝ \ {0})ⁿ`, `x ↦ W_ψ f x ξ` lies in `L²(ℝⁿ)`. -/
theorem waveletTransform_memLp {n : ℕ}
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf₂ : MemLp f 2)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ∀ i, ξ i ≠ 0) :
    MemLp (fun x ↦ waveletTransform ψ f x ξ) 2 := by
  let ψξ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := coordWavelet ψ ξ hξ
  let k : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦ star (ψξ (-y))
  have hk_int : Integrable k := by
    change Integrable (fun y ↦ (starSchwartz ψξ) (-y))
    exact (starSchwartz ψξ).integrable.comp_neg
  have hconv : (fun x ↦ waveletTransform ψ f x ξ) =
      k ⋆[ContinuousLinearMap.mul ℂ ℂ] f := by
    ext x
    have heq := congrFun (waveletTransform_eq_convolution ψ f hξ) x
    rw [heq, MeasureTheory.convolution_eq_swap]
    simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    ring
  rw [hconv]
  have hbound := MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.mul ℂ ℂ)
    hk_int.aestronglyMeasurable hf₂.aestronglyMeasurable (p := 2) (by norm_num)
  rw [MeasureTheory.memLp_iff]
  exact hbound.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top eNorm_lt_top (memLp_one_iff_integrable.2 hk_int).eLpNorm_lt_top)
    hf₂.eLpNorm_lt_top)

/-- **Wavelet transform linearity in `f` (additivity).** -/
theorem waveletTransform_add {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (x : EuclideanSpace ℝ (Fin n)) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ∀ i, ξ i ≠ 0) :
    waveletTransform ψ (f + g : EuclideanSpace ℝ (Fin n) → ℂ) x ξ =
      waveletTransform ψ f x ξ + waveletTransform ψ g x ξ := by
  let Φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (coordScaleCLE ξ hξ) ψ
  have hint : ∀ u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      Integrable (fun t : EuclideanSpace ℝ (Fin n) ↦
        u t * ((|∏ i : Fin n, ξ i| : ℝ) : ℂ) *
          star (ψ (WithLp.toLp 2 fun i : Fin n ↦ ξ i * (t i - x i)))) := fun u ↦ by
    let Φx : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
      ((|∏ i : Fin n, ξ i| : ℝ) : ℂ) • starSchwartz ((SchwartzMap.compSubConstCLM ℂ x) Φ)
    have hmem : MemLp (fun t ↦ Φx t) 2 := Φx.memLp 2
    have hprod := (Lp.memLp u).integrable_mul hmem
    refine hprod.congr (.of_forall fun t ↦ ?_)
    dsimp only [Φx, Φ]
    simp only [Pi.mul_apply, smul_apply, smul_eq_mul, coe_starSchwartz,
      SchwartzMap.compSubConstCLM_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
      Function.comp_apply]
    have hsub : coordScaleCLE ξ hξ (t - x) =
        WithLp.toLp 2 fun i : Fin n ↦ ξ i * (t i - x i) := by
      ext i
      rfl
    rw [hsub, mul_assoc]
  rw [waveletTransform_def, waveletTransform_def, waveletTransform_def,
    ← integral_add (hint f) (hint g)]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only [Pi.add_apply]
  ring

/-- **Wavelet transform scalar linearity in `f`.** -/
theorem waveletTransform_smul {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (c : ℂ) (f : EuclideanSpace ℝ (Fin n) → ℂ) (x ξ : EuclideanSpace ℝ (Fin n)) :
    waveletTransform ψ (c • f) x ξ = c * waveletTransform ψ f x ξ := by
  rw [waveletTransform_def, waveletTransform_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **Almost-everywhere invariance** of `waveletTransform` in `f`. -/
theorem waveletTransform_congr_ae {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {f g : EuclideanSpace ℝ (Fin n) → ℂ} (hfg : f =ᵐ[volume] g)
    (x ξ : EuclideanSpace ℝ (Fin n)) :
    waveletTransform ψ f x ξ = waveletTransform ψ g x ξ := by
  rw [waveletTransform_def, waveletTransform_def]
  refine integral_congr_ae ?_
  filter_upwards [hfg] with t ht
  rw [ht]

/-- **Section 1 frequency-side formula** for `f ∈ L¹`:
`angularFourierEuclidean (fun x ↦ W_ψ f x ξ) τ =
  angularFourierEuclidean f τ *
    star (angularFourierEuclidean ψ (ξ₁⁻¹ τ₁, ..., ξₙ⁻¹ τₙ))`. -/
theorem angularFourierEuclidean_waveletTransform {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ∀ i, ξ i ≠ 0) (τ : EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.angularFourierEuclidean (fun x ↦ waveletTransform ψ f x ξ) τ =
      MeasureTheory.angularFourierEuclidean f τ *
        star (MeasureTheory.angularFourierEuclidean ψ
          (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)) := by
  let ψξ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := coordWavelet ψ ξ hξ
  let k : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦ star (ψξ (-y))
  have hk_int : Integrable k := by
    change Integrable (fun y ↦ (starSchwartz ψξ) (-y))
    exact (starSchwartz ψξ).integrable.comp_neg
  have hW_eq : (fun x ↦ waveletTransform ψ f x ξ) = f ⋆[ContinuousLinearMap.mul ℂ ℂ] k :=
    waveletTransform_eq_convolution ψ f hξ
  rw [hW_eq, MeasureTheory.angularFourierEuclidean_eq_fourier,
    Real.fourier_bilin_convolution_eq (ContinuousLinearMap.mul ℂ ℂ) hf hk_int]
  change 𝓕 f ((2 * Real.pi)⁻¹ • τ) * 𝓕 k ((2 * Real.pi)⁻¹ • τ) = _
  rw [← MeasureTheory.angularFourierEuclidean_eq_fourier,
    ← MeasureTheory.angularFourierEuclidean_eq_fourier]
  congr 1
  change MeasureTheory.angularFourierEuclidean (fun x ↦ star (ψξ (-x))) τ = _
  rw [starSchwartz_flip_angularFourierEuclidean ψξ τ, angularFourierEuclidean_coordWavelet]

private theorem coeFn_unnormalizedFourierLp_eq_fourier {n : ℕ}
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ⇑(MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ g) =ᵐ[volume]
      fun τ ↦ ⇑((MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ) g)
        ((2 * Real.pi)⁻¹ • τ) := by
  have h1 := MeasureTheory.coeFn_unnormalizedFourierLp g
  have h2 := MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv
    (E := EuclideanSpace ℝ (Fin n)) (H := ℂ) (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne')
    ((MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ) g)
  filter_upwards [h1, h2] with τ hτ1 hτ2
  rw [hτ1, MeasureTheory.Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
  change ((2 * Real.pi) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2) : ℝ) •
      (⇑(MeasureTheory.Lp.dilateLinearIsometryEquiv (EuclideanSpace ℝ (Fin n)) ℂ
        (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne')
        ((MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ) g))) τ = _
  rw [hτ2, smul_smul, abs_inv, abs_of_pos Real.two_pi_pos,
    Real.inv_rpow Real.two_pi_pos.le,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos Real.two_pi_pos _).ne', one_smul]

/-- **Section 1 frequency-side formula on `L²(ℝⁿ)`** for all `f : Lp ℂ 2 volume` and
`ξ ∈ (ℝ \ {0})ⁿ`: `(unnormalizedFourierLp _ ℂ (W_ψ f · ξ)) τ =ᵐ unnormalizedFourierLp _ ℂ f τ *
  star (angularFourierEuclidean ψ (ξ₁⁻¹ τ₁, ..., ξₙ⁻¹ τₙ))`. -/
theorem unnormalizedFourierLp_waveletTransform_ae {n : ℕ}
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ∀ i, ξ i ≠ 0) :
    ⇑(MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ
        ((waveletTransform_memLp ψ (Lp.memLp f) hξ).toLp
          (fun x ↦ waveletTransform ψ f x ξ))) =ᵐ[volume]
      fun τ ↦ ⇑(MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f) τ *
        star (MeasureTheory.angularFourierEuclidean ψ
          (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)) := by
  let ψξ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := coordWavelet ψ ξ hξ
  let k : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    starSchwartz ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ :
        EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)).toContinuousLinearEquiv) ψξ)
  have hk_coe : ∀ y, k y = star (ψξ (-y)) := fun y ↦ rfl
  have hk_fourier : ∀ τ,
      MeasureTheory.angularFourierEuclidean (k : EuclideanSpace ℝ (Fin n) → ℂ) τ =
      star (MeasureTheory.angularFourierEuclidean ψ
        (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i)) := by
    intro τ
    rw [show (k : EuclideanSpace ℝ (Fin n) → ℂ) = fun x ↦ star (ψξ (-x)) from funext hk_coe]
    rw [starSchwartz_flip_angularFourierEuclidean ψξ τ, angularFourierEuclidean_coordWavelet]
  let m : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    FourierTransform.fourierCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) k
  have hm_eq : ∀ η, 𝓕⁻ m η = k η := fun η ↦ by
    change (𝓕⁻ (𝓕 k : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))) η = k η
    rw [FourierTransform.fourierInv_fourier_eq]
  have hm_val : ∀ η, m η =
      star (MeasureTheory.angularFourierEuclidean ψ
        (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * ((2 * Real.pi) • η) i)) := fun η ↦ by
    have h1 : m η = 𝓕 (k : EuclideanSpace ℝ (Fin n) → ℂ) η := by
      change (𝓕 k : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) η = _
      rw [SchwartzMap.fourier_coe]
    have h2 := MeasureTheory.angularFourierEuclidean_eq_fourier
      (k : EuclideanSpace ℝ (Fin n) → ℂ) ((2 * Real.pi) • η)
    rw [smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul] at h2
    rw [h1, ← h2, hk_fourier]
  have hconv_op :
      (waveletTransform_memLp ψ (Lp.memLp f) hξ).toLp (fun x ↦ waveletTransform ψ f x ξ) =
        MeasureTheory.Lp.fourierMultiplierCLM ℂ (m.toLp ∞) f := by
    apply Lp.ext
    filter_upwards [(waveletTransform_memLp ψ (Lp.memLp f) hξ).coeFn_toLp,
      SchwartzMap.coeFn_fourierMultiplierCLM_toLp (F := ℂ) m f] with x hx1 hx2
    rw [hx1, hx2, waveletTransform_def]
    simp only [smul_eq_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have hneg : -(x - t) = t - x := by abel
    have hsub : (fun i : Fin n ↦ ξ i * (t - x) i) = fun i ↦ ξ i * (t i - x i) := by
      ext i
      simp
    have hcoe : ψξ (t - x) = ((|∏ i : Fin n, ξ i| : ℝ) : ℂ) *
        ψ (WithLp.toLp 2 fun i : Fin n ↦ ξ i * (t i - x i)) := by
      rw [coe_coordWavelet, hsub]
    have hmk : (𝓕⁻ m) (x - t) = star (ψξ (t - x)) := by
      rw [hm_eq, hk_coe, hneg]
    dsimp only
    rw [hmk, hcoe, star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  have hqmp : QuasiMeasurePreserving (fun τ : EuclideanSpace ℝ (Fin n) ↦ (2 * Real.pi)⁻¹ • τ)
      volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero Real.two_pi_pos.ne')
  have hmult := MeasureTheory.Lp.fourier_fourierMultiplierCLM (F := ℂ) (m.toLp ∞) f
  rw [← hconv_op] at hmult
  have hsmul_ae : ⇑((MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ)
      ((waveletTransform_memLp ψ (Lp.memLp f) hξ).toLp
        (fun x ↦ waveletTransform ψ f x ξ))) =ᵐ[volume]
      fun η ↦ m η *
        ⇑((MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ) f) η := by
    have h2 : ⇑(m.toLp ∞ volume •
        (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ) f) =ᵐ[volume]
        fun η ↦ m.toLp ∞ volume η *
          ⇑((MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ) f) η :=
      MeasureTheory.Lp.coeFn_lpSMul (r := 2) (m.toLp ∞ volume)
        ((MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ) f)
    have h1 : ⇑((MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ)
        ((waveletTransform_memLp ψ (Lp.memLp f) hξ).toLp
          (fun x ↦ waveletTransform ψ f x ξ))) =ᵐ[volume]
        ⇑(m.toLp ∞ volume •
          (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ) f) := by
      change ⇑(𝓕 ((waveletTransform_memLp ψ (Lp.memLp f) hξ).toLp
        (fun x ↦ waveletTransform ψ f x ξ)) :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) =ᵐ[volume]
        ⇑(m.toLp ∞ volume • (𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))))
      rw [hmult]
    filter_upwards [h1, h2, m.coeFn_toLp ∞ volume] with η hη1 hη2 hη3
    rw [hη1, hη2, hη3]
  filter_upwards [coeFn_unnormalizedFourierLp_eq_fourier
      ((waveletTransform_memLp ψ (Lp.memLp f) hξ).toLp (fun x ↦ waveletTransform ψ f x ξ)),
    coeFn_unnormalizedFourierLp_eq_fourier f, hqmp.ae_eq_comp hsmul_ae] with τ h1 h2 h3
  have h3' : ⇑((MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ)
      ((waveletTransform_memLp ψ (Lp.memLp f) hξ).toLp
        (fun x ↦ waveletTransform ψ f x ξ))) ((2 * Real.pi)⁻¹ • τ) =
      m ((2 * Real.pi)⁻¹ • τ) *
        ⇑((MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ) f)
          ((2 * Real.pi)⁻¹ • τ) := h3
  rw [h1, h2, h3', hm_val, smul_inv_smul₀ Real.two_pi_pos.ne', mul_comm]

private theorem coordDiv_not_mem_waveletCube_of_not_mem {n : ℕ}
    {ξ τ : EuclideanSpace ℝ (Fin n)} (hξ : ∀ i, ξ i ≠ 0) (hτ : τ ∉ waveletFrequencyBox ξ) :
    (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) ∉ waveletCube n := by
  intro hc
  apply hτ
  rw [mem_waveletFrequencyBox]
  intro i
  rw [mem_waveletCube] at hc
  obtain ⟨h1, h2⟩ := hc i
  rcases lt_or_gt_of_ne (hξ i) with hneg | hpos
  · have h1' : τ i ≤ (1 / 2 : ℝ) * ξ i := by
      have := mul_le_mul_of_nonpos_left h1 hneg.le
      rw [mul_inv_cancel_left₀ (hξ i)] at this
      linarith
    have h2' : 2 * ξ i ≤ τ i := by
      have := mul_le_mul_of_nonpos_left h2 hneg.le
      rw [mul_inv_cancel_left₀ (hξ i)] at this
      linarith
    exact Set.mem_uIcc.2 (Or.inr ⟨h2', h1'⟩)
  · have h1' : (1 / 2 : ℝ) * ξ i ≤ τ i := by
      have := mul_le_mul_of_nonneg_left h1 hpos.le
      rw [mul_inv_cancel_left₀ (hξ i)] at this
      linarith
    have h2' : τ i ≤ 2 * ξ i := by
      have := mul_le_mul_of_nonneg_left h2 hpos.le
      rw [mul_inv_cancel_left₀ (hξ i)] at this
      linarith
    exact Set.mem_uIcc.2 (Or.inl ⟨h1', h2'⟩)

/-- When `ψ` has Fourier support in `[1/2, 2]ⁿ`, `angularFourierEuclidean (W_ψ f · ξ) τ` vanishes
outside the parallelepiped `∏ i, [(1/2) ξᵢ, 2 ξᵢ]` (`waveletFrequencyBox ξ`). -/
theorem angularFourierEuclidean_waveletTransform_eq_zero_of_not_mem {n : ℕ}
    {ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hψ : tsupport (MeasureTheory.angularFourierEuclidean ψ) ⊆ waveletCube n)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f)
    {ξ τ : EuclideanSpace ℝ (Fin n)} (hξ : ∀ i, ξ i ≠ 0) (hτ : τ ∉ waveletFrequencyBox ξ) :
    MeasureTheory.angularFourierEuclidean (fun x ↦ waveletTransform ψ f x ξ) τ = 0 := by
  rw [angularFourierEuclidean_waveletTransform ψ hf hξ τ]
  have hz : MeasureTheory.angularFourierEuclidean ψ
      (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun hmem ↦ coordDiv_not_mem_waveletCube_of_not_mem hξ hτ (hψ hmem))
  rw [hz, star_zero, mul_zero]

/-- When `ψ` has Fourier support in `[1/2, 2]ⁿ`, `unnormalizedFourierLp _ ℂ (W_ψ f · ξ)` vanishes
almost everywhere outside `waveletFrequencyBox ξ` for every `f ∈ L²(ℝⁿ)` and `ξ ∈ (ℝ \ {0})ⁿ`. -/
theorem unnormalizedFourierLp_waveletTransform_ae_zero_of_not_mem {n : ℕ}
    {ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hψ : tsupport (MeasureTheory.angularFourierEuclidean ψ) ⊆ waveletCube n)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ∀ i, ξ i ≠ 0) :
    ∀ᵐ τ : EuclideanSpace ℝ (Fin n), τ ∉ waveletFrequencyBox ξ →
      ⇑(MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ
          ((waveletTransform_memLp ψ (Lp.memLp f) hξ).toLp
            (fun x ↦ waveletTransform ψ f x ξ))) τ = 0 := by
  filter_upwards [unnormalizedFourierLp_waveletTransform_ae ψ f hξ] with τ hτ hnot
  have hz : MeasureTheory.angularFourierEuclidean ψ
      (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun hmem ↦ coordDiv_not_mem_waveletCube_of_not_mem hξ hnot (hψ hmem))
  rw [hτ, hz, star_zero, mul_zero]

/-- Parseval slice identity pairing any `g ∈ L²(ℝⁿ)` with the dilated and translated wavelet
atom `x ↦ |∏ i, ξ i| * ψ (ξ₁ (t₁ - x₁), ..., ξₙ (tₙ - xₙ))`:
`∫ x, g x * |∏ i, ξ i| * ψ(ξ(t - x)) = (2 * π)⁻¹ ^ n *
  ∫ τ, exp(i ⟪t, τ⟫) * unnormalizedFourierLp _ ℂ g τ * angularFourierEuclidean ψ (ξ⁻¹ τ)`. -/
theorem integral_lp_mul_waveletAtom {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (t ξ : EuclideanSpace ℝ (Fin n)) (hξ : ∀ i : Fin n, ξ i ≠ 0) :
    (∫ x, g x * ((|∏ i : Fin n, ξ i| : ℝ) : ℂ) *
        ψ (WithLp.toLp 2 fun i : Fin n ↦ ξ i * (t i - x i))) =
      ((2 * Real.pi : ℂ)⁻¹ ^ n) * ∫ τ, Complex.exp ((⟪t, τ⟫_ℝ : ℂ) * Complex.I) *
        MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ g τ *
        MeasureTheory.angularFourierEuclidean ψ
          (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) := by
  let Φt : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    starSchwartz ((SchwartzMap.compSubConstCLM ℂ t)
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (LinearIsometryEquiv.neg ℝ :
          EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)).toContinuousLinearEquiv
        (coordWavelet ψ ξ hξ)))
  have hsub_t : ∀ x, (fun i : Fin n ↦ ξ i * (t - x) i) = fun i ↦ ξ i * (t i - x i) := by
    intro x; ext i; simp
  have hΦt_apply : ∀ x, Φt x =
      ((|∏ i : Fin n, ξ i| : ℝ) : ℂ) *
        star (ψ (WithLp.toLp 2 fun i : Fin n ↦ ξ i * (t i - x i))) := fun x ↦ by
    dsimp only [Φt]
    rw [coe_starSchwartz, SchwartzMap.compSubConstCLM_apply,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    change star ((coordWavelet ψ ξ hξ) (-(x - t))) = _
    rw [neg_sub, coe_coordWavelet, hsub_t x, star_mul, Complex.star_def, Complex.conj_ofReal,
      mul_comm]
  have hΦt_fourier : ∀ τ,
      star (MeasureTheory.angularFourierEuclidean (Φt : EuclideanSpace ℝ (Fin n) → ℂ) τ) =
      Complex.exp ((⟪t, τ⟫_ℝ : ℂ) * Complex.I) *
        MeasureTheory.angularFourierEuclidean ψ
          (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) := by
    intro τ
    have hfn2 : (Φt : EuclideanSpace ℝ (Fin n) → ℂ) =
        fun x ↦ star (coordWavelet ψ ξ hξ (-(x - t))) := by
      ext x
      rw [hΦt_apply, neg_sub, coe_coordWavelet, hsub_t x, star_mul, Complex.star_def,
        Complex.conj_ofReal, mul_comm]
    rw [hfn2, MeasureTheory.angularFourierEuclidean_comp_sub
      (fun y ↦ star (coordWavelet ψ ξ hξ (-y))) t τ,
      starSchwartz_flip_angularFourierEuclidean (coordWavelet ψ ξ hξ) τ,
      angularFourierEuclidean_coordWavelet ψ ξ hξ τ, star_mul, star_star, Complex.star_def,
      ← Complex.exp_conj]
    simp [Complex.conj_ofReal, Complex.conj_I, mul_comm]
  have hpl := MeasureTheory.integral_inner_unnormalizedFourierLp (Φt.toLp 2) g
  simp only [finrank_euclideanSpace_fin, RCLike.inner_apply', ← Complex.star_def] at hpl
  have hleft_x : (∫ x, star ((Φt.toLp 2 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) x) *
      g x) =
      ∫ x, g x * ((|∏ i : Fin n, ξ i| : ℝ) : ℂ) *
        ψ (WithLp.toLp 2 fun i : Fin n ↦ ξ i * (t i - x i)) := by
    refine integral_congr_ae ?_
    filter_upwards [Φt.coeFn_toLp 2 volume] with x hx
    rw [hx, hΦt_apply, star_mul, star_star, Complex.star_def, Complex.conj_ofReal]
    ring
  have hright_τ : (∫ τ,
      star (MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ (Φt.toLp 2) τ) *
        MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ g τ) =
      ∫ τ, Complex.exp ((⟪t, τ⟫_ℝ : ℂ) * Complex.I) *
        MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ g τ *
        MeasureTheory.angularFourierEuclidean ψ
          (WithLp.toLp 2 fun i : Fin n ↦ (ξ i)⁻¹ * τ i) := by
    rw [MeasureTheory.unnormalizedFourierLp_schwartz_eq Φt]
    refine integral_congr_ae ?_
    filter_upwards [(SchwartzMap.unnormalizedFourierCLE (EuclideanSpace ℝ (Fin n)) ℂ Φt).coeFn_toLp
        2 volume] with τ h1
    have h1' : ⇑((SchwartzMap.unnormalizedFourierCLE (EuclideanSpace ℝ (Fin n)) ℂ Φt).toLp 2
          (volume : Measure (EuclideanSpace ℝ (Fin n)))) τ =
        MeasureTheory.angularFourierEuclidean (Φt : EuclideanSpace ℝ (Fin n) → ℂ) τ := by
      rw [h1, ← MeasureTheory.angularFourierEuclidean_schwartz_eq Φt]
    rw [h1', hΦt_fourier]
    ring
  rw [hleft_x, hright_τ] at hpl
  have hpi : (2 * (Real.pi : ℂ)) ^ n ≠ 0 :=
    pow_ne_zero n (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_pos.ne'))
  calc (∫ x, g x * ((|∏ i : Fin n, ξ i| : ℝ) : ℂ) *
        ψ (WithLp.toLp 2 fun i : Fin n ↦ ξ i * (t i - x i)))
      = ((2 * Real.pi : ℂ)⁻¹ ^ n) *
          ((2 * (Real.pi : ℂ)) ^ n *
            ∫ x, g x * ((|∏ i : Fin n, ξ i| : ℝ) : ℂ) *
              ψ (WithLp.toLp 2 fun i : Fin n ↦ ξ i * (t i - x i))) := by
        rw [← mul_assoc, inv_pow, inv_mul_cancel₀ hpi, one_mul]
    _ = _ := by rw [← hpl]

/-- Explicit non-degenerate box-supported Schwartz wavelet `ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)`
in every dimension `n`, satisfying `IsBoxSupportedWavelet ψ` and `0 < admissibilityConst ψ`. -/
theorem exists_admissible_wavelet (n : ℕ) :
    ∃ ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      IsBoxSupportedWavelet ψ ∧ 0 < admissibilityConst ψ := by
  let c₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ : Fin n ↦ (5 / 4 : ℝ)
  let b : ContDiffBump c₀ := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hsupp_b : HasCompactSupport (b : EuclideanSpace ℝ (Fin n) → ℝ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c₀ b.rOut)
      (b.support_eq ▸ Metric.ball_subset_closedBall)
  let φhat : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    (hsupp_b.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp b.contDiff)
  let ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    (SchwartzMap.unnormalizedFourierCLE (EuclideanSpace ℝ (Fin n)) ℂ).symm φhat
  have hfourier_ψ : MeasureTheory.angularFourierEuclidean ψ = φhat := by
    rw [← MeasureTheory.angularFourierEuclidean_schwartz_eq ψ,
      (SchwartzMap.unnormalizedFourierCLE (EuclideanSpace ℝ (Fin n)) ℂ).apply_symm_apply]
  have htsupp : tsupport (MeasureTheory.angularFourierEuclidean ψ) ⊆ waveletCube n := by
    rw [hfourier_ψ]
    have hts : tsupport (φhat : EuclideanSpace ℝ (Fin n) → ℂ) = Metric.closedBall c₀ (1 / 2) := by
      have hsup : Function.support (φhat : EuclideanSpace ℝ (Fin n) → ℂ) =
          Metric.ball c₀ (1 / 2) := by
        ext ω
        have hcoe : φhat ω = (b ω : ℂ) := rfl
        rw [Function.mem_support, hcoe, Complex.ofReal_ne_zero, ← Function.mem_support,
          b.support_eq]
      rw [tsupport, hsup, closure_ball c₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    rw [hts]
    intro ω hω
    rw [Metric.mem_closedBall, dist_eq_norm] at hω
    rw [mem_waveletCube]
    intro i
    have hcoord : |ω i - 5 / 4| ≤ 1 / 2 := by
      calc |ω i - 5 / 4| = ‖(ω - c₀) i‖ := by simp [c₀, Real.norm_eq_abs]
        _ ≤ ‖ω - c₀‖ := PiLp.norm_apply_le _ i
        _ ≤ 1 / 2 := hω
    obtain ⟨hl, hr⟩ := abs_le.1 hcoord
    exact ⟨by linarith, by linarith⟩
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have hfc : φhat c₀ = 0 := by
      have := congrArg (fun f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) ↦
        (SchwartzMap.unnormalizedFourierCLE (EuclideanSpace ℝ (Fin n)) ℂ f) c₀) h0
      simpa [ψ, map_zero] using this
    have hb1 : b c₀ = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
    have h10 : (1 : ℂ) = 0 := by
      change (b c₀ : ℂ) = 0 at hfc
      rw [hb1, Complex.ofReal_one] at hfc
      exact hfc
    exact one_ne_zero h10
  have hbox : IsBoxSupportedWavelet ψ := ⟨htsupp, hψ_ne⟩
  exact ⟨ψ, hbox, hbox.admissibilityConst_pos⟩

end Papers.arxiv_2502_14832

