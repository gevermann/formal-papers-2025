module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "Surface-Encoded Partial
   Coherence Transformation: Modeling Source Coherence Effects in Wave Optics", arXiv:2505.17754
   (v1), https://arxiv.org/abs/2505.17754. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17754.Defs

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Probability.Density

/-!
# Van Cittert--Zernike Equivalence, Surface-Encoded Coherence, and Source Corollaries

This module formalizes the mathematical equivalence between the Surface-Encoded Coherence
Transformation (SECT) framework and the classical Van Cittert--Zernike (VCZ) theorem, together
with the surface-encoded coherence transformation properties and the explicit circular (Airy) and
Gaussian incoherent source corollaries from `arXiv:2505.17754v1` (`PCT_12.tex`).

## Main declarations

* `Papers.«arxiv-2505.17754».vczScaledSource`, `Papers.«arxiv-2505.17754».vczSurfaceKernel`:
  rescaled source intensity and Bochner--Fourier VCZ surface kernel, with Hermiticity, diagonal
  evaluation, finite positive semidefiniteness, and Fubini--Parseval quadratic-form nonnegativity.
* `Papers.«arxiv-2505.17754».vczMutualCoherence`,
  `Papers.«arxiv-2505.17754».bochnerSpectralMeasure`,
  `Papers.«arxiv-2505.17754».bochnerEnsembleMeasure`,
  `Papers.«arxiv-2505.17754».bochnerSurfaceField`,
  `Papers.«arxiv-2505.17754».spatialMutualCoherence_bochnerSurfaceField`,
  `Papers.«arxiv-2505.17754».spatialMutualCoherence_bochnerSurfaceField_vcz_normalized`,
  `Papers.«arxiv-2505.17754».regParaxialFresnelKernel`,
  `Papers.«arxiv-2505.17754».tendsto_propagatedMutualCoherence_vczMutualCoherence`,
  `Papers.«arxiv-2505.17754».inner_paraxialPropCLM_stationarySurfaceCLM_vczSurfaceKernel`:
  constructive Bochner stochastic surface-field ensemble, regularized Fresnel propagator,
  four-point SECT--VCZ equivalence, and `L²` unitary Fresnel invariance.
* `Papers.«arxiv-2505.17754».surfaceCoherenceOp_reflectionOp_apply`,
  `Papers.«arxiv-2505.17754».encodedSurfaceMutualCoherence_stationary_flat`,
  `Papers.«arxiv-2505.17754».autocorrelationKernel`: surface field integral, flat-surface
  stationary mutual coherence, and rough-phase convolution autocorrelation kernel.
* `Papers.«arxiv-2505.17754».airyCoherenceKernel`,
  `Papers.«arxiv-2505.17754».fourier_angularDisk_radius_vcz_normalized`,
  `Papers.«arxiv-2505.17754».fourier_angularDisk_diameter_vcz_normalized`,
  `Papers.«arxiv-2505.17754».isAdmissibleCoherenceKernel_airyCoherenceKernel`,
  `Papers.«arxiv-2505.17754».fourier_angularGaussian_vcz_normalized`: sharp circular (Airy) and
  Gaussian source equivalence formulas and admissibility verification.

## Source correspondence

Corresponds to `arXiv:2505.17754v1` (`PCT_12.tex`), Section 2.2.1 (Theorem 2.1
`\label{thrm:SECT-VCZ_Equivalence}`, Corollaries 2.2--2.3), Section 2.5 (Theorem 2.4 and
Eq. (33), `\label{eq:GammaSFlat}`), Appendix A.1 (Lemma A.1), and Appendix A.2 (Theorem A.2,
`\label{sup:SECT-VCZ}`). All results are proved under standard Lean axioms.

In Corollaries 2.2 and 2.3 (`PCT_12.tex`, lines 317--391), the compiled derivations drop factors
of `z` and numerical constants `2` and `4` between spatial and angular source coordinates; both
the spatial-radius and angular-radius/angular-diameter forms are proved sharply below. In the
proof of Theorem 2.4 (`PCT_12.tex`, lines 548--573), deterministic convolution factorizes into
independent integrals whereas stationary mutual-coherence modulation and rough-phase
autocorrelation yield Eq. (33). In Appendix A.2 (`PCT_12.tex`, lines 1466--1474), adding an
uncorrelated deterministic mean `B₀` to zero-mean fluctuations produces `1 + C` rather than a
unit-diagonal kernel `γ_S` (`γ_S(r, r) - 1 = 0`); `bochnerSurfaceField` provides the constructive
zero-mean Bochner realization of `γ_S`, while `bochnerAdditive_mean_and_mutualCoherence`
characterizes the additive `B₀ + ΔU_s` ensemble. Discrepancies and counterexamples are recorded in
`README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real
open scoped ComplexOrder Convolution ENNReal FourierTransform InnerProductSpace Topology

namespace Papers.arxiv_2505_17754

/-! ### Appendix A.1: Positive-Semidefiniteness of the VCZ Surface Kernel -/

/-- Wavelength-distance rescaled source intensity `u ↦ I_s ((1 / (λ z)) • u)`. -/
def vczScaledSource (I_s : Plane2D → ℝ) (lam z : ℝ) (u : Plane2D) : ℝ :=
  I_s ((1 / (lam * z)) • u)

/-- Unfolding identity for `vczScaledSource`. -/
theorem vczScaledSource_def (I_s : Plane2D → ℝ) (lam z : ℝ) :
    vczScaledSource I_s lam z = fun u ↦ I_s ((1 / (lam * z)) • u) := by
  unfold vczScaledSource; rfl

@[simp, grind =]
theorem vczScaledSource_apply (I_s : Plane2D → ℝ) (lam z : ℝ) (u : Plane2D) :
    vczScaledSource I_s lam z u = I_s ((1 / (lam * z)) • u) := by unfold vczScaledSource; rfl

/-- Nonnegativity of `vczScaledSource` inherited from nonnegativity of `I_s`. -/
theorem vczScaledSource_nonneg {I_s : Plane2D → ℝ} (hI_nonneg : ∀ ρ, 0 ≤ I_s ρ)
    (lam z : ℝ) (u : Plane2D) : 0 ≤ vczScaledSource I_s lam z u := by
  rw [vczScaledSource_apply]; exact hI_nonneg _

/-- Lebesgue integrability of `vczScaledSource I_s lam z` when `Integrable I_s`, `λ, z ≠ 0`. -/
theorem integrable_vczScaledSource {I_s : Plane2D → ℝ} (hI : Integrable I_s)
    {lam z : ℝ} (hlam : lam ≠ 0) (hz : z ≠ 0) : Integrable (vczScaledSource I_s lam z) := by
  rw [vczScaledSource_def]
  exact (MeasureTheory.integrable_comp_smul_iff volume I_s
    (one_div_ne_zero (mul_ne_zero hlam hz))).mpr hI

/-- Two-dimensional Jacobian scaling law `∫ u, I_s ((1 / (λ z)) • u) = (λ z)² ∫ ρ, I_s ρ`. -/
theorem integral_vczScaledSource (I_s : Plane2D → ℝ) (lam z : ℝ) :
    ∫ u, vczScaledSource I_s lam z u = (lam * z) ^ 2 * ∫ ρ, I_s ρ := by
  rw [vczScaledSource_def, Measure.integral_comp_smul, finrank_euclideanSpace_fin, one_div,
    inv_pow, inv_inv, abs_of_nonneg (sq_nonneg _), smul_eq_mul]

/-- Van Cittert--Zernike surface coherence kernel `𝓕 (u ↦ I_s ((1 / (λ z)) • u)) (r - r')`. -/
def vczSurfaceKernel (I_s : Plane2D → ℝ) (lam z : ℝ) (r r' : Plane2D) : ℂ :=
  MeasureTheory.fourierSpectrumKernel (vczScaledSource I_s lam z) r r'

/-- Unfolding identity for `vczSurfaceKernel`. -/
theorem vczSurfaceKernel_def (I_s : Plane2D → ℝ) (lam z : ℝ) :
    vczSurfaceKernel I_s lam z =
      MeasureTheory.fourierSpectrumKernel (vczScaledSource I_s lam z) := by
  unfold vczSurfaceKernel; rfl

@[simp, grind =]
theorem vczSurfaceKernel_apply (I_s : Plane2D → ℝ) (lam z : ℝ) (r r' : Plane2D) :
    vczSurfaceKernel I_s lam z r r' =
      𝓕 (fun ρ : Plane2D ↦ (I_s ((1 / (lam * z)) • ρ) : ℂ)) (r - r') := by
  unfold vczSurfaceKernel; rw [MeasureTheory.fourierSpectrumKernel_apply]
  simp only [vczScaledSource_apply]

/-- Hermitian symmetry of `vczSurfaceKernel I_s lam z` for integrable `I_s`, `λ ≠ 0`, `z ≠ 0`. -/
theorem vczSurfaceKernel_hermitian {I_s : Plane2D → ℝ} (hI : Integrable I_s)
    {lam z : ℝ} (hlam : lam ≠ 0) (hz : z ≠ 0) (r r' : Plane2D) :
    starRingEnd ℂ (vczSurfaceKernel I_s lam z r' r) = vczSurfaceKernel I_s lam z r r' := by
  rw [vczSurfaceKernel_def]
  exact MeasureTheory.fourierSpectrumKernel_hermitian
    (integrable_vczScaledSource hI hlam hz) r r'

/-- Diagonal evaluation `vczSurfaceKernel I_s lam z r r = (λ z)² ∫ ρ, I_s ρ`. -/
theorem vczSurfaceKernel_diag (I_s : Plane2D → ℝ) (lam z : ℝ) (r : Plane2D) :
    vczSurfaceKernel I_s lam z r r = (((lam * z) ^ 2 * ∫ ρ, I_s ρ : ℝ) : ℂ) := by
  rw [vczSurfaceKernel_def, MeasureTheory.fourierSpectrumKernel_diag, integral_vczScaledSource]

/-- Finite-configuration positive semidefiniteness of `vczSurfaceKernel I_s lam z`. -/
theorem posSemidef_vczSurfaceKernel {I_s : Plane2D → ℝ} (hI : Integrable I_s)
    (hI_nonneg : ∀ ρ, 0 ≤ I_s ρ) {lam z : ℝ} (hlam : lam ≠ 0) (hz : z ≠ 0)
    {n : ℕ} (x : Fin n → Plane2D) :
    Matrix.PosSemidef (fun i j ↦ vczSurfaceKernel I_s lam z (x i) (x j)) := by
  rw [vczSurfaceKernel_def]
  exact MeasureTheory.posSemidef_fourierSpectrumKernel
    (integrable_vczScaledSource hI hlam hz) (vczScaledSource_nonneg hI_nonneg lam z) x

/-- Continuous Fubini--Parseval quadratic-form identity for `vczSurfaceKernel`. -/
theorem integral_conj_mul_vczSurfaceKernel_eq {I_s : Plane2D → ℝ} (hI : Integrable I_s)
    {lam z : ℝ} (hlam : lam ≠ 0) (hz : z ≠ 0) {ψ : Plane2D → ℂ} (hψ : Integrable ψ) :
    (∫ r, ∫ r', starRingEnd ℂ (ψ r) * vczSurfaceKernel I_s lam z r r' * ψ r') =
      ∫ ξ, (vczScaledSource I_s lam z ξ : ℂ) * ((‖𝓕 ψ (-ξ)‖ ^ 2 : ℝ) : ℂ) := by
  rw [vczSurfaceKernel_def, MeasureTheory.integral_conj_mul_fourierSpectrumKernel_pair
    (integrable_vczScaledSource hI hlam hz) hψ hψ]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only; rw [mul_assoc, mul_comm (starRingEnd ℂ (𝓕 ψ (-ξ))), Complex.mul_conj']
  push_cast; rfl

/-- Continuous quadratic-form positive semidefiniteness of `vczSurfaceKernel`. -/
theorem integral_conj_mul_vczSurfaceKernel_nonneg {I_s : Plane2D → ℝ} (hI : Integrable I_s)
    (hI_nonneg : ∀ ρ, 0 ≤ I_s ρ) {lam z : ℝ} (hlam : lam ≠ 0) (hz : z ≠ 0)
    {ψ : Plane2D → ℂ} (hψ : Integrable ψ) :
    0 ≤ (∫ r, ∫ r', starRingEnd ℂ (ψ r) * vczSurfaceKernel I_s lam z r r' * ψ r').re ∧
      (∫ r, ∫ r', starRingEnd ℂ (ψ r) * vczSurfaceKernel I_s lam z r r' * ψ r').im = 0 := by
  rw [vczSurfaceKernel_def]
  exact MeasureTheory.integral_conj_mul_fourierSpectrumKernel_nonneg
    (integrable_vczScaledSource hI hlam hz) (vczScaledSource_nonneg hI_nonneg lam z) hψ

/-- Specialization of the Fubini--Parseval identity and positive semidefiniteness of
`vczSurfaceKernel` to continuous compactly supported test fields `ψ : ℝ² → ℂ`. -/
theorem integral_conj_mul_vczSurfaceKernel_nonneg_of_hasCompactSupport
    {I_s : Plane2D → ℝ} (hI : Integrable I_s) (hI_nonneg : ∀ ρ, 0 ≤ I_s ρ)
    {lam z : ℝ} (hlam : lam ≠ 0) (hz : z ≠ 0)
    {ψ : Plane2D → ℂ} (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    (∫ r, ∫ r', starRingEnd ℂ (ψ r) * vczSurfaceKernel I_s lam z r r' * ψ r') =
        ∫ ξ, (vczScaledSource I_s lam z ξ : ℂ) * ((‖𝓕 ψ (-ξ)‖ ^ 2 : ℝ) : ℂ) ∧
      0 ≤ (∫ r, ∫ r', starRingEnd ℂ (ψ r) * vczSurfaceKernel I_s lam z r r' * ψ r').re ∧
      (∫ r, ∫ r', starRingEnd ℂ (ψ r) * vczSurfaceKernel I_s lam z r r' * ψ r').im = 0 := by
  have hψ : Integrable ψ := hψ_cont.integrable_of_hasCompactSupport hψ_supp
  exact ⟨integral_conj_mul_vczSurfaceKernel_eq hI hlam hz hψ,
    integral_conj_mul_vczSurfaceKernel_nonneg hI hI_nonneg hlam hz hψ⟩

/-! ### Section 2.2.1 & Appendix A.2: SECT--VCZ Equivalence -/

/-- Classical Van Cittert--Zernike mutual coherence `C * vczSurfaceKernel I_s lam z r₁ r₂`. -/
def vczMutualCoherence (C : ℂ) (I_s : Plane2D → ℝ) (lam z : ℝ) (r₁ r₂ : Plane2D) : ℂ :=
  C * vczSurfaceKernel I_s lam z r₁ r₂

/-- Unfolding identity for `vczMutualCoherence`. -/
theorem vczMutualCoherence_def (C : ℂ) (I_s : Plane2D → ℝ) (lam z : ℝ) :
    vczMutualCoherence C I_s lam z = fun r₁ r₂ ↦ C * vczSurfaceKernel I_s lam z r₁ r₂ := by
  unfold vczMutualCoherence; rfl

@[simp, grind =]
theorem vczMutualCoherence_apply (C : ℂ) (I_s : Plane2D → ℝ) (lam z : ℝ) (r₁ r₂ : Plane2D) :
    vczMutualCoherence C I_s lam z r₁ r₂ = C * vczSurfaceKernel I_s lam z r₁ r₂ := by
  unfold vczMutualCoherence; rfl

/-- Coherent mutual coherence of a uniformly reflected uniform plane wave equals
`‖R₀‖² * ‖A₀‖²`, independent of the constant phase shift `φ_R` and positions `r₁, r₂`. -/
theorem coherentMutualCoherence_reflectionOp_const (R₀ : ℂ) (φ_R : ℝ) (A₀ : ℂ)
    (r₁ r₂ : Plane2D) :
    coherentMutualCoherence (reflectionOp (fun _ ↦ R₀) (fun _ ↦ φ_R) (fun _ ↦ A₀)) r₁ r₂ =
      ((‖R₀‖ ^ 2 * ‖A₀‖ ^ 2 : ℝ) : ℂ) := by
  have hconst : reflectionOp (fun _ ↦ R₀) (fun _ ↦ φ_R) (fun _ ↦ A₀) r₁ =
      reflectionOp (fun _ ↦ R₀) (fun _ ↦ φ_R) (fun _ ↦ A₀) r₂ := by simp [reflectionOp_apply]
  rw [coherentMutualCoherence_apply, hconst, ← coherentMutualCoherence_apply,
    coherentMutualCoherence_diag, norm_reflectionOp]
  push_cast; ring

/-- Encoded surface mutual coherence for uniform reflection `R₀`, uniform phase `φ_R`, and
uniform plane wave `A₀` equals `(‖R₀‖² * ‖A₀‖²) * K_S(r₁, r₂)`. -/
theorem encodedSurfaceMutualCoherence_const (K_S : Plane2D → Plane2D → ℂ)
    (R₀ : ℂ) (φ_R : ℝ) (A₀ : ℂ) (r₁ r₂ : Plane2D) :
    encodedSurfaceMutualCoherence K_S (fun _ ↦ R₀) (fun _ ↦ φ_R) (fun _ ↦ A₀) r₁ r₂ =
      ((‖R₀‖ ^ 2 * ‖A₀‖ ^ 2 : ℝ) : ℂ) * K_S r₁ r₂ := by
  rw [encodedSurfaceMutualCoherence_def, surfaceMutualCoherence_apply,
    coherentMutualCoherence_reflectionOp_const, mul_comm]

/-- Radon--Nikodym spectral measure `volume.withDensity (fun ξ ↦ ENNReal.ofReal (g ξ))` on `ℝ²`
associated with a nonnegative spatial-frequency density `g`. -/
def bochnerSpectralMeasure (g : Plane2D → ℝ) : Measure Plane2D :=
  volume.withDensity (fun ξ ↦ ENNReal.ofReal (g ξ))

/-- Unfolding identity for `bochnerSpectralMeasure`. -/
theorem bochnerSpectralMeasure_def (g : Plane2D → ℝ) :
    bochnerSpectralMeasure g = volume.withDensity (fun ξ ↦ ENNReal.ofReal (g ξ)) := by
  unfold bochnerSpectralMeasure; rfl

/-- When `g : ℝ² → ℝ` is integrable, nonnegative, and has unit integral `∫ ξ, g ξ = 1`,
`bochnerSpectralMeasure g` is a probability measure on `Plane2D`. -/
theorem isProbabilityMeasure_bochnerSpectralMeasure {g : Plane2D → ℝ}
    (hg : Integrable g) (hg_nonneg : ∀ ξ, 0 ≤ g ξ) (hg_one : ∫ ξ, g ξ = 1) :
    IsProbabilityMeasure (bochnerSpectralMeasure g) := by
  rw [isProbabilityMeasure_iff, bochnerSpectralMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hg (.of_forall hg_nonneg),
    hg_one, ENNReal.ofReal_one]

/-- Finite measure instance helper: `bochnerSpectralMeasure g` is finite for integrable nonnegative
`g`. -/
private lemma isFiniteMeasure_bochnerSpectralMeasure {g : Plane2D → ℝ}
    (hg : Integrable g) (hg_nonneg : ∀ ξ, 0 ≤ g ξ) :
    IsFiniteMeasure (bochnerSpectralMeasure g) := by
  refine ⟨?_⟩
  rw [bochnerSpectralMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hg (.of_forall hg_nonneg)]
  exact ENNReal.ofReal_lt_top

/-- Symmetric Rademacher sign probability measure `(1 / 2) • (δ_true + δ_false)` on `Bool`. -/
private def bochnerSignMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

private lemma isProbabilityMeasure_bochnerSignMeasure :
    IsProbabilityMeasure bochnerSignMeasure := by
  rw [isProbabilityMeasure_iff, bochnerSignMeasure]
  simp only [smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
  rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

private lemma integral_bochnerSignMeasure_sign :
    (∫ b : Bool, (if b then (1 : ℂ) else -1) ∂bochnerSignMeasure) = 0 := by
  have h1 : Integrable (fun b : Bool ↦ if b then (1 : ℂ) else -1) (Measure.dirac true) :=
    integrable_dirac (by simp)
  have h2 : Integrable (fun b : Bool ↦ if b then (1 : ℂ) else -1) (Measure.dirac false) :=
    integrable_dirac (by simp)
  rw [bochnerSignMeasure, integral_smul_measure, integral_add_measure h1 h2,
    integral_dirac, integral_dirac]
  simp

private def fourierPhase (t : ℝ) : ℂ := (Real.fourierChar t : ℂ)

private lemma fourierPhase_add (s t : ℝ) :
    fourierPhase (s + t) = fourierPhase s * fourierPhase t := by
  simp only [fourierPhase, AddChar.map_add_eq_mul, Circle.coe_mul]

private lemma conj_fourierPhase (t : ℝ) :
    starRingEnd ℂ (fourierPhase t) = fourierPhase (-t) := by
  simp only [fourierPhase, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]

private lemma norm_fourierPhase (t : ℝ) : ‖fourierPhase t‖ = 1 := Circle.norm_coe _

private lemma continuous_fourierPhase : Continuous fourierPhase :=
  continuous_subtype_val.comp Real.continuous_fourierChar

private lemma fourierChar_smul_eq (t : ℝ) (z : ℂ) :
    Real.fourierChar t • z = fourierPhase t * z := Circle.smul_def _ z

/-- Product spectral-and-sign measure on `Plane2D × Bool` realizing zero-mean spatially stationary
optical surface fields with prescribed Bochner--Fourier spectral density `g`. -/
def bochnerEnsembleMeasure (g : Plane2D → ℝ) : Measure (Plane2D × Bool) :=
  (bochnerSpectralMeasure g).prod bochnerSignMeasure

/-- Unfolding identity for `bochnerEnsembleMeasure`. -/
theorem bochnerEnsembleMeasure_def (g : Plane2D → ℝ) :
    bochnerEnsembleMeasure g =
      (bochnerSpectralMeasure g).prod
        ((2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)) := by
  unfold bochnerEnsembleMeasure bochnerSignMeasure; rfl

/-- When `g` is integrable, nonnegative, and has unit integral, `bochnerEnsembleMeasure g` is a
probability measure on `Plane2D × Bool`. -/
theorem isProbabilityMeasure_bochnerEnsembleMeasure {g : Plane2D → ℝ}
    (hg : Integrable g) (hg_nonneg : ∀ ξ, 0 ≤ g ξ) (hg_one : ∫ ξ, g ξ = 1) :
    IsProbabilityMeasure (bochnerEnsembleMeasure g) := by
  have := isProbabilityMeasure_bochnerSpectralMeasure hg hg_nonneg hg_one
  have := isProbabilityMeasure_bochnerSignMeasure
  unfold bochnerEnsembleMeasure
  infer_instance

/-- Constructive random phase-modulated surface field
`U_s((ξ, b), r) = (±1) * R₀ exp(i φ_R) A₀ * exp(2π i ⟪ξ, r⟫)` on `Plane2D × Bool`. -/
def bochnerSurfaceField (R₀ : ℂ) (φ_R : ℝ) (A₀ : ℂ) (ω : Plane2D × Bool) (r : Plane2D) : ℂ :=
  (if ω.2 then (1 : ℂ) else -1) *
    reflectionOp (fun _ ↦ R₀) (fun _ ↦ φ_R) (fun _ ↦ A₀) r *
    (Real.fourierChar ⟪ω.1, r⟫_ℝ : ℂ)

/-- Unfolding identity for `bochnerSurfaceField`. -/
theorem bochnerSurfaceField_def (R₀ : ℂ) (φ_R : ℝ) (A₀ : ℂ) :
    bochnerSurfaceField R₀ φ_R A₀ = fun ω r ↦
      (if ω.2 then (1 : ℂ) else -1) *
        reflectionOp (fun _ ↦ R₀) (fun _ ↦ φ_R) (fun _ ↦ A₀) r *
        (Real.fourierChar ⟪ω.1, r⟫_ℝ : ℂ) := by
  unfold bochnerSurfaceField; rfl

@[simp, grind =]
theorem bochnerSurfaceField_apply (R₀ : ℂ) (φ_R : ℝ) (A₀ : ℂ)
    (ω : Plane2D × Bool) (r : Plane2D) :
    bochnerSurfaceField R₀ φ_R A₀ ω r =
      (if ω.2 then (1 : ℂ) else -1) *
        reflectionOp (fun _ ↦ R₀) (fun _ ↦ φ_R) (fun _ ↦ A₀) r *
        (Real.fourierChar ⟪ω.1, r⟫_ℝ : ℂ) := by
  unfold bochnerSurfaceField; rfl

private lemma integrable_bochnerSurfaceField {g : Plane2D → ℝ}
    (hg : Integrable g) (hg_nonneg : ∀ ξ, 0 ≤ g ξ) (R₀ : ℂ) (φ_R : ℝ) (A₀ : ℂ) (r : Plane2D) :
    Integrable (fun ω ↦ bochnerSurfaceField R₀ φ_R A₀ ω r) (bochnerEnsembleMeasure g) := by
  have := isFiniteMeasure_bochnerSpectralMeasure hg hg_nonneg
  have := isProbabilityMeasure_bochnerSignMeasure
  unfold bochnerEnsembleMeasure
  refine Integrable.of_bound ?_ (‖R₀‖ * ‖A₀‖) (.of_forall fun ω ↦ ?_)
  · have hsign_cont : Continuous (fun b : Bool ↦ if b then (1 : ℂ) else -1) :=
      continuous_of_discreteTopology
    have hmeas1 : Measurable (fun ω : Plane2D × Bool ↦
        (if ω.2 then (1 : ℂ) else -1) *
          reflectionOp (fun _ ↦ R₀) (fun _ ↦ φ_R) (fun _ ↦ A₀) r) :=
      ((hsign_cont.comp continuous_snd).measurable).mul measurable_const
    have hmeas2 : Measurable (fun ω : Plane2D × Bool ↦ fourierPhase ⟪ω.1, r⟫_ℝ) :=
      (continuous_fourierPhase.comp (continuous_fst.inner continuous_const)).measurable
    exact (hmeas1.mul hmeas2).aestronglyMeasurable
  · rw [bochnerSurfaceField_apply, norm_mul, norm_mul, norm_reflectionOp]
    have hs : ‖(if ω.2 then (1 : ℂ) else -1)‖ = 1 := by cases ω.2 <;> simp
    rw [hs, Circle.norm_coe, one_mul, mul_one]

/-- Every spatial point `r ∈ ℝ²` has exact zero ensemble mean under `bochnerSurfaceField`. -/
theorem integral_bochnerSurfaceField_eq_zero {g : Plane2D → ℝ}
    (hg : Integrable g) (hg_nonneg : ∀ ξ, 0 ≤ g ξ)
    (R₀ : ℂ) (φ_R : ℝ) (A₀ : ℂ) (r : Plane2D) :
    (∫ ω, bochnerSurfaceField R₀ φ_R A₀ ω r ∂(bochnerEnsembleMeasure g)) = 0 := by
  have := isFiniteMeasure_bochnerSpectralMeasure hg hg_nonneg
  have := isProbabilityMeasure_bochnerSignMeasure
  let f₁ : Plane2D → ℂ := fun ξ ↦
    reflectionOp (fun _ ↦ R₀) (fun _ ↦ φ_R) (fun _ ↦ A₀) r * fourierPhase ⟪ξ, r⟫_ℝ
  let f₂ : Bool → ℂ := fun b ↦ if b then (1 : ℂ) else -1
  have hfac : (fun ω : Plane2D × Bool ↦ bochnerSurfaceField R₀ φ_R A₀ ω r) =
      fun ω ↦ f₁ ω.1 * f₂ ω.2 := by
    ext ω; dsimp only [f₁, f₂]; rw [bochnerSurfaceField_apply]; unfold fourierPhase; ring
  change (∫ ω, bochnerSurfaceField R₀ φ_R A₀ ω r
    ∂((bochnerSpectralMeasure g).prod bochnerSignMeasure)) = 0
  rw [hfac, MeasureTheory.integral_prod_mul f₁ f₂, integral_bochnerSignMeasure_sign, mul_zero]

/-- **Constructive Bochner Surface-Field Realization**: for any integrable nonnegative spectral
density `g : ℝ² → ℝ`, the zero-mean random surface field `bochnerSurfaceField R₀ φ_R A₀` on
`bochnerEnsembleMeasure g` has exact spatial mutual coherence
`(‖R₀‖² * ‖A₀‖²) * fourierSpectrumKernel g = encodedSurfaceMutualCoherence ...`. -/
theorem spatialMutualCoherence_bochnerSurfaceField {g : Plane2D → ℝ}
    (hg : Integrable g) (hg_nonneg : ∀ ξ, 0 ≤ g ξ)
    (R₀ : ℂ) (φ_R : ℝ) (A₀ : ℂ) (r₁ r₂ : Plane2D) :
    spatialMutualCoherence (bochnerEnsembleMeasure g) (bochnerSurfaceField R₀ φ_R A₀) r₁ r₂ =
        ((‖R₀‖ ^ 2 * ‖A₀‖ ^ 2 : ℝ) : ℂ) * MeasureTheory.fourierSpectrumKernel g r₁ r₂ ∧
      spatialMutualCoherence (bochnerEnsembleMeasure g) (bochnerSurfaceField R₀ φ_R A₀) r₁ r₂ =
        encodedSurfaceMutualCoherence (MeasureTheory.fourierSpectrumKernel g)
          (fun _ ↦ R₀) (fun _ ↦ φ_R) (fun _ ↦ A₀) r₁ r₂ := by
  have := isFiniteMeasure_bochnerSpectralMeasure hg hg_nonneg
  have := isProbabilityMeasure_bochnerSignMeasure
  have h_eq :
      spatialMutualCoherence (bochnerEnsembleMeasure g) (bochnerSurfaceField R₀ φ_R A₀) r₁ r₂ =
        ((‖R₀‖ ^ 2 * ‖A₀‖ ^ 2 : ℝ) : ℂ) * MeasureTheory.fourierSpectrumKernel g r₁ r₂ := by
    rw [spatialMutualCoherence_apply]
    let f₁ : Plane2D → ℂ := fun ξ ↦
      ((‖R₀‖ ^ 2 * ‖A₀‖ ^ 2 : ℝ) : ℂ) * fourierPhase (-⟪ξ, r₁ - r₂⟫_ℝ)
    let f₂ : Bool → ℂ := fun _ ↦ (1 : ℂ)
    have hpt : (fun ω : Plane2D × Bool ↦
        starRingEnd ℂ (bochnerSurfaceField R₀ φ_R A₀ ω r₁) *
          bochnerSurfaceField R₀ φ_R A₀ ω r₂) =
        fun ω ↦ f₁ ω.1 * f₂ ω.2 := by
      ext ⟨ξ, b⟩; dsimp only [f₁, f₂]
      have h1 : bochnerSurfaceField R₀ φ_R A₀ (ξ, b) r₁ =
          (if b then (1 : ℂ) else -1) *
            reflectionOp (fun _ ↦ R₀) (fun _ ↦ φ_R) (fun _ ↦ A₀) r₁ *
            fourierPhase ⟪ξ, r₁⟫_ℝ := rfl
      have h2 : bochnerSurfaceField R₀ φ_R A₀ (ξ, b) r₂ =
          (if b then (1 : ℂ) else -1) *
            reflectionOp (fun _ ↦ R₀) (fun _ ↦ φ_R) (fun _ ↦ A₀) r₂ *
            fourierPhase ⟪ξ, r₂⟫_ℝ := rfl
      rw [h1, h2, map_mul, map_mul]
      have hsign : starRingEnd ℂ (if b then (1 : ℂ) else -1) * (if b then (1 : ℂ) else -1) = 1 := by
        cases b <;> simp
      have hrefl : starRingEnd ℂ (reflectionOp (fun _ ↦ R₀) (fun _ ↦ φ_R) (fun _ ↦ A₀) r₁) *
          reflectionOp (fun _ ↦ R₀) (fun _ ↦ φ_R) (fun _ ↦ A₀) r₂ =
          ((‖R₀‖ ^ 2 * ‖A₀‖ ^ 2 : ℝ) : ℂ) := by
        rw [← coherentMutualCoherence_apply, coherentMutualCoherence_reflectionOp_const]
      have hchar : starRingEnd ℂ (fourierPhase ⟪ξ, r₁⟫_ℝ) * fourierPhase ⟪ξ, r₂⟫_ℝ =
          fourierPhase (-⟪ξ, r₁ - r₂⟫_ℝ) := by
        rw [conj_fourierPhase, ← fourierPhase_add, inner_sub_right]; ring_nf
      calc (starRingEnd ℂ (if b then (1 : ℂ) else -1) *
            starRingEnd ℂ (reflectionOp (fun _ ↦ R₀) (fun _ ↦ φ_R) (fun _ ↦ A₀) r₁) *
            starRingEnd ℂ (fourierPhase ⟪ξ, r₁⟫_ℝ)) *
            ((if b then (1 : ℂ) else -1) *
              reflectionOp (fun _ ↦ R₀) (fun _ ↦ φ_R) (fun _ ↦ A₀) r₂ *
              fourierPhase ⟪ξ, r₂⟫_ℝ)
          = (starRingEnd ℂ (if b then (1 : ℂ) else -1) * (if b then (1 : ℂ) else -1)) *
              (starRingEnd ℂ (reflectionOp (fun _ ↦ R₀) (fun _ ↦ φ_R) (fun _ ↦ A₀) r₁) *
                reflectionOp (fun _ ↦ R₀) (fun _ ↦ φ_R) (fun _ ↦ A₀) r₂) *
              (starRingEnd ℂ (fourierPhase ⟪ξ, r₁⟫_ℝ) * fourierPhase ⟪ξ, r₂⟫_ℝ) := by ring
        _ = (((‖R₀‖ ^ 2 * ‖A₀‖ ^ 2 : ℝ) : ℂ) * fourierPhase (-⟪ξ, r₁ - r₂⟫_ℝ)) * (1 : ℂ) := by
            rw [hsign, hrefl, hchar]; ring
    change (∫ ω, starRingEnd ℂ (bochnerSurfaceField R₀ φ_R A₀ ω r₁) *
        bochnerSurfaceField R₀ φ_R A₀ ω r₂
      ∂((bochnerSpectralMeasure g).prod bochnerSignMeasure)) = _
    rw [hpt, MeasureTheory.integral_prod_mul f₁ f₂, integral_const, probReal_univ, one_smul,
      mul_one, bochnerSpectralMeasure_def,
      TauCeti.Probability.integral_withDensity_ofReal hg.aemeasurable (.of_forall hg_nonneg)]
    have hsmul : (fun ξ : Plane2D ↦ g ξ • f₁ ξ) =
        fun ξ ↦ ((‖R₀‖ ^ 2 * ‖A₀‖ ^ 2 : ℝ) : ℂ) *
          (Real.fourierChar (-⟪ξ, r₁ - r₂⟫_ℝ) • (g ξ : ℂ)) := by
      ext ξ; dsimp only [f₁]
      rw [Complex.real_smul, fourierChar_smul_eq]
      ring
    rw [hsmul, integral_const_mul, MeasureTheory.fourierSpectrumKernel_apply, Real.fourier_eq]
  exact ⟨h_eq, h_eq.trans (encodedSurfaceMutualCoherence_const _ R₀ φ_R A₀ r₁ r₂).symm⟩

/-- **Normalized VCZ Stochastic Surface-Field Realization**: for any integrable nonnegative source
intensity `I_s` with positive total power `0 < ∫ ρ, I_s ρ` and `λ, z ≠ 0`, the normalized VCZ
spectral density `g_norm(u) = vczScaledSource I_s lam z u / ((λ z)² ∫ ρ, I_s ρ)` defines a
probability measure `bochnerEnsembleMeasure g_norm` under which `bochnerSurfaceField R₀ φ_R A₀`
has zero mean everywhere and spatial mutual coherence equal to the normalized VCZ surface mutual
coherence. -/
theorem spatialMutualCoherence_bochnerSurfaceField_vcz_normalized
    {I_s : Plane2D → ℝ} (hI : Integrable I_s) (hI_nonneg : ∀ ρ, 0 ≤ I_s ρ)
    (hI_pos : 0 < ∫ ρ, I_s ρ) {lam z : ℝ} (hlam : lam ≠ 0) (hz : z ≠ 0)
    (R₀ : ℂ) (φ_R : ℝ) (A₀ : ℂ) :
    let Z : ℝ := (lam * z) ^ 2 * ∫ ρ, I_s ρ
    let g_norm : Plane2D → ℝ := fun u ↦ vczScaledSource I_s lam z u / Z
    IsProbabilityMeasure (bochnerEnsembleMeasure g_norm) ∧
      (∀ r, ∫ ω, bochnerSurfaceField R₀ φ_R A₀ ω r ∂(bochnerEnsembleMeasure g_norm) = 0) ∧
      (∀ r₁ r₂,
        spatialMutualCoherence (bochnerEnsembleMeasure g_norm) (bochnerSurfaceField R₀ φ_R A₀)
            r₁ r₂ =
          encodedSurfaceMutualCoherence
            (fun x y ↦ vczSurfaceKernel I_s lam z x y / vczSurfaceKernel I_s lam z 0 0)
            (fun _ ↦ R₀) (fun _ ↦ φ_R) (fun _ ↦ A₀) r₁ r₂) := by
  dsimp only
  set Z : ℝ := (lam * z) ^ 2 * ∫ ρ, I_s ρ
  have hZ_pos : 0 < Z := mul_pos (sq_pos_of_ne_zero (mul_ne_zero hlam hz)) hI_pos
  let g_norm : Plane2D → ℝ := fun u ↦ vczScaledSource I_s lam z u / Z
  have hg_int : Integrable g_norm :=
    (integrable_vczScaledSource hI hlam hz).div_const Z
  have hg_nonneg : ∀ u, 0 ≤ g_norm u := fun u ↦
    div_nonneg (vczScaledSource_nonneg hI_nonneg lam z u) hZ_pos.le
  have hg_one : ∫ u, g_norm u = 1 := by
    dsimp only [g_norm]
    rw [integral_div, integral_vczScaledSource]
    exact div_self hZ_pos.ne'
  refine ⟨isProbabilityMeasure_bochnerEnsembleMeasure hg_int hg_nonneg hg_one,
    fun r ↦ integral_bochnerSurfaceField_eq_zero hg_int hg_nonneg R₀ φ_R A₀ r,
    fun r₁ r₂ ↦ ?_⟩
  rw [(spatialMutualCoherence_bochnerSurfaceField hg_int hg_nonneg R₀ φ_R A₀ r₁ r₂).2]
  congr 1; ext x y
  rw [MeasureTheory.fourierSpectrumKernel_apply, vczSurfaceKernel_diag, vczSurfaceKernel_def,
    MeasureTheory.fourierSpectrumKernel_apply, Real.fourier_eq, Real.fourier_eq]
  have hpt : (fun v : Plane2D ↦ Real.fourierChar (-⟪v, x - y⟫_ℝ) • (g_norm v : ℂ)) =
      fun v ↦ (1 / (Z : ℂ)) * (Real.fourierChar (-⟪v, x - y⟫_ℝ) •
        (vczScaledSource I_s lam z v : ℂ)) := by
    ext v; dsimp only [g_norm]
    rw [Circle.smul_def, Circle.smul_def]; push_cast; ring
  rw [hpt, integral_const_mul]
  dsimp only [Z]; ring

/-- **Additive Coherent-Background plus Bochner-Fluctuation Identity**: adding the deterministic
mean field `B₀ = R₀ exp(i φ_R) A₀` to the zero-mean `bochnerSurfaceField R₀ φ_R A₀` on the
probability space `bochnerEnsembleMeasure g` (`∫ ξ, g ξ = 1`) preserves mean `B₀` and yields
spatial mutual coherence `(‖R₀‖² * ‖A₀‖²) * (1 + fourierSpectrumKernel g r₁ r₂)`. -/
theorem bochnerAdditive_mean_and_mutualCoherence {g : Plane2D → ℝ}
    (hg : Integrable g) (hg_nonneg : ∀ ξ, 0 ≤ g ξ) (hg_one : ∫ ξ, g ξ = 1)
    (R₀ : ℂ) (φ_R : ℝ) (A₀ : ℂ) :
    let B₀ : ℂ := reflectionOp (fun _ ↦ R₀) (fun _ ↦ φ_R) (fun _ ↦ A₀) 0
    let U_add : Plane2D × Bool → Plane2D → ℂ := fun ω r ↦ B₀ + bochnerSurfaceField R₀ φ_R A₀ ω r
    (∀ r, ∫ ω, U_add ω r ∂(bochnerEnsembleMeasure g) = B₀) ∧
      (∀ r₁ r₂,
        spatialMutualCoherence (bochnerEnsembleMeasure g) U_add r₁ r₂ =
          ((‖R₀‖ ^ 2 * ‖A₀‖ ^ 2 : ℝ) : ℂ) * (1 + MeasureTheory.fourierSpectrumKernel g r₁ r₂)) := by
  dsimp only
  set B₀ : ℂ := reflectionOp (fun _ ↦ R₀) (fun _ ↦ φ_R) (fun _ ↦ A₀) 0
  have := isProbabilityMeasure_bochnerEnsembleMeasure hg hg_nonneg hg_one
  have hB₀_norm : starRingEnd ℂ B₀ * B₀ = ((‖R₀‖ ^ 2 * ‖A₀‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj']; dsimp only [B₀]; rw [norm_reflectionOp]; push_cast; ring
  refine ⟨fun r ↦ ?_, fun r₁ r₂ ↦ ?_⟩
  · rw [integral_add (integrable_const B₀)
        (integrable_bochnerSurfaceField hg hg_nonneg R₀ φ_R A₀ r),
      integral_const, probReal_univ, one_smul,
      integral_bochnerSurfaceField_eq_zero hg hg_nonneg R₀ φ_R A₀ r, add_zero]
  · rw [spatialMutualCoherence_apply]
    let Δ : Plane2D × Bool → Plane2D → ℂ := bochnerSurfaceField R₀ φ_R A₀
    have hexp : (fun ω ↦ starRingEnd ℂ (B₀ + Δ ω r₁) * (B₀ + Δ ω r₂)) =
        fun ω ↦ (starRingEnd ℂ B₀ * B₀ + starRingEnd ℂ B₀ * Δ ω r₂) +
          (starRingEnd ℂ (Δ ω r₁) * B₀ + starRingEnd ℂ (Δ ω r₁) * Δ ω r₂) := by
      ext ω; rw [map_add]; ring
    have hi1 : Integrable (fun _ : Plane2D × Bool ↦ starRingEnd ℂ B₀ * B₀)
        (bochnerEnsembleMeasure g) := integrable_const _
    have hi2 : Integrable (fun ω ↦ starRingEnd ℂ B₀ * Δ ω r₂) (bochnerEnsembleMeasure g) :=
      (integrable_bochnerSurfaceField hg hg_nonneg R₀ φ_R A₀ r₂).const_mul _
    have hi3 : Integrable (fun ω ↦ starRingEnd ℂ (Δ ω r₁) * B₀) (bochnerEnsembleMeasure g) :=
      (Complex.conjCLE.toContinuousLinearMap.integrable_comp
        (integrable_bochnerSurfaceField hg hg_nonneg R₀ φ_R A₀ r₁)).mul_const B₀
    have hi4 : Integrable (fun ω ↦ starRingEnd ℂ (Δ ω r₁) * Δ ω r₂)
        (bochnerEnsembleMeasure g) := by
      refine Integrable.of_bound ?_ ((‖R₀‖ * ‖A₀‖) * (‖R₀‖ * ‖A₀‖)) (.of_forall fun ω ↦ ?_)
      · exact ((Complex.conjCLE.continuous.comp_aestronglyMeasurable
          (integrable_bochnerSurfaceField hg hg_nonneg R₀ φ_R A₀ r₁).aestronglyMeasurable).mul
          (integrable_bochnerSurfaceField hg hg_nonneg R₀ φ_R A₀ r₂).aestronglyMeasurable)
      · rw [norm_mul, Complex.norm_conj]
        have hb : ∀ r, ‖Δ ω r‖ = ‖R₀‖ * ‖A₀‖ := fun r ↦ by
          dsimp only [Δ]; rw [bochnerSurfaceField_apply, norm_mul, norm_mul, norm_reflectionOp]
          have hs : ‖(if ω.2 then (1 : ℂ) else -1)‖ = 1 := by cases ω.2 <;> simp
          rw [hs, Circle.norm_coe, one_mul, mul_one]
        rw [hb r₁, hb r₂]
    have hi12 : Integrable (fun ω ↦
        starRingEnd ℂ B₀ * B₀ + starRingEnd ℂ B₀ * Δ ω r₂) (bochnerEnsembleMeasure g) :=
      hi1.add hi2
    have hi34 : Integrable (fun ω ↦
        starRingEnd ℂ (Δ ω r₁) * B₀ + starRingEnd ℂ (Δ ω r₁) * Δ ω r₂)
        (bochnerEnsembleMeasure g) :=
      hi3.add hi4
    rw [hexp, integral_add hi12 hi34, integral_add hi1 hi2,
      integral_add hi3 hi4, integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_bochnerSurfaceField_eq_zero hg hg_nonneg R₀ φ_R A₀ r₂, mul_zero, add_zero,
      integral_mul_const, integral_conj,
      integral_bochnerSurfaceField_eq_zero hg hg_nonneg R₀ φ_R A₀ r₁, map_zero, zero_mul,
      zero_add]
    have hcorr : (∫ ω, starRingEnd ℂ (Δ ω r₁) * Δ ω r₂ ∂(bochnerEnsembleMeasure g)) =
        ((‖R₀‖ ^ 2 * ‖A₀‖ ^ 2 : ℝ) : ℂ) * MeasureTheory.fourierSpectrumKernel g r₁ r₂ := by
      simpa only [Δ, spatialMutualCoherence_apply] using
        (spatialMutualCoherence_bochnerSurfaceField hg hg_nonneg R₀ φ_R A₀ r₁ r₂).1
    rw [hcorr, hB₀_norm]; ring

/-- Gaussian-regularized paraxial Fresnel propagation kernel on `ℝ²`. -/
def regParaxialFresnelKernel (z lam ε : ℝ) (u : Plane2D) : ℂ :=
  Complex.exp (Complex.I * ((wavenumber lam * z : ℝ) : ℂ)) *
    MeasureTheory.fresnelRegKernel (Real.pi / (lam * z)) ε u

/-- Unfolding identity for `regParaxialFresnelKernel`. -/
theorem regParaxialFresnelKernel_def (z lam ε : ℝ) :
    regParaxialFresnelKernel z lam ε = fun u ↦
      Complex.exp (Complex.I * ((wavenumber lam * z : ℝ) : ℂ)) *
        MeasureTheory.fresnelRegKernel (Real.pi / (lam * z)) ε u := by
  unfold regParaxialFresnelKernel; rfl

@[simp, grind =]
theorem regParaxialFresnelKernel_apply (z lam ε : ℝ) (u : Plane2D) :
    regParaxialFresnelKernel z lam ε u =
      Complex.exp (Complex.I * ((wavenumber lam * z : ℝ) : ℂ)) *
        MeasureTheory.fresnelRegKernel (Real.pi / (lam * z)) ε u := by
  unfold regParaxialFresnelKernel; rfl

/-- At `ε = 0`, `regParaxialFresnelKernel z lam 0 (r - r') = paraxialFresnelKernel z lam r r'`. -/
theorem regParaxialFresnelKernel_zero {z lam : ℝ} (hz : z ≠ 0) (hlam : lam ≠ 0)
    (r r' : Plane2D) :
    regParaxialFresnelKernel z lam 0 (r - r') = paraxialFresnelKernel z lam r r' := by
  rw [regParaxialFresnelKernel_apply, MeasureTheory.fresnelRegKernel_apply,
    finrank_euclideanSpace_fin, paraxialFresnelKernel_apply]
  have hone : (((2 : ℕ) : ℝ) / 2 : ℝ) = 1 := by norm_num
  have hpi : (Real.pi : ℂ) / ((Real.pi / (lam * z) : ℝ) : ℂ) = ((lam * z : ℝ) : ℂ) := by
    push_cast; field_simp [Real.pi_ne_zero, hlam, hz]
  have harg : -(((0 : ℝ) : ℂ) - Complex.I * ((Real.pi / (lam * z) : ℝ) : ℂ)) *
      (‖r - r'‖ : ℂ) ^ 2 = Complex.I * (((wavenumber lam / (2 * z)) * ‖r - r'‖ ^ 2 : ℝ) : ℂ) := by
    rw [wavenumber_apply]; push_cast; field_simp [hz, hlam]; ring
  rw [hone, Complex.ofReal_one, Complex.cpow_one, hpi, harg]; ring

/-- Gaussian-regularized Fresnel propagation of a unit constant field: for `z > 0`, `λ > 0`, and
every `r ∈ ℝ²`, `∫ r', regParaxialFresnelKernel z lam ε (r - r') → exp(i k z)` as `ε → 0⁺`. -/
theorem tendsto_integral_regParaxialFresnelKernel {z lam : ℝ} (hz : 0 < z) (hlam : 0 < lam)
    (r : Plane2D) : Tendsto (fun ε : ℝ ↦ ∫ r', regParaxialFresnelKernel z lam ε (r - r'))
      (𝓝[>] 0) (𝓝 (Complex.exp (Complex.I * ((wavenumber lam * z : ℝ) : ℂ)))) := by
  have hα : Real.pi / (lam * z) ≠ 0 := div_ne_zero Real.pi_ne_zero (mul_ne_zero hlam.ne' hz.ne')
  have heq : ∀ ε : ℝ, (∫ r', regParaxialFresnelKernel z lam ε (r - r')) =
      Complex.exp (Complex.I * ((wavenumber lam * z : ℝ) : ℂ)) *
        𝓕 (MeasureTheory.fresnelRegKernel (E := Plane2D) (Real.pi / (lam * z)) ε) 0 := fun ε ↦ by
    rw [integral_sub_left_eq_self (fun u ↦ regParaxialFresnelKernel z lam ε u) volume r]
    simp only [regParaxialFresnelKernel_apply]; rw [integral_const_mul, Real.fourier_eq]
    exact congrArg _ (integral_congr_ae (.of_forall fun u ↦ by simp))
  simp_rw [heq]
  have hlim0 := MeasureTheory.tendsto_fourier_fresnelRegKernel (E := Plane2D) hα 0
  simp only [norm_zero, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, Complex.exp_zero] at hlim0
  simpa using tendsto_const_nhds.mul hlim0

private lemma conj_mul_regParaxialFresnelKernel (z lam ε : ℝ) (u₁ u₂ : Plane2D) :
    starRingEnd ℂ (regParaxialFresnelKernel z lam ε u₁) * regParaxialFresnelKernel z lam ε u₂ =
      starRingEnd ℂ (MeasureTheory.fresnelRegKernel (Real.pi / (lam * z)) ε u₁) *
        MeasureTheory.fresnelRegKernel (Real.pi / (lam * z)) ε u₂ := by
  rw [regParaxialFresnelKernel_apply, regParaxialFresnelKernel_apply, map_mul]
  have hunit : starRingEnd ℂ (Complex.exp (Complex.I * ((wavenumber lam * z : ℝ) : ℂ))) *
      Complex.exp (Complex.I * ((wavenumber lam * z : ℝ) : ℂ)) = 1 := by
    rw [mul_comm, Complex.mul_conj', mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]; simp
  linear_combination starRingEnd ℂ (MeasureTheory.fresnelRegKernel (Real.pi / (lam * z)) ε u₁) *
    MeasureTheory.fresnelRegKernel (Real.pi / (lam * z)) ε u₂ * hunit

/-- Four-point Fresnel SECT--VCZ Equivalence for `K_S(r, r') = κ * vczSurfaceKernel I_s lam z`:
regularized propagated coherence converges to `(‖R₀‖² * ‖A₀‖²) * κ * vczSurfaceKernel`. -/
theorem tendsto_propagatedMutualCoherence_vczSurfaceKernel_mul
    {I_s : Plane2D → ℝ} (hI : Integrable I_s) {z lam : ℝ} (hz : 0 < z) (hlam : 0 < lam)
    {K_S : Plane2D → Plane2D → ℂ} {κ : ℂ}
    (hK_S : ∀ r r', K_S r r' = κ * vczSurfaceKernel I_s lam z r r')
    (R₀ : ℂ) (φ_R : ℝ) (A₀ : ℂ) (r₁ r₂ : Plane2D) :
    Tendsto (fun ε : ℝ ↦
        propagatedMutualCoherence (fun r r' ↦ regParaxialFresnelKernel z lam ε (r - r'))
          (encodedSurfaceMutualCoherence K_S (fun _ ↦ R₀) (fun _ ↦ φ_R) (fun _ ↦ A₀)) r₁ r₂)
      (𝓝[>] 0) (𝓝 (((‖R₀‖ ^ 2 * ‖A₀‖ ^ 2 : ℝ) : ℂ) * κ * vczSurfaceKernel I_s lam z r₁ r₂)) := by
  have hα : Real.pi / (lam * z) ≠ 0 := div_ne_zero Real.pi_ne_zero (mul_ne_zero hlam.ne' hz.ne')
  have hg : Integrable (vczScaledSource I_s lam z) :=
    integrable_vczScaledSource hI hlam.ne' hz.ne'
  have heq : ∀ ε : ℝ,
      propagatedMutualCoherence (fun r r' ↦ regParaxialFresnelKernel z lam ε (r - r'))
        (encodedSurfaceMutualCoherence K_S (fun _ ↦ R₀) (fun _ ↦ φ_R) (fun _ ↦ A₀)) r₁ r₂ =
      (((‖R₀‖ ^ 2 * ‖A₀‖ ^ 2 : ℝ) : ℂ) * κ) * ∫ r₁', ∫ r₂',
        starRingEnd ℂ (MeasureTheory.fresnelRegKernel (Real.pi / (lam * z)) ε (r₁ - r₁')) *
          MeasureTheory.fresnelRegKernel (Real.pi / (lam * z)) ε (r₂ - r₂') *
          MeasureTheory.fourierSpectrumKernel (vczScaledSource I_s lam z) r₁' r₂' := fun ε ↦ by
    rw [propagatedMutualCoherence_apply, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun _ ↦ ?_)
    dsimp only; rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun _ ↦ ?_)
    dsimp only; rw [conj_mul_regParaxialFresnelKernel, encodedSurfaceMutualCoherence_const,
      hK_S, vczSurfaceKernel_def]; ring
  simp_rw [heq]; rw [vczSurfaceKernel_def]
  exact tendsto_const_nhds.mul
    (MeasureTheory.tendsto_fresnelFourPoint_fourierSpectrumKernel hα hg r₁ r₂)

/-- Exact unit-proportionality SECT--VCZ Equivalence (`κ = 1`) for `vczSurfaceKernel`. -/
theorem tendsto_propagatedMutualCoherence_vczSurfaceKernel
    {I_s : Plane2D → ℝ} (hI : Integrable I_s) {z lam : ℝ} (hz : 0 < z) (hlam : 0 < lam)
    (R₀ : ℂ) (φ_R : ℝ) (A₀ : ℂ) (r₁ r₂ : Plane2D) :
    Tendsto (fun ε : ℝ ↦
        propagatedMutualCoherence (fun r r' ↦ regParaxialFresnelKernel z lam ε (r - r'))
          (encodedSurfaceMutualCoherence (vczSurfaceKernel I_s lam z)
            (fun _ ↦ R₀) (fun _ ↦ φ_R) (fun _ ↦ A₀)) r₁ r₂)
      (𝓝[>] 0) (𝓝 (((‖R₀‖ ^ 2 * ‖A₀‖ ^ 2 : ℝ) : ℂ) * vczSurfaceKernel I_s lam z r₁ r₂)) := by
  simpa using tendsto_propagatedMutualCoherence_vczSurfaceKernel_mul hI hz hlam
    (K_S := vczSurfaceKernel I_s lam z) (κ := 1) (fun _ _ ↦ (one_mul _).symm) R₀ φ_R A₀ r₁ r₂

/-- Proportionality form of SECT--VCZ Equivalence relative to `vczMutualCoherence C` (`C ≠ 0`)
with explicit proportionality constant `(‖R₀‖² * ‖A₀‖²) * κ / C`. -/
theorem tendsto_propagatedMutualCoherence_vczMutualCoherence
    {I_s : Plane2D → ℝ} (hI : Integrable I_s) {z lam : ℝ} (hz : 0 < z) (hlam : 0 < lam)
    {K_S : Plane2D → Plane2D → ℂ} {κ C : ℂ} (hC : C ≠ 0)
    (hK_S : ∀ r r', K_S r r' = κ * vczSurfaceKernel I_s lam z r r')
    (R₀ : ℂ) (φ_R : ℝ) (A₀ : ℂ) (r₁ r₂ : Plane2D) :
    Tendsto (fun ε : ℝ ↦
        propagatedMutualCoherence (fun r r' ↦ regParaxialFresnelKernel z lam ε (r - r'))
          (encodedSurfaceMutualCoherence K_S (fun _ ↦ R₀) (fun _ ↦ φ_R) (fun _ ↦ A₀)) r₁ r₂)
      (𝓝[>] 0) (𝓝 (((((‖R₀‖ ^ 2 * ‖A₀‖ ^ 2 : ℝ) : ℂ) * κ / C) *
        vczMutualCoherence C I_s lam z r₁ r₂))) := by
  have hprop : (((‖R₀‖ ^ 2 * ‖A₀‖ ^ 2 : ℝ) : ℂ) * κ / C) *
      vczMutualCoherence C I_s lam z r₁ r₂ =
      ((‖R₀‖ ^ 2 * ‖A₀‖ ^ 2 : ℝ) : ℂ) * κ * vczSurfaceKernel I_s lam z r₁ r₂ := by
    rw [vczMutualCoherence_apply]; field_simp [hC]
  rw [hprop]
  exact tendsto_propagatedMutualCoherence_vczSurfaceKernel_mul hI hz hlam hK_S R₀ φ_R A₀ r₁ r₂

/-- Unitary `L²(ℝ²; ℂ)` Fresnel-multiplier SECT--VCZ invariance on `L¹(ℝ²; ℂ) ∩ L²(ℝ²; ℂ)`. -/
theorem inner_paraxialPropCLM_stationarySurfaceCLM_vczSurfaceKernel
    (I_s : Plane2D → ℝ) (z lam : ℝ)
    (hk : Integrable (fun x : Plane2D ↦ vczSurfaceKernel I_s lam z x 0))
    {u : Plane2D → ℂ} (hu₁ : Integrable u) (hu₂ : MemLp u 2) :
    inner ℂ (paraxialPropCLM z lam (hu₂.toLp u))
        (stationarySurfaceCLM (fun x ↦ vczSurfaceKernel I_s lam z x 0) hk
          (paraxialPropCLM z lam (hu₂.toLp u))) =
      ∫ r₁, ∫ r₂, starRingEnd ℂ (u r₁) * vczSurfaceKernel I_s lam z r₁ r₂ * u r₂ := by
  rw [paraxialPropCLM_apply, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
  have hunit : starRingEnd ℂ (Complex.exp (Complex.I * ((wavenumber lam * z : ℝ) : ℂ))) *
      Complex.exp (Complex.I * ((wavenumber lam * z : ℝ) : ℂ)) = 1 := by
    rw [mul_comm, Complex.mul_conj', mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]; simp
  rw [hunit, one_mul, stationarySurfaceCLM_def,
    MeasureTheory.fresnelMultiplierCLM_stationaryCoherence_invariant
      (Real.pi * lam * z) hk hu₁ hu₂,
    MeasureTheory.inner_convMultiplierCLM_toLp_eq_integral hk hu₁ hu₂]
  refine integral_congr_ae (.of_forall fun r₁ ↦ ?_)
  dsimp only; rw [MeasureTheory.kernelConvOp_apply, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun r₂ ↦ by
    dsimp only; rw [vczSurfaceKernel_apply, vczSurfaceKernel_apply, sub_zero]; ring)

/-! ### Section 2.5: Surface-Encoded Coherence Transformation -/

/-- Explicit surface field integral formula acting on a reflected coherent field. -/
theorem surfaceCoherenceOp_reflectionOp_apply (K_S : Plane2D → Plane2D → ℂ)
    (R : Plane2D → ℂ) (φ_s : Plane2D → ℝ) (U_i : Plane2D → ℂ) (r : Plane2D) :
    surfaceCoherenceOp K_S (reflectionOp R φ_s U_i) r =
      ∫ r', K_S r r' * (R r' * Complex.exp (Complex.I * (φ_s r' : ℂ)) * U_i r') := by
  simp [surfaceCoherenceOp_apply, reflectionOp_apply]

/-- Rank-one mutual coherence of the deterministic integral field `surfaceCoherenceOp K_S` for
uniform reflection `R₀` and uniform plane wave `A₀`. -/
theorem coherentMutualCoherence_surfaceCoherenceOp_uniform
    (K_S : Plane2D → Plane2D → ℂ) (R₀ : ℂ) (φ_s : Plane2D → ℝ) (A₀ : ℂ) (r₁ r₂ : Plane2D) :
    coherentMutualCoherence
        (surfaceCoherenceOp K_S (reflectionOp (fun _ ↦ R₀) φ_s (fun _ ↦ A₀))) r₁ r₂ =
      ((‖R₀‖ ^ 2 * ‖A₀‖ ^ 2 : ℝ) : ℂ) *
        (∫ r₁', starRingEnd ℂ (K_S r₁ r₁') * Complex.exp (-Complex.I * (φ_s r₁' : ℂ))) *
        (∫ r₂', K_S r₂ r₂' * Complex.exp (Complex.I * (φ_s r₂' : ℂ))) := by
  have hfac : ∀ r : Plane2D,
      (∫ r', K_S r r' * (R₀ * Complex.exp (Complex.I * (φ_s r' : ℂ)) * A₀)) =
        (R₀ * A₀) * ∫ r', K_S r r' * Complex.exp (Complex.I * (φ_s r' : ℂ)) := fun r ↦ by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)
  have hconj : starRingEnd ℂ (∫ r₁', K_S r₁ r₁' * Complex.exp (Complex.I * (φ_s r₁' : ℂ))) =
      ∫ r₁', starRingEnd ℂ (K_S r₁ r₁') * Complex.exp (-Complex.I * (φ_s r₁' : ℂ)) := by
    rw [← integral_conj]; refine integral_congr_ae (.of_forall fun r₁' ↦ ?_)
    dsimp only; rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hnorm : starRingEnd ℂ (R₀ * A₀) * (R₀ * A₀) = ((‖R₀‖ ^ 2 * ‖A₀‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj', norm_mul]; push_cast; ring
  rw [coherentMutualCoherence_apply, surfaceCoherenceOp_reflectionOp_apply,
    surfaceCoherenceOp_reflectionOp_apply, hfac r₁, hfac r₂, map_mul, hconj]
  linear_combination
    (∫ r₁', starRingEnd ℂ (K_S r₁ r₁') * Complex.exp (-Complex.I * (φ_s r₁' : ℂ))) *
      (∫ r₂', K_S r₂ r₂' * Complex.exp (Complex.I * (φ_s r₂' : ℂ))) * hnorm

/-- Flat-surface stationary mutual-coherence formula for `(r, r') ↦ k_S (r - r')`, constant
phase `φ₀`, uniform reflection `R₀`, and uniform plane wave `A₀`. -/
theorem encodedSurfaceMutualCoherence_stationary_flat (k_S : Plane2D → ℂ)
    (R₀ : ℂ) (φ₀ : ℝ) (A₀ : ℂ) (r₁ r₂ : Plane2D) :
    encodedSurfaceMutualCoherence (fun r r' ↦ k_S (r - r'))
        (fun _ ↦ R₀) (fun _ ↦ φ₀) (fun _ ↦ A₀) r₁ r₂ =
      ((‖R₀‖ ^ 2 * ‖A₀‖ ^ 2 : ℝ) : ℂ) * k_S (r₁ - r₂) :=
  encodedSurfaceMutualCoherence_const (fun r r' ↦ k_S (r - r')) R₀ φ₀ A₀ r₁ r₂

/-- Spatial autocorrelation kernel `∫ r', conj(k_half(r₁ - r')) * k_half(r₂ - r')` induced by
convolving `k_half` against spatially uncorrelated unit-variance rough-surface fluctuations. -/
def autocorrelationKernel (k_half : Plane2D → ℂ) (r₁ r₂ : Plane2D) : ℂ :=
  ∫ r', starRingEnd ℂ (k_half (r₁ - r')) * k_half (r₂ - r')

/-- Unfolding identity for `autocorrelationKernel`. -/
theorem autocorrelationKernel_def (k_half : Plane2D → ℂ) :
    autocorrelationKernel k_half =
      fun r₁ r₂ ↦ ∫ r', starRingEnd ℂ (k_half (r₁ - r')) * k_half (r₂ - r') := by
  unfold autocorrelationKernel; rfl

@[simp, grind =]
theorem autocorrelationKernel_apply (k_half : Plane2D → ℂ) (r₁ r₂ : Plane2D) :
    autocorrelationKernel k_half r₁ r₂ =
      ∫ r', starRingEnd ℂ (k_half (r₁ - r')) * k_half (r₂ - r') := by
  unfold autocorrelationKernel; rfl

/-- Spatial stationarity of `autocorrelationKernel k_half`. -/
theorem autocorrelationKernel_stationary (k_half : Plane2D → ℂ) (r₁ r₂ : Plane2D) :
    autocorrelationKernel k_half r₁ r₂ = autocorrelationKernel k_half (r₁ - r₂) 0 := by
  rw [autocorrelationKernel_apply, autocorrelationKernel_apply,
    ← integral_add_right_eq_self
      (fun u ↦ starRingEnd ℂ (k_half (r₁ - u)) * k_half (r₂ - u)) r₂]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  have h1 : r₁ - (u + r₂) = r₁ - r₂ - u := by abel
  have h2 : r₂ - (u + r₂) = 0 - u := by abel
  rw [h1, h2]

/-- Hermitian symmetry of `autocorrelationKernel k_half`. -/
theorem autocorrelationKernel_hermitian (k_half : Plane2D → ℂ) (r₁ r₂ : Plane2D) :
    starRingEnd ℂ (autocorrelationKernel k_half r₂ r₁) = autocorrelationKernel k_half r₁ r₂ := by
  rw [autocorrelationKernel_apply, autocorrelationKernel_apply, ← integral_conj]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp [mul_comm])

private lemma fourier_sub_left_eq {f : Plane2D → ℂ} (x₀ ξ : Plane2D) :
    𝓕 (fun r' ↦ f (x₀ - r')) ξ = fourierPhase (-⟪x₀, ξ⟫_ℝ) * 𝓕 f (-ξ) := by
  rw [Real.fourier_eq, ← integral_sub_left_eq_self
    (fun r' ↦ Real.fourierChar (-⟪r', ξ⟫_ℝ) • f (x₀ - r')) volume x₀]
  simp only [sub_sub_cancel]; rw [Real.fourier_eq, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  have hchar : fourierPhase (-⟪x₀, ξ⟫_ℝ) * fourierPhase (-⟪u, -ξ⟫_ℝ) =
      fourierPhase (-⟪x₀ - u, ξ⟫_ℝ) := by
    rw [← fourierPhase_add, inner_sub_left, inner_neg_right]; congr 1; ring
  rw [fourierChar_smul_eq, fourierChar_smul_eq, ← mul_assoc, hchar]

private lemma integrable_sub_left {f : Plane2D → ℂ} (hf : Integrable f) (x₀ : Plane2D) :
    Integrable (fun r' ↦ f (x₀ - r')) :=
  (hf.comp_neg.comp_sub_right x₀).congr (.of_forall fun _ ↦ by dsimp only; rw [neg_sub])

private lemma memLp_sub_left_two {f : Plane2D → ℂ} (hf : MemLp f 2) (x₀ : Plane2D) :
    MemLp (fun r' ↦ f (x₀ - r')) 2 :=
  ((hf.comp_measurePreserving (Measure.measurePreserving_neg volume)).comp_measurePreserving
    (measurePreserving_sub_right volume x₀)).ae_eq
    (.of_forall fun _ ↦ by simp only [Function.comp_apply, neg_sub])

/-- Wiener--Khinchin Bochner representation of `autocorrelationKernel` on `L¹ ∩ L²`. -/
theorem autocorrelationKernel_eq_fourierSpectrumKernel
    {k_half : Plane2D → ℂ} (hk₁ : Integrable k_half) (hk₂ : MemLp k_half 2) (r₁ r₂ : Plane2D) :
    autocorrelationKernel k_half r₁ r₂ =
      MeasureTheory.fourierSpectrumKernel (fun ξ ↦ ‖𝓕 k_half ξ‖ ^ 2) r₁ r₂ := by
  have hf₁₂ : MemLp (fun r' ↦ k_half (r₁ - r')) 2 := memLp_sub_left_two hk₂ r₁
  have hf₂₂ : MemLp (fun r' ↦ k_half (r₂ - r')) 2 := memLp_sub_left_two hk₂ r₂
  have hinner_sp : autocorrelationKernel k_half r₁ r₂ =
      inner ℂ (hf₁₂.toLp _) (hf₂₂.toLp _) := by
    rw [autocorrelationKernel_apply, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hf₁₂.coeFn_toLp, hf₂₂.coeFn_toLp] with r' h₁ h₂
    rw [h₁, h₂, RCLike.inner_apply, mul_comm]
  have hplanch : inner ℂ (hf₁₂.toLp _) (hf₂₂.toLp _) =
      inner ℂ (𝓕 (hf₁₂.toLp _) : Lp ℂ 2 (volume : Measure Plane2D))
        (𝓕 (hf₂₂.toLp _) : Lp ℂ 2 (volume : Measure Plane2D)) :=
    ((Lp.fourierTransformₗᵢ Plane2D ℂ).inner_map_map (hf₁₂.toLp _) (hf₂₂.toLp _)).symm
  rw [hinner_sp, hplanch, L2.inner_def]
  have hfour_ae : (∫ ξ : Plane2D,
      inner ℂ ((𝓕 (hf₁₂.toLp _) : Lp ℂ 2 (volume : Measure Plane2D)) ξ)
        ((𝓕 (hf₂₂.toLp _) : Lp ℂ 2 (volume : Measure Plane2D)) ξ)) =
      ∫ ξ : Plane2D, fourierPhase (-⟪-ξ, r₁ - r₂⟫_ℝ) * ((‖𝓕 k_half (-ξ)‖ ^ 2 : ℝ) : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [(integrable_sub_left hk₁ r₁).coeFn_fourier_toLp hf₁₂,
      (integrable_sub_left hk₁ r₂).coeFn_fourier_toLp hf₂₂] with ξ h₁ h₂
    rw [h₁, h₂, RCLike.inner_apply, fourier_sub_left_eq, fourier_sub_left_eq, map_mul,
      conj_fourierPhase]
    have hph : fourierPhase (-⟪r₂, ξ⟫_ℝ) * fourierPhase (- -⟪r₁, ξ⟫_ℝ) =
        fourierPhase (-⟪-ξ, r₁ - r₂⟫_ℝ) := by
      rw [← fourierPhase_add, inner_neg_left, inner_sub_right, real_inner_comm r₁ ξ,
        real_inner_comm r₂ ξ]; congr 1; ring
    have hnsq : 𝓕 k_half (-ξ) * starRingEnd ℂ (𝓕 k_half (-ξ)) =
        ((‖𝓕 k_half (-ξ)‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj']; push_cast; rfl
    rw [mul_mul_mul_comm, hph, hnsq]
  rw [hfour_ae, ← integral_neg_eq_self
    (fun ξ : Plane2D ↦ fourierPhase (-⟪-ξ, r₁ - r₂⟫_ℝ) * ((‖𝓕 k_half (-ξ)‖ ^ 2 : ℝ) : ℂ)) volume,
    MeasureTheory.fourierSpectrumKernel_apply, Real.fourier_eq]
  exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; rw [neg_neg, fourierChar_smul_eq])

/-- Finite-configuration positive semidefiniteness of `autocorrelationKernel k_half`. -/
theorem posSemidef_autocorrelationKernel {k_half : Plane2D → ℂ}
    (hk₁ : Integrable k_half) (hk₂ : MemLp k_half 2) {n : ℕ} (x : Fin n → Plane2D) :
    Matrix.PosSemidef (fun i j ↦ autocorrelationKernel k_half (x i) (x j)) := by
  have hg : Integrable (fun ξ : Plane2D ↦ ‖𝓕 k_half ξ‖ ^ 2) :=
    (hk₁.memLp_fourier_two hk₂).integrable_norm_pow (by norm_num)
  have heq : (fun i j ↦ autocorrelationKernel k_half (x i) (x j)) =
      fun i j ↦ MeasureTheory.fourierSpectrumKernel (fun ξ ↦ ‖𝓕 k_half ξ‖ ^ 2) (x i) (x j) := by
    ext i j; exact autocorrelationKernel_eq_fourierSpectrumKernel hk₁ hk₂ (x i) (x j)
  rw [heq]; exact MeasureTheory.posSemidef_fourierSpectrumKernel hg (fun _ ↦ sq_nonneg _) x

/-- Continuous quadratic-form positive semidefiniteness of `autocorrelationKernel k_half`. -/
theorem integral_conj_mul_autocorrelationKernel_nonneg {k_half : Plane2D → ℂ}
    (hk₁ : Integrable k_half) (hk₂ : MemLp k_half 2) {ψ : Plane2D → ℂ} (hψ : Integrable ψ) :
    0 ≤ (∫ r₁, ∫ r₂, starRingEnd ℂ (ψ r₁) * autocorrelationKernel k_half r₁ r₂ * ψ r₂).re ∧
      (∫ r₁, ∫ r₂, starRingEnd ℂ (ψ r₁) * autocorrelationKernel k_half r₁ r₂ * ψ r₂).im = 0 := by
  have hg : Integrable (fun ξ : Plane2D ↦ ‖𝓕 k_half ξ‖ ^ 2) :=
    (hk₁.memLp_fourier_two hk₂).integrable_norm_pow (by norm_num)
  have heq : (∫ r₁, ∫ r₂, starRingEnd ℂ (ψ r₁) * autocorrelationKernel k_half r₁ r₂ * ψ r₂) =
      ∫ r₁, ∫ r₂, starRingEnd ℂ (ψ r₁) *
        MeasureTheory.fourierSpectrumKernel (fun ξ ↦ ‖𝓕 k_half ξ‖ ^ 2) r₁ r₂ * ψ r₂ :=
    integral_congr_ae (.of_forall fun _ ↦ integral_congr_ae (.of_forall fun _ ↦ by
      dsimp only; rw [autocorrelationKernel_eq_fourierSpectrumKernel hk₁ hk₂]))
  rw [heq]; exact MeasureTheory.integral_conj_mul_fourierSpectrumKernel_nonneg
    hg (fun _ ↦ sq_nonneg _) hψ

/-! ### Section 2.2.1: Circular and Gaussian Source Equivalence Corollaries -/

/-- Normalized Airy (jinc) spatial coherence kernel equal to `1` for `r = r'` and
`2 J₁(κ_freq ‖r - r'‖) / (κ_freq ‖r - r'‖)` for `r ≠ r'`. -/
def airyCoherenceKernel (κ_freq : ℝ) (r r' : Plane2D) : ℂ :=
  if r = r' then 1
  else ((2 * Real.besselJ 1 (κ_freq * ‖r - r'‖) / (κ_freq * ‖r - r'‖) : ℝ) : ℂ)

/-- Unfolding identity for `airyCoherenceKernel`. -/
theorem airyCoherenceKernel_def (κ_freq : ℝ) :
    airyCoherenceKernel κ_freq = fun r r' ↦ if r = r' then 1
      else ((2 * Real.besselJ 1 (κ_freq * ‖r - r'‖) / (κ_freq * ‖r - r'‖) : ℝ) : ℂ) := by
  unfold airyCoherenceKernel; rfl

@[simp, grind =]
theorem airyCoherenceKernel_apply (κ_freq : ℝ) (r r' : Plane2D) :
    airyCoherenceKernel κ_freq r r' = if r = r' then 1
      else ((2 * Real.besselJ 1 (κ_freq * ‖r - r'‖) / (κ_freq * ‖r - r'‖) : ℝ) : ℂ) := by
  unfold airyCoherenceKernel; rfl

/-- Polar-radial Bessel-zero integral identity reducing the circular-disk radial integral on
`[0, R]` for `Δr ≠ 0` to the unnormalized Airy jinc formula. -/
theorem radial_besselJ_zero_airy_integral (I₀ R : ℝ) {lam z : ℝ}
    (hlam : lam ≠ 0) (hz : z ≠ 0) {Δr : Plane2D} (hΔ : Δr ≠ 0) :
    2 * Real.pi * I₀ *
        (∫ ρ in (0 : ℝ)..R, ρ * Real.besselJ 0 ((2 * Real.pi * ‖Δr‖ / (lam * z)) * ρ)) =
      I₀ * Real.pi * R ^ 2 * (2 * Real.besselJ 1 (2 * Real.pi * R * ‖Δr‖ / (lam * z)) /
        (2 * Real.pi * R * ‖Δr‖ / (lam * z))) := by
  have ha : 2 * Real.pi * ‖Δr‖ / (lam * z) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (norm_ne_zero_iff.mpr hΔ))
      (mul_ne_zero hlam hz)
  rw [MeasureTheory.integral_mul_besselJ_zero ha]
  by_cases hR : R = 0
  · subst hR; simp
  · have harg : 2 * Real.pi * ‖Δr‖ / (lam * z) * R = 2 * Real.pi * R * ‖Δr‖ / (lam * z) := by ring
    rw [harg]; field_simp [Real.pi_ne_zero, hR, norm_ne_zero_iff.mpr hΔ, hlam, hz]

private lemma ofReal_re_uniformDisk2D (I₀ R : ℝ) :
    (fun ρ : Plane2D ↦ (((MeasureTheory.uniformDisk2D I₀ R ρ).re : ℝ) : ℂ)) =
      MeasureTheory.uniformDisk2D I₀ R := by
  ext ρ; rw [MeasureTheory.uniformDisk2D_apply]; split_ifs <;> simp

/-- Identification of `airyCoherenceKernel κ_freq` (`κ_freq > 0`) as the Bochner--Fourier
coherence kernel of the unit-mass uniform disk spectral density of radius `κ_freq / (2π)`. -/
theorem airyCoherenceKernel_eq_fourierSpectrumKernel {κ_freq : ℝ} (hκ : 0 < κ_freq)
    (r r' : Plane2D) :
    airyCoherenceKernel κ_freq r r' = MeasureTheory.fourierSpectrumKernel
      (fun ξ : Plane2D ↦ (MeasureTheory.uniformDisk2D
        (1 / (Real.pi * (κ_freq / (2 * Real.pi)) ^ 2)) (κ_freq / (2 * Real.pi)) ξ).re) r r' := by
  set R : ℝ := κ_freq / (2 * Real.pi)
  have hR : 0 < R := div_pos hκ (by positivity)
  have h2piR : 2 * Real.pi * R = κ_freq := by dsimp only [R]; field_simp [Real.pi_ne_zero]
  rw [MeasureTheory.fourierSpectrumKernel_apply, ofReal_re_uniformDisk2D,
    airyCoherenceKernel_apply]
  by_cases hrr' : r = r'
  · subst hrr'; simp only [↓reduceIte, sub_self, MeasureTheory.fourier_uniformDisk2D_zero _ hR.le]
    have h1 : (1 / (Real.pi * R ^ 2)) * Real.pi * R ^ 2 = 1 := by
      field_simp [Real.pi_ne_zero, hR.ne']
    rw [h1, Complex.ofReal_one]
  · simp only [hrr', ↓reduceIte]
    rw [MeasureTheory.fourier_uniformDisk2D_ne_zero _ hR.le (sub_ne_zero.mpr hrr'), h2piR]
    congr 1; field_simp [Real.pi_ne_zero, hR.ne']

/-- Exact unnormalized VCZ Fourier transform of a uniform circular source disk of radius `R > 0`
at spatial frequency `(1 / (λ z)) • (r - r')`. -/
theorem fourier_uniformDisk2D_vcz (I₀ : ℝ) {R lam z : ℝ}
    (hR : 0 < R) (hlam : 0 < lam) (hz : 0 < z) (r r' : Plane2D) :
    𝓕 (fun ρ : Plane2D ↦ (((MeasureTheory.uniformDisk2D I₀ R ρ).re : ℝ) : ℂ))
        ((1 / (lam * z)) • (r - r')) =
      ((I₀ * Real.pi * R ^ 2 : ℝ) : ℂ) *
        airyCoherenceKernel (2 * Real.pi * R / (lam * z)) r r' := by
  rw [ofReal_re_uniformDisk2D, airyCoherenceKernel_apply]
  by_cases hrr' : r = r'
  · subst hrr'; simp [MeasureTheory.fourier_uniformDisk2D_zero I₀ hR.le]
  · have hc_pos : 0 < 1 / (lam * z) := by positivity
    have hξ_ne : ((1 / (lam * z)) • (r - r')) ≠ 0 :=
      smul_ne_zero hc_pos.ne' (sub_ne_zero.mpr hrr')
    simp only [hrr', ↓reduceIte]
    rw [MeasureTheory.fourier_uniformDisk2D_ne_zero I₀ hR.le hξ_ne,
      norm_smul, Real.norm_of_nonneg hc_pos.le]
    have harg : 2 * Real.pi * R * (1 / (lam * z) * ‖r - r'‖) =
        2 * Real.pi * R / (lam * z) * ‖r - r'‖ := by ring
    rw [harg, Complex.ofReal_mul]

/-- Circular Source Equivalence (spatial source radius `θ`): normalizing by `I₀ * π * θ²` yields
`airyCoherenceKernel (2π θ / (λ z)) r r'`. -/
theorem fourier_uniformDisk2D_vcz_normalized {I₀ θ lam z : ℝ}
    (hI₀ : 0 < I₀) (hθ : 0 < θ) (hlam : 0 < lam) (hz : 0 < z) (r r' : Plane2D) :
    𝓕 (fun ρ : Plane2D ↦ (((MeasureTheory.uniformDisk2D I₀ θ ρ).re : ℝ) : ℂ))
        ((1 / (lam * z)) • (r - r')) / ((I₀ * Real.pi * θ ^ 2 : ℝ) : ℂ) =
      airyCoherenceKernel (2 * Real.pi * θ / (lam * z)) r r' ∧
    𝓕 (fun ρ : Plane2D ↦ (((MeasureTheory.uniformDisk2D I₀ θ ρ).re : ℝ) : ℂ)) 0 =
      ((I₀ * Real.pi * θ ^ 2 : ℝ) : ℂ) := by
  have hden : ((I₀ * Real.pi * θ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  exact ⟨by rw [fourier_uniformDisk2D_vcz I₀ hθ hlam hz r r', mul_div_cancel_left₀ _ hden],
    by rw [ofReal_re_uniformDisk2D, MeasureTheory.fourier_uniformDisk2D_zero I₀ hθ.le]⟩

/-- Circular Source Equivalence (angular radius `θ`, physical radius `z * θ`, angular diameter
`2 * θ`): normalizing by `I₀ * π * (z * θ)²` yields `airyCoherenceKernel (2π θ / λ) r r'`. -/
theorem fourier_angularDisk_radius_vcz_normalized {I₀ θ lam z : ℝ}
    (hI₀ : 0 < I₀) (hθ : 0 < θ) (hlam : 0 < lam) (hz : 0 < z) (r r' : Plane2D) :
    𝓕 (fun ρ : Plane2D ↦ (((MeasureTheory.uniformDisk2D I₀ (z * θ) ρ).re : ℝ) : ℂ))
        ((1 / (lam * z)) • (r - r')) / ((I₀ * Real.pi * (z * θ) ^ 2 : ℝ) : ℂ) =
      airyCoherenceKernel (2 * Real.pi * θ / lam) r r' := by
  have h := (fourier_uniformDisk2D_vcz_normalized hI₀ (mul_pos hz hθ) hlam hz r r').1
  have hfreq : 2 * Real.pi * (z * θ) / (lam * z) = 2 * Real.pi * θ / lam := by
    field_simp [hz.ne', hlam.ne']
  rwa [hfreq] at h

/-- Circular Source Equivalence (angular diameter `D_θ > 0`, angular radius `D_θ / 2`, physical
radius `z * (D_θ / 2)`): normalizing yields `airyCoherenceKernel (π D_θ / λ) r r'`. -/
theorem fourier_angularDisk_diameter_vcz_normalized {I₀ D_θ lam z : ℝ}
    (hI₀ : 0 < I₀) (hD : 0 < D_θ) (hlam : 0 < lam) (hz : 0 < z) (r r' : Plane2D) :
    𝓕 (fun ρ : Plane2D ↦ (((MeasureTheory.uniformDisk2D I₀ (z * (D_θ / 2)) ρ).re : ℝ) : ℂ))
        ((1 / (lam * z)) • (r - r')) / ((I₀ * Real.pi * (z * (D_θ / 2)) ^ 2 : ℝ) : ℂ) =
      airyCoherenceKernel (Real.pi * D_θ / lam) r r' := by
  have h := fourier_angularDisk_radius_vcz_normalized hI₀ (half_pos hD) hlam hz r r'
  have hfreq : 2 * Real.pi * (D_θ / 2) / lam = Real.pi * D_θ / lam := by ring
  rwa [hfreq] at h

/-- Admissibility of the circular-source Airy coherence kernel: for `θ > 0` and `λ > 0`,
`airyCoherenceKernel (2π θ / λ)` is admissible with coherence length `ρ_c = λ / (2π θ)`. -/
theorem isAdmissibleCoherenceKernel_airyCoherenceKernel {θ lam : ℝ}
    (hθ : 0 < θ) (hlam : 0 < lam) :
    IsAdmissibleCoherenceKernel
      (airyCoherenceKernel (2 * Real.pi * θ / lam)) (lam / (2 * Real.pi * θ)) := by
  rw [isAdmissibleCoherenceKernel_iff]
  set κ : ℝ := 2 * Real.pi * θ / lam; set ρ_c : ℝ := lam / (2 * Real.pi * θ)
  have hκ : 0 < κ := by positivity
  have hρ : 0 < ρ_c := by positivity
  set R : ℝ := κ / (2 * Real.pi)
  set g : Plane2D → ℝ := fun ξ ↦ (MeasureTheory.uniformDisk2D (1 / (Real.pi * R ^ 2)) R ξ).re
  have hg_int : Integrable g := (MeasureTheory.integrable_uniformDisk2D _ R).re
  have hg_nonneg : ∀ ξ : Plane2D, 0 ≤ g ξ := fun ξ ↦ by
    dsimp only [g]; rw [MeasureTheory.uniformDisk2D_apply]
    split_ifs
    · rw [Complex.ofReal_re]; positivity
    · simp
  refine ⟨hρ, fun r r' ↦ ?_, fun ψ hψ ↦ ?_, fun r ↦ by simp [airyCoherenceKernel_apply], ?_⟩
  · rw [airyCoherenceKernel_eq_fourierSpectrumKernel hκ,
      airyCoherenceKernel_eq_fourierSpectrumKernel hκ]
    exact (MeasureTheory.fourierSpectrumKernel_hermitian hg_int r r').symm
  · have heq : (∫ r, ∫ r', starRingEnd ℂ (ψ r) * airyCoherenceKernel κ r r' * ψ r') =
        ∫ r, ∫ r', starRingEnd ℂ (ψ r) * MeasureTheory.fourierSpectrumKernel g r r' * ψ r' :=
      integral_congr_ae (.of_forall fun _ ↦ integral_congr_ae (.of_forall fun _ ↦ by
        dsimp only [g, R]; rw [airyCoherenceKernel_eq_fourierSpectrumKernel hκ]))
    rw [heq]
    exact MeasureTheory.integral_conj_mul_fourierSpectrumKernel_nonneg hg_int hg_nonneg hψ
  · refine ⟨fun t : ℝ ↦ if t = 0 then 1 else ((2 * Real.besselJ 1 t / t : ℝ) : ℂ), fun r r' ↦ ?_⟩
    have hscale : ‖r - r'‖ / ρ_c = κ * ‖r - r'‖ := by
      dsimp only [κ, ρ_c]; field_simp [Real.pi_ne_zero, hθ.ne', hlam.ne']
    rw [airyCoherenceKernel_apply, hscale]
    by_cases hrr' : r = r'
    · subst hrr'; simp
    · have hne : κ * ‖r - r'‖ ≠ 0 :=
        mul_ne_zero hκ.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hrr'))
      simp only [hrr', hne, ↓reduceIte]

private lemma ofReal_gaussian2D_eq_scaledGaussian2D (I₀ σ : ℝ) :
    (fun ρ : Plane2D ↦ ((I₀ * Real.exp (-‖ρ‖ ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ)) =
      MeasureTheory.scaledGaussian2D I₀ σ := by
  ext ρ; rw [MeasureTheory.scaledGaussian2D_apply, Complex.ofReal_mul, Complex.ofReal_exp]
  congr 2; push_cast; ring

/-- Gaussian Source Equivalence (spatial RMS width `σ_θ`): evaluating the VCZ Fourier transform
of `ρ ↦ I₀ * exp(-‖ρ‖² / (2 σ_θ²))` at `(1 / (λ z)) • (r - r')` and normalizing by
`I₀ * (2π σ_θ²)` yields `exp(-2π² σ_θ² ‖r - r'‖² / (λ z)²)`. -/
theorem fourier_scaledGaussian2D_vcz_normalized {I₀ σ_θ lam z : ℝ}
    (hI₀ : 0 < I₀) (hσ : 0 < σ_θ) (hlam : 0 < lam) (hz : 0 < z) (r r' : Plane2D) :
    𝓕 (fun ρ : Plane2D ↦ ((I₀ * Real.exp (-‖ρ‖ ^ 2 / (2 * σ_θ ^ 2)) : ℝ) : ℂ))
        ((1 / (lam * z)) • (r - r')) / ((I₀ * (2 * Real.pi * σ_θ ^ 2) : ℝ) : ℂ) =
      Complex.exp (-((2 * Real.pi ^ 2 * σ_θ ^ 2 * ‖r - r'‖ ^ 2 / (lam * z) ^ 2 : ℝ) : ℂ)) ∧
    𝓕 (fun ρ : Plane2D ↦ ((I₀ * Real.exp (-‖ρ‖ ^ 2 / (2 * σ_θ ^ 2)) : ℝ) : ℂ)) 0 =
      ((I₀ * (2 * Real.pi * σ_θ ^ 2) : ℝ) : ℂ) := by
  have hc_pos : 0 < 1 / (lam * z) := by positivity
  have hden : ((I₀ * (2 * Real.pi * σ_θ ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  rw [ofReal_gaussian2D_eq_scaledGaussian2D]
  refine ⟨?_, by rw [MeasureTheory.fourier_scaledGaussian2D I₀ hσ.ne' 0]; simp⟩
  rw [MeasureTheory.fourier_scaledGaussian2D I₀ hσ.ne' ((1 / (lam * z)) • (r - r')),
    norm_smul, Real.norm_of_nonneg hc_pos.le, Complex.ofReal_mul,
    mul_div_cancel_left₀ _ hden, Complex.ofReal_exp]
  congr 1; push_cast; field_simp [hlam.ne', hz.ne']

/-- Gaussian Source Equivalence (angular RMS width `σ_θ`, physical RMS width `z * σ_θ`):
normalizing by `I₀ * (2π (z σ_θ)²)` yields
`exp(-2π² σ_θ² ‖r - r'‖² / λ²) = gaussianCoherenceKernel (λ / (2π σ_θ)) r r'`. -/
theorem fourier_angularGaussian_vcz_normalized {I₀ σ_θ lam z : ℝ}
    (hI₀ : 0 < I₀) (hσ : 0 < σ_θ) (hlam : 0 < lam) (hz : 0 < z) (r r' : Plane2D) :
    𝓕 (fun ρ : Plane2D ↦ ((I₀ * Real.exp (-‖ρ‖ ^ 2 / (2 * (z * σ_θ) ^ 2)) : ℝ) : ℂ))
        ((1 / (lam * z)) • (r - r')) / ((I₀ * (2 * Real.pi * (z * σ_θ) ^ 2) : ℝ) : ℂ) =
      Complex.exp (-((2 * Real.pi ^ 2 * σ_θ ^ 2 * ‖r - r'‖ ^ 2 / lam ^ 2 : ℝ) : ℂ)) ∧
    Complex.exp (-((2 * Real.pi ^ 2 * σ_θ ^ 2 * ‖r - r'‖ ^ 2 / lam ^ 2 : ℝ) : ℂ)) =
      gaussianCoherenceKernel (lam / (2 * Real.pi * σ_θ)) r r' := by
  have h1 := (fourier_scaledGaussian2D_vcz_normalized hI₀ (mul_pos hz hσ) hlam hz r r').1
  have hexp : 2 * Real.pi ^ 2 * (z * σ_θ) ^ 2 * ‖r - r'‖ ^ 2 / (lam * z) ^ 2 =
      2 * Real.pi ^ 2 * σ_θ ^ 2 * ‖r - r'‖ ^ 2 / lam ^ 2 := by field_simp [hlam.ne', hz.ne']
  rw [hexp] at h1
  refine ⟨h1, ?_⟩
  rw [gaussianCoherenceKernel_apply]
  congr 1; push_cast; field_simp [Real.pi_ne_zero, hσ.ne', hlam.ne']

end Papers.arxiv_2505_17754
