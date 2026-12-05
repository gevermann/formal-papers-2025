module
/- Source paper attribution (adapted work):
   Authors: Saad Qadeer, Panos Stinis, and Hui Wan.
   Title: "Stabilizing PDE--ML coupled systems", arXiv:2506.19274 (2025-10-23),
   https://arxiv.org/abs/2506.19274. Copyright (c) 2025 Saad Qadeer, Panos Stinis, Hui Wan.
   Source licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode; provided without warranties per
   Section 5). Adapted into an AI-generated Lean 4 formalization; no author endorsement is
   implied. -/

public import PaperLib.Analysis.IntegralEquation.Volterra.Resolvent
public import PaperLib.NumericalAnalysis.Quadrature.GaussHermite
public import PaperLib.Probability.Distributions.HermiteLpNorm
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Basis

import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Mori–Zwanzig Ensemble Inner Products, Hermite Quadrature, and Volterra Memory Kernels

Formalization of the Mori–Zwanzig ensemble inner product, rescaled multivariate Hermite basis,
probabilist Gauss–Hermite quadrature, and Volterra memory-kernel system from Section 3 (with
Section 4 dimension and grid counts) of Saad Qadeer, Panos Stinis, and Hui Wan,
*Stabilizing PDE--ML coupled systems* (`arXiv:2506.19274`).

## Main declarations

* `mzResolvedMeasure`, `mzMeasure`,
  `mzInner`, `mzInner_eq_resolved_integral`,
  `dirac_fiber_condExp_eq`, `mzInner_sub_proj_left`,
  `mzInner_proj_left`: Gaussian–Dirac Mori–Zwanzig product measure, ensemble
  inner product, conditional expectation fiber identity, and orthogonal projection identity.
* `scaledHermiteBasis`,
  `integral_scaledHermiteBasis_mul_scaledHermiteBasis`,
  `mzInner_scaledHermiteBasis`,
  `coeFn_gaussianHermitePiBasis_eq_scaledHermiteBasis`,
  `hasSum_gaussianHermitePiBasis_expansion`,
  `hasDerivAt_aeval_scaled_hermite`,
  `boundedDegreeMultiIndices`,
  `card_boundedDegreeMultiIndices`,
  `card_boundedDegreeMultiIndices_six_one`,
  `card_boundedDegreeMultiIndices_six_three`: rescaled multivariate Hermite
  basis (built on `ProbabilityTheory.normHermite`), orthonormality, `L²` expansion, 1D derivative,
  and binomial count $\binom{N_{\mathrm{rom}} + d}{d}$.
* `integral_gaussian_density_standardize`,
  `integral_gaussianReal_eq_std_lebesgue`,
  `integral_gaussianReal_eq_gaussHermite_quadrature`,
  `tensorGaussHermiteNode`, `tensorGaussHermiteEval_affine_apply`,
  `card_tensorGaussHermiteGrid`, `card_fin_six_fin_four`,
  `integral_mzResolvedMeasure_prod_eval_eq_tensorQuadrature`: affine Gaussian
  standardization, rescaled probabilist Gauss–Hermite quadrature exactness (built on
  `Quadrature.gaussHermiteNodes`, `Quadrature.gaussHermiteWeight`, `Quadrature.gaussHermiteEval`,
  and `Quadrature.tensorGaussHermiteEval`), and $N_q^{N_{\mathrm{rom}}}$ tensor grids
  ($4^6 = 4096$).
* `IsMemoryKernelSolutionOn`, `mzMemoryForcing`,
  `mzMemoryMatrix`, `mzMemoryKernel`,
  `mzMemoryKernel_eq_of_expansion`,
  `memoryKernel_eq_forcing_sub_sum_integral`,
  `IsMemoryKernelSolutionOn.eqOn`,
  `exists_isMemoryKernelSolutionOn_and_eqOn`,
  `IsTrapezoidalMemoryStep`, `trapezoidalMemoryRHS`,
  `isTrapezoidalMemoryStep_iff_mul_eq`,
  `existsUnique_trapezoidalMemoryStep`,
  `exists_pos_forall_isUnit_trapezoidalMemorySysMatrix`,
  `sum_integral_memory_time_reversal`,
  `integral_sum_memory_eq_sum_integral_time_reversal`: inner-product derivation
  of the memory-kernel Volterra system, global existence and uniqueness on $[0, T]$, trapezoidal
  timestep linear system, and time-reversal convolution identity.

## Source correspondence

* `\label{SecMemoryLap}` (`VBSurrogate_arxiv.tex`, lines 236–305, 474):
  `\label{WeightFcn}`, `\label{MemKernels2}`.
* `\label{NLExg}` (`VBSurrogate_arxiv.tex`, line 319): `hasDerivAt_aeval_scaled_hermite`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_19274

open MeasureTheory ProbabilityTheory Polynomial Finset
open scoped NNReal ENNReal Nat Topology

/-! ### 1. Mori–Zwanzig Gaussian–Dirac Ensemble Measure and Inner Product -/

section EnsembleMeasure
variable {n : ℕ}

/-- Product Gaussian probability measure on the `n` resolved coordinates `(Fin n → ℝ)`. -/
def mzResolvedMeasure (μ σ : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i ↦ gaussianReal (μ i) ⟨(σ i) ^ 2, sq_nonneg (σ i)⟩
theorem mzResolvedMeasure_def (μ σ : Fin n → ℝ) : mzResolvedMeasure μ σ =
    Measure.pi fun i ↦ gaussianReal (μ i) ⟨(σ i) ^ 2, sq_nonneg (σ i)⟩ := by rfl
private lemma sigmaFinite_coord_gaussian (μ σ : Fin n → ℝ) (i : Fin n) :
    SigmaFinite (gaussianReal (μ i) ⟨(σ i) ^ 2, sq_nonneg (σ i)⟩) := by
  have := instIsProbabilityMeasureGaussianReal (μ i) ⟨(σ i) ^ 2, sq_nonneg (σ i)⟩; infer_instance
/-- `mzResolvedMeasure μ σ` is a probability measure for all parameter vectors `μ` and `σ`. -/
instance instIsProbabilityMeasureMzResolvedMeasure (μ σ : Fin n → ℝ) :
    IsProbabilityMeasure (mzResolvedMeasure μ σ) := by
  rw [mzResolvedMeasure_def]
  have := fun i ↦ instIsProbabilityMeasureGaussianReal (μ i) ⟨(σ i) ^ 2, sq_nonneg (σ i)⟩
  infer_instance
/-- `mzResolvedMeasure μ σ` is σ-finite. -/
instance instSigmaFiniteMzResolvedMeasure (μ σ : Fin n → ℝ) :
    SigmaFinite (mzResolvedMeasure μ σ) := inferInstance

/-- Full Mori–Zwanzig ensemble probability measure on `(Fin n → ℝ) × (Fin m → ℝ)`. -/
def mzMeasure (m : ℕ) (μ σ : Fin n → ℝ) : Measure ((Fin n → ℝ) × (Fin m → ℝ)) :=
  (mzResolvedMeasure μ σ).prod (Measure.dirac 0)
theorem mzMeasure_def (m : ℕ) (μ σ : Fin n → ℝ) :
    mzMeasure m μ σ = (mzResolvedMeasure μ σ).prod (Measure.dirac 0) := by rfl
/-- `mzMeasure m μ σ` is a probability measure on `(Fin n → ℝ) × (Fin m → ℝ)`. -/
instance instIsProbabilityMeasureMzMeasure (m : ℕ) (μ σ : Fin n → ℝ) :
    IsProbabilityMeasure (mzMeasure m μ σ) := by rw [mzMeasure_def]; infer_instance

/-- Integrating against `mzMeasure m μ σ` reduces to `xhat ↦ g (xhat, 0)` on `mzResolvedMeasure`. -/
theorem integral_mzMeasure (m : ℕ) (μ σ : Fin n → ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : (Fin n → ℝ) × (Fin m → ℝ) → E) :
    ∫ x, g x ∂(mzMeasure m μ σ) = ∫ xhat, g (xhat, 0) ∂(mzResolvedMeasure μ σ) := by
  rw [mzMeasure_def, Measure.prod_dirac]
  exact (measurableEmbedding_prod_mk_right (0 : Fin m → ℝ)).integral_map g

/-- Mori–Zwanzig ensemble inner product `∫ x, g₁ x * g₂ x ∂(mzMeasure m μ σ)`. -/
def mzInner (m : ℕ) (μ σ : Fin n → ℝ) (g₁ g₂ : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) : ℝ :=
  ∫ x, g₁ x * g₂ x ∂(mzMeasure m μ σ)
theorem mzInner_def (m : ℕ) (μ σ : Fin n → ℝ) (g₁ g₂ : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) :
    mzInner m μ σ g₁ g₂ = ∫ x, g₁ x * g₂ x ∂(mzMeasure m μ σ) := by rfl
/-- Reduction of `mzInner` to the Gaussian integral over resolved coordinates at `xtilde = 0`. -/
theorem mzInner_eq_resolved_integral (m : ℕ) (μ σ : Fin n → ℝ)
    (g₁ g₂ : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) :
    mzInner m μ σ g₁ g₂ = ∫ xhat, g₁ (xhat, 0) * g₂ (xhat, 0) ∂(mzResolvedMeasure μ σ) :=
  integral_mzMeasure m μ σ fun x ↦ g₁ x * g₂ x

/-- Conditional expectation fiber identity on unresolved variables under `Measure.dirac 0`. -/
theorem dirac_fiber_condExp_eq {m : ℕ} (g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) (xhat : Fin n → ℝ) :
    (∫ xtilde : Fin m → ℝ, g (xhat, xtilde) ∂(Measure.dirac 0)) /
        (Measure.dirac (0 : Fin m → ℝ)).real Set.univ = g (xhat, 0) := by
  rw [integral_dirac, probReal_univ, div_one]

/-- Orthogonal projection identity: `x ↦ g x - g (x.1, 0)` is orthogonal to `x ↦ h x.1`. -/
@[simp] theorem mzInner_sub_proj_left (m : ℕ) (μ σ : Fin n → ℝ)
    (g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) (h : (Fin n → ℝ) → ℝ) :
    mzInner m μ σ (fun x ↦ g x - g (x.1, 0)) (fun x ↦ h x.1) = 0 := by
  rw [mzInner_eq_resolved_integral]; simp
/-- Pairing `g` against `x ↦ h x.1` in `mzInner` equals pairing `x ↦ g (x.1, 0)` against `h`. -/
theorem mzInner_proj_left (m : ℕ) (μ σ : Fin n → ℝ)
    (g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) (h : (Fin n → ℝ) → ℝ) :
    mzInner m μ σ g (fun x ↦ h x.1) = mzInner m μ σ (fun x ↦ g (x.1, 0)) (fun x ↦ h x.1) := by
  rw [mzInner_eq_resolved_integral, mzInner_eq_resolved_integral]
end EnsembleMeasure

/-! ### 2. Affine Gaussian Standardization, Rescaled Hermite Basis, and Multi-Index Counts -/

section AffineStandardization

private def affineScaleHomeomorph (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) : ℝ ≃ₜ ℝ :=
  (Homeomorph.mulLeft₀ σ hσ).trans (Homeomorph.addRight μ)
private lemma gaussianReal_map_affine (μ σ : ℝ) :
    (gaussianReal 0 1).map (fun z : ℝ ↦ σ * z + μ) = gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ := by
  rw [show (fun z : ℝ ↦ σ * z + μ) = (· + μ) ∘ (σ * ·) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_add_const]; simp; rfl

/-- Integrating against `gaussianReal μ ⟨σ ^ 2, _⟩` (`σ ≠ 0`) standardizes to `gaussianReal 0 1`. -/
theorem integral_gaussianReal_standardize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (g : ℝ → E) :
    ∫ x : ℝ, g x ∂(gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) =
      ∫ z : ℝ, g (σ * z + μ) ∂(gaussianReal 0 1) := by
  rw [← gaussianReal_map_affine μ σ]
  exact integral_map_equiv (affineScaleHomeomorph μ hσ).toMeasurableEquiv g
private lemma gaussianPDFReal_sq_eq {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x =
      Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2)) / (σ * Real.sqrt (2 * Real.pi)) := by
  change (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2)) = _
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.sqrt_sq hσ.le,
    mul_comm (Real.sqrt (2 * Real.pi)) σ, inv_mul_eq_div]
/-- Lebesgue density form of `∫ x, g x ∂(gaussianReal μ ⟨σ ^ 2, _⟩)` for `0 < σ`. -/
theorem integral_gaussianReal_eq_lebesgue_density (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (g : ℝ → ℝ) :
    ∫ x : ℝ, g x ∂(gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) =
      ∫ x : ℝ, g x * (Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2)) / (σ * Real.sqrt (2 * Real.pi))) := by
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 := fun h0 ↦
    pow_ne_zero 2 hσ.ne' (congrArg Subtype.val h0)
  rw [integral_gaussianReal_eq_integral_smul hv]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [smul_eq_mul, gaussianPDFReal_sq_eq hσ x, mul_comm]

/-- Standardized Lebesgue integral representation of `gaussianReal μ ⟨σ ^ 2, _⟩` for `0 < σ`. -/
theorem integral_gaussianReal_eq_std_lebesgue (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (g : ℝ → ℝ) :
    ∫ x : ℝ, g x ∂(gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) =
      (1 / Real.sqrt (2 * Real.pi)) * ∫ z : ℝ, g (σ * z + μ) * Real.exp (-(z ^ 2) / 2) := by
  rw [integral_gaussianReal_standardize μ hσ.ne' g,
    integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one, one_div, neg_div]; ring

/-- One-dimensional affine Gaussian standardization identity for Lebesgue integrals (`0 < σ`). -/
theorem integral_gaussian_density_standardize (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (g : ℝ → ℝ) :
    ∫ x : ℝ, g x * (Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2)) / (σ * Real.sqrt (2 * Real.pi))) =
      (1 / Real.sqrt (2 * Real.pi)) * ∫ z : ℝ, g (σ * z + μ) * Real.exp (-(z ^ 2) / 2) := by
  rw [← integral_gaussianReal_eq_lebesgue_density μ hσ g,
    integral_gaussianReal_eq_std_lebesgue μ hσ g]

end AffineStandardization

section HermiteBasisAndDimension

/-- Rescaled multivariate probabilists' Hermite basis function indexed by `α : Fin n → ℕ`,
built on `ProbabilityTheory.normHermite`. -/
def scaledHermiteBasis {n : ℕ} (μ σ : Fin n → ℝ) (α : Fin n → ℕ) (xhat : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, normHermite (α i) ((xhat i - μ i) / σ i)
theorem scaledHermiteBasis_def {n : ℕ} (μ σ : Fin n → ℝ) (α : Fin n → ℕ) (xhat : Fin n → ℝ) :
    scaledHermiteBasis μ σ α xhat =
      ∏ i : Fin n, normHermite (α i) ((xhat i - μ i) / σ i) := by rfl
@[simp, grind =] theorem scaledHermiteBasis_zero {n : ℕ} (μ σ : Fin n → ℝ) (xhat : Fin n → ℝ) :
    scaledHermiteBasis μ σ 0 xhat = 1 := by simp [scaledHermiteBasis_def]

/-- Every rescaled multivariate Hermite basis function belongs to `L²(mzResolvedMeasure μ σ)`. -/
theorem memLp_scaledHermiteBasis {n : ℕ} (μ σ : Fin n → ℝ) (α : Fin n → ℕ) :
    MemLp (scaledHermiteBasis μ σ α) 2 (mzResolvedMeasure μ σ) := by
  have := sigmaFinite_coord_gaussian μ σ
  rw [mzResolvedMeasure_def, funext (scaledHermiteBasis_def μ σ α)]
  refine TauCeti.memLp_pi_prod (𝕜 := ℝ) (α := fun _ : Fin n ↦ ℝ)
    (μ := fun i : Fin n ↦ gaussianReal (μ i) ⟨(σ i) ^ 2, sq_nonneg (σ i)⟩)
    (f := fun i (x : ℝ) ↦ normHermite (α i) ((x - μ i) / σ i)) fun i ↦ ?_
  let q : ℝ[X] := ((TauCeti.hermiteℝ (α i)).comp (C (σ i)⁻¹ * (X - C (μ i)))) *
    C (Real.sqrt ((α i).factorial : ℝ))⁻¹
  refine (TauCeti.memLp_two_eval_gaussianReal (μ i) ⟨(σ i) ^ 2, sq_nonneg (σ i)⟩ q).congr_norm ?_ ?_
  · exact ((continuous_normHermite (α i)).comp
      (((continuous_id.sub continuous_const).div_const _))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x ↦ by
      simp [q, normHermite_eq_eval_hermiteℝ, div_eq_mul_inv, mul_comm (σ i)⁻¹]

private lemma integral_oneDim_scaledHermite_mul {μ σ : ℝ} (hσ : σ ≠ 0) (j k : ℕ) :
    ∫ x : ℝ, normHermite j ((x - μ) / σ) * normHermite k ((x - μ) / σ)
      ∂(gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) = if j = k then 1 else 0 := by
  rw [integral_gaussianReal_standardize μ hσ]
  simp_rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hσ]
  exact integral_normHermite_mul_normHermite_gaussianReal j k

/-- Exact orthonormality of `scaledHermiteBasis μ σ` under `mzResolvedMeasure μ σ` (`∀ i, 0 < σ i`).
-/
theorem integral_scaledHermiteBasis_mul_scaledHermiteBasis {n : ℕ} {μ σ : Fin n → ℝ}
    (hσ : ∀ i, 0 < σ i) (α β : Fin n → ℕ) :
    ∫ xhat, scaledHermiteBasis μ σ α xhat * scaledHermiteBasis μ σ β xhat
      ∂(mzResolvedMeasure μ σ) = if α = β then 1 else 0 := by
  classical
  have := sigmaFinite_coord_gaussian μ σ
  have hprod : (fun xhat : Fin n → ℝ ↦
      scaledHermiteBasis μ σ α xhat * scaledHermiteBasis μ σ β xhat) =
      fun xhat : Fin n → ℝ ↦ ∏ i : Fin n,
        (normHermite (α i) ((xhat i - μ i) / σ i) * normHermite (β i) ((xhat i - μ i) / σ i)) := by
    ext xhat; rw [scaledHermiteBasis_def, scaledHermiteBasis_def, ← Finset.prod_mul_distrib]
  rw [mzResolvedMeasure_def, hprod, integral_fintype_prod_eq_prod fun i x ↦
    normHermite (α i) ((x - μ i) / σ i) * normHermite (β i) ((x - μ i) / σ i),
    Finset.prod_congr rfl fun i _ ↦ integral_oneDim_scaledHermite_mul (hσ i).ne' (α i) (β i)]
  simp [Fintype.prod_boole, funext_iff]

/-- Exact orthonormality of `scaledHermiteBasis μ σ` lifted to `(Fin n → ℝ) × (Fin m → ℝ)` under
`mzInner`. -/
theorem mzInner_scaledHermiteBasis {n : ℕ} (m : ℕ) {μ σ : Fin n → ℝ} (hσ : ∀ i, 0 < σ i)
    (α β : Fin n → ℕ) :
    mzInner m μ σ (fun x ↦ scaledHermiteBasis μ σ α x.1)
      (fun x ↦ scaledHermiteBasis μ σ β x.1) = if α = β then 1 else 0 := by
  rw [mzInner_eq_resolved_integral, integral_scaledHermiteBasis_mul_scaledHermiteBasis hσ]

/-- Almost-everywhere agreement between `TauCeti.gaussianHermitePiBasis ℝ (Fin n) α` and
`scaledHermiteBasis 0 1 α`. -/
theorem coeFn_gaussianHermitePiBasis_eq_scaledHermiteBasis {n : ℕ} (α : Fin n → ℕ) :
    ⇑(TauCeti.gaussianHermitePiBasis ℝ (Fin n) α)
      =ᵐ[Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ)] scaledHermiteBasis 0 1 α := by
  filter_upwards [TauCeti.coeFn_gaussianHermitePiBasis ℝ (Fin n) α] with x hx
  simpa [scaledHermiteBasis_def, normHermite_def] using hx

/-- Complete `L²` orthonormal expansion in `TauCeti.gaussianHermitePiBasis ℝ (Fin n)`. -/
theorem hasSum_gaussianHermitePiBasis_expansion {n : ℕ}
    (g : Lp ℝ 2 (Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ))) :
    HasSum (fun α : Fin n → ℕ ↦
      inner ℝ (TauCeti.gaussianHermitePiBasis ℝ (Fin n) α) g •
        TauCeti.gaussianHermitePiBasis ℝ (Fin n) α) g := by
  simpa only [HilbertBasis.repr_apply_apply] using
    (TauCeti.gaussianHermitePiBasis ℝ (Fin n)).hasSum_repr g

/-- Chain-rule derivative of `x₁ ↦ He_j((x₁ - μ) / σ)` for `σ ≠ 0`. -/
theorem hasDerivAt_aeval_scaled_hermite (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (j : ℕ) (x₁ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ aeval ((x - μ) / σ) (hermite j))
      ((1 / σ) * aeval ((x₁ - μ) / σ) (Polynomial.derivative (hermite j))) x₁ := by
  have hlin : HasDerivAt (fun x : ℝ ↦ (x - μ) / σ) (1 / σ) x₁ :=
    (((hasDerivAt_id x₁).sub_const μ).div (hasDerivAt_const x₁ σ) hσ).congr_deriv
      (by field_simp [hσ]; simp)
  simpa [Function.comp_def, mul_comm] using
    ((hermite j).hasDerivAt_aeval ((x₁ - μ) / σ)).comp x₁ hlin

/-- Finite set of `n`-variate multi-indices `α : Fin n → ℕ` of total degree `∑ i, α i ≤ d`. -/
def boundedDegreeMultiIndices (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (d + 1)).filter fun α ↦ ∑ i, α i ≤ d
theorem boundedDegreeMultiIndices_def (n d : ℕ) :
    boundedDegreeMultiIndices n d = (Fintype.piFinset fun _ : Fin n ↦ Finset.range (d + 1)).filter
      fun α ↦ ∑ i, α i ≤ d := by rfl
@[simp, grind =] theorem mem_boundedDegreeMultiIndices_iff {n d : ℕ} {α : Fin n → ℕ} :
    α ∈ boundedDegreeMultiIndices n d ↔ ∑ i, α i ≤ d := by
  rw [boundedDegreeMultiIndices_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ Finset.mem_range.mpr ?_, h⟩⟩
  have := Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (mem_univ i); omega

private lemma sum_choose_hockey_stick (n d : ℕ) :
    ∑ j ∈ Finset.range (d + 1), (n + j).choose j = (n + 1 + d).choose d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih, show n + 1 + (d + 1) = (n + 1 + d) + 1 by omega,
      Nat.choose_succ_succ, show n + (d + 1) = n + 1 + d by omega]

/-- Exact binomial count `(boundedDegreeMultiIndices n d).card = (n + d).choose d`. -/
theorem card_boundedDegreeMultiIndices (n d : ℕ) :
    (boundedDegreeMultiIndices n d).card = (n + d).choose d := by
  induction n generalizing d with
  | zero =>
    have heq : boundedDegreeMultiIndices 0 d = {Fin.elim0} := by
      ext α; simp [Subsingleton.elim α Fin.elim0]
    rw [heq, Finset.card_singleton, zero_add, Nat.choose_self]
  | succ n ih =>
    let S := (Finset.range (d + 1)).sigma fun k ↦ boundedDegreeMultiIndices n (d - k)
    let f : ((_ : ℕ) × (Fin n → ℕ)) → (Fin (n + 1) → ℕ) := fun p ↦ Fin.cons p.1 p.2
    have hf_inj : Set.InjOn f S := fun p _ q _ hpq ↦ Sigma.ext
      (by simpa [f] using congrFun hpq 0)
      (by simp [show p.2 = q.2 from funext fun i ↦ by simpa [f] using congrFun hpq i.succ])
    have himg : S.image f = boundedDegreeMultiIndices (n + 1) d := by
      ext α; simp only [S, f, Finset.mem_image, Finset.mem_sigma, Finset.mem_range,
        mem_boundedDegreeMultiIndices_iff]
      refine ⟨?_, fun hα ↦ ?_⟩
      · rintro ⟨⟨k, β⟩, ⟨hk, hβ⟩, rfl⟩
        dsimp only at hk hβ ⊢; rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
        omega
      · rw [Fin.sum_univ_succ] at hα
        exact ⟨⟨α 0, Fin.tail α⟩, ⟨by dsimp only; omega, by dsimp only [Fin.tail]; omega⟩,
          Fin.cons_self_tail α⟩
    rw [← himg, Finset.card_image_of_injOn hf_inj, Finset.card_sigma]; simp_rw [ih]
    calc ∑ k ∈ Finset.range (d + 1), (n + (d - k)).choose (d - k)
        = ∑ k ∈ Finset.range (d + 1), (n + (d + 1 - 1 - k)).choose (d + 1 - 1 - k) := by simp
      _ = ∑ j ∈ Finset.range (d + 1), (n + j).choose j :=
          Finset.sum_range_reflect (fun j ↦ (n + j).choose j) (d + 1)
      _ = (n + 1 + d).choose d := sum_choose_hockey_stick n d

/-- For `N_rom = 6` and linear degree `d = 1`, the Hermite basis has `J = 7` elements. -/
theorem card_boundedDegreeMultiIndices_six_one : (boundedDegreeMultiIndices 6 1).card = 7 := by
  rw [card_boundedDegreeMultiIndices]; decide

/-- For `N_rom = 6` and cubic degree `d = 3`, the Hermite basis has `J = 84` elements. -/
theorem card_boundedDegreeMultiIndices_six_three : (boundedDegreeMultiIndices 6 3).card = 84 := by
  rw [card_boundedDegreeMultiIndices]; decide

end HermiteBasisAndDimension

/-! ### 3. Probabilist Gauss–Hermite Quadrature and Multivariate Tensor Grids -/

section GaussHermiteQuadrature

/-- Exactness of rescaled 1D probabilist Gauss–Hermite quadrature up to degree `2 * Nq - 1`,
built directly on `Quadrature.gaussHermiteEval`. -/
theorem integral_gaussianReal_eq_gaussHermite_quadrature {Nq : ℕ} (hNq : 1 ≤ Nq) (μ : ℝ)
    {σ : ℝ} (hσ : 0 < σ) {P : ℝ[X]} (hP : P.natDegree ≤ 2 * Nq - 1) :
    ∫ x : ℝ, P.eval x ∂(gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) =
      Quadrature.gaussHermiteEval Nq (fun z ↦ P.eval (σ * z + μ)) := by
  let Q : ℝ[X] := P.comp (C σ * X + C μ)
  have hlin_deg : (C σ * X + C μ).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (by simp [natDegree_C_mul_X _ hσ.ne'])
  have hQ_nat : Q.natDegree ≤ 2 * Nq - 1 := by
    calc Q.natDegree = P.natDegree * (C σ * X + C μ).natDegree := natDegree_comp
      _ ≤ P.natDegree * 1 := Nat.mul_le_mul_left _ hlin_deg
      _ ≤ 2 * Nq - 1 := by omega
  rw [integral_gaussianReal_standardize μ hσ.ne']
  simp_rw [← show ∀ z : ℝ, Q.eval z = P.eval (σ * z + μ) from fun z ↦ by simp [Q]]
  exact (Quadrature.gaussHermiteEval_poly_eq_integral hNq hQ_nat).symm

/-- Rescaled multivariate tensor-product Gauss–Hermite node indexed by `idx : Fin n → Fin Nq`. -/
def tensorGaussHermiteNode {n : ℕ} (Nq : ℕ) (μ σ : Fin n → ℝ) (idx : Fin n → Fin Nq) :
    Fin n → ℝ := fun k ↦ σ k * Quadrature.gaussHermiteNodes Nq (idx k) + μ k
theorem tensorGaussHermiteNode_def {n : ℕ} (Nq : ℕ) (μ σ : Fin n → ℝ) (idx : Fin n → Fin Nq) :
    tensorGaussHermiteNode Nq μ σ idx =
      fun k ↦ σ k * Quadrature.gaussHermiteNodes Nq (idx k) + μ k := by rfl
@[simp, grind =] theorem tensorGaussHermiteNode_apply {n : ℕ} (Nq : ℕ) (μ σ : Fin n → ℝ)
    (idx : Fin n → Fin Nq) (k : Fin n) :
    tensorGaussHermiteNode Nq μ σ idx k =
      σ k * Quadrature.gaussHermiteNodes Nq (idx k) + μ k := by rfl

/-- When `∀ k, 0 < σ k`, `tensorGaussHermiteNode Nq μ σ` is injective. -/
theorem injective_tensorGaussHermiteNode {n : ℕ} (Nq : ℕ) {μ σ : Fin n → ℝ}
    (hσ : ∀ k, 0 < σ k) : Function.Injective (tensorGaussHermiteNode Nq μ σ) := fun _ _ h ↦
  funext fun k ↦ Quadrature.injective_gaussHermiteNodes Nq
    (mul_left_cancel₀ (hσ k).ne' (by simpa using congrFun h k))

/-- For `∀ k, 0 < σ k`, the image of `tensorGaussHermiteNode Nq μ σ` has cardinality `Nq ^ n`. -/
theorem card_tensorGaussHermiteGrid {n : ℕ} (Nq : ℕ) {μ σ : Fin n → ℝ} (hσ : ∀ k, 0 < σ k) :
    (Finset.univ.image (tensorGaussHermiteNode Nq μ σ)).card = Nq ^ n := by
  rw [Finset.card_image_of_injective _ (injective_tensorGaussHermiteNode Nq hσ),
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- The 6-dimensional 4-point tensor index type `Fin 6 → Fin 4` has cardinality `4096`. -/
theorem card_fin_six_fin_four : Fintype.card (Fin 6 → Fin 4) = 4096 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num

/-- Explicit tensor sum form of `Quadrature.tensorGaussHermiteEval` over affine-rescaled nodes
`tensorGaussHermiteNode Nq μ σ`. -/
theorem tensorGaussHermiteEval_affine_apply {n Nq : ℕ} (μ σ : Fin n → ℝ)
    (f : (Fin n → ℝ) → ℝ) :
    Quadrature.tensorGaussHermiteEval (fun _ : Fin n ↦ Nq)
        (fun z ↦ f (fun k ↦ σ k * z k + μ k)) =
      ∑ idx : Fin n → Fin Nq,
        (∏ k : Fin n, Quadrature.gaussHermiteWeight Nq (idx k)) *
          f (tensorGaussHermiteNode Nq μ σ idx) := by
  simp [Quadrature.tensorGaussHermiteEval_apply, tensorGaussHermiteNode_def]

/-- Exactness of multivariate tensor-product Gauss–Hermite quadrature under `mzResolvedMeasure μ σ`
for tensor products of univariate polynomials of coordinate degree at most `2 * Nq - 1`. -/
theorem integral_mzResolvedMeasure_prod_eval_eq_tensorQuadrature {n Nq : ℕ} (hNq : 1 ≤ Nq)
    {μ σ : Fin n → ℝ} (hσ : ∀ k, 0 < σ k) (P : Fin n → ℝ[X])
    (hP : ∀ k, (P k).natDegree ≤ 2 * Nq - 1) :
    ∫ xhat, (∏ k : Fin n, (P k).eval (xhat k)) ∂(mzResolvedMeasure μ σ) =
      Quadrature.tensorGaussHermiteEval (fun _ : Fin n ↦ Nq)
        (fun z ↦ ∏ k : Fin n, (P k).eval (σ k * z k + μ k)) := by
  have := sigmaFinite_coord_gaussian μ σ
  rw [mzResolvedMeasure_def, integral_fintype_prod_eq_prod fun k x ↦ (P k).eval x,
    Quadrature.tensorGaussHermiteEval_prod_eq (fun _ : Fin n ↦ Nq)
      (fun k z ↦ (P k).eval (σ k * z + μ k))]
  exact Finset.prod_congr rfl fun k _ ↦
    integral_gaussianReal_eq_gaussHermite_quadrature hNq (μ k) (hσ k) (hP k)

end GaussHermiteQuadrature

/-! ### 4. Volterra Memory-Kernel System, Trapezoidal Discretization, and Time-Reversal -/

section MemoryKernelVolterra
variable {J n : ℕ}

/-- Continuous solution predicate for the matrix Volterra memory-kernel system on `[0, T]`. -/
def IsMemoryKernelSolutionOn (F : ℝ → Matrix (Fin J) (Fin n) ℝ)
    (G : ℝ → Matrix (Fin J) (Fin J) ℝ) (K : ℝ → Matrix (Fin J) (Fin n) ℝ) (T : ℝ) : Prop :=
  ContinuousOn K (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T, ∀ l k,
    K t l k = F t l k - ∑ j : Fin J, ∫ s in (0 : ℝ)..t, G (t - s) l j * K s j k
theorem isMemoryKernelSolutionOn_def (F : ℝ → Matrix (Fin J) (Fin n) ℝ)
    (G : ℝ → Matrix (Fin J) (Fin J) ℝ) (K : ℝ → Matrix (Fin J) (Fin n) ℝ) (T : ℝ) :
    IsMemoryKernelSolutionOn F G K T = (ContinuousOn K (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T, ∀ l k,
      K t l k = F t l k - ∑ j : Fin J, ∫ s in (0 : ℝ)..t, G (t - s) l j * K s j k) := by rfl
@[simp, grind =] theorem isMemoryKernelSolutionOn_iff {F : ℝ → Matrix (Fin J) (Fin n) ℝ}
    {G : ℝ → Matrix (Fin J) (Fin J) ℝ} {K : ℝ → Matrix (Fin J) (Fin n) ℝ} {T : ℝ} :
    IsMemoryKernelSolutionOn F G K T ↔ ContinuousOn K (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T, ∀ l k,
      K t l k = F t l k - ∑ j : Fin J, ∫ s in (0 : ℝ)..t, G (t - s) l j * K s j k := by rfl

/-- At `t = 0` (for `0 ≤ T`), any memory-kernel solution satisfies `K 0 = F 0`. -/
theorem IsMemoryKernelSolutionOn.eq_at_zero {F : ℝ → Matrix (Fin J) (Fin n) ℝ}
    {G : ℝ → Matrix (Fin J) (Fin J) ℝ} {K : ℝ → Matrix (Fin J) (Fin n) ℝ} {T : ℝ}
    (hK : IsMemoryKernelSolutionOn F G K T) (hT : 0 ≤ T) : K 0 = F 0 := by
  ext l k; simpa using hK.2 0 ⟨le_rfl, hT⟩ l k

/-- Mori–Zwanzig memory forcing matrix `f_{lk}(t) := ⟨h_l, e^{tL} L A_k(0)⟩`. -/
def mzMemoryForcing (m : ℕ) (μ σ : Fin n → ℝ) (h : Fin J → (Fin n → ℝ) → ℝ)
    (eL_LA0 : ℝ → Fin n → ((Fin n → ℝ) × (Fin m → ℝ)) → ℝ) (t : ℝ) : Matrix (Fin J) (Fin n) ℝ :=
  Matrix.of fun l k ↦ mzInner m μ σ (fun x ↦ h l x.1) (eL_LA0 t k)
theorem mzMemoryForcing_def (m : ℕ) (μ σ : Fin n → ℝ) (h : Fin J → (Fin n → ℝ) → ℝ)
    (eL_LA0 : ℝ → Fin n → ((Fin n → ℝ) × (Fin m → ℝ)) → ℝ) (t : ℝ) :
    mzMemoryForcing m μ σ h eL_LA0 t =
      Matrix.of fun l k ↦ mzInner m μ σ (fun x ↦ h l x.1) (eL_LA0 t k) := by rfl
@[simp, grind =] theorem mzMemoryForcing_apply (m : ℕ) (μ σ : Fin n → ℝ)
    (h : Fin J → (Fin n → ℝ) → ℝ) (eL_LA0 : ℝ → Fin n → ((Fin n → ℝ) × (Fin m → ℝ)) → ℝ)
    (t : ℝ) (l : Fin J) (k : Fin n) :
    mzMemoryForcing m μ σ h eL_LA0 t l k = mzInner m μ σ (fun x ↦ h l x.1) (eL_LA0 t k) := by rfl

/-- Square `J × J` Mori–Zwanzig convolution kernel matrix `g_{lj}(τ) := ⟨h_l, e^{τL} L h_j⟩`. -/
def mzMemoryMatrix (m : ℕ) (μ σ : Fin n → ℝ) (h : Fin J → (Fin n → ℝ) → ℝ)
    (eL_Lh : ℝ → Fin J → ((Fin n → ℝ) × (Fin m → ℝ)) → ℝ) (τ : ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun l j ↦ mzInner m μ σ (fun x ↦ h l x.1) (eL_Lh τ j)
theorem mzMemoryMatrix_def (m : ℕ) (μ σ : Fin n → ℝ) (h : Fin J → (Fin n → ℝ) → ℝ)
    (eL_Lh : ℝ → Fin J → ((Fin n → ℝ) × (Fin m → ℝ)) → ℝ) (τ : ℝ) :
    mzMemoryMatrix m μ σ h eL_Lh τ =
      Matrix.of fun l j ↦ mzInner m μ σ (fun x ↦ h l x.1) (eL_Lh τ j) := by rfl
@[simp, grind =] theorem mzMemoryMatrix_apply (m : ℕ) (μ σ : Fin n → ℝ)
    (h : Fin J → (Fin n → ℝ) → ℝ) (eL_Lh : ℝ → Fin J → ((Fin n → ℝ) × (Fin m → ℝ)) → ℝ)
    (τ : ℝ) (l j : Fin J) :
    mzMemoryMatrix m μ σ h eL_Lh τ l j = mzInner m μ σ (fun x ↦ h l x.1) (eL_Lh τ j) := by rfl

/-- Mori–Zwanzig memory-kernel matrix `K_{jk}(t) := ⟨h_j, L A_k(t)⟩`. -/
def mzMemoryKernel (m : ℕ) (μ σ : Fin n → ℝ) (h : Fin J → (Fin n → ℝ) → ℝ)
    (LA : ℝ → Fin n → ((Fin n → ℝ) × (Fin m → ℝ)) → ℝ) (t : ℝ) : Matrix (Fin J) (Fin n) ℝ :=
  Matrix.of fun j k ↦ mzInner m μ σ (fun x ↦ h j x.1) (LA t k)
theorem mzMemoryKernel_def (m : ℕ) (μ σ : Fin n → ℝ) (h : Fin J → (Fin n → ℝ) → ℝ)
    (LA : ℝ → Fin n → ((Fin n → ℝ) × (Fin m → ℝ)) → ℝ) (t : ℝ) :
    mzMemoryKernel m μ σ h LA t =
      Matrix.of fun j k ↦ mzInner m μ σ (fun x ↦ h j x.1) (LA t k) := by rfl
@[simp, grind =] theorem mzMemoryKernel_apply (m : ℕ) (μ σ : Fin n → ℝ)
    (h : Fin J → (Fin n → ℝ) → ℝ) (LA : ℝ → Fin n → ((Fin n → ℝ) × (Fin m → ℝ)) → ℝ)
    (t : ℝ) (j : Fin J) (k : Fin n) :
    mzMemoryKernel m μ σ h LA t j k = mzInner m μ σ (fun x ↦ h j x.1) (LA t k) := by rfl

/-- Orthonormal coefficient extraction for `LA t k (xhat, 0) = ∑ j, K t j k * h j xhat`. -/
theorem mzMemoryKernel_eq_of_expansion (m : ℕ) (μ σ : Fin n → ℝ)
    {h : Fin J → (Fin n → ℝ) → ℝ} (hL2 : ∀ j, MemLp (h j) 2 (mzResolvedMeasure μ σ))
    (horth : ∀ l j : Fin J,
      (∫ xhat, h l xhat * h j xhat ∂(mzResolvedMeasure μ σ)) = if l = j then 1 else 0)
    {LA : ℝ → Fin n → ((Fin n → ℝ) × (Fin m → ℝ)) → ℝ}
    {K : ℝ → Matrix (Fin J) (Fin n) ℝ} {t : ℝ} {k : Fin n}
    (hexp : ∀ xhat : Fin n → ℝ, LA t k (xhat, 0) = ∑ j : Fin J, K t j k * h j xhat) (l : Fin J) :
    mzMemoryKernel m μ σ h LA t l k = K t l k := by
  rw [mzMemoryKernel_apply, mzInner_eq_resolved_integral]
  let c : Fin J → ℝ := fun j ↦ K t j k
  change ∫ xhat, h l xhat * LA t k (xhat, 0) ∂(mzResolvedMeasure μ σ) = c l
  have hrew : (fun xhat : Fin n → ℝ ↦ h l xhat * LA t k (xhat, 0)) =
      fun xhat : Fin n → ℝ ↦ ∑ j : Fin J, c j * (h l xhat * h j xhat) := by
    ext xhat; rw [hexp xhat, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [c]; ring
  have hint_c : ∀ j ∈ (Finset.univ : Finset (Fin J)),
      Integrable (fun xhat ↦ c j * (h l xhat * h j xhat)) (mzResolvedMeasure μ σ) :=
    fun j _ ↦ ((hL2 l).integrable_mul (hL2 j)).const_mul (c j)
  rw [hrew, integral_finsetSum Finset.univ hint_c]; simp_rw [integral_const_mul, horth l]; simp

/-- Algebraic inner-product derivation of the Volterra memory-kernel equation from the projected
Dyson relation and finite orthonormal basis expansion. -/
theorem memoryKernel_eq_forcing_sub_sum_integral (m : ℕ) (μ σ : Fin n → ℝ)
    {h : Fin J → (Fin n → ℝ) → ℝ} (hL2 : ∀ j, MemLp (h j) 2 (mzResolvedMeasure μ σ))
    (horth : ∀ l j : Fin J,
      (∫ xhat, h l xhat * h j xhat ∂(mzResolvedMeasure μ σ)) = if l = j then 1 else 0)
    {LA eL_LA0 : ℝ → Fin n → ((Fin n → ℝ) × (Fin m → ℝ)) → ℝ}
    {eL_Lh : ℝ → Fin J → ((Fin n → ℝ) × (Fin m → ℝ)) → ℝ}
    {K : ℝ → Matrix (Fin J) (Fin n) ℝ} {t : ℝ} {l : Fin J} {k : Fin n}
    (hexp : ∀ xhat : Fin n → ℝ, LA t k (xhat, 0) = ∑ j : Fin J, K t j k * h j xhat)
    (hdyson : ∀ xhat : Fin n → ℝ, LA t k (xhat, 0) = eL_LA0 t k (xhat, 0) -
      ∫ s in (0 : ℝ)..t, ∑ j : Fin J, eL_Lh (t - s) j (xhat, 0) * K s j k)
    (hcont_s : ∀ xhat : Fin n → ℝ, ∀ j : Fin J,
      IntervalIntegrable (fun s ↦ eL_Lh (t - s) j (xhat, 0) * K s j k) volume 0 t)
    (hint_f : Integrable (fun xhat ↦ h l xhat * eL_LA0 t k (xhat, 0)) (mzResolvedMeasure μ σ))
    (hint_g : ∀ j : Fin J, Integrable (Function.uncurry fun s (xhat : Fin n → ℝ) ↦
      h l xhat * (eL_Lh (t - s) j (xhat, 0) * K s j k))
      ((volume.restrict (Set.uIoc 0 t)).prod (mzResolvedMeasure μ σ))) :
    K t l k = mzMemoryForcing m μ σ h eL_LA0 t l k -
      ∑ j : Fin J, ∫ s in (0 : ℝ)..t, mzMemoryMatrix m μ σ h eL_Lh (t - s) l j * K s j k := by
  rw [← mzMemoryKernel_eq_of_expansion m μ σ hL2 horth hexp l, mzMemoryKernel_apply,
    mzInner_eq_resolved_integral]
  have hint_mem : ∀ j : Fin J, Integrable (fun xhat : Fin n → ℝ ↦
      h l xhat * ∫ s in (0 : ℝ)..t, eL_Lh (t - s) j (xhat, 0) * K s j k)
      (mzResolvedMeasure μ σ) := fun j ↦ by
    have hswap : Integrable (fun xhat : Fin n → ℝ ↦
        ∫ s in (0 : ℝ)..t, h l xhat * (eL_Lh (t - s) j (xhat, 0) * K s j k))
        (mzResolvedMeasure μ σ) := by
      rcases le_total (0 : ℝ) t with h0t | ht0
      · simpa [intervalIntegral.integral_of_le h0t, Set.uIoc_of_le h0t] using
          (hint_g j).swap.integral_prod_left
      · simpa [intervalIntegral.integral_of_ge ht0, Set.uIoc_of_ge ht0] using
          (hint_g j).swap.integral_prod_left.neg
    exact hswap.congr (Filter.Eventually.of_forall fun xhat ↦
      intervalIntegral.integral_const_mul (h l xhat) _)
  have hrew : (fun xhat : Fin n → ℝ ↦ h l xhat * LA t k (xhat, 0)) = fun xhat ↦
      h l xhat * eL_LA0 t k (xhat, 0) -
        ∑ j : Fin J, h l xhat * ∫ s in (0 : ℝ)..t, eL_Lh (t - s) j (xhat, 0) * K s j k := by
    ext xhat; rw [hdyson xhat, mul_sub,
      intervalIntegral.integral_finsetSum (fun j _ ↦ hcont_s xhat j), Finset.mul_sum]
  rw [hrew, integral_sub hint_f (integrable_finsetSum _ fun j _ ↦ hint_mem j),
    integral_finsetSum _ fun j _ ↦ hint_mem j, mzMemoryForcing_apply, mzInner_eq_resolved_integral]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_congr_ae (Filter.Eventually.of_forall fun xhat : Fin n → ℝ ↦
      (intervalIntegral.integral_const_mul (h l xhat) _).symm),
    ← intervalIntegral_integral_swap (hint_g j)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [show (fun xhat : Fin n → ℝ ↦ h l xhat * (eL_Lh (t - s) j (xhat, 0) * K s j k)) =
        fun xhat ↦ (h l xhat * eL_Lh (t - s) j (xhat, 0)) * K s j k by ext; ring,
    integral_mul_const, mzMemoryMatrix_apply, mzInner_eq_resolved_integral]

private def matrixMulLeftCLM (A : Matrix (Fin J) (Fin J) ℝ) :
    ((Fin J × Fin n) → ℝ) →L[ℝ] ((Fin J × Fin n) → ℝ) :=
  -∑ p : Fin J × Fin n, ∑ j : Fin J, A p.1 j •
    ((ContinuousLinearMap.single ℝ (fun _ : Fin J × Fin n ↦ ℝ) p).comp
      (ContinuousLinearMap.proj (j, p.2)))
private lemma matrixMulLeftCLM_apply (A : Matrix (Fin J) (Fin J) ℝ)
    (U : (Fin J × Fin n) → ℝ) (l : Fin J) (k : Fin n) :
    matrixMulLeftCLM A U (l, k) = -∑ j : Fin J, A l j * U (j, k) := by
  simp only [matrixMulLeftCLM, neg_apply, sum_apply, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.single_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (l, k)]
  · simp [Pi.single_eq_same]
  · exact fun p _ hp ↦ Finset.sum_eq_zero fun j _ ↦ by simp [Pi.single_eq_of_ne (Ne.symm hp)]
  · exact fun hnot ↦ absurd (Finset.mem_univ (l, k)) hnot
private lemma continuous_matrixMulLeftCLM :
    Continuous (matrixMulLeftCLM (J := J) (n := n)) := by
  unfold matrixMulLeftCLM
  exact Continuous.neg (continuous_finsetSum Finset.univ fun p _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦ (continuous_apply_apply p.1 j).smul continuous_const)
private def memoryVolterraKernel (G : ℝ → Matrix (Fin J) (Fin J) ℝ)
    {T : ℝ} (hT : 0 ≤ T) (t s : ℝ) : ((Fin J × Fin n) → ℝ) →L[ℝ] ((Fin J × Fin n) → ℝ) :=
  matrixMulLeftCLM (G (Set.projIcc 0 T hT (t - s)))
private lemma continuous_uncurry_memoryVolterraKernel
    {G : ℝ → Matrix (Fin J) (Fin J) ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hG : ContinuousOn G (Set.Icc 0 T)) :
    Continuous (memoryVolterraKernel (n := n) G hT).uncurry :=
  continuous_matrixMulLeftCLM.comp (hG.comp_continuous (continuous_subtype_val.comp
    (continuous_projIcc.comp (continuous_fst.sub continuous_snd)))
    fun p ↦ (Set.projIcc 0 T hT (p.1 - p.2)).2)
private lemma continuousOn_matrix_iff_flat {s : Set ℝ} {M : ℝ → Matrix (Fin J) (Fin n) ℝ} :
    ContinuousOn M s ↔ ContinuousOn (fun t (p : Fin J × Fin n) ↦ M t p.1 p.2) s := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsum : (fun t (p : Fin J × Fin n) ↦ M t p.1 p.2) = fun t ↦ ∑ p : Fin J × Fin n,
        ContinuousLinearMap.single ℝ (fun _ : Fin J × Fin n ↦ ℝ) p (M t p.1 p.2) := by
      ext t p; simp only [Finset.sum_apply, ContinuousLinearMap.single_apply]
      rw [Finset.sum_eq_single p (fun q _ hqp ↦ Pi.single_eq_of_ne (Ne.symm hqp) _)
        (fun hnot ↦ absurd (Finset.mem_univ p) hnot), Pi.single_eq_same]
    rw [hsum]
    exact continuousOn_finsetSum Finset.univ fun p _ ↦
      (ContinuousLinearMap.single ℝ (fun _ : Fin J × Fin n ↦ ℝ) p).continuous.comp_continuousOn
        ((continuous_apply_apply p.1 p.2).comp_continuousOn h)
  · have hpi : ContinuousOn (fun t l k ↦ M t l k) s :=
      continuousOn_pi.mpr fun l ↦ continuousOn_pi.mpr fun k ↦
        (ContinuousLinearMap.proj (R := ℝ) (l, k)).continuous.comp_continuousOn h
    exact (continuous_id.matrixOf.comp_continuousOn hpi).congr fun _ _ ↦ by ext; rfl
private lemma clm_volterraOp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {K_op : ℝ → ℝ → E →L[ℝ] E} {T : ℝ}
    (hK_ker : ContinuousOn K_op.uncurry (Set.Icc 0 T ×ˢ Set.Icc 0 T))
    {u : ℝ → E} (hu : ContinuousOn u (Set.Icc 0 T))
    (L : E →L[ℝ] ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    L (volterraOp K_op 0 u t) = ∫ s in (0 : ℝ)..t, L (K_op t s (u s)) := by
  have hKt : ContinuousOn (K_op t) (Set.Icc 0 T) :=
    hK_ker.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨ht, hs⟩
  have hint : IntervalIntegrable (fun s ↦ K_op t s (u s)) volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht.1
      ((hKt.clm_apply hu).mono (Set.Icc_subset_Icc_right ht.2))
  rw [volterraOp_apply, ← L.intervalIntegral_comp_comm hint]

private lemma volterraOp_memoryVolterraKernel_apply
    {G : ℝ → Matrix (Fin J) (Fin J) ℝ} {K : ℝ → Matrix (Fin J) (Fin n) ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hG : ContinuousOn G (Set.Icc 0 T))
    (hK_cont : ContinuousOn (fun t (p : Fin J × Fin n) ↦ K t p.1 p.2) (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (l : Fin J) (k : Fin n) :
    volterraOp (memoryVolterraKernel (n := n) G hT) 0
        (fun s (p : Fin J × Fin n) ↦ K s p.1 p.2) t (l, k) =
      -∑ j : Fin J, ∫ s in (0 : ℝ)..t, G (t - s) l j * K s j k := by
  let u : ℝ → ((Fin J × Fin n) → ℝ) := fun s p ↦ K s p.1 p.2
  have h1 := clm_volterraOp_apply
    (continuous_uncurry_memoryVolterraKernel (n := n) hT hG).continuousOn hK_cont
    (ContinuousLinearMap.proj (R := ℝ) (l, k)) ht
  simp only [ContinuousLinearMap.proj_apply] at h1
  have h2 : (∫ s in (0 : ℝ)..t, memoryVolterraKernel (n := n) G hT t s (u s) (l, k)) =
      ∫ s in (0 : ℝ)..t, -∑ j : Fin J, G (t - s) l j * K s j k := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    have hts : t - s ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1).trans ht.2⟩
    simpa [memoryVolterraKernel, u, Set.projIcc_of_mem hT hts] using
      matrixMulLeftCLM_apply (G (Set.projIcc 0 T hT (t - s))) (u s) l k
  have hint_term : ∀ j : Fin J,
      IntervalIntegrable (fun s ↦ G (t - s) l j * K s j k) volume 0 t := fun j ↦ by
    refine ContinuousOn.intervalIntegrable_of_Icc ht.1 (ContinuousOn.mul ?_ ?_)
    · exact ((continuous_apply_apply l j).comp_continuousOn hG).comp
        (continuousOn_const.sub continuousOn_id) fun s hs ↦
          ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1).trans ht.2⟩
    · exact ((ContinuousLinearMap.proj (R := ℝ) (j, k)).continuous.comp_continuousOn
        hK_cont).mono (Set.Icc_subset_Icc_right ht.2)
  rw [h1, h2, intervalIntegral.integral_neg,
    intervalIntegral.integral_finsetSum fun j _ ↦ hint_term j]

private lemma isMemoryKernelSolutionOn_iff_volterra
    {F : ℝ → Matrix (Fin J) (Fin n) ℝ} {G : ℝ → Matrix (Fin J) (Fin J) ℝ}
    {K : ℝ → Matrix (Fin J) (Fin n) ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hG : ContinuousOn G (Set.Icc 0 T)) :
    IsMemoryKernelSolutionOn F G K T ↔
      IsVolterraSecondKindSolutionOn (memoryVolterraKernel (n := n) G hT) 0 T
        (fun t (p : Fin J × Fin n) ↦ F t p.1 p.2)
        (fun t (p : Fin J × Fin n) ↦ K t p.1 p.2) := by
  rw [isMemoryKernelSolutionOn_iff, isVolterraSecondKindSolutionOn_iff,
    continuousOn_matrix_iff_flat]
  refine and_congr_right fun hK_cont ↦ ⟨fun hsol t ht ↦ ?_, fun hvol t ht l k ↦ ?_⟩
  · ext ⟨l, k⟩; simp only [Pi.sub_apply]
    rw [volterraOp_memoryVolterraKernel_apply hT hG hK_cont ht l k, hsol t ht l k]; ring
  · have hpt := congrFun (hvol t ht) (l, k); simp only [Pi.sub_apply] at hpt
    rw [volterraOp_memoryVolterraKernel_apply hT hG hK_cont ht l k] at hpt; linarith

/-- Uniqueness of continuous solutions of the memory-kernel Volterra system on `[0, T]`. -/
theorem IsMemoryKernelSolutionOn.eqOn {F : ℝ → Matrix (Fin J) (Fin n) ℝ}
    {G : ℝ → Matrix (Fin J) (Fin J) ℝ} {K₁ K₂ : ℝ → Matrix (Fin J) (Fin n) ℝ} {T : ℝ}
    (hG : ContinuousOn G (Set.Icc 0 T)) (hK₁ : IsMemoryKernelSolutionOn F G K₁ T)
    (hK₂ : IsMemoryKernelSolutionOn F G K₂ T) : Set.EqOn K₁ K₂ (Set.Icc 0 T) := by
  intro t ht; have hT : 0 ≤ T := ht.1.trans ht.2
  have heq := ((isMemoryKernelSolutionOn_iff_volterra hT hG).mp hK₁).eqOn
    (continuous_uncurry_memoryVolterraKernel hT hG).continuousOn
    ((isMemoryKernelSolutionOn_iff_volterra hT hG).mp hK₂) ht
  ext l k; exact congrFun heq (l, k)

/-- Global existence and uniqueness on `[0, T]` for the matrix Volterra memory-kernel system. -/
theorem exists_isMemoryKernelSolutionOn_and_eqOn {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → Matrix (Fin J) (Fin n) ℝ} (hF : ContinuousOn F (Set.Icc 0 T))
    {G : ℝ → Matrix (Fin J) (Fin J) ℝ} (hG : ContinuousOn G (Set.Icc 0 T)) :
    ∃ K : ℝ → Matrix (Fin J) (Fin n) ℝ,
      IsMemoryKernelSolutionOn F G K T ∧
        ∀ K' : ℝ → Matrix (Fin J) (Fin n) ℝ,
          IsMemoryKernelSolutionOn F G K' T → Set.EqOn K' K (Set.Icc 0 T) := by
  obtain ⟨u, hu, huniq⟩ := exists_isVolterraSecondKindSolutionOn_and_eqOn hT
    (continuous_uncurry_memoryVolterraKernel (n := n) hT hG).continuousOn
    (continuousOn_matrix_iff_flat.mp hF)
  refine ⟨fun t ↦ Matrix.of fun l k ↦ u t (l, k),
    (isMemoryKernelSolutionOn_iff_volterra hT hG).mpr hu, fun K' hK' t ht ↦ ?_⟩
  have heq := huniq (fun s p ↦ K' s p.1 p.2)
    ((isMemoryKernelSolutionOn_iff_volterra hT hG).mp hK') ht
  ext l k; exact congrFun heq (l, k)

/-- Uniform-grid trapezoidal rule relation at step `r + 1` (`t_r = r * Δt`). -/
def IsTrapezoidalMemoryStep (F : ℝ → Matrix (Fin J) (Fin n) ℝ)
    (G : ℝ → Matrix (Fin J) (Fin J) ℝ) (Δt : ℝ)
    (K_step : ℕ → Matrix (Fin J) (Fin n) ℝ) (r : ℕ) : Prop :=
  K_step (r + 1) = F ((r + 1 : ℝ) * Δt) -
    Δt • ((1 / 2 : ℝ) • (G ((r + 1 : ℝ) * Δt) * K_step 0 + G 0 * K_step (r + 1)) +
      ∑ q ∈ Finset.Icc 1 r, G (((r + 1 - q : ℕ) : ℝ) * Δt) * K_step q)
theorem isTrapezoidalMemoryStep_def (F : ℝ → Matrix (Fin J) (Fin n) ℝ)
    (G : ℝ → Matrix (Fin J) (Fin J) ℝ) (Δt : ℝ)
    (K_step : ℕ → Matrix (Fin J) (Fin n) ℝ) (r : ℕ) :
    IsTrapezoidalMemoryStep F G Δt K_step r = (K_step (r + 1) = F ((r + 1 : ℝ) * Δt) -
      Δt • ((1 / 2 : ℝ) • (G ((r + 1 : ℝ) * Δt) * K_step 0 + G 0 * K_step (r + 1)) +
        ∑ q ∈ Finset.Icc 1 r, G (((r + 1 - q : ℕ) : ℝ) * Δt) * K_step q)) := by rfl
@[simp, grind =] theorem isTrapezoidalMemoryStep_iff {F : ℝ → Matrix (Fin J) (Fin n) ℝ}
    {G : ℝ → Matrix (Fin J) (Fin J) ℝ} {Δt : ℝ}
    {K_step : ℕ → Matrix (Fin J) (Fin n) ℝ} {r : ℕ} :
    IsTrapezoidalMemoryStep F G Δt K_step r ↔ K_step (r + 1) = F ((r + 1 : ℝ) * Δt) -
      Δt • ((1 / 2 : ℝ) • (G ((r + 1 : ℝ) * Δt) * K_step 0 + G 0 * K_step (r + 1)) +
        ∑ q ∈ Finset.Icc 1 r, G (((r + 1 - q : ℕ) : ℝ) * Δt) * K_step q) := by rfl

/-- Right-hand side matrix of the trapezoidal timestep linear system at step `r + 1`. -/
def trapezoidalMemoryRHS (F : ℝ → Matrix (Fin J) (Fin n) ℝ)
    (G : ℝ → Matrix (Fin J) (Fin J) ℝ) (Δt : ℝ)
    (K_step : ℕ → Matrix (Fin J) (Fin n) ℝ) (r : ℕ) : Matrix (Fin J) (Fin n) ℝ :=
  F ((r + 1 : ℝ) * Δt) - ((Δt / 2) • (G ((r + 1 : ℝ) * Δt) * K_step 0) +
    Δt • ∑ q ∈ Finset.Icc 1 r, G (((r + 1 - q : ℕ) : ℝ) * Δt) * K_step q)
theorem trapezoidalMemoryRHS_def (F : ℝ → Matrix (Fin J) (Fin n) ℝ)
    (G : ℝ → Matrix (Fin J) (Fin J) ℝ) (Δt : ℝ)
    (K_step : ℕ → Matrix (Fin J) (Fin n) ℝ) (r : ℕ) :
    trapezoidalMemoryRHS F G Δt K_step r =
      F ((r + 1 : ℝ) * Δt) - ((Δt / 2) • (G ((r + 1 : ℝ) * Δt) * K_step 0) +
        Δt • ∑ q ∈ Finset.Icc 1 r, G (((r + 1 - q : ℕ) : ℝ) * Δt) * K_step q) := by rfl

private lemma trapezoidal_matrix_rearrange (X F_r A S : Matrix (Fin J) (Fin n) ℝ)
    (G₀ : Matrix (Fin J) (Fin J) ℝ) (Δt : ℝ) :
    X = F_r - Δt • ((1 / 2 : ℝ) • (A + G₀ * X) + S) ↔
      (1 + (Δt / 2) • G₀) * X = F_r - ((Δt / 2) • A + Δt • S) := by
  have hlhs : (1 + (Δt / 2) • G₀) * X = X + (Δt / 2) • (G₀ * X) := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  have hrhs : Δt • ((1 / 2 : ℝ) • (A + G₀ * X) + S) =
      (Δt / 2) • (G₀ * X) + ((Δt / 2) • A + Δt • S) := by
    rw [smul_add, smul_add, smul_add, smul_smul, smul_smul,
      show Δt * (1 / 2 : ℝ) = Δt / 2 by ring]; abel
  rw [hlhs, hrhs]; refine ⟨fun h ↦ by nth_rw 1 [h]; abel, fun h ↦ ?_⟩
  calc X = (X + (Δt / 2) • (G₀ * X)) - (Δt / 2) • (G₀ * X) := by abel
    _ = (F_r - ((Δt / 2) • A + Δt • S)) - (Δt / 2) • (G₀ * X) := by rw [h]
    _ = F_r - ((Δt / 2) • (G₀ * X) + ((Δt / 2) • A + Δt • S)) := by abel

/-- Equivalence between `IsTrapezoidalMemoryStep` and the square `J × J` linear system
`(1 + (Δt / 2) • G 0) * K_step (r + 1) = trapezoidalMemoryRHS F G Δt K_step r`. -/
theorem isTrapezoidalMemoryStep_iff_mul_eq (F : ℝ → Matrix (Fin J) (Fin n) ℝ)
    (G : ℝ → Matrix (Fin J) (Fin J) ℝ) (Δt : ℝ)
    (K_step : ℕ → Matrix (Fin J) (Fin n) ℝ) (r : ℕ) :
    IsTrapezoidalMemoryStep F G Δt K_step r ↔
      (1 + (Δt / 2) • G 0) * K_step (r + 1) = trapezoidalMemoryRHS F G Δt K_step r :=
  trapezoidal_matrix_rearrange (K_step (r + 1)) (F ((r + 1 : ℝ) * Δt))
    (G ((r + 1 : ℝ) * Δt) * K_step 0)
    (∑ q ∈ Finset.Icc 1 r, G (((r + 1 - q : ℕ) : ℝ) * Δt) * K_step q) (G 0) Δt

/-- Unique solvability of the trapezoidal discretization equation at step `r + 1` whenever
`IsUnit (1 + (Δt / 2) • G 0)`. -/
theorem existsUnique_trapezoidalMemoryStep (F : ℝ → Matrix (Fin J) (Fin n) ℝ)
    (G : ℝ → Matrix (Fin J) (Fin J) ℝ) (Δt : ℝ)
    (K_step : ℕ → Matrix (Fin J) (Fin n) ℝ) (r : ℕ)
    (hU : IsUnit (1 + (Δt / 2) • G 0 : Matrix (Fin J) (Fin J) ℝ)) :
    ∃! X : Matrix (Fin J) (Fin n) ℝ,
      X = F ((r + 1 : ℝ) * Δt) -
        Δt • ((1 / 2 : ℝ) • (G ((r + 1 : ℝ) * Δt) * K_step 0 + G 0 * X) +
          ∑ q ∈ Finset.Icc 1 r, G (((r + 1 - q : ℕ) : ℝ) * Δt) * K_step q) := by
  set A : Matrix (Fin J) (Fin J) ℝ := 1 + (Δt / 2) • G 0
  set B : Matrix (Fin J) (Fin n) ℝ := trapezoidalMemoryRHS F G Δt K_step r
  obtain ⟨u, hu⟩ := hU
  refine ⟨(↑u⁻¹ : Matrix (Fin J) (Fin J) ℝ) * B, ?_, fun Y hY ↦ ?_⟩
  · dsimp only; rw [trapezoidal_matrix_rearrange]
    change A * ((↑u⁻¹ : Matrix (Fin J) (Fin J) ℝ) * B) = B
    rw [← Matrix.mul_assoc, ← hu, Units.mul_inv, Matrix.one_mul]
  · dsimp only at hY; rw [trapezoidal_matrix_rearrange] at hY; change A * Y = B at hY
    calc Y = 1 * Y := (Matrix.one_mul Y).symm
      _ = ((↑u⁻¹ : Matrix (Fin J) (Fin J) ℝ) * ↑u) * Y := by rw [Units.inv_mul]
      _ = (↑u⁻¹ : Matrix (Fin J) (Fin J) ℝ) * (A * Y) := by rw [hu, Matrix.mul_assoc]
      _ = (↑u⁻¹ : Matrix (Fin J) (Fin J) ℝ) * B := by rw [hY]

/-- For every `J × J` matrix `G₀`, there exists `δ > 0` such that `1 + (Δt / 2) • G₀` is
invertible for all timesteps satisfying `|Δt| < δ`. -/
theorem exists_pos_forall_isUnit_trapezoidalMemorySysMatrix
    (G₀ : Matrix (Fin J) (Fin J) ℝ) :
    ∃ δ > 0, ∀ Δt : ℝ, |Δt| < δ → IsUnit (1 + (Δt / 2) • G₀) := by
  let d : ℝ → ℝ := fun Δt ↦ (1 + (Δt / 2) • G₀).det
  have hd_cont : Continuous d :=
    Continuous.matrix_det (continuous_const.add ((continuous_id.div_const 2).smul continuous_const))
  have hd0 : d 0 = 1 := by simp [d]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hd_cont.continuousAt 1 zero_lt_one
  refine ⟨δ, hδ_pos, fun Δt hΔt ↦ (Matrix.isUnit_iff_isUnit_det _).mpr ?_⟩
  have h0 : dist Δt 0 < δ := by simpa [Real.dist_eq] using hΔt
  have hdist : |d Δt - 1| < 1 := by simpa [Real.dist_eq, hd0] using hδ h0
  exact isUnit_iff_ne_zero.mpr (by linarith [(abs_lt.mp hdist).1] : 0 < d Δt).ne'

/-- Time-reversal convolution identity for the reduced-order memory integral. -/
theorem sum_integral_memory_time_reversal (φhat : ℝ → Fin n → ℝ)
    (h : Fin J → (Fin n → ℝ) → ℝ) (K : ℝ → Matrix (Fin J) (Fin n) ℝ) (t : ℝ) (k : Fin n) :
    ∑ j : Fin J, ∫ s in (0 : ℝ)..t, h j (φhat (t - s)) * K s j k =
      ∑ j : Fin J, ∫ s in (0 : ℝ)..t, h j (φhat s) * K (t - s) j k :=
  Finset.sum_congr rfl fun j _ ↦ by
    simpa [sub_sub_cancel] using intervalIntegral.integral_comp_sub_left
      (fun u ↦ h j (φhat u) * K (t - u) j k) (a := (0 : ℝ)) (b := t) t

/-- Interchanging the finite basis sum with the memory integral and reversing the convolution
variable for continuous `φhat`, `h`, and `K`. -/
theorem integral_sum_memory_eq_sum_integral_time_reversal
    {φhat : ℝ → Fin n → ℝ} (hφ : Continuous φhat)
    {h : Fin J → (Fin n → ℝ) → ℝ} (hh : ∀ j, Continuous (h j))
    {K : ℝ → Matrix (Fin J) (Fin n) ℝ} (hK : Continuous K) (t : ℝ) (k : Fin n) :
    ∫ s in (0 : ℝ)..t, (∑ j : Fin J, h j (φhat (t - s)) * K s j k) =
      ∑ j : Fin J, ∫ s in (0 : ℝ)..t, h j (φhat s) * K (t - s) j k := by
  have hint : ∀ j : Fin J,
      IntervalIntegrable (fun s ↦ h j (φhat (t - s)) * K s j k) volume 0 t := fun j ↦
    (((hh j).comp (hφ.comp (continuous_const.sub continuous_id))).mul
      ((continuous_apply_apply j k).comp hK)).intervalIntegrable 0 t
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ hint j, sum_integral_memory_time_reversal]

end MemoryKernelVolterra

end Papers.arxiv_2506_19274
