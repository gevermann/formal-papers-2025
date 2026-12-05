module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Bonomi, Francesco Banelli, Antonio
   Terpin, "Particle Image Velocimetry Refinement via Consensus ADMM for Active Fluid Control",
   arXiv:2512.11695 (v3), https://arxiv.org/abs/2512.11695. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11695.Basic
public import PaperLib.Optimization.FirstOrder.Smoothness
public import TauCeti.Probability.Moments.Covariance
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Confidence Weighting Schemes and Photometric Variance Bounds

Confidence weighting strategies, outlier rejection, ideal pixel-wise oracle-selection weights,
the unregularized equivalence between photometric-error weighting and gradient-adjusted
photometric-error weighting for positively homogeneous inner-weighted losses, the statistical
estimator model, and the photometric error-variance upper bound from *Particle Image Velocimetry
Refinement via Consensus ADMM for Active Fluid Control* (`arXiv:2512.11695v3`).

## Main declarations

- **Weighting schemes**: `Papers.arxiv_2512_11695.uniformWeights`,
  `Papers.arxiv_2512_11695.photometricError`, `Papers.arxiv_2512_11695.peWeights`,
  `Papers.arxiv_2512_11695.gradAdjustedPEWeights`,
  `Papers.arxiv_2512_11695.gradAdjustedUniformWeights`,
  `Papers.arxiv_2512_11695.outlierRejectedWeights`, `Papers.arxiv_2512_11695.idealWeights`,
  `Papers.arxiv_2512_11695.idealWeights_eq_of_snd_eq`,
  `Papers.arxiv_2512_11695.idealWeights_unregularized_epe_le`.
- **Unregularized equivalence**:
  `Papers.arxiv_2512_11695.isMin_unregularized_gradAdjustedPE_iff_pe_of_homogeneous`,
  `Papers.arxiv_2512_11695.isMin_unregularized_gradAdjustedPE_iff_pe_l1`,
  `Papers.arxiv_2512_11695.isMin_unregularized_gradAdjustedPE_iff_pe_l2`,
  `Papers.arxiv_2512_11695.isMin_unregularized_gradAdjustedPE_update_of_grad_eq_zero`.
- **Statistical model and variance upper bound**:
  `Papers.arxiv_2512_11695.IsAssumptionBlue`,
  `Papers.arxiv_2512_11695.variance_proj_grad_eq_mul_norm_sq`,
  `Papers.arxiv_2512_11695.gradient_eq_of_hasLipschitzGrad`,
  `Papers.arxiv_2512_11695.sigma_sq_mul_norm_grad_sq_le_tight_of_taylor`,
  `Papers.arxiv_2512_11695.sigma_sq_mul_norm_grad_sq_le_tight`,
  `Papers.arxiv_2512_11695.sigma_sq_mul_norm_grad_sq_le_of_taylor`,
  `Papers.arxiv_2512_11695.sigma_sq_mul_norm_grad_sq_le`,
  `Papers.arxiv_2512_11695.sigma_sq_le_of_taylor`,
  `Papers.arxiv_2512_11695.sigma_sq_le`,
  `Papers.arxiv_2512_11695.sigma_sq_le_gradient`.
- **Non-degenerate witness**:
  `Papers.arxiv_2512_11695.exists_assumptionBlue_upper_bound_witness`.

## Source correspondence

Anchored to `sections/numerical_results.tex` and
`sections/appendix.tex` (`arXiv:2512.11695v3`):

- `sections/numerical_results.tex` (L31 outlier rejection, L81 uniform averaging,
  `eq:ideal-weighting` L105--113): `uniformWeights`, `outlierRejectedWeights`, `idealWeights`,
  `idealWeights_eq_of_snd_eq`, `idealWeights_unregularized_epe_le`.
- `sections/appendix.tex` (`appendix:confidence` L38--153; `appendix:pe`, `eq:photometric_error`
  L48): `photometricError`, `peWeights`.
- `sections/appendix.tex` (`appendix:adjusted-pe`, `eq:pixel_precision` L56,
  `eq:pixel_confidence` L146): `gradAdjustedPEWeights`.
- `sections/appendix.tex` (`assumption:blue`, L64--72): `IsAssumptionBlue`.
- `sections/appendix.tex` (`prop:upper-bound-pe`, `eq:upper-bound-pe` L76--137):
  `variance_proj_grad_eq_mul_norm_sq`, `gradient_eq_of_hasLipschitzGrad`,
  `sigma_sq_mul_norm_grad_sq_le_tight_of_taylor`, `sigma_sq_mul_norm_grad_sq_le_tight`,
  `sigma_sq_mul_norm_grad_sq_le_of_taylor`, `sigma_sq_mul_norm_grad_sq_le`,
  `sigma_sq_le_of_taylor`, `sigma_sq_le`, `sigma_sq_le_gradient`.
- `sections/appendix.tex` (`appendix:adjusted-uniform`, L150--153):
  `gradAdjustedUniformWeights`, `isMin_unregularized_gradAdjustedPE_iff_pe_of_homogeneous`,
  `isMin_unregularized_gradAdjustedPE_iff_pe_l1`, `isMin_unregularized_gradAdjustedPE_iff_pe_l2`,
  `isMin_unregularized_gradAdjustedPE_update_of_grad_eq_zero`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2512_11695

/-! ### Per-coordinate confidence weights and outlier rejection -/

section WeightingSchemes

/-- Uniform averaging weights: `w_{i,ℓ} = 1` across all algorithms and flow coordinates. -/
noncomputable def uniformWeights {Ω : Type*} : Fin 2 × Ω → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `uniformWeights`. -/
theorem uniformWeights_def {Ω : Type*} :
    (uniformWeights : Fin 2 × Ω → ℝ) = fun _ ↦ 1 := by rfl

/-- Evaluation of `uniformWeights` at any coordinate `ℓ : Fin 2 × Ω`. -/
@[grind =]
theorem uniformWeights_apply {Ω : Type*} (ℓ : Fin 2 × Ω) :
    uniformWeights ℓ = 1 := by rfl

/-- Nonnegativity of `uniformWeights`. -/
theorem uniformWeights_nonneg {Ω : Type*} (ℓ : Fin 2 × Ω) :
    0 ≤ uniformWeights ℓ := by
  rw [uniformWeights_apply]
  exact zero_le_one

/-- Local patch photometric error `PE_i(pBar)` measuring the mean squared brightness constancy
residual of an estimate `uHat` over a pixel patch `patch pBar`. -/
noncomputable def photometricError {Ω : Type*} (I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (coord : Ω → EuclideanSpace ℝ (Fin 2)) (patch : Ω → Finset Ω)
    (uHat : FlowField Ω) (pBar : Ω) : ℝ :=
  ((patch pBar).card : ℝ)⁻¹ * ∑ p ∈ patch pBar, (I₀ (coord p) - I₁ (coord p + pixelVec uHat p)) ^ 2

/-- Definitional unfolding of `photometricError`. -/
theorem photometricError_def {Ω : Type*} (I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (coord : Ω → EuclideanSpace ℝ (Fin 2)) (patch : Ω → Finset Ω)
    (uHat : FlowField Ω) (pBar : Ω) :
    photometricError I₀ I₁ coord patch uHat pBar =
      ((patch pBar).card : ℝ)⁻¹ *
        ∑ p ∈ patch pBar, (I₀ (coord p) - I₁ (coord p + pixelVec uHat p)) ^ 2 := by
  rfl

/-- Nonnegativity of `photometricError` (including the empty-patch totalized case `0`). -/
theorem photometricError_nonneg {Ω : Type*} (I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (coord : Ω → EuclideanSpace ℝ (Fin 2)) (patch : Ω → Finset Ω)
    (uHat : FlowField Ω) (pBar : Ω) :
    0 ≤ photometricError I₀ I₁ coord patch uHat pBar := by
  rw [photometricError_def]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact discrete brightness constancy forces the local photometric error to vanish. -/
theorem photometricError_eq_zero_of_isBrightnessConstancy {Ω : Type*}
    {I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ} {coord : Ω → EuclideanSpace ℝ (Fin 2)}
    (patch : Ω → Finset Ω) {uHat : FlowField Ω}
    (hbc : IsBrightnessConstancy I₀ I₁ coord uHat) (pBar : Ω) :
    photometricError I₀ I₁ coord patch uHat pBar = 0 := by
  rw [photometricError_def]
  simp [hbc _]

/-- Photometric-error confidence weights `w_{i,ℓ} = (√(PE_i(p(ℓ))))⁻¹`. -/
noncomputable def peWeights {Ω : Type*} (I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (coord : Ω → EuclideanSpace ℝ (Fin 2)) (patch : Ω → Finset Ω)
    (uHat : FlowField Ω) (ℓ : Fin 2 × Ω) : ℝ :=
  (Real.sqrt (photometricError I₀ I₁ coord patch uHat ℓ.2))⁻¹

/-- Definitional unfolding of `peWeights`. -/
theorem peWeights_def {Ω : Type*} (I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (coord : Ω → EuclideanSpace ℝ (Fin 2)) (patch : Ω → Finset Ω)
    (uHat : FlowField Ω) (ℓ : Fin 2 × Ω) :
    peWeights I₀ I₁ coord patch uHat ℓ =
      (Real.sqrt (photometricError I₀ I₁ coord patch uHat ℓ.2))⁻¹ := by
  rfl

/-- Nonnegativity of `peWeights`. -/
theorem peWeights_nonneg {Ω : Type*} (I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (coord : Ω → EuclideanSpace ℝ (Fin 2)) (patch : Ω → Finset Ω)
    (uHat : FlowField Ω) (ℓ : Fin 2 × Ω) :
    0 ≤ peWeights I₀ I₁ coord patch uHat ℓ :=
  inv_nonneg.2 (Real.sqrt_nonneg _)

/-- Gradient-adjusted photometric-error confidence weights
`w_{i,ℓ} = ‖∇ I₀(coord p(ℓ))‖ / √(PE_i(p(ℓ)))`. -/
noncomputable def gradAdjustedPEWeights {Ω : Type*} (I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (coord : Ω → EuclideanSpace ℝ (Fin 2)) (patch : Ω → Finset Ω)
    (uHat : FlowField Ω) (ℓ : Fin 2 × Ω) : ℝ :=
  ‖gradient I₀ (coord ℓ.2)‖ / Real.sqrt (photometricError I₀ I₁ coord patch uHat ℓ.2)

/-- Definitional unfolding of `gradAdjustedPEWeights`. -/
theorem gradAdjustedPEWeights_def {Ω : Type*} (I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (coord : Ω → EuclideanSpace ℝ (Fin 2)) (patch : Ω → Finset Ω)
    (uHat : FlowField Ω) (ℓ : Fin 2 × Ω) :
    gradAdjustedPEWeights I₀ I₁ coord patch uHat ℓ =
      ‖gradient I₀ (coord ℓ.2)‖ / Real.sqrt (photometricError I₀ I₁ coord patch uHat ℓ.2) := by
  rfl

/-- Nonnegativity of `gradAdjustedPEWeights`. -/
theorem gradAdjustedPEWeights_nonneg {Ω : Type*} (I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (coord : Ω → EuclideanSpace ℝ (Fin 2)) (patch : Ω → Finset Ω)
    (uHat : FlowField Ω) (ℓ : Fin 2 × Ω) :
    0 ≤ gradAdjustedPEWeights I₀ I₁ coord patch uHat ℓ :=
  div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

/-- Factorization of `gradAdjustedPEWeights` as image gradient norm times `peWeights`,
holding even when `photometricError = 0` by division/inversion totalization. -/
theorem gradAdjustedPEWeights_eq_norm_mul_peWeights {Ω : Type*}
    (I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (coord : Ω → EuclideanSpace ℝ (Fin 2)) (patch : Ω → Finset Ω)
    (uHat : FlowField Ω) (ℓ : Fin 2 × Ω) :
    gradAdjustedPEWeights I₀ I₁ coord patch uHat ℓ =
      ‖gradient I₀ (coord ℓ.2)‖ * peWeights I₀ I₁ coord patch uHat ℓ :=
  div_eq_mul_inv _ _

/-- At any pixel where `gradient I₀ (coord ℓ.2) = 0`, `gradAdjustedPEWeights` vanishes. -/
theorem gradAdjustedPEWeights_eq_zero_of_grad_eq_zero {Ω : Type*}
    (I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (coord : Ω → EuclideanSpace ℝ (Fin 2)) (patch : Ω → Finset Ω)
    (uHat : FlowField Ω) {ℓ : Fin 2 × Ω} (h0 : gradient I₀ (coord ℓ.2) = 0) :
    gradAdjustedPEWeights I₀ I₁ coord patch uHat ℓ = 0 := by
  simp [gradAdjustedPEWeights_def, h0]

/-- Gradient-adjusted uniform weights `w_{i,ℓ} = ‖∇ I₀(coord p(ℓ))‖`. -/
noncomputable def gradAdjustedUniformWeights {Ω : Type*}
    (I₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (coord : Ω → EuclideanSpace ℝ (Fin 2)) (ℓ : Fin 2 × Ω) : ℝ :=
  ‖gradient I₀ (coord ℓ.2)‖

/-- Definitional unfolding of `gradAdjustedUniformWeights`. -/
theorem gradAdjustedUniformWeights_def {Ω : Type*}
    (I₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (coord : Ω → EuclideanSpace ℝ (Fin 2)) (ℓ : Fin 2 × Ω) :
    gradAdjustedUniformWeights I₀ coord ℓ = ‖gradient I₀ (coord ℓ.2)‖ := by
  rfl

/-- Evaluation of `gradAdjustedUniformWeights`. -/
@[grind =]
theorem gradAdjustedUniformWeights_apply {Ω : Type*}
    (I₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (coord : Ω → EuclideanSpace ℝ (Fin 2)) (ℓ : Fin 2 × Ω) :
    gradAdjustedUniformWeights I₀ coord ℓ = ‖gradient I₀ (coord ℓ.2)‖ := by
  rfl

/-- Nonnegativity of `gradAdjustedUniformWeights`. -/
theorem gradAdjustedUniformWeights_nonneg {Ω : Type*}
    (I₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (coord : Ω → EuclideanSpace ℝ (Fin 2)) (ℓ : Fin 2 × Ω) :
    0 ≤ gradAdjustedUniformWeights I₀ coord ℓ :=
  norm_nonneg _

/-- Controlled outlier-rejected weights `w^τ`: keeps `w ℓ` when the pixelwise EPE at `ℓ.2` is at
most `τ`, and sets the weight to `0` otherwise. -/
noncomputable def outlierRejectedWeights {Ω : Type*} (w : Fin 2 × Ω → ℝ)
    (uHat uStar : FlowField Ω) (τ : ℝ) (ℓ : Fin 2 × Ω) : ℝ := by
  classical
  exact if pixelEPE uHat uStar ℓ.2 ≤ τ then w ℓ else 0

/-- Definitional unfolding of `outlierRejectedWeights`. -/
theorem outlierRejectedWeights_def {Ω : Type*} (w : Fin 2 × Ω → ℝ)
    (uHat uStar : FlowField Ω) (τ : ℝ) (ℓ : Fin 2 × Ω) :
    outlierRejectedWeights w uHat uStar τ ℓ =
      (by
        classical
        exact if pixelEPE uHat uStar ℓ.2 ≤ τ then w ℓ else 0) := by
  rfl

/-- When pixelwise EPE is at most `τ`, `outlierRejectedWeights` returns `w ℓ`. -/
theorem outlierRejectedWeights_eq_of_le {Ω : Type*} (w : Fin 2 × Ω → ℝ)
    (uHat uStar : FlowField Ω) {τ : ℝ} {ℓ : Fin 2 × Ω} (hle : pixelEPE uHat uStar ℓ.2 ≤ τ) :
    outlierRejectedWeights w uHat uStar τ ℓ = w ℓ := by
  rw [outlierRejectedWeights_def]
  exact ite_eq_left_iff.2 fun h ↦ absurd hle h

/-- When pixelwise EPE exceeds `τ`, `outlierRejectedWeights` returns `0`. -/
theorem outlierRejectedWeights_eq_zero_of_lt {Ω : Type*} (w : Fin 2 × Ω → ℝ)
    (uHat uStar : FlowField Ω) {τ : ℝ} {ℓ : Fin 2 × Ω} (hlt : τ < pixelEPE uHat uStar ℓ.2) :
    outlierRejectedWeights w uHat uStar τ ℓ = 0 := by
  rw [outlierRejectedWeights_def]
  exact ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 hlt)

/-- Outlier rejection preserves nonnegativity of weights. -/
theorem outlierRejectedWeights_nonneg {Ω : Type*} {w : Fin 2 × Ω → ℝ} {ℓ : Fin 2 × Ω}
    (hw : 0 ≤ w ℓ) (uHat uStar : FlowField Ω) (τ : ℝ) :
    0 ≤ outlierRejectedWeights w uHat uStar τ ℓ := by
  rw [outlierRejectedWeights_def]
  split_ifs
  · exact hw
  · exact le_rfl

/-- Nonemptiness of the pixel-wise squared `ℓ₂`-error argmin index set for `idealWeights`. -/
theorem idealArgmin_nonempty {Ω : Type*} {N : ℕ} [NeZero N]
    (uHat : Fin N → FlowField Ω) (uStar : FlowField Ω) (p : Ω)
    [DecidablePred fun j : Fin N ↦
      ∀ m : Fin N, pixelEPE (uHat j) uStar p ^ 2 ≤ pixelEPE (uHat m) uStar p ^ 2] :
    ((Finset.univ : Finset (Fin N)).filter
      fun j ↦ ∀ m : Fin N,
        pixelEPE (uHat j) uStar p ^ 2 ≤ pixelEPE (uHat m) uStar p ^ 2).Nonempty := by
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin N))
    (fun j ↦ pixelEPE (uHat j) uStar p ^ 2) Finset.univ_nonempty
  exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, fun m ↦ hj m (Finset.mem_univ m)⟩⟩

/-- Ideal oracle weights selecting the smallest-index minimizer of the pixel-wise squared `ℓ₂`
error `pixelEPE (uHat j) uStar ℓ.2 ^ 2 = ‖pixelVec uStar ℓ.2 - pixelVec (uHat j) ℓ.2‖ ^ 2`
across `j : Fin N`, breaking ties deterministically via `Finset.min'`. Both horizontal and
vertical entries `(0, p)` and `(1, p)` at pixel `p` select the same estimator. -/
noncomputable def idealWeights {Ω : Type*} {N : ℕ} [NeZero N]
    (uHat : Fin N → FlowField Ω) (uStar : FlowField Ω) (i : Fin N) (ℓ : Fin 2 × Ω) : ℝ := by
  classical
  exact if i = Finset.min' ((Finset.univ : Finset (Fin N)).filter
      fun j ↦ ∀ m : Fin N,
        pixelEPE (uHat j) uStar ℓ.2 ^ 2 ≤ pixelEPE (uHat m) uStar ℓ.2 ^ 2)
      (idealArgmin_nonempty uHat uStar ℓ.2)
  then 1 else 0

/-- Definitional unfolding of `idealWeights`. -/
theorem idealWeights_def {Ω : Type*} {N : ℕ} [NeZero N]
    (uHat : Fin N → FlowField Ω) (uStar : FlowField Ω) (i : Fin N) (ℓ : Fin 2 × Ω) :
    idealWeights uHat uStar i ℓ =
      (by
        classical
        exact if i = Finset.min' ((Finset.univ : Finset (Fin N)).filter
            fun j ↦ ∀ m : Fin N,
              pixelEPE (uHat j) uStar ℓ.2 ^ 2 ≤ pixelEPE (uHat m) uStar ℓ.2 ^ 2)
            (idealArgmin_nonempty uHat uStar ℓ.2)
        then 1 else 0) := by
  rfl

/-- Ideal weights take values strictly in `{0, 1}`. -/
theorem idealWeights_eq_zero_or_one {Ω : Type*} {N : ℕ} [NeZero N]
    (uHat : Fin N → FlowField Ω) (uStar : FlowField Ω) (i : Fin N) (ℓ : Fin 2 × Ω) :
    idealWeights uHat uStar i ℓ = 0 ∨ idealWeights uHat uStar i ℓ = 1 := by
  rw [idealWeights_def]
  split_ifs <;> simp

/-- Nonnegativity of `idealWeights`. -/
theorem idealWeights_nonneg {Ω : Type*} {N : ℕ} [NeZero N]
    (uHat : Fin N → FlowField Ω) (uStar : FlowField Ω) (i : Fin N) (ℓ : Fin 2 × Ω) :
    0 ≤ idealWeights uHat uStar i ℓ := by
  rcases idealWeights_eq_zero_or_one uHat uStar i ℓ with h | h <;> simp [h]

/-- At each coordinate `ℓ`, the ideal weights sum to `1` across the `N` estimators. -/
theorem sum_idealWeights_eq_one {Ω : Type*} {N : ℕ} [NeZero N]
    (uHat : Fin N → FlowField Ω) (uStar : FlowField Ω) (ℓ : Fin 2 × Ω) :
    ∑ i : Fin N, idealWeights uHat uStar i ℓ = 1 := by
  simp only [idealWeights_def]
  rw [Finset.sum_ite_eq']
  simp

/-- Both flow components `(0, p)` and `(1, p)` at the same pixel `p` receive identical ideal
weights, selecting the same best estimator for the full 2D velocity vector at `p`. -/
theorem idealWeights_eq_of_snd_eq {Ω : Type*} {N : ℕ} [NeZero N]
    (uHat : Fin N → FlowField Ω) (uStar : FlowField Ω) (i : Fin N) (p : Ω) :
    idealWeights uHat uStar i (0, p) = idealWeights uHat uStar i (1, p) := by
  rfl

/-- Any estimator selected by `idealWeights` achieves the minimum squared pixel-wise `ℓ₂` error
at pixel `ℓ.2`. -/
theorem idealWeights_eq_one_le {Ω : Type*} {N : ℕ} [NeZero N]
    (uHat : Fin N → FlowField Ω) (uStar : FlowField Ω) {i : Fin N} {ℓ : Fin 2 × Ω}
    (h : idealWeights uHat uStar i ℓ = 1) (m : Fin N) :
    pixelEPE (uHat i) uStar ℓ.2 ^ 2 ≤ pixelEPE (uHat m) uStar ℓ.2 ^ 2 := by
  classical
  rw [idealWeights_def] at h
  split_ifs at h with hi
  · have hmem := Finset.min'_mem ((Finset.univ : Finset (Fin N)).filter
        fun j ↦ ∀ m' : Fin N,
          pixelEPE (uHat j) uStar ℓ.2 ^ 2 ≤ pixelEPE (uHat m') uStar ℓ.2 ^ 2)
      (idealArgmin_nonempty uHat uStar ℓ.2)
    rw [← hi] at hmem
    exact (Finset.mem_filter.1 hmem).2 m
  · simp at h

/-- Any estimator selected by `idealWeights` achieves the minimum pixel-wise `pixelEPE` at `ℓ.2`. -/
theorem idealWeights_eq_one_pixelEPE_le {Ω : Type*} {N : ℕ} [NeZero N]
    (uHat : Fin N → FlowField Ω) (uStar : FlowField Ω) {i : Fin N} {ℓ : Fin 2 × Ω}
    (h : idealWeights uHat uStar i ℓ = 1) (m : Fin N) :
    pixelEPE (uHat i) uStar ℓ.2 ≤ pixelEPE (uHat m) uStar ℓ.2 := by
  have hsq := idealWeights_eq_one_le uHat uStar h m
  rw [← Real.sqrt_sq (pixelEPE_nonneg (uHat i) uStar ℓ.2),
    ← Real.sqrt_sq (pixelEPE_nonneg (uHat m) uStar ℓ.2)]
  exact Real.sqrt_le_sqrt hsq

end WeightingSchemes

/-! ### Unregularized consensus equivalence (`λ_• = 0`) -/

section UnregularizedEquivalence

/-- A decoupled sum over flow coordinates is globally minimized on `FlowField Ω` if and only if
each scalar coordinate summand is globally minimized on `ℝ`. -/
private lemma isMinOn_sum_flowField_iff {Ω : Type*} [Fintype Ω]
    (g : (Fin 2 × Ω) → ℝ → ℝ) (zStar : FlowField Ω) :
    IsMinOn (fun z : FlowField Ω ↦ ∑ ℓ : Fin 2 × Ω, g ℓ (z ℓ)) Set.univ zStar ↔
      ∀ ℓ : Fin 2 × Ω, IsMinOn (g ℓ) Set.univ (zStar ℓ) := by
  constructor
  · intro hmin ℓ t _
    classical
    let z : FlowField Ω := WithLp.toLp 2 (fun ℓ' ↦ if ℓ' = ℓ then t else zStar ℓ')
    have hle : ∑ ℓ' : Fin 2 × Ω, g ℓ' (zStar ℓ') ≤ ∑ ℓ' : Fin 2 × Ω, g ℓ' (z ℓ') :=
      hmin (Set.mem_univ z)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ),
      ← Finset.add_sum_erase _ (fun ℓ' ↦ g ℓ' (z ℓ')) (Finset.mem_univ ℓ)] at hle
    have hrest :
        ∑ ℓ' ∈ Finset.univ.erase ℓ, g ℓ' (z ℓ') =
          ∑ ℓ' ∈ Finset.univ.erase ℓ, g ℓ' (zStar ℓ') := by
      refine Finset.sum_congr rfl fun ℓ' hℓ' ↦ ?_
      have hne : ℓ' ≠ ℓ := (Finset.mem_erase.1 hℓ').1
      simp [z, hne]
    have hz : z ℓ = t := by simp [z]
    rw [hrest, hz] at hle
    exact (add_le_add_iff_right _).1 hle
  · intro hmin z _
    exact Finset.sum_le_sum fun ℓ _ ↦ hmin ℓ (Set.mem_univ (z ℓ))

/-- Without regularization (`λ_• = 0`), for any positively homogeneous loss `φ` and any image `I₀`
with nonzero gradient `gradient I₀ (coord p) ≠ 0` at every pixel `p : Ω`, a flow field globally
minimizes the inner-weighted `gradAdjustedPEWeights` consensus data objective if and only if it
globally minimizes the inner-weighted `peWeights` consensus data objective. -/
theorem isMin_unregularized_gradAdjustedPE_iff_pe_of_homogeneous {Ω : Type*} [Fintype Ω] {N : ℕ}
    (I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (coord : Ω → EuclideanSpace ℝ (Fin 2)) (patch : Ω → Finset Ω)
    (uHat : Fin N → FlowField Ω) (φ : ℝ → ℝ) (zStar : FlowField Ω)
    (hgrad : ∀ p : Ω, gradient I₀ (coord p) ≠ 0)
    (hscale : ∀ c : ℝ, 0 < c → ∃ s : ℝ, 0 < s ∧ ∀ t : ℝ, φ (c * t) = s * φ t) :
    IsMinOn (fun z : FlowField Ω ↦ ∑ i : Fin N, ∑ ℓ : Fin 2 × Ω,
        φ (gradAdjustedPEWeights I₀ I₁ coord patch (uHat i) ℓ * (z ℓ - uHat i ℓ)))
        Set.univ zStar ↔
      IsMinOn (fun z : FlowField Ω ↦ ∑ i : Fin N, ∑ ℓ : Fin 2 × Ω,
        φ (peWeights I₀ I₁ coord patch (uHat i) ℓ * (z ℓ - uHat i ℓ)))
        Set.univ zStar := by
  have hswap₁ :
      (fun z : FlowField Ω ↦ ∑ i : Fin N, ∑ ℓ : Fin 2 × Ω,
        φ (gradAdjustedPEWeights I₀ I₁ coord patch (uHat i) ℓ * (z ℓ - uHat i ℓ))) =
      (fun z : FlowField Ω ↦ ∑ ℓ : Fin 2 × Ω, ∑ i : Fin N,
        φ (gradAdjustedPEWeights I₀ I₁ coord patch (uHat i) ℓ * (z ℓ - uHat i ℓ))) := by
    ext z; exact Finset.sum_comm
  have hswap₂ :
      (fun z : FlowField Ω ↦ ∑ i : Fin N, ∑ ℓ : Fin 2 × Ω,
        φ (peWeights I₀ I₁ coord patch (uHat i) ℓ * (z ℓ - uHat i ℓ))) =
      (fun z : FlowField Ω ↦ ∑ ℓ : Fin 2 × Ω, ∑ i : Fin N,
        φ (peWeights I₀ I₁ coord patch (uHat i) ℓ * (z ℓ - uHat i ℓ))) := by
    ext z; exact Finset.sum_comm
  rw [hswap₁, hswap₂,
    isMinOn_sum_flowField_iff
      (fun ℓ t ↦ ∑ i : Fin N,
        φ (gradAdjustedPEWeights I₀ I₁ coord patch (uHat i) ℓ * (t - uHat i ℓ))) zStar,
    isMinOn_sum_flowField_iff
      (fun ℓ t ↦ ∑ i : Fin N,
        φ (peWeights I₀ I₁ coord patch (uHat i) ℓ * (t - uHat i ℓ))) zStar]
  refine forall_congr' fun ℓ ↦ ?_
  have hc : 0 < ‖gradient I₀ (coord ℓ.2)‖ := norm_pos_iff.2 (hgrad ℓ.2)
  obtain ⟨s, hs, hφ⟩ := hscale ‖gradient I₀ (coord ℓ.2)‖ hc
  have hfac : ∀ t : ℝ,
      (∑ i : Fin N,
        φ (gradAdjustedPEWeights I₀ I₁ coord patch (uHat i) ℓ * (t - uHat i ℓ))) =
      s * ∑ i : Fin N,
        φ (peWeights I₀ I₁ coord patch (uHat i) ℓ * (t - uHat i ℓ)) := fun t ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gradAdjustedPEWeights_eq_norm_mul_peWeights, mul_assoc, hφ]
  have hfun :
      (fun t : ℝ ↦ ∑ i : Fin N,
        φ (gradAdjustedPEWeights I₀ I₁ coord patch (uHat i) ℓ * (t - uHat i ℓ))) =
      (fun t : ℝ ↦ s * ∑ i : Fin N,
        φ (peWeights I₀ I₁ coord patch (uHat i) ℓ * (t - uHat i ℓ))) :=
    funext hfac
  rw [hfun]
  exact ⟨fun hm t ht ↦ (mul_le_mul_iff_right₀ hs).1 (hm ht),
    fun hm t ht ↦ (mul_le_mul_iff_right₀ hs).2 (hm ht)⟩

/-- Unregularized equivalence between `gradAdjustedPEWeights` and `peWeights` for the inner-weighted
`ℓ₁` loss `φ(t) = |t|`. -/
theorem isMin_unregularized_gradAdjustedPE_iff_pe_l1 {Ω : Type*} [Fintype Ω] {N : ℕ}
    (I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (coord : Ω → EuclideanSpace ℝ (Fin 2)) (patch : Ω → Finset Ω)
    (uHat : Fin N → FlowField Ω) (zStar : FlowField Ω)
    (hgrad : ∀ p : Ω, gradient I₀ (coord p) ≠ 0) :
    IsMinOn (fun z : FlowField Ω ↦ ∑ i : Fin N, ∑ ℓ : Fin 2 × Ω,
        |gradAdjustedPEWeights I₀ I₁ coord patch (uHat i) ℓ * (z ℓ - uHat i ℓ)|)
        Set.univ zStar ↔
      IsMinOn (fun z : FlowField Ω ↦ ∑ i : Fin N, ∑ ℓ : Fin 2 × Ω,
        |peWeights I₀ I₁ coord patch (uHat i) ℓ * (z ℓ - uHat i ℓ)|)
        Set.univ zStar :=
  isMin_unregularized_gradAdjustedPE_iff_pe_of_homogeneous I₀ I₁ coord patch uHat abs zStar hgrad
    (fun c hc ↦ ⟨c, hc, fun t ↦ by rw [abs_mul, abs_of_pos hc]⟩)

/-- Unregularized equivalence between `gradAdjustedPEWeights` and `peWeights` for the inner-weighted
squared `ℓ₂` loss `φ(t) = t ^ 2`. -/
theorem isMin_unregularized_gradAdjustedPE_iff_pe_l2 {Ω : Type*} [Fintype Ω] {N : ℕ}
    (I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (coord : Ω → EuclideanSpace ℝ (Fin 2)) (patch : Ω → Finset Ω)
    (uHat : Fin N → FlowField Ω) (zStar : FlowField Ω)
    (hgrad : ∀ p : Ω, gradient I₀ (coord p) ≠ 0) :
    IsMinOn (fun z : FlowField Ω ↦ ∑ i : Fin N, ∑ ℓ : Fin 2 × Ω,
        (gradAdjustedPEWeights I₀ I₁ coord patch (uHat i) ℓ * (z ℓ - uHat i ℓ)) ^ 2)
        Set.univ zStar ↔
      IsMinOn (fun z : FlowField Ω ↦ ∑ i : Fin N, ∑ ℓ : Fin 2 × Ω,
        (peWeights I₀ I₁ coord patch (uHat i) ℓ * (z ℓ - uHat i ℓ)) ^ 2)
        Set.univ zStar :=
  isMin_unregularized_gradAdjustedPE_iff_pe_of_homogeneous I₀ I₁ coord patch uHat
    (fun t ↦ t ^ 2) zStar hgrad
    (fun c hc ↦ ⟨c ^ 2, sq_pos_of_pos hc, fun t ↦ mul_pow c t 2⟩)

/-- When `gradient I₀ (coord ℓ₀.2) = 0`, every weight `gradAdjustedPEWeights ... ℓ₀` vanishes, so
arbitrary coordinate updates at `ℓ₀` preserve global optimality of the unregularized inner-weighted
`gradAdjustedPEWeights` objective for any scalar loss `φ`; this explains why
`gradient I₀ (coord p) ≠ 0` is sharp in `isMin_unregularized_gradAdjustedPE_iff_pe_of_homogeneous`.
-/
theorem isMin_unregularized_gradAdjustedPE_update_of_grad_eq_zero {Ω : Type*} [Fintype Ω]
    {N : ℕ} (I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (coord : Ω → EuclideanSpace ℝ (Fin 2)) (patch : Ω → Finset Ω)
    (uHat : Fin N → FlowField Ω) (φ : ℝ → ℝ) (zStar : FlowField Ω)
    {ℓ₀ : Fin 2 × Ω} (h0 : gradient I₀ (coord ℓ₀.2) = 0)
    (hmin : IsMinOn (fun z : FlowField Ω ↦ ∑ i : Fin N, ∑ ℓ : Fin 2 × Ω,
        φ (gradAdjustedPEWeights I₀ I₁ coord patch (uHat i) ℓ * (z ℓ - uHat i ℓ)))
      Set.univ zStar)
    (t : ℝ) :
    IsMinOn (fun z : FlowField Ω ↦ ∑ i : Fin N, ∑ ℓ : Fin 2 × Ω,
        φ (gradAdjustedPEWeights I₀ I₁ coord patch (uHat i) ℓ * (z ℓ - uHat i ℓ)))
      Set.univ (by classical exact WithLp.toLp 2 (fun ℓ ↦ if ℓ = ℓ₀ then t else zStar ℓ)) := by
  classical
  have hswap :
      (fun z : FlowField Ω ↦ ∑ i : Fin N, ∑ ℓ : Fin 2 × Ω,
        φ (gradAdjustedPEWeights I₀ I₁ coord patch (uHat i) ℓ * (z ℓ - uHat i ℓ))) =
      (fun z : FlowField Ω ↦ ∑ ℓ : Fin 2 × Ω, ∑ i : Fin N,
        φ (gradAdjustedPEWeights I₀ I₁ coord patch (uHat i) ℓ * (z ℓ - uHat i ℓ))) := by
    ext z; exact Finset.sum_comm
  rw [hswap] at hmin ⊢
  rw [isMinOn_sum_flowField_iff
    (fun ℓ s ↦ ∑ i : Fin N,
      φ (gradAdjustedPEWeights I₀ I₁ coord patch (uHat i) ℓ * (s - uHat i ℓ))) zStar] at hmin
  rw [isMinOn_sum_flowField_iff
    (fun ℓ s ↦ ∑ i : Fin N,
      φ (gradAdjustedPEWeights I₀ I₁ coord patch (uHat i) ℓ * (s - uHat i ℓ)))]
  intro ℓ
  by_cases hℓ : ℓ = ℓ₀
  · subst hℓ
    intro s _
    simp [gradAdjustedPEWeights_eq_zero_of_grad_eq_zero I₀ I₁ coord patch _ h0]
  · simpa [hℓ] using hmin ℓ

/-- Oracle optimality of `idealWeights`: any global minimizer `zStar` of the unregularized
inner-weighted squared-error objective weighted by `idealWeights uHat uStar` achieves pixel-average
endpoint error at most `epe (uHat j) uStar` for every estimator `j : Fin N`. -/
theorem idealWeights_unregularized_epe_le {Ω : Type*} [Fintype Ω] {N : ℕ} [NeZero N]
    (uHat : Fin N → FlowField Ω) (uStar zStar : FlowField Ω)
    (hzStar : IsMinOn (fun z : FlowField Ω ↦ ∑ i : Fin N, ∑ ℓ : Fin 2 × Ω,
        (idealWeights uHat uStar i ℓ * (z ℓ - uHat i ℓ)) ^ 2) Set.univ zStar)
    (j : Fin N) : epe zStar uStar ≤ epe (uHat j) uStar := by
  classical
  have hswap :
      (fun z : FlowField Ω ↦ ∑ i : Fin N, ∑ ℓ : Fin 2 × Ω,
        (idealWeights uHat uStar i ℓ * (z ℓ - uHat i ℓ)) ^ 2) =
      (fun z : FlowField Ω ↦ ∑ ℓ : Fin 2 × Ω, ∑ i : Fin N,
        (idealWeights uHat uStar i ℓ * (z ℓ - uHat i ℓ)) ^ 2) := by
    ext z; exact Finset.sum_comm
  rw [hswap, isMinOn_sum_flowField_iff
    (fun ℓ t ↦ ∑ i : Fin N, (idealWeights uHat uStar i ℓ * (t - uHat i ℓ)) ^ 2) zStar] at hzStar
  refine epe_le_of_forall_pixelEPE_le fun p ↦ ?_
  let iStar : Fin N := Finset.min' ((Finset.univ : Finset (Fin N)).filter
      fun j' ↦ ∀ m : Fin N,
        pixelEPE (uHat j') uStar p ^ 2 ≤ pixelEPE (uHat m) uStar p ^ 2)
    (idealArgmin_nonempty uHat uStar p)
  have hcoord : ∀ c : Fin 2, zStar (c, p) = uHat iStar (c, p) := by
    intro c
    have hsum : ∀ t : ℝ,
        (∑ i : Fin N, (idealWeights uHat uStar i (c, p) * (t - uHat i (c, p))) ^ 2) =
          (t - uHat iStar (c, p)) ^ 2 := fun t ↦ by
      have hterm : ∀ i : Fin N,
          (idealWeights uHat uStar i (c, p) * (t - uHat i (c, p))) ^ 2 =
            if i = iStar then (t - uHat i (c, p)) ^ 2 else 0 := fun i ↦ by
        simp only [idealWeights_def, iStar]
        split_ifs <;> simp
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      simp
    have hmin_pt :
        (∑ i : Fin N, (idealWeights uHat uStar i (c, p) * (zStar (c, p) - uHat i (c, p))) ^ 2) ≤
          ∑ i : Fin N,
            (idealWeights uHat uStar i (c, p) * (uHat iStar (c, p) - uHat i (c, p))) ^ 2 :=
      hzStar (c, p) (Set.mem_univ (uHat iStar (c, p)))
    rw [hsum (zStar (c, p)), hsum (uHat iStar (c, p)), sub_self, zero_pow two_ne_zero] at hmin_pt
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hmin_pt (sq_nonneg _)))
  have hvec : pixelVec zStar p = pixelVec (uHat iStar) p := by
    ext c
    exact hcoord c
  have hpx : pixelEPE zStar uStar p = pixelEPE (uHat iStar) uStar p := by
    simp only [pixelEPE_def, hvec]
  rw [hpx]
  have hiStar : idealWeights uHat uStar iStar (0, p) = 1 := by
    rw [idealWeights_def]
    simp [iStar]
  exact idealWeights_eq_one_pixelEPE_le uHat uStar hiStar j

end UnregularizedEquivalence

/-! ### Statistical estimator model and photometric variance upper bound -/

section StatisticalModel

/-- Modeling assumption for random PIV displacement estimates `uHat : Fin N → α → ℝ²` with
ground-truth flow `uStar` and per-algorithm isotropic variances `σ_sq`: spatial brightness
constancy holds, each estimator is integrable and unbiased (`𝔼[uHat i] = uStar`), and each
estimator has finite second moment with isotropic covariance matrix `σ_sq i • I₂`. -/
def IsAssumptionBlue {α : Type*} [MeasurableSpace α] {N : ℕ} (P : Measure α)
    (I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ) (uStar : EuclideanSpace ℝ (Fin 2))
    (uHat : Fin N → α → EuclideanSpace ℝ (Fin 2)) (σ_sq : Fin N → ℝ) : Prop :=
  IsSpatialBrightnessConstancy I₀ I₁ uStar ∧
    (∀ i, Integrable (uHat i) P ∧ ∫ ω, uHat i ω ∂P = uStar) ∧
    (∀ i, MemLp (uHat i) 2 P ∧
      TauCeti.covMatrix (P.map (uHat i)) = σ_sq i • (1 : Matrix (Fin 2) (Fin 2) ℝ))

/-- Definitional unfolding of `IsAssumptionBlue`. -/
theorem isAssumptionBlue_def {α : Type*} [MeasurableSpace α] {N : ℕ} (P : Measure α)
    (I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ) (uStar : EuclideanSpace ℝ (Fin 2))
    (uHat : Fin N → α → EuclideanSpace ℝ (Fin 2)) (σ_sq : Fin N → ℝ) :
    IsAssumptionBlue P I₀ I₁ uStar uHat σ_sq =
      (IsSpatialBrightnessConstancy I₀ I₁ uStar ∧
        (∀ i, Integrable (uHat i) P ∧ ∫ ω, uHat i ω ∂P = uStar) ∧
        (∀ i, MemLp (uHat i) 2 P ∧
          TauCeti.covMatrix (P.map (uHat i)) = σ_sq i • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  rfl

/-- Equivalence characterization of `IsAssumptionBlue`. -/
@[grind =]
theorem isAssumptionBlue_iff {α : Type*} [MeasurableSpace α] {N : ℕ} {P : Measure α}
    {I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ} {uStar : EuclideanSpace ℝ (Fin 2)}
    {uHat : Fin N → α → EuclideanSpace ℝ (Fin 2)} {σ_sq : Fin N → ℝ} :
    IsAssumptionBlue P I₀ I₁ uStar uHat σ_sq ↔
      IsSpatialBrightnessConstancy I₀ I₁ uStar ∧
        (∀ i, Integrable (uHat i) P ∧ ∫ ω, uHat i ω ∂P = uStar) ∧
        (∀ i, MemLp (uHat i) 2 P ∧
          TauCeti.covMatrix (P.map (uHat i)) = σ_sq i • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
  Iff.rfl

namespace IsAssumptionBlue

/-- Accessor for spatial brightness constancy from `IsAssumptionBlue`. -/
theorem isSpatialBrightnessConstancy {α : Type*} [MeasurableSpace α] {N : ℕ} {P : Measure α}
    {I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ} {uStar : EuclideanSpace ℝ (Fin 2)}
    {uHat : Fin N → α → EuclideanSpace ℝ (Fin 2)} {σ_sq : Fin N → ℝ}
    (h : IsAssumptionBlue P I₀ I₁ uStar uHat σ_sq) :
    IsSpatialBrightnessConstancy I₀ I₁ uStar :=
  h.1

/-- Accessor for `Integrable (uHat i) P` from `IsAssumptionBlue`. -/
theorem integrable {α : Type*} [MeasurableSpace α] {N : ℕ} {P : Measure α}
    {I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ} {uStar : EuclideanSpace ℝ (Fin 2)}
    {uHat : Fin N → α → EuclideanSpace ℝ (Fin 2)} {σ_sq : Fin N → ℝ}
    (h : IsAssumptionBlue P I₀ I₁ uStar uHat σ_sq) (i : Fin N) :
    Integrable (uHat i) P :=
  (h.2.1 i).1

/-- Accessor for unbiasedness `∫ ω, uHat i ω ∂P = uStar` from `IsAssumptionBlue`. -/
theorem integral_eq {α : Type*} [MeasurableSpace α] {N : ℕ} {P : Measure α}
    {I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ} {uStar : EuclideanSpace ℝ (Fin 2)}
    {uHat : Fin N → α → EuclideanSpace ℝ (Fin 2)} {σ_sq : Fin N → ℝ}
    (h : IsAssumptionBlue P I₀ I₁ uStar uHat σ_sq) (i : Fin N) :
    ∫ ω, uHat i ω ∂P = uStar :=
  (h.2.1 i).2

/-- Accessor for `MemLp (uHat i) 2 P` from `IsAssumptionBlue`. -/
theorem memLp {α : Type*} [MeasurableSpace α] {N : ℕ} {P : Measure α}
    {I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ} {uStar : EuclideanSpace ℝ (Fin 2)}
    {uHat : Fin N → α → EuclideanSpace ℝ (Fin 2)} {σ_sq : Fin N → ℝ}
    (h : IsAssumptionBlue P I₀ I₁ uStar uHat σ_sq) (i : Fin N) :
    MemLp (uHat i) 2 P :=
  (h.2.2 i).1

/-- Accessor for the isotropic covariance matrix identity from `IsAssumptionBlue`. -/
theorem covMatrix_eq {α : Type*} [MeasurableSpace α] {N : ℕ} {P : Measure α}
    {I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ} {uStar : EuclideanSpace ℝ (Fin 2)}
    {uHat : Fin N → α → EuclideanSpace ℝ (Fin 2)} {σ_sq : Fin N → ℝ}
    (h : IsAssumptionBlue P I₀ I₁ uStar uHat σ_sq) (i : Fin N) :
    TauCeti.covMatrix (P.map (uHat i)) = σ_sq i • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  (h.2.2 i).2

/-- Nonnegativity of `σ_sq i` under a probability measure. -/
theorem σ_sq_nonneg {α : Type*} [MeasurableSpace α] {N : ℕ} {P : Measure α}
    [IsProbabilityMeasure P] {I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {uStar : EuclideanSpace ℝ (Fin 2)} {uHat : Fin N → α → EuclideanSpace ℝ (Fin 2)}
    {σ_sq : Fin N → ℝ} (h : IsAssumptionBlue P I₀ I₁ uStar uHat σ_sq) (i : Fin N) :
    0 ≤ σ_sq i := by
  have hXm : AEMeasurable (uHat i) P := (h.memLp i).aestronglyMeasurable.aemeasurable
  have hmap : MemLp id 2 (P.map (uHat i)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hXm).2 (h.memLp i)
  have hpsd := TauCeti.posSemidef_covMatrix (P.map (uHat i)) hmap
  have h00 := hpsd.diag_nonneg (i := 0)
  rw [h.covMatrix_eq i] at h00
  simpa using h00

end IsAssumptionBlue

/-- Under `IsAssumptionBlue`, the expected squared inner product of `gradI₀ q` with the estimation
error `uHat i ω - uStar` equals `σ_sq i * ‖gradI₀ q‖ ^ 2`. -/
theorem variance_proj_grad_eq_mul_norm_sq {α : Type*} [MeasurableSpace α] {N : ℕ}
    {P : Measure α} [IsProbabilityMeasure P] {I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {q uStar : EuclideanSpace ℝ (Fin 2)} {uHat : Fin N → α → EuclideanSpace ℝ (Fin 2)}
    {σ_sq : Fin N → ℝ} (hblue : IsAssumptionBlue P I₀ I₁ uStar uHat σ_sq)
    (gradI₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (i : Fin N) :
    ∫ ω, ⟪gradI₀ q, uHat i ω - uStar⟫ ^ 2 ∂P = σ_sq i * ‖gradI₀ q‖ ^ 2 := by
  set v : EuclideanSpace ℝ (Fin 2) := gradI₀ q
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦ v a * v b
  have hcov :=
    TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix_map
      (hblue.memLp i) B
  rw [hblue.integral_eq i, hblue.covMatrix_eq i] at hcov
  have hquad : ∀ x : EuclideanSpace ℝ (Fin 2), ⟪B.toEuclideanLin x, x⟫ = ⟪v, x⟫ ^ 2 := by
    intro x
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, B, Matrix.of_apply, Fin.sum_univ_two]
    ring
  simp_rw [hquad] at hcov
  have htrace : (B * (σ_sq i • (1 : Matrix (Fin 2) (Fin 2) ℝ))).trace = σ_sq i * ‖v‖ ^ 2 := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, EuclideanSpace.norm_sq_eq]
    simp only [Matrix.trace, Matrix.diag_apply, B, Matrix.of_apply, Fin.sum_univ_two,
      Real.norm_eq_abs, sq_abs]
    ring
  exact hcov.trans htrace

/-- For any `L`-smooth image `I₀` with gradient field `gradI₀`, Mathlib's `gradient I₀ q`
coincides with `gradI₀ q` at every point `q`. -/
theorem gradient_eq_of_hasLipschitzGrad {L : ℝ} {I₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {gradI₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hI₀ : TauCeti.HasLipschitzGrad L I₀ gradI₀) (q : EuclideanSpace ℝ (Fin 2)) :
    gradient I₀ q = gradI₀ q := by
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.2 ?_)
  convert hI₀.hasFDerivAt q using 1
  ext w
  simp

private lemma integrable_sq_photometric_residual_of_taylor {α : Type*} [MeasurableSpace α] {N : ℕ}
    {P : Measure α} [IsProbabilityMeasure P] {C : ℝ}
    {I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {gradI₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {q uStar : EuclideanSpace ℝ (Fin 2)} {uHat : Fin N → α → EuclideanSpace ℝ (Fin 2)}
    {σ_sq : Fin N → ℝ} (hblue : IsAssumptionBlue P I₀ I₁ uStar uHat σ_sq)
    (hI₀_cont : Continuous I₀)
    (htaylor : ∀ d : EuclideanSpace ℝ (Fin 2),
      |I₀ (q + d) - I₀ q - ⟪gradI₀ q, d⟫| ≤ C * ‖d‖ ^ 2)
    (i : Fin N) (h4 : MemLp (fun ω ↦ uHat i ω - uStar) 4 P) :
    Integrable (fun ω ↦ (I₀ q - I₁ (q + uHat i ω)) ^ 2) P := by
  let d : α → EuclideanSpace ℝ (Fin 2) := fun ω ↦ uHat i ω - uStar
  let e : α → ℝ := fun ω ↦ I₀ q - I₁ (q + uHat i ω)
  have he_eq : ∀ ω, e ω = I₀ q - I₀ (q + d ω) := fun ω ↦ by
    simp only [e, d, hblue.isSpatialBrightnessConstancy.imageOne_add_eq q (uHat i ω)]
  have hint4 : Integrable (fun ω ↦ ‖d ω‖ ^ 4) P := h4.integrable_norm_pow'
  have hint2 : Integrable (fun ω ↦ ‖d ω‖ ^ 2) P :=
    (h4.mono_exponent (by norm_num)).integrable_norm_pow'
  have he_fun : (fun ω ↦ e ω ^ 2) = fun ω ↦ (I₀ q - I₀ (q + d ω)) ^ 2 := by
    ext ω; rw [he_eq ω]
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ (I₀ q - I₀ (q + x)) ^ 2 :=
    (continuous_const.sub (hI₀_cont.comp (continuous_const.add continuous_id))).pow 2
  have hmeas : AEStronglyMeasurable (fun ω ↦ e ω ^ 2) P := by
    rw [he_fun]
    exact hcont.comp_aestronglyMeasurable h4.aestronglyMeasurable
  have hmaj : Integrable (fun ω ↦ 2 * ‖gradI₀ q‖ ^ 2 * ‖d ω‖ ^ 2 +
      2 * C ^ 2 * ‖d ω‖ ^ 4) P :=
    (hint2.const_mul _).add (hint4.const_mul _)
  refine hmaj.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  have hr : |I₀ (q + d ω) - I₀ q - ⟪gradI₀ q, d ω⟫| ≤ C * ‖d ω‖ ^ 2 := htaylor (d ω)
  have he_abs : |e ω| ≤ ‖gradI₀ q‖ * ‖d ω‖ + C * ‖d ω‖ ^ 2 := by
    have hdecomp : e ω = -(I₀ (q + d ω) - I₀ q - ⟪gradI₀ q, d ω⟫) - ⟪gradI₀ q, d ω⟫ := by
      rw [he_eq ω]; ring
    rw [hdecomp]
    calc |-(I₀ (q + d ω) - I₀ q - ⟪gradI₀ q, d ω⟫) - ⟪gradI₀ q, d ω⟫|
        ≤ |-(I₀ (q + d ω) - I₀ q - ⟪gradI₀ q, d ω⟫)| + |⟪gradI₀ q, d ω⟫| :=
          abs_sub _ _
      _ = |I₀ (q + d ω) - I₀ q - ⟪gradI₀ q, d ω⟫| + |⟪gradI₀ q, d ω⟫| := by
          rw [abs_neg]
      _ ≤ C * ‖d ω‖ ^ 2 + ‖gradI₀ q‖ * ‖d ω‖ :=
          add_le_add hr (abs_real_inner_le_norm _ _)
      _ = ‖gradI₀ q‖ * ‖d ω‖ + C * ‖d ω‖ ^ 2 := add_comm _ _
  have hsq_le : e ω ^ 2 ≤ (‖gradI₀ q‖ * ‖d ω‖ + C * ‖d ω‖ ^ 2) ^ 2 := by
    rw [← sq_abs (e ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) he_abs 2
  have htwo : (‖gradI₀ q‖ * ‖d ω‖ + C * ‖d ω‖ ^ 2) ^ 2 ≤
      2 * ‖gradI₀ q‖ ^ 2 * ‖d ω‖ ^ 2 + 2 * C ^ 2 * ‖d ω‖ ^ 4 := by
    nlinarith [sq_nonneg (‖gradI₀ q‖ * ‖d ω‖ - C * ‖d ω‖ ^ 2)]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hsq_le.trans htwo

private lemma sigma_sq_mul_norm_grad_sq_le_integral_add_of_taylor {α : Type*} [MeasurableSpace α]
    {N : ℕ} {P : Measure α} [IsProbabilityMeasure P] {C : ℝ}
    {I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {gradI₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {q uStar : EuclideanSpace ℝ (Fin 2)} {uHat : Fin N → α → EuclideanSpace ℝ (Fin 2)}
    {σ_sq : Fin N → ℝ} (hblue : IsAssumptionBlue P I₀ I₁ uStar uHat σ_sq)
    (hC : 0 ≤ C) (hI₀_cont : Continuous I₀)
    (htaylor : ∀ d : EuclideanSpace ℝ (Fin 2),
      |I₀ (q + d) - I₀ q - ⟪gradI₀ q, d⟫| ≤ C * ‖d‖ ^ 2)
    (i : Fin N) (h4 : MemLp (fun ω ↦ uHat i ω - uStar) 4 P) :
    σ_sq i * ‖gradI₀ q‖ ^ 2 ≤
      ∫ ω, ((I₀ q - I₁ (q + uHat i ω)) ^ 2 +
        2 * C * ‖gradI₀ q‖ * ‖uHat i ω - uStar‖ ^ 3) ∂P := by
  let d : α → EuclideanSpace ℝ (Fin 2) := fun ω ↦ uHat i ω - uStar
  let e : α → ℝ := fun ω ↦ I₀ q - I₁ (q + uHat i ω)
  have he_eq : ∀ ω, e ω = I₀ q - I₀ (q + d ω) := fun ω ↦ by
    simp only [e, d, hblue.isSpatialBrightnessConstancy.imageOne_add_eq q (uHat i ω)]
  have hpt : ∀ ω, ⟪gradI₀ q, d ω⟫ ^ 2 ≤
      e ω ^ 2 + 2 * C * ‖gradI₀ q‖ * ‖d ω‖ ^ 3 := by
    intro ω
    let r : ℝ := I₀ (q + d ω) - I₀ q - ⟪gradI₀ q, d ω⟫
    have hr : |r| ≤ C * ‖d ω‖ ^ 2 := htaylor (d ω)
    have her : e ω = -(r + ⟪gradI₀ q, d ω⟫) := by
      rw [he_eq ω]
      dsimp only [r]
      ring
    have hsq : ⟪gradI₀ q, d ω⟫ ^ 2 = e ω ^ 2 - 2 * ⟪gradI₀ q, d ω⟫ * r - r ^ 2 := by
      rw [her]
      ring
    have hcs : |⟪gradI₀ q, d ω⟫| ≤ ‖gradI₀ q‖ * ‖d ω‖ := abs_real_inner_le_norm _ _
    have hprod : -⟪gradI₀ q, d ω⟫ * r ≤ ‖gradI₀ q‖ * ‖d ω‖ * (C * ‖d ω‖ ^ 2) := by
      calc -⟪gradI₀ q, d ω⟫ * r = -(r * ⟪gradI₀ q, d ω⟫) := by ring
        _ ≤ |r * ⟪gradI₀ q, d ω⟫| := neg_le_abs _
        _ = |r| * |⟪gradI₀ q, d ω⟫| := abs_mul _ _
        _ ≤ (C * ‖d ω‖ ^ 2) * (‖gradI₀ q‖ * ‖d ω‖) :=
          mul_le_mul hr hcs (abs_nonneg _) (mul_nonneg hC (sq_nonneg _))
        _ = ‖gradI₀ q‖ * ‖d ω‖ * (C * ‖d ω‖ ^ 2) := by ring
    have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
    linarith [show 2 * (‖gradI₀ q‖ * ‖d ω‖ * (C * ‖d ω‖ ^ 2)) =
        2 * C * ‖gradI₀ q‖ * ‖d ω‖ ^ 3 by ring]
  have hint3 : Integrable (fun ω ↦ ‖d ω‖ ^ 3) P :=
    (h4.mono_exponent (by norm_num)).integrable_norm_pow'
  have hint2 : Integrable (fun ω ↦ ‖d ω‖ ^ 2) P :=
    (h4.mono_exponent (by norm_num)).integrable_norm_pow'
  have hint_proj : Integrable (fun ω ↦ ⟪gradI₀ q, d ω⟫ ^ 2) P := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ ⟪gradI₀ q, d ω⟫ ^ 2) P :=
      ((continuous_const.inner continuous_id).pow 2).comp_aestronglyMeasurable
        h4.aestronglyMeasurable
    refine (hint2.const_mul (‖gradI₀ q‖ ^ 2)).mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
    have hcs := abs_real_inner_le_norm (gradI₀ q) (d ω)
    have hsq_le : ⟪gradI₀ q, d ω⟫ ^ 2 ≤ (‖gradI₀ q‖ * ‖d ω‖) ^ 2 := by
      rw [← sq_abs ⟪gradI₀ q, d ω⟫]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    linarith [show (‖gradI₀ q‖ * ‖d ω‖) ^ 2 = ‖gradI₀ q‖ ^ 2 * ‖d ω‖ ^ 2 by ring]
  have hint_e : Integrable (fun ω ↦ e ω ^ 2) P :=
    integrable_sq_photometric_residual_of_taylor hblue hI₀_cont htaylor i h4
  have hint_cubic : Integrable (fun ω ↦ 2 * C * ‖gradI₀ q‖ * ‖d ω‖ ^ 3) P :=
    hint3.const_mul _
  rw [← variance_proj_grad_eq_mul_norm_sq hblue gradI₀ i]
  exact integral_mono hint_proj (hint_e.add hint_cubic) hpt

/-- Tight upper bound on `σ_sq i * ‖gradI₀ q‖ ^ 2` via the expected squared photometric residual
and the third-moment Taylor remainder term for a general quadratic Taylor constant `C ≥ 0`. -/
theorem sigma_sq_mul_norm_grad_sq_le_tight_of_taylor {α : Type*} [MeasurableSpace α] {N : ℕ}
    {P : Measure α} [IsProbabilityMeasure P] {C : ℝ}
    {I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {gradI₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {q uStar : EuclideanSpace ℝ (Fin 2)} {uHat : Fin N → α → EuclideanSpace ℝ (Fin 2)}
    {σ_sq : Fin N → ℝ} (hblue : IsAssumptionBlue P I₀ I₁ uStar uHat σ_sq)
    (hC : 0 ≤ C) (hI₀_cont : Continuous I₀)
    (htaylor : ∀ d : EuclideanSpace ℝ (Fin 2),
      |I₀ (q + d) - I₀ q - ⟪gradI₀ q, d⟫| ≤ C * ‖d‖ ^ 2)
    (i : Fin N) (h4 : MemLp (fun ω ↦ uHat i ω - uStar) 4 P) :
    σ_sq i * ‖gradI₀ q‖ ^ 2 ≤
      ∫ ω, (I₀ q - I₁ (q + uHat i ω)) ^ 2 ∂P +
        ∫ ω, 2 * C * ‖gradI₀ q‖ * ‖uHat i ω - uStar‖ ^ 3 ∂P := by
  have hint_e := integrable_sq_photometric_residual_of_taylor hblue hI₀_cont htaylor i h4
  have hint3 : Integrable (fun ω ↦ ‖uHat i ω - uStar‖ ^ 3) P :=
    (h4.mono_exponent (by norm_num)).integrable_norm_pow'
  have hint_cubic : Integrable (fun ω ↦ 2 * C * ‖gradI₀ q‖ * ‖uHat i ω - uStar‖ ^ 3) P :=
    hint3.const_mul _
  rw [← integral_add hint_e hint_cubic]
  exact sigma_sq_mul_norm_grad_sq_le_integral_add_of_taylor hblue hC hI₀_cont htaylor i h4

/-- Tight upper bound on `σ_sq i * ‖gradI₀ q‖ ^ 2` via the expected squared photometric residual
and the third-moment Taylor remainder term for `L`-smooth `I₀`. -/
theorem sigma_sq_mul_norm_grad_sq_le_tight {α : Type*} [MeasurableSpace α] {N : ℕ}
    {P : Measure α} [IsProbabilityMeasure P] {L : ℝ}
    {I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {gradI₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {q uStar : EuclideanSpace ℝ (Fin 2)} {uHat : Fin N → α → EuclideanSpace ℝ (Fin 2)}
    {σ_sq : Fin N → ℝ} (hblue : IsAssumptionBlue P I₀ I₁ uStar uHat σ_sq)
    (hI₀ : TauCeti.HasLipschitzGrad L I₀ gradI₀) (i : Fin N)
    (h4 : MemLp (fun ω ↦ uHat i ω - uStar) 4 P) :
    σ_sq i * ‖gradI₀ q‖ ^ 2 ≤
      ∫ ω, (I₀ q - I₁ (q + uHat i ω)) ^ 2 ∂P +
        ∫ ω, 2 * (L / 2) * ‖gradI₀ q‖ * ‖uHat i ω - uStar‖ ^ 3 ∂P :=
  sigma_sq_mul_norm_grad_sq_le_tight_of_taylor hblue
    (div_nonneg hI₀.nonneg (by norm_num)) hI₀.continuous
    (fun d ↦ by simpa only [add_sub_cancel_left] using hI₀.abs_sub_sub_inner_le q (q + d)) i h4

/-- Photometric variance upper bound for a general quadratic Taylor remainder constant `C ≥ 0`
including the nonnegative fourth-moment remainder term. -/
theorem sigma_sq_mul_norm_grad_sq_le_of_taylor {α : Type*} [MeasurableSpace α] {N : ℕ}
    {P : Measure α} [IsProbabilityMeasure P] {C : ℝ}
    {I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {gradI₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {q uStar : EuclideanSpace ℝ (Fin 2)} {uHat : Fin N → α → EuclideanSpace ℝ (Fin 2)}
    {σ_sq : Fin N → ℝ} (hblue : IsAssumptionBlue P I₀ I₁ uStar uHat σ_sq)
    (hC : 0 ≤ C) (hI₀_cont : Continuous I₀)
    (htaylor : ∀ d : EuclideanSpace ℝ (Fin 2),
      |I₀ (q + d) - I₀ q - ⟪gradI₀ q, d⟫| ≤ C * ‖d‖ ^ 2)
    (i : Fin N) (h4 : MemLp (fun ω ↦ uHat i ω - uStar) 4 P) :
    σ_sq i * ‖gradI₀ q‖ ^ 2 ≤
      ∫ ω, (I₀ q - I₁ (q + uHat i ω)) ^ 2 ∂P +
        ∫ ω, (2 * C * ‖gradI₀ q‖ * ‖uHat i ω - uStar‖ ^ 3 +
          C ^ 2 * ‖uHat i ω - uStar‖ ^ 4) ∂P := by
  have htight := sigma_sq_mul_norm_grad_sq_le_tight_of_taylor hblue hC hI₀_cont htaylor i h4
  have hint4 : Integrable (fun ω ↦ ‖uHat i ω - uStar‖ ^ 4) P := h4.integrable_norm_pow'
  have hint3 : Integrable (fun ω ↦ ‖uHat i ω - uStar‖ ^ 3) P :=
    (h4.mono_exponent (by norm_num)).integrable_norm_pow'
  have hint_cubic :
      Integrable (fun ω ↦ 2 * C * ‖gradI₀ q‖ * ‖uHat i ω - uStar‖ ^ 3) P :=
    hint3.const_mul _
  have hint_rhs :
      Integrable (fun ω ↦ 2 * C * ‖gradI₀ q‖ * ‖uHat i ω - uStar‖ ^ 3 +
        C ^ 2 * ‖uHat i ω - uStar‖ ^ 4) P :=
    hint_cubic.add (hint4.const_mul _)
  have hmono :
      ∫ ω, 2 * C * ‖gradI₀ q‖ * ‖uHat i ω - uStar‖ ^ 3 ∂P ≤
        ∫ ω, (2 * C * ‖gradI₀ q‖ * ‖uHat i ω - uStar‖ ^ 3 +
          C ^ 2 * ‖uHat i ω - uStar‖ ^ 4) ∂P :=
    integral_mono hint_cubic hint_rhs fun ω ↦
      le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) 4))
  linarith

/-- Photometric variance upper bound with constant `C = L / 2` including the nonnegative
fourth-moment remainder term. -/
theorem sigma_sq_mul_norm_grad_sq_le {α : Type*} [MeasurableSpace α] {N : ℕ}
    {P : Measure α} [IsProbabilityMeasure P] {L : ℝ}
    {I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {gradI₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {q uStar : EuclideanSpace ℝ (Fin 2)} {uHat : Fin N → α → EuclideanSpace ℝ (Fin 2)}
    {σ_sq : Fin N → ℝ} (hblue : IsAssumptionBlue P I₀ I₁ uStar uHat σ_sq)
    (hI₀ : TauCeti.HasLipschitzGrad L I₀ gradI₀) (i : Fin N)
    (h4 : MemLp (fun ω ↦ uHat i ω - uStar) 4 P) :
    σ_sq i * ‖gradI₀ q‖ ^ 2 ≤
      ∫ ω, (I₀ q - I₁ (q + uHat i ω)) ^ 2 ∂P +
        ∫ ω, (2 * (L / 2) * ‖gradI₀ q‖ * ‖uHat i ω - uStar‖ ^ 3 +
          (L / 2) ^ 2 * ‖uHat i ω - uStar‖ ^ 4) ∂P :=
  sigma_sq_mul_norm_grad_sq_le_of_taylor hblue
    (div_nonneg hI₀.nonneg (by norm_num)) hI₀.continuous
    (fun d ↦ by simpa only [add_sub_cancel_left] using hI₀.abs_sub_sub_inner_le q (q + d)) i h4

/-- Divided photometric variance upper bound matching `prop:upper-bound-pe` (`eq:upper-bound-pe`)
for a general quadratic Taylor remainder constant `C ≥ 0` and nonzero gradient `gradI₀ q ≠ 0`:
`σ_sq i ≤ 𝔼[e² + 2 C ‖gradI₀ q‖ ‖Δ‖³] * (‖gradI₀ q‖²)⁻¹`. -/
theorem sigma_sq_le_of_taylor {α : Type*} [MeasurableSpace α] {N : ℕ}
    {P : Measure α} [IsProbabilityMeasure P] {C : ℝ}
    {I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {gradI₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {q uStar : EuclideanSpace ℝ (Fin 2)} {uHat : Fin N → α → EuclideanSpace ℝ (Fin 2)}
    {σ_sq : Fin N → ℝ} (hblue : IsAssumptionBlue P I₀ I₁ uStar uHat σ_sq)
    (hC : 0 ≤ C) (hI₀_cont : Continuous I₀)
    (htaylor : ∀ d : EuclideanSpace ℝ (Fin 2),
      |I₀ (q + d) - I₀ q - ⟪gradI₀ q, d⟫| ≤ C * ‖d‖ ^ 2)
    (hg : gradI₀ q ≠ 0) (i : Fin N)
    (h4 : MemLp (fun ω ↦ uHat i ω - uStar) 4 P) :
    σ_sq i ≤
      (∫ ω, ((I₀ q - I₁ (q + uHat i ω)) ^ 2 +
        2 * C * ‖gradI₀ q‖ * ‖uHat i ω - uStar‖ ^ 3) ∂P) *
        (‖gradI₀ q‖ ^ 2)⁻¹ := by
  have hgpos : 0 < ‖gradI₀ q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hg)
  rw [le_mul_inv_iff₀ hgpos]
  exact sigma_sq_mul_norm_grad_sq_le_integral_add_of_taylor hblue hC hI₀_cont htaylor i h4

/-- Divided photometric variance upper bound (`prop:upper-bound-pe`, `eq:upper-bound-pe`) for an
`L`-smooth image `I₀` with gradient `gradI₀` (`C = L / 2`) and `gradI₀ q ≠ 0`. -/
theorem sigma_sq_le {α : Type*} [MeasurableSpace α] {N : ℕ}
    {P : Measure α} [IsProbabilityMeasure P] {L : ℝ}
    {I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {gradI₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {q uStar : EuclideanSpace ℝ (Fin 2)} {uHat : Fin N → α → EuclideanSpace ℝ (Fin 2)}
    {σ_sq : Fin N → ℝ} (hblue : IsAssumptionBlue P I₀ I₁ uStar uHat σ_sq)
    (hI₀ : TauCeti.HasLipschitzGrad L I₀ gradI₀) (hg : gradI₀ q ≠ 0) (i : Fin N)
    (h4 : MemLp (fun ω ↦ uHat i ω - uStar) 4 P) :
    σ_sq i ≤
      (∫ ω, ((I₀ q - I₁ (q + uHat i ω)) ^ 2 +
        2 * (L / 2) * ‖gradI₀ q‖ * ‖uHat i ω - uStar‖ ^ 3) ∂P) *
        (‖gradI₀ q‖ ^ 2)⁻¹ :=
  sigma_sq_le_of_taylor hblue (div_nonneg hI₀.nonneg (by norm_num)) hI₀.continuous
    (fun d ↦ by simpa only [add_sub_cancel_left] using hI₀.abs_sub_sub_inner_le q (q + d))
    hg i h4

/-- Divided photometric variance upper bound (`prop:upper-bound-pe`, `eq:upper-bound-pe`) stated
directly in terms of Mathlib's `gradient I₀ q` for an `L`-smooth image `I₀` with
`gradient I₀ q ≠ 0`. -/
theorem sigma_sq_le_gradient {α : Type*} [MeasurableSpace α] {N : ℕ}
    {P : Measure α} [IsProbabilityMeasure P] {L : ℝ}
    {I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {gradI₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {q uStar : EuclideanSpace ℝ (Fin 2)} {uHat : Fin N → α → EuclideanSpace ℝ (Fin 2)}
    {σ_sq : Fin N → ℝ} (hblue : IsAssumptionBlue P I₀ I₁ uStar uHat σ_sq)
    (hI₀ : TauCeti.HasLipschitzGrad L I₀ gradI₀) (hg : gradient I₀ q ≠ 0) (i : Fin N)
    (h4 : MemLp (fun ω ↦ uHat i ω - uStar) 4 P) :
    σ_sq i ≤
      (∫ ω, ((I₀ q - I₁ (q + uHat i ω)) ^ 2 +
        2 * (L / 2) * ‖gradient I₀ q‖ * ‖uHat i ω - uStar‖ ^ 3) ∂P) *
        (‖gradient I₀ q‖ ^ 2)⁻¹ := by
  rw [gradient_eq_of_hasLipschitzGrad hI₀ q] at hg ⊢
  exact sigma_sq_le hblue hI₀ hg i h4

end StatisticalModel

/-! ### Non-degenerate 4-point witness -/

section Witnesses

private lemma isProbabilityMeasure_fin4_uniform :
    IsProbabilityMeasure ((1 / 4 : ℝ≥0∞) • ∑ k : Fin 4, Measure.dirac k) := by
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, Fin.sum_univ_four]
  simp only [FunLike.coe_add, Pi.add_apply, measure_univ, one_div]
  rw [show (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma integral_fin4_uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Fin 4 → E) :
    ∫ k, f k ∂((1 / 4 : ℝ≥0∞) • ∑ k : Fin 4, Measure.dirac k) =
      (1 / 4 : ℝ) • (f 0 + f 1 + f 2 + f 3) := by
  have _ : IsProbabilityMeasure ((1 / 4 : ℝ≥0∞) • ∑ k : Fin 4, Measure.dirac k) :=
    isProbabilityMeasure_fin4_uniform
  have htoReal : (1 / 4 : ℝ≥0∞).toReal = (1 / 4 : ℝ) := by simp
  rw [integral_smul_measure, htoReal, Fin.sum_univ_four,
    integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
    integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
    integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
    integral_dirac, integral_dirac, integral_dirac, integral_dirac, add_assoc, add_assoc]

private lemma hasLipschitzGrad_sin_inner (c a : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.HasLipschitzGrad (|a| * ‖v‖ ^ 2)
      (fun p ↦ c + a * Real.sin ⟪v, p⟫)
      (fun p ↦ (a * Real.cos ⟪v, p⟫) • v) := by
  refine ⟨mul_nonneg (abs_nonneg a) (sq_nonneg ‖v‖), fun p ↦ ?_, fun x y ↦ ?_⟩
  · have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪v, x⟫) (innerSL ℝ v) p :=
      (innerSL ℝ v).hasFDerivAt
    have hsin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin ⟪v, x⟫)
        (Real.cos ⟪v, p⟫ • innerSL ℝ v) p :=
      (Real.hasDerivAt_sin ⟪v, p⟫).comp_hasFDerivAt p hlin
    have hmul := (hsin.const_mul a).const_add c
    refine hmul.congr_fderiv ?_
    ext w
    simp [mul_assoc]
  · have hsub : (a * Real.cos ⟪v, x⟫) • v - (a * Real.cos ⟪v, y⟫) • v =
        (a * (Real.cos ⟪v, x⟫ - Real.cos ⟪v, y⟫)) • v := by
      rw [← sub_smul]
      congr 1
      ring
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul]
    have hcos : |Real.cos ⟪v, x⟫ - Real.cos ⟪v, y⟫| ≤ |⟪v, x⟫ - ⟪v, y⟫| := by
      simpa [Real.dist_eq, NNReal.coe_one, one_mul] using
        Real.lipschitzWith_cos.dist_le_mul ⟪v, x⟫ ⟪v, y⟫
    have hcs : |⟪v, x⟫ - ⟪v, y⟫| ≤ ‖v‖ * ‖x - y‖ := by
      rw [← inner_sub_right]
      exact abs_real_inner_le_norm v (x - y)
    calc |a| * |Real.cos ⟪v, x⟫ - Real.cos ⟪v, y⟫| * ‖v‖
        ≤ |a| * (‖v‖ * ‖x - y‖) * ‖v‖ := by
          gcongr
          exact hcos.trans hcs
      _ = |a| * ‖v‖ ^ 2 * ‖x - y‖ := by ring

private lemma isAssumptionBlue_fin4_isotropic
    (I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (uStar : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (hbc : IsSpatialBrightnessConstancy I₀ I₁ uStar) :
    let P : Measure (Fin 4) := (1 / 4 : ℝ≥0∞) • ∑ k : Fin 4, Measure.dirac k
    let δ : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![r, 0], WithLp.toLp 2 ![-r, 0],
        WithLp.toLp 2 ![0, r], WithLp.toLp 2 ![0, -r]]
    let uHat : Fin 1 → Fin 4 → EuclideanSpace ℝ (Fin 2) := fun _ k ↦ uStar + δ k
    let σ_sq : Fin 1 → ℝ := fun _ ↦ r ^ 2 / 2
    IsAssumptionBlue P I₀ I₁ uStar uHat σ_sq := by
  intro P δ uHat σ_sq
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_fin4_uniform
  have hδ_eval :
      (δ 0 0 = r ∧ δ 0 1 = 0) ∧ (δ 1 0 = -r ∧ δ 1 1 = 0) ∧
        (δ 2 0 = 0 ∧ δ 2 1 = r) ∧ (δ 3 0 = 0 ∧ δ 3 1 = -r) :=
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  have hint_u : ∀ i, Integrable (uHat i) P := fun _ ↦ Integrable.of_finite
  have hmean : ∀ i, ∫ k, uHat i k ∂P = uStar := fun i ↦ by
    have hfin : uHat i = fun k ↦ uStar + δ k := rfl
    rw [hfin, integral_fin4_uniform]
    ext a
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    match a with
    | 0 => rw [hδ_eval.1.1, hδ_eval.2.1.1, hδ_eval.2.2.1.1, hδ_eval.2.2.2.1]; ring
    | 1 => rw [hδ_eval.1.2, hδ_eval.2.1.2, hδ_eval.2.2.1.2, hδ_eval.2.2.2.2]; ring
  have hmem2 : ∀ i, MemLp (uHat i) 2 P := fun i ↦ by
    have hm : AEStronglyMeasurable (uHat i) P := (measurable_of_finite _).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hm]
    exact Integrable.of_finite
  refine ⟨hbc, fun i ↦ ⟨hint_u i, hmean i⟩, fun i ↦ ⟨hmem2 i, ?_⟩⟩
  ext a b
  rw [TauCeti.covMatrix_apply, covariance]
  have hXm : AEMeasurable (uHat i) P := (measurable_of_finite _).aemeasurable
  have hcont_coord : ∀ c : Fin 2, Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ z c :=
    fun c ↦ (EuclideanSpace.proj c).continuous
  have hmap_mean : ∀ c : Fin 2, ∫ z, z c ∂(P.map (uHat i)) = uStar c := fun c ↦ by
    rw [integral_map hXm (hcont_coord c).aestronglyMeasurable, integral_fin4_uniform]
    simp only [uHat, PiLp.add_apply, smul_eq_mul]
    match c with
    | 0 => rw [hδ_eval.1.1, hδ_eval.2.1.1, hδ_eval.2.2.1.1, hδ_eval.2.2.2.1]; ring
    | 1 => rw [hδ_eval.1.2, hδ_eval.2.1.2, hδ_eval.2.2.1.2, hδ_eval.2.2.2.2]; ring
  have hcont_prod : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦
      (z a - uStar a) * (z b - uStar b) :=
    ((hcont_coord a).sub continuous_const).mul ((hcont_coord b).sub continuous_const)
  have hmap_cov :
      ∫ z, (z a - ∫ z', z' a ∂(P.map (uHat i))) *
        (z b - ∫ z', z' b ∂(P.map (uHat i))) ∂(P.map (uHat i)) =
      ∫ k, (uHat i k a - uStar a) * (uHat i k b - uStar b) ∂P := by
    simp_rw [hmap_mean]
    exact integral_map hXm hcont_prod.aestronglyMeasurable
  rw [hmap_cov, integral_fin4_uniform]
  simp only [uHat, PiLp.add_apply, add_sub_cancel_left, smul_eq_mul, Matrix.smul_apply,
    Matrix.one_apply, σ_sq]
  match a, b with
  | 0, 0 =>
    rw [hδ_eval.1.1, hδ_eval.2.1.1, hδ_eval.2.2.1.1, hδ_eval.2.2.2.1]; simp; ring
  | 0, 1 =>
    rw [hδ_eval.1.1, hδ_eval.1.2, hδ_eval.2.1.1, hδ_eval.2.1.2,
      hδ_eval.2.2.1.1, hδ_eval.2.2.1.2, hδ_eval.2.2.2.1, hδ_eval.2.2.2.2]; simp
  | 1, 0 =>
    rw [hδ_eval.1.1, hδ_eval.1.2, hδ_eval.2.1.1, hδ_eval.2.1.2,
      hδ_eval.2.2.1.1, hδ_eval.2.2.1.2, hδ_eval.2.2.2.1, hδ_eval.2.2.2.2]; simp
  | 1, 1 =>
    rw [hδ_eval.1.2, hδ_eval.2.1.2, hδ_eval.2.2.1.2, hδ_eval.2.2.2.2]; simp; ring

/-- Concrete non-degenerate 4-point uniform probability witness satisfying every hypothesis of
`IsAssumptionBlue` and `sigma_sq_le` with `I₀(p) = 128 + 50 sin(p₀ + p₁)`, `L = 100`,
`gradient I₀ q = gradI₀ q ≠ 0`, `‖gradI₀ q‖ ^ 2 = 5000`, `σ_sq 0 * ‖gradI₀ q‖ ^ 2 = 25 > 0`, and
the exact divided `eq:upper-bound-pe` bound. -/
theorem exists_assumptionBlue_upper_bound_witness :
    let P : Measure (Fin 4) := (1 / 4 : ℝ≥0∞) • ∑ k : Fin 4, Measure.dirac k
    let I₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ 128 + 50 * Real.sin (p 0 + p 1)
    let gradI₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ (50 * Real.cos (p 0 + p 1)) • WithLp.toLp 2 ![1, 1]
    let uStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 2]
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let I₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun q' ↦ I₀ (q' - uStar)
    let δ : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1 / 10, 0], WithLp.toLp 2 ![-1 / 10, 0],
        WithLp.toLp 2 ![0, 1 / 10], WithLp.toLp 2 ![0, -1 / 10]]
    let uHat : Fin 1 → Fin 4 → EuclideanSpace ℝ (Fin 2) := fun _ k ↦ uStar + δ k
    let σ_sq : Fin 1 → ℝ := fun _ ↦ 1 / 200
    IsProbabilityMeasure P ∧
      IsAssumptionBlue P I₀ I₁ uStar uHat σ_sq ∧
      TauCeti.HasLipschitzGrad 100 I₀ gradI₀ ∧
      MemLp (fun k ↦ uHat 0 k - uStar) 4 P ∧
      gradient I₀ q = gradI₀ q ∧
      gradI₀ q ≠ 0 ∧
      ‖gradI₀ q‖ ^ 2 = 5000 ∧
      σ_sq 0 * ‖gradI₀ q‖ ^ 2 = 25 ∧
      σ_sq 0 ≤
        (∫ k, ((I₀ q - I₁ (q + uHat 0 k)) ^ 2 +
          2 * (100 / 2 : ℝ) * ‖gradI₀ q‖ * ‖uHat 0 k - uStar‖ ^ 3) ∂P) *
          (‖gradI₀ q‖ ^ 2)⁻¹ := by
  intro P I₀ gradI₀ uStar q I₁ δ uHat σ_sq
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_fin4_uniform
  have hbc : IsSpatialBrightnessConstancy I₀ I₁ uStar := fun x ↦ by simp [I₁]
  have hblue : IsAssumptionBlue P I₀ I₁ uStar uHat σ_sq := by
    have hδ : δ = ![WithLp.toLp 2 ![1 / 10, 0], WithLp.toLp 2 ![-(1 / 10 : ℝ), 0],
        WithLp.toLp 2 ![0, 1 / 10], WithLp.toLp 2 ![0, -(1 / 10 : ℝ)]] := by
      ext k a
      match k, a with
      | 0, 0 | 0, 1 | 1, 1 | 2, 0 | 2, 1 | 3, 0 => rfl
      | 1, 0 | 3, 1 => change (-1 : ℝ) / 10 = -(1 / 10); ring
    have hσ : σ_sq = fun _ ↦ (1 / 10 : ℝ) ^ 2 / 2 := by ext _; norm_num [σ_sq]
    have hiso := isAssumptionBlue_fin4_isotropic I₀ I₁ uStar (1 / 10) hbc
    change IsAssumptionBlue P I₀ I₁ uStar (fun _ k ↦ uStar + δ k) σ_sq
    rw [hδ, hσ]
    exact hiso
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hv_sq : ‖v‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [show v 0 = 1 from rfl, show v 1 = 1 from rfl]
    norm_num
  have hinner_v : ∀ p : EuclideanSpace ℝ (Fin 2), ⟪v, p⟫ = p 0 + p 1 := fun p ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
    rw [show v 0 = 1 from rfl, show v 1 = 1 from rfl]
    ring
  have hL : TauCeti.HasLipschitzGrad 100 I₀ gradI₀ := by
    have hsin := hasLipschitzGrad_sin_inner 128 50 v
    have hconst : |(50 : ℝ)| * ‖v‖ ^ 2 = 100 := by rw [hv_sq]; norm_num
    rw [hconst] at hsin
    have hfun : (fun p ↦ (128 : ℝ) + 50 * Real.sin ⟪v, p⟫) = I₀ := by
      ext p; simp only [I₀, hinner_v]
    have hg : (fun p ↦ (50 * Real.cos ⟪v, p⟫) • v) = gradI₀ := by
      ext p a; simp only [gradI₀, v, hinner_v]
    rwa [hfun, hg] at hsin
  have h4 : MemLp (fun k ↦ uHat 0 k - uStar) 4 P := by
    have hm : AEStronglyMeasurable (fun k ↦ uHat 0 k - uStar) P :=
      (measurable_of_finite _).aestronglyMeasurable
    rw [← integrable_norm_rpow_iff hm (by norm_num) (by norm_num)]
    exact Integrable.of_finite
  have hgrad_sq : ‖gradI₀ q‖ ^ 2 = 5000 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hq0 : q 0 = 0 := rfl
    have hq1 : q 1 = 0 := rfl
    simp only [gradI₀, hq0, hq1, add_zero, Real.cos_zero, mul_one, PiLp.smul_apply, smul_eq_mul]
    rw [show (![1, 1] : Fin 2 → ℝ) 0 = 1 from rfl,
      show (![1, 1] : Fin 2 → ℝ) 1 = 1 from rfl]
    norm_num
  have hgrad_ne : gradI₀ q ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at hgrad_sq
    norm_num at hgrad_sq
  have hlhs : σ_sq 0 * ‖gradI₀ q‖ ^ 2 = 25 := by
    rw [hgrad_sq]
    norm_num [σ_sq]
  exact ⟨hP, hblue, hL, h4, gradient_eq_of_hasLipschitzGrad hL q, hgrad_ne, hgrad_sq, hlhs,
    sigma_sq_le hblue hL hgrad_ne 0 h4⟩

end Witnesses

end Papers.arxiv_2512_11695
