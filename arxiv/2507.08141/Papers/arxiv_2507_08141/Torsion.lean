module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosper Rosaire Mama Assandje, Joseph
   Dongho, Thomas Bouetou Bouetou, "Riemannian curvature of gaussian distribution in dual
   coordinate system", arXiv:2507.08141v1, https://arxiv.org/abs/2507.08141. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_08141/README.md.
-/

public import PaperLib.Geometry.AffineDifferentialGeometry.StatisticalConnection
public import Papers.arxiv_2507_08141.Metric

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction

/-!
# Dual Alpha-One Connection, Christoffel Symbols, and Zero Torsion

This module formalizes Section 2.3--2.4 (Equations `(e5)`--`(e6)` and the natural `α = 1`
connection coefficients) and Section 4 (`\label{b50}`, lines 876--982) of `arXiv:2507.08141`,
computing the exact natural and dual `α = 1` Christoffel symbols and constructing Amari's `α = -1`
and `α = 1` statistical connections on `dualDomain` as genuine `CovariantDerivative` bundles via
`TauCeti.Manifold.ContMDiffNondegenerateMetric.conjugateConnection`.

## Main declarations

- `Papers.arxiv_2507_08141.thetaAlphaOneChristoffelFirstKind`,
  `Papers.arxiv_2507_08141.thetaAlphaOneChristoffelFirstKind_symm`: score-expectation `α = 1`
  Christoffel symbols `Γ_{ijk}(θ) = E[∂_i ∂_j l · ∂_k l]` in natural coordinates (`-2 / σ³` at
  `(0, 1, 0), (1, 0, 0)`, `-6 / σ³` at `(1, 1, 1)`, and `0` otherwise).
- `Papers.arxiv_2507_08141.secondPartialDualLogLikelihood`,
  `Papers.arxiv_2507_08141.secondPartialDualLogLikelihood_symm`: second dual coordinate partial
  derivatives `∂_{ξ_α} ∂_{ξ_β} l(x, ξ)` and their symmetry on `dualDomain`.
- `Papers.arxiv_2507_08141.dualAlphaOneChristoffelFirstKind`,
  `Papers.arxiv_2507_08141.dualAlphaOneChristoffel`,
  `Papers.arxiv_2507_08141.dualAlphaOneTorsionFirstKind`,
  `Papers.arxiv_2507_08141.dualAlphaOneTorsion`: exact covariant and contravariant `α = 1`
  Christoffel symbols in dual coordinates `ξ = (μ, μ² + σ²)` and their identically zero torsion.
- `Papers.arxiv_2507_08141.paperTensorialChristoffelSum`,
  `Papers.arxiv_2507_08141.paperTensorialChristoffelSum_symm_first_two`,
  `Papers.arxiv_2507_08141.paperTensorialChristoffelSum_asymm_last_two`: the incomplete
  tensorial contraction `∑ B̄^i_α B̄^j_β B̄^k_γ Γ_{ijk}(θ)` evaluated in `Manuscript.tex` lines
  895--982, symmetric in `(α, β)` (torsion-free) but asymmetric in `(β, γ)` (non-metric).
- `Papers.arxiv_2507_08141.dualMixtureConnection`,
  `Papers.arxiv_2507_08141.dualAlphaOneConnection`,
  `Papers.arxiv_2507_08141.isStatisticalConnection_dualAlphaOneConnection`,
  `Papers.arxiv_2507_08141.dualAlphaOneConnection_torsion_eq_zero`,
  `Papers.arxiv_2507_08141.not_literal_theorem4_dualTorsion_nonzero`: genuine
  `CovariantDerivative` realizations on `dualDomain`, exact cubic-form and coordinate-component
  agreement, vanishing bundle torsion, and disproof of the nonzero-torsion claim in Theorem 4.

## Source correspondence

- `Manuscript.tex`, Eqs. (6)--(7) (lines 603--621), natural `α = 1` Christoffel symbols (lines
  676--699), and Section 4 Theorem 4 (lines 876--982) of `arXiv:2507.08141v1`.
-/

public section

noncomputable section

open Bundle FiberBundle MeasureTheory ProbabilityTheory Set TauCeti.Manifold TopologicalSpace
  VectorField
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal Real Topology

namespace Papers.arxiv_2507_08141

/-! ### Natural `α = 1` connection Christoffel symbols -/

/-- Coordinate projection `y ↦ y i` on `EuclideanSpace ℝ (Fin 2)`. -/
private def dualProj (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private theorem dualProj_apply (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
    dualProj i y = y i := by
  rfl

/-- Expectations of `(c₀ + c₁ (x - μ) + c₂ (x - μ)²) * ∂_{θ_0} l(x, θ)` under `gaussianMeasure μ σ`:
equals `c₁` for `0 < σ`. -/
private theorem integral_centeredQuad_mul_partialTheta_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (c₀ c₁ c₂ : ℝ) :
    ∫ x, (c₀ + c₁ * (x - μ) + c₂ * (x - μ) ^ 2) *
        partialThetaLogLikelihood 0 (vec2 μ σ) x ∂(gaussianMeasure μ σ) = c₁ := by
  have hne : σ ≠ 0 := hσ.ne'
  have h1 := integrable_sub_pow_gaussianMeasure μ σ 1
  have h2 := integrable_sub_pow_gaussianMeasure μ σ 2
  have h3 := integrable_sub_pow_gaussianMeasure μ σ 3
  have heq : ∫ x, (c₀ + c₁ * (x - μ) + c₂ * (x - μ) ^ 2) *
        partialThetaLogLikelihood 0 (vec2 μ σ) x ∂(gaussianMeasure μ σ) =
      ∫ x, (((x - μ) ^ 1 * (c₀ / σ ^ 2) + (x - μ) ^ 2 * (c₁ / σ ^ 2)) +
        (x - μ) ^ 3 * (c₂ / σ ^ 2)) ∂(gaussianMeasure μ σ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [partialThetaLogLikelihood_zero μ hσ x]
    ring
  rw [heq,
    integral_add (f := fun x : ℝ ↦ (x - μ) ^ 1 * (c₀ / σ ^ 2) + (x - μ) ^ 2 * (c₁ / σ ^ 2))
      (g := fun x : ℝ ↦ (x - μ) ^ 3 * (c₂ / σ ^ 2))
      ((h1.mul_const _).add (h2.mul_const _)) (h3.mul_const _),
    integral_add (f := fun x : ℝ ↦ (x - μ) ^ 1 * (c₀ / σ ^ 2))
      (g := fun x : ℝ ↦ (x - μ) ^ 2 * (c₁ / σ ^ 2))
      (h1.mul_const _) (h2.mul_const _),
    integral_mul_const, integral_mul_const, integral_mul_const]
  simp only [pow_one, integral_sub_gaussianMeasure, integral_sub_sq_gaussianMeasure,
    integral_sub_cube_gaussianMeasure, zero_mul, zero_add, add_zero]
  field_simp [hne]

/-- Expectation of a centered degree-`≤ 4` polynomial under `gaussianMeasure μ σ`. -/
private theorem integral_deg4_gaussianMeasure (μ σ d₀ d₁ d₂ d₃ d₄ : ℝ) :
    ∫ x, (d₀ + (x - μ) * d₁ + (x - μ) ^ 2 * d₂ + (x - μ) ^ 3 * d₃ + (x - μ) ^ 4 * d₄)
        ∂(gaussianMeasure μ σ) =
      d₀ + σ ^ 2 * d₂ + 3 * σ ^ 4 * d₄ := by
  have h1 := integrable_sub_pow_gaussianMeasure μ σ 1
  have h2 := integrable_sub_pow_gaussianMeasure μ σ 2
  have h3 := integrable_sub_pow_gaussianMeasure μ σ 3
  have h4 := integrable_sub_pow_gaussianMeasure μ σ 4
  let g0 : ℝ → ℝ := fun _ ↦ d₀
  let g1 : ℝ → ℝ := fun x ↦ (x - μ) ^ 1 * d₁
  let g2 : ℝ → ℝ := fun x ↦ (x - μ) ^ 2 * d₂
  let g3 : ℝ → ℝ := fun x ↦ (x - μ) ^ 3 * d₃
  let g4 : ℝ → ℝ := fun x ↦ (x - μ) ^ 4 * d₄
  have heq : ∫ x, (d₀ + (x - μ) * d₁ + (x - μ) ^ 2 * d₂ + (x - μ) ^ 3 * d₃ + (x - μ) ^ 4 * d₄)
        ∂(gaussianMeasure μ σ) =
      ∫ x, (((g0 x + g1 x) + (g2 x + g3 x)) + g4 x) ∂(gaussianMeasure μ σ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [g0, g1, g2, g3, g4]
    ring
  have hi0 : Integrable g0 (gaussianMeasure μ σ) := integrable_const _
  have hi1 : Integrable g1 (gaussianMeasure μ σ) := h1.mul_const _
  have hi2 : Integrable g2 (gaussianMeasure μ σ) := h2.mul_const _
  have hi3 : Integrable g3 (gaussianMeasure μ σ) := h3.mul_const _
  have hi4 : Integrable g4 (gaussianMeasure μ σ) := h4.mul_const _
  rw [heq,
    integral_add (f := fun x ↦ (g0 x + g1 x) + (g2 x + g3 x)) (g := g4)
      ((hi0.add hi1).add (hi2.add hi3)) hi4,
    integral_add (f := fun x ↦ g0 x + g1 x) (g := fun x ↦ g2 x + g3 x)
      (hi0.add hi1) (hi2.add hi3),
    integral_add (f := g0) (g := g1) hi0 hi1,
    integral_add (f := g2) (g := g3) hi2 hi3]
  dsimp only [g0, g1, g2, g3, g4]
  rw [integral_const, integral_mul_const, integral_mul_const, integral_mul_const,
    integral_mul_const]
  simp only [probReal_univ, one_smul, pow_one, integral_sub_gaussianMeasure,
    integral_sub_sq_gaussianMeasure, integral_sub_cube_gaussianMeasure,
    integral_sub_pow_four_gaussianMeasure]
  ring

/-- Expectations of `(c₀ + c₁ (x - μ) + c₂ (x - μ)²) * ∂_{θ_1} l(x, θ)` under `gaussianMeasure μ σ`:
equals `2 σ c₂` for `0 < σ`. -/
private theorem integral_centeredQuad_mul_partialTheta_one (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (c₀ c₁ c₂ : ℝ) :
    ∫ x, (c₀ + c₁ * (x - μ) + c₂ * (x - μ) ^ 2) *
        partialThetaLogLikelihood 1 (vec2 μ σ) x ∂(gaussianMeasure μ σ) = 2 * σ * c₂ := by
  have hne : σ ≠ 0 := hσ.ne'
  have heq : ∫ x, (c₀ + c₁ * (x - μ) + c₂ * (x - μ) ^ 2) *
        partialThetaLogLikelihood 1 (vec2 μ σ) x ∂(gaussianMeasure μ σ) =
      ∫ x, (-(c₀ / σ) + (x - μ) * (-(c₁ / σ)) + (x - μ) ^ 2 * (c₀ / σ ^ 3 - c₂ / σ) +
        (x - μ) ^ 3 * (c₁ / σ ^ 3) + (x - μ) ^ 4 * (c₂ / σ ^ 3)) ∂(gaussianMeasure μ σ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [partialThetaLogLikelihood_one μ hσ x]
    ring
  rw [heq, integral_deg4_gaussianMeasure]
  field_simp [hne]
  ring

/-- Natural `α = 1` Christoffel symbol of the first kind
`Γ^{(1)}_{ijk}(θ) = E[∂_{θ_i} ∂_{θ_j} l · ∂_{θ_k} l]` on `thetaDomain`. -/
def thetaAlphaOneChristoffelFirstKind (θ : thetaDomain) (i j k : Fin 2) : ℝ :=
  ∫ x, secondPartialThetaLogLikelihood i j θ.1 x * partialThetaLogLikelihood k θ.1 x
    ∂(gaussianMeasure (θ.1 0) (θ.1 1))

/-- Definitional unfolding of `thetaAlphaOneChristoffelFirstKind`. -/
theorem thetaAlphaOneChristoffelFirstKind_def (θ : thetaDomain) (i j k : Fin 2) :
    thetaAlphaOneChristoffelFirstKind θ i j k =
      ∫ x, secondPartialThetaLogLikelihood i j θ.1 x * partialThetaLogLikelihood k θ.1 x
        ∂(gaussianMeasure (θ.1 0) (θ.1 1)) := by
  rfl

private theorem thetaAlphaOneChristoffel_eq_quad (θ : thetaDomain) (i j k : Fin 2)
    (c₀ c₁ c₂ : ℝ)
    (hsec : ∀ x : ℝ,
      secondPartialThetaLogLikelihood i j (vec2 (θ.1 0) (θ.1 1)) x =
        c₀ + c₁ * (x - θ.1 0) + c₂ * (x - θ.1 0) ^ 2) :
    thetaAlphaOneChristoffelFirstKind θ i j k =
      ∫ x, (c₀ + c₁ * (x - θ.1 0) + c₂ * (x - θ.1 0) ^ 2) *
        partialThetaLogLikelihood k (vec2 (θ.1 0) (θ.1 1)) x
        ∂(gaussianMeasure (θ.1 0) (θ.1 1)) := by
  conv_lhs => rw [thetaAlphaOneChristoffelFirstKind_def, ← vec2_eta θ.1]
  simp only [vec2_zero, vec2_one]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [hsec x]

/-- Natural `α = 1` Christoffel component `Γ^{(1)}_{000}(θ) = 0`. -/
@[simp]
theorem thetaAlphaOneChristoffelFirstKind_zero_zero_zero (θ : thetaDomain) :
    thetaAlphaOneChristoffelFirstKind θ 0 0 0 = 0 := by
  have hσ : 0 < θ.1 1 := mem_thetaDomain.mp θ.2
  rw [thetaAlphaOneChristoffel_eq_quad θ 0 0 0 (-1 / (θ.1 1) ^ 2) 0 0
    (fun x ↦ by rw [secondPartialThetaLogLikelihood_zero_zero (θ.1 0) hσ x]; ring),
    integral_centeredQuad_mul_partialTheta_zero (θ.1 0) hσ]

/-- Natural `α = 1` Christoffel component `Γ^{(1)}_{001}(θ) = 0`. -/
@[simp]
theorem thetaAlphaOneChristoffelFirstKind_zero_zero_one (θ : thetaDomain) :
    thetaAlphaOneChristoffelFirstKind θ 0 0 1 = 0 := by
  have hσ : 0 < θ.1 1 := mem_thetaDomain.mp θ.2
  rw [thetaAlphaOneChristoffel_eq_quad θ 0 0 1 (-1 / (θ.1 1) ^ 2) 0 0
    (fun x ↦ by rw [secondPartialThetaLogLikelihood_zero_zero (θ.1 0) hσ x]; ring),
    integral_centeredQuad_mul_partialTheta_one (θ.1 0) hσ]
  ring

/-- Natural `α = 1` Christoffel component `Γ^{(1)}_{010}(θ) = -2 / σ³`. -/
@[simp]
theorem thetaAlphaOneChristoffelFirstKind_zero_one_zero (θ : thetaDomain) :
    thetaAlphaOneChristoffelFirstKind θ 0 1 0 = -2 / (θ.1 1) ^ 3 := by
  have hσ : 0 < θ.1 1 := mem_thetaDomain.mp θ.2
  rw [thetaAlphaOneChristoffel_eq_quad θ 0 1 0 0 (-2 / (θ.1 1) ^ 3) 0
    (fun x ↦ by rw [secondPartialThetaLogLikelihood_zero_one (θ.1 0) hσ x]; ring),
    integral_centeredQuad_mul_partialTheta_zero (θ.1 0) hσ]

/-- Natural `α = 1` Christoffel component `Γ^{(1)}_{100}(θ) = -2 / σ³`. -/
@[simp]
theorem thetaAlphaOneChristoffelFirstKind_one_zero_zero (θ : thetaDomain) :
    thetaAlphaOneChristoffelFirstKind θ 1 0 0 = -2 / (θ.1 1) ^ 3 := by
  have hσ : 0 < θ.1 1 := mem_thetaDomain.mp θ.2
  rw [thetaAlphaOneChristoffel_eq_quad θ 1 0 0 0 (-2 / (θ.1 1) ^ 3) 0
    (fun x ↦ by rw [secondPartialThetaLogLikelihood_one_zero (θ.1 0) hσ x]; ring),
    integral_centeredQuad_mul_partialTheta_zero (θ.1 0) hσ]

/-- Natural `α = 1` Christoffel component `Γ^{(1)}_{011}(θ) = 0`. -/
@[simp]
theorem thetaAlphaOneChristoffelFirstKind_zero_one_one (θ : thetaDomain) :
    thetaAlphaOneChristoffelFirstKind θ 0 1 1 = 0 := by
  have hσ : 0 < θ.1 1 := mem_thetaDomain.mp θ.2
  rw [thetaAlphaOneChristoffel_eq_quad θ 0 1 1 0 (-2 / (θ.1 1) ^ 3) 0
    (fun x ↦ by rw [secondPartialThetaLogLikelihood_zero_one (θ.1 0) hσ x]; ring),
    integral_centeredQuad_mul_partialTheta_one (θ.1 0) hσ]
  ring

/-- Natural `α = 1` Christoffel component `Γ^{(1)}_{101}(θ) = 0`. -/
@[simp]
theorem thetaAlphaOneChristoffelFirstKind_one_zero_one (θ : thetaDomain) :
    thetaAlphaOneChristoffelFirstKind θ 1 0 1 = 0 := by
  have hσ : 0 < θ.1 1 := mem_thetaDomain.mp θ.2
  rw [thetaAlphaOneChristoffel_eq_quad θ 1 0 1 0 (-2 / (θ.1 1) ^ 3) 0
    (fun x ↦ by rw [secondPartialThetaLogLikelihood_one_zero (θ.1 0) hσ x]; ring),
    integral_centeredQuad_mul_partialTheta_one (θ.1 0) hσ]
  ring

/-- Natural `α = 1` Christoffel component `Γ^{(1)}_{110}(θ) = 0`. -/
@[simp]
theorem thetaAlphaOneChristoffelFirstKind_one_one_zero (θ : thetaDomain) :
    thetaAlphaOneChristoffelFirstKind θ 1 1 0 = 0 := by
  have hσ : 0 < θ.1 1 := mem_thetaDomain.mp θ.2
  rw [thetaAlphaOneChristoffel_eq_quad θ 1 1 0 (1 / (θ.1 1) ^ 2) 0 (-3 / (θ.1 1) ^ 4)
    (fun x ↦ by rw [secondPartialThetaLogLikelihood_one_one (θ.1 0) hσ x]; ring),
    integral_centeredQuad_mul_partialTheta_zero (θ.1 0) hσ]

/-- Natural `α = 1` Christoffel component `Γ^{(1)}_{111}(θ) = -6 / σ³`. -/
@[simp]
theorem thetaAlphaOneChristoffelFirstKind_one_one_one (θ : thetaDomain) :
    thetaAlphaOneChristoffelFirstKind θ 1 1 1 = -6 / (θ.1 1) ^ 3 := by
  have hσ : 0 < θ.1 1 := mem_thetaDomain.mp θ.2
  have hne : θ.1 1 ≠ 0 := hσ.ne'
  rw [thetaAlphaOneChristoffel_eq_quad θ 1 1 1 (1 / (θ.1 1) ^ 2) 0 (-3 / (θ.1 1) ^ 4)
    (fun x ↦ by rw [secondPartialThetaLogLikelihood_one_one (θ.1 0) hσ x]; ring),
    integral_centeredQuad_mul_partialTheta_one (θ.1 0) hσ]
  field_simp [hne]
  ring

/-- Symmetry `Γ^{(1)}_{ijk}(θ) = Γ^{(1)}_{jik}(θ)` of the natural `α = 1` Christoffel symbols in
their first two indices. -/
theorem thetaAlphaOneChristoffelFirstKind_symm (θ : thetaDomain) (i j k : Fin 2) :
    thetaAlphaOneChristoffelFirstKind θ i j k = thetaAlphaOneChristoffelFirstKind θ j i k := by
  fin_cases i
  · fin_cases j
    · rfl
    · fin_cases k
      · simp
      · simp
  · fin_cases j
    · fin_cases k
      · simp
      · simp
    · rfl

/-! ### Second partial derivatives of the dual log-likelihood and their symmetry -/

/-- Second dual coordinate partial derivative `∂_{ξ_α} ∂_{ξ_β} l(x, ξ)` of `dualLogLikelihood`. -/
def secondPartialDualLogLikelihood (α β : Fin 2) (ξ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) : ℝ :=
  fderiv ℝ (fun η ↦ partialDualLogLikelihood β η x) ξ (EuclideanSpace.single α (1 : ℝ))

/-- Definitional unfolding of `secondPartialDualLogLikelihood`. -/
theorem secondPartialDualLogLikelihood_def (α β : Fin 2) (ξ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    secondPartialDualLogLikelihood α β ξ x =
      fderiv ℝ (fun η ↦ partialDualLogLikelihood β η x) ξ (EuclideanSpace.single α (1 : ℝ)) := by
  rfl

/-- Variance function `v(η) = η₁ - η₀²` on `EuclideanSpace ℝ (Fin 2)`. -/
private def dualVarFun (η : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  η 1 - (η 0) ^ 2

private theorem dualVarFun_thetaToDual (μ σ : ℝ) :
    dualVarFun (thetaToDual (vec2 μ σ)) = σ ^ 2 := by
  simp only [dualVarFun, thetaToDual_zero, thetaToDual_one, vec2_zero, vec2_one]
  ring

private theorem hasFDerivAt_dualVarFun (μ σ : ℝ) :
    HasFDerivAt dualVarFun
      ((-2 * μ) • dualProj 0 + dualProj 1) (thetaToDual (vec2 μ σ)) := by
  let ξ := thetaToDual (vec2 μ σ)
  have h0 : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin 2) ↦ η 0) (dualProj 0) ξ :=
    (dualProj 0).hasFDerivAt
  have h1 : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin 2) ↦ η 1) (dualProj 1) ξ :=
    (dualProj 1).hasFDerivAt
  have hsq : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin 2) ↦ (η 0) ^ 2)
      ((2 * μ) • dualProj 0) ξ := by
    have hd0 : HasDerivAt (fun m : ℝ ↦ m ^ 2) (2 * μ ^ (2 - 1)) (ξ 0) := by
      have hξ0 : ξ 0 = μ := by simp [ξ]
      rw [hξ0]
      exact hasDerivAt_pow 2 μ
    refine (hd0.comp_hasFDerivAt ξ h0).congr_fderiv ?_
    ext u
    simp only [smul_apply, dualProj_apply, smul_eq_mul]
    ring
  refine (h1.sub hsq).congr_fderiv ?_
  ext u
  simp only [add_apply, sub_apply, smul_apply, dualProj_apply, smul_eq_mul]
  ring

private theorem hasFDerivAt_dualVarFun_inv (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasFDerivAt (fun η ↦ (dualVarFun η)⁻¹)
      ((2 * μ / σ ^ 4) • dualProj 0 + (-1 / σ ^ 4) • dualProj 1)
      (thetaToDual (vec2 μ σ)) := by
  let ξ := thetaToDual (vec2 μ σ)
  have hne : σ ≠ 0 := hσ.ne'
  have hd_inv : HasDerivAt Inv.inv (-((σ ^ 2) ^ 2)⁻¹) (dualVarFun ξ) := by
    rw [dualVarFun_thetaToDual]
    exact hasDerivAt_inv (pow_ne_zero 2 hne)
  refine (hd_inv.comp_hasFDerivAt ξ (hasFDerivAt_dualVarFun μ σ)).congr_fderiv ?_
  ext u
  simp only [add_apply, smul_apply, dualProj_apply, smul_eq_mul]
  field_simp [hne]
  ring

private theorem hasFDerivAt_dualVarFun_sq_inv (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasFDerivAt (fun η ↦ ((dualVarFun η) ^ 2)⁻¹)
      ((4 * μ / σ ^ 6) • dualProj 0 + (-2 / σ ^ 6) • dualProj 1)
      (thetaToDual (vec2 μ σ)) := by
  let ξ := thetaToDual (vec2 μ σ)
  have hne : σ ≠ 0 := hσ.ne'
  have hd_sq_inv : HasDerivAt (fun s : ℝ ↦ (s ^ 2)⁻¹)
      (-(2 * (σ ^ 2) ^ (2 - 1)) / ((σ ^ 2) ^ 2) ^ 2) (dualVarFun ξ) := by
    rw [dualVarFun_thetaToDual]
    exact (hasDerivAt_pow 2 (σ ^ 2)).inv (pow_ne_zero 2 (pow_ne_zero 2 hne))
  refine (hd_sq_inv.comp_hasFDerivAt ξ (hasFDerivAt_dualVarFun μ σ)).congr_fderiv ?_
  ext u
  simp only [add_apply, smul_apply, dualProj_apply, smul_eq_mul]
  field_simp [hne]
  ring

/-- Fréchet derivative of `η ↦ partialDualLogLikelihood 0 η x` at `thetaToDual (vec2 μ σ)`. -/
theorem hasFDerivAt_partialDualLogLikelihood_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    HasFDerivAt (fun η ↦ partialDualLogLikelihood 0 η x)
      ((2 * μ ^ 2 / σ ^ 4 + 4 * μ * (x - μ) / σ ^ 4 -
          (σ ^ 2 + 4 * μ ^ 2) * (x - μ) ^ 2 / σ ^ 6) •
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (-(x - μ) / σ ^ 4 - μ / σ ^ 4 + 2 * μ * (x - μ) ^ 2 / σ ^ 6) •
          (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
      (thetaToDual (vec2 μ σ)) := by
  let ξ := thetaToDual (vec2 μ σ)
  have hξ_mem : ξ ∈ dualDomain := thetaToDual_mem_dualDomain (by simp [hσ])
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun η ↦
    x * (dualVarFun η)⁻¹ - (η 0 * (x - η 0) ^ 2) * ((dualVarFun η) ^ 2)⁻¹
  have hev : (fun η : EuclideanSpace ℝ (Fin 2) ↦ partialDualLogLikelihood 0 η x) =ᶠ[𝓝 ξ] g := by
    filter_upwards [dualDomain.isOpen.mem_nhds hξ_mem] with η hη
    have hθ_mem : dualToTheta η ∈ thetaDomain := dualToTheta_mem_thetaDomain hη
    have hη_eq : thetaToDual (vec2 (dualToTheta η 0) (dualToTheta η 1)) = η := by
      rw [vec2_eta]
      exact thetaToDual_dualToTheta hη
    have h1 := partialDualLogLikelihood_zero (dualToTheta η 0) (mem_thetaDomain.mp hθ_mem) x
    rw [hη_eq, dualToTheta_zero, dualToTheta_one] at h1
    have hsq : (Real.sqrt (η 1 - (η 0) ^ 2)) ^ 2 = dualVarFun η :=
      Real.sq_sqrt (sub_nonneg.mpr (mem_dualDomain.mp hη).le)
    have hpow4 : (Real.sqrt (η 1 - (η 0) ^ 2)) ^ 4 = (dualVarFun η) ^ 2 := by
      calc
        (Real.sqrt (η 1 - (η 0) ^ 2)) ^ 4 = ((Real.sqrt (η 1 - (η 0) ^ 2)) ^ 2) ^ 2 := by ring
        _ = (dualVarFun η) ^ 2 := by rw [hsq]
    dsimp only [g]
    rw [h1, hsq, hpow4]
    have hv_ne : dualVarFun η ≠ 0 := (sub_pos.mpr (mem_dualDomain.mp hη)).ne'
    field_simp [hv_ne]
    ring
  have h0 : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin 2) ↦ η 0) (dualProj 0) ξ :=
    (dualProj 0).hasFDerivAt
  have hcub : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin 2) ↦ η 0 * (x - η 0) ^ 2)
      (((x - μ) ^ 2 - 2 * μ * (x - μ)) • dualProj 0) ξ := by
    have hd_m : HasDerivAt (fun m : ℝ ↦ m * (x - m) ^ 2)
        (1 * (x - μ) ^ 2 + μ * ((2 * (x - μ) ^ (2 - 1)) * (0 - 1))) (ξ 0) := by
      have hξ0 : ξ 0 = μ := by simp [ξ]
      rw [hξ0]
      exact (hasDerivAt_id μ).mul
        ((hasDerivAt_pow 2 (x - μ)).comp μ ((hasDerivAt_const μ x).sub (hasDerivAt_id μ)))
    refine (hd_m.comp_hasFDerivAt ξ h0).congr_fderiv ?_
    ext u
    simp only [smul_apply, dualProj_apply, smul_eq_mul]
    ring
  have hterm1 := (hasFDerivAt_dualVarFun_inv μ hσ).const_mul x
  have hterm2 := hcub.mul (hasFDerivAt_dualVarFun_sq_inv μ hσ)
  refine ((hterm1.sub hterm2).congr_of_eventuallyEq hev).congr_fderiv ?_
  ext u
  have hξ0 : ξ 0 = μ := by simp [ξ]
  have hv_eq : dualVarFun ξ = σ ^ 2 := dualVarFun_thetaToDual μ σ
  simp only [add_apply, sub_apply, smul_apply, dualProj_apply, EuclideanSpace.coe_proj,
    smul_eq_mul, hξ0, hv_eq]
  have hne : σ ≠ 0 := hσ.ne'
  field_simp [hne]
  ring

/-- Fréchet derivative of `η ↦ partialDualLogLikelihood 1 η x` at `thetaToDual (vec2 μ σ)`. -/
theorem hasFDerivAt_partialDualLogLikelihood_one (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    HasFDerivAt (fun η ↦ partialDualLogLikelihood 1 η x)
      ((-(x - μ) / σ ^ 4 - μ / σ ^ 4 + 2 * μ * (x - μ) ^ 2 / σ ^ 6) •
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (1 / (2 * σ ^ 4) - (x - μ) ^ 2 / σ ^ 6) •
          (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
      (thetaToDual (vec2 μ σ)) := by
  let ξ := thetaToDual (vec2 μ σ)
  have hξ_mem : ξ ∈ dualDomain := thetaToDual_mem_dualDomain (by simp [hσ])
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun η ↦
    ((1 / 2 : ℝ) * (x - η 0) ^ 2) * ((dualVarFun η) ^ 2)⁻¹ - (1 / 2 : ℝ) * (dualVarFun η)⁻¹
  have hev : (fun η : EuclideanSpace ℝ (Fin 2) ↦ partialDualLogLikelihood 1 η x) =ᶠ[𝓝 ξ] g := by
    filter_upwards [dualDomain.isOpen.mem_nhds hξ_mem] with η hη
    have hθ_mem : dualToTheta η ∈ thetaDomain := dualToTheta_mem_thetaDomain hη
    have hη_eq : thetaToDual (vec2 (dualToTheta η 0) (dualToTheta η 1)) = η := by
      rw [vec2_eta]
      exact thetaToDual_dualToTheta hη
    have h1 := partialDualLogLikelihood_one (dualToTheta η 0) (mem_thetaDomain.mp hθ_mem) x
    rw [hη_eq, dualToTheta_zero, dualToTheta_one] at h1
    have hsq : (Real.sqrt (η 1 - (η 0) ^ 2)) ^ 2 = dualVarFun η :=
      Real.sq_sqrt (sub_nonneg.mpr (mem_dualDomain.mp hη).le)
    have hpow4 : (Real.sqrt (η 1 - (η 0) ^ 2)) ^ 4 = (dualVarFun η) ^ 2 := by
      calc
        (Real.sqrt (η 1 - (η 0) ^ 2)) ^ 4 = ((Real.sqrt (η 1 - (η 0) ^ 2)) ^ 2) ^ 2 := by ring
        _ = (dualVarFun η) ^ 2 := by rw [hsq]
    dsimp only [g]
    rw [h1, hsq, hpow4]
    ring
  have h0 : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin 2) ↦ η 0) (dualProj 0) ξ :=
    (dualProj 0).hasFDerivAt
  have hsq_x : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (x - η 0) ^ 2)
      ((-(x - μ)) • dualProj 0) ξ := by
    have hd_m : HasDerivAt (fun m : ℝ ↦ (1 / 2 : ℝ) * (x - m) ^ 2)
        ((1 / 2 : ℝ) * ((2 * (x - μ) ^ (2 - 1)) * (0 - 1))) (ξ 0) := by
      have hξ0 : ξ 0 = μ := by simp [ξ]
      rw [hξ0]
      exact ((hasDerivAt_pow 2 (x - μ)).comp μ
        ((hasDerivAt_const μ x).sub (hasDerivAt_id μ))).const_mul (1 / 2 : ℝ)
    refine (hd_m.comp_hasFDerivAt ξ h0).congr_fderiv ?_
    ext u
    simp only [smul_apply, dualProj_apply, smul_eq_mul]
    ring
  have hterm1 := hsq_x.mul (hasFDerivAt_dualVarFun_sq_inv μ hσ)
  have hterm2 := (hasFDerivAt_dualVarFun_inv μ hσ).const_mul (1 / 2 : ℝ)
  refine ((hterm1.sub hterm2).congr_of_eventuallyEq hev).congr_fderiv ?_
  ext u
  have hξ0 : ξ 0 = μ := by simp [ξ]
  have hv_eq : dualVarFun ξ = σ ^ 2 := dualVarFun_thetaToDual μ σ
  simp only [add_apply, sub_apply, smul_apply, dualProj_apply, EuclideanSpace.coe_proj,
    smul_eq_mul, hξ0, hv_eq]
  have hne : σ ≠ 0 := hσ.ne'
  field_simp [hne]
  ring

/-- Second dual partial derivative `∂²_{ξ₁,ξ₁} l(x, ξ)`. -/
@[simp]
theorem secondPartialDualLogLikelihood_zero_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    secondPartialDualLogLikelihood 0 0 (thetaToDual (vec2 μ σ)) x =
      2 * μ ^ 2 / σ ^ 4 + 4 * μ * (x - μ) / σ ^ 4 -
        (σ ^ 2 + 4 * μ ^ 2) * (x - μ) ^ 2 / σ ^ 6 := by
  rw [secondPartialDualLogLikelihood_def,
    (hasFDerivAt_partialDualLogLikelihood_zero μ hσ x).fderiv]
  simp [EuclideanSpace.single]

/-- Mixed second dual partial derivative `∂_{ξ₂} ∂_{ξ₁} l(x, ξ)`. -/
@[simp]
theorem secondPartialDualLogLikelihood_one_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    secondPartialDualLogLikelihood 1 0 (thetaToDual (vec2 μ σ)) x =
      -(x - μ) / σ ^ 4 - μ / σ ^ 4 + 2 * μ * (x - μ) ^ 2 / σ ^ 6 := by
  rw [secondPartialDualLogLikelihood_def,
    (hasFDerivAt_partialDualLogLikelihood_zero μ hσ x).fderiv]
  simp [EuclideanSpace.single]

/-- Mixed second dual partial derivative `∂_{ξ₁} ∂_{ξ₂} l(x, ξ)`. -/
@[simp]
theorem secondPartialDualLogLikelihood_zero_one (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    secondPartialDualLogLikelihood 0 1 (thetaToDual (vec2 μ σ)) x =
      -(x - μ) / σ ^ 4 - μ / σ ^ 4 + 2 * μ * (x - μ) ^ 2 / σ ^ 6 := by
  rw [secondPartialDualLogLikelihood_def,
    (hasFDerivAt_partialDualLogLikelihood_one μ hσ x).fderiv]
  simp [EuclideanSpace.single]

/-- Second dual partial derivative `∂²_{ξ₂,ξ₂} l(x, ξ)`. -/
@[simp]
theorem secondPartialDualLogLikelihood_one_one (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    secondPartialDualLogLikelihood 1 1 (thetaToDual (vec2 μ σ)) x =
      1 / (2 * σ ^ 4) - (x - μ) ^ 2 / σ ^ 6 := by
  rw [secondPartialDualLogLikelihood_def,
    (hasFDerivAt_partialDualLogLikelihood_one μ hσ x).fderiv]
  simp [EuclideanSpace.single]

/-- Symmetry of mixed second partial derivatives `∂_{ξ_α} ∂_{ξ_β} l(x, ξ) = ∂_{ξ_β} ∂_{ξ_α} l(x, ξ)`
for every `ξ ∈ dualDomain` and sample `x ∈ ℝ`. -/
theorem secondPartialDualLogLikelihood_symm (ξ : dualDomain) (α β : Fin 2) (x : ℝ) :
    secondPartialDualLogLikelihood α β ξ.1 x = secondPartialDualLogLikelihood β α ξ.1 x := by
  set θ := dualCoordDiffeomorph.symm ξ
  have hσ : 0 < θ.1 1 := mem_thetaDomain.mp θ.2
  have hξ : ξ.1 = thetaToDual (vec2 (θ.1 0) (θ.1 1)) := by
    rw [vec2_eta, ← dualCoordDiffeomorph_coe, dualCoordDiffeomorph.apply_symm_apply]
  rw [hξ]
  fin_cases α
  · fin_cases β
    · rfl
    · rw [Fin.zero_eta, Fin.mk_one, secondPartialDualLogLikelihood_zero_one (θ.1 0) hσ x,
        secondPartialDualLogLikelihood_one_zero (θ.1 0) hσ x]
  · fin_cases β
    · rw [Fin.mk_one, Fin.zero_eta, secondPartialDualLogLikelihood_one_zero (θ.1 0) hσ x,
        secondPartialDualLogLikelihood_zero_one (θ.1 0) hσ x]
    · rfl

/-! ### Exact dual `α = 1` Christoffel symbols and score-expectation zero torsion -/

/-- Expectation of `(c₀ + c₁ (x - μ) + c₂ (x - μ)²) * ∂_{ξ_0} l` under `gaussianMeasure μ σ`:
equals `c₁ - 2 μ c₂` for `0 < σ`. -/
private theorem integral_centeredQuad_mul_partialDual_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (c₀ c₁ c₂ : ℝ) :
    ∫ x, (c₀ + c₁ * (x - μ) + c₂ * (x - μ) ^ 2) *
        partialDualLogLikelihood 0 (thetaToDual (vec2 μ σ)) x ∂(gaussianMeasure μ σ) =
      c₁ - 2 * μ * c₂ := by
  have hne : σ ≠ 0 := hσ.ne'
  have heq : ∫ x, (c₀ + c₁ * (x - μ) + c₂ * (x - μ) ^ 2) *
        partialDualLogLikelihood 0 (thetaToDual (vec2 μ σ)) x ∂(gaussianMeasure μ σ) =
      ∫ x, (c₀ * μ / σ ^ 2 + (x - μ) * (c₀ / σ ^ 2 + c₁ * μ / σ ^ 2) +
        (x - μ) ^ 2 * (c₁ / σ ^ 2 + c₂ * μ / σ ^ 2 - c₀ * μ / σ ^ 4) +
        (x - μ) ^ 3 * (c₂ / σ ^ 2 - c₁ * μ / σ ^ 4) +
        (x - μ) ^ 4 * (-(c₂ * μ / σ ^ 4))) ∂(gaussianMeasure μ σ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [partialDualLogLikelihood_zero μ hσ x]
    ring
  rw [heq, integral_deg4_gaussianMeasure]
  field_simp [hne]
  ring

/-- Expectation of `(c₀ + c₁ (x - μ) + c₂ (x - μ)²) * ∂_{ξ_1} l` under `gaussianMeasure μ σ`:
equals `c₂` for `0 < σ`. -/
private theorem integral_centeredQuad_mul_partialDual_one (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (c₀ c₁ c₂ : ℝ) :
    ∫ x, (c₀ + c₁ * (x - μ) + c₂ * (x - μ) ^ 2) *
        partialDualLogLikelihood 1 (thetaToDual (vec2 μ σ)) x ∂(gaussianMeasure μ σ) = c₂ := by
  have hne : σ ≠ 0 := hσ.ne'
  have heq : ∫ x, (c₀ + c₁ * (x - μ) + c₂ * (x - μ) ^ 2) *
        partialDualLogLikelihood 1 (thetaToDual (vec2 μ σ)) x ∂(gaussianMeasure μ σ) =
      ∫ x, (-(c₀ / (2 * σ ^ 2)) + (x - μ) * (-(c₁ / (2 * σ ^ 2))) +
        (x - μ) ^ 2 * (c₀ / (2 * σ ^ 4) - c₂ / (2 * σ ^ 2)) +
        (x - μ) ^ 3 * (c₁ / (2 * σ ^ 4)) +
        (x - μ) ^ 4 * (c₂ / (2 * σ ^ 4))) ∂(gaussianMeasure μ σ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [partialDualLogLikelihood_one μ hσ x]
    ring
  rw [heq, integral_deg4_gaussianMeasure]
  field_simp [hne]
  ring

/-- Dual `α = 1` Christoffel symbol of the first kind
`Γ^{(1)}_{αβγ}(ξ) = E[∂_{ξ_α} ∂_{ξ_β} l · ∂_{ξ_γ} l]` on `dualDomain`. -/
def dualAlphaOneChristoffelFirstKind (ξ : dualDomain) (α β γ : Fin 2) : ℝ :=
  ∫ x, secondPartialDualLogLikelihood α β ξ.1 x * partialDualLogLikelihood γ ξ.1 x
    ∂(gaussianMeasure (dualToTheta ξ.1 0) (dualToTheta ξ.1 1))

/-- Definitional unfolding of `dualAlphaOneChristoffelFirstKind`. -/
theorem dualAlphaOneChristoffelFirstKind_def (ξ : dualDomain) (α β γ : Fin 2) :
    dualAlphaOneChristoffelFirstKind ξ α β γ =
      ∫ x, secondPartialDualLogLikelihood α β ξ.1 x * partialDualLogLikelihood γ ξ.1 x
        ∂(gaussianMeasure (dualToTheta ξ.1 0) (dualToTheta ξ.1 1)) := by
  rfl

private theorem dualAlphaOneChristoffel_eq_quad (θ : thetaDomain) (α β γ : Fin 2)
    (c₀ c₁ c₂ : ℝ)
    (hsec : ∀ x : ℝ,
      secondPartialDualLogLikelihood α β (thetaToDual (vec2 (θ.1 0) (θ.1 1))) x =
        c₀ + c₁ * (x - θ.1 0) + c₂ * (x - θ.1 0) ^ 2) :
    dualAlphaOneChristoffelFirstKind (dualCoordDiffeomorph θ) α β γ =
      ∫ x, (c₀ + c₁ * (x - θ.1 0) + c₂ * (x - θ.1 0) ^ 2) *
        partialDualLogLikelihood γ (thetaToDual (vec2 (θ.1 0) (θ.1 1))) x
        ∂(gaussianMeasure (θ.1 0) (θ.1 1)) := by
  conv_lhs =>
    rw [dualAlphaOneChristoffelFirstKind_def, dualCoordDiffeomorph_coe,
      dualToTheta_thetaToDual θ.2, ← vec2_eta θ.1]
  simp only [vec2_zero, vec2_one]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [hsec x]

/-- Exact dual `α = 1` Christoffel component `Γ^{(1)}_{000}(ξ) = (6 μ σ² + 8 μ³) / σ⁶`. -/
@[simp]
theorem dualAlphaOneChristoffelFirstKind_zero_zero_zero (θ : thetaDomain) :
    dualAlphaOneChristoffelFirstKind (dualCoordDiffeomorph θ) 0 0 0 =
      (6 * (θ.1 0) * (θ.1 1) ^ 2 + 8 * (θ.1 0) ^ 3) / (θ.1 1) ^ 6 := by
  have hσ : 0 < θ.1 1 := mem_thetaDomain.mp θ.2
  have hne : θ.1 1 ≠ 0 := hσ.ne'
  rw [dualAlphaOneChristoffel_eq_quad θ 0 0 0
      (2 * (θ.1 0) ^ 2 / (θ.1 1) ^ 4) (4 * (θ.1 0) / (θ.1 1) ^ 4)
      (-((θ.1 1) ^ 2 + 4 * (θ.1 0) ^ 2) / (θ.1 1) ^ 6)
      (fun x ↦ by rw [secondPartialDualLogLikelihood_zero_zero (θ.1 0) hσ x]; ring),
    integral_centeredQuad_mul_partialDual_zero (θ.1 0) hσ]
  field_simp [hne]
  ring

/-- Exact dual `α = 1` Christoffel component `Γ^{(1)}_{001}(ξ) = -(σ² + 4 μ²) / σ⁶`. -/
@[simp]
theorem dualAlphaOneChristoffelFirstKind_zero_zero_one (θ : thetaDomain) :
    dualAlphaOneChristoffelFirstKind (dualCoordDiffeomorph θ) 0 0 1 =
      -((θ.1 1) ^ 2 + 4 * (θ.1 0) ^ 2) / (θ.1 1) ^ 6 := by
  have hσ : 0 < θ.1 1 := mem_thetaDomain.mp θ.2
  rw [dualAlphaOneChristoffel_eq_quad θ 0 0 1
      (2 * (θ.1 0) ^ 2 / (θ.1 1) ^ 4) (4 * (θ.1 0) / (θ.1 1) ^ 4)
      (-((θ.1 1) ^ 2 + 4 * (θ.1 0) ^ 2) / (θ.1 1) ^ 6)
      (fun x ↦ by rw [secondPartialDualLogLikelihood_zero_zero (θ.1 0) hσ x]; ring),
    integral_centeredQuad_mul_partialDual_one (θ.1 0) hσ]

/-- Exact dual `α = 1` Christoffel component `Γ^{(1)}_{010}(ξ) = -(σ² + 4 μ²) / σ⁶`. -/
@[simp]
theorem dualAlphaOneChristoffelFirstKind_zero_one_zero (θ : thetaDomain) :
    dualAlphaOneChristoffelFirstKind (dualCoordDiffeomorph θ) 0 1 0 =
      -((θ.1 1) ^ 2 + 4 * (θ.1 0) ^ 2) / (θ.1 1) ^ 6 := by
  have hσ : 0 < θ.1 1 := mem_thetaDomain.mp θ.2
  have hne : θ.1 1 ≠ 0 := hσ.ne'
  rw [dualAlphaOneChristoffel_eq_quad θ 0 1 0
      (-(θ.1 0) / (θ.1 1) ^ 4) (-1 / (θ.1 1) ^ 4) (2 * (θ.1 0) / (θ.1 1) ^ 6)
      (fun x ↦ by rw [secondPartialDualLogLikelihood_zero_one (θ.1 0) hσ x]; ring),
    integral_centeredQuad_mul_partialDual_zero (θ.1 0) hσ]
  field_simp [hne]
  ring

/-- Exact dual `α = 1` Christoffel component `Γ^{(1)}_{100}(ξ) = -(σ² + 4 μ²) / σ⁶`. -/
@[simp]
theorem dualAlphaOneChristoffelFirstKind_one_zero_zero (θ : thetaDomain) :
    dualAlphaOneChristoffelFirstKind (dualCoordDiffeomorph θ) 1 0 0 =
      -((θ.1 1) ^ 2 + 4 * (θ.1 0) ^ 2) / (θ.1 1) ^ 6 := by
  have hσ : 0 < θ.1 1 := mem_thetaDomain.mp θ.2
  have hne : θ.1 1 ≠ 0 := hσ.ne'
  rw [dualAlphaOneChristoffel_eq_quad θ 1 0 0
      (-(θ.1 0) / (θ.1 1) ^ 4) (-1 / (θ.1 1) ^ 4) (2 * (θ.1 0) / (θ.1 1) ^ 6)
      (fun x ↦ by rw [secondPartialDualLogLikelihood_one_zero (θ.1 0) hσ x]; ring),
    integral_centeredQuad_mul_partialDual_zero (θ.1 0) hσ]
  field_simp [hne]
  ring

/-- Exact dual `α = 1` Christoffel component `Γ^{(1)}_{011}(ξ) = 2 μ / σ⁶`. -/
@[simp]
theorem dualAlphaOneChristoffelFirstKind_zero_one_one (θ : thetaDomain) :
    dualAlphaOneChristoffelFirstKind (dualCoordDiffeomorph θ) 0 1 1 =
      2 * (θ.1 0) / (θ.1 1) ^ 6 := by
  have hσ : 0 < θ.1 1 := mem_thetaDomain.mp θ.2
  rw [dualAlphaOneChristoffel_eq_quad θ 0 1 1
      (-(θ.1 0) / (θ.1 1) ^ 4) (-1 / (θ.1 1) ^ 4) (2 * (θ.1 0) / (θ.1 1) ^ 6)
      (fun x ↦ by rw [secondPartialDualLogLikelihood_zero_one (θ.1 0) hσ x]; ring),
    integral_centeredQuad_mul_partialDual_one (θ.1 0) hσ]

/-- Exact dual `α = 1` Christoffel component `Γ^{(1)}_{101}(ξ) = 2 μ / σ⁶`. -/
@[simp]
theorem dualAlphaOneChristoffelFirstKind_one_zero_one (θ : thetaDomain) :
    dualAlphaOneChristoffelFirstKind (dualCoordDiffeomorph θ) 1 0 1 =
      2 * (θ.1 0) / (θ.1 1) ^ 6 := by
  have hσ : 0 < θ.1 1 := mem_thetaDomain.mp θ.2
  rw [dualAlphaOneChristoffel_eq_quad θ 1 0 1
      (-(θ.1 0) / (θ.1 1) ^ 4) (-1 / (θ.1 1) ^ 4) (2 * (θ.1 0) / (θ.1 1) ^ 6)
      (fun x ↦ by rw [secondPartialDualLogLikelihood_one_zero (θ.1 0) hσ x]; ring),
    integral_centeredQuad_mul_partialDual_one (θ.1 0) hσ]

/-- Exact dual `α = 1` Christoffel component `Γ^{(1)}_{110}(ξ) = 2 μ / σ⁶`. -/
@[simp]
theorem dualAlphaOneChristoffelFirstKind_one_one_zero (θ : thetaDomain) :
    dualAlphaOneChristoffelFirstKind (dualCoordDiffeomorph θ) 1 1 0 =
      2 * (θ.1 0) / (θ.1 1) ^ 6 := by
  have hσ : 0 < θ.1 1 := mem_thetaDomain.mp θ.2
  have hne : θ.1 1 ≠ 0 := hσ.ne'
  rw [dualAlphaOneChristoffel_eq_quad θ 1 1 0
      (1 / (2 * (θ.1 1) ^ 4)) 0 (-1 / (θ.1 1) ^ 6)
      (fun x ↦ by rw [secondPartialDualLogLikelihood_one_one (θ.1 0) hσ x]; ring),
    integral_centeredQuad_mul_partialDual_zero (θ.1 0) hσ]
  field_simp [hne]
  ring

/-- Exact dual `α = 1` Christoffel component `Γ^{(1)}_{111}(ξ) = -1 / σ⁶`. -/
@[simp]
theorem dualAlphaOneChristoffelFirstKind_one_one_one (θ : thetaDomain) :
    dualAlphaOneChristoffelFirstKind (dualCoordDiffeomorph θ) 1 1 1 =
      -1 / (θ.1 1) ^ 6 := by
  have hσ : 0 < θ.1 1 := mem_thetaDomain.mp θ.2
  rw [dualAlphaOneChristoffel_eq_quad θ 1 1 1
      (1 / (2 * (θ.1 1) ^ 4)) 0 (-1 / (θ.1 1) ^ 6)
      (fun x ↦ by rw [secondPartialDualLogLikelihood_one_one (θ.1 0) hσ x]; ring),
    integral_centeredQuad_mul_partialDual_one (θ.1 0) hσ]

/-- Symmetry `Γ^{(1)}_{αβγ}(ξ) = Γ^{(1)}_{βαγ}(ξ)` in the first two indices on `dualDomain`. -/
theorem dualAlphaOneChristoffelFirstKind_symm_first_two (ξ : dualDomain) (α β γ : Fin 2) :
    dualAlphaOneChristoffelFirstKind ξ α β γ = dualAlphaOneChristoffelFirstKind ξ β α γ := by
  rw [dualAlphaOneChristoffelFirstKind_def, dualAlphaOneChristoffelFirstKind_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [secondPartialDualLogLikelihood_symm ξ α β x]

/-- Codazzi-type symmetry `Γ^{(1)}_{αβγ}(ξ) = Γ^{(1)}_{αγβ}(ξ)` in the last two indices on
`dualDomain` (reflecting that `G_d` is a Hessian metric in `ξ`-coordinates). -/
theorem dualAlphaOneChristoffelFirstKind_symm_last_two (ξ : dualDomain) (α β γ : Fin 2) :
    dualAlphaOneChristoffelFirstKind ξ α β γ = dualAlphaOneChristoffelFirstKind ξ α γ β := by
  rw [← dualCoordDiffeomorph.apply_symm_apply ξ]
  fin_cases α
  · fin_cases β
    · fin_cases γ
      · rfl
      · simp only [Fin.zero_eta, Fin.mk_one, dualAlphaOneChristoffelFirstKind_zero_zero_one,
          dualAlphaOneChristoffelFirstKind_zero_one_zero]
    · fin_cases γ
      · simp only [Fin.zero_eta, Fin.mk_one, dualAlphaOneChristoffelFirstKind_zero_zero_one,
          dualAlphaOneChristoffelFirstKind_zero_one_zero]
      · rfl
  · fin_cases β
    · fin_cases γ
      · rfl
      · simp only [Fin.zero_eta, Fin.mk_one, dualAlphaOneChristoffelFirstKind_one_zero_one,
          dualAlphaOneChristoffelFirstKind_one_one_zero]
    · fin_cases γ
      · simp only [Fin.zero_eta, Fin.mk_one, dualAlphaOneChristoffelFirstKind_one_zero_one,
          dualAlphaOneChristoffelFirstKind_one_one_zero]
      · rfl

/-- Contravariant dual `α = 1` Christoffel symbol
`Γ^{(1)γ}_{αβ}(ξ) = ∑_δ Γ^{(1)}_{αβδ}(ξ) g^{δγ}(ξ)`. -/
def dualAlphaOneChristoffel (ξ : dualDomain) (α β γ : Fin 2) : ℝ :=
  ∑ δ : Fin 2, dualAlphaOneChristoffelFirstKind ξ α β δ * (dualFisherMatrix ξ)⁻¹ δ γ

/-- Definitional unfolding of `dualAlphaOneChristoffel`. -/
theorem dualAlphaOneChristoffel_def (ξ : dualDomain) (α β γ : Fin 2) :
    dualAlphaOneChristoffel ξ α β γ =
      ∑ δ : Fin 2, dualAlphaOneChristoffelFirstKind ξ α β δ * (dualFisherMatrix ξ)⁻¹ δ γ := by
  rfl

private theorem dualAlphaOneChristoffel_expand (θ : thetaDomain) (α β γ : Fin 2) :
    dualAlphaOneChristoffel (dualCoordDiffeomorph θ) α β γ =
      dualAlphaOneChristoffelFirstKind (dualCoordDiffeomorph θ) α β 0 *
          dualInvFisherMatrix (θ.1 0) (θ.1 1) 0 γ +
        dualAlphaOneChristoffelFirstKind (dualCoordDiffeomorph θ) α β 1 *
          dualInvFisherMatrix (θ.1 0) (θ.1 1) 1 γ := by
  rw [dualAlphaOneChristoffel_def, inv_dualFisherMatrix θ, Fin.sum_univ_two]

/-- Contravariant dual `α = 1` Christoffel component `Γ^{(1)0}_{00}(ξ) = 4 μ / σ²`. -/
@[simp]
theorem dualAlphaOneChristoffel_zero_zero_zero (θ : thetaDomain) :
    dualAlphaOneChristoffel (dualCoordDiffeomorph θ) 0 0 0 = 4 * (θ.1 0) / (θ.1 1) ^ 2 := by
  have hne : θ.1 1 ≠ 0 := (mem_thetaDomain.mp θ.2).ne'
  rw [dualAlphaOneChristoffel_expand, dualInvFisherMatrix_def]
  simp only [dualAlphaOneChristoffelFirstKind_zero_zero_zero,
    dualAlphaOneChristoffelFirstKind_zero_zero_one, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [hne]
  ring

/-- Contravariant dual `α = 1` Christoffel component `Γ^{(1)1}_{00}(ξ) = -2`. -/
@[simp]
theorem dualAlphaOneChristoffel_zero_zero_one (θ : thetaDomain) :
    dualAlphaOneChristoffel (dualCoordDiffeomorph θ) 0 0 1 = -2 := by
  have hne : θ.1 1 ≠ 0 := (mem_thetaDomain.mp θ.2).ne'
  rw [dualAlphaOneChristoffel_expand, dualInvFisherMatrix_def]
  simp only [dualAlphaOneChristoffelFirstKind_zero_zero_zero,
    dualAlphaOneChristoffelFirstKind_zero_zero_one, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [hne]
  ring

/-- Contravariant dual `α = 1` Christoffel component `Γ^{(1)0}_{01}(ξ) = -1 / σ²`. -/
@[simp]
theorem dualAlphaOneChristoffel_zero_one_zero (θ : thetaDomain) :
    dualAlphaOneChristoffel (dualCoordDiffeomorph θ) 0 1 0 = -1 / (θ.1 1) ^ 2 := by
  have hne : θ.1 1 ≠ 0 := (mem_thetaDomain.mp θ.2).ne'
  rw [dualAlphaOneChristoffel_expand, dualInvFisherMatrix_def]
  simp only [dualAlphaOneChristoffelFirstKind_zero_one_zero,
    dualAlphaOneChristoffelFirstKind_zero_one_one, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [hne]
  ring

/-- Contravariant dual `α = 1` Christoffel component `Γ^{(1)0}_{10}(ξ) = -1 / σ²`. -/
@[simp]
theorem dualAlphaOneChristoffel_one_zero_zero (θ : thetaDomain) :
    dualAlphaOneChristoffel (dualCoordDiffeomorph θ) 1 0 0 = -1 / (θ.1 1) ^ 2 := by
  rw [dualAlphaOneChristoffel_def]
  simp only [dualAlphaOneChristoffelFirstKind_symm_first_two (dualCoordDiffeomorph θ) 1 0]
  exact dualAlphaOneChristoffel_zero_one_zero θ

/-- Contravariant dual `α = 1` Christoffel component `Γ^{(1)1}_{01}(ξ) = 2 μ / σ²`. -/
@[simp]
theorem dualAlphaOneChristoffel_zero_one_one (θ : thetaDomain) :
    dualAlphaOneChristoffel (dualCoordDiffeomorph θ) 0 1 1 = 2 * (θ.1 0) / (θ.1 1) ^ 2 := by
  have hne : θ.1 1 ≠ 0 := (mem_thetaDomain.mp θ.2).ne'
  rw [dualAlphaOneChristoffel_expand, dualInvFisherMatrix_def]
  simp only [dualAlphaOneChristoffelFirstKind_zero_one_zero,
    dualAlphaOneChristoffelFirstKind_zero_one_one, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [hne]
  ring

/-- Contravariant dual `α = 1` Christoffel component `Γ^{(1)1}_{10}(ξ) = 2 μ / σ²`. -/
@[simp]
theorem dualAlphaOneChristoffel_one_zero_one (θ : thetaDomain) :
    dualAlphaOneChristoffel (dualCoordDiffeomorph θ) 1 0 1 = 2 * (θ.1 0) / (θ.1 1) ^ 2 := by
  rw [dualAlphaOneChristoffel_def]
  simp only [dualAlphaOneChristoffelFirstKind_symm_first_two (dualCoordDiffeomorph θ) 1 0]
  exact dualAlphaOneChristoffel_zero_one_one θ

/-- Contravariant dual `α = 1` Christoffel component `Γ^{(1)0}_{11}(ξ) = 0`. -/
@[simp]
theorem dualAlphaOneChristoffel_one_one_zero (θ : thetaDomain) :
    dualAlphaOneChristoffel (dualCoordDiffeomorph θ) 1 1 0 = 0 := by
  have hne : θ.1 1 ≠ 0 := (mem_thetaDomain.mp θ.2).ne'
  rw [dualAlphaOneChristoffel_expand, dualInvFisherMatrix_def]
  simp only [dualAlphaOneChristoffelFirstKind_one_one_zero,
    dualAlphaOneChristoffelFirstKind_one_one_one, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [hne]
  ring

/-- Contravariant dual `α = 1` Christoffel component `Γ^{(1)1}_{11}(ξ) = -2 / σ²`. -/
@[simp]
theorem dualAlphaOneChristoffel_one_one_one (θ : thetaDomain) :
    dualAlphaOneChristoffel (dualCoordDiffeomorph θ) 1 1 1 = -2 / (θ.1 1) ^ 2 := by
  have hne : θ.1 1 ≠ 0 := (mem_thetaDomain.mp θ.2).ne'
  rw [dualAlphaOneChristoffel_expand, dualInvFisherMatrix_def]
  simp only [dualAlphaOneChristoffelFirstKind_one_one_zero,
    dualAlphaOneChristoffelFirstKind_one_one_one, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [hne]
  ring

/-- Covariant coordinate torsion `T^{(1)}_{αβγ}(ξ) = Γ^{(1)}_{αβγ}(ξ) - Γ^{(1)}_{βαγ}(ξ)`. -/
def dualAlphaOneTorsionFirstKind (ξ : dualDomain) (α β γ : Fin 2) : ℝ :=
  dualAlphaOneChristoffelFirstKind ξ α β γ - dualAlphaOneChristoffelFirstKind ξ β α γ

/-- Contravariant coordinate torsion `T^{(1)γ}_{αβ}(ξ) = Γ^{(1)γ}_{αβ}(ξ) - Γ^{(1)γ}_{βα}(ξ)`
corresponding to Equation `(e6)` in `Manuscript.tex`. -/
def dualAlphaOneTorsion (ξ : dualDomain) (α β γ : Fin 2) : ℝ :=
  dualAlphaOneChristoffel ξ α β γ - dualAlphaOneChristoffel ξ β α γ

/-- Identical vanishing of `dualAlphaOneTorsionFirstKind`. -/
@[simp]
theorem dualAlphaOneTorsionFirstKind_eq_zero (ξ : dualDomain) (α β γ : Fin 2) :
    dualAlphaOneTorsionFirstKind ξ α β γ = 0 := by
  rw [dualAlphaOneTorsionFirstKind, dualAlphaOneChristoffelFirstKind_symm_first_two ξ α β γ,
    sub_self]

/-- Identical vanishing of `dualAlphaOneTorsion`. -/
@[simp]
theorem dualAlphaOneTorsion_eq_zero (ξ : dualDomain) (α β γ : Fin 2) :
    dualAlphaOneTorsion ξ α β γ = 0 := by
  rw [dualAlphaOneTorsion, dualAlphaOneChristoffel_def, dualAlphaOneChristoffel_def]
  simp only [dualAlphaOneChristoffelFirstKind_symm_first_two ξ α β, sub_self]

/-- The incomplete tensorial contraction `∑_{i,j,k} B̄^i_α B̄^j_β B̄^k_γ Γ^{(1)}_{ijk}(θ)` evaluated
in `Manuscript.tex` lines 895--982 (omitting the Jacobian derivative term). -/
def paperTensorialChristoffelSum (θ : thetaDomain) (α β γ : Fin 2) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
    invJacobianDualToTheta (θ.1 0) (θ.1 1) i α *
      invJacobianDualToTheta (θ.1 0) (θ.1 1) j β *
      invJacobianDualToTheta (θ.1 0) (θ.1 1) k γ *
      thetaAlphaOneChristoffelFirstKind θ i j k

/-- Even the incomplete tensorial contraction `paperTensorialChristoffelSum` is symmetric in its
first two indices `(α, β)` (hence has zero torsion). -/
theorem paperTensorialChristoffelSum_symm_first_two (θ : thetaDomain) (α β γ : Fin 2) :
    paperTensorialChristoffelSum θ α β γ = paperTensorialChristoffelSum θ β α γ := by
  unfold paperTensorialChristoffelSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  rw [thetaAlphaOneChristoffelFirstKind_symm θ i j k]
  ring

/-- Asymmetry of `paperTensorialChristoffelSum` in its last two indices `(β, γ)` at
`shiftedGaussianTheta = (1, 1)` (`-3 ≠ -4`), pinpointing the non-metricity vs. torsion index-slot
confusion in `Manuscript.tex` lines 903--931. -/
theorem paperTensorialChristoffelSum_asymm_last_two :
    paperTensorialChristoffelSum shiftedGaussianTheta 0 0 1 = -3 ∧
      paperTensorialChristoffelSum shiftedGaussianTheta 0 1 0 = -4 := by
  unfold paperTensorialChristoffelSum
  simp only [Fin.sum_univ_two, thetaAlphaOneChristoffelFirstKind_zero_zero_zero,
    thetaAlphaOneChristoffelFirstKind_zero_zero_one,
    thetaAlphaOneChristoffelFirstKind_zero_one_zero,
    thetaAlphaOneChristoffelFirstKind_zero_one_one,
    thetaAlphaOneChristoffelFirstKind_one_zero_zero,
    thetaAlphaOneChristoffelFirstKind_one_zero_one,
    thetaAlphaOneChristoffelFirstKind_one_one_zero,
    thetaAlphaOneChristoffelFirstKind_one_one_one,
    invJacobianDualToTheta_zero_zero, invJacobianDualToTheta_zero_one,
    invJacobianDualToTheta_one_zero, invJacobianDualToTheta_one_one,
    shiftedGaussianTheta_coe, vec2_zero, vec2_one]
  norm_num

/-! ### Genuine `CovariantDerivative` statistical connections on `dualDomain` -/

/-- Smooth symmetric nondegenerate Fisher metric on `dualDomain` induced by
`dualFisherRiemannianMetric`. -/
def dualFisherNondegenerateMetric :
    ContMDiffNondegenerateMetric (I := 𝓡 2) (M := dualDomain) :=
  dualFisherRiemannianMetric.toNondegenerateMetric

/-- Pointwise agreement of `dualFisherNondegenerateMetric` with `dualFisherRiemannianMetric.inner`.
-/
@[simp]
theorem dualFisherNondegenerateMetric_apply (ξ : dualDomain) (u v : TangentSpace (𝓡 2) ξ) :
    dualFisherNondegenerateMetric ξ u v = dualFisherRiemannianMetric.inner ξ u v :=
  ContMDiffRiemannianMetric.toNondegenerateMetric_apply dualFisherRiemannianMetric ξ u v

/-- Amari's flat mixture (`α = -1`) connection on `dualDomain`, realized as the Levi-Civita
connection of the restricted Euclidean metric `euclideanMetricOnOpen dualDomain`. -/
def dualMixtureConnection :
    CovariantDerivative (𝓡 2) (EuclideanSpace ℝ (Fin 2))
      (fun ξ : dualDomain ↦ TangentSpace (𝓡 2) ξ) :=
  let _ : RiemannianBundle (fun ξ : dualDomain ↦ TangentSpace (𝓡 2) ξ) :=
    ⟨(euclideanMetricOnOpen dualDomain).toRiemannianMetric⟩
  CovariantDerivative.leviCivitaConnection (𝓡 2) dualDomain

/-- Smoothness (`C^∞`) of `dualMixtureConnection` on `dualDomain`. -/
instance instContMDiffCovariantDerivativeDualMixtureConnection :
    dualMixtureConnection.ContMDiffCovariantDerivative ∞ := by
  unfold dualMixtureConnection
  let _ : RiemannianBundle (fun ξ : dualDomain ↦ TangentSpace (𝓡 2) ξ) :=
    ⟨(euclideanMetricOnOpen dualDomain).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun ξ : dualDomain ↦ TangentSpace (𝓡 2) ξ) :=
    Bundle.instIsContMDiffRiemannianBundle (euclideanMetricOnOpen dualDomain)
  infer_instance

/-- Torsion-freeness of `dualMixtureConnection`. -/
theorem isTorsionFree_dualMixtureConnection : dualMixtureConnection.IsTorsionFree := by
  unfold dualMixtureConnection
  let _ : RiemannianBundle (fun ξ : dualDomain ↦ TangentSpace (𝓡 2) ξ) :=
    ⟨(euclideanMetricOnOpen dualDomain).toRiemannianMetric⟩
  exact (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).mpr
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (𝓡 2)).torsion

/-- Constant coordinate vector field `ξ ↦ a` on `dualDomain`. -/
def dualConstVecField (a : EuclideanSpace ℝ (Fin 2)) (ξ : dualDomain) : TangentSpace (𝓡 2) ξ :=
  (tangentSpaceCastModel (𝓡 2) ξ).symm a

/-- Coordinate basis vector `∂_{ξ_α}` at `ξ ∈ dualDomain`. -/
def dualCoordBasisVec (ξ : dualDomain) (α : Fin 2) : TangentSpace (𝓡 2) ξ :=
  (tangentSpaceCastModel (𝓡 2) ξ).symm (EuclideanSpace.single α (1 : ℝ))

/-- Model-space coordinates of `dualCoordBasisVec ξ α`. -/
@[simp]
theorem tangentSpaceCastModel_dualCoordBasisVec (ξ : dualDomain) (α : Fin 2) :
    tangentSpaceCastModel (𝓡 2) ξ (dualCoordBasisVec ξ α) = EuclideanSpace.single α (1 : ℝ) := by
  rw [dualCoordBasisVec, ContinuousLinearEquiv.apply_symm_apply]

/-- Coordinate basis vector field `ξ ↦ ∂_{ξ_α}` on `dualDomain`. -/
def dualCoordVecField (α : Fin 2) (ξ : dualDomain) : TangentSpace (𝓡 2) ξ :=
  dualConstVecField (EuclideanSpace.single α (1 : ℝ)) ξ

/-- Definitional unfolding of `dualCoordVecField` as a constant coordinate vector field. -/
theorem dualCoordVecField_def (α : Fin 2) :
    dualCoordVecField α = dualConstVecField (EuclideanSpace.single α (1 : ℝ)) := by
  rfl

/-- Pointwise evaluation of `dualCoordVecField` as `dualCoordBasisVec`. -/
@[simp]
theorem dualCoordVecField_apply (α : Fin 2) (ξ : dualDomain) :
    dualCoordVecField α ξ = dualCoordBasisVec ξ α := by
  rfl

private theorem isLocalRiemannianIsometry_dualDomain_val :
    let _ : RiemannianBundle (fun ξ : dualDomain ↦ TangentSpace (𝓡 2) ξ) :=
      ⟨(euclideanMetricOnOpen dualDomain).toRiemannianMetric⟩
    TauCeti.IsLocalRiemannianIsometry (𝓡 2) (𝓡 2)
      (Subtype.val : dualDomain → EuclideanSpace ℝ (Fin 2)) := by
  let gE := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 2))).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)
  have hinst : (⟨gE.toRiemannianMetric⟩ :
      RiemannianBundle (fun y : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace (𝓡 2) y)) =
      (inferInstance :
        RiemannianBundle (fun y : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace (𝓡 2) y)) :=
    congrArg RiemannianBundle.mk
      (Bundle.ContMDiffRiemannianMetric.toRiemannianMetric_ofLE
        (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 2))) le_top)
  have h := gE.isLocalRiemannianIsometry_restrictOpenTangentSpace dualDomain
  rwa [← euclideanMetricOnOpen_def, hinst] at h

private theorem dualConstVecField_eq_mpullback (a : EuclideanSpace ℝ (Fin 2)) :
    dualConstVecField a =
      mpullback (𝓡 2) (𝓡 2) (Subtype.val : dualDomain → EuclideanSpace ℝ (Fin 2))
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ (tangentSpaceCastModel (𝓡 2) y).symm a) := by
  funext ξ
  rw [mpullback_apply, mfderiv_subtype_val, ContinuousLinearMap.inverse_equiv,
    ContinuousLinearEquiv.coe_coe, tangentSpaceOpenEquiv_symm_apply]
  rfl

/-- Every constant vector field `dualConstVecField a` is `C^∞` on `dualDomain`. -/
theorem contMDiff_dualConstVecField (a : EuclideanSpace ℝ (Fin 2)) :
    CMDiff ∞ (T% (dualConstVecField a)) := by
  let _ : RiemannianBundle (fun ξ : dualDomain ↦ TangentSpace (𝓡 2) ξ) :=
    ⟨(euclideanMetricOnOpen dualDomain).toRiemannianMetric⟩
  have hX : CMDiff ∞
      (T% (fun y : EuclideanSpace ℝ (Fin 2) ↦ (tangentSpaceCastModel (𝓡 2) y).symm a)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  rw [dualConstVecField_eq_mpullback]
  exact isLocalRiemannianIsometry_dualDomain_val.contMDiff_mpullback hX

/-- Every constant vector field `dualConstVecField a` is parallel with respect to
`dualMixtureConnection`. -/
theorem dualMixtureConnection_dualConstVecField (a : EuclideanSpace ℝ (Fin 2)) (ξ : dualDomain)
    (u : TangentSpace (𝓡 2) ξ) :
    dualMixtureConnection (dualConstVecField a) ξ u = 0 := by
  let _ : RiemannianBundle (fun ξ : dualDomain ↦ TangentSpace (𝓡 2) ξ) :=
    ⟨(euclideanMetricOnOpen dualDomain).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun ξ : dualDomain ↦ TangentSpace (𝓡 2) ξ) :=
    Bundle.instIsContMDiffRiemannianBundle (euclideanMetricOnOpen dualDomain)
  let _ : IsContMDiffRiemannianBundle (𝓡 2) 1 (EuclideanSpace ℝ (Fin 2))
      (fun ξ : dualDomain ↦ TangentSpace (𝓡 2) ξ) :=
    IsContMDiffRiemannianBundle.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  let _ : IsManifold (𝓡 2) 2 dualDomain := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡 2) 2 (EuclideanSpace ℝ (Fin 2)) := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡 2) 1 (EuclideanSpace ℝ (Fin 2))
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace (𝓡 2) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let X : Π y : EuclideanSpace ℝ (Fin 2), TangentSpace (𝓡 2) y :=
    fun y ↦ (tangentSpaceCastModel (𝓡 2) y).symm a
  have hX : MDiffAt (T% X) ξ.1 :=
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const).mdifferentiable (by simp) ξ.1
  apply mfderiv_subtype_val_injective ξ
  rw [map_zero, dualMixtureConnection, dualConstVecField_eq_mpullback,
    isLocalRiemannianIsometry_dualDomain_val.mfderiv_leviCivitaConnection_mpullback hX u]
  have h0 := leviCivitaConnection_const_model_space a ξ.1
  exact congr($h0 (mfderiv (𝓡 2) (𝓡 2) Subtype.val ξ u))

/-- Identical flatness of `dualMixtureConnection` (`R^{(-1)} = 0`) on `dualDomain`. -/
@[simp]
theorem curvatureTensor_dualMixtureConnection_eq_zero (ξ : dualDomain) :
    dualMixtureConnection.curvatureTensor ξ = 0 := by
  unfold dualMixtureConnection
  let _ : RiemannianBundle (fun ξ : dualDomain ↦ TangentSpace (𝓡 2) ξ) :=
    ⟨(euclideanMetricOnOpen dualDomain).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun ξ : dualDomain ↦ TangentSpace (𝓡 2) ξ) :=
    Bundle.instIsContMDiffRiemannianBundle (euclideanMetricOnOpen dualDomain)
  let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace (𝓡 2) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  ext u v w
  apply mfderiv_subtype_val_injective ξ
  rw [LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply, map_zero,
    isLocalRiemannianIsometry_dualDomain_val.mfderiv_curvatureTensor ξ u v w,
    curvatureTensor_leviCivitaConnection_model_space ξ.1]
  simp only [LinearMap.zero_apply]

/-- Amari's exponential (`α = 1`) connection on `dualDomain`, constructed as the
`dualFisherNondegenerateMetric`-conjugate connection of `dualMixtureConnection`. -/
def dualAlphaOneConnection :
    CovariantDerivative (𝓡 2) (EuclideanSpace ℝ (Fin 2))
      (fun ξ : dualDomain ↦ TangentSpace (𝓡 2) ξ) :=
  dualFisherNondegenerateMetric.conjugateConnection dualMixtureConnection

/-- Definitional unfolding of `dualAlphaOneConnection`. -/
theorem dualAlphaOneConnection_def :
    dualAlphaOneConnection =
      dualFisherNondegenerateMetric.conjugateConnection dualMixtureConnection := by
  rfl

/-- Smoothness (`C^∞`) of `dualAlphaOneConnection` on `dualDomain`. -/
instance instContMDiffCovariantDerivativeDualAlphaOneConnection :
    dualAlphaOneConnection.ContMDiffCovariantDerivative ∞ := by
  unfold dualAlphaOneConnection
  infer_instance

private theorem hasFDerivAt_dualFisherCoordEntry (θ : thetaDomain) (β γ : Fin 2) :
    HasFDerivAt
      (fun η : EuclideanSpace ℝ (Fin 2) ↦
        (Matrix.of ![![(η 1 + (η 0) ^ 2) * ((dualVarFun η) ^ 2)⁻¹,
            -(η 0) * ((dualVarFun η) ^ 2)⁻¹],
          ![-(η 0) * ((dualVarFun η) ^ 2)⁻¹,
            (1 / 2 : ℝ) * ((dualVarFun η) ^ 2)⁻¹]] : Matrix (Fin 2) (Fin 2) ℝ) β γ)
      ((dualAlphaOneChristoffelFirstKind (dualCoordDiffeomorph θ) 0 β γ) • dualProj 0 +
        (dualAlphaOneChristoffelFirstKind (dualCoordDiffeomorph θ) 1 β γ) • dualProj 1)
      (thetaToDual (vec2 (θ.1 0) (θ.1 1))) := by
  set μ := θ.1 0
  set σ := θ.1 1
  have hσ : 0 < σ := mem_thetaDomain.mp θ.2
  have hne : σ ≠ 0 := hσ.ne'
  let ξ := thetaToDual (vec2 μ σ)
  have h0 : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin 2) ↦ η 0) (dualProj 0) ξ :=
    (dualProj 0).hasFDerivAt
  have h1 : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin 2) ↦ η 1) (dualProj 1) ξ :=
    (dualProj 1).hasFDerivAt
  have hsq_inv := hasFDerivAt_dualVarFun_sq_inv μ hσ
  have hv_eq : dualVarFun ξ = σ ^ 2 := dualVarFun_thetaToDual μ σ
  have hξ0 : ξ 0 = μ := by simp [ξ]
  have hξ1 : ξ 1 = μ ^ 2 + σ ^ 2 := by simp [ξ]
  fin_cases β
  · fin_cases γ
    · simp only [Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero]
      have hsq0 : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin 2) ↦ (η 0) ^ 2)
          ((2 * μ) • dualProj 0) ξ := by
        have hd0 : HasDerivAt (fun m : ℝ ↦ m ^ 2) (2 * μ ^ (2 - 1)) (ξ 0) := by
          rw [hξ0]
          exact hasDerivAt_pow 2 μ
        refine (hd0.comp_hasFDerivAt ξ h0).congr_fderiv ?_
        ext u
        simp only [smul_apply, dualProj_apply, smul_eq_mul]
        ring
      refine ((h1.add hsq0).mul hsq_inv).congr_fderiv ?_
      ext u
      simp only [Pi.add_apply, add_apply, smul_apply, dualProj_apply, smul_eq_mul, hξ0, hξ1, hv_eq,
        dualAlphaOneChristoffelFirstKind_zero_zero_zero,
        dualAlphaOneChristoffelFirstKind_one_zero_zero]
      dsimp only [μ, σ]
      field_simp [hne]
      ring
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine (h0.neg.mul hsq_inv).congr_fderiv ?_
      ext u
      simp only [Pi.neg_apply, add_apply, neg_apply, smul_apply, dualProj_apply, smul_eq_mul, hξ0,
        hv_eq, dualAlphaOneChristoffelFirstKind_zero_zero_one,
        dualAlphaOneChristoffelFirstKind_one_zero_one]
      dsimp only [μ, σ]
      field_simp [hne]
      ring
  · fin_cases γ
    · simp only [Fin.mk_one, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine (h0.neg.mul hsq_inv).congr_fderiv ?_
      ext u
      simp only [Pi.neg_apply, add_apply, neg_apply, smul_apply, dualProj_apply, smul_eq_mul, hξ0,
        hv_eq, dualAlphaOneChristoffelFirstKind_zero_one_zero,
        dualAlphaOneChristoffelFirstKind_one_one_zero]
      dsimp only [μ, σ]
      field_simp [hne]
      ring
    · simp only [Fin.mk_one, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine (hsq_inv.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext u
      simp only [add_apply, smul_apply, dualProj_apply, smul_eq_mul,
        dualAlphaOneChristoffelFirstKind_zero_one_one,
        dualAlphaOneChristoffelFirstKind_one_one_one]
      dsimp only [μ, σ]
      field_simp [hne]
      ring

/-- Exact coordinate evaluation of the Amari--Chentsov cubic form
`C^{G_d, ∇^{(-1)}}_ξ(u, v, w)` on `dualDomain` as a trilinear contraction against
`dualAlphaOneChristoffelFirstKind ξ`. -/
theorem cubicForm_dualFisher_dualMixture_apply (ξ : dualDomain)
    (u v w : TangentSpace (𝓡 2) ξ) :
    dualFisherNondegenerateMetric.cubicForm dualMixtureConnection ξ u v w =
      ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2,
        dualAlphaOneChristoffelFirstKind ξ α β γ *
          tangentSpaceCastModel (𝓡 2) ξ u α *
          tangentSpaceCastModel (𝓡 2) ξ v β *
          tangentSpaceCastModel (𝓡 2) ξ w γ := by
  set θ := dualCoordDiffeomorph.symm ξ
  have hξ_eq : ξ = dualCoordDiffeomorph θ := (dualCoordDiffeomorph.apply_symm_apply ξ).symm
  let u' := tangentSpaceCastModel (𝓡 2) ξ u
  let v' := tangentSpaceCastModel (𝓡 2) ξ v
  let w' := tangentSpaceCastModel (𝓡 2) ξ w
  have hv : dualConstVecField v' ξ = v := ContinuousLinearEquiv.symm_apply_apply _ v
  have hw : dualConstVecField w' ξ = w := ContinuousLinearEquiv.symm_apply_apply _ w
  have hC_diff (a : EuclideanSpace ℝ (Fin 2)) :
      MDiffAt (T% (dualConstVecField a)) ξ :=
    (contMDiff_dualConstVecField a).mdifferentiable (by simp) ξ
  rw [ContMDiffNondegenerateMetric.cubicForm_apply, ← hv, ← hw,
    dualMixtureConnection.derivBilinearTensor_apply
      (fun _ _ ↦ dualFisherNondegenerateMetric.mdifferentiableAt_apply)
      (hC_diff v') (hC_diff w') u,
    dualMixtureConnection_dualConstVecField v' ξ u,
    dualMixtureConnection_dualConstVecField w' ξ u]
  simp only [map_zero, zero_apply, sub_zero]
  let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun η ↦
    ∑ β : Fin 2, ∑ γ : Fin 2,
      (v' β * w' γ) *
        (Matrix.of ![![(η 1 + (η 0) ^ 2) * ((dualVarFun η) ^ 2)⁻¹,
            -(η 0) * ((dualVarFun η) ^ 2)⁻¹],
          ![-(η 0) * ((dualVarFun η) ^ 2)⁻¹,
            (1 / 2 : ℝ) * ((dualVarFun η) ^ 2)⁻¹]] : Matrix (Fin 2) (Fin 2) ℝ) β γ
  have hfun : (fun η : dualDomain ↦
      dualFisherNondegenerateMetric η (dualConstVecField v' η) (dualConstVecField w' η)) =
      G ∘ (Subtype.val : dualDomain → EuclideanSpace ℝ (Fin 2)) := by
    funext η
    set θ_η := dualCoordDiffeomorph.symm η
    have hη : η = dualCoordDiffeomorph θ_η := (dualCoordDiffeomorph.apply_symm_apply η).symm
    rw [Function.comp_apply, dualFisherNondegenerateMetric_apply]
    conv_lhs => rw [hη]
    rw [dualFisherRiemannianMetric_inner θ_η, ← hη, dualFisherMatrix_eq_coords η]
    have hv_ne : η.1 1 - (η.1 0) ^ 2 ≠ 0 := (sub_pos.mpr (mem_dualDomain.mp η.2)).ne'
    simp only [G, dualVarFun, dualConstVecField, ContinuousLinearEquiv.apply_symm_apply,
      dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hv_ne]
  have hξ_coe : ξ.1 = thetaToDual (vec2 (θ.1 0) (θ.1 1)) := by
    rw [vec2_eta, ← dualCoordDiffeomorph_coe, ← hξ_eq]
  have hG_fd : HasFDerivAt G
      (∑ β : Fin 2, ∑ γ : Fin 2,
        (v' β * w' γ) •
          ((dualAlphaOneChristoffelFirstKind (dualCoordDiffeomorph θ) 0 β γ) • dualProj 0 +
            (dualAlphaOneChristoffelFirstKind (dualCoordDiffeomorph θ) 1 β γ) • dualProj 1))
      ξ.1 := by
    rw [hξ_coe]
    refine HasFDerivAt.fun_sum fun β _ ↦ HasFDerivAt.fun_sum fun γ _ ↦ ?_
    exact (hasFDerivAt_dualFisherCoordEntry θ β γ).const_mul (v' β * w' γ)
  have hG_mfd : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) G (ξ : EuclideanSpace ℝ (Fin 2)) =
      ∑ β : Fin 2, ∑ γ : Fin 2,
        (v' β * w' γ) •
          ((dualAlphaOneChristoffelFirstKind (dualCoordDiffeomorph θ) 0 β γ) • dualProj 0 +
            (dualAlphaOneChristoffelFirstKind (dualCoordDiffeomorph θ) 1 β γ) • dualProj 1) :=
    hG_fd.hasMFDerivAt.mfderiv
  rw [hfun, mvfderiv_apply_eq_mfderiv_apply,
    mfderiv_comp_subtype_val_apply (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) u, hG_mfd]
  conv_rhs => rw [hv, hw, hξ_eq]
  change (∑ β : Fin 2, ∑ γ : Fin 2,
      (v' β * w' γ) •
        ((dualAlphaOneChristoffelFirstKind (dualCoordDiffeomorph θ) 0 β γ) • dualProj 0 +
          (dualAlphaOneChristoffelFirstKind (dualCoordDiffeomorph θ) 1 β γ) • dualProj 1)) u' = _
  simp only [Fin.sum_univ_two, add_apply, smul_apply, dualProj_apply, smul_eq_mul]
  dsimp only [u', v', w']
  rw [← hξ_eq]
  ring

/-- On the coordinate basis `dualCoordBasisVec ξ`, the cubic form of
`(dualFisherNondegenerateMetric, dualMixtureConnection)` equals `dualAlphaOneChristoffelFirstKind`.
-/
theorem cubicForm_dualFisher_dualMixture_coordBasis (ξ : dualDomain) (α β γ : Fin 2) :
    dualFisherNondegenerateMetric.cubicForm dualMixtureConnection ξ
        (dualCoordBasisVec ξ α) (dualCoordBasisVec ξ β) (dualCoordBasisVec ξ γ) =
      dualAlphaOneChristoffelFirstKind ξ α β γ := by
  rw [cubicForm_dualFisher_dualMixture_apply]
  simp only [dualCoordBasisVec, ContinuousLinearEquiv.apply_symm_apply, EuclideanSpace.single,
    PiLp.single_apply]
  rw [Finset.sum_eq_single α]
  · rw [Finset.sum_eq_single β]
    · rw [Finset.sum_eq_single γ]
      · simp
      · intro γ' _ hγ'
        simp [hγ']
      · intro habs
        exact False.elim (habs (Finset.mem_univ γ))
    · intro β' _ hβ'
      refine Finset.sum_eq_zero fun γ' _ ↦ ?_
      simp [hβ']
    · intro habs
      exact False.elim (habs (Finset.mem_univ β))
  · intro α' _ hα'
    refine Finset.sum_eq_zero fun β' _ ↦ Finset.sum_eq_zero fun γ' _ ↦ ?_
    simp [hα']
  · intro habs
    exact False.elim (habs (Finset.mem_univ α))

/-- `dualMixtureConnection` is a statistical (torsion-free Codazzi) connection for
`dualFisherNondegenerateMetric` on `dualDomain`. -/
theorem isStatisticalConnection_dualMixtureConnection :
    dualFisherNondegenerateMetric.IsStatisticalConnection dualMixtureConnection := by
  refine (dualFisherNondegenerateMetric.isStatisticalConnection_iff _).mpr
    ⟨isTorsionFree_dualMixtureConnection,
      (dualFisherNondegenerateMetric.isCodazziPair_def _).mpr fun ξ u v w ↦ ?_⟩
  rw [cubicForm_dualFisher_dualMixture_apply, cubicForm_dualFisher_dualMixture_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦
    Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [dualAlphaOneChristoffelFirstKind_symm_first_two ξ α β γ]
  ring

/-- `dualAlphaOneConnection` is a statistical (torsion-free Codazzi) connection for
`dualFisherNondegenerateMetric` on `dualDomain`. -/
theorem isStatisticalConnection_dualAlphaOneConnection :
    dualFisherNondegenerateMetric.IsStatisticalConnection dualAlphaOneConnection :=
  (dualFisherNondegenerateMetric.isStatisticalConnection_conjugateConnection_iff _).mpr
    isStatisticalConnection_dualMixtureConnection

/-- Exact agreement between the covariant coordinate components of `dualAlphaOneConnection` on
`dualDomain` and the score-expectation symbols `dualAlphaOneChristoffelFirstKind`. -/
theorem dualAlphaOneConnection_covariantComponent_eq (ξ : dualDomain) (α β γ : Fin 2) :
    dualFisherNondegenerateMetric ξ
        (dualAlphaOneConnection (dualCoordVecField β) ξ (dualCoordBasisVec ξ α))
        (dualCoordBasisVec ξ γ) =
      dualAlphaOneChristoffelFirstKind ξ α β γ := by
  have hvf : dualCoordVecField β = dualConstVecField (EuclideanSpace.single β (1 : ℝ)) := rfl
  rw [dualAlphaOneConnection_def, ContMDiffNondegenerateMetric.conjugateConnection_apply,
    hvf, dualMixtureConnection_dualConstVecField, zero_add,
    ContMDiffNondegenerateMetric.apply_conjugateDiffOneForm_left,
    ← ContMDiffNondegenerateMetric.cubicForm_apply]
  change dualFisherNondegenerateMetric.cubicForm dualMixtureConnection ξ
      (dualCoordBasisVec ξ α) (dualCoordBasisVec ξ γ) (dualCoordBasisVec ξ β) = _
  rw [ContMDiffNondegenerateMetric.cubicForm_swap_second_third,
    cubicForm_dualFisher_dualMixture_coordBasis]

/-- Torsion-freeness of `dualAlphaOneConnection` on `dualDomain`. -/
theorem isTorsionFree_dualAlphaOneConnection : dualAlphaOneConnection.IsTorsionFree :=
  isStatisticalConnection_dualAlphaOneConnection.isTorsionFree

/-- Identical vanishing of the `(1, 2)` torsion bundle tensor `dualAlphaOneConnection.torsion = 0`
on `dualDomain`. -/
@[simp]
theorem dualAlphaOneConnection_torsion_eq_zero : dualAlphaOneConnection.torsion = 0 :=
  (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).mp
    isTorsionFree_dualAlphaOneConnection

/-- Concrete non-metricity witness at `shiftedGaussianDual = (1, 2)`: the cubic form of
`(dualFisherNondegenerateMetric, dualMixtureConnection)` is non-zero (`14 ≠ 0` on `(e₀, e₀, e₀)`),
confirming `dualAlphaOneConnection` is a genuinely non-metric statistical connection. -/
theorem cubicForm_dualFisher_shiftedGaussianDual_ne_zero :
    dualFisherNondegenerateMetric.cubicForm dualMixtureConnection shiftedGaussianDual ≠ 0 := by
  intro h0
  have hev := congr($h0 (dualCoordBasisVec shiftedGaussianDual 0)
    (dualCoordBasisVec shiftedGaussianDual 0) (dualCoordBasisVec shiftedGaussianDual 0))
  rw [cubicForm_dualFisher_dualMixture_coordBasis, ← dualCoordDiffeomorph_shiftedGaussianTheta,
    dualAlphaOneChristoffelFirstKind_zero_zero_zero, shiftedGaussianTheta_coe] at hev
  simp only [zero_apply, vec2_zero, vec2_one] at hev
  norm_num at hev

/-- Distinctness `dualMixtureConnection ≠ dualAlphaOneConnection` on `dualDomain`. -/
theorem dualMixtureConnection_ne_dualAlphaOneConnection :
    dualMixtureConnection ≠ dualAlphaOneConnection := by
  intro heq
  have hconj := dualFisherNondegenerateMetric.areConjugateConnections_conjugateConnection
    dualMixtureConnection
  rw [← dualAlphaOneConnection_def, ← heq] at hconj
  have hderiv :=
    ContMDiffNondegenerateMetric.isMetricCompatible_iff_derivBilinearTensor_eq_zero.mp
      ((dualFisherNondegenerateMetric.areConjugateConnections_self_iff_isMetricCompatible
        dualMixtureConnection).mp hconj)
      shiftedGaussianDual
  refine cubicForm_dualFisher_shiftedGaussianDual_ne_zero ?_
  ext u v w
  rw [ContMDiffNondegenerateMetric.cubicForm_apply, hderiv]
  rfl

/-- Refutation of the literal nonzero-torsion claim in Section 4 `\label{b50}` (`Manuscript.tex`
lines 876--884): there is no dual parameter `ξ ∈ dualDomain` and no index triple `(α, β, γ)` at
which `dualAlphaOneTorsion ξ α β γ ≠ 0`. -/
theorem not_literal_theorem4_dualTorsion_nonzero :
    ¬ ∃ (ξ : dualDomain) (α β γ : Fin 2), dualAlphaOneTorsion ξ α β γ ≠ 0 := by
  rintro ⟨ξ, α, β, γ, hne⟩
  exact hne (dualAlphaOneTorsion_eq_zero ξ α β γ)

/-- Bundle-level refutation of the literal nonzero-torsion claim in Section 4 `\label{b50}`
(`Manuscript.tex` lines 876--884): `dualAlphaOneConnection.torsion ≠ 0` is false. -/
theorem not_literal_theorem4_dualAlphaOneConnection_torsion_nonzero :
    ¬ (dualAlphaOneConnection.torsion ≠ 0) := by
  intro hne
  exact hne dualAlphaOneConnection_torsion_eq_zero

end Papers.arxiv_2507_08141
