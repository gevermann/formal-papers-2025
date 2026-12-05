module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Stadler, Gonzalo G. De Diego, "A note
   on generating Voronoi cells with a given size distribution", arXiv:2508.06630,
   https://arxiv.org/abs/2508.06630v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.Module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Gamma

/-!
# Core Definitions for Voronoi Cell-Area Distributions and Log-Least-Squares

Shared definitions, unfolding equations, and numerical problem data for the formalization of
Georg Stadler and Gonzalo G. De Diego, *"A note on generating Voronoi cells with a given size
distribution"*, `arXiv:2508.06630v1`, built directly on Mathlib's canonical
`ProbabilityTheory.gammaPDFReal`, `ProbabilityTheory.gammaMeasure`, and `Convexity.StdSimplex`
carriers.
-/

public section

namespace Papers.arxiv_2508_06630

/-- Scale-dependent Voronoi cell-area probability density `f_s(y) = s⁻¹ * gammaPDFReal a b (y / s)`
for average cell area `s > 0`, extended by `0` for `s ≤ 0`. -/
noncomputable def scaledVoronoiGammaPDF (a b s y : ℝ) : ℝ :=
  if 0 < s then s⁻¹ * ProbabilityTheory.gammaPDFReal a b (y / s) else 0

/-- Unfolding equation for `scaledVoronoiGammaPDF`. -/
theorem scaledVoronoiGammaPDF_def (a b s y : ℝ) :
    scaledVoronoiGammaPDF a b s y =
      if 0 < s then s⁻¹ * ProbabilityTheory.gammaPDFReal a b (y / s) else 0 :=
  by rfl

/-- Typical empirical shape parameter `a = 3.61` for planar Poisson-Voronoi cell areas. -/
noncomputable def typicalShapeA : ℝ := 361 / 100

/-- Unfolding equation for `typicalShapeA`. -/
theorem typicalShapeA_def : typicalShapeA = 361 / 100 := by rfl

/-- Typical empirical rate parameter `b = 3.57` for planar Poisson-Voronoi cell areas. -/
noncomputable def typicalRateB : ℝ := 357 / 100

/-- Unfolding equation for `typicalRateB`. -/
theorem typicalRateB_def : typicalRateB = 357 / 100 := by rfl

/-- Target power-law cell-area distribution `C * y ^ (-m)` on `(0, ∞)`, extended by `0` on
`(-∞, 0]`. -/
noncomputable def targetPowerLaw (C m y : ℝ) : ℝ :=
  if 0 < y then C * y ^ (-m) else 0

/-- Unfolding equation for `targetPowerLaw`. -/
theorem targetPowerLaw_def (C m y : ℝ) :
    targetPowerLaw C m y = if 0 < y then C * y ^ (-m) else 0 :=
  by rfl

/-- Scale-weighted Voronoi cell-area mixture density
`∑ i, (α.weights i / s i) * scaledVoronoiGammaPDF a b (s i) y` over scales `s` and simplex
area-fraction vector `α : Convexity.StdSimplex ℝ (Fin K)`. -/
noncomputable def voronoiMixtureDensity {K : ℕ} (a b : ℝ) (s : Fin K → ℝ)
    (α : Convexity.StdSimplex ℝ (Fin K)) (y : ℝ) : ℝ :=
  ∑ i : Fin K, (α.weights i / s i) * scaledVoronoiGammaPDF a b (s i) y

/-- Unfolding equation for `voronoiMixtureDensity`. -/
theorem voronoiMixtureDensity_def {K : ℕ} (a b : ℝ) (s : Fin K → ℝ)
    (α : Convexity.StdSimplex ℝ (Fin K)) (y : ℝ) :
    voronoiMixtureDensity a b s α y =
      ∑ i : Fin K, (α.weights i / s i) * scaledVoronoiGammaPDF a b (s i) y :=
  by rfl

/-- Normalized Voronoi cell-area mixture probability density obtained by dividing
`voronoiMixtureDensity` by the total cell-count density `∑ i, α.weights i / s i`. -/
noncomputable def normalizedVoronoiMixturePDF {K : ℕ} (a b : ℝ) (s : Fin K → ℝ)
    (α : Convexity.StdSimplex ℝ (Fin K)) (y : ℝ) : ℝ :=
  voronoiMixtureDensity a b s α y / ∑ i : Fin K, α.weights i / s i

/-- Unfolding equation for `normalizedVoronoiMixturePDF`. -/
theorem normalizedVoronoiMixturePDF_def {K : ℕ} (a b : ℝ) (s : Fin K → ℝ)
    (α : Convexity.StdSimplex ℝ (Fin K)) (y : ℝ) :
    normalizedVoronoiMixturePDF a b s α y =
      voronoiMixtureDensity a b s α y / ∑ i : Fin K, α.weights i / s i :=
  by rfl

/-- Four-component dyadic scale vector `(1, 1/2, 1/4, 1/8)` from Example 1. -/
noncomputable def example1Scales : Fin 4 → ℝ := ![1, 1 / 2, 1 / 4, 1 / 8]

/-- Unfolding equation for `example1Scales`. -/
theorem example1Scales_def : example1Scales = ![1, 1 / 2, 1 / 4, 1 / 8] := by rfl

/-- Nine-point collocation target area vector from Example 1. -/
noncomputable def example1Targets : Fin 9 → ℝ :=
  ![1 / 10, 15 / 100, 2 / 10, 3 / 10, 1 / 2, 75 / 100, 1, 3 / 2, 2]

/-- Unfolding equation for `example1Targets`. -/
theorem example1Targets_def :
    example1Targets = ![1 / 10, 15 / 100, 2 / 10, 3 / 10, 1 / 2, 75 / 100, 1, 3 / 2, 2] :=
  by rfl

/-- Reported four-scale area-fraction simplex vector `(0.48, 0.10, 0.145, 0.275)` from
Example 1. -/
noncomputable def example1ReportedAlpha : Convexity.StdSimplex ℝ (Fin 4) where
  weights := Finsupp.equivFunOnFinite.symm ![48 / 100, 10 / 100, 145 / 1000, 275 / 1000]
  nonneg i := by fin_cases i <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp [Fin.sum_univ_four]
    norm_num

/-- Coordinate evaluation of `example1ReportedAlpha`. -/
@[simp, grind =]
theorem example1ReportedAlpha_weights (i : Fin 4) :
    example1ReportedAlpha.weights i =
      (![48 / 100, 10 / 100, 145 / 1000, 275 / 1000] : Fin 4 → ℝ) i :=
  by rfl

/-- Five-component dyadic scale vector `(1, 1/2, 1/4, 1/8, 1/16)` from Example 2. -/
noncomputable def example2Scales : Fin 5 → ℝ := ![1, 1 / 2, 1 / 4, 1 / 8, 1 / 16]

/-- Unfolding equation for `example2Scales`. -/
theorem example2Scales_def : example2Scales = ![1, 1 / 2, 1 / 4, 1 / 8, 1 / 16] := by rfl

/-- Eleven-point collocation target area vector from Example 2. -/
noncomputable def example2Targets : Fin 11 → ℝ :=
  ![5 / 100, 75 / 1000, 1 / 10, 15 / 100, 2 / 10, 3 / 10, 1 / 2, 75 / 100, 1, 3 / 2, 2]

/-- Unfolding equation for `example2Targets`. -/
theorem example2Targets_def :
    example2Targets =
      ![5 / 100, 75 / 1000, 1 / 10, 15 / 100, 2 / 10, 3 / 10, 1 / 2, 75 / 100, 1, 3 / 2, 2] :=
  by rfl

/-- Reported five-scale area-fraction simplex vector `(0.50, 0.04, 0.19, 0.11, 0.16)` from
Example 2. -/
noncomputable def example2ReportedAlpha : Convexity.StdSimplex ℝ (Fin 5) where
  weights := Finsupp.equivFunOnFinite.symm ![50 / 100, 4 / 100, 19 / 100, 11 / 100, 16 / 100]
  nonneg i := by fin_cases i <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp [Fin.sum_univ_five]
    norm_num

/-- Coordinate evaluation of `example2ReportedAlpha`. -/
@[simp, grind =]
theorem example2ReportedAlpha_weights (i : Fin 5) :
    example2ReportedAlpha.weights i =
      (![50 / 100, 4 / 100, 19 / 100, 11 / 100, 16 / 100] : Fin 5 → ℝ) i :=
  by rfl

/-- Reported five-scale area-fraction simplex vector `(0.56, 0.07, 0.15, 0.22, 0)` on the
truncated target vector from Example 2. -/
noncomputable def example2TruncatedReportedAlpha : Convexity.StdSimplex ℝ (Fin 5) where
  weights := Finsupp.equivFunOnFinite.symm ![56 / 100, 7 / 100, 15 / 100, 22 / 100, 0]
  nonneg i := by fin_cases i <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp [Fin.sum_univ_five]
    norm_num

/-- Coordinate evaluation of `example2TruncatedReportedAlpha`. -/
@[simp, grind =]
theorem example2TruncatedReportedAlpha_weights (i : Fin 5) :
    example2TruncatedReportedAlpha.weights i =
      (![56 / 100, 7 / 100, 15 / 100, 22 / 100, 0] : Fin 5 → ℝ) i :=
  by rfl

/-- Uniform unit collocation weights `ω l = 1`. -/
def unitCollocationWeights (L : ℕ) : Fin L → ℝ := fun _ ↦ 1

/-- Unfolding equation for `unitCollocationWeights`. -/
theorem unitCollocationWeights_def (L : ℕ) :
    unitCollocationWeights L = fun _ ↦ 1 :=
  by rfl

/-- Pointwise evaluation of `unitCollocationWeights`. -/
@[simp, grind =]
theorem unitCollocationWeights_apply (L : ℕ) (l : Fin L) :
    unitCollocationWeights L l = 1 :=
  by rfl

/-- Continuous logarithmic least-squares objective over domain `S`. -/
noncomputable def continuousLogObjective {K : ℕ} (a b m : ℝ) (s : Fin K → ℝ) (S : Set ℝ)
    (α : Convexity.StdSimplex ℝ (Fin K)) (A : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ∫ y in S, |Real.log (voronoiMixtureDensity a b s α y) - (A - m * Real.log y)| ^ 2

/-- Unfolding equation for `continuousLogObjective`. -/
theorem continuousLogObjective_def {K : ℕ} (a b m : ℝ) (s : Fin K → ℝ) (S : Set ℝ)
    (α : Convexity.StdSimplex ℝ (Fin K)) (A : ℝ) :
    continuousLogObjective a b m s S α A =
      (1 / 2 : ℝ) *
        ∫ y in S, |Real.log (voronoiMixtureDensity a b s α y) - (A - m * Real.log y)| ^ 2 :=
  by rfl

/-- Unconstrained optimal intercept for the continuous log-least-squares objective on `S`. -/
noncomputable def continuousUnconstrainedIntercept {K : ℕ} (a b m : ℝ) (s : Fin K → ℝ)
    (S : Set ℝ) (α : Convexity.StdSimplex ℝ (Fin K)) : ℝ :=
  (∫ y in S, Real.log (voronoiMixtureDensity a b s α y) + m * Real.log y) /
    MeasureTheory.volume.real S

/-- Unfolding equation for `continuousUnconstrainedIntercept`. -/
theorem continuousUnconstrainedIntercept_def {K : ℕ} (a b m : ℝ) (s : Fin K → ℝ)
    (S : Set ℝ) (α : Convexity.StdSimplex ℝ (Fin K)) :
    continuousUnconstrainedIntercept a b m s S α =
      (∫ y in S, Real.log (voronoiMixtureDensity a b s α y) + m * Real.log y) /
        MeasureTheory.volume.real S :=
  by rfl

/-- Constrained nonnegative optimal intercept for `continuousLogObjective` on `S`. -/
noncomputable def continuousOptimalIntercept {K : ℕ} (a b m : ℝ) (s : Fin K → ℝ)
    (S : Set ℝ) (α : Convexity.StdSimplex ℝ (Fin K)) : ℝ :=
  max 0 (continuousUnconstrainedIntercept a b m s S α)

/-- Unfolding equation for `continuousOptimalIntercept`. -/
theorem continuousOptimalIntercept_def {K : ℕ} (a b m : ℝ) (s : Fin K → ℝ)
    (S : Set ℝ) (α : Convexity.StdSimplex ℝ (Fin K)) :
    continuousOptimalIntercept a b m s S α =
      max 0 (continuousUnconstrainedIntercept a b m s S α) :=
  by rfl

/-- Global optimality predicate for the continuous log-least-squares problem on `S` over
`α : Convexity.StdSimplex ℝ (Fin K)` and `0 ≤ A`. -/
def IsGlobalContinuousMinimizer {K : ℕ} (a b m : ℝ) (s : Fin K → ℝ) (S : Set ℝ)
    (α : Convexity.StdSimplex ℝ (Fin K)) (A : ℝ) : Prop :=
  0 ≤ A ∧
    ∀ (α' : Convexity.StdSimplex ℝ (Fin K)) (A' : ℝ), 0 ≤ A' →
      continuousLogObjective a b m s S α A ≤ continuousLogObjective a b m s S α' A'

/-- Unfolding equation for `IsGlobalContinuousMinimizer`. -/
theorem isGlobalContinuousMinimizer_def {K : ℕ} (a b m : ℝ) (s : Fin K → ℝ) (S : Set ℝ)
    (α : Convexity.StdSimplex ℝ (Fin K)) (A : ℝ) :
    IsGlobalContinuousMinimizer a b m s S α A =
      (0 ≤ A ∧
        ∀ (α' : Convexity.StdSimplex ℝ (Fin K)) (A' : ℝ), 0 ≤ A' →
          continuousLogObjective a b m s S α A ≤ continuousLogObjective a b m s S α' A') :=
  by rfl

/-- Characterization of `IsGlobalContinuousMinimizer`. -/
@[simp, grind =]
theorem isGlobalContinuousMinimizer_iff {K : ℕ} {a b m : ℝ} {s : Fin K → ℝ} {S : Set ℝ}
    {α : Convexity.StdSimplex ℝ (Fin K)} {A : ℝ} :
    IsGlobalContinuousMinimizer a b m s S α A ↔
      0 ≤ A ∧
        ∀ (α' : Convexity.StdSimplex ℝ (Fin K)) (A' : ℝ), 0 ≤ A' →
          continuousLogObjective a b m s S α A ≤ continuousLogObjective a b m s S α' A' :=
  by exact Iff.rfl

/-- Global optimality predicate for the continuous log-least-squares problem on `S` over
`α : Convexity.StdSimplex ℝ (Fin K)` and unconstrained `A : ℝ`. -/
def IsUnconstrainedContinuousMinimizer {K : ℕ} (a b m : ℝ) (s : Fin K → ℝ) (S : Set ℝ)
    (α : Convexity.StdSimplex ℝ (Fin K)) (A : ℝ) : Prop :=
  ∀ (α' : Convexity.StdSimplex ℝ (Fin K)) (A' : ℝ),
    continuousLogObjective a b m s S α A ≤ continuousLogObjective a b m s S α' A'

/-- Unfolding equation for `IsUnconstrainedContinuousMinimizer`. -/
theorem isUnconstrainedContinuousMinimizer_def {K : ℕ} (a b m : ℝ) (s : Fin K → ℝ) (S : Set ℝ)
    (α : Convexity.StdSimplex ℝ (Fin K)) (A : ℝ) :
    IsUnconstrainedContinuousMinimizer a b m s S α A =
      (∀ (α' : Convexity.StdSimplex ℝ (Fin K)) (A' : ℝ),
        continuousLogObjective a b m s S α A ≤ continuousLogObjective a b m s S α' A') :=
  by rfl

/-- Characterization of `IsUnconstrainedContinuousMinimizer`. -/
@[simp, grind =]
theorem isUnconstrainedContinuousMinimizer_iff {K : ℕ} {a b m : ℝ} {s : Fin K → ℝ} {S : Set ℝ}
    {α : Convexity.StdSimplex ℝ (Fin K)} {A : ℝ} :
    IsUnconstrainedContinuousMinimizer a b m s S α A ↔
      ∀ (α' : Convexity.StdSimplex ℝ (Fin K)) (A' : ℝ),
        continuousLogObjective a b m s S α A ≤ continuousLogObjective a b m s S α' A' :=
  by exact Iff.rfl

/-- Weighted discrete nonlinear least-squares objective on target cell areas `y` and weights
`ω`. -/
noncomputable def discreteLogObjective {K L : ℕ} (a b m : ℝ) (s : Fin K → ℝ)
    (y ω : Fin L → ℝ) (α : Convexity.StdSimplex ℝ (Fin K)) (A : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ∑ l : Fin L,
      ω l * (Real.log (voronoiMixtureDensity a b s α (y l)) - (A - m * Real.log (y l))) ^ 2

/-- Unfolding equation for `discreteLogObjective`. -/
theorem discreteLogObjective_def {K L : ℕ} (a b m : ℝ) (s : Fin K → ℝ) (y ω : Fin L → ℝ)
    (α : Convexity.StdSimplex ℝ (Fin K)) (A : ℝ) :
    discreteLogObjective a b m s y ω α A =
      (1 / 2 : ℝ) *
        ∑ l : Fin L,
          ω l * (Real.log (voronoiMixtureDensity a b s α (y l)) - (A - m * Real.log (y l))) ^ 2 :=
  by rfl

/-- Global optimality predicate for the constrained discrete log-least-squares problem over
`α : Convexity.StdSimplex ℝ (Fin K)` and `0 ≤ A`. -/
def IsGlobalLeastSquaresMinimizer {K L : ℕ} (a b m : ℝ) (s : Fin K → ℝ) (y ω : Fin L → ℝ)
    (α : Convexity.StdSimplex ℝ (Fin K)) (A : ℝ) : Prop :=
  0 ≤ A ∧
    ∀ (α' : Convexity.StdSimplex ℝ (Fin K)) (A' : ℝ), 0 ≤ A' →
      discreteLogObjective a b m s y ω α A ≤ discreteLogObjective a b m s y ω α' A'

/-- Unfolding equation for `IsGlobalLeastSquaresMinimizer`. -/
theorem isGlobalLeastSquaresMinimizer_def {K L : ℕ} (a b m : ℝ) (s : Fin K → ℝ) (y ω : Fin L → ℝ)
    (α : Convexity.StdSimplex ℝ (Fin K)) (A : ℝ) :
    IsGlobalLeastSquaresMinimizer a b m s y ω α A =
      (0 ≤ A ∧
        ∀ (α' : Convexity.StdSimplex ℝ (Fin K)) (A' : ℝ), 0 ≤ A' →
          discreteLogObjective a b m s y ω α A ≤ discreteLogObjective a b m s y ω α' A') :=
  by rfl

/-- Characterization of `IsGlobalLeastSquaresMinimizer`. -/
@[simp, grind =]
theorem isGlobalLeastSquaresMinimizer_iff {K L : ℕ} {a b m : ℝ} {s : Fin K → ℝ}
    {y ω : Fin L → ℝ} {α : Convexity.StdSimplex ℝ (Fin K)} {A : ℝ} :
    IsGlobalLeastSquaresMinimizer a b m s y ω α A ↔
      0 ≤ A ∧
        ∀ (α' : Convexity.StdSimplex ℝ (Fin K)) (A' : ℝ), 0 ≤ A' →
          discreteLogObjective a b m s y ω α A ≤ discreteLogObjective a b m s y ω α' A' :=
  by exact Iff.rfl

/-- Global optimality predicate with `α : Convexity.StdSimplex ℝ (Fin K)` and `A : ℝ`
unconstrained. -/
def IsUnconstrainedLeastSquaresMinimizer {K L : ℕ} (a b m : ℝ) (s : Fin K → ℝ)
    (y ω : Fin L → ℝ) (α : Convexity.StdSimplex ℝ (Fin K)) (A : ℝ) : Prop :=
  ∀ (α' : Convexity.StdSimplex ℝ (Fin K)) (A' : ℝ),
    discreteLogObjective a b m s y ω α A ≤ discreteLogObjective a b m s y ω α' A'

/-- Unfolding equation for `IsUnconstrainedLeastSquaresMinimizer`. -/
theorem isUnconstrainedLeastSquaresMinimizer_def {K L : ℕ} (a b m : ℝ) (s : Fin K → ℝ)
    (y ω : Fin L → ℝ) (α : Convexity.StdSimplex ℝ (Fin K)) (A : ℝ) :
    IsUnconstrainedLeastSquaresMinimizer a b m s y ω α A =
      (∀ (α' : Convexity.StdSimplex ℝ (Fin K)) (A' : ℝ),
        discreteLogObjective a b m s y ω α A ≤ discreteLogObjective a b m s y ω α' A') :=
  by rfl

/-- Characterization of `IsUnconstrainedLeastSquaresMinimizer`. -/
@[simp, grind =]
theorem isUnconstrainedLeastSquaresMinimizer_iff {K L : ℕ} {a b m : ℝ} {s : Fin K → ℝ}
    {y ω : Fin L → ℝ} {α : Convexity.StdSimplex ℝ (Fin K)} {A : ℝ} :
    IsUnconstrainedLeastSquaresMinimizer a b m s y ω α A ↔
      ∀ (α' : Convexity.StdSimplex ℝ (Fin K)) (A' : ℝ),
        discreteLogObjective a b m s y ω α A ≤ discreteLogObjective a b m s y ω α' A' :=
  by exact Iff.rfl

/-- Closed-form unconstrained optimal logarithmic intercept `A` for fixed `α`. -/
noncomputable def unconstrainedIntercept {K L : ℕ} (a b m : ℝ) (s : Fin K → ℝ)
    (y ω : Fin L → ℝ) (α : Convexity.StdSimplex ℝ (Fin K)) : ℝ :=
  (∑ l : Fin L, ω l * (Real.log (voronoiMixtureDensity a b s α (y l)) + m * Real.log (y l))) /
    ∑ l : Fin L, ω l

/-- Unfolding equation for `unconstrainedIntercept`. -/
theorem unconstrainedIntercept_def {K L : ℕ} (a b m : ℝ) (s : Fin K → ℝ) (y ω : Fin L → ℝ)
    (α : Convexity.StdSimplex ℝ (Fin K)) :
    unconstrainedIntercept a b m s y ω α =
      (∑ l : Fin L, ω l * (Real.log (voronoiMixtureDensity a b s α (y l)) + m * Real.log (y l))) /
        ∑ l : Fin L, ω l :=
  by rfl

/-- Closed-form nonnegatively constrained optimal logarithmic intercept
`max 0 (unconstrainedIntercept ...)`. -/
noncomputable def optimalIntercept {K L : ℕ} (a b m : ℝ) (s : Fin K → ℝ)
    (y ω : Fin L → ℝ) (α : Convexity.StdSimplex ℝ (Fin K)) : ℝ :=
  max 0 (unconstrainedIntercept a b m s y ω α)

/-- Unfolding equation for `optimalIntercept`. -/
theorem optimalIntercept_def {K L : ℕ} (a b m : ℝ) (s : Fin K → ℝ) (y ω : Fin L → ℝ)
    (α : Convexity.StdSimplex ℝ (Fin K)) :
    optimalIntercept a b m s y ω α = max 0 (unconstrainedIntercept a b m s y ω α) :=
  by rfl

end Papers.arxiv_2508_06630
