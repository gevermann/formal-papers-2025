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

public import Papers.arxiv_2508_06630.ScaledGamma

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Compact

/-!
# Continuous Log-Least-Squares Minimization for Power-Law Voronoi Mixtures

This module formalizes the continuous logarithmic least-squares minimization problem for matching
a scale-weighted Voronoi mixture density to a power-law cell-area distribution on
`Convexity.StdSimplex`, from Section 2 (`voronoi-size.tex` line 135) of Georg Stadler and
Gonzalo G. De Diego, *"A note on generating Voronoi cells with a given size distribution"*,
`arXiv:2508.06630v1`, under standard Lean axioms.

## Main declarations

* `continuousLogObjective_nonneg`, `continuousLogObjective_eq_sq`, and compact-interval
  integrability lemmas for `voronoiMixtureDensity` and the log-residual integrand.
* `continuousLogObjective_eq_unconstrainedIntercept_add_sq` and
  `continuousLogObjective_Icc_eq_unconstrainedIntercept_add_sq`: quadratic decomposition of
  `continuousLogObjective` in `A` around `continuousUnconstrainedIntercept`.
* `continuousLogObjective_Icc_unconstrainedIntercept_le`,
  `continuousLogObjective_Icc_optimalIntercept_le`, and the `.intercept_eq_*` characterizations for
  `IsGlobalContinuousMinimizer` and `IsUnconstrainedContinuousMinimizer`.
* Dominated-convergence continuity on `Convexity.StdSimplex ℝ (Fin K)` and Weierstrass global
  minimizer existence (`exists_isGlobalContinuousMinimizer_Icc`,
  `exists_isUnconstrainedContinuousMinimizer_Icc`, `exists_example1_continuousGlobalMinimizer`).
-/

public section

namespace Papers.arxiv_2508_06630

/-! ### Section 1: Basic Objective Properties and Compact-Interval Integrability -/

/-- `continuousLogObjective` is always nonnegative. -/
theorem continuousLogObjective_nonneg {K : ℕ} (a b m : ℝ) (s : Fin K → ℝ) (S : Set ℝ)
    (α : Convexity.StdSimplex ℝ (Fin K)) (A : ℝ) :
    0 ≤ continuousLogObjective a b m s S α A := by
  rw [continuousLogObjective_def]
  exact mul_nonneg (by norm_num) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)

/-- Rewrites `continuousLogObjective` without the absolute value inside the squared residual. -/
theorem continuousLogObjective_eq_sq {K : ℕ} (a b m : ℝ) (s : Fin K → ℝ) (S : Set ℝ)
    (α : Convexity.StdSimplex ℝ (Fin K)) (A : ℝ) :
    continuousLogObjective a b m s S α A =
      (1 / 2 : ℝ) *
        ∫ y in S, (Real.log (voronoiMixtureDensity a b s α y) - (A - m * Real.log y)) ^ 2 := by
  rw [continuousLogObjective_def]
  congr 1
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ sq_abs _)

/-- For `a, b > 0` and `s i > 0`, `y ↦ log (voronoiMixtureDensity a b s α y)` is continuous on
`(0, ∞)`. -/
theorem continuousOn_log_voronoiMixtureDensity_Ioi {K : ℕ} {a b : ℝ} {s : Fin K → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : ∀ i, 0 < s i)
    (α : Convexity.StdSimplex ℝ (Fin K)) :
    ContinuousOn (fun y ↦ Real.log (voronoiMixtureDensity a b s α y)) (Set.Ioi 0) :=
  (continuousOn_voronoiMixtureDensity_Ioi a b s α).log fun _ hy ↦
    (voronoiMixtureDensity_pos ha hb hs α hy).ne'

/-- On `(0, ∞)`, the squared log-residual integrand
`y ↦ (log (voronoiMixtureDensity a b s α y) - (A - m * log y)) ^ 2` is continuous. -/
theorem continuousOn_continuousLogIntegrand_Ioi {K : ℕ} {a b : ℝ} (m : ℝ) {s : Fin K → ℝ}
    (A : ℝ) (ha : 0 < a) (hb : 0 < b) (hs : ∀ i, 0 < s i)
    (α : Convexity.StdSimplex ℝ (Fin K)) :
    ContinuousOn
      (fun y ↦ (Real.log (voronoiMixtureDensity a b s α y) - (A - m * Real.log y)) ^ 2)
      (Set.Ioi 0) := by
  refine ContinuousOn.pow (ContinuousOn.sub ?_ ?_) 2
  · exact continuousOn_log_voronoiMixtureDensity_Ioi ha hb hs α
  · exact continuousOn_const.sub
      (continuousOn_const.mul (continuousOn_id.log fun _ (hy : 0 < _) ↦ hy.ne'))

/-- On `[yMin, yMax]` with `0 < yMin`, the squared log-residual integrand is integrable. -/
theorem integrableOn_continuousLogIntegrand_Icc {K : ℕ} {a b : ℝ} (m : ℝ) {s : Fin K → ℝ}
    (A : ℝ) {yMin yMax : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : ∀ i, 0 < s i)
    (α : Convexity.StdSimplex ℝ (Fin K)) (hyMin : 0 < yMin) :
    MeasureTheory.IntegrableOn
      (fun y ↦ (Real.log (voronoiMixtureDensity a b s α y) - (A - m * Real.log y)) ^ 2)
      (Set.Icc yMin yMax) := by
  have hsub : Set.Icc yMin yMax ⊆ Set.Ioi 0 := fun _ hy ↦ lt_of_lt_of_le hyMin hy.1
  exact ((continuousOn_continuousLogIntegrand_Ioi m A ha hb hs α).mono hsub).integrableOn_Icc

/-- On `[yMin, yMax]` with `0 < yMin`, `y ↦ log (voronoiMixtureDensity a b s α y) + m * log y`
is integrable. -/
theorem integrableOn_continuousLogLinearTerm_Icc {K : ℕ} {a b : ℝ} (m : ℝ) {s : Fin K → ℝ}
    {yMin yMax : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : ∀ i, 0 < s i)
    (α : Convexity.StdSimplex ℝ (Fin K)) (hyMin : 0 < yMin) :
    MeasureTheory.IntegrableOn
      (fun y ↦ Real.log (voronoiMixtureDensity a b s α y) + m * Real.log y)
      (Set.Icc yMin yMax) := by
  have hsub : Set.Icc yMin yMax ⊆ Set.Ioi 0 := fun _ hy ↦ lt_of_lt_of_le hyMin hy.1
  have hcont : ContinuousOn
      (fun y ↦ Real.log (voronoiMixtureDensity a b s α y) + m * Real.log y) (Set.Ioi 0) :=
    (continuousOn_log_voronoiMixtureDensity_Ioi ha hb hs α).add
      (continuousOn_const.mul (continuousOn_id.log fun _ (hy : 0 < _) ↦ hy.ne'))
  exact (hcont.mono hsub).integrableOn_Icc

private theorem integrableOn_sq_continuousLogLinearTerm_Icc {K : ℕ} {a b : ℝ} (m : ℝ)
    {s : Fin K → ℝ} {yMin yMax : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : ∀ i, 0 < s i)
    (α : Convexity.StdSimplex ℝ (Fin K)) (hyMin : 0 < yMin) :
    MeasureTheory.IntegrableOn
      (fun y ↦ (Real.log (voronoiMixtureDensity a b s α y) + m * Real.log y) ^ 2)
      (Set.Icc yMin yMax) := by
  have hcongr :
      (fun y ↦ (Real.log (voronoiMixtureDensity a b s α y) - (0 - m * Real.log y)) ^ 2) =
        fun y ↦ (Real.log (voronoiMixtureDensity a b s α y) + m * Real.log y) ^ 2 := by
    ext y; ring
  rw [← hcongr]
  exact integrableOn_continuousLogIntegrand_Icc m 0 ha hb hs α hyMin

/-! ### Section 2: Quadratic Decomposition in `A` and Optimal Intercepts -/

/-- `continuousOptimalIntercept` is always nonnegative. -/
theorem continuousOptimalIntercept_nonneg {K : ℕ} (a b m : ℝ) (s : Fin K → ℝ) (S : Set ℝ)
    (α : Convexity.StdSimplex ℝ (Fin K)) :
    0 ≤ continuousOptimalIntercept a b m s S α := by
  rw [continuousOptimalIntercept_def]
  exact le_max_left (0 : ℝ) _

/-- Exact quadratic decomposition in `A` around `continuousUnconstrainedIntercept` on a measurable
domain `S` with `volume S ≠ ⊤`, `0 < volume.real S`, and integrable linear/quadratic terms. -/
theorem continuousLogObjective_eq_unconstrainedIntercept_add_sq {K : ℕ} {a b m : ℝ}
    {s : Fin K → ℝ} {S : Set ℝ} (α : Convexity.StdSimplex ℝ (Fin K)) (A : ℝ)
    (hS_meas : MeasurableSet S) (hS_top : MeasureTheory.volume S ≠ ⊤)
    (hS_pos : 0 < MeasureTheory.volume.real S)
    (hint₁ : MeasureTheory.IntegrableOn
      (fun y ↦ Real.log (voronoiMixtureDensity a b s α y) + m * Real.log y) S)
    (hint₂ : MeasureTheory.IntegrableOn
      (fun y ↦ (Real.log (voronoiMixtureDensity a b s α y) + m * Real.log y) ^ 2) S) :
    continuousLogObjective a b m s S α A =
      continuousLogObjective a b m s S α (continuousUnconstrainedIntercept a b m s S α) +
        (1 / 2 : ℝ) * MeasureTheory.volume.real S *
          (A - continuousUnconstrainedIntercept a b m s S α) ^ 2 := by
  set u := continuousUnconstrainedIntercept a b m s S α
  set W := MeasureTheory.volume.real S
  set r : ℝ → ℝ := fun y ↦ Real.log (voronoiMixtureDensity a b s α y) + m * Real.log y
  have hWu : W * u = ∫ y in S, r y := by
    have hu_def : u = (∫ y in S, r y) / W :=
      continuousUnconstrainedIntercept_def a b m s S α
    rw [hu_def]
    exact mul_div_cancel₀ _ hS_pos.ne'
  have hint_expand : ∀ c : ℝ,
      ∫ y in S, (r y - c) ^ 2 = (∫ y in S, r y ^ 2) - 2 * c * (∫ y in S, r y) + W * c ^ 2 := by
    intro c
    have hr1 : MeasureTheory.IntegrableOn r S := hint₁
    have hr2 : MeasureTheory.IntegrableOn (fun y ↦ r y ^ 2) S := hint₂
    have hfun : (fun y ↦ (r y - c) ^ 2) = fun y ↦ (r y ^ 2 - (2 * c) * r y) + c ^ 2 := by
      ext y; ring
    have h12 : MeasureTheory.IntegrableOn (fun y ↦ r y ^ 2 - (2 * c) * r y) S :=
      MeasureTheory.Integrable.sub' hr2 (hr1.const_mul (2 * c))
    rw [hfun, MeasureTheory.integral_add h12 (MeasureTheory.integrableOn_const hS_top),
      MeasureTheory.integral_sub hr2 (hr1.const_mul (2 * c)),
      MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_const, smul_eq_mul]
  have hobj_eq : ∀ c : ℝ,
      continuousLogObjective a b m s S α c = (1 / 2 : ℝ) * ∫ y in S, (r y - c) ^ 2 := fun c ↦ by
    rw [continuousLogObjective_eq_sq]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun hS_meas fun y _ ↦ ?_
    dsimp only [r]; ring_nf
  rw [hobj_eq A, hobj_eq u, hint_expand A, hint_expand u, ← hWu]
  ring

private theorem volume_Icc_ne_top (yMin yMax : ℝ) :
    MeasureTheory.volume (Set.Icc yMin yMax) ≠ ⊤ := by
  rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top

private theorem volume_real_Icc_pos {yMin yMax : ℝ} (hy : yMin < yMax) :
    0 < MeasureTheory.volume.real (Set.Icc yMin yMax) := by
  rw [MeasureTheory.Measure.real_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hy.le)]
  linarith

/-- Exact quadratic decomposition of `continuousLogObjective` on `[yMin, yMax]` around
`continuousUnconstrainedIntercept`. -/
theorem continuousLogObjective_Icc_eq_unconstrainedIntercept_add_sq {K : ℕ} {a b : ℝ} (m : ℝ)
    {s : Fin K → ℝ} {yMin yMax : ℝ} (hyMin : 0 < yMin) (hy : yMin < yMax) (ha : 0 < a)
    (hb : 0 < b) (hs : ∀ i, 0 < s i) (α : Convexity.StdSimplex ℝ (Fin K)) (A : ℝ) :
    continuousLogObjective a b m s (Set.Icc yMin yMax) α A =
      continuousLogObjective a b m s (Set.Icc yMin yMax) α
          (continuousUnconstrainedIntercept a b m s (Set.Icc yMin yMax) α) +
        (1 / 2 : ℝ) * MeasureTheory.volume.real (Set.Icc yMin yMax) *
          (A - continuousUnconstrainedIntercept a b m s (Set.Icc yMin yMax) α) ^ 2 :=
  continuousLogObjective_eq_unconstrainedIntercept_add_sq α A measurableSet_Icc
    (volume_Icc_ne_top yMin yMax) (volume_real_Icc_pos hy)
    (integrableOn_continuousLogLinearTerm_Icc m ha hb hs α hyMin)
    (integrableOn_sq_continuousLogLinearTerm_Icc m ha hb hs α hyMin)

/-- For fixed `α`, `continuousUnconstrainedIntercept` minimizes `continuousLogObjective` on
`[yMin, yMax]` over all `A : ℝ`. -/
theorem continuousLogObjective_Icc_unconstrainedIntercept_le {K : ℕ} {a b : ℝ} (m : ℝ)
    {s : Fin K → ℝ} {yMin yMax : ℝ} (hyMin : 0 < yMin) (hy : yMin < yMax) (ha : 0 < a)
    (hb : 0 < b) (hs : ∀ i, 0 < s i) (α : Convexity.StdSimplex ℝ (Fin K)) (A : ℝ) :
    continuousLogObjective a b m s (Set.Icc yMin yMax) α
        (continuousUnconstrainedIntercept a b m s (Set.Icc yMin yMax) α) ≤
      continuousLogObjective a b m s (Set.Icc yMin yMax) α A := by
  rw [continuousLogObjective_Icc_eq_unconstrainedIntercept_add_sq m hyMin hy ha hb hs α A]
  have hterm : 0 ≤ (1 / 2 : ℝ) * MeasureTheory.volume.real (Set.Icc yMin yMax) *
      (A - continuousUnconstrainedIntercept a b m s (Set.Icc yMin yMax) α) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) MeasureTheory.measureReal_nonneg) (sq_nonneg _)
  linarith

/-- Characterization of equality at `continuousUnconstrainedIntercept` on `[yMin, yMax]`. -/
theorem continuousLogObjective_Icc_unconstrainedIntercept_iff {K : ℕ} {a b : ℝ} (m : ℝ)
    {s : Fin K → ℝ} {yMin yMax : ℝ} (hyMin : 0 < yMin) (hy : yMin < yMax) (ha : 0 < a)
    (hb : 0 < b) (hs : ∀ i, 0 < s i) (α : Convexity.StdSimplex ℝ (Fin K)) (A : ℝ) :
    continuousLogObjective a b m s (Set.Icc yMin yMax) α A =
        continuousLogObjective a b m s (Set.Icc yMin yMax) α
          (continuousUnconstrainedIntercept a b m s (Set.Icc yMin yMax) α) ↔
      A = continuousUnconstrainedIntercept a b m s (Set.Icc yMin yMax) α := by
  rw [continuousLogObjective_Icc_eq_unconstrainedIntercept_add_sq m hyMin hy ha hb hs α A]
  have hW_pos : 0 < MeasureTheory.volume.real (Set.Icc yMin yMax) := volume_real_Icc_pos hy
  have hcoef : (1 / 2 : ℝ) * MeasureTheory.volume.real (Set.Icc yMin yMax) ≠ 0 := by positivity
  rw [add_eq_left, mul_eq_zero]
  simp only [hcoef, false_or, sq_eq_zero_iff, sub_eq_zero]

/-- For fixed `α`, `continuousOptimalIntercept` minimizes `continuousLogObjective` on
`[yMin, yMax]` over all `A ≥ 0`. -/
theorem continuousLogObjective_Icc_optimalIntercept_le {K : ℕ} {a b : ℝ} (m : ℝ)
    {s : Fin K → ℝ} {yMin yMax : ℝ} (hyMin : 0 < yMin) (hy : yMin < yMax) (ha : 0 < a)
    (hb : 0 < b) (hs : ∀ i, 0 < s i) (α : Convexity.StdSimplex ℝ (Fin K)) {A : ℝ}
    (hA : 0 ≤ A) :
    continuousLogObjective a b m s (Set.Icc yMin yMax) α
        (continuousOptimalIntercept a b m s (Set.Icc yMin yMax) α) ≤
      continuousLogObjective a b m s (Set.Icc yMin yMax) α A := by
  rw [continuousLogObjective_Icc_eq_unconstrainedIntercept_add_sq m hyMin hy ha hb hs α
      (continuousOptimalIntercept a b m s (Set.Icc yMin yMax) α),
    continuousLogObjective_Icc_eq_unconstrainedIntercept_add_sq m hyMin hy ha hb hs α A,
    continuousOptimalIntercept_def]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (by norm_num) MeasureTheory.measureReal_nonneg)) _
  by_cases hu : 0 ≤ continuousUnconstrainedIntercept a b m s (Set.Icc yMin yMax) α
  · rw [max_eq_right hu, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
  · push Not at hu; rw [max_eq_left hu.le]; nlinarith

/-- Among `A ≥ 0`, `continuousLogObjective` on `[yMin, yMax]` equals its constrained minimum if and
only if `A = continuousOptimalIntercept a b m s (Set.Icc yMin yMax) α`. -/
theorem continuousLogObjective_Icc_optimalIntercept_iff {K : ℕ} {a b : ℝ} (m : ℝ)
    {s : Fin K → ℝ} {yMin yMax : ℝ} (hyMin : 0 < yMin) (hy : yMin < yMax) (ha : 0 < a)
    (hb : 0 < b) (hs : ∀ i, 0 < s i) (α : Convexity.StdSimplex ℝ (Fin K)) {A : ℝ}
    (hA : 0 ≤ A) :
    continuousLogObjective a b m s (Set.Icc yMin yMax) α A =
        continuousLogObjective a b m s (Set.Icc yMin yMax) α
          (continuousOptimalIntercept a b m s (Set.Icc yMin yMax) α) ↔
      A = continuousOptimalIntercept a b m s (Set.Icc yMin yMax) α := by
  rw [continuousLogObjective_Icc_eq_unconstrainedIntercept_add_sq m hyMin hy ha hb hs α A,
    continuousLogObjective_Icc_eq_unconstrainedIntercept_add_sq m hyMin hy ha hb hs α
      (continuousOptimalIntercept a b m s (Set.Icc yMin yMax) α),
    continuousOptimalIntercept_def]
  have hW_pos : 0 < (1 / 2 : ℝ) * MeasureTheory.volume.real (Set.Icc yMin yMax) :=
    mul_pos (by norm_num) (volume_real_Icc_pos hy)
  rw [add_right_inj, mul_right_inj' hW_pos.ne']
  by_cases hu : 0 ≤ continuousUnconstrainedIntercept a b m s (Set.Icc yMin yMax) α
  · rw [max_eq_right hu, sub_self, zero_pow two_ne_zero, sq_eq_zero_iff, sub_eq_zero]
  · push Not at hu; rw [max_eq_left hu.le]
    have hfactor :
        (A - continuousUnconstrainedIntercept a b m s (Set.Icc yMin yMax) α) ^ 2 =
            (0 - continuousUnconstrainedIntercept a b m s (Set.Icc yMin yMax) α) ^ 2 ↔
          A * (A - 2 * continuousUnconstrainedIntercept a b m s (Set.Icc yMin yMax) α) = 0 :=
      ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    have hpos : A - 2 * continuousUnconstrainedIntercept a b m s (Set.Icc yMin yMax) α ≠ 0 := by
      linarith
    rw [hfactor, mul_eq_zero]; simp [hpos]

/-- Any global constrained continuous minimizer `(α, A)` on `[yMin, yMax]` satisfies
`A = continuousOptimalIntercept a b m s (Set.Icc yMin yMax) α`. -/
theorem IsGlobalContinuousMinimizer.intercept_eq_optimalIntercept_Icc {K : ℕ} {a b m : ℝ}
    {s : Fin K → ℝ} {yMin yMax : ℝ} {α : Convexity.StdSimplex ℝ (Fin K)} {A : ℝ}
    (hyMin : 0 < yMin) (hy : yMin < yMax) (ha : 0 < a) (hb : 0 < b) (hs : ∀ i, 0 < s i)
    (hmin : IsGlobalContinuousMinimizer a b m s (Set.Icc yMin yMax) α A) :
    A = continuousOptimalIntercept a b m s (Set.Icc yMin yMax) α := by
  rw [isGlobalContinuousMinimizer_iff] at hmin
  have hle₁ := hmin.2 α (continuousOptimalIntercept a b m s (Set.Icc yMin yMax) α)
    (continuousOptimalIntercept_nonneg a b m s (Set.Icc yMin yMax) α)
  have hle₂ := continuousLogObjective_Icc_optimalIntercept_le m hyMin hy ha hb hs α hmin.1
  exact (continuousLogObjective_Icc_optimalIntercept_iff m hyMin hy ha hb hs α hmin.1).mp
    (le_antisymm hle₁ hle₂)

/-- Any unconstrained continuous minimizer `(α, A)` on `[yMin, yMax]` satisfies
`A = continuousUnconstrainedIntercept a b m s (Set.Icc yMin yMax) α`. -/
theorem IsUnconstrainedContinuousMinimizer.intercept_eq_unconstrainedIntercept_Icc {K : ℕ}
    {a b m : ℝ} {s : Fin K → ℝ} {yMin yMax : ℝ} {α : Convexity.StdSimplex ℝ (Fin K)} {A : ℝ}
    (hyMin : 0 < yMin) (hy : yMin < yMax) (ha : 0 < a) (hb : 0 < b) (hs : ∀ i, 0 < s i)
    (hmin : IsUnconstrainedContinuousMinimizer a b m s (Set.Icc yMin yMax) α A) :
    A = continuousUnconstrainedIntercept a b m s (Set.Icc yMin yMax) α := by
  rw [isUnconstrainedContinuousMinimizer_iff] at hmin
  have hle₁ := hmin α (continuousUnconstrainedIntercept a b m s (Set.Icc yMin yMax) α)
  have hle₂ := continuousLogObjective_Icc_unconstrainedIntercept_le m hyMin hy ha hb hs α A
  exact (continuousLogObjective_Icc_unconstrainedIntercept_iff m hyMin hy ha hb hs α A).mp
    (le_antisymm hle₁ hle₂)

/-! ### Section 3: Simplex Continuity via Dominated Convergence and Existence -/

private theorem stdSimplex_pos_dim {K : ℕ} (α : Convexity.StdSimplex ℝ (Fin K)) : 0 < K := by
  by_contra hK
  have hK0 : K = 0 := Nat.eq_zero_of_not_pos hK; subst hK0
  have hsum : ∑ i : Fin 0, α.weights i = 0 := by simp
  linarith [α.total_of_fintype]

private theorem abs_log_le_max_abs {lo x hi : ℝ} (hlo_pos : 0 < lo) (hlo : lo ≤ x)
    (hhi : x ≤ hi) : |Real.log x| ≤ max |Real.log lo| |Real.log hi| := by
  have hx_pos : 0 < x := lt_of_lt_of_le hlo_pos hlo
  rw [abs_le]
  exact ⟨by linarith [Real.log_le_log hlo_pos hlo, neg_abs_le (Real.log lo),
      le_max_left |Real.log lo| |Real.log hi|],
    by linarith [Real.log_le_log hx_pos hhi, le_abs_self (Real.log hi),
      le_max_right |Real.log lo| |Real.log hi|]⟩

private theorem exists_uniform_voronoiMixtureDensity_bounds {K : ℕ} {a b : ℝ} {s : Fin K → ℝ}
    {yMin yMax : ℝ} (hK : 0 < K) (hyMin : 0 < yMin) (hy : yMin ≤ yMax) (ha : 0 < a)
    (hb : 0 < b) (hs : ∀ i, 0 < s i) :
    ∃ mLow MHigh : ℝ, 0 < mLow ∧ mLow ≤ MHigh ∧
      ∀ (α : Convexity.StdSimplex ℝ (Fin K)) (y : ℝ), y ∈ Set.Icc yMin yMax →
        mLow ≤ voronoiMixtureDensity a b s α y ∧ voronoiMixtureDensity a b s α y ≤ MHigh := by
  have hsub : Set.Icc yMin yMax ⊆ Set.Ioi 0 := fun _ h ↦ lt_of_lt_of_le hyMin h.1
  have hne : (Set.Icc yMin yMax).Nonempty := ⟨yMin, le_rfl, hy⟩
  have hcont : ∀ i : Fin K,
      ContinuousOn (fun y ↦ (1 / s i) * scaledVoronoiGammaPDF a b (s i) y) (Set.Icc yMin yMax) :=
    fun i ↦ continuousOn_const.mul ((continuousOn_scaledVoronoiGammaPDF_Ioi a b (s i)).mono hsub)
  choose yLow hyLow hLow using fun i ↦ isCompact_Icc.exists_isMinOn hne (hcont i)
  choose yHigh hyHigh hHigh using fun i ↦ isCompact_Icc.exists_isMaxOn hne (hcont i)
  let gLow : Fin K → ℝ := fun i ↦ (1 / s i) * scaledVoronoiGammaPDF a b (s i) (yLow i)
  let gHigh : Fin K → ℝ := fun i ↦ (1 / s i) * scaledVoronoiGammaPDF a b (s i) (yHigh i)
  have hne_fin : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  let mLow : ℝ := Finset.univ.inf' hne_fin gLow
  let MHigh : ℝ := Finset.univ.sup' hne_fin gHigh
  obtain ⟨iMin, -, hiMin⟩ := Finset.exists_mem_eq_inf' hne_fin gLow
  have hmLow_pos : 0 < mLow := by
    have hmLow_eq : mLow = gLow iMin := hiMin
    rw [hmLow_eq]
    exact mul_pos (one_div_pos.mpr (hs iMin))
      (scaledVoronoiGammaPDF_pos ha hb (hs iMin) (hsub (hyLow iMin)))
  have hmLow_le : mLow ≤ MHigh := by
    have i₀ : Fin K := ⟨0, hK⟩
    exact (Finset.inf'_le gLow (Finset.mem_univ i₀)).trans
      ((hLow i₀ (hyHigh i₀)).trans (Finset.le_sup' gHigh (Finset.mem_univ i₀)))
  refine ⟨mLow, MHigh, hmLow_pos, hmLow_le, fun α y hy_mem ↦ ⟨?_, ?_⟩⟩
  · rw [voronoiMixtureDensity_def]
    calc mLow = ∑ i : Fin K, α.weights i * mLow := by
          rw [← Finset.sum_mul, α.total_of_fintype, one_mul]
      _ ≤ ∑ i : Fin K, α.weights i * ((1 / s i) * scaledVoronoiGammaPDF a b (s i) y) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            ((Finset.inf'_le gLow (Finset.mem_univ i)).trans (hLow i hy_mem)) (α.weights_nonneg i)
      _ = ∑ i : Fin K, (α.weights i / s i) * scaledVoronoiGammaPDF a b (s i) y :=
          Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [voronoiMixtureDensity_def]
    calc ∑ i : Fin K, (α.weights i / s i) * scaledVoronoiGammaPDF a b (s i) y
        = ∑ i : Fin K, α.weights i * ((1 / s i) * scaledVoronoiGammaPDF a b (s i) y) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i : Fin K, α.weights i * MHigh :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            ((hHigh i hy_mem).trans (Finset.le_sup' gHigh (Finset.mem_univ i)))
            (α.weights_nonneg i)
      _ = MHigh := by rw [← Finset.sum_mul, α.total_of_fintype, one_mul]

private theorem exists_uniform_log_voronoiMixtureDensity_bound {K : ℕ} {a b : ℝ} {s : Fin K → ℝ}
    {yMin yMax : ℝ} (hK : 0 < K) (hyMin : 0 < yMin) (hy : yMin ≤ yMax) (ha : 0 < a)
    (hb : 0 < b) (hs : ∀ i, 0 < s i) :
    ∃ C : ℝ, ∀ (α : Convexity.StdSimplex ℝ (Fin K)) (y : ℝ), y ∈ Set.Icc yMin yMax →
      |Real.log (voronoiMixtureDensity a b s α y)| ≤ C := by
  obtain ⟨mLow, MHigh, hmLow_pos, _, hbnd⟩ :=
    exists_uniform_voronoiMixtureDensity_bounds hK hyMin hy ha hb hs
  exact ⟨max |Real.log mLow| |Real.log MHigh|, fun α y hy_mem ↦
    abs_log_le_max_abs hmLow_pos (hbnd α y hy_mem).1 (hbnd α y hy_mem).2⟩

private theorem firstCountableTopology_stdSimplex (K : ℕ) :
    FirstCountableTopology (Convexity.StdSimplex ℝ (Fin K)) :=
  (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin K)).firstCountableTopology

private theorem empty_stdSimplex_continuous {K : ℕ} (hK : K = 0) {T : Type*} [TopologicalSpace T]
    (f : Convexity.StdSimplex ℝ (Fin K) → T) : Continuous f := by
  subst hK; rw [continuous_iff_continuousAt]; intro α
  exact False.elim (Nat.lt_irrefl 0 (stdSimplex_pos_dim α))

/-- For `a, b > 0`, `s i > 0`, and `y₀ > 0`, `α ↦ log (voronoiMixtureDensity a b s α y₀)` is
continuous on `Convexity.StdSimplex ℝ (Fin K)`. -/
@[fun_prop]
theorem continuous_log_voronoiMixtureDensity_left {K : ℕ} {a b : ℝ} {s : Fin K → ℝ} {y₀ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : ∀ i, 0 < s i) (hy₀ : 0 < y₀) :
    Continuous
      (fun α : Convexity.StdSimplex ℝ (Fin K) ↦ Real.log (voronoiMixtureDensity a b s α y₀)) :=
  (continuous_voronoiMixtureDensity_left a b s y₀).log fun α ↦
    (voronoiMixtureDensity_pos ha hb hs α hy₀).ne'

/-- Continuity of `α ↦ continuousUnconstrainedIntercept a b m s (Set.Icc yMin yMax) α` on
`Convexity.StdSimplex ℝ (Fin K)`. -/
theorem continuous_continuousUnconstrainedIntercept_Icc {K : ℕ} {a b : ℝ} (m : ℝ)
    {s : Fin K → ℝ} {yMin yMax : ℝ} (hyMin : 0 < yMin) (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ i, 0 < s i) :
    Continuous
      (fun α : Convexity.StdSimplex ℝ (Fin K) ↦
        continuousUnconstrainedIntercept a b m s (Set.Icc yMin yMax) α) := by
  by_cases hK : 0 < K
  · by_cases hy : yMin ≤ yMax
    · have := firstCountableTopology_stdSimplex K
      obtain ⟨C, hC⟩ := exists_uniform_log_voronoiMixtureDensity_bound hK hyMin hy ha hb hs
      let C₁ : ℝ := |m| * max |Real.log yMin| |Real.log yMax|
      have hsub : Set.Icc yMin yMax ⊆ Set.Ioi 0 := fun _ h ↦ lt_of_lt_of_le hyMin h.1
      have hint_cont : Continuous (fun α : Convexity.StdSimplex ℝ (Fin K) ↦
          ∫ y in Set.Icc yMin yMax,
            Real.log (voronoiMixtureDensity a b s α y) + m * Real.log y) := by
        refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ C + C₁)
          (fun α ↦ (integrableOn_continuousLogLinearTerm_Icc m ha hb hs α hyMin).1)
          (fun α ↦ ?_) (MeasureTheory.integrableOn_const (volume_Icc_ne_top yMin yMax)) ?_
        · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with y hy_mem
          have hm : |m * Real.log y| ≤ C₁ := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_log_le_max_abs hyMin hy_mem.1 hy_mem.2)
              (abs_nonneg m)
          rw [Real.norm_eq_abs]; exact (abs_add_le _ _).trans (add_le_add (hC α y hy_mem) hm)
        · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with y hy_mem
          exact (continuous_log_voronoiMixtureDensity_left ha hb hs (hsub hy_mem)).add
            continuous_const
      simp_rw [continuousUnconstrainedIntercept_def]; exact hint_cont.div_const _
    · have hconst : (fun α : Convexity.StdSimplex ℝ (Fin K) ↦
          continuousUnconstrainedIntercept a b m s (Set.Icc yMin yMax) α) = fun _ ↦ 0 := by
        ext α; simp [continuousUnconstrainedIntercept_def, Set.Icc_eq_empty_of_lt (not_le.mp hy)]
      rw [hconst]; exact continuous_const
  · exact empty_stdSimplex_continuous (Nat.eq_zero_of_not_pos hK) _

/-- Continuity of `α ↦ continuousOptimalIntercept a b m s (Set.Icc yMin yMax) α` on
`Convexity.StdSimplex ℝ (Fin K)`. -/
theorem continuous_continuousOptimalIntercept_Icc {K : ℕ} {a b : ℝ} (m : ℝ)
    {s : Fin K → ℝ} {yMin yMax : ℝ} (hyMin : 0 < yMin) (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ i, 0 < s i) :
    Continuous
      (fun α : Convexity.StdSimplex ℝ (Fin K) ↦
        continuousOptimalIntercept a b m s (Set.Icc yMin yMax) α) := by
  simp_rw [continuousOptimalIntercept_def]
  exact continuous_const.max (continuous_continuousUnconstrainedIntercept_Icc m hyMin ha hb hs)

/-- For any continuous intercept map `A_fn` on `Convexity.StdSimplex ℝ (Fin K)`,
`α ↦ continuousLogObjective a b m s (Set.Icc yMin yMax) α (A_fn α)` is continuous. -/
theorem continuous_continuousLogObjective_Icc_comp {K : ℕ} {a b : ℝ} (m : ℝ)
    {s : Fin K → ℝ} {yMin yMax : ℝ}
    {A_fn : Convexity.StdSimplex ℝ (Fin K) → ℝ} (hyMin : 0 < yMin) (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ i, 0 < s i) (hA : Continuous A_fn) :
    Continuous
      (fun α : Convexity.StdSimplex ℝ (Fin K) ↦
        continuousLogObjective a b m s (Set.Icc yMin yMax) α (A_fn α)) := by
  by_cases hK : 0 < K
  · by_cases hy : yMin ≤ yMax
    · have := firstCountableTopology_stdSimplex K
      obtain ⟨CA, hCA⟩ : ∃ CA : ℝ, ∀ α : Convexity.StdSimplex ℝ (Fin K), |A_fn α| ≤ CA := by
        obtain ⟨b₀, hb₀⟩ := (isCompact_univ.image hA).isBounded.subset_closedBall (0 : ℝ)
        refine ⟨b₀, fun α ↦ ?_⟩
        simpa [Metric.mem_closedBall, Real.dist_eq] using
          hb₀ (Set.mem_image_of_mem A_fn (Set.mem_univ α))
      obtain ⟨C, hC⟩ := exists_uniform_log_voronoiMixtureDensity_bound hK hyMin hy ha hb hs
      let C₁ : ℝ := |m| * max |Real.log yMin| |Real.log yMax|
      have hsub : Set.Icc yMin yMax ⊆ Set.Ioi 0 := fun _ h ↦ lt_of_lt_of_le hyMin h.1
      have hint_cont : Continuous (fun α : Convexity.StdSimplex ℝ (Fin K) ↦
          ∫ y in Set.Icc yMin yMax,
            (Real.log (voronoiMixtureDensity a b s α y) - (A_fn α - m * Real.log y)) ^ 2) := by
        refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ (C + CA + C₁) ^ 2)
          (fun α ↦ (integrableOn_continuousLogIntegrand_Icc m (A_fn α) ha hb hs α hyMin).1)
          (fun α ↦ ?_) (MeasureTheory.integrableOn_const (volume_Icc_ne_top yMin yMax)) ?_
        · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with y hy_mem
          have hm : |m * Real.log y| ≤ C₁ := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_log_le_max_abs hyMin hy_mem.1 hy_mem.2)
              (abs_nonneg m)
          have hsub2 : |A_fn α - m * Real.log y| ≤ CA + C₁ :=
            (abs_sub (A_fn α) (m * Real.log y)).trans (add_le_add (hCA α) hm)
          have hlin : |Real.log (voronoiMixtureDensity a b s α y) - (A_fn α - m * Real.log y)| ≤
              C + CA + C₁ := by
            linarith [abs_sub (Real.log (voronoiMixtureDensity a b s α y))
              (A_fn α - m * Real.log y), hC α y hy_mem, hsub2]
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact sq_le_sq' (by linarith [(abs_le.mp hlin).1]) (abs_le.mp hlin).2
        · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with y hy_mem
          exact ((continuous_log_voronoiMixtureDensity_left ha hb hs (hsub hy_mem)).sub
            (hA.sub continuous_const)).pow 2
      have heq : (fun α : Convexity.StdSimplex ℝ (Fin K) ↦
            continuousLogObjective a b m s (Set.Icc yMin yMax) α (A_fn α)) =
          fun α ↦ (1 / 2 : ℝ) * ∫ y in Set.Icc yMin yMax,
            (Real.log (voronoiMixtureDensity a b s α y) - (A_fn α - m * Real.log y)) ^ 2 :=
        funext fun α ↦ continuousLogObjective_eq_sq a b m s (Set.Icc yMin yMax) α (A_fn α)
      rw [heq]; exact continuous_const.mul hint_cont
    · have hconst : (fun α : Convexity.StdSimplex ℝ (Fin K) ↦
            continuousLogObjective a b m s (Set.Icc yMin yMax) α (A_fn α)) = fun _ ↦ 0 := by
        ext α; simp [continuousLogObjective_def, Set.Icc_eq_empty_of_lt (not_le.mp hy)]
      rw [hconst]; exact continuous_const
  · exact empty_stdSimplex_continuous (Nat.eq_zero_of_not_pos hK) _

/-- Continuity of `α ↦ continuousLogObjective a b m s (Set.Icc yMin yMax) α
(continuousOptimalIntercept ...)` on `Convexity.StdSimplex ℝ (Fin K)`. -/
theorem continuous_continuousLogObjective_Icc_optimalIntercept {K : ℕ} {a b : ℝ} (m : ℝ)
    {s : Fin K → ℝ} {yMin yMax : ℝ} (hyMin : 0 < yMin) (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ i, 0 < s i) :
    Continuous
      (fun α : Convexity.StdSimplex ℝ (Fin K) ↦
        continuousLogObjective a b m s (Set.Icc yMin yMax) α
          (continuousOptimalIntercept a b m s (Set.Icc yMin yMax) α)) :=
  continuous_continuousLogObjective_Icc_comp m hyMin ha hb hs
    (continuous_continuousOptimalIntercept_Icc m hyMin ha hb hs)

/-- Continuity of `α ↦ continuousLogObjective a b m s (Set.Icc yMin yMax) α
(continuousUnconstrainedIntercept ...)` on `Convexity.StdSimplex ℝ (Fin K)`. -/
theorem continuous_continuousLogObjective_Icc_unconstrainedIntercept {K : ℕ} {a b : ℝ} (m : ℝ)
    {s : Fin K → ℝ} {yMin yMax : ℝ} (hyMin : 0 < yMin) (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ i, 0 < s i) :
    Continuous
      (fun α : Convexity.StdSimplex ℝ (Fin K) ↦
        continuousLogObjective a b m s (Set.Icc yMin yMax) α
          (continuousUnconstrainedIntercept a b m s (Set.Icc yMin yMax) α)) :=
  continuous_continuousLogObjective_Icc_comp m hyMin ha hb hs
    (continuous_continuousUnconstrainedIntercept_Icc m hyMin ha hb hs)

/-- Existence of a constrained continuous global minimizer
`(α, continuousOptimalIntercept a b m s (Set.Icc yMin yMax) α)` on `[yMin, yMax]`. -/
theorem exists_isGlobalContinuousMinimizer_optimalIntercept_Icc {K : ℕ} {a b : ℝ} (m : ℝ)
    {s : Fin K → ℝ} {yMin yMax : ℝ} (hK : 0 < K) (hyMin : 0 < yMin) (hy : yMin < yMax)
    (ha : 0 < a) (hb : 0 < b) (hs : ∀ i, 0 < s i) :
    ∃ α : Convexity.StdSimplex ℝ (Fin K),
      IsGlobalContinuousMinimizer a b m s (Set.Icc yMin yMax) α
        (continuousOptimalIntercept a b m s (Set.Icc yMin yMax) α) := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hcont := continuous_continuousLogObjective_Icc_optimalIntercept m hyMin ha hb hs (s := s)
    (yMax := yMax)
  obtain ⟨α₀, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  refine ⟨α₀, ?_⟩
  rw [isGlobalContinuousMinimizer_iff]
  refine ⟨continuousOptimalIntercept_nonneg a b m s (Set.Icc yMin yMax) α₀, fun α' A' hA' ↦ ?_⟩
  calc continuousLogObjective a b m s (Set.Icc yMin yMax) α₀
          (continuousOptimalIntercept a b m s (Set.Icc yMin yMax) α₀)
      ≤ continuousLogObjective a b m s (Set.Icc yMin yMax) α'
          (continuousOptimalIntercept a b m s (Set.Icc yMin yMax) α') := hmin (Set.mem_univ α')
    _ ≤ continuousLogObjective a b m s (Set.Icc yMin yMax) α' A' :=
        continuousLogObjective_Icc_optimalIntercept_le m hyMin hy ha hb hs α' hA'

/-- Weierstrass global existence theorem for the constrained continuous log-least-squares problem
on `[yMin, yMax]`. -/
theorem exists_isGlobalContinuousMinimizer_Icc {K : ℕ} {a b : ℝ} (m : ℝ)
    {s : Fin K → ℝ} {yMin yMax : ℝ} (hK : 0 < K) (hyMin : 0 < yMin) (hy : yMin < yMax)
    (ha : 0 < a) (hb : 0 < b) (hs : ∀ i, 0 < s i) :
    ∃ (α : Convexity.StdSimplex ℝ (Fin K)) (A : ℝ),
      IsGlobalContinuousMinimizer a b m s (Set.Icc yMin yMax) α A := by
  obtain ⟨α₀, hα₀⟩ :=
    exists_isGlobalContinuousMinimizer_optimalIntercept_Icc m hK hyMin hy ha hb hs
  exact ⟨α₀, continuousOptimalIntercept a b m s (Set.Icc yMin yMax) α₀, hα₀⟩

/-- Weierstrass global existence theorem for the unconstrained-intercept continuous
log-least-squares problem on `[yMin, yMax]`. -/
theorem exists_isUnconstrainedContinuousMinimizer_Icc {K : ℕ} {a b : ℝ} (m : ℝ)
    {s : Fin K → ℝ} {yMin yMax : ℝ} (hK : 0 < K) (hyMin : 0 < yMin) (hy : yMin < yMax)
    (ha : 0 < a) (hb : 0 < b) (hs : ∀ i, 0 < s i) :
    ∃ (α : Convexity.StdSimplex ℝ (Fin K)) (A : ℝ),
      IsUnconstrainedContinuousMinimizer a b m s (Set.Icc yMin yMax) α A := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hcont := continuous_continuousLogObjective_Icc_unconstrainedIntercept m hyMin ha hb hs
    (s := s) (yMax := yMax)
  obtain ⟨α₀, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  refine ⟨α₀, continuousUnconstrainedIntercept a b m s (Set.Icc yMin yMax) α₀, ?_⟩
  rw [isUnconstrainedContinuousMinimizer_iff]
  intro α' A'
  calc continuousLogObjective a b m s (Set.Icc yMin yMax) α₀
          (continuousUnconstrainedIntercept a b m s (Set.Icc yMin yMax) α₀)
      ≤ continuousLogObjective a b m s (Set.Icc yMin yMax) α'
          (continuousUnconstrainedIntercept a b m s (Set.Icc yMin yMax) α') :=
            hmin (Set.mem_univ α')
    _ ≤ continuousLogObjective a b m s (Set.Icc yMin yMax) α' A' :=
        continuousLogObjective_Icc_unconstrainedIntercept_le m hyMin hy ha hb hs α' A'

/-- Continuous global minimizer existence for the Example 1 configuration on `[0.1, 2]` with
`m = 7 / 4`, `example1Scales`, `typicalShapeA`, and `typicalRateB`. -/
theorem exists_example1_continuousGlobalMinimizer :
    ∃ (α : Convexity.StdSimplex ℝ (Fin 4)) (A : ℝ),
      IsGlobalContinuousMinimizer typicalShapeA typicalRateB (7 / 4) example1Scales
        (Set.Icc (1 / 10 : ℝ) 2) α A :=
  exists_isGlobalContinuousMinimizer_Icc (7 / 4) (by norm_num) (by norm_num) (by norm_num)
    typicalShapeA_pos typicalRateB_pos example1Scales_pos

end Papers.arxiv_2508_06630
