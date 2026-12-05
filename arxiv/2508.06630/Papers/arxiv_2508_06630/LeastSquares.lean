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

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact

/-!
# Discrete Nonlinear Log-Least-Squares Optimization for Voronoi Mixtures

Formalization of the discrete weighted logarithmic least-squares problem `discreteLogObjective`
over `Convexity.StdSimplex ℝ (Fin K)` and intercept `A` from Georg Stadler and Gonzalo G. De
Diego, *"A note on generating Voronoi cells with a given size distribution"*, `arXiv:2508.06630v1`,
proved under standard Lean axioms.

## Main declarations

* `discreteLogObjective_nonneg`, `discreteLogObjective_eq_zero_iff`,
  `voronoiMixtureDensity_convexCombPair`, `log_voronoiMixtureDensity_convexCombPair`, and
  `concaveOn_log_voronoiMixtureDensity_weights`: Nonnegativity, zero-residual characterization, and
  simplex log-concavity.
* `optimalIntercept_nonneg`, `discreteLogObjective_eq_unconstrainedIntercept_add_sq`,
  `discreteLogObjective_optimalIntercept_le`, and
  `IsGlobalLeastSquaresMinimizer.intercept_eq_optimalIntercept`: Orthogonal intercept decomposition
  and closed-form optimal intercepts.
* `continuous_discreteLogObjective_optimalIntercept`, `exists_isGlobalLeastSquaresMinimizer`, and
  `exists_isUnconstrainedLeastSquaresMinimizer`: Continuity on the compact simplex and Weierstrass
  global minimizer existence.
* `exists_example1_globalMinimizer`, `exists_example2_globalMinimizer`,
  `exists_example2_truncated_globalMinimizer`, `extendAlphaZero`,
  `discreteLogObjective_example2Scales_min_le_example1Scales`, and
  `discreteLogObjective_example2TruncatedReportedAlpha`: Concrete collocation existence and
  scale-extension reduction.
-/

public section

namespace Papers.arxiv_2508_06630

/-! ### Discrete Weighted Log-Least-Squares Objective and Log-Concavity -/

/-- For nonnegative quadrature weights `ω l ≥ 0`, `discreteLogObjective` is nonnegative. -/
theorem discreteLogObjective_nonneg {K L : ℕ} (a b m : ℝ) (s : Fin K → ℝ) (y : Fin L → ℝ)
    {ω : Fin L → ℝ} (hω : ∀ l, 0 ≤ ω l) (α : Convexity.StdSimplex ℝ (Fin K)) (A : ℝ) :
    0 ≤ discreteLogObjective a b m s y ω α A := by
  rw [discreteLogObjective_def]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hω l) (sq_nonneg _))

/-- Under positive parameters `a, b > 0`, positive scales `s i > 0`, positive target areas
`y l > 0`, and positive weights `ω l > 0`, `discreteLogObjective` vanishes if and only if the
mixture density matches `targetPowerLaw (Real.exp A) m` at every collocation point `y l`. -/
theorem discreteLogObjective_eq_zero_iff {K L : ℕ} {a b : ℝ} (m : ℝ) {s : Fin K → ℝ}
    {y ω : Fin L → ℝ} (α : Convexity.StdSimplex ℝ (Fin K)) (A : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hs : ∀ i, 0 < s i) (hy : ∀ l, 0 < y l) (hω : ∀ l, 0 < ω l) :
    discreteLogObjective a b m s y ω α A = 0 ↔
      ∀ l, voronoiMixtureDensity a b s α (y l) = targetPowerLaw (Real.exp A) m (y l) := by
  rw [discreteLogObjective_def, mul_eq_zero]
  have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  simp only [hhalf, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ mul_nonneg (hω l).le (sq_nonneg _)]
  constructor
  · intro h l
    rcases mul_eq_zero.mp (h l (Finset.mem_univ l)) with hω0 | hsq0
    · exact absurd hω0 (hω l).ne'
    · have hdiff : Real.log (voronoiMixtureDensity a b s α (y l)) - (A - m * Real.log (y l)) = 0 :=
        sq_eq_zero_iff.mp hsq0
      have hlog : Real.log (voronoiMixtureDensity a b s α (y l)) =
          Real.log (targetPowerLaw (Real.exp A) m (y l)) := by
        rw [log_targetPowerLaw (Real.exp_pos A) (hy l), Real.log_exp]
        linarith
      exact Real.log_injOn_pos (voronoiMixtureDensity_pos ha hb hs α (hy l))
        (targetPowerLaw_pos (Real.exp_pos A) (hy l) m) hlog
  · intro h l _
    rw [h l, log_targetPowerLaw (Real.exp_pos A) (hy l), Real.log_exp]
    ring

/-- Affine linearity of `voronoiMixtureDensity` under convex combinations on
`Convexity.StdSimplex ℝ (Fin K)`. -/
theorem voronoiMixtureDensity_convexCombPair {K : ℕ} (a b : ℝ) (s : Fin K → ℝ)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (α β : Convexity.StdSimplex ℝ (Fin K)) (y : ℝ) :
    voronoiMixtureDensity a b s (Convexity.convexCombPair u v hu hv huv α β) y =
      u * voronoiMixtureDensity a b s α y + v * voronoiMixtureDensity a b s β y := by
  simp only [voronoiMixtureDensity_def, Convexity.StdSimplex.weights_convexCombPair,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Log-concavity of `voronoiMixtureDensity` on `Convexity.StdSimplex ℝ (Fin K)` for `a, b > 0`,
`s i > 0`, and `y₀ > 0`. -/
theorem log_voronoiMixtureDensity_convexCombPair {K : ℕ} {a b : ℝ} {s : Fin K → ℝ} {y₀ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : ∀ i, 0 < s i) (hy₀ : 0 < y₀)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (α β : Convexity.StdSimplex ℝ (Fin K)) :
    u * Real.log (voronoiMixtureDensity a b s α y₀) +
        v * Real.log (voronoiMixtureDensity a b s β y₀) ≤
      Real.log (voronoiMixtureDensity a b s (Convexity.convexCombPair u v hu hv huv α β) y₀) := by
  have hconc := (_root_.strictConcaveOn_log_Ioi).concaveOn.2
    (voronoiMixtureDensity_pos ha hb hs α hy₀) (voronoiMixtureDensity_pos ha hb hs β hy₀)
    hu hv huv
  rw [voronoiMixtureDensity_convexCombPair]
  simpa only [smul_eq_mul] using hconc

/-- For `a, b > 0`, positive scales `s i > 0`, and positive area `y₀ > 0`, the log-mixture map on
coordinate weight vectors is `ConcaveOn ℝ` on the unit simplex in `Fin K → ℝ`. -/
theorem concaveOn_log_voronoiMixtureDensity_weights {K : ℕ} {a b : ℝ} {s : Fin K → ℝ} {y₀ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : ∀ i, 0 < s i) (hy₀ : 0 < y₀) :
    ConcaveOn ℝ {w : Fin K → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
      (fun w ↦ Real.log (∑ i : Fin K, (w i / s i) * scaledVoronoiGammaPDF a b (s i) y₀)) := by
  refine ⟨fun w₁ hw₁ w₂ hw₂ u v hu hv huv ↦
    ⟨fun i ↦ add_nonneg (mul_nonneg hu (hw₁.1 i)) (mul_nonneg hv (hw₂.1 i)), ?_⟩, ?_⟩
  · simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hw₁.2, hw₂.2, mul_one, huv]
  · intro w₁ hw₁ w₂ hw₂ u v hu hv huv
    let α₁ : Convexity.StdSimplex ℝ (Fin K) :=
      { weights := Finsupp.equivFunOnFinite.symm w₁
        nonneg := fun i ↦ hw₁.1 i
        total := by simpa [Finsupp.sum_fintype] using hw₁.2 }
    let α₂ : Convexity.StdSimplex ℝ (Fin K) :=
      { weights := Finsupp.equivFunOnFinite.symm w₂
        nonneg := fun i ↦ hw₂.1 i
        total := by simpa [Finsupp.sum_fintype] using hw₂.2 }
    have h₁ : (∑ i : Fin K, (w₁ i / s i) * scaledVoronoiGammaPDF a b (s i) y₀) =
        voronoiMixtureDensity a b s α₁ y₀ := (voronoiMixtureDensity_def a b s α₁ y₀).symm
    have h₂ : (∑ i : Fin K, (w₂ i / s i) * scaledVoronoiGammaPDF a b (s i) y₀) =
        voronoiMixtureDensity a b s α₂ y₀ := (voronoiMixtureDensity_def a b s α₂ y₀).symm
    have h₁₂ : (∑ i : Fin K, ((u • w₁ + v • w₂) i / s i) * scaledVoronoiGammaPDF a b (s i) y₀) =
        voronoiMixtureDensity a b s (Convexity.convexCombPair u v hu hv huv α₁ α₂) y₀ := by
      rw [voronoiMixtureDensity_def]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [Convexity.StdSimplex.weights_convexCombPair, α₁, α₂]
    dsimp only
    rw [h₁, h₂, h₁₂]
    simpa only [smul_eq_mul] using
      log_voronoiMixtureDensity_convexCombPair ha hb hs hy₀ hu hv huv α₁ α₂

/-! ### Closed-Form Optimal Intercepts and Minimizer Characterization -/

/-- `optimalIntercept` is always nonnegative. -/
theorem optimalIntercept_nonneg {K L : ℕ} (a b m : ℝ) (s : Fin K → ℝ) (y ω : Fin L → ℝ)
    (α : Convexity.StdSimplex ℝ (Fin K)) :
    0 ≤ optimalIntercept a b m s y ω α := by
  rw [optimalIntercept_def]
  exact le_max_left 0 _

/-- Exact quadratic decomposition in `A` around `unconstrainedIntercept`: for `L > 0` and
positive weights `ω l > 0`, `discreteLogObjective` splits orthogonally into its value at
`unconstrainedIntercept` plus `(1 / 2) * (∑ l, ω l) * (A - unconstrainedIntercept ...) ^ 2`. -/
theorem discreteLogObjective_eq_unconstrainedIntercept_add_sq {K L : ℕ} (a b m : ℝ)
    (s : Fin K → ℝ) (y : Fin L → ℝ) {ω : Fin L → ℝ} (hL : 0 < L) (hω : ∀ l, 0 < ω l)
    (α : Convexity.StdSimplex ℝ (Fin K)) (A : ℝ) :
    discreteLogObjective a b m s y ω α A =
      discreteLogObjective a b m s y ω α (unconstrainedIntercept a b m s y ω α) +
        (1 / 2 : ℝ) * (∑ l : Fin L, ω l) *
          (A - unconstrainedIntercept a b m s y ω α) ^ 2 := by
  set u := unconstrainedIntercept a b m s y ω α
  set W := ∑ l : Fin L, ω l
  set r : Fin L → ℝ := fun l ↦
    Real.log (voronoiMixtureDensity a b s α (y l)) + m * Real.log (y l)
  have hW_pos : 0 < W := Finset.sum_pos (fun l _ ↦ hω l) ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  have hu_def : u = (∑ l : Fin L, ω l * r l) / W := unconstrainedIntercept_def a b m s y ω α
  have hu_mul : W * u = ∑ l : Fin L, ω l * r l := hu_def ▸ mul_div_cancel₀ _ hW_pos.ne'
  have hcross : ∑ l : Fin L, ω l * (r l - u) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    change (∑ l : Fin L, ω l * r l) - W * u = 0
    rw [hu_mul, sub_self]
  have hpoint : ∀ l : Fin L,
      ω l * (Real.log (voronoiMixtureDensity a b s α (y l)) - (A - m * Real.log (y l))) ^ 2 =
        ω l * (Real.log (voronoiMixtureDensity a b s α (y l)) - (u - m * Real.log (y l))) ^ 2 -
          2 * (A - u) * (ω l * (r l - u)) + ω l * (A - u) ^ 2 := fun l ↦ by
    dsimp [r]; ring
  rw [discreteLogObjective_def, discreteLogObjective_def]
  simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hcross]
  change (1 / 2 : ℝ) *
      ((∑ l : Fin L, ω l * (Real.log (voronoiMixtureDensity a b s α (y l)) -
        (u - m * Real.log (y l))) ^ 2) - 2 * (A - u) * 0 + W * (A - u) ^ 2) = _
  ring

/-- For fixed `α`, `unconstrainedIntercept` minimizes `A ↦ discreteLogObjective a b m s y ω α A`
over all `A : ℝ`. -/
theorem discreteLogObjective_unconstrainedIntercept_le {K L : ℕ} (a b m : ℝ) (s : Fin K → ℝ)
    (y : Fin L → ℝ) {ω : Fin L → ℝ} (hL : 0 < L) (hω : ∀ l, 0 < ω l)
    (α : Convexity.StdSimplex ℝ (Fin K)) (A : ℝ) :
    discreteLogObjective a b m s y ω α (unconstrainedIntercept a b m s y ω α) ≤
      discreteLogObjective a b m s y ω α A := by
  rw [discreteLogObjective_eq_unconstrainedIntercept_add_sq a b m s y hL hω α A]
  have hW : 0 ≤ ∑ l : Fin L, ω l := Finset.sum_nonneg fun l _ ↦ (hω l).le
  linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hW)
    (sq_nonneg (A - unconstrainedIntercept a b m s y ω α))]

/-- For fixed `α`, `discreteLogObjective a b m s y ω α A` attains its unconstrained minimum value
if and only if `A = unconstrainedIntercept a b m s y ω α`. -/
theorem discreteLogObjective_eq_unconstrainedIntercept_iff {K L : ℕ} (a b m : ℝ)
    (s : Fin K → ℝ) (y : Fin L → ℝ) {ω : Fin L → ℝ} (hL : 0 < L) (hω : ∀ l, 0 < ω l)
    (α : Convexity.StdSimplex ℝ (Fin K)) (A : ℝ) :
    discreteLogObjective a b m s y ω α A =
        discreteLogObjective a b m s y ω α (unconstrainedIntercept a b m s y ω α) ↔
      A = unconstrainedIntercept a b m s y ω α := by
  rw [discreteLogObjective_eq_unconstrainedIntercept_add_sq a b m s y hL hω α A]
  have hW_pos : 0 < ∑ l : Fin L, ω l :=
    Finset.sum_pos (fun l _ ↦ hω l) ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  have hcoef : (1 / 2 : ℝ) * (∑ l : Fin L, ω l) ≠ 0 := by positivity
  rw [add_eq_left, mul_eq_zero]
  simp only [hcoef, false_or, sq_eq_zero_iff, sub_eq_zero]

/-- For fixed `α`, `optimalIntercept` minimizes `A ↦ discreteLogObjective a b m s y ω α A` over
all nonnegative intercepts `A ≥ 0`. -/
theorem discreteLogObjective_optimalIntercept_le {K L : ℕ} (a b m : ℝ) (s : Fin K → ℝ)
    (y : Fin L → ℝ) {ω : Fin L → ℝ} (hL : 0 < L) (hω : ∀ l, 0 < ω l)
    (α : Convexity.StdSimplex ℝ (Fin K)) {A : ℝ} (hA : 0 ≤ A) :
    discreteLogObjective a b m s y ω α (optimalIntercept a b m s y ω α) ≤
      discreteLogObjective a b m s y ω α A := by
  rw [discreteLogObjective_eq_unconstrainedIntercept_add_sq a b m s y hL hω α
      (optimalIntercept a b m s y ω α),
    discreteLogObjective_eq_unconstrainedIntercept_add_sq a b m s y hL hω α A,
    optimalIntercept_def]
  have hW : 0 ≤ (1 / 2 : ℝ) * ∑ l : Fin L, ω l :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun l _ ↦ (hω l).le)
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hW) _
  by_cases hu : 0 ≤ unconstrainedIntercept a b m s y ω α
  · rw [max_eq_right hu, sub_self, zero_pow two_ne_zero]
    exact sq_nonneg _
  · push Not at hu
    rw [max_eq_left hu.le]
    nlinarith

/-- Among nonnegative intercepts `A ≥ 0`, `discreteLogObjective a b m s y ω α A` equals its
constrained minimum at `optimalIntercept` if and only if `A = optimalIntercept a b m s y ω α`. -/
theorem discreteLogObjective_eq_optimalIntercept_iff {K L : ℕ} (a b m : ℝ) (s : Fin K → ℝ)
    (y : Fin L → ℝ) {ω : Fin L → ℝ} (hL : 0 < L) (hω : ∀ l, 0 < ω l)
    (α : Convexity.StdSimplex ℝ (Fin K)) {A : ℝ} (hA : 0 ≤ A) :
    discreteLogObjective a b m s y ω α A =
        discreteLogObjective a b m s y ω α (optimalIntercept a b m s y ω α) ↔
      A = optimalIntercept a b m s y ω α := by
  rw [discreteLogObjective_eq_unconstrainedIntercept_add_sq a b m s y hL hω α A,
    discreteLogObjective_eq_unconstrainedIntercept_add_sq a b m s y hL hω α
      (optimalIntercept a b m s y ω α),
    optimalIntercept_def]
  have hW_pos : 0 < (1 / 2 : ℝ) * ∑ l : Fin L, ω l :=
    mul_pos (by norm_num) (Finset.sum_pos (fun l _ ↦ hω l) ⟨⟨0, hL⟩, Finset.mem_univ _⟩)
  rw [add_right_inj, mul_right_inj' hW_pos.ne']
  by_cases hu : 0 ≤ unconstrainedIntercept a b m s y ω α
  · rw [max_eq_right hu, sub_self, zero_pow two_ne_zero, sq_eq_zero_iff, sub_eq_zero]
  · push Not at hu
    rw [max_eq_left hu.le]
    have hfactor : (A - unconstrainedIntercept a b m s y ω α) ^ 2 =
          (0 - unconstrainedIntercept a b m s y ω α) ^ 2 ↔
        A * (A - 2 * unconstrainedIntercept a b m s y ω α) = 0 := by
      constructor <;> intro h <;> nlinarith
    rw [hfactor, mul_eq_zero]
    have hpos : A - 2 * unconstrainedIntercept a b m s y ω α ≠ 0 := by linarith
    simp [hpos]

/-- Any global constrained minimizer `(α, A)` must satisfy `A = optimalIntercept a b m s y ω α`. -/
theorem IsGlobalLeastSquaresMinimizer.intercept_eq_optimalIntercept {K L : ℕ} {a b m : ℝ}
    {s : Fin K → ℝ} {y ω : Fin L → ℝ} {α : Convexity.StdSimplex ℝ (Fin K)} {A : ℝ}
    (hL : 0 < L) (hω : ∀ l, 0 < ω l)
    (hmin : IsGlobalLeastSquaresMinimizer a b m s y ω α A) :
    A = optimalIntercept a b m s y ω α := by
  obtain ⟨hA, hle⟩ := isGlobalLeastSquaresMinimizer_iff.mp hmin
  have hle₁ := hle α (optimalIntercept a b m s y ω α) (optimalIntercept_nonneg a b m s y ω α)
  have hle₂ := discreteLogObjective_optimalIntercept_le a b m s y hL hω α hA
  exact (discreteLogObjective_eq_optimalIntercept_iff a b m s y hL hω α hA).mp
    (le_antisymm hle₁ hle₂)

/-- Any unconstrained-intercept minimizer `(α, A)` must satisfy
`A = unconstrainedIntercept a b m s y ω α`. -/
theorem IsUnconstrainedLeastSquaresMinimizer.intercept_eq_unconstrainedIntercept {K L : ℕ}
    {a b m : ℝ} {s : Fin K → ℝ} {y ω : Fin L → ℝ} {α : Convexity.StdSimplex ℝ (Fin K)}
    {A : ℝ} (hL : 0 < L) (hω : ∀ l, 0 < ω l)
    (hmin : IsUnconstrainedLeastSquaresMinimizer a b m s y ω α A) :
    A = unconstrainedIntercept a b m s y ω α := by
  have hle := isUnconstrainedLeastSquaresMinimizer_iff.mp hmin
  have hle₁ := hle α (unconstrainedIntercept a b m s y ω α)
  have hle₂ := discreteLogObjective_unconstrainedIntercept_le a b m s y hL hω α A
  exact (discreteLogObjective_eq_unconstrainedIntercept_iff a b m s y hL hω α A).mp
    (le_antisymm hle₁ hle₂)

/-! ### Continuity on `Convexity.StdSimplex` and Global Minimizer Existence -/

/-- Continuity of `α ↦ log (voronoiMixtureDensity a b s α y₀)` on the simplex. -/
@[fun_prop]
theorem continuous_log_voronoiMixtureDensity_left_simplex {K : ℕ} {a b : ℝ} {s : Fin K → ℝ}
    {y₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : ∀ i, 0 < s i) (hy₀ : 0 < y₀) :
    Continuous (fun α : Convexity.StdSimplex ℝ (Fin K) ↦
      Real.log (voronoiMixtureDensity a b s α y₀)) :=
  (continuous_voronoiMixtureDensity_left a b s y₀).log fun α ↦
    (voronoiMixtureDensity_pos ha hb hs α hy₀).ne'

/-- Continuity of `α ↦ unconstrainedIntercept a b m s y ω α` on `Convexity.StdSimplex ℝ (Fin K)`. -/
@[fun_prop]
theorem continuous_unconstrainedIntercept {K L : ℕ} {a b : ℝ} (m : ℝ) {s : Fin K → ℝ}
    {y : Fin L → ℝ} (ω : Fin L → ℝ) (ha : 0 < a) (hb : 0 < b) (hs : ∀ i, 0 < s i)
    (hy : ∀ l, 0 < y l) :
    Continuous (unconstrainedIntercept a b m s y ω) := by
  simp_rw [funext (unconstrainedIntercept_def a b m s y ω)]
  refine Continuous.div_const (continuous_finsetSum Finset.univ fun l _ ↦ ?_) _
  exact continuous_const.mul
    ((continuous_log_voronoiMixtureDensity_left_simplex ha hb hs (hy l)).add continuous_const)

/-- Continuity of `α ↦ optimalIntercept a b m s y ω α` on `Convexity.StdSimplex ℝ (Fin K)`. -/
@[fun_prop]
theorem continuous_optimalIntercept {K L : ℕ} {a b : ℝ} (m : ℝ) {s : Fin K → ℝ}
    {y : Fin L → ℝ} (ω : Fin L → ℝ) (ha : 0 < a) (hb : 0 < b) (hs : ∀ i, 0 < s i)
    (hy : ∀ l, 0 < y l) :
    Continuous (optimalIntercept a b m s y ω) := by
  simp_rw [funext (optimalIntercept_def a b m s y ω)]
  exact continuous_const.sup (continuous_unconstrainedIntercept m ω ha hb hs hy)

/-- Continuity of `α ↦ discreteLogObjective a b m s y ω α (A_fn α)` for continuous `A_fn`. -/
theorem continuous_discreteLogObjective_comp {K L : ℕ} {a b : ℝ} (m : ℝ) {s : Fin K → ℝ}
    {y : Fin L → ℝ} (ω : Fin L → ℝ) {A_fn : Convexity.StdSimplex ℝ (Fin K) → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : ∀ i, 0 < s i) (hy : ∀ l, 0 < y l)
    (hA : Continuous A_fn) :
    Continuous (fun α ↦ discreteLogObjective a b m s y ω α (A_fn α)) := by
  simp_rw [discreteLogObjective_def]
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun l _ ↦ ?_)
  exact continuous_const.mul (Continuous.pow
    ((continuous_log_voronoiMixtureDensity_left_simplex ha hb hs (hy l)).sub
      (hA.sub continuous_const)) 2)

/-- Continuity of `α ↦ discreteLogObjective a b m s y ω α (optimalIntercept ...)`. -/
@[fun_prop]
theorem continuous_discreteLogObjective_optimalIntercept {K L : ℕ} {a b : ℝ} (m : ℝ)
    {s : Fin K → ℝ} {y : Fin L → ℝ} (ω : Fin L → ℝ) (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ i, 0 < s i) (hy : ∀ l, 0 < y l) :
    Continuous (fun α ↦ discreteLogObjective a b m s y ω α (optimalIntercept a b m s y ω α)) :=
  continuous_discreteLogObjective_comp m ω ha hb hs hy
    (continuous_optimalIntercept m ω ha hb hs hy)

/-- Continuity of `α ↦ discreteLogObjective a b m s y ω α (unconstrainedIntercept ...)`. -/
@[fun_prop]
theorem continuous_discreteLogObjective_unconstrainedIntercept {K L : ℕ} {a b : ℝ} (m : ℝ)
    {s : Fin K → ℝ} {y : Fin L → ℝ} (ω : Fin L → ℝ) (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ i, 0 < s i) (hy : ∀ l, 0 < y l) :
    Continuous
      (fun α ↦ discreteLogObjective a b m s y ω α (unconstrainedIntercept a b m s y ω α)) :=
  continuous_discreteLogObjective_comp m ω ha hb hs hy
    (continuous_unconstrainedIntercept m ω ha hb hs hy)

/-- Existence of a constrained global minimizer `(α, optimalIntercept a b m s y ω α)`. -/
theorem exists_isGlobalLeastSquaresMinimizer_optimalIntercept {K L : ℕ} {a b : ℝ} (m : ℝ)
    {s : Fin K → ℝ} {y ω : Fin L → ℝ} (hK : 0 < K) (hL : 0 < L) (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ i, 0 < s i) (hy : ∀ l, 0 < y l) (hω : ∀ l, 0 < ω l) :
    ∃ α : Convexity.StdSimplex ℝ (Fin K),
      IsGlobalLeastSquaresMinimizer a b m s y ω α (optimalIntercept a b m s y ω α) := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hcont := continuous_discreteLogObjective_optimalIntercept m ω ha hb hs hy (s := s)
  obtain ⟨α₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  refine ⟨α₀, isGlobalLeastSquaresMinimizer_iff.mpr
    ⟨optimalIntercept_nonneg a b m s y ω α₀, fun α' A' hA' ↦ ?_⟩⟩
  exact (hmin (Set.mem_univ α')).trans
    (discreteLogObjective_optimalIntercept_le a b m s y hL hω α' hA')

/-- Weierstrass global existence theorem for the constrained discrete log-least-squares problem. -/
theorem exists_isGlobalLeastSquaresMinimizer {K L : ℕ} {a b : ℝ} (m : ℝ) {s : Fin K → ℝ}
    {y ω : Fin L → ℝ} (hK : 0 < K) (hL : 0 < L) (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ i, 0 < s i) (hy : ∀ l, 0 < y l) (hω : ∀ l, 0 < ω l) :
    ∃ (α : Convexity.StdSimplex ℝ (Fin K)) (A : ℝ),
      IsGlobalLeastSquaresMinimizer a b m s y ω α A := by
  obtain ⟨α₀, hα₀⟩ :=
    exists_isGlobalLeastSquaresMinimizer_optimalIntercept m hK hL ha hb hs hy hω
  exact ⟨α₀, optimalIntercept a b m s y ω α₀, hα₀⟩

/-- Weierstrass global existence theorem for the unconstrained-intercept problem. -/
theorem exists_isUnconstrainedLeastSquaresMinimizer {K L : ℕ} {a b : ℝ} (m : ℝ) {s : Fin K → ℝ}
    {y ω : Fin L → ℝ} (hK : 0 < K) (hL : 0 < L) (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ i, 0 < s i) (hy : ∀ l, 0 < y l) (hω : ∀ l, 0 < ω l) :
    ∃ (α : Convexity.StdSimplex ℝ (Fin K)) (A : ℝ),
      IsUnconstrainedLeastSquaresMinimizer a b m s y ω α A := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hcont := continuous_discreteLogObjective_unconstrainedIntercept m ω ha hb hs hy (s := s)
  obtain ⟨α₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  refine ⟨α₀, unconstrainedIntercept a b m s y ω α₀,
    isUnconstrainedLeastSquaresMinimizer_iff.mpr fun α' A' ↦ ?_⟩
  exact (hmin (Set.mem_univ α')).trans
    (discreteLogObjective_unconstrainedIntercept_le a b m s y hL hω α' A')

/-! ### Concrete Collocation Configurations and Scale Boundary Reduction -/

/-- Every entry of `unitCollocationWeights L` is strictly positive. -/
theorem unitCollocationWeights_pos (L : ℕ) (l : Fin L) :
    0 < unitCollocationWeights L l := by
  rw [unitCollocationWeights_apply]
  exact zero_lt_one

/-- Every entry of `unitCollocationWeights L` is nonnegative. -/
theorem unitCollocationWeights_nonneg (L : ℕ) (l : Fin L) :
    0 ≤ unitCollocationWeights L l :=
  (unitCollocationWeights_pos L l).le

/-- Global minimizer existence for the first four-scale collocation configuration. -/
theorem exists_example1_globalMinimizer :
    ∃ (α : Convexity.StdSimplex ℝ (Fin 4)) (A : ℝ),
      IsGlobalLeastSquaresMinimizer typicalShapeA typicalRateB (7 / 4)
        example1Scales example1Targets (unitCollocationWeights 9) α A :=
  exists_isGlobalLeastSquaresMinimizer (7 / 4) (by norm_num) (by norm_num)
    typicalShapeA_pos typicalRateB_pos example1Scales_pos example1Targets_pos
    (unitCollocationWeights_pos 9)

/-- Global minimizer existence for the second five-scale collocation configuration. -/
theorem exists_example2_globalMinimizer :
    ∃ (α : Convexity.StdSimplex ℝ (Fin 5)) (A : ℝ),
      IsGlobalLeastSquaresMinimizer typicalShapeA typicalRateB (3 / 2)
        example2Scales example2Targets (unitCollocationWeights 11) α A :=
  exists_isGlobalLeastSquaresMinimizer (3 / 2) (by norm_num) (by norm_num)
    typicalShapeA_pos typicalRateB_pos example2Scales_pos example2Targets_pos
    (unitCollocationWeights_pos 11)

/-- Global minimizer existence for the five-scale configuration on `example1Targets`. -/
theorem exists_example2_truncated_globalMinimizer :
    ∃ (α : Convexity.StdSimplex ℝ (Fin 5)) (A : ℝ),
      IsGlobalLeastSquaresMinimizer typicalShapeA typicalRateB (3 / 2)
        example2Scales example1Targets (unitCollocationWeights 9) α A :=
  exists_isGlobalLeastSquaresMinimizer (3 / 2) (by norm_num) (by norm_num)
    typicalShapeA_pos typicalRateB_pos example2Scales_pos example1Targets_pos
    (unitCollocationWeights_pos 9)

/-- Zero-extension of `α : Convexity.StdSimplex ℝ (Fin K)` to
`Convexity.StdSimplex ℝ (Fin (K + 1))` induced by `Fin.castSucc`. -/
noncomputable def extendAlphaZero {K : ℕ} (α : Convexity.StdSimplex ℝ (Fin K)) :
    Convexity.StdSimplex ℝ (Fin (K + 1)) :=
  α.map Fin.castSucc

/-- Unfolding equation for `extendAlphaZero`. -/
theorem extendAlphaZero_def {K : ℕ} (α : Convexity.StdSimplex ℝ (Fin K)) :
    extendAlphaZero α = α.map Fin.castSucc :=
  by rfl

/-- Coordinate evaluation of `extendAlphaZero α` on embedded indices `i.castSucc`. -/
@[simp, grind =]
theorem extendAlphaZero_weights_castSucc {K : ℕ} (α : Convexity.StdSimplex ℝ (Fin K))
    (i : Fin K) :
    (extendAlphaZero α).weights i.castSucc = α.weights i := by
  rw [extendAlphaZero_def, Convexity.StdSimplex.weights_map]
  exact Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective K) α.weights i

/-- Coordinate evaluation of `extendAlphaZero α` at the appended index `Fin.last K`. -/
@[simp, grind =]
theorem extendAlphaZero_weights_last {K : ℕ} (α : Convexity.StdSimplex ℝ (Fin K)) :
    (extendAlphaZero α).weights (Fin.last K) = 0 := by
  rw [extendAlphaZero_def, Convexity.StdSimplex.weights_map]
  refine Finsupp.mapDomain_of_notMem_range α.weights (Fin.last K) ?_
  rintro ⟨i, hi⟩
  exact (Fin.castSucc_lt_last i).ne hi

/-- Zero-extension `extendAlphaZero` drops the last scale component in `voronoiMixtureDensity`. -/
theorem voronoiMixtureDensity_extendAlphaZero {K : ℕ} (a b : ℝ) (s : Fin (K + 1) → ℝ)
    (α : Convexity.StdSimplex ℝ (Fin K)) (y : ℝ) :
    voronoiMixtureDensity a b s (extendAlphaZero α) y =
      voronoiMixtureDensity a b (fun i : Fin K ↦ s i.castSucc) α y := by
  rw [voronoiMixtureDensity_def, voronoiMixtureDensity_def, Fin.sum_univ_castSucc]
  simp only [extendAlphaZero_weights_castSucc, extendAlphaZero_weights_last, zero_div, zero_mul,
    add_zero]

/-- Five-scale mixture density on `example2Scales` at `extendAlphaZero α` reduces to
`example1Scales`. -/
theorem voronoiMixtureDensity_example2Scales_extendAlphaZero (a b : ℝ)
    (α : Convexity.StdSimplex ℝ (Fin 4)) (y : ℝ) :
    voronoiMixtureDensity a b example2Scales (extendAlphaZero α) y =
      voronoiMixtureDensity a b example1Scales α y := by
  rw [voronoiMixtureDensity_extendAlphaZero]
  exact congrArg (fun t ↦ voronoiMixtureDensity a b t α y) (funext example2Scales_castSucc)

/-- Appending a zero weight via `extendAlphaZero` preserves `discreteLogObjective`. -/
theorem discreteLogObjective_extendAlphaZero {K L : ℕ} (a b m : ℝ) (s : Fin (K + 1) → ℝ)
    (y ω : Fin L → ℝ) (α : Convexity.StdSimplex ℝ (Fin K)) (A : ℝ) :
    discreteLogObjective a b m s y ω (extendAlphaZero α) A =
      discreteLogObjective a b m (fun i : Fin K ↦ s i.castSucc) y ω α A := by
  simp only [discreteLogObjective_def, voronoiMixtureDensity_extendAlphaZero]

/-- Five-scale discrete objective on `example2Scales` at `extendAlphaZero α` reduces to
`example1Scales`. -/
theorem discreteLogObjective_example2Scales_extendAlphaZero {L : ℕ} (a b m : ℝ)
    (y ω : Fin L → ℝ) (α : Convexity.StdSimplex ℝ (Fin 4)) (A : ℝ) :
    discreteLogObjective a b m example2Scales y ω (extendAlphaZero α) A =
      discreteLogObjective a b m example1Scales y ω α A := by
  simp only [discreteLogObjective_def, voronoiMixtureDensity_example2Scales_extendAlphaZero]

/-- Monotone objective improvement when extending from `K` scales to `K + 1` scales. -/
theorem discreteLogObjective_min_le_of_castSucc {K L : ℕ} {a b m : ℝ} {s : Fin (K + 1) → ℝ}
    {y ω : Fin L → ℝ} {α₁ : Convexity.StdSimplex ℝ (Fin K)} {A₁ : ℝ}
    {α₂ : Convexity.StdSimplex ℝ (Fin (K + 1))} {A₂ : ℝ}
    (h₁ : IsGlobalLeastSquaresMinimizer a b m (fun i : Fin K ↦ s i.castSucc) y ω α₁ A₁)
    (h₂ : IsGlobalLeastSquaresMinimizer a b m s y ω α₂ A₂) :
    discreteLogObjective a b m s y ω α₂ A₂ ≤
      discreteLogObjective a b m (fun i : Fin K ↦ s i.castSucc) y ω α₁ A₁ := by
  obtain ⟨hA₁, _⟩ := isGlobalLeastSquaresMinimizer_iff.mp h₁
  obtain ⟨_, hle₂⟩ := isGlobalLeastSquaresMinimizer_iff.mp h₂
  exact (hle₂ (extendAlphaZero α₁) A₁ hA₁).trans_eq
    (discreteLogObjective_extendAlphaZero a b m s y ω α₁ A₁)

/-- Monotone objective improvement from `example1Scales` to `example2Scales`. -/
theorem discreteLogObjective_example2Scales_min_le_example1Scales {L : ℕ} {a b m : ℝ}
    {y ω : Fin L → ℝ} {α₄ : Convexity.StdSimplex ℝ (Fin 4)} {A₄ : ℝ}
    {α₅ : Convexity.StdSimplex ℝ (Fin 5)} {A₅ : ℝ}
    (h₄ : IsGlobalLeastSquaresMinimizer a b m example1Scales y ω α₄ A₄)
    (h₅ : IsGlobalLeastSquaresMinimizer a b m example2Scales y ω α₅ A₅) :
    discreteLogObjective a b m example2Scales y ω α₅ A₅ ≤
      discreteLogObjective a b m example1Scales y ω α₄ A₄ := by
  obtain ⟨hA₄, _⟩ := isGlobalLeastSquaresMinimizer_iff.mp h₄
  obtain ⟨_, hle₅⟩ := isGlobalLeastSquaresMinimizer_iff.mp h₅
  exact (hle₅ (extendAlphaZero α₄) A₄ hA₄).trans_eq
    (discreteLogObjective_example2Scales_extendAlphaZero a b m y ω α₄ A₄)

/-- Leading four-scale simplex `(0.56, 0.07, 0.15, 0.22)` of `example2TruncatedReportedAlpha`. -/
noncomputable def example2TruncatedLeadAlpha : Convexity.StdSimplex ℝ (Fin 4) where
  weights := Finsupp.equivFunOnFinite.symm ![56 / 100, 7 / 100, 15 / 100, 22 / 100]
  nonneg i := by fin_cases i <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp [Fin.sum_univ_four]
    norm_num

/-- Coordinate evaluation of `example2TruncatedLeadAlpha`. -/
@[simp, grind =]
theorem example2TruncatedLeadAlpha_weights (i : Fin 4) :
    example2TruncatedLeadAlpha.weights i =
      (![56 / 100, 7 / 100, 15 / 100, 22 / 100] : Fin 4 → ℝ) i :=
  by rfl

/-- `example2TruncatedReportedAlpha` equals `extendAlphaZero example2TruncatedLeadAlpha`. -/
theorem example2TruncatedReportedAlpha_eq_extendAlphaZero :
    example2TruncatedReportedAlpha = extendAlphaZero example2TruncatedLeadAlpha := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [extendAlphaZero_weights_last, example2TruncatedReportedAlpha_weights]; rfl
  · rw [extendAlphaZero_weights_castSucc, example2TruncatedReportedAlpha_weights,
      example2TruncatedLeadAlpha_weights]
    fin_cases j <;> rfl

/-- Five-scale mixture density at `example2TruncatedReportedAlpha` reduces to `example1Scales`. -/
theorem voronoiMixtureDensity_example2TruncatedReportedAlpha (a b y : ℝ) :
    voronoiMixtureDensity a b example2Scales example2TruncatedReportedAlpha y =
      voronoiMixtureDensity a b example1Scales example2TruncatedLeadAlpha y := by
  rw [example2TruncatedReportedAlpha_eq_extendAlphaZero]
  exact voronoiMixtureDensity_example2Scales_extendAlphaZero a b example2TruncatedLeadAlpha y

/-- Five-scale objective at `example2TruncatedReportedAlpha` reduces to `example1Scales`. -/
theorem discreteLogObjective_example2TruncatedReportedAlpha {L : ℕ} (a b m : ℝ)
    (y ω : Fin L → ℝ) (A : ℝ) :
    discreteLogObjective a b m example2Scales y ω example2TruncatedReportedAlpha A =
      discreteLogObjective a b m example1Scales y ω example2TruncatedLeadAlpha A := by
  rw [example2TruncatedReportedAlpha_eq_extendAlphaZero]
  exact discreteLogObjective_example2Scales_extendAlphaZero a b m y ω
    example2TruncatedLeadAlpha A

end Papers.arxiv_2508_06630
