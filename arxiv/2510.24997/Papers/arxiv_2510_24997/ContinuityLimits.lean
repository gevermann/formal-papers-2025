module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Gemaledin, Iusuf Gemaledin, "An
   Elementary Expository Study: From Metric Spaces to Hilbert Spaces", arXiv:2510.24997,
   https://arxiv.org/abs/2510.24997. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Continuity, Neighborhoods, and Limits (Sections 5--7)

This module formalizes Sections 5, 6, and 7 ("Continuity and Convergence", "Open Balls and
Neighborhoods", and "Limits") of Ismail Gemaledin and Iusuf Gemaledin, *An Elementary Expository
Study: From Metric Spaces to Hilbert Spaces* (`arXiv:2510.24997`), under standard Lean axioms.

## Main declarations

* Section 5 (Continuity and convergence):
  * `tendsto_atTop_iff_gt`, `tendsto_atTop_iff_pos_gt`, `tendsto_atTop_iff_ge`:
    epsilon-index characterizations of sequence convergence in metric spaces.
  * `tendsto_one_div_add_one_zero`, `tendsto_one_div_zero`: convergence of `1 / (n + 1)` and `1 / n`
    to `0`.
  * `continuousAt_real_iff`, `continuous_real_iff`, `continuousAt_metric_iff`,
    `continuous_metric_iff`: epsilon-delta characterizations of continuity on `ℝ` and general
    metric spaces.
  * `continuous_real_id`, `continuous_euclideanInner`, `sq_continuousAt_explicit`,
    `continuous_real_sq`, `continuous_const_metric`, `continuous_const_seven`,
    `continuous_id_metric`: continuity of identity, linear inner-product maps, quadratics, and
    constants.
  * `dist_toLp_two_le_sqrt_mul_dist_top`, `dist_toLp_top_le_dist_two`,
    `continuous_toLp_two_of_top`, `continuous_toLp_top_of_two`,
    `dist_toLp_top_le_dist_two_dim2`, `dist_two_le_sqrt_two_mul_dist_top_dim2`: equivalence of
    the supremum metric and the Euclidean metric on `ℝ^n` and quantitative bounds for `n = 2`.
  * `continuousAt_comp_metric`, `continuous_comp_metric`, `continuous_sin_sq`: composition of
    continuous maps and continuity of `sin (x ^ 2)`.
* Section 6 (Open balls and neighborhoods):
  * `mem_ball_iff`, `mem_ball_iff'`, `continuousAt_iff_image_ball`,
    `continuousAt_iff_ball_subset_preimage`: open balls and continuity via balls.
  * `IsMetricNbhd`, `isMetricNbhd_iff_mem_nhds`, `ball_isMetricNbhd`, `ball_mem_nhds_of_mem`:
    metric neighborhoods, openness of balls, and equivalence with `𝓝 a`.
  * `continuousAt_iff_nhds_image`, `continuousAt_iff_nhds_subset_preimage`,
    `continuousAt_iff_preimage_mem_nhds`: neighborhood characterizations of continuity.
  * `nhds_axiom_N1` through `nhds_axiom_N5`, `nhds_system_axioms`: the five neighborhood axioms.
  * `IsNbhdBasis`, `isNbhdBasis_iff_hasBasis`, `real_nhds_hasBasis_Ioo`,
    `real_Ioo_isNbhdBasis`: neighborhood bases and open-interval basis in `ℝ`.
* Section 7 (Limits):
  * `tendsto_real_iff_pos_gt`, `tendsto_real_iff_gt`, `tendsto_iff_dist_tendsto_zero`,
    `tendsto_iff_mem_nhds`: real, distance, and neighborhood formulations of sequence limits.
  * `altSeq2`, `euclidean_alt_seq_dist`, `euclidean_alt_seq_tendsto_zero`: planar sequence
    `(1 / (n + 1), (-1)^n / (n + 1))` converging to `0` at distance `√2 / (n + 1)`.
  * `continuousAt_iff_seq_tendsto`, `sq_seq_tendsto_at_two`, `stepFun`,
    `stepFun_not_continuousAt_zero`: sequential continuity and examples.
  * `isLUB_iff_bounds`, `isGLB_iff_bounds`, `IsBoundedReal`, `harmonicSet_one_mem_upperBounds`,
    `harmonicSet_zero_mem_lowerBounds`, `harmonicSet_isBounded`, `harmonicSet_isLUB`,
    `harmonicSet_isGLB`, `harmonicSet_sSup`, `harmonicSet_sInf`: bounds, least upper bounds, and
    greatest lower bounds in `ℝ`.
  * `exists_mem_sub_sInf_lt`, `exists_seq_mem_tendsto_sInf`, `harmonicSet_seq_tendsto_sInf`:
    approximation of `sInf A` by elements and sequences in `A`.
  * `isGLB_dist_infDist`, `infDist_eq_sInf_image`, `exists_seq_mem_tendsto_infDist`,
    `infDist_zero_Icc_one_two`, `tendsto_dist_zero_Icc_one_two`: distance from a point to a
    nonempty set and minimizing sequences.

## Source correspondence

- `main.tex` (Sections 5--7, lines 614--1110):
  - Section 5 (`Continuity and Convergence`, L614--817): sequence convergence, epsilon-delta
    continuity on `ℝ` and metric spaces, constant/identity/linear/quadratic/`sin (x ^ 2)`
    examples, composition, and `EuclideanSpace` vs. `PiLp ⊤` comparison on `ℝ^n`.
  - Section 6 (`Open Balls and Neighborhoods`, L819--944): open balls, metric neighborhoods,
    ball and neighborhood characterizations of continuity, neighborhood axioms `N₁`--`N₅`, and
    open-interval neighborhood bases in `ℝ`.
  - Section 7 (`Limits`, L946--1110): real/metric/neighborhood limits, planar sequence
    `altSeq2`, sequential continuity, step-function discontinuity, bounds and infima in `ℝ`,
    and minimizing sequences for `Metric.infDist`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_24997

open Filter Metric Set
open scoped Topology InnerProductSpace

/-! ## Section 5: Continuity and Convergence -/

section Section5

/-- Metric sequence convergence characterized with strict index inequality `n > n₀`. -/
theorem tendsto_atTop_iff_gt {X : Type*} [MetricSpace X] {a : ℕ → X} {b : X} :
    Tendsto a atTop (𝓝 b) ↔ ∀ ε > 0, ∃ n₀ : ℕ, ∀ n > n₀, dist (a n) b < ε := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨n₀, hn₀⟩ := h ε hε
    exact ⟨n₀, fun n hn ↦ hn₀ n hn.le⟩
  · intro h ε hε
    obtain ⟨n₀, hn₀⟩ := h ε hε
    exact ⟨n₀ + 1, fun n hn ↦ hn₀ n (Nat.lt_of_succ_le hn)⟩

/-- Metric sequence convergence with a strictly positive index bound `0 < n₀` and `n > n₀`. -/
theorem tendsto_atTop_iff_pos_gt {X : Type*} [MetricSpace X] {a : ℕ → X} {b : X} :
    Tendsto a atTop (𝓝 b) ↔
      ∀ ε > 0, ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n > n₀, dist (a n) b < ε := by
  rw [tendsto_atTop_iff_gt]
  constructor
  · intro h ε hε
    obtain ⟨n₀, hn₀⟩ := h ε hε
    exact ⟨max n₀ 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right n₀ 1),
      fun n hn ↦ hn₀ n (lt_of_le_of_lt (le_max_left n₀ 1) hn)⟩
  · intro h ε hε
    obtain ⟨n₀, _, hn₀⟩ := h ε hε
    exact ⟨n₀, hn₀⟩

/-- Metric sequence convergence characterized with non-strict index inequality `n ≥ n₀`. -/
theorem tendsto_atTop_iff_ge {X : Type*} [MetricSpace X] {a : ℕ → X} {b : X} :
    Tendsto a atTop (𝓝 b) ↔ ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, dist (a n) b < ε :=
  Metric.tendsto_atTop

/-- The sequence `n ↦ 1 / (n + 1)` converges to `0` in `ℝ`. -/
theorem tendsto_one_div_add_one_zero :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  rw [tendsto_atTop_iff_gt]
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (1 / ε)
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlt : 1 / ε < (n : ℝ) + 1 :=
    lt_trans hn₀ (lt_trans (Nat.cast_lt.mpr hn) (lt_add_one (n : ℝ)))
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos one_pos hn1)]
  exact (div_lt_iff₀ hn1).mpr (by rwa [div_lt_iff₀ hε, mul_comm] at hlt)

/-- The sequence `n ↦ 1 / n` converges to `0` in `ℝ`. -/
theorem tendsto_one_div_zero :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  rw [tendsto_atTop_iff_gt]
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (1 / ε)
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hnpos_nat : 0 < n := lt_of_le_of_lt (Nat.zero_le n₀) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnpos_nat
  have hlt : 1 / ε < (n : ℝ) := lt_trans hn₀ (Nat.cast_lt.mpr hn)
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos one_pos hnpos)]
  exact (div_lt_iff₀ hnpos).mpr (by rwa [div_lt_iff₀ hε, mul_comm] at hlt)

/-- Epsilon-delta characterization of continuity at a point `a : ℝ` for `f : ℝ → ℝ`. -/
theorem continuousAt_real_iff {f : ℝ → ℝ} {a : ℝ} :
    ContinuousAt f a ↔ ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ, |x - a| < δ → |f x - f a| < ε := by
  simp_rw [Metric.continuousAt_iff, Real.dist_eq]

/-- Epsilon-delta characterization of global continuity for `f : ℝ → ℝ`. -/
theorem continuous_real_iff {f : ℝ → ℝ} :
    Continuous f ↔ ∀ a : ℝ, ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ, |x - a| < δ → |f x - f a| < ε := by
  simp_rw [continuous_iff_continuousAt, continuousAt_real_iff]

/-- The identity function on `ℝ` is continuous at every point `a : ℝ`. -/
theorem continuousAt_real_id (a : ℝ) : ContinuousAt (id : ℝ → ℝ) a := by
  rw [continuousAt_real_iff]
  intro ε hε
  exact ⟨ε, hε, fun _ hx ↦ hx⟩

/-- The identity function on `ℝ` is continuous. -/
theorem continuous_real_id : Continuous (id : ℝ → ℝ) :=
  continuous_iff_continuousAt.mpr continuousAt_real_id

/-- Epsilon-delta characterization of continuity at `a : X` between metric spaces. -/
theorem continuousAt_metric_iff {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} {a : X} :
    ContinuousAt f a ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : X, dist x a < δ → dist (f x) (f a) < ε :=
  Metric.continuousAt_iff

/-- Epsilon-delta characterization of continuity between metric spaces. -/
theorem continuous_metric_iff {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y} :
    Continuous f ↔
      ∀ a : X, ∀ ε > 0, ∃ δ > 0, ∀ x : X, dist x a < δ → dist (f x) (f a) < ε :=
  Metric.continuous_iff

/-- The linear functional `x ↦ ⟪a, x⟫_ℝ` on `EuclideanSpace ℝ (Fin n)` is continuous at `x₀`. -/
theorem continuousAt_euclideanInner {n : ℕ} (a x₀ : EuclideanSpace ℝ (Fin n)) :
    ContinuousAt (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪a, x⟫_ℝ) x₀ := by
  rw [continuousAt_metric_iff]
  intro ε hε
  by_cases ha : ‖a‖ = 0
  · refine ⟨1, one_pos, fun x _ ↦ ?_⟩
    have ha0 : a = 0 := norm_eq_zero.mp ha
    simp [ha0, hε]
  · have ha_pos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) (Ne.symm ha)
    refine ⟨ε / ‖a‖, div_pos hε ha_pos, fun x hx ↦ ?_⟩
    rw [Real.dist_eq, ← inner_sub_right]
    have hcs : |⟪a, x - x₀⟫_ℝ| ≤ ‖a‖ * ‖x - x₀‖ := abs_real_inner_le_norm a (x - x₀)
    have hx_norm : ‖x - x₀‖ < ε / ‖a‖ := by rwa [← dist_eq_norm]
    calc
      |⟪a, x - x₀⟫_ℝ| ≤ ‖a‖ * ‖x - x₀‖ := hcs
      _ < ‖a‖ * (ε / ‖a‖) := mul_lt_mul_of_pos_left hx_norm ha_pos
      _ = ε := mul_div_cancel₀ ε ha

/-- The linear functional `x ↦ ⟪a, x⟫_ℝ` on `EuclideanSpace ℝ (Fin n)` is continuous. -/
theorem continuous_euclideanInner {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪a, x⟫_ℝ) :=
  continuous_iff_continuousAt.mpr (continuousAt_euclideanInner a)

/-- Explicit epsilon-delta estimate with `δ = min 1 (ε / (2 * |a| + 1))` for `x ↦ x ^ 2`. -/
theorem sq_continuousAt_explicit (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < min 1 (ε / (2 * |a| + 1)) ∧
      ∀ x : ℝ, |x - a| < min 1 (ε / (2 * |a| + 1)) → |x ^ 2 - a ^ 2| < ε := by
  have hden : 0 < 2 * |a| + 1 := by positivity
  refine ⟨lt_min one_pos (div_pos hε hden), fun x hx ↦ ?_⟩
  have hx1 : |x - a| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
  have hx2 : |x - a| < ε / (2 * |a| + 1) := lt_of_lt_of_le hx (min_le_right _ _)
  have hsum : |x + a| ≤ 2 * |a| + 1 := by
    have htri : |(x - a) + 2 * a| ≤ |x - a| + |2 * a| := abs_add_le (x - a) (2 * a)
    have h2a : |2 * a| = 2 * |a| := by rw [abs_mul, abs_of_pos two_pos]
    have hxa : x + a = (x - a) + 2 * a := by ring
    rw [hxa]
    linarith [htri, h2a, hx1]
  have hsq : |x ^ 2 - a ^ 2| = |x - a| * |x + a| := by
    have hfac : x ^ 2 - a ^ 2 = (x - a) * (x + a) := by ring
    rw [hfac, abs_mul]
  calc
    |x ^ 2 - a ^ 2| = |x - a| * |x + a| := hsq
    _ ≤ |x - a| * (2 * |a| + 1) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ < (ε / (2 * |a| + 1)) * (2 * |a| + 1) := mul_lt_mul_of_pos_right hx2 hden
    _ = ε := div_mul_cancel₀ ε hden.ne'

/-- The quadratic function `x ↦ x ^ 2` on `ℝ` is continuous at every point `a : ℝ`. -/
theorem continuousAt_real_sq (a : ℝ) : ContinuousAt (fun x : ℝ ↦ x ^ 2) a := by
  rw [continuousAt_real_iff]
  intro ε hε
  exact ⟨min 1 (ε / (2 * |a| + 1)), sq_continuousAt_explicit a hε⟩

/-- The quadratic function `x ↦ x ^ 2` on `ℝ` is continuous. -/
theorem continuous_real_sq : Continuous (fun x : ℝ ↦ x ^ 2) :=
  continuous_iff_continuousAt.mpr continuousAt_real_sq

/-- Every constant map between metric spaces is continuous. -/
theorem continuous_const_metric {X Y : Type*} [MetricSpace X] [MetricSpace Y] (c : Y) :
    Continuous (fun _ : X ↦ c) := by
  rw [continuous_metric_iff]
  intro _ ε hε
  refine ⟨1, one_pos, fun _ _ ↦ ?_⟩
  simpa using hε

/-- The constant function `x ↦ 7` on `ℝ` is continuous. -/
theorem continuous_const_seven : Continuous (fun _ : ℝ ↦ (7 : ℝ)) :=
  continuous_const_metric (7 : ℝ)

/-- The identity map on any metric space is continuous. -/
theorem continuous_id_metric {X : Type*} [MetricSpace X] : Continuous (id : X → X) := by
  rw [continuous_metric_iff]
  intro _ ε hε
  exact ⟨ε, hε, fun _ hx ↦ hx⟩

/-- On `ℝ^n`, the Euclidean distance is bounded by `√n` times the supremum distance. -/
theorem dist_toLp_two_le_sqrt_mul_dist_top {n : ℕ}
    (x a : PiLp ⊤ (fun _ : Fin n ↦ ℝ)) :
    dist (WithLp.toLp 2 (WithLp.ofLp x)) (WithLp.toLp 2 (WithLp.ofLp a)) ≤
      √(n : ℝ) * dist x a := by
  have hsq :
      dist (WithLp.toLp 2 (WithLp.ofLp x)) (WithLp.toLp 2 (WithLp.ofLp a)) ^ 2 ≤
        (√(n : ℝ) * dist x a) ^ 2 := by
    rw [PiLp.dist_sq_eq_of_L2]
    have hterm : ∀ k : Fin n,
        dist ((WithLp.toLp 2 (WithLp.ofLp x)) k) ((WithLp.toLp 2 (WithLp.ofLp a)) k) ^ 2 ≤
          dist x a ^ 2 := by
      intro k
      have hk : dist (x k) (a k) ≤ dist x a := PiLp.dist_apply_le x a k
      have hk' :
          dist ((WithLp.toLp 2 (WithLp.ofLp x)) k) ((WithLp.toLp 2 (WithLp.ofLp a)) k) =
            dist (x k) (a k) := rfl
      rw [hk']
      exact pow_le_pow_left₀ dist_nonneg hk 2
    calc
      ∑ k : Fin n,
          dist ((WithLp.toLp 2 (WithLp.ofLp x)) k) ((WithLp.toLp 2 (WithLp.ofLp a)) k) ^ 2
        ≤ ∑ _k : Fin n, dist x a ^ 2 := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (n : ℝ) * dist x a ^ 2 := by simp
      _ = (√(n : ℝ) * dist x a) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)

/-- On `ℝ^n`, the supremum distance is bounded by the Euclidean distance. -/
theorem dist_toLp_top_le_dist_two {n : ℕ} (x a : EuclideanSpace ℝ (Fin n)) :
    dist (WithLp.toLp ⊤ (WithLp.ofLp x)) (WithLp.toLp ⊤ (WithLp.ofLp a)) ≤ dist x a := by
  rw [← (PiLp.isometry_ofLp_infty (fun _ : Fin n ↦ ℝ)).dist_eq]
  rw [dist_pi_le_iff dist_nonneg]
  intro k
  exact PiLp.dist_apply_le x a k

/-- The identity map from `ℝ^n` with the supremum metric to Euclidean `ℝ^n` is continuous. -/
theorem continuous_toLp_two_of_top {n : ℕ} :
    Continuous (fun x : PiLp ⊤ (fun _ : Fin n ↦ ℝ) ↦ WithLp.toLp 2 (WithLp.ofLp x)) := by
  rw [continuous_metric_iff]
  intro a ε hε
  by_cases hn : n = 0
  · refine ⟨1, one_pos, fun x _ ↦ ?_⟩
    subst hn
    have hsub : x = a := Subsingleton.elim x a
    subst hsub
    simpa using hε
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    refine ⟨ε / √(n : ℝ), div_pos hε hsqrt_pos, fun x hx ↦ ?_⟩
    calc
      dist (WithLp.toLp 2 (WithLp.ofLp x)) (WithLp.toLp 2 (WithLp.ofLp a))
        ≤ √(n : ℝ) * dist x a := dist_toLp_two_le_sqrt_mul_dist_top x a
      _ < √(n : ℝ) * (ε / √(n : ℝ)) := mul_lt_mul_of_pos_left hx hsqrt_pos
      _ = ε := mul_div_cancel₀ ε hsqrt_pos.ne'

/-- The identity map from Euclidean `ℝ^n` to `ℝ^n` with the supremum metric is continuous. -/
theorem continuous_toLp_top_of_two {n : ℕ} :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp ⊤ (WithLp.ofLp x)) := by
  rw [continuous_metric_iff]
  intro a ε hε
  refine ⟨ε, hε, fun x hx ↦ ?_⟩
  exact lt_of_le_of_lt (dist_toLp_top_le_dist_two x a) hx

/-- For `n = 2`, the supremum distance is bounded above by the Euclidean distance. -/
theorem dist_toLp_top_le_dist_two_dim2 (x a : EuclideanSpace ℝ (Fin 2)) :
    dist (WithLp.toLp ⊤ (WithLp.ofLp x)) (WithLp.toLp ⊤ (WithLp.ofLp a)) ≤ dist x a :=
  dist_toLp_top_le_dist_two x a

/-- For `n = 2`, the Euclidean distance is bounded above by `√2` times the supremum distance. -/
theorem dist_two_le_sqrt_two_mul_dist_top_dim2 (x a : EuclideanSpace ℝ (Fin 2)) :
    dist x a ≤ √2 * dist (WithLp.toLp ⊤ (WithLp.ofLp x)) (WithLp.toLp ⊤ (WithLp.ofLp a)) := by
  simpa using dist_toLp_two_le_sqrt_mul_dist_top
    (WithLp.toLp ⊤ (WithLp.ofLp x)) (WithLp.toLp ⊤ (WithLp.ofLp a))

/-- Composition of maps continuous at a point is continuous at that point. -/
theorem continuousAt_comp_metric {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    {f : X → Y} {g : Y → Z} {a : X}
    (hg : ContinuousAt g (f a)) (hf : ContinuousAt f a) :
    ContinuousAt (g ∘ f) a := by
  rw [continuousAt_metric_iff] at hg hf ⊢
  intro ε hε
  obtain ⟨η, hη, hgη⟩ := hg ε hε
  obtain ⟨δ, hδ, hfδ⟩ := hf η hη
  exact ⟨δ, hδ, fun x hx ↦ hgη (f x) (hfδ x hx)⟩

/-- Composition of continuous functions between metric spaces is continuous. -/
theorem continuous_comp_metric {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    {f : X → Y} {g : Y → Z} (hg : Continuous g) (hf : Continuous f) :
    Continuous (g ∘ f) := by
  rw [continuous_iff_continuousAt] at hg hf ⊢
  intro a
  exact continuousAt_comp_metric (hg (f a)) (hf a)

/-- The composite function `x ↦ Real.sin (x ^ 2)` is continuous on `ℝ`. -/
theorem continuous_sin_sq : Continuous (fun x : ℝ ↦ Real.sin (x ^ 2)) :=
  continuous_comp_metric (g := Real.sin) (f := fun x : ℝ ↦ x ^ 2)
    Real.continuous_sin continuous_real_sq

end Section5

/-! ## Section 6: Open Balls and Neighborhoods -/

section Section6

/-- Membership in an open ball `Metric.ball a δ` in terms of `dist a x`. -/
theorem mem_ball_iff {X : Type*} [MetricSpace X] {a x : X} {δ : ℝ} :
    x ∈ ball a δ ↔ dist a x < δ := by
  rw [Metric.mem_ball, dist_comm]

/-- Membership in an open ball `Metric.ball a δ` in terms of `dist x a`. -/
theorem mem_ball_iff' {X : Type*} [MetricSpace X] {a x : X} {δ : ℝ} :
    x ∈ ball a δ ↔ dist x a < δ :=
  Metric.mem_ball

/-- Continuity at `a` characterized by images of open balls. -/
theorem continuousAt_iff_image_ball {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} {a : X} :
    ContinuousAt f a ↔ ∀ ε > 0, ∃ δ > 0, f '' ball a δ ⊆ ball (f a) ε := by
  rw [continuousAt_metric_iff]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hmap⟩ := h ε hε
    refine ⟨δ, hδ, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    exact mem_ball_iff'.mpr (hmap x (mem_ball_iff'.mp hx))
  · intro h ε hε
    obtain ⟨δ, hδ, himg⟩ := h ε hε
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    exact mem_ball_iff'.mp (himg ⟨x, mem_ball_iff'.mpr hx, rfl⟩)

/-- Continuity at `a` characterized by preimages of open balls. -/
theorem continuousAt_iff_ball_subset_preimage {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} {a : X} :
    ContinuousAt f a ↔ ∀ ε > 0, ∃ δ > 0, ball a δ ⊆ f ⁻¹' ball (f a) ε := by
  rw [continuousAt_iff_image_ball]
  simp_rw [Set.image_subset_iff]

/-- A subset `N ⊆ X` is a metric neighborhood of `a` if it contains an open ball around `a`. -/
def IsMetricNbhd {X : Type*} [MetricSpace X] (a : X) (N : Set X) : Prop :=
  ∃ δ > 0, ball a δ ⊆ N

/-- Unfolding lemma for `IsMetricNbhd`. -/
theorem isMetricNbhd_def {X : Type*} [MetricSpace X] {a : X} {N : Set X} :
    IsMetricNbhd a N ↔ ∃ δ > 0, ball a δ ⊆ N :=
  Iff.rfl

/-- Metric neighborhoods coincide with the neighborhood filter `𝓝 a`. -/
@[simp]
theorem isMetricNbhd_iff_mem_nhds {X : Type*} [MetricSpace X] {a : X} {N : Set X} :
    IsMetricNbhd a N ↔ N ∈ 𝓝 a := by
  rw [isMetricNbhd_def, (Metric.nhds_basis_ball (x := a)).mem_iff]

/-- Every open ball `ball a δ` is a metric neighborhood of each point `b ∈ ball a δ`. -/
theorem ball_isMetricNbhd {X : Type*} [MetricSpace X] {a b : X} {δ : ℝ}
    (hb : b ∈ ball a δ) :
    IsMetricNbhd b (ball a δ) := by
  have hdb : dist a b < δ := mem_ball_iff.mp hb
  refine ⟨δ - dist a b, sub_pos.mpr hdb, fun x hx ↦ ?_⟩
  rw [mem_ball_iff] at hx ⊢
  calc
    dist a x ≤ dist a b + dist b x := dist_triangle a b x
    _ < dist a b + (δ - dist a b) := by linarith
    _ = δ := add_sub_cancel (dist a b) δ

/-- Every open ball `ball a δ` belongs to `𝓝 b` for each `b ∈ ball a δ`. -/
theorem ball_mem_nhds_of_mem {X : Type*} [MetricSpace X] {a b : X} {δ : ℝ}
    (hb : b ∈ ball a δ) :
    ball a δ ∈ 𝓝 b :=
  isMetricNbhd_iff_mem_nhds.mp (ball_isMetricNbhd hb)

/-- Continuity at `a` characterized by images of neighborhoods. -/
theorem continuousAt_iff_nhds_image {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} {a : X} :
    ContinuousAt f a ↔ ∀ M, M ∈ 𝓝 (f a) → ∃ N, N ∈ 𝓝 a ∧ f '' N ⊆ M := by
  rw [continuousAt_iff_image_ball]
  constructor
  · intro h M hM
    obtain ⟨ε, hε, hballM⟩ := isMetricNbhd_iff_mem_nhds.mpr hM
    obtain ⟨δ, hδ, hmap⟩ := h ε hε
    refine ⟨ball a δ, isMetricNbhd_iff_mem_nhds.mp ⟨δ, hδ, Subset.rfl⟩, ?_⟩
    exact hmap.trans hballM
  · intro h ε hε
    have hM : ball (f a) ε ∈ 𝓝 (f a) :=
      isMetricNbhd_iff_mem_nhds.mp ⟨ε, hε, Subset.rfl⟩
    obtain ⟨N, hN, himg⟩ := h (ball (f a) ε) hM
    obtain ⟨δ, hδ, hballN⟩ := isMetricNbhd_iff_mem_nhds.mpr hN
    exact ⟨δ, hδ, (Set.image_mono hballN).trans himg⟩

/-- Continuity at `a` characterized by neighborhoods contained in preimages. -/
theorem continuousAt_iff_nhds_subset_preimage {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} {a : X} :
    ContinuousAt f a ↔ ∀ M, M ∈ 𝓝 (f a) → ∃ N, N ∈ 𝓝 a ∧ N ⊆ f ⁻¹' M := by
  rw [continuousAt_iff_nhds_image]
  simp_rw [Set.image_subset_iff]

/-- Continuity at `a` iff preimages of neighborhoods of `f a` are neighborhoods of `a`. -/
theorem continuousAt_iff_preimage_mem_nhds {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} {a : X} :
    ContinuousAt f a ↔ ∀ M, M ∈ 𝓝 (f a) → f ⁻¹' M ∈ 𝓝 a := by
  rw [continuousAt_iff_nhds_subset_preimage]
  constructor
  · intro h M hM
    obtain ⟨N, hN, hsub⟩ := h M hM
    exact mem_of_superset hN hsub
  · intro h M hM
    exact ⟨f ⁻¹' M, h M hM, Subset.rfl⟩

/-- Neighborhood axiom `N₁`: every point `a` has at least one neighborhood (`Set.univ`). -/
theorem univ_mem_nhds_metric {X : Type*} [MetricSpace X] (a : X) : (Set.univ : Set X) ∈ 𝓝 a :=
  isMetricNbhd_iff_mem_nhds.mp ⟨1, one_pos, subset_univ _⟩

/-- Neighborhood axiom `N₁`: every point `a` has at least one neighborhood. -/
theorem nhds_axiom_N1 {X : Type*} [MetricSpace X] (a : X) : ∃ N : Set X, N ∈ 𝓝 a :=
  ⟨Set.univ, univ_mem_nhds_metric a⟩

/-- Neighborhood axiom `N₂`: every neighborhood of `a` contains `a`. -/
theorem nhds_axiom_N2 {X : Type*} [MetricSpace X] {a : X} {N : Set X} (hN : N ∈ 𝓝 a) :
    a ∈ N := by
  obtain ⟨δ, hδ, hsub⟩ := isMetricNbhd_iff_mem_nhds.mpr hN
  exact hsub (mem_ball_self hδ)

/-- Neighborhood axiom `N₃`: any superset of a neighborhood of `a` is a neighborhood of `a`. -/
theorem nhds_axiom_N3 {X : Type*} [MetricSpace X] {a : X} {N N' : Set X}
    (hN : N ∈ 𝓝 a) (hsub : N ⊆ N') : N' ∈ 𝓝 a := by
  obtain ⟨δ, hδ, hball⟩ := isMetricNbhd_iff_mem_nhds.mpr hN
  exact isMetricNbhd_iff_mem_nhds.mp ⟨δ, hδ, hball.trans hsub⟩

/-- Neighborhood axiom `N₄`: the intersection of two neighborhoods of `a` is a neighborhood. -/
theorem nhds_axiom_N4 {X : Type*} [MetricSpace X] {a : X} {N M : Set X}
    (hN : N ∈ 𝓝 a) (hM : M ∈ 𝓝 a) : N ∩ M ∈ 𝓝 a := by
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := isMetricNbhd_iff_mem_nhds.mpr hN
  obtain ⟨δ₂, hδ₂, hsub₂⟩ := isMetricNbhd_iff_mem_nhds.mpr hM
  refine isMetricNbhd_iff_mem_nhds.mp ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx ↦ ?_⟩
  rw [mem_ball_iff] at hx
  exact ⟨hsub₁ (mem_ball_iff.mpr (lt_of_lt_of_le hx (min_le_left _ _))),
    hsub₂ (mem_ball_iff.mpr (lt_of_lt_of_le hx (min_le_right _ _)))⟩

/-- Neighborhood axiom `N₅`: every neighborhood of `a` contains an open-like neighborhood `O`. -/
theorem nhds_axiom_N5 {X : Type*} [MetricSpace X] {a : X} {N : Set X} (hN : N ∈ 𝓝 a) :
    ∃ O ⊆ N, O ∈ 𝓝 a ∧ ∀ y ∈ O, O ∈ 𝓝 y := by
  obtain ⟨δ, hδ, hsub⟩ := isMetricNbhd_iff_mem_nhds.mpr hN
  refine ⟨ball a δ, hsub, isMetricNbhd_iff_mem_nhds.mp ⟨δ, hδ, Subset.rfl⟩, ?_⟩
  intro y hy
  exact ball_mem_nhds_of_mem hy

/-- Combined statement of all five neighborhood system axioms `N₁`--`N₅`. -/
theorem nhds_system_axioms {X : Type*} [MetricSpace X] :
    (∀ a : X, ∃ N : Set X, N ∈ 𝓝 a) ∧
      (∀ (a : X) (N : Set X), N ∈ 𝓝 a → a ∈ N) ∧
      (∀ (a : X) (N N' : Set X), N ∈ 𝓝 a → N ⊆ N' → N' ∈ 𝓝 a) ∧
      (∀ (a : X) (N M : Set X), N ∈ 𝓝 a → M ∈ 𝓝 a → N ∩ M ∈ 𝓝 a) ∧
      (∀ (a : X) (N : Set X), N ∈ 𝓝 a → ∃ O ⊆ N, O ∈ 𝓝 a ∧ ∀ y ∈ O, O ∈ 𝓝 y) :=
  ⟨nhds_axiom_N1, fun _ _ ↦ nhds_axiom_N2, fun _ _ _ ↦ nhds_axiom_N3,
    fun _ _ _ ↦ nhds_axiom_N4, fun _ _ ↦ nhds_axiom_N5⟩

/-- A collection `B` of neighborhoods of `a` is a neighborhood basis at `a` if every
neighborhood of `a` contains some `U ∈ B`. -/
def IsNbhdBasis {X : Type*} [TopologicalSpace X] (a : X) (B : Set (Set X)) : Prop :=
  (∀ U ∈ B, U ∈ 𝓝 a) ∧ ∀ N ∈ 𝓝 a, ∃ U ∈ B, U ⊆ N

/-- Unfolding lemma for `IsNbhdBasis`. -/
theorem isNbhdBasis_def {X : Type*} [TopologicalSpace X] {a : X} {B : Set (Set X)} :
    IsNbhdBasis a B ↔ (∀ U ∈ B, U ∈ 𝓝 a) ∧ ∀ N ∈ 𝓝 a, ∃ U ∈ B, U ⊆ N :=
  Iff.rfl

/-- `IsNbhdBasis a B` is equivalent to `Filter.HasBasis (𝓝 a) (fun U ↦ U ∈ B) id`. -/
theorem isNbhdBasis_iff_hasBasis {X : Type*} [TopologicalSpace X] {a : X} {B : Set (Set X)} :
    IsNbhdBasis a B ↔ (𝓝 a).HasBasis (fun U ↦ U ∈ B) id := by
  rw [isNbhdBasis_def, Filter.hasBasis_iff]
  constructor
  · intro ⟨hmem, hcov⟩ N
    constructor
    · intro hN
      exact hcov N hN
    · rintro ⟨U, hU, hsub⟩
      exact mem_of_superset (hmem U hU) hsub
  · intro h
    refine ⟨fun U hU ↦ (h U).mpr ⟨U, hU, Subset.rfl⟩, fun N hN ↦ (h N).mp hN⟩

/-- In `ℝ`, the open intervals `(a - δ, a + δ)` with `δ > 0` form a filter basis for `𝓝 a`. -/
theorem real_nhds_hasBasis_Ioo (a : ℝ) :
    (𝓝 a).HasBasis (fun δ : ℝ ↦ 0 < δ) (fun δ ↦ Ioo (a - δ) (a + δ)) := by
  have hfun : (fun δ : ℝ ↦ ball a δ) = fun δ ↦ Ioo (a - δ) (a + δ) :=
    funext (Real.ball_eq_Ioo a)
  rw [← hfun]
  exact Metric.nhds_basis_ball

/-- In `ℝ`, the collection of open intervals `(a - δ, a + δ)` (`δ > 0`) is a neighborhood basis
at `a`. -/
theorem real_Ioo_isNbhdBasis (a : ℝ) :
    IsNbhdBasis a {U : Set ℝ | ∃ δ > 0, U = Ioo (a - δ) (a + δ)} := by
  rw [isNbhdBasis_def]
  refine ⟨?_, ?_⟩
  · rintro U ⟨δ, hδ, rfl⟩
    exact (real_nhds_hasBasis_Ioo a).mem_of_mem hδ
  · intro N hN
    obtain ⟨δ, hδ, hsub⟩ := (real_nhds_hasBasis_Ioo a).mem_iff.mp hN
    exact ⟨Ioo (a - δ) (a + δ), ⟨δ, hδ, rfl⟩, hsub⟩

end Section6

/-! ## Section 7: Limits -/

section Section7

/-- Convergence of a real sequence with positive index threshold `0 < N` and `n > N`. -/
theorem tendsto_real_iff_pos_gt {a : ℕ → ℝ} {b : ℝ} :
    Tendsto a atTop (𝓝 b) ↔ ∀ ε > 0, ∃ N : ℕ, 0 < N ∧ ∀ n > N, |a n - b| < ε := by
  simpa only [Real.dist_eq] using (tendsto_atTop_iff_pos_gt (X := ℝ) (a := a) (b := b))

/-- Convergence of a real sequence with strict index threshold `n > N`. -/
theorem tendsto_real_iff_gt {a : ℕ → ℝ} {b : ℝ} :
    Tendsto a atTop (𝓝 b) ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n > N, |a n - b| < ε := by
  simpa only [Real.dist_eq] using (tendsto_atTop_iff_gt (X := ℝ) (a := a) (b := b))

/-- Metric sequence convergence iff distances to the limit converge to `0`. -/
theorem tendsto_iff_dist_tendsto_zero {X : Type*} [MetricSpace X] {a : ℕ → X} {b : X} :
    Tendsto a atTop (𝓝 b) ↔ Tendsto (fun n ↦ dist (a n) b) atTop (𝓝 0) :=
  _root_.tendsto_iff_dist_tendsto_zero

/-- Neighborhood formulation of sequence convergence in a metric space. -/
theorem tendsto_iff_mem_nhds {X : Type*} [MetricSpace X] {a : ℕ → X} {b : X} :
    Tendsto a atTop (𝓝 b) ↔ ∀ V ∈ 𝓝 b, ∃ N : ℕ, ∀ n > N, a n ∈ V := by
  constructor
  · intro ha V hV
    obtain ⟨ε, hε, hball⟩ := isMetricNbhd_iff_mem_nhds.mpr hV
    obtain ⟨N, hN⟩ := tendsto_atTop_iff_gt.mp ha ε hε
    exact ⟨N, fun n hn ↦ hball (mem_ball_iff'.mpr (hN n hn))⟩
  · intro h
    rw [tendsto_atTop_iff_gt]
    intro ε hε
    obtain ⟨N, hN⟩ := h (ball b ε) (isMetricNbhd_iff_mem_nhds.mp ⟨ε, hε, Subset.rfl⟩)
    exact ⟨N, fun n hn ↦ mem_ball_iff'.mp (hN n hn)⟩

/-- Planar sequence `a_n = (1 / (n + 1), (-1)^n / (n + 1))` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def altSeq2 (n : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[1 / ((n : ℝ) + 1), (-1 : ℝ) ^ n / ((n : ℝ) + 1)]

/-- Coordinate evaluation of `altSeq2`. -/
@[simp]
theorem altSeq2_zero (n : ℕ) : altSeq2 n 0 = 1 / ((n : ℝ) + 1) := rfl

/-- Second coordinate evaluation of `altSeq2`. -/
@[simp]
theorem altSeq2_one (n : ℕ) : altSeq2 n 1 = (-1 : ℝ) ^ n / ((n : ℝ) + 1) := rfl

/-- The Euclidean distance from `altSeq2 n` to the origin is `√2 / (n + 1)`. -/
theorem euclidean_alt_seq_dist (n : ℕ) :
    dist (altSeq2 n) 0 = √2 / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [PiLp.zero_apply, Real.dist_eq, sub_zero, altSeq2_zero, altSeq2_one]
  have hsq0 : |1 / ((n : ℝ) + 1)| ^ 2 = 1 / ((n : ℝ) + 1) ^ 2 := by
    rw [sq_abs, div_pow, one_pow]
  have hsq1 : |(-1 : ℝ) ^ n / ((n : ℝ) + 1)| ^ 2 = 1 / ((n : ℝ) + 1) ^ 2 := by
    rw [sq_abs, div_pow, ← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow]
  rw [hsq0, hsq1, ← two_mul, mul_one_div, Real.sqrt_div two_pos.le,
    Real.sqrt_sq hn.le]

/-- The planar sequence `altSeq2` converges to `0` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem euclidean_alt_seq_tendsto_zero :
    Tendsto altSeq2 atTop (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [euclidean_alt_seq_dist, div_eq_mul_one_div √2]
  simpa using tendsto_const_nhds.mul tendsto_one_div_add_one_zero

/-- Sequential characterization of continuity at `a` between metric spaces. -/
theorem continuousAt_iff_seq_tendsto {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} {a : X} :
    ContinuousAt f a ↔
      ∀ u : ℕ → X, Tendsto u atTop (𝓝 a) → Tendsto (f ∘ u) atTop (𝓝 (f a)) := by
  constructor
  · intro hf u hu
    rw [tendsto_iff_mem_nhds]
    intro V hV
    have hpre : f ⁻¹' V ∈ 𝓝 a := continuousAt_iff_preimage_mem_nhds.mp hf V hV
    exact tendsto_iff_mem_nhds.mp hu (f ⁻¹' V) hpre
  · intro hseq
    by_contra hnot
    rw [continuousAt_iff_nhds_image] at hnot
    push Not at hnot
    obtain ⟨V, hV, hbad⟩ := hnot
    have hchoice : ∀ n : ℕ, ∃ x ∈ ball a (1 / ((n : ℝ) + 1)), f x ∉ V := by
      intro n
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hnbhd : ball a (1 / ((n : ℝ) + 1)) ∈ 𝓝 a :=
        isMetricNbhd_iff_mem_nhds.mp ⟨1 / ((n : ℝ) + 1), hn, Subset.rfl⟩
      have hnsub := hbad (ball a (1 / ((n : ℝ) + 1))) hnbhd
      rw [Set.not_subset] at hnsub
      obtain ⟨y, hyimg, hyV⟩ := hnsub
      obtain ⟨x, hxball, rfl⟩ := hyimg
      exact ⟨x, hxball, hyV⟩
    choose u hu_ball hu_notV using hchoice
    have hu_lim : Tendsto u atTop (𝓝 a) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) tendsto_one_div_add_one_zero
      exact (mem_ball_iff'.mp (hu_ball n)).le
    have hfu_lim : Tendsto (f ∘ u) atTop (𝓝 (f a)) := hseq u hu_lim
    obtain ⟨N, hN⟩ := tendsto_iff_mem_nhds.mp hfu_lim V hV
    exact hu_notV (N + 1) (hN (N + 1) (Nat.lt_succ_self N))

/-- Sequential continuity of `x ↦ x ^ 2` at `a = 2`. -/
theorem sq_seq_tendsto_at_two {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 2)) :
    Tendsto (fun n ↦ (u n) ^ 2) atTop (𝓝 4) := by
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ 2) 2 := continuousAt_real_sq 2
  have hres := (continuousAt_iff_seq_tendsto.mp hcont) u hu
  norm_num at hres
  exact hres

/-- Step function equal to `0` on `x < 0` and `1` on `x ≥ 0`. -/
noncomputable def stepFun (x : ℝ) : ℝ :=
  if x < 0 then 0 else 1

/-- Unfolding lemma for `stepFun`. -/
theorem stepFun_def (x : ℝ) : stepFun x = if x < 0 then 0 else 1 := rfl

/-- Evaluation of `stepFun` on negative reals. -/
@[simp]
theorem stepFun_of_neg {x : ℝ} (hx : x < 0) : stepFun x = 0 :=
  ite_eq_left_iff.mpr fun h ↦ (h hx).elim

/-- Evaluation of `stepFun` on nonnegative reals. -/
@[simp]
theorem stepFun_of_nonneg {x : ℝ} (hx : 0 ≤ x) : stepFun x = 1 :=
  ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge hx h).elim

/-- The sequence `-1 / (n + 1)` converges to `0` in `ℝ`. -/
theorem tendsto_neg_one_div_add_one_zero :
    Tendsto (fun n : ℕ ↦ -(1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have h : (fun n : ℕ ↦ -(1 : ℝ) / ((n : ℝ) + 1)) = fun n : ℕ ↦ -((1 : ℝ) / ((n : ℝ) + 1)) := by
    ext n
    ring
  rw [h, ← neg_zero]
  exact tendsto_one_div_add_one_zero.neg

/-- On `-1 / (n + 1)`, the step function evaluates identically to `0`. -/
theorem stepFun_neg_one_div_add_one (n : ℕ) :
    stepFun (-(1 : ℝ) / ((n : ℝ) + 1)) = 0 := by
  apply stepFun_of_neg
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  exact div_neg_of_neg_of_pos neg_one_lt_zero hn

/-- `stepFun` is discontinuous at `0`, witnessed by `-1 / (n + 1)`. -/
theorem stepFun_not_continuousAt_zero : ¬ ContinuousAt stepFun 0 := by
  intro hcont
  have hseq : Tendsto (fun n : ℕ ↦ stepFun (-(1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (stepFun 0)) :=
    (continuousAt_iff_seq_tendsto.mp hcont) _ tendsto_neg_one_div_add_one_zero
  simp_rw [stepFun_neg_one_div_add_one, stepFun_of_nonneg le_rfl] at hseq
  have h01 : (0 : ℝ) = 1 := tendsto_const_nhds_iff.mp hseq
  exact zero_ne_one h01

/-- Explicit upper-bound characterization of `IsLUB` in `ℝ`. -/
theorem isLUB_iff_bounds {A : Set ℝ} {b : ℝ} :
    IsLUB A b ↔ b ∈ upperBounds A ∧ ∀ u ∈ upperBounds A, b ≤ u :=
  Iff.rfl

/-- Explicit lower-bound characterization of `IsGLB` in `ℝ`. -/
theorem isGLB_iff_bounds {A : Set ℝ} {c : ℝ} :
    IsGLB A c ↔ c ∈ lowerBounds A ∧ ∀ l ∈ lowerBounds A, l ≤ c :=
  Iff.rfl

/-- A subset `A ⊆ ℝ` is bounded if it has both an upper bound and a lower bound. -/
def IsBoundedReal (A : Set ℝ) : Prop :=
  BddAbove A ∧ BddBelow A

/-- Unfolding lemma for `IsBoundedReal`. -/
theorem isBoundedReal_def {A : Set ℝ} : IsBoundedReal A ↔ BddAbove A ∧ BddBelow A :=
  Iff.rfl

/-- `1` is an upper bound of `{(1 : ℝ) / ((n : ℝ) + 1) | n : ℕ}`. -/
theorem harmonicSet_one_mem_upperBounds :
    (1 : ℝ) ∈ upperBounds {(1 : ℝ) / ((n : ℝ) + 1) | n : ℕ} := by
  rintro x ⟨n, rfl⟩
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact div_le_one_of_le₀ hn (by positivity)

/-- `0` is a lower bound of `{(1 : ℝ) / ((n : ℝ) + 1) | n : ℕ}`. -/
theorem harmonicSet_zero_mem_lowerBounds :
    (0 : ℝ) ∈ lowerBounds {(1 : ℝ) / ((n : ℝ) + 1) | n : ℕ} := by
  rintro x ⟨n, rfl⟩
  positivity

/-- The set `{(1 : ℝ) / ((n : ℝ) + 1) | n : ℕ}` is bounded in `ℝ`. -/
theorem harmonicSet_isBounded :
    IsBoundedReal {(1 : ℝ) / ((n : ℝ) + 1) | n : ℕ} :=
  ⟨⟨1, harmonicSet_one_mem_upperBounds⟩, ⟨0, harmonicSet_zero_mem_lowerBounds⟩⟩

/-- `1` is the least upper bound of `{(1 : ℝ) / ((n : ℝ) + 1) | n : ℕ}` in `ℝ`. -/
theorem harmonicSet_isLUB :
    IsLUB {(1 : ℝ) / ((n : ℝ) + 1) | n : ℕ} 1 :=
  ⟨harmonicSet_one_mem_upperBounds, fun _ hu ↦ hu ⟨0, by norm_num⟩⟩

/-- `0` is the greatest lower bound of `{(1 : ℝ) / ((n : ℝ) + 1) | n : ℕ}` in `ℝ`. -/
theorem harmonicSet_isGLB :
    IsGLB {(1 : ℝ) / ((n : ℝ) + 1) | n : ℕ} 0 := by
  refine ⟨harmonicSet_zero_mem_lowerBounds, fun l hl ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / l)
  have hmem : (1 : ℝ) / ((n : ℝ) + 1) ∈ {(1 : ℝ) / ((k : ℝ) + 1) | k : ℕ} := ⟨n, rfl⟩
  have hle : l ≤ 1 / ((n : ℝ) + 1) := hl hmem
  have hmul : ((n : ℝ) + 1) * l ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hle
  have h1n : (n : ℝ) + 1 ≤ 1 / l := (le_div_iff₀ hlt).mpr hmul
  linarith

/-- `sSup {(1 : ℝ) / ((n : ℝ) + 1) | n : ℕ} = 1` in `ℝ`. -/
theorem harmonicSet_sSup :
    sSup {(1 : ℝ) / ((n : ℝ) + 1) | n : ℕ} = 1 :=
  harmonicSet_isLUB.csSup_eq ⟨1, 0, by norm_num⟩

/-- `sInf {(1 : ℝ) / ((n : ℝ) + 1) | n : ℕ} = 0` in `ℝ`. -/
theorem harmonicSet_sInf :
    sInf {(1 : ℝ) / ((n : ℝ) + 1) | n : ℕ} = 0 :=
  harmonicSet_isGLB.csInf_eq ⟨1, 0, by norm_num⟩

/-- Any greatest lower bound `b` of `A ⊆ ℝ` is approximated from above within `ε > 0`. -/
theorem isGLB_exists_sub_lt {A : Set ℝ} {b : ℝ} (hb : IsGLB A b) :
    ∀ ε > 0, ∃ x ∈ A, x - b < ε := by
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hlow : b + ε ∈ lowerBounds A := fun x hx ↦ by linarith [hnot x hx]
  have hle : b + ε ≤ b := hb.2 hlow
  linarith

/-- For a nonempty bounded-below set `A ⊆ ℝ`, every `ε > 0` admits `x ∈ A` with `x - sInf A < ε`. -/
theorem exists_mem_sub_sInf_lt {A : Set ℝ} (hne : A.Nonempty) (hbdd : BddBelow A) :
    ∀ ε > 0, ∃ x ∈ A, x - sInf A < ε :=
  isGLB_exists_sub_lt (isGLB_csInf hne hbdd)

/-- Every nonempty bounded-below set `A ⊆ ℝ` contains a sequence converging to `sInf A`. -/
theorem exists_seq_mem_tendsto_sInf {A : Set ℝ} (hne : A.Nonempty) (hbdd : BddBelow A) :
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ A) ∧ Tendsto u atTop (𝓝 (sInf A)) := by
  have hchoice : ∀ n : ℕ, ∃ x ∈ A, x - sInf A < 1 / ((n : ℝ) + 1) :=
    fun n ↦ exists_mem_sub_sInf_lt hne hbdd (1 / ((n : ℝ) + 1)) (by positivity)
  choose u huA hu_lt using hchoice
  refine ⟨u, huA, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) tendsto_one_div_add_one_zero
  have hle : sInf A ≤ u n := csInf_le hbdd (huA n)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
  exact (hu_lt n).le

/-- The sequence `1 / (n + 1)` lies in `{(1 : ℝ) / ((n : ℝ) + 1) | n : ℕ}` and converges to its
infimum. -/
theorem harmonicSet_seq_tendsto_sInf :
    (∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ∈ {(1 : ℝ) / ((k : ℝ) + 1) | k : ℕ}) ∧
      Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop
        (𝓝 (sInf {(1 : ℝ) / ((k : ℝ) + 1) | k : ℕ})) := by
  refine ⟨fun n ↦ ⟨n, rfl⟩, ?_⟩
  rw [harmonicSet_sInf]
  exact tendsto_one_div_add_one_zero

/-- `Metric.infDist a A` is the greatest lower bound of `{dist a x | x ∈ A}` for `A.Nonempty`. -/
theorem isGLB_dist_infDist {X : Type*} [MetricSpace X] (a : X) {A : Set X} (hne : A.Nonempty) :
    IsGLB ((fun x ↦ dist a x) '' A) (infDist a A) :=
  Metric.isGLB_infDist hne

/-- `Metric.infDist a A` equals `sInf ((fun x ↦ dist a x) '' A)` for nonempty `A`. -/
theorem infDist_eq_sInf_image {X : Type*} [MetricSpace X] (a : X) {A : Set X}
    (hne : A.Nonempty) :
    infDist a A = sInf ((fun x ↦ dist a x) '' A) :=
  (isGLB_dist_infDist a hne).csInf_eq (hne.image _) |>.symm

/-- For any nonempty `A ⊆ X`, there is a sequence in `A` whose distances to `a` converge to
`Metric.infDist a A`. -/
theorem exists_seq_mem_tendsto_infDist {X : Type*} [MetricSpace X] (a : X) {A : Set X}
    (hne : A.Nonempty) :
    ∃ u : ℕ → X, (∀ n, u n ∈ A) ∧ Tendsto (fun n ↦ dist a (u n)) atTop (𝓝 (infDist a A)) := by
  have himg_ne : ((fun x ↦ dist a x) '' A).Nonempty := hne.image _
  have himg_bdd : BddBelow ((fun x ↦ dist a x) '' A) := by
    refine ⟨0, ?_⟩
    rintro d ⟨x, _, rfl⟩
    exact dist_nonneg
  obtain ⟨r, hr_mem, hr_lim⟩ := exists_seq_mem_tendsto_sInf himg_ne himg_bdd
  have hlifting : ∀ n : ℕ, ∃ x ∈ A, dist a x = r n := fun n ↦ hr_mem n
  choose u huA hu_dist using hlifting
  refine ⟨u, huA, ?_⟩
  rw [infDist_eq_sInf_image a hne]
  simpa only [hu_dist] using hr_lim

/-- In `ℝ`, the distance from `0` to `[1, 2]` equals `1`. -/
theorem infDist_zero_Icc_one_two :
    infDist (0 : ℝ) (Icc 1 2) = 1 := by
  have hne : (Icc (1 : ℝ) 2).Nonempty := ⟨1, left_mem_Icc.mpr (by norm_num)⟩
  apply le_antisymm
  · calc
      infDist (0 : ℝ) (Icc 1 2) ≤ dist (0 : ℝ) 1 :=
        Metric.infDist_le_dist_of_mem (left_mem_Icc.mpr (by norm_num))
      _ = 1 := by simp [Real.dist_eq]
  · rw [Metric.le_infDist hne]
    intro y hy
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (le_trans zero_le_one hy.1)]
    exact hy.1

/-- The sequence `1 + 1 / (n + 1)` lies in `[1, 2]` and its distance to `0` converges to
`Metric.infDist 0 [1, 2]`. -/
theorem tendsto_dist_zero_Icc_one_two :
    (∀ n : ℕ, (1 + 1 / ((n : ℝ) + 1)) ∈ Icc (1 : ℝ) 2) ∧
      Tendsto (fun n : ℕ ↦ dist (0 : ℝ) (1 + 1 / ((n : ℝ) + 1))) atTop
        (𝓝 (infDist (0 : ℝ) (Icc 1 2))) := by
  refine ⟨fun n ↦ ⟨?_, ?_⟩, ?_⟩
  · have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hn (by positivity)
    linarith
  · rw [infDist_zero_Icc_one_two]
    have hdist : (fun n : ℕ ↦ dist (0 : ℝ) (1 + 1 / ((n : ℝ) + 1))) =
        fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1) := by
      ext n
      have hnonneg : (0 : ℝ) ≤ 1 + 1 / ((n : ℝ) + 1) := by positivity
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hnonneg]
    rw [hdist]
    simpa using tendsto_const_nhds.add tendsto_one_div_add_one_zero

end Section7

end Papers.arxiv_2510_24997
