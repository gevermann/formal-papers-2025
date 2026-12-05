module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Proximal aiming in weak
   KAM theory with nonsmooth Lagrangian", arXiv:2506.21373, https://arxiv.org/abs/2506.21373v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21373.MoreauYosida

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Proximal Aiming Feedback Strategies and Upper Action Estimate

This module formalizes discontinuous proximal aiming feedback strategies, the Krasovskii–Subbotin
step-by-step Euler motion scheme, and the upper action estimate for Lipschitz viscosity
supersolutions on `UnitAddTorus (Fin d)`, under standard Lean axioms:

- **Configuration modulus of continuity**: partial modulus `lagrangianModulus L A δ` of a
  Lagrangian `L` on `UnitAddTorus (Fin d) × closedBall 0 A`, monotonicity in `A` and `δ`, and
  convergence to `0` as `δ → 0⁺` by compactness.
- **Proximal aiming feedback and uniform velocity bound**: predicate `IsProximalAimingVelocity`,
  canonical feedback selector `proximalAimingFeedback`, uniform Legendre maximizer radius
  `feedbackBound`, and uniform boundedness of proximal aiming velocities for Lipschitz potentials.
- **Krasovskii–Subbotin step-by-step scheme**: finite partitions `TimePartition r`, mesh size
  `TimePartition.fineness`, `uniformPartition`, mesh filter `finenessFilter r`, recursive nodes
  `eulerNodes`, piecewise trajectories and controls `eulerTrajectory` and `eulerControl` (with
  specializations `feedbackTrajectory` and `feedbackControl`), controlled-process admissibility,
  and subinterval decomposition of the Lagrangian action integral.
- **Main upper action estimate**: explicit finite-mesh error bound and asymptotic `(r + 1) ε`
  upper action bound along proximal aiming trajectories for any Lipschitz viscosity supersolution.

## Main declarations

- `Papers.arxiv_2506_21373.lagrangianModulus`,
  `Papers.arxiv_2506_21373.tendsto_lagrangianModulus_nhdsGT_zero`
- `Papers.arxiv_2506_21373.IsProximalAimingVelocity`,
  `Papers.arxiv_2506_21373.proximalAimingFeedback`,
  `Papers.arxiv_2506_21373.feedbackBound`,
  `Papers.arxiv_2506_21373.norm_proximalAimingFeedback_le_feedbackBound`,
  `Papers.arxiv_2506_21373.exists_bound_proximalAimingFeedback`
- `Papers.arxiv_2506_21373.TimePartition`,
  `Papers.arxiv_2506_21373.TimePartition.fineness`,
  `Papers.arxiv_2506_21373.uniformPartition`,
  `Papers.arxiv_2506_21373.finenessFilter`,
  `Papers.arxiv_2506_21373.eulerNodes`, `Papers.arxiv_2506_21373.eulerTrajectory`,
  `Papers.arxiv_2506_21373.eulerControl`, `Papers.arxiv_2506_21373.feedbackTrajectory`,
  `Papers.arxiv_2506_21373.feedbackControl`, `Papers.arxiv_2506_21373.isControlledProcess_euler`
- `Papers.arxiv_2506_21373.feedback_action_le_explicit`,
  `Papers.arxiv_2506_21373.feedback_upper_estimate`,
  `Papers.arxiv_2506_21373.feedback_upper_estimate_ereal`

## Source correspondence

From `th49_aiming_weak_KAM_en_ba.tex`:
- `\label{feedback:intro:omega}`: `lagrangianModulus`, `abs_sub_le_lagrangianModulus`,
  `tendsto_lagrangianModulus_nhdsGT_zero`
- `\label{feedback:intro:v_varkappa}`: `IsProximalAimingVelocity`, `proximalAimingFeedback`
- `\label{feedback:prop:bound}`: `feedbackBound`, `norm_le_feedbackBound_of_legendreMaximizer`,
  `norm_proximalAimingFeedback_le_feedbackBound`, `exists_bound_proximalAimingFeedback`
- Krasovskii–Subbotin step-by-step motion: `TimePartition`, `TimePartition.fineness`,
  `finenessFilter`, `eulerNodes`, `eulerTrajectory`, `eulerControl`, `feedbackTrajectory`,
  `feedbackControl`, `isControlledProcess_euler`
- `\label{feedback:th:main}`: `euler_aiming_action_le_explicit`, `feedback_action_le_explicit`,
  `euler_aiming_upper_estimate`, `feedback_upper_estimate`, `feedback_upper_estimate_ereal`
-/

@[expose] public section

namespace Papers.arxiv_2506_21373

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

private local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-! ### Configuration modulus of continuity of the Lagrangian -/

section LagrangianModulus

variable {d : ℕ}

/-- The product sup-metric distance on `UnitAddTorus (Fin d)` is bounded above by `torusDist`. -/
theorem dist_le_torusDist (x y : UnitAddTorus (Fin d)) : dist x y ≤ torusDist x y := by
  refine (dist_pi_le_iff (torusDist_nonneg x y)).mpr fun i ↦ ?_
  have hsq : dist (x i) (y i) ^ 2 ≤ torusDist x y ^ 2 := by
    rw [torusDist_sq_eq_sum_dist_sq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (dist (x j) (y j))) (Finset.mem_univ i)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (torusDist_nonneg x y)] at hsqrt

/-- Partial modulus of continuity `ω_A(δ)` of a Lagrangian `L` with respect to its configuration
variable on `UnitAddTorus (Fin d) × closedBall 0 A`. -/
noncomputable def lagrangianModulus
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (A δ : ℝ) : ℝ :=
  sSup {t : ℝ | ∃ (x y : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)),
    torusDist x y ≤ δ ∧ ‖v‖ ≤ A ∧ t = |L (x, v) - L (y, v)|}

lemma lagrangianModulus_def
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (A δ : ℝ) :
    lagrangianModulus L A δ =
      sSup {t : ℝ | ∃ (x y : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)),
        torusDist x y ≤ δ ∧ ‖v‖ ≤ A ∧ t = |L (x, v) - L (y, v)|} := rfl

private lemma bddAbove_lagrangianModulusSet
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hL_cont : Continuous L) (A δ : ℝ) :
    BddAbove {t : ℝ | ∃ (x y : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)),
      torusDist x y ≤ δ ∧ ‖v‖ ≤ A ∧ t = |L (x, v) - L (y, v)|} := by
  by_cases hA : 0 ≤ A
  · obtain ⟨z₀, _, hz₀⟩ := (isCompact_univ.prod
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) A)).exists_isMaxOn
      ⟨(0, 0), mem_univ 0, mem_closedBall_self hA⟩ hL_cont.abs.continuousOn
    refine ⟨2 * |L z₀|, ?_⟩; rintro _ ⟨x, y, v, -, hv, rfl⟩
    have hxv : |L (x, v)| ≤ |L z₀| :=
      hz₀ ⟨mem_univ x, by simpa [mem_closedBall, dist_zero_right] using hv⟩
    have hyv : |L (y, v)| ≤ |L z₀| :=
      hz₀ ⟨mem_univ y, by simpa [mem_closedBall, dist_zero_right] using hv⟩
    linarith [abs_sub (L (x, v)) (L (y, v))]
  · exact ⟨0, by rintro _ ⟨_, _, v, -, hv, rfl⟩; exact False.elim (hA ((norm_nonneg v).trans hv))⟩

private lemma nonempty_lagrangianModulusSet
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ) :
    {t : ℝ | ∃ (x y : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)),
      torusDist x y ≤ δ ∧ ‖v‖ ≤ A ∧ t = |L (x, v) - L (y, v)|}.Nonempty :=
  ⟨0, 0, 0, 0, by simpa using hδ, by simpa using hA, by simp⟩

/-- `lagrangianModulus L A δ` is nonnegative. -/
theorem lagrangianModulus_nonneg
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (A δ : ℝ) :
    0 ≤ lagrangianModulus L A δ := by
  rw [lagrangianModulus_def]
  exact Real.sSup_nonneg (by rintro _ ⟨_, _, _, -, -, rfl⟩; exact abs_nonneg _)

/-- At zero configuration distance `δ = 0`, `lagrangianModulus L A 0 = 0`. -/
@[simp]
theorem lagrangianModulus_zero_right
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (A : ℝ) :
    lagrangianModulus L A 0 = 0 := by
  refine le_antisymm ?_ (lagrangianModulus_nonneg L A 0)
  rw [lagrangianModulus_def]; refine Real.sSup_nonpos ?_
  rintro _ ⟨x, y, _, hxy, -, rfl⟩
  simp [torusDist_eq_zero_iff.mp (le_antisymm hxy (torusDist_nonneg x y))]

/-- Pointwise oscillation bound `|L(x, v) - L(y, v)| ≤ lagrangianModulus L A δ` whenever
`L` is continuous, `torusDist x y ≤ δ`, and `‖v‖ ≤ A`. -/
theorem abs_sub_le_lagrangianModulus
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {A δ : ℝ}
    {x y : UnitAddTorus (Fin d)} {v : EuclideanSpace ℝ (Fin d)}
    (hL_cont : Continuous L) (hxy : torusDist x y ≤ δ) (hv : ‖v‖ ≤ A) :
    |L (x, v) - L (y, v)| ≤ lagrangianModulus L A δ :=
  le_csSup (bddAbove_lagrangianModulusSet hL_cont A δ) ⟨x, y, v, hxy, hv, rfl⟩

/-- Joint monotonicity of `lagrangianModulus L A δ` in `A ≥ 0` and `δ ≥ 0`. -/
theorem lagrangianModulus_mono
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {A₁ A₂ δ₁ δ₂ : ℝ}
    (hL_cont : Continuous L) (hA₁ : 0 ≤ A₁) (hA : A₁ ≤ A₂) (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ ≤ δ₂) :
    lagrangianModulus L A₁ δ₁ ≤ lagrangianModulus L A₂ δ₂ := by
  refine csSup_le_csSup (bddAbove_lagrangianModulusSet hL_cont A₂ δ₂)
    (nonempty_lagrangianModulusSet L hA₁ hδ₁) ?_
  rintro _ ⟨x, y, v, hxy, hv, rfl⟩
  exact ⟨x, y, v, hxy.trans hδ, hv.trans hA, rfl⟩

/-- Monotonicity of `lagrangianModulus L A δ` in `δ ≥ 0` for fixed `A ≥ 0`. -/
theorem lagrangianModulus_mono_right
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {A δ₁ δ₂ : ℝ}
    (hL_cont : Continuous L) (hA : 0 ≤ A) (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ ≤ δ₂) :
    lagrangianModulus L A δ₁ ≤ lagrangianModulus L A δ₂ :=
  lagrangianModulus_mono hL_cont hA le_rfl hδ₁ hδ

/-- Monotonicity of `lagrangianModulus L A δ` in `A ≥ 0` for fixed `δ ≥ 0`. -/
theorem lagrangianModulus_mono_left
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {A₁ A₂ δ : ℝ}
    (hL_cont : Continuous L) (hA₁ : 0 ≤ A₁) (hA : A₁ ≤ A₂) (hδ : 0 ≤ δ) :
    lagrangianModulus L A₁ δ ≤ lagrangianModulus L A₂ δ :=
  lagrangianModulus_mono hL_cont hA₁ hA hδ le_rfl

/-- As `δ → 0⁺`, the configuration modulus `lagrangianModulus L A δ` converges to `0`. -/
theorem tendsto_lagrangianModulus_nhdsGT_zero
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {A : ℝ}
    (hL_cont : Continuous L) (hA : 0 ≤ A) :
    Tendsto (lagrangianModulus L A) (𝓝[>] 0) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  set K_set : Set (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) A
  obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_univ.prod (isCompact_closedBall 0 A)).uniformContinuousOn_of_continuous
      hL_cont.continuousOn) (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT (half_pos hδ₀)] with δ hδ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (lagrangianModulus_nonneg L A δ)]
  have hle : lagrangianModulus L A δ ≤ ε / 2 := by
    refine csSup_le (nonempty_lagrangianModulusSet L hA hδ.1.le) ?_
    rintro _ ⟨x, y, v, hxy, hv, rfl⟩
    have hxv : (x, v) ∈ K_set := ⟨mem_univ x, by simpa [mem_closedBall, dist_zero_right] using hv⟩
    have hyv : (y, v) ∈ K_set := ⟨mem_univ y, by simpa [mem_closedBall, dist_zero_right] using hv⟩
    have hdist : dist (x, v) (y, v) < δ₀ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact (dist_le_torusDist x y).trans_lt (hxy.trans_lt (hδ.2.trans (half_lt_self hδ₀)))
    exact le_of_lt (by simpa only [Real.dist_eq] using huc (x, v) hxv (y, v) hyv hdist)
  linarith

/-- Quantitative small-radius consequence of `tendsto_lagrangianModulus_nhdsGT_zero`: for every
`ε > 0`, there exists `δ₀ > 0` such that `lagrangianModulus L A δ ≤ ε` for all `δ ∈ [0, δ₀]`. -/
theorem exists_pos_lagrangianModulus_le
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {A ε : ℝ}
    (hL_cont : Continuous L) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ → lagrangianModulus L A δ ≤ ε := by
  have htend := (Metric.tendsto_nhds.mp (tendsto_lagrangianModulus_nhdsGT_zero hL_cont hA)) ε hε
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp htend
  refine ⟨r / 2, half_pos hr, fun δ hδ0 hδr ↦ ?_⟩
  have hmid_mem : r / 2 ∈ Metric.ball (0 : ℝ) r ∩ Set.Ioi 0 :=
    ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; exact half_lt_self hr,
      half_pos hr⟩
  have h1 : dist (lagrangianModulus L A (r / 2)) 0 < ε := hsub hmid_mem
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (lagrangianModulus_nonneg L A (r / 2))] at h1
  exact (lagrangianModulus_mono_right hL_cont hA hδ0 hδr).trans h1.le

end LagrangianModulus

/-! ### Proximal aiming feedback and uniform velocity bound -/

section ProximalAimingFeedback

variable {d : ℕ}

/-- Predicate stating that `v : ℝ^d` maximizes `w ↦ -p_κ[x] w - L(x + b_κ[x], w)`, where
`b_κ[x] = moreauMinimizer φ κ x` and `p_κ[x] = moreauSubgrad (moreauMinimizer φ κ x) κ`. -/
def IsProximalAimingVelocity
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : UnitAddTorus (Fin d) → ℝ) (κ : ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ w : EuclideanSpace ℝ (Fin d),
    -moreauSubgrad (moreauMinimizer φ κ x) κ w - L (torusShift x (moreauMinimizer φ κ x), w) ≤
      -moreauSubgrad (moreauMinimizer φ κ x) κ v - L (torusShift x (moreauMinimizer φ κ x), v)

lemma isProximalAimingVelocity_def
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : UnitAddTorus (Fin d) → ℝ) (κ : ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    IsProximalAimingVelocity L φ κ x v =
      (∀ w : EuclideanSpace ℝ (Fin d),
        -moreauSubgrad (moreauMinimizer φ κ x) κ w - L (torusShift x (moreauMinimizer φ κ x), w) ≤
          -moreauSubgrad (moreauMinimizer φ κ x) κ v -
            L (torusShift x (moreauMinimizer φ κ x), v)) := rfl

@[simp, grind =]
lemma isProximalAimingVelocity_iff
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {φ : UnitAddTorus (Fin d) → ℝ}
    {κ : ℝ} {x : UnitAddTorus (Fin d)} {v : EuclideanSpace ℝ (Fin d)} :
    IsProximalAimingVelocity L φ κ x v ↔
      ∀ w : EuclideanSpace ℝ (Fin d),
        -moreauSubgrad (moreauMinimizer φ κ x) κ w - L (torusShift x (moreauMinimizer φ κ x), w) ≤
          -moreauSubgrad (moreauMinimizer φ κ x) κ v -
            L (torusShift x (moreauMinimizer φ κ x), v) := Iff.rfl

/-- Characterization of `IsProximalAimingVelocity` via attainment of `legendreHamiltonian`. -/
theorem isProximalAimingVelocity_iff_eq_legendreHamiltonian
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {φ : UnitAddTorus (Fin d) → ℝ}
    {κ : ℝ} {x : UnitAddTorus (Fin d)} {v : EuclideanSpace ℝ (Fin d)}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L) :
    IsProximalAimingVelocity L φ κ x v ↔
      -moreauSubgrad (moreauMinimizer φ κ x) κ v - L (torusShift x (moreauMinimizer φ κ x), v) =
        legendreHamiltonian L (torusShift x (moreauMinimizer φ κ x))
          (-moreauSubgrad (moreauMinimizer φ κ x) κ) := by
  set y_x := torusShift x (moreauMinimizer φ κ x)
  set q := -moreauSubgrad (moreauMinimizer φ κ x) κ
  rw [isProximalAimingVelocity_iff]
  constructor
  · intro hv
    obtain ⟨_, _, hC⟩ := exists_maximizer_legendreHamiltonian hL_cont hL_sup ‖q‖
    obtain ⟨⟨v₀, _, hSup, _⟩, -⟩ := hC y_x q le_rfl
    exact le_antisymm (le_legendreHamiltonian hL_cont hL_sup y_x q v) (hSup ▸ hv v₀)
  · intro heq w
    have heq' : q v - L (y_x, v) = legendreHamiltonian L y_x q := heq
    change q w - L (y_x, w) ≤ q v - L (y_x, v)
    rw [heq']; exact le_legendreHamiltonian hL_cont hL_sup y_x q w

/-- Existence of a proximal aiming velocity for any continuous superlinear Lagrangian. -/
theorem exists_isProximalAimingVelocity
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (φ : UnitAddTorus (Fin d) → ℝ) (κ : ℝ) (x : UnitAddTorus (Fin d)) :
    ∃ v : EuclideanSpace ℝ (Fin d), IsProximalAimingVelocity L φ κ x v := by
  set y_x := torusShift x (moreauMinimizer φ κ x)
  set q := -moreauSubgrad (moreauMinimizer φ κ x) κ
  obtain ⟨_, _, hC⟩ := exists_maximizer_legendreHamiltonian hL_cont hL_sup ‖q‖
  obtain ⟨⟨v₀, _, _, hmax⟩, -⟩ := hC y_x q le_rfl
  exact ⟨v₀, hmax⟩

/-- Canonical proximal aiming feedback strategy choosing a maximizer of
`w ↦ -p_κ[x] w - L(x + b_κ[x], w)` when one exists (and `0` otherwise). -/
noncomputable def proximalAimingFeedback
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : UnitAddTorus (Fin d) → ℝ) (κ : ℝ) (x : UnitAddTorus (Fin d)) :
    EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ v : EuclideanSpace ℝ (Fin d), IsProximalAimingVelocity L φ κ x v
    then h.choose else 0

/-- When `L` is continuous and superlinear, `proximalAimingFeedback L φ κ x` satisfies
`IsProximalAimingVelocity L φ κ x`. -/
theorem isProximalAimingVelocity_proximalAimingFeedback
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (φ : UnitAddTorus (Fin d) → ℝ) (κ : ℝ) (x : UnitAddTorus (Fin d)) :
    IsProximalAimingVelocity L φ κ x (proximalAimingFeedback L φ κ x) := by
  classical
  have hex := exists_isProximalAimingVelocity hL_cont hL_sup φ κ x
  dsimp only [proximalAimingFeedback]; split_ifs; exact hex.choose_spec

/-- Legendre–Fenchel attainment identity for `proximalAimingFeedback`. -/
theorem proximalAimingFeedback_eq_legendreHamiltonian
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (φ : UnitAddTorus (Fin d) → ℝ) (κ : ℝ) (x : UnitAddTorus (Fin d)) :
    -moreauSubgrad (moreauMinimizer φ κ x) κ (proximalAimingFeedback L φ κ x) -
        L (torusShift x (moreauMinimizer φ κ x), proximalAimingFeedback L φ κ x) =
      legendreHamiltonian L (torusShift x (moreauMinimizer φ κ x))
        (-moreauSubgrad (moreauMinimizer φ κ x) κ) :=
  (isProximalAimingVelocity_iff_eq_legendreHamiltonian hL_cont hL_sup).mp
    (isProximalAimingVelocity_proximalAimingFeedback hL_cont hL_sup φ κ x)

private def IsLegendreMaximizerBound
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (K C : ℝ) : Prop :=
  1 ≤ C ∧
    ∀ (x : UnitAddTorus (Fin d)) (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), ‖p‖ ≤ K →
      (∃ v₀ : EuclideanSpace ℝ (Fin d), ‖v₀‖ ≤ C ∧
        legendreHamiltonian L x p = p v₀ - L (x, v₀) ∧
        ∀ v : EuclideanSpace ℝ (Fin d), p v - L (x, v) ≤ p v₀ - L (x, v₀)) ∧
      ∀ v : EuclideanSpace ℝ (Fin d),
        p v - L (x, v) = legendreHamiltonian L x p → ‖v‖ ≤ C

/-- Uniform velocity bound `C ≥ 1` for Legendre–Fenchel maximizers over momenta of norm `≤ K`. -/
noncomputable def feedbackBound
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (K : ℝ) : ℝ := by
  classical
  exact if h : ∃ C : ℝ, 1 ≤ C ∧
      ∀ (x : UnitAddTorus (Fin d)) (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), ‖p‖ ≤ K →
        (∃ v₀ : EuclideanSpace ℝ (Fin d), ‖v₀‖ ≤ C ∧
          legendreHamiltonian L x p = p v₀ - L (x, v₀) ∧
          ∀ v : EuclideanSpace ℝ (Fin d), p v - L (x, v) ≤ p v₀ - L (x, v₀)) ∧
        ∀ v : EuclideanSpace ℝ (Fin d),
          p v - L (x, v) = legendreHamiltonian L x p → ‖v‖ ≤ C
    then h.choose else 1

/-- `feedbackBound L K` is always at least `1`. -/
theorem one_le_feedbackBound
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (K : ℝ) :
    1 ≤ feedbackBound L K := by
  classical
  dsimp only [feedbackBound]; split_ifs with h
  · exact h.choose_spec.1
  · exact le_rfl

/-- `feedbackBound L K` is strictly positive. -/
theorem feedbackBound_pos
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (K : ℝ) :
    0 < feedbackBound L K :=
  lt_of_lt_of_le zero_lt_one (one_le_feedbackBound L K)

/-- `feedbackBound L K` is nonnegative. -/
theorem feedbackBound_nonneg
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (K : ℝ) :
    0 ≤ feedbackBound L K :=
  (feedbackBound_pos L K).le

private lemma isLegendreMaximizerBound_feedbackBound
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L) (K : ℝ) :
    IsLegendreMaximizerBound L K (feedbackBound L K) := by
  classical
  have hex := exists_maximizer_legendreHamiltonian hL_cont hL_sup K
  dsimp only [feedbackBound]; split_ifs; exact hex.choose_spec

/-- For any `x` and `p` with `‖p‖ ≤ K`, there exists a maximizer `v₀` of `v ↦ (-p) v - L(x, v)`
attaining `legendreHamiltonian L x (-p)` with `‖v₀‖ ≤ feedbackBound L K`. -/
theorem exists_legendreMaximizer_le_feedbackBound
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (x : UnitAddTorus (Fin d)) {p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} (hp : ‖p‖ ≤ K) :
    ∃ v₀ : EuclideanSpace ℝ (Fin d), ‖v₀‖ ≤ feedbackBound L K ∧
      (-p) v₀ - L (x, v₀) = legendreHamiltonian L x (-p) ∧
      ∀ v : EuclideanSpace ℝ (Fin d), (-p) v - L (x, v) ≤ (-p) v₀ - L (x, v₀) := by
  obtain ⟨⟨v₀, hv₀, hSup, hmax⟩, -⟩ :=
    (isLegendreMaximizerBound_feedbackBound hL_cont hL_sup K).2 x (-p)
      (by simpa only [norm_neg] using hp)
  exact ⟨v₀, hv₀, hSup.symm, hmax⟩

/-- Unsigned momentum variant of `exists_legendreMaximizer_le_feedbackBound`: for `‖p‖ ≤ K`,
`legendreHamiltonian L x p` is attained at some `v₀` with `‖v₀‖ ≤ feedbackBound L K`. -/
theorem exists_legendreMaximizer_pos_le_feedbackBound
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (x : UnitAddTorus (Fin d)) {p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} (hp : ‖p‖ ≤ K) :
    ∃ v₀ : EuclideanSpace ℝ (Fin d), ‖v₀‖ ≤ feedbackBound L K ∧
      p v₀ - L (x, v₀) = legendreHamiltonian L x p ∧
      ∀ v : EuclideanSpace ℝ (Fin d), p v - L (x, v) ≤ p v₀ - L (x, v₀) := by
  obtain ⟨⟨v₀, hv₀, hSup, hmax⟩, -⟩ :=
    (isLegendreMaximizerBound_feedbackBound hL_cont hL_sup K).2 x p hp
  exact ⟨v₀, hv₀, hSup.symm, hmax⟩

/-- Every maximizer `v` satisfying `(-p) v - L(x, v) = legendreHamiltonian L x (-p)` for `‖p‖ ≤ K`
satisfies `‖v‖ ≤ feedbackBound L K`. -/
theorem norm_le_feedbackBound_of_legendreMaximizer
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ}
    {x : UnitAddTorus (Fin d)} {p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {v : EuclideanSpace ℝ (Fin d)}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hp : ‖p‖ ≤ K) (hv : (-p) v - L (x, v) = legendreHamiltonian L x (-p)) :
    ‖v‖ ≤ feedbackBound L K :=
  ((isLegendreMaximizerBound_feedbackBound hL_cont hL_sup K).2 x (-p)
    (by simpa only [norm_neg] using hp)).2 v hv

/-- Every proximal aiming velocity for a `K`-Lipschitz potential `φ` and `κ > 0` has norm bounded
by `feedbackBound L K`. -/
theorem norm_le_feedbackBound_of_isProximalAimingVelocity
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {φ : UnitAddTorus (Fin d) → ℝ}
    {K κ : ℝ} {x : UnitAddTorus (Fin d)} {v : EuclideanSpace ℝ (Fin d)}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hφ : IsTorusLipschitz K φ) (hκ : 0 < κ) (hv : IsProximalAimingVelocity L φ κ x v) :
    ‖v‖ ≤ feedbackBound L K :=
  norm_le_feedbackBound_of_legendreMaximizer hL_cont hL_sup
    (norm_moreauSubgrad_moreauMinimizer_le hφ hκ x)
    ((isProximalAimingVelocity_iff_eq_legendreHamiltonian hL_cont hL_sup).mp hv)

/-- Uniform norm bound `‖proximalAimingFeedback L φ κ x‖ ≤ feedbackBound L K` for all `κ > 0`
and `x : UnitAddTorus (Fin d)`. -/
theorem norm_proximalAimingFeedback_le_feedbackBound
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {φ : UnitAddTorus (Fin d) → ℝ}
    {K κ : ℝ} (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hφ : IsTorusLipschitz K φ) (hκ : 0 < κ) (x : UnitAddTorus (Fin d)) :
    ‖proximalAimingFeedback L φ κ x‖ ≤ feedbackBound L K :=
  norm_le_feedbackBound_of_isProximalAimingVelocity hL_cont hL_sup hφ hκ
    (isProximalAimingVelocity_proximalAimingFeedback hL_cont hL_sup φ κ x)

/-- Uniform boundedness of proximal aiming feedback velocities across all `κ > 0` and `x ∈ 𝕋^d`. -/
theorem exists_bound_proximalAimingFeedback
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {φ : UnitAddTorus (Fin d) → ℝ}
    {K : ℝ} (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hφ : IsTorusLipschitz K φ) :
    ∃ C₃ : ℝ, ∀ κ > 0, ∀ x : UnitAddTorus (Fin d),
      ‖proximalAimingFeedback L φ κ x‖ ≤ C₃ ∧
        ∀ v : EuclideanSpace ℝ (Fin d), IsProximalAimingVelocity L φ κ x v → ‖v‖ ≤ C₃ :=
  ⟨feedbackBound L K, fun _ hκ x ↦
    ⟨norm_proximalAimingFeedback_le_feedbackBound hL_cont hL_sup hφ hκ x,
      fun _ hv ↦ norm_le_feedbackBound_of_isProximalAimingVelocity hL_cont hL_sup hφ hκ hv⟩⟩

end ProximalAimingFeedback

/-! ### Krasovskii–Subbotin step-by-step Euler scheme and fineness filter -/

section KrasovskiiSubbotinScheme

variable {d : ℕ}

/-- Finite partition `0 = t₀ < t₁ < ⋯ < tₙ = r` of the time interval `[0, r]`. -/
@[ext]
structure TimePartition (r : ℝ) where
  /-- Number of subintervals in the partition. -/
  n : ℕ
  /-- Positivity of the number of subintervals. -/
  hn : 0 < n
  /-- Partition nodes `t₀, …, tₙ`. -/
  pts : Fin (n + 1) → ℝ
  /-- Left endpoint condition `t₀ = 0`. -/
  pts_zero : pts 0 = 0
  /-- Right endpoint condition `tₙ = r`. -/
  pts_last : pts (Fin.last n) = r
  /-- Strict monotonicity of the partition nodes. -/
  strictMono : StrictMono pts

/-- Any `TimePartition r` witnesses `0 < r`. -/
theorem TimePartition.pos {r : ℝ} (Δ : TimePartition r) : 0 < r := by
  have hlt : (0 : Fin (Δ.n + 1)) < Fin.last Δ.n := Fin.lt_def.mpr (by simpa using Δ.hn)
  simpa only [Δ.pts_zero, Δ.pts_last] using Δ.strictMono hlt

/-- Every node of `Δ : TimePartition r` is nonnegative. -/
theorem TimePartition.pts_nonneg {r : ℝ} (Δ : TimePartition r) (j : Fin (Δ.n + 1)) :
    0 ≤ Δ.pts j := by
  simpa only [Δ.pts_zero] using Δ.strictMono.monotone (Fin.zero_le j)

/-- Every node of `Δ : TimePartition r` is at most `r`. -/
theorem TimePartition.pts_le {r : ℝ} (Δ : TimePartition r) (j : Fin (Δ.n + 1)) :
    Δ.pts j ≤ r := by
  simpa only [Δ.pts_last] using Δ.strictMono.monotone (Fin.le_last j)

/-- Every node of `Δ : TimePartition r` lies in `Set.Icc 0 r`. -/
theorem TimePartition.pts_mem_Icc {r : ℝ} (Δ : TimePartition r) (j : Fin (Δ.n + 1)) :
    Δ.pts j ∈ Set.Icc 0 r :=
  ⟨Δ.pts_nonneg j, Δ.pts_le j⟩

/-- Every step length `t_{i+1} - t_i` of `Δ : TimePartition r` is strictly positive. -/
theorem TimePartition.step_pos {r : ℝ} (Δ : TimePartition r) (i : Fin Δ.n) :
    0 < Δ.pts i.succ - Δ.pts i.castSucc := by
  have hlt : i.castSucc < i.succ := Fin.lt_def.mpr (by rw [Fin.val_castSucc, Fin.val_succ]; omega)
  exact sub_pos.mpr (Δ.strictMono hlt)

/-- Telescoping sum identity across the nodes of `Fin (m + 1)`. -/
theorem sum_fin_succ_sub_castSucc {G : Type*} [AddCommGroup G] (m : ℕ) (f : Fin (m + 1) → G) :
    ∑ i : Fin m, (f i.succ - f i.castSucc) = f (Fin.last m) - f 0 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hstep :
        (∑ i : Fin k, (f i.castSucc.succ - f i.castSucc.castSucc)) =
          ∑ i : Fin k, (f (i.succ.castSucc) - f i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by
        have h1 : i.castSucc.succ = i.succ.castSucc := by ext; simp
        rw [h1]
    rw [hstep, ih (fun j ↦ f j.castSucc)]
    simp only [Fin.castSucc_zero, Fin.succ_last]; abel

/-- The sum of all subinterval lengths of `Δ : TimePartition r` equals `r`. -/
theorem TimePartition.sum_pts_sub {r : ℝ} (Δ : TimePartition r) :
    ∑ i : Fin Δ.n, (Δ.pts i.succ - Δ.pts i.castSucc) = r := by
  rw [sum_fin_succ_sub_castSucc Δ.n Δ.pts, Δ.pts_last, Δ.pts_zero, sub_zero]

/-- Fineness (mesh size) `d(Δ) = max_{0 ≤ i < n} (t_{i+1} - t_i)` of a partition `Δ`. -/
def TimePartition.fineness {r : ℝ} (Δ : TimePartition r) : ℝ :=
  Finset.univ.sup'
    (by exact Fin.pos_iff_nonempty.mp Δ.hn |>.elim fun i ↦ ⟨i, Finset.mem_univ i⟩)
    (fun i : Fin Δ.n ↦ Δ.pts i.succ - Δ.pts i.castSucc)

lemma TimePartition.fineness_def {r : ℝ} (Δ : TimePartition r) :
    Δ.fineness =
      Finset.univ.sup'
        (by exact Fin.pos_iff_nonempty.mp Δ.hn |>.elim fun i ↦ ⟨i, Finset.mem_univ i⟩)
        (fun i : Fin Δ.n ↦ Δ.pts i.succ - Δ.pts i.castSucc) := rfl

/-- Each step `t_{i+1} - t_i` is bounded above by `Δ.fineness`. -/
theorem TimePartition.step_le_fineness {r : ℝ} (Δ : TimePartition r) (i : Fin Δ.n) :
    Δ.pts i.succ - Δ.pts i.castSucc ≤ Δ.fineness :=
  Finset.le_sup' (fun j : Fin Δ.n ↦ Δ.pts j.succ - Δ.pts j.castSucc) (Finset.mem_univ i)

/-- The fineness of any `TimePartition r` is strictly positive. -/
theorem TimePartition.fineness_pos {r : ℝ} (Δ : TimePartition r) : 0 < Δ.fineness :=
  (Δ.step_pos ⟨0, Δ.hn⟩).trans_le (Δ.step_le_fineness ⟨0, Δ.hn⟩)

/-- Uniform partition of `[0, r]` into `N > 0` equal subintervals of length `r / N`. -/
noncomputable def uniformPartition (r : ℝ) (hr : 0 < r) (N : ℕ) (hN : 0 < N) :
    TimePartition r where
  n := N
  hn := by exact hN
  pts i := ((i : ℕ) : ℝ) * r / (N : ℝ)
  pts_zero := by simp
  pts_last := by
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp [Fin.val_last, mul_div_cancel_left₀ r hN_ne]
  strictMono := by
    intro i j hij
    have hij_real : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp hij)
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hij_real hr) (Nat.cast_pos.mpr hN)

@[simp, grind =]
lemma uniformPartition_pts (r : ℝ) (hr : 0 < r) (N : ℕ) (hN : 0 < N) (i : Fin (N + 1)) :
    (uniformPartition r hr N hN).pts i = ((i : ℕ) : ℝ) * r / (N : ℝ) := rfl

/-- The fineness of `uniformPartition r hr N hN` equals `r / N`. -/
@[simp]
theorem fineness_uniformPartition (r : ℝ) (hr : 0 < r) (N : ℕ) (hN : 0 < N) :
    (uniformPartition r hr N hN).fineness = r / (N : ℝ) := by
  have hstep : ∀ i : Fin N,
      (uniformPartition r hr N hN).pts i.succ -
        (uniformPartition r hr N hN).pts i.castSucc = r / (N : ℝ) := fun i ↦ by
    simp only [uniformPartition_pts, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  refine le_antisymm ?_ ?_
  · rw [TimePartition.fineness_def]
    exact Finset.sup'_le _ _ fun i _ ↦ (hstep i).le
  · exact (hstep ⟨0, hN⟩).symm.le.trans ((uniformPartition r hr N hN).step_le_fineness ⟨0, hN⟩)

/-- For every `r > 0` and `δ > 0`, there exists a partition of `[0, r]` with fineness `≤ δ`. -/
theorem exists_timePartition_fineness_le {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ Δ : TimePartition r, Δ.fineness ≤ δ := by
  obtain ⟨M, hM⟩ := exists_nat_gt (r / δ)
  set N : ℕ := M + 1
  have hN : 0 < N := Nat.succ_pos M
  refine ⟨uniformPartition r hr N hN, ?_⟩
  rw [fineness_uniformPartition]
  have hlt : r / δ < (N : ℝ) := hM.trans (by exact_mod_cast Nat.lt_succ_self M)
  have hr_lt : r < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hlt
  exact (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr (by linarith)

/-- Filter on `TimePartition r` representing mesh refinement `d(Δ) → 0⁺`. -/
def finenessFilter (r : ℝ) : Filter (TimePartition r) :=
  Filter.comap TimePartition.fineness (𝓝[>] 0)

lemma finenessFilter_def (r : ℝ) :
    finenessFilter r = Filter.comap TimePartition.fineness (𝓝[>] 0) := rfl

/-- When `0 < r`, `finenessFilter r` is nontrivial (`NeBot`). -/
theorem finenessFilter_neBot {r : ℝ} (hr : 0 < r) : (finenessFilter r).NeBot := by
  rw [finenessFilter_def, Filter.comap_neBot_iff]
  intro s hs
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hs
  obtain ⟨Δ, hΔ⟩ := exists_timePartition_fineness_le hr (half_pos hε)
  refine ⟨Δ, hsub ⟨?_, Δ.fineness_pos⟩⟩
  rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos Δ.fineness_pos]
  exact hΔ.trans_lt (half_lt_self hε)

/-- Eventually along `finenessFilter r`, the partition fineness is at most `δ` for any `δ > 0`. -/
theorem eventually_fineness_le {r δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ Δ : TimePartition r in finenessFilter r, Δ.fineness ≤ δ := by
  rw [finenessFilter_def, Filter.eventually_comap]
  filter_upwards [Ioc_mem_nhdsGT hδ] with _ hs _ hΔ
  exact hΔ ▸ hs.2

/-- Recursive Euler node sequence `x₀ = y`, `x_{i+1} = x_i + (t_{i+1} - t_i) fb(x_i)` along a
partition `Δ : TimePartition r`. -/
noncomputable def eulerNodes
    (fb : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : UnitAddTorus (Fin d)) (r : ℝ) (Δ : TimePartition r)
    (j : Fin (Δ.n + 1)) : UnitAddTorus (Fin d) :=
  Fin.induction (motive := fun _ ↦ UnitAddTorus (Fin d)) y
    (fun i prev ↦ torusShift prev ((Δ.pts i.succ - Δ.pts i.castSucc) • fb prev)) j

@[simp, grind =]
theorem eulerNodes_zero
    (fb : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : UnitAddTorus (Fin d)) (r : ℝ) (Δ : TimePartition r) :
    eulerNodes fb y r Δ 0 = y := by
  simp [eulerNodes]

@[simp, grind =]
theorem eulerNodes_succ
    (fb : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : UnitAddTorus (Fin d)) (r : ℝ) (Δ : TimePartition r) (i : Fin Δ.n) :
    eulerNodes fb y r Δ i.succ =
      torusShift (eulerNodes fb y r Δ i.castSucc)
        ((Δ.pts i.succ - Δ.pts i.castSucc) • fb (eulerNodes fb y r Δ i.castSucc)) := by
  simp [eulerNodes]

private lemma subinterval_unique {r : ℝ} (Δ : TimePartition r) {t : ℝ} {i j : Fin Δ.n}
    (hi : t ∈ Set.Ico (Δ.pts i.castSucc) (Δ.pts i.succ))
    (hj : t ∈ Set.Ico (Δ.pts j.castSucc) (Δ.pts j.succ)) : i = j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hle : i.succ ≤ j.castSucc :=
      Fin.le_def.mpr (by rw [Fin.val_succ, Fin.val_castSucc]; exact Fin.lt_def.mp hij)
    exact False.elim ((hi.2.trans_le (Δ.strictMono.monotone hle)).not_ge hj.1)
  · rfl
  · have hle : j.succ ≤ i.castSucc :=
      Fin.le_def.mpr (by rw [Fin.val_succ, Fin.val_castSucc]; exact Fin.lt_def.mp hji)
    exact False.elim ((hj.2.trans_le (Δ.strictMono.monotone hle)).not_ge hi.1)

private lemma exists_subinterval_aux {r : ℝ} (Δ : TimePartition r) :
    ∀ (k : ℕ) (hk : k ≤ Δ.n) {t : ℝ}, 0 ≤ t → t < Δ.pts ⟨k, Nat.lt_succ_of_le hk⟩ →
      ∃ i : Fin Δ.n, t ∈ Set.Ico (Δ.pts i.castSucc) (Δ.pts i.succ)
  | 0, _, _, ht0, htk => by
    have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le Δ.n)⟩ : Fin (Δ.n + 1)) = 0 := rfl
    rw [h0, Δ.pts_zero] at htk; exact False.elim (htk.not_ge ht0)
  | k + 1, hk, t, ht0, htk => by
    let j : Fin (Δ.n + 1) := ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩
    by_cases hlt : t < Δ.pts j
    · exact exists_subinterval_aux Δ k (Nat.le_of_succ_le hk) ht0 hlt
    · exact ⟨⟨k, Nat.lt_of_succ_le hk⟩, not_lt.mp hlt, htk⟩

private lemma exists_subinterval_of_mem_Ico {r : ℝ} (Δ : TimePartition r) {t : ℝ}
    (ht : t ∈ Set.Ico 0 r) :
    ∃ i : Fin Δ.n, t ∈ Set.Ico (Δ.pts i.castSucc) (Δ.pts i.succ) := by
  have hlast : (⟨Δ.n, Nat.lt_succ_self Δ.n⟩ : Fin (Δ.n + 1)) = Fin.last Δ.n := rfl
  exact exists_subinterval_aux Δ Δ.n le_rfl ht.1 (by rw [hlast, Δ.pts_last]; exact ht.2)

/-- Krasovskii–Subbotin step-by-step trajectory on `ℝ` generated by a feedback `fb` from `y`
along a partition `Δ` of `[0, r]`. -/
noncomputable def eulerTrajectory
    (fb : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : UnitAddTorus (Fin d)) (r : ℝ) (Δ : TimePartition r) (t : ℝ) :
    UnitAddTorus (Fin d) := by
  classical
  exact
    if t ≤ 0 then y
    else if h : ∃ i : Fin Δ.n, t ∈ Set.Ico (Δ.pts i.castSucc) (Δ.pts i.succ) then
      let i := h.choose
      torusShift (eulerNodes fb y r Δ i.castSucc)
        ((t - Δ.pts i.castSucc) • fb (eulerNodes fb y r Δ i.castSucc))
    else eulerNodes fb y r Δ (Fin.last Δ.n)

/-- Krasovskii–Subbotin piecewise-constant control on `ℝ` generated by a feedback `fb` from `y`
along a partition `Δ` of `[0, r]`. -/
noncomputable def eulerControl
    (fb : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : UnitAddTorus (Fin d)) (r : ℝ) (Δ : TimePartition r) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) := by
  classical
  exact
    if t ≤ 0 then fb y
    else if h : ∃ i : Fin Δ.n, t ∈ Set.Ico (Δ.pts i.castSucc) (Δ.pts i.succ) then
      fb (eulerNodes fb y r Δ h.choose.castSucc)
    else fb (eulerNodes fb y r Δ (Fin.last Δ.n))

/-- For `t ≤ 0`, `eulerTrajectory fb y r Δ t = y`. -/
theorem eulerTrajectory_of_nonpos
    (fb : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : UnitAddTorus (Fin d)) (r : ℝ) (Δ : TimePartition r) {t : ℝ} (ht : t ≤ 0) :
    eulerTrajectory fb y r Δ t = y := by
  classical
  dsimp only [eulerTrajectory]; split_ifs; rfl

/-- For `t ≤ 0`, `eulerControl fb y r Δ t = fb y`. -/
theorem eulerControl_of_nonpos
    (fb : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : UnitAddTorus (Fin d)) (r : ℝ) (Δ : TimePartition r) {t : ℝ} (ht : t ≤ 0) :
    eulerControl fb y r Δ t = fb y := by
  classical
  dsimp only [eulerControl]; split_ifs; rfl

/-- Initial condition `eulerTrajectory fb y r Δ 0 = y`. -/
@[simp, grind =]
theorem eulerTrajectory_zero
    (fb : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : UnitAddTorus (Fin d)) (r : ℝ) (Δ : TimePartition r) :
    eulerTrajectory fb y r Δ 0 = y :=
  eulerTrajectory_of_nonpos fb y r Δ le_rfl

/-- Initial control value `eulerControl fb y r Δ 0 = fb y`. -/
@[simp, grind =]
theorem eulerControl_zero
    (fb : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : UnitAddTorus (Fin d)) (r : ℝ) (Δ : TimePartition r) :
    eulerControl fb y r Δ 0 = fb y :=
  eulerControl_of_nonpos fb y r Δ le_rfl

/-- For `t ≥ r`, `eulerTrajectory fb y r Δ t = eulerNodes fb y r Δ (Fin.last Δ.n)`. -/
theorem eulerTrajectory_of_ge
    (fb : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : UnitAddTorus (Fin d)) (r : ℝ) (Δ : TimePartition r) {t : ℝ} (ht : r ≤ t) :
    eulerTrajectory fb y r Δ t = eulerNodes fb y r Δ (Fin.last Δ.n) := by
  classical
  have ht_pos : 0 < t := Δ.pos.trans_le ht
  dsimp only [eulerTrajectory]; split_ifs with h0 hex
  · exact False.elim (ht_pos.not_ge h0)
  · obtain ⟨i, hi⟩ := hex
    exact False.elim ((hi.2.trans_le (Δ.pts_le i.succ)).not_ge ht)
  · rfl

/-- For `t ≥ r`, `eulerControl fb y r Δ t = fb (eulerNodes fb y r Δ (Fin.last Δ.n))`. -/
theorem eulerControl_of_ge
    (fb : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : UnitAddTorus (Fin d)) (r : ℝ) (Δ : TimePartition r) {t : ℝ} (ht : r ≤ t) :
    eulerControl fb y r Δ t = fb (eulerNodes fb y r Δ (Fin.last Δ.n)) := by
  classical
  have ht_pos : 0 < t := Δ.pos.trans_le ht
  dsimp only [eulerControl]; split_ifs with h0 hex
  · exact False.elim (ht_pos.not_ge h0)
  · obtain ⟨i, hi⟩ := hex
    exact False.elim ((hi.2.trans_le (Δ.pts_le i.succ)).not_ge ht)
  · rfl

/-- Terminal value `eulerTrajectory fb y r Δ r = eulerNodes fb y r Δ (Fin.last Δ.n)`. -/
@[simp, grind =]
theorem eulerTrajectory_end
    (fb : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : UnitAddTorus (Fin d)) (r : ℝ) (Δ : TimePartition r) :
    eulerTrajectory fb y r Δ r = eulerNodes fb y r Δ (Fin.last Δ.n) :=
  eulerTrajectory_of_ge fb y r Δ le_rfl

/-- On each half-open subinterval `[t_i, t_{i+1})`, `eulerControl` equals `fb x_i`. -/
theorem eulerControl_on_subinterval
    (fb : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : UnitAddTorus (Fin d)) (r : ℝ) (Δ : TimePartition r)
    (i : Fin Δ.n) {t : ℝ} (ht : t ∈ Set.Ico (Δ.pts i.castSucc) (Δ.pts i.succ)) :
    eulerControl fb y r Δ t = fb (eulerNodes fb y r Δ i.castSucc) := by
  classical
  dsimp only [eulerControl]; split_ifs with h0 hex
  · have hi0 : i.castSucc = 0 := by
      by_contra hne
      have hpos : (0 : Fin (Δ.n + 1)) < i.castSucc := Fin.pos_iff_ne_zero.mpr hne
      have hpts_pos : 0 < Δ.pts i.castSucc := by simpa only [Δ.pts_zero] using Δ.strictMono hpos
      linarith [ht.1]
    rw [hi0, eulerNodes_zero]
  · rw [subinterval_unique Δ hex.choose_spec ht]
  · exact False.elim (hex ⟨i, ht⟩)

/-- On each closed subinterval `[t_i, t_{i+1}]`, `eulerTrajectory` follows the linear shift
`x_i + (t - t_i) fb(x_i)`. -/
theorem eulerTrajectory_on_subinterval
    (fb : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : UnitAddTorus (Fin d)) (r : ℝ) (Δ : TimePartition r)
    (i : Fin Δ.n) {t : ℝ} (ht : t ∈ Set.Icc (Δ.pts i.castSucc) (Δ.pts i.succ)) :
    eulerTrajectory fb y r Δ t =
      torusShift (eulerNodes fb y r Δ i.castSucc)
        ((t - Δ.pts i.castSucc) • fb (eulerNodes fb y r Δ i.castSucc)) := by
  classical
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · by_cases hlast : i.val + 1 < Δ.n
    · let j : Fin Δ.n := ⟨i.val + 1, hlast⟩
      have hj_eq : j.castSucc = i.succ := by ext; simp [j]
      have hmem_j : Δ.pts i.succ ∈ Set.Ico (Δ.pts j.castSucc) (Δ.pts j.succ) := by
        rw [hj_eq]
        exact ⟨le_rfl, Δ.strictMono (Fin.lt_def.mpr (by simp [j]))⟩
      have hpos : 0 < Δ.pts i.succ :=
        (Δ.pts_nonneg i.castSucc).trans_lt (sub_pos.mp (Δ.step_pos i))
      dsimp only [eulerTrajectory]; split_ifs with h0 hex
      · exact False.elim (hpos.not_ge h0)
      · rw [subinterval_unique Δ hex.choose_spec hmem_j, hj_eq, sub_self, zero_smul,
          torusShift_zero, eulerNodes_succ]
      · exact False.elim (hex ⟨j, hmem_j⟩)
    · have hisucc_last : i.succ = Fin.last Δ.n := by
        ext; simp only [Fin.val_succ, Fin.val_last]; omega
      rw [hisucc_last, Δ.pts_last, eulerTrajectory_end, ← hisucc_last, eulerNodes_succ,
        hisucc_last, Δ.pts_last]
  · have hmem : t ∈ Set.Ico (Δ.pts i.castSucc) (Δ.pts i.succ) := ⟨ht.1, hlt⟩
    dsimp only [eulerTrajectory]; split_ifs with h0 hex
    · have ht0 : t = 0 := le_antisymm h0 ((Δ.pts_nonneg i.castSucc).trans ht.1)
      have hi0 : i.castSucc = 0 := by
        by_contra hne
        have hpos : (0 : Fin (Δ.n + 1)) < i.castSucc := Fin.pos_iff_ne_zero.mpr hne
        have hpts_pos : 0 < Δ.pts i.castSucc := by simpa only [Δ.pts_zero] using Δ.strictMono hpos
        linarith [ht.1]
      rw [ht0, hi0, Δ.pts_zero, sub_self, zero_smul, torusShift_zero, eulerNodes_zero]
    · rw [subinterval_unique Δ hex.choose_spec hmem]
    · exact False.elim (hex ⟨i, hmem⟩)

/-- At every partition node `t_j`, `eulerTrajectory fb y r Δ (Δ.pts j)` agrees with
`eulerNodes fb y r Δ j`. -/
@[simp, grind =]
theorem eulerTrajectory_pts
    (fb : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : UnitAddTorus (Fin d)) (r : ℝ) (Δ : TimePartition r) (j : Fin (Δ.n + 1)) :
    eulerTrajectory fb y r Δ (Δ.pts j) = eulerNodes fb y r Δ j := by
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · rw [Δ.pts_zero, eulerTrajectory_zero, eulerNodes_zero]
  · rw [eulerTrajectory_on_subinterval fb y r Δ i ⟨sub_nonneg.mp (Δ.step_pos i).le, le_rfl⟩,
      eulerNodes_succ]

/-- Pointwise norm bound on `eulerControl`: if `‖fb x‖ ≤ C` everywhere, then
`‖eulerControl fb y r Δ t‖ ≤ C` for all `t : ℝ`. -/
theorem norm_eulerControl_le
    {fb : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)} {C : ℝ}
    (hfb : ∀ x : UnitAddTorus (Fin d), ‖fb x‖ ≤ C)
    (y : UnitAddTorus (Fin d)) (r : ℝ) (Δ : TimePartition r) (t : ℝ) :
    ‖eulerControl fb y r Δ t‖ ≤ C := by
  classical
  dsimp only [eulerControl]; split_ifs <;> exact hfb _

private def extPts {r : ℝ} (Δ : TimePartition r) (k : ℕ) : ℝ :=
  if hk : k ≤ Δ.n then Δ.pts ⟨k, Nat.lt_succ_of_le hk⟩ else r

private lemma extPts_zero {r : ℝ} (Δ : TimePartition r) : extPts Δ 0 = 0 := by
  dsimp only [extPts]; split_ifs with hk
  · exact Δ.pts_zero
  · omega

private lemma extPts_n {r : ℝ} (Δ : TimePartition r) : extPts Δ Δ.n = r := by
  dsimp only [extPts]; split_ifs with hk
  · exact Δ.pts_last
  · omega

private lemma extPts_castSucc {r : ℝ} (Δ : TimePartition r) (i : Fin Δ.n) :
    extPts Δ i.val = Δ.pts i.castSucc := by
  dsimp only [extPts]; split_ifs with hk
  · rfl
  · exact False.elim (hk i.isLt.le)

private lemma extPts_succ {r : ℝ} (Δ : TimePartition r) (i : Fin Δ.n) :
    extPts Δ (i.val + 1) = Δ.pts i.succ := by
  dsimp only [extPts]; split_ifs with hk
  · rfl
  · exact False.elim (hk i.isLt)

/-- `eulerTrajectory fb y r Δ` is continuous on `ℝ`. -/
theorem continuous_eulerTrajectory
    (fb : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : UnitAddTorus (Fin d)) (r : ℝ) (Δ : TimePartition r) :
    Continuous (eulerTrajectory fb y r Δ) := by
  have hIcc : ∀ k : ℕ, k ≤ Δ.n →
      ContinuousOn (eulerTrajectory fb y r Δ) (Set.Icc 0 (extPts Δ k)) := by
    intro k; induction k with
    | zero =>
      intro _; rw [extPts_zero, Set.Icc_self]; exact continuousOn_singleton _ _
    | succ m ih =>
      intro hm
      let i : Fin Δ.n := ⟨m, Nat.lt_of_succ_le hm⟩
      have hleft : extPts Δ m = Δ.pts i.castSucc := extPts_castSucc Δ i
      have hright : extPts Δ (m + 1) = Δ.pts i.succ := extPts_succ Δ i
      have hunion : Set.Icc 0 (extPts Δ (m + 1)) =
          Set.Icc 0 (extPts Δ m) ∪ Set.Icc (extPts Δ m) (extPts Δ (m + 1)) :=
        (Icc_union_Icc_eq_Icc (hleft ▸ Δ.pts_nonneg i.castSucc)
          (by rw [hleft, hright]; exact (sub_pos.mp (Δ.step_pos i)).le)).symm
      rw [hunion]
      refine ContinuousOn.union_of_isClosed (ih (Nat.le_of_succ_le hm)) ?_ isClosed_Icc isClosed_Icc
      rw [hleft, hright]
      have hlin_cont : Continuous (fun t : ℝ ↦
          torusShift (eulerNodes fb y r Δ i.castSucc)
            ((t - Δ.pts i.castSucc) • fb (eulerNodes fb y r Δ i.castSucc))) := by
        simp_rw [torusShift_def]
        exact continuous_const.add (Dynamics.continuous_toUnitAddTorus.comp
          ((continuous_id.sub continuous_const).smul continuous_const))
      exact hlin_cont.continuousOn.congr fun t ht ↦ eulerTrajectory_on_subinterval fb y r Δ i ht
  have h0r : ContinuousOn (eulerTrajectory fb y r Δ) (Set.Icc 0 r) := by
    simpa only [extPts_n] using hIcc Δ.n le_rfl
  have hle0 : ContinuousOn (eulerTrajectory fb y r Δ) (Set.Iic 0) :=
    continuousOn_const.congr fun t ht ↦ eulerTrajectory_of_nonpos fb y r Δ ht
  have hger : ContinuousOn (eulerTrajectory fb y r Δ) (Set.Ici r) :=
    continuousOn_const.congr fun t ht ↦ eulerTrajectory_of_ge fb y r Δ ht
  have hIic_r : ContinuousOn (eulerTrajectory fb y r Δ) (Set.Iic r) := by
    rw [(Iic_union_Icc_eq_Iic Δ.pos.le).symm]
    exact ContinuousOn.union_of_isClosed hle0 h0r isClosed_Iic isClosed_Icc
  rw [← continuousOn_univ, show (Set.univ : Set ℝ) = Set.Iic r ∪ Set.Ici r from Iic_union_Ici.symm]
  exact ContinuousOn.union_of_isClosed hIic_r hger isClosed_Iic isClosed_Ici

private lemma intervalIntegrable_subinterval_of_eq
    {E : Type*} [NormedAddCommGroup E] {r : ℝ} (Δ : TimePartition r)
    {g : ℝ → E} {G : Fin Δ.n → ℝ → E} (hG_cont : ∀ i : Fin Δ.n, Continuous (G i))
    (h_eq : ∀ (i : Fin Δ.n) {t : ℝ}, t ∈ Set.Ico (Δ.pts i.castSucc) (Δ.pts i.succ) → g t = G i t)
    (i : Fin Δ.n) :
    IntervalIntegrable g volume (Δ.pts i.castSucc) (Δ.pts i.succ) := by
  have hle : Δ.pts i.castSucc ≤ Δ.pts i.succ := (sub_pos.mp (Δ.step_pos i)).le
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle,
    IntegrableOn, ← Measure.restrict_congr_set Ico_ae_eq_Ioc]
  exact (((hG_cont i).continuousOn.integrableOn_Icc).mono_set Ico_subset_Icc_self).congr_fun
    (fun t ht ↦ (h_eq i ht).symm) measurableSet_Ico

private lemma intervalIntegral_subinterval_of_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ} (Δ : TimePartition r)
    {g : ℝ → E} {G : Fin Δ.n → ℝ → E}
    (h_eq : ∀ (i : Fin Δ.n) {t : ℝ}, t ∈ Set.Ico (Δ.pts i.castSucc) (Δ.pts i.succ) → g t = G i t)
    (i : Fin Δ.n) :
    (∫ t in Δ.pts i.castSucc..Δ.pts i.succ, g t) =
      ∫ t in Δ.pts i.castSucc..Δ.pts i.succ, G i t := by
  have hle : Δ.pts i.castSucc ≤ Δ.pts i.succ := (sub_pos.mp (Δ.step_pos i)).le
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
    ← Measure.restrict_congr_set Ico_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ico fun t ht ↦ h_eq i ht

private lemma integrableOn_and_sum_of_subinterval_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ} (hr : 0 < r) (Δ : TimePartition r)
    {g : ℝ → E} {G : Fin Δ.n → ℝ → E} (hG_cont : ∀ i : Fin Δ.n, Continuous (G i))
    (h_eq : ∀ (i : Fin Δ.n) {t : ℝ},
      t ∈ Set.Ico (Δ.pts i.castSucc) (Δ.pts i.succ) → g t = G i t) :
    IntegrableOn g (Set.Icc 0 r) volume ∧
      (∫ t in (0 : ℝ)..r, g t) =
        ∑ i : Fin Δ.n, ∫ t in Δ.pts i.castSucc..Δ.pts i.succ, G i t := by
  have hint_step : ∀ k < Δ.n, IntervalIntegrable g volume (extPts Δ k) (extPts Δ (k + 1)) := by
    intro k hk; let i : Fin Δ.n := ⟨k, hk⟩
    rw [extPts_castSucc Δ i, extPts_succ Δ i]
    exact intervalIntegrable_subinterval_of_eq Δ hG_cont h_eq i
  have hint_0r : IntervalIntegrable g volume (extPts Δ 0) (extPts Δ Δ.n) :=
    IntervalIntegrable.trans_iterate_Ico (Nat.zero_le Δ.n) fun k hk ↦ hint_step k hk.2
  rw [extPts_zero Δ, extPts_n Δ] at hint_0r
  have hint_Icc : IntegrableOn g (Set.Icc 0 r) volume := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp hint_0r
  have hsum := (intervalIntegral.sum_integral_adjacent_intervals hint_step).symm
  rw [extPts_zero Δ, extPts_n Δ, ← Fin.sum_univ_eq_sum_range] at hsum
  refine ⟨hint_Icc, hsum.trans (Finset.sum_congr rfl fun i _ ↦ ?_)⟩
  rw [extPts_castSucc Δ i, extPts_succ Δ i]
  exact intervalIntegral_subinterval_of_eq Δ h_eq i

/-- The Krasovskii–Subbotin pair `(eulerTrajectory fb y r Δ, eulerControl fb y r Δ)` is an
admissible controlled process on `[0, r]`. -/
theorem isControlledProcess_euler
    (fb : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : UnitAddTorus (Fin d)) {r : ℝ} (hr : 0 < r) (Δ : TimePartition r) :
    IsControlledProcess r (eulerTrajectory fb y r Δ) (eulerControl fb y r Δ) := by
  have hint_all := integrableOn_and_sum_of_subinterval_eq hr Δ
    (g := eulerControl fb y r Δ) (G := fun i _ ↦ fb (eulerNodes fb y r Δ i.castSucc))
    (fun _ ↦ continuous_const) (fun i _ ht ↦ eulerControl_on_subinterval fb y r Δ i ht)
  rw [isControlledProcess_iff]
  refine ⟨hint_all.1, (continuous_eulerTrajectory fb y r Δ).continuousOn, ?_⟩
  have hnodes : ∀ j : Fin (Δ.n + 1),
      eulerNodes fb y r Δ j =
        torusShift y (∫ t in (0 : ℝ)..Δ.pts j, eulerControl fb y r Δ t) := by
    intro j; refine Fin.induction ?_ (fun i ih ↦ ?_) j
    · rw [eulerNodes_zero, Δ.pts_zero, intervalIntegral.integral_same, torusShift_zero]
    · have hint_0i : IntervalIntegrable (eulerControl fb y r Δ) volume 0 (Δ.pts i.castSucc) := by
        rw [intervalIntegrable_iff, uIoc_of_le (Δ.pts_nonneg i.castSucc)]
        exact hint_all.1.mono_set
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (Δ.pts_le i.castSucc)))
      have hint_step :
          IntervalIntegrable (eulerControl fb y r Δ) volume (Δ.pts i.castSucc) (Δ.pts i.succ) :=
        intervalIntegrable_subinterval_of_eq Δ (fun _ ↦ continuous_const)
          (fun m _ ht ↦ eulerControl_on_subinterval fb y r Δ m ht) i
      have hstep_int :
          (∫ t in Δ.pts i.castSucc..Δ.pts i.succ, eulerControl fb y r Δ t) =
            (Δ.pts i.succ - Δ.pts i.castSucc) • fb (eulerNodes fb y r Δ i.castSucc) := by
        rw [intervalIntegral_subinterval_of_eq Δ
          (G := fun m _ ↦ fb (eulerNodes fb y r Δ m.castSucc))
          (fun m _ ht ↦ eulerControl_on_subinterval fb y r Δ m ht) i,
          intervalIntegral.integral_const]
      rw [eulerNodes_succ, ← hstep_int, ih, torusShift_add,
        intervalIntegral.integral_add_adjacent_intervals hint_0i hint_step]
  intro s hs
  rw [eulerTrajectory_zero]
  rcases eq_or_lt_of_le hs.2 with rfl | hslt
  · simpa only [Δ.pts_last, eulerTrajectory_end] using hnodes (Fin.last Δ.n)
  · obtain ⟨i, hi⟩ := exists_subinterval_of_mem_Ico Δ ⟨hs.1, hslt⟩
    have hint_0i : IntervalIntegrable (eulerControl fb y r Δ) volume 0 (Δ.pts i.castSucc) := by
      rw [intervalIntegrable_iff, uIoc_of_le (Δ.pts_nonneg i.castSucc)]
      exact hint_all.1.mono_set
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (Δ.pts_le i.castSucc)))
    have hint_is : IntervalIntegrable (eulerControl fb y r Δ) volume (Δ.pts i.castSucc) s := by
      rw [intervalIntegrable_iff, uIoc_of_le hi.1]
      exact hint_all.1.mono_set
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc (Δ.pts_nonneg i.castSucc) hslt.le))
    have hsub_int :
        (∫ t in Δ.pts i.castSucc..s, eulerControl fb y r Δ t) =
          (s - Δ.pts i.castSucc) • fb (eulerNodes fb y r Δ i.castSucc) := by
      rw [intervalIntegral.integral_of_le hi.1, ← Measure.restrict_congr_set Ico_ae_eq_Ioc]
      have hcongr :
          (∫ t in Set.Ico (Δ.pts i.castSucc) s, eulerControl fb y r Δ t) =
            ∫ _t in Set.Ico (Δ.pts i.castSucc) s, fb (eulerNodes fb y r Δ i.castSucc) :=
        setIntegral_congr_fun measurableSet_Ico fun t ht ↦
          eulerControl_on_subinterval fb y r Δ i ⟨ht.1, ht.2.trans_le hi.2.le⟩
      rw [hcongr, Measure.restrict_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le hi.1,
        intervalIntegral.integral_const]
    rw [eulerTrajectory_on_subinterval fb y r Δ i ⟨hi.1, hi.2.le⟩, ← hsub_int, hnodes i.castSucc,
      torusShift_add, intervalIntegral.integral_add_adjacent_intervals hint_0i hint_is]

/-- Integrability of `t ↦ L(eulerTrajectory fb y r Δ t, eulerControl fb y r Δ t)` on `[0, r]`
for any continuous Lagrangian `L`. -/
theorem integrableOn_lagrangian_euler
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hL_cont : Continuous L)
    (fb : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : UnitAddTorus (Fin d)) {r : ℝ} (hr : 0 < r) (Δ : TimePartition r) :
    IntegrableOn
      (fun t ↦ L (eulerTrajectory fb y r Δ t, eulerControl fb y r Δ t))
      (Set.Icc 0 r) volume :=
  (integrableOn_and_sum_of_subinterval_eq hr Δ
    (g := fun t ↦ L (eulerTrajectory fb y r Δ t, eulerControl fb y r Δ t))
    (G := fun i t ↦ L (torusShift (eulerNodes fb y r Δ i.castSucc)
        ((t - Δ.pts i.castSucc) • fb (eulerNodes fb y r Δ i.castSucc)),
      fb (eulerNodes fb y r Δ i.castSucc)))
    (fun _ ↦ by
      simp_rw [torusShift_def]
      exact hL_cont.comp ((continuous_const.add (Dynamics.continuous_toUnitAddTorus.comp
        ((continuous_id.sub continuous_const).smul continuous_const))).prodMk continuous_const))
    (fun i _ ht ↦ by
      rw [eulerTrajectory_on_subinterval fb y r Δ i ⟨ht.1, ht.2.le⟩,
        eulerControl_on_subinterval fb y r Δ i ht])).1

/-- Decomposition of the Lagrangian action interval integral along `eulerTrajectory` and
`eulerControl` into the sum of subinterval integrals. -/
theorem intervalIntegral_lagrangian_euler
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hL_cont : Continuous L)
    (fb : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : UnitAddTorus (Fin d)) {r : ℝ} (Δ : TimePartition r) :
    (∫ t in (0 : ℝ)..r, L (eulerTrajectory fb y r Δ t, eulerControl fb y r Δ t)) =
      ∑ i : Fin Δ.n,
        ∫ t in Δ.pts i.castSucc..Δ.pts i.succ,
          L (torusShift (eulerNodes fb y r Δ i.castSucc)
              ((t - Δ.pts i.castSucc) • fb (eulerNodes fb y r Δ i.castSucc)),
            fb (eulerNodes fb y r Δ i.castSucc)) :=
  (integrableOn_and_sum_of_subinterval_eq Δ.pos Δ
    (g := fun t ↦ L (eulerTrajectory fb y r Δ t, eulerControl fb y r Δ t))
    (G := fun i t ↦ L (torusShift (eulerNodes fb y r Δ i.castSucc)
        ((t - Δ.pts i.castSucc) • fb (eulerNodes fb y r Δ i.castSucc)),
      fb (eulerNodes fb y r Δ i.castSucc)))
    (fun _ ↦ by
      simp_rw [torusShift_def]
      exact hL_cont.comp ((continuous_const.add (Dynamics.continuous_toUnitAddTorus.comp
        ((continuous_id.sub continuous_const).smul continuous_const))).prodMk continuous_const))
    (fun i _ ht ↦ by
      rw [eulerTrajectory_on_subinterval fb y r Δ i ⟨ht.1, ht.2.le⟩,
        eulerControl_on_subinterval fb y r Δ i ht])).2

/-- Step-by-step trajectory `x_{y, κ, r, Δ}` generated by `proximalAimingFeedback L φ κ`. -/
noncomputable def feedbackTrajectory
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : UnitAddTorus (Fin d) → ℝ) (y : UnitAddTorus (Fin d))
    (κ r : ℝ) (Δ : TimePartition r) : ℝ → UnitAddTorus (Fin d) :=
  eulerTrajectory (proximalAimingFeedback L φ κ) y r Δ

lemma feedbackTrajectory_def
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : UnitAddTorus (Fin d) → ℝ) (y : UnitAddTorus (Fin d)) (κ r : ℝ) (Δ : TimePartition r) :
    feedbackTrajectory L φ y κ r Δ = eulerTrajectory (proximalAimingFeedback L φ κ) y r Δ := rfl

@[simp, grind =]
lemma feedbackTrajectory_apply
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : UnitAddTorus (Fin d) → ℝ) (y : UnitAddTorus (Fin d))
    (κ r : ℝ) (Δ : TimePartition r) (t : ℝ) :
    feedbackTrajectory L φ y κ r Δ t =
      eulerTrajectory (proximalAimingFeedback L φ κ) y r Δ t := rfl

/-- Step-by-step control `v_{y, κ, r, Δ}` generated by `proximalAimingFeedback L φ κ`. -/
noncomputable def feedbackControl
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : UnitAddTorus (Fin d) → ℝ) (y : UnitAddTorus (Fin d))
    (κ r : ℝ) (Δ : TimePartition r) : ℝ → EuclideanSpace ℝ (Fin d) :=
  eulerControl (proximalAimingFeedback L φ κ) y r Δ

lemma feedbackControl_def
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : UnitAddTorus (Fin d) → ℝ) (y : UnitAddTorus (Fin d)) (κ r : ℝ) (Δ : TimePartition r) :
    feedbackControl L φ y κ r Δ = eulerControl (proximalAimingFeedback L φ κ) y r Δ := rfl

@[simp, grind =]
lemma feedbackControl_apply
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : UnitAddTorus (Fin d) → ℝ) (y : UnitAddTorus (Fin d))
    (κ r : ℝ) (Δ : TimePartition r) (t : ℝ) :
    feedbackControl L φ y κ r Δ t = eulerControl (proximalAimingFeedback L φ κ) y r Δ t := rfl

/-- Initial condition `feedbackTrajectory L φ y κ r Δ 0 = y`. -/
theorem feedbackTrajectory_zero
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : UnitAddTorus (Fin d) → ℝ) (y : UnitAddTorus (Fin d)) (κ r : ℝ) (Δ : TimePartition r) :
    feedbackTrajectory L φ y κ r Δ 0 = y :=
  eulerTrajectory_zero (proximalAimingFeedback L φ κ) y r Δ

/-- `(feedbackTrajectory L φ y κ r Δ, feedbackControl L φ y κ r Δ)` is an admissible controlled
process on `[0, r]`. -/
theorem isControlledProcess_feedback
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : UnitAddTorus (Fin d) → ℝ) (y : UnitAddTorus (Fin d))
    (κ : ℝ) {r : ℝ} (hr : 0 < r) (Δ : TimePartition r) :
    IsControlledProcess r (feedbackTrajectory L φ y κ r Δ) (feedbackControl L φ y κ r Δ) :=
  isControlledProcess_euler (proximalAimingFeedback L φ κ) y hr Δ

/-- Uniform norm bound `‖feedbackControl L φ y κ r Δ t‖ ≤ feedbackBound L K` for all `t : ℝ`. -/
theorem norm_feedbackControl_le_feedbackBound
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : UnitAddTorus (Fin d) → ℝ} {K κ : ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hφ : IsTorusLipschitz K φ) (hκ : 0 < κ)
    (y : UnitAddTorus (Fin d)) (r : ℝ) (Δ : TimePartition r) (t : ℝ) :
    ‖feedbackControl L φ y κ r Δ t‖ ≤ feedbackBound L K :=
  norm_eulerControl_le (norm_proximalAimingFeedback_le_feedbackBound hL_cont hL_sup hφ hκ) y r Δ t

/-- Integrability of `t ↦ L(feedbackTrajectory L φ y κ r Δ t, feedbackControl L φ y κ r Δ t)` on
`[0, r]`. -/
theorem integrableOn_lagrangian_feedback
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hL_cont : Continuous L)
    (φ : UnitAddTorus (Fin d) → ℝ) (y : UnitAddTorus (Fin d))
    (κ : ℝ) {r : ℝ} (hr : 0 < r) (Δ : TimePartition r) :
    IntegrableOn
      (fun t ↦ L (feedbackTrajectory L φ y κ r Δ t, feedbackControl L φ y κ r Δ t))
      (Set.Icc 0 r) volume :=
  integrableOn_lagrangian_euler hL_cont (proximalAimingFeedback L φ κ) y hr Δ

end KrasovskiiSubbotinScheme

/-! ### Main upper action estimate for Lipschitz viscosity supersolutions -/

section MainUpperEstimate

variable {d : ℕ}

/-- Explicit finite-mesh upper action bound along any Krasovskii–Subbotin trajectory driven by
arbitrary Moreau–Yosida minimizer and Legendre maximizer selections `(b_sel, v_sel)`. -/
theorem euler_aiming_action_le_explicit
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : UnitAddTorus (Fin d) → ℝ} {K H_bar κ r : ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hφ_lip : IsTorusLipschitz K φ) (hsuper : IsSupersolution L φ H_bar)
    (hκ : 0 < κ) (Δ : TimePartition r) (y : UnitAddTorus (Fin d))
    {b_sel v_sel : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb_sel : ∀ x : UnitAddTorus (Fin d), IsMoreauMinimizer φ κ x (b_sel x))
    (hv_sel : ∀ (x : UnitAddTorus (Fin d)) (w : EuclideanSpace ℝ (Fin d)),
      -moreauSubgrad (b_sel x) κ w - L (torusShift x (b_sel x), w) ≤
        -moreauSubgrad (b_sel x) κ (v_sel x) - L (torusShift x (b_sel x), v_sel x)) :
    φ (eulerTrajectory v_sel y r Δ r) +
        (∫ t in (0 : ℝ)..r, L (eulerTrajectory v_sel y r Δ t, eulerControl v_sel y r Δ t)) ≤
      φ y - H_bar * r +
        r * (Δ.fineness * feedbackBound L K ^ 2 / (2 * κ) +
          lagrangianModulus L (feedbackBound L K) (Δ.fineness * feedbackBound L K) +
          lagrangianModulus L (feedbackBound L K) (moreauDispConst K * κ)) +
        moreauApproxConst K * κ := by
  set C₁ := moreauDispConst K
  set C₂ := moreauApproxConst K
  set C₃ := feedbackBound L K
  have hbdd : BddBelow (Set.range φ) :=
    ⟨-supNorm φ, by
      rintro _ ⟨z, rfl⟩
      exact (abs_le.mp (abs_le_supNorm_of_continuous hφ_lip.continuous z)).1⟩
  set err_rate : ℝ :=
    -H_bar + Δ.fineness * C₃ ^ 2 / (2 * κ) +
      lagrangianModulus L C₃ (Δ.fineness * C₃) +
      lagrangianModulus L C₃ (C₁ * κ)
  have hstep_bound : ∀ i : Fin Δ.n,
      (moreauYosida φ κ (eulerNodes v_sel y r Δ i.succ) -
          moreauYosida φ κ (eulerNodes v_sel y r Δ i.castSucc)) +
        (∫ t in Δ.pts i.castSucc..Δ.pts i.succ,
          L (torusShift (eulerNodes v_sel y r Δ i.castSucc)
              ((t - Δ.pts i.castSucc) • v_sel (eulerNodes v_sel y r Δ i.castSucc)),
            v_sel (eulerNodes v_sel y r Δ i.castSucc))) ≤
        (Δ.pts i.succ - Δ.pts i.castSucc) * err_rate := by
    intro i
    set x_i := eulerNodes v_sel y r Δ i.castSucc
    set v_i := v_sel x_i
    set b_i := b_sel x_i
    set p_i := moreauSubgrad b_i κ
    set y_i := torusShift x_i b_i
    set τ_i := Δ.pts i.succ - Δ.pts i.castSucc
    have hτ_pos : 0 < τ_i := Δ.step_pos i
    have hτ_le : τ_i ≤ Δ.fineness := Δ.step_le_fineness i
    have hp_norm : ‖p_i‖ ≤ K := norm_moreauSubgrad_le hφ_lip hκ (hb_sel x_i)
    have hv_eq_H : (-p_i) v_i - L (y_i, v_i) = legendreHamiltonian L y_i (-p_i) := by
      obtain ⟨⟨v₀, _, hSup, _⟩, -⟩ :=
        (isLegendreMaximizerBound_feedbackBound hL_cont hL_sup K).2 y_i (-p_i)
          (by simpa only [norm_neg] using hp_norm)
      exact le_antisymm (le_legendreHamiltonian hL_cont hL_sup y_i (-p_i) v_i)
        (hSup ▸ hv_sel x_i v₀)
    have hv_norm : ‖v_i‖ ≤ C₃ :=
      norm_le_feedbackBound_of_legendreMaximizer hL_cont hL_sup hp_norm hv_eq_H
    have htaylor :
        moreauYosida φ κ (eulerNodes v_sel y r Δ i.succ) - moreauYosida φ κ x_i ≤
          τ_i * p_i v_i + τ_i * (Δ.fineness * C₃ ^ 2 / (2 * κ)) := by
      have h1 := moreauYosida_torusShift_le hκ (hb_sel x_i) (τ_i • v_i)
      rw [eulerNodes_succ]
      have hp_smul : p_i (τ_i • v_i) = τ_i * p_i v_i := by rw [map_smul, smul_eq_mul]
      have hnorm_sq : ‖τ_i • v_i‖ ^ 2 ≤ τ_i * Δ.fineness * C₃ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg hτ_pos.le, mul_pow]
        have hv_sq : ‖v_i‖ ^ 2 ≤ C₃ ^ 2 := pow_le_pow_left₀ (norm_nonneg v_i) hv_norm 2
        have hτ_sq : τ_i ^ 2 ≤ τ_i * Δ.fineness := by
          rw [sq]; exact mul_le_mul_of_nonneg_left hτ_le hτ_pos.le
        exact mul_le_mul hτ_sq hv_sq (sq_nonneg _) (mul_nonneg hτ_pos.le Δ.fineness_pos.le)
      have hdiv_le :
          ‖τ_i • v_i‖ ^ 2 / (2 * κ) ≤ τ_i * (Δ.fineness * C₃ ^ 2 / (2 * κ)) := by
        rw [show τ_i * (Δ.fineness * C₃ ^ 2 / (2 * κ)) =
            (τ_i * Δ.fineness * C₃ ^ 2) / (2 * κ) by ring]
        exact div_le_div_of_nonneg_right hnorm_sq (by positivity)
      linarith
    have hint_le :
        (∫ t in Δ.pts i.castSucc..Δ.pts i.succ,
          L (torusShift x_i ((t - Δ.pts i.castSucc) • v_i), v_i)) ≤
          τ_i * (L (y_i, v_i) + lagrangianModulus L C₃ (Δ.fineness * C₃) +
            lagrangianModulus L C₃ (C₁ * κ)) := by
      have hcont_sub : Continuous (fun t : ℝ ↦
          L (torusShift x_i ((t - Δ.pts i.castSucc) • v_i), v_i)) := by
        simp_rw [torusShift_def]
        exact hL_cont.comp ((continuous_const.add (Dynamics.continuous_toUnitAddTorus.comp
          ((continuous_id.sub continuous_const).smul continuous_const))).prodMk continuous_const)
      have hptwise : ∀ t ∈ Set.Icc (Δ.pts i.castSucc) (Δ.pts i.succ),
          L (torusShift x_i ((t - Δ.pts i.castSucc) • v_i), v_i) ≤
            L (y_i, v_i) + lagrangianModulus L C₃ (Δ.fineness * C₃) +
              lagrangianModulus L C₃ (C₁ * κ) := fun t ht ↦ by
        have hdt_nonneg : 0 ≤ t - Δ.pts i.castSucc := sub_nonneg.mpr ht.1
        have hdt_le : t - Δ.pts i.castSucc ≤ Δ.fineness :=
          (sub_le_sub_right ht.2 (Δ.pts i.castSucc)).trans hτ_le
        have hd1 : torusDist (torusShift x_i ((t - Δ.pts i.castSucc) • v_i)) x_i ≤
            Δ.fineness * C₃ := by
          rw [torusDist_comm]
          calc
            torusDist x_i (torusShift x_i ((t - Δ.pts i.castSucc) • v_i))
              ≤ ‖(t - Δ.pts i.castSucc) • v_i‖ := torusDist_torusShift_le x_i _
            _ = (t - Δ.pts i.castSucc) * ‖v_i‖ := by
              rw [norm_smul, Real.norm_of_nonneg hdt_nonneg]
            _ ≤ Δ.fineness * C₃ := mul_le_mul hdt_le hv_norm (norm_nonneg _) Δ.fineness_pos.le
        have hd2 : torusDist x_i y_i ≤ C₁ * κ :=
          (torusDist_torusShift_le x_i b_i).trans
            (norm_le_moreauDispConst_mul hφ_lip hκ (hb_sel x_i))
        linarith [(abs_le.mp (abs_sub_le_lagrangianModulus hL_cont hd1 hv_norm)).2,
          (abs_le.mp (abs_sub_le_lagrangianModulus hL_cont hd2 hv_norm)).2]
      have hmono := intervalIntegral.integral_mono_on (μ := volume) (sub_pos.mp hτ_pos).le
        (hcont_sub.intervalIntegrable _ _) intervalIntegrable_const hptwise
      simpa only [intervalIntegral.integral_const, smul_eq_mul] using hmono
    have hHJ : p_i v_i + L (y_i, v_i) ≤ -H_bar := by
      have hp_mem : p_i ∈ hadamardSubdiff φ y_i :=
        proximalSubdiff_subset_hadamardSubdiff φ y_i
          (moreauSubgrad_mem_proximalSubdiff hκ (hb_sel x_i))
      have hsup_ineq : H_bar ≤ legendreHamiltonian L y_i (-p_i) :=
        (isSupersolution_iff.mp hsuper).2 y_i p_i hp_mem
      rw [← hv_eq_H, neg_apply] at hsup_ineq; linarith
    have hmul_HJ : τ_i * (p_i v_i + L (y_i, v_i)) ≤ τ_i * (-H_bar) :=
      mul_le_mul_of_nonneg_left hHJ hτ_pos.le
    dsimp only [err_rate]; linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hstep_bound i
  have htelesc :=
    sum_fin_succ_sub_castSucc Δ.n (fun j ↦ moreauYosida φ κ (eulerNodes v_sel y r Δ j))
  rw [Finset.sum_add_distrib, htelesc, ← Finset.sum_mul, Δ.sum_pts_sub,
    ← intervalIntegral_lagrangian_euler hL_cont v_sel y Δ, eulerNodes_zero,
    ← eulerTrajectory_end] at hsum
  have hmy_y : moreauYosida φ κ y ≤ φ y := moreauYosida_le_self hbdd hκ y
  have hmy_end :
      φ (eulerTrajectory v_sel y r Δ r) - moreauYosida φ κ (eulerTrajectory v_sel y r Δ r) ≤
        C₂ * κ :=
    (le_abs_self _).trans (abs_sub_moreauYosida_le hφ_lip hκ (eulerTrajectory v_sel y r Δ r))
  dsimp only [err_rate] at hsum
  linarith

/-- Explicit finite-mesh upper action bound specialized to `feedbackTrajectory` and
`feedbackControl`. -/
theorem feedback_action_le_explicit
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : UnitAddTorus (Fin d) → ℝ} {K H_bar κ r : ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hφ_lip : IsTorusLipschitz K φ) (hsuper : IsSupersolution L φ H_bar)
    (hκ : 0 < κ) (Δ : TimePartition r) (y : UnitAddTorus (Fin d)) :
    φ (feedbackTrajectory L φ y κ r Δ r) +
        (∫ t in (0 : ℝ)..r,
          L (feedbackTrajectory L φ y κ r Δ t, feedbackControl L φ y κ r Δ t)) ≤
      φ y - H_bar * r +
        r * (Δ.fineness * feedbackBound L K ^ 2 / (2 * κ) +
          lagrangianModulus L (feedbackBound L K) (Δ.fineness * feedbackBound L K) +
          lagrangianModulus L (feedbackBound L K) (moreauDispConst K * κ)) +
        moreauApproxConst K * κ :=
  euler_aiming_action_le_explicit hL_cont hL_sup hφ_lip hsuper hκ Δ y
    (isMoreauMinimizer_moreauMinimizer_of_lsc hφ_lip.continuous.lowerSemicontinuous hκ)
    (fun x ↦ isProximalAimingVelocity_proximalAimingFeedback hL_cont hL_sup φ κ x)

/-- Upper action estimate for any family of Moreau–Yosida minimizer and Legendre maximizer
selections `(b_sel κ, v_sel κ)`. -/
theorem euler_aiming_upper_estimate
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : UnitAddTorus (Fin d) → ℝ} {K H_bar ε : ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hφ_lip : IsTorusLipschitz K φ) (hsuper : IsSupersolution L φ H_bar) (hε : 0 < ε) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ δ : ℝ → ℝ,
      (∀ κ ∈ Set.Ioc 0 κ₀, 0 < δ κ) ∧
      ∀ (r : ℝ), 0 < r → ∀ κ ∈ Set.Ioc 0 κ₀, ∀ (Δ : TimePartition r), Δ.fineness ≤ δ κ →
        ∀ (b_sel v_sel : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)),
          (∀ x, IsMoreauMinimizer φ κ x (b_sel x)) →
          (∀ x w, -moreauSubgrad (b_sel x) κ w - L (torusShift x (b_sel x), w) ≤
            -moreauSubgrad (b_sel x) κ (v_sel x) - L (torusShift x (b_sel x), v_sel x)) →
          ∀ y : UnitAddTorus (Fin d),
            φ (eulerTrajectory v_sel y r Δ r) +
                (∫ t in (0 : ℝ)..r,
                  L (eulerTrajectory v_sel y r Δ t, eulerControl v_sel y r Δ t)) ≤
              φ y - H_bar * r + (r + 1) * ε := by
  have hC₁_nonneg : 0 ≤ moreauDispConst K := by
    rw [moreauDispConst_def]; have := hφ_lip.1; positivity
  have hC₂_nonneg : 0 ≤ moreauApproxConst K := by
    rw [moreauApproxConst_def]; positivity
  set C₁ := moreauDispConst K
  set C₂ := moreauApproxConst K
  set C₃ := feedbackBound L K
  have hC₃_pos : 0 < C₃ := feedbackBound_pos L K
  obtain ⟨η₁, hη₁, hω₁⟩ := exists_pos_lagrangianModulus_le hL_cont hC₃_pos.le (half_pos hε)
  obtain ⟨η₂, hη₂, hω₂⟩ :=
    exists_pos_lagrangianModulus_le hL_cont hC₃_pos.le (by positivity : 0 < ε / 4)
  set κ₀ : ℝ := min (ε / (C₂ + 1)) (η₁ / (C₁ + 1))
  have hκ₀_pos : 0 < κ₀ :=
    lt_min (div_pos hε (by positivity)) (div_pos hη₁ (by positivity))
  set δ : ℝ → ℝ := fun κ ↦ min (ε * κ / (2 * C₃ ^ 2)) (η₂ / C₃)
  refine ⟨κ₀, hκ₀_pos, δ, fun κ hκ ↦ ?_, fun r hr κ hκ Δ hΔ b_sel v_sel hb_sel hv_sel y ↦ ?_⟩
  · have hκ_pos : 0 < κ := hκ.1; exact lt_min (by positivity) (div_pos hη₂ hC₃_pos)
  · have hκ_pos : 0 < κ := hκ.1
    have hκ_le : κ ≤ κ₀ := hκ.2
    have hκ_C₂ : C₂ * κ ≤ ε := by
      have hle : κ ≤ ε / (C₂ + 1) := hκ_le.trans (min_le_left _ _)
      calc
        C₂ * κ ≤ (C₂ + 1) * κ := mul_le_mul_of_nonneg_right (by linarith) hκ_pos.le
        _ ≤ (C₂ + 1) * (ε / (C₂ + 1)) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    have hω_κ : lagrangianModulus L C₃ (C₁ * κ) ≤ ε / 2 := by
      have hκ_η₁ : κ ≤ η₁ / (C₁ + 1) := hκ_le.trans (min_le_right _ _)
      have harg_le : C₁ * κ ≤ η₁ := by
        calc
          C₁ * κ ≤ (C₁ + 1) * κ := mul_le_mul_of_nonneg_right (by linarith) hκ_pos.le
          _ ≤ (C₁ + 1) * (η₁ / (C₁ + 1)) := mul_le_mul_of_nonneg_left hκ_η₁ (by positivity)
          _ = η₁ := mul_div_cancel₀ η₁ (by positivity)
      exact hω₁ _ (by positivity) harg_le
    have hquad_δ : Δ.fineness * C₃ ^ 2 / (2 * κ) ≤ ε / 4 := by
      have hle : Δ.fineness ≤ ε * κ / (2 * C₃ ^ 2) := hΔ.trans (min_le_left _ _)
      calc
        Δ.fineness * C₃ ^ 2 / (2 * κ)
          ≤ (ε * κ / (2 * C₃ ^ 2)) * C₃ ^ 2 / (2 * κ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hle (sq_nonneg C₃)) (by positivity)
        _ = ε / 4 := by field_simp [hC₃_pos.ne', hκ_pos.ne']; ring
    have hω_δ : lagrangianModulus L C₃ (Δ.fineness * C₃) ≤ ε / 4 := by
      have hle : Δ.fineness ≤ η₂ / C₃ := hΔ.trans (min_le_right _ _)
      have harg_le : Δ.fineness * C₃ ≤ η₂ := by
        calc
          Δ.fineness * C₃ ≤ (η₂ / C₃) * C₃ := mul_le_mul_of_nonneg_right hle hC₃_pos.le
          _ = η₂ := div_mul_cancel₀ η₂ hC₃_pos.ne'
      exact hω₂ _ (mul_nonneg Δ.fineness_pos.le hC₃_pos.le) harg_le
    have hexp :=
      euler_aiming_action_le_explicit hL_cont hL_sup hφ_lip hsuper hκ_pos Δ y hb_sel hv_sel
    have hr_err :
        r * (Δ.fineness * C₃ ^ 2 / (2 * κ) +
            lagrangianModulus L C₃ (Δ.fineness * C₃) +
            lagrangianModulus L C₃ (C₁ * κ)) ≤ r * ε :=
      mul_le_mul_of_nonneg_left (by linarith) hr.le
    linarith

/-- Upper action estimate for proximal aiming feedback trajectories: for any Lipschitz viscosity
supersolution `(φ, H_bar)` and `ε > 0`, there exist `κ₀ > 0` and `δ : ℝ → ℝ` positive on
`(0, κ₀]` such that every partition `Δ` of `[0, r]` with `Δ.fineness ≤ δ κ` achieves total payoff
at most `φ y - H_bar * r + (r + 1) * ε`. -/
theorem feedback_upper_estimate
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : UnitAddTorus (Fin d) → ℝ} {K H_bar ε : ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hφ_lip : IsTorusLipschitz K φ) (hsuper : IsSupersolution L φ H_bar) (hε : 0 < ε) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ δ : ℝ → ℝ,
      (∀ κ ∈ Set.Ioc 0 κ₀, 0 < δ κ) ∧
      ∀ (r : ℝ), 0 < r → ∀ κ ∈ Set.Ioc 0 κ₀, ∀ (Δ : TimePartition r), Δ.fineness ≤ δ κ →
        ∀ y : UnitAddTorus (Fin d),
          φ (feedbackTrajectory L φ y κ r Δ r) +
              (∫ t in (0 : ℝ)..r,
                L (feedbackTrajectory L φ y κ r Δ t, feedbackControl L φ y κ r Δ t)) ≤
            φ y - H_bar * r + (r + 1) * ε := by
  obtain ⟨κ₀, hκ₀, δ, hδ_pos, hmain⟩ :=
    euler_aiming_upper_estimate hL_cont hL_sup hφ_lip hsuper hε
  refine ⟨κ₀, hκ₀, δ, hδ_pos, fun r hr κ hκ Δ hΔ y ↦ ?_⟩
  exact hmain r hr κ hκ Δ hΔ (moreauMinimizer φ κ) (proximalAimingFeedback L φ κ)
    (isMoreauMinimizer_moreauMinimizer_of_lsc hφ_lip.continuous.lowerSemicontinuous hκ.1)
    (fun x ↦ isProximalAimingVelocity_proximalAimingFeedback hL_cont hL_sup φ κ x) y

/-- Extended-real `curveActionEReal` formulation of `feedback_upper_estimate`. -/
theorem feedback_upper_estimate_ereal
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : UnitAddTorus (Fin d) → ℝ} {K H_bar ε : ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hφ_lip : IsTorusLipschitz K φ) (hsuper : IsSupersolution L φ H_bar) (hε : 0 < ε) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ δ : ℝ → ℝ,
      (∀ κ ∈ Set.Ioc 0 κ₀, 0 < δ κ) ∧
      ∀ (r : ℝ), 0 < r → ∀ κ ∈ Set.Ioc 0 κ₀, ∀ (Δ : TimePartition r), Δ.fineness ≤ δ κ →
        ∀ y : UnitAddTorus (Fin d),
          ((φ (feedbackTrajectory L φ y κ r Δ r) : ℝ) : EReal) +
              curveActionEReal L r
                (feedbackTrajectory L φ y κ r Δ) (feedbackControl L φ y κ r Δ) ≤
            ((φ y - H_bar * r + (r + 1) * ε : ℝ) : EReal) := by
  obtain ⟨κ₀, hκ₀, δ, hδ_pos, hmain⟩ :=
    feedback_upper_estimate hL_cont hL_sup hφ_lip hsuper hε
  refine ⟨κ₀, hκ₀, δ, hδ_pos, fun r hr κ hκ Δ hΔ y ↦ ?_⟩
  rw [curveActionEReal_eq_intervalIntegral hr.le
      (integrableOn_lagrangian_feedback hL_cont φ y κ hr Δ),
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact hmain r hr κ hκ Δ hΔ y

end MainUpperEstimate

end Papers.arxiv_2506_21373
