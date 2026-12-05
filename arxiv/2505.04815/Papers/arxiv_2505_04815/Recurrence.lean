module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Duan, Yi Guo, Jack Yang, Ming Yin,
   "Causal Discovery in Symmetric Dynamic Systems with Convergent Cross Mapping",
   arXiv:2505.04815 (v1), https://arxiv.org/abs/2505.04815. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04815.Defs
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.CompleteLattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.Compact

/-!
# Poincaré Recurrence, Distance Plots, and the Bartsev Counterexample

Formalization of the recurrence analysis for convergent cross mapping in "Causal Discovery in
Symmetric Dynamic Systems with Convergent Cross Mapping" (`arXiv:2505.04815v1`), developed under
standard Lean axioms.

## Main declarations

* `poincare_recurrence_ae_nhds`, `poincare_recurrence_ae_ball`,
  `poincare_recurrence_exists_return`, `poincare_recurrence_ae_mem_frequently`:
  Poincaré recurrence theorems for finite measure-preserving transformations.
* `distancePlotMatrix`, `distancePlotMatrix_isSymm`, `distancePlotMatrix_triangle`,
  `distancePlotMatrix_eq_zero_iff`, `distancePlotMatrix_norm_eq`:
  pairwise distance plot matrices of finite phase-space trajectories.
* `bartsevX`, `bartsevY`, `bartsevLinearFlow`, `bartsevX_not_recurrent`,
  `bartsevLinearFlow_delayMap_escapes`, `bartsevLinearFlow_no_compact_forwardInvariant`,
  `bartsevLinearFlow_no_compact_attractingSet`, `bartsevLinearFlow_no_compact_attractor`,
  `bartsevLinearStep_no_nonzero_finite_invariant_measure`:
  non-recurrence, shadow-manifold escape, non-existence of compact attractors, and non-existence
  of nonzero finite invariant Borel measures for the monotone linear trend.
* `bartsevY_periodic`, `bartsevY_exact_recurrent`, `bartsevY_recurrent`:
  exact periodicity and recurrence of the sinusoidal component.
* `bartsevX_step`, `bartsevY_eq_sin_forty_pi_bartsevX`, `bartsevY_step_repaired`,
  `bartsevY_step_paper_false`, `bartsevY_angle_addition`, `bartsevX_inverse_paper_false_at_zero`,
  `bartsevX_inverse_repaired_not_global`, `bartsevX_inverse_repaired_local`,
  `bartsevX_inverse_repaired_iff`:
  discrete recurrence relations, sharp principal-branch inversion domain, and counterexamples to
  the literal discrete and global inverse formulas.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2505_04815

/-! ### 1. Poincaré Recurrence Theorem -/

section PoincareRecurrence

/-- Poincaré recurrence theorem in topological neighborhood form: for a finite measure-preserving
map on a second-countable topological space with measurable open sets, almost every point returns
infinitely often to every neighborhood of itself. -/
theorem poincare_recurrence_ae_nhds {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → X} (hf : MeasurePreserving f μ μ) :
    ∀ᵐ x ∂μ, ∀ s ∈ 𝓝 x, ∃ᶠ n in atTop, f^[n] x ∈ s :=
  hf.conservative.ae_frequently_mem_of_mem_nhds

/-- Poincaré recurrence theorem in metric ball form: for a finite measure-preserving map on a
second-countable pseudometric space with measurable open sets, almost every point returns
arbitrarily close to itself infinitely often. -/
theorem poincare_recurrence_ae_ball {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → X} (hf : MeasurePreserving f μ μ) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, dist (f^[n] x) x < ε := by
  filter_upwards [poincare_recurrence_ae_nhds hf] with x hx ε hε
  simpa only [Metric.mem_ball] using hx (Metric.ball x ε) (Metric.ball_mem_nhds x hε)

/-- Poincaré recurrence for positive-measure sets: every measurable set `s` of nonzero finite
measure contains a point returning to `s` after a positive iterate, and the intersections
`s ∩ f^[m] ⁻¹' s` have nonzero measure for infinitely many `m`. -/
theorem poincare_recurrence_exists_return {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → X} (hf : MeasurePreserving f μ μ) {s : Set X}
    (hs : MeasurableSet s) (hμs : μ s ≠ 0) :
    (∃ x ∈ s, ∃ m ≠ 0, f^[m] x ∈ s) ∧ ∃ᶠ m in atTop, μ (s ∩ f^[m] ⁻¹' s) ≠ 0 :=
  ⟨hf.conservative.exists_mem_iterate_mem hs.nullMeasurableSet hμs,
    hf.conservative.frequently_measure_inter_ne_zero hs.nullMeasurableSet hμs⟩

/-- For a finite measure-preserving map and any measurable set `s`, almost every point of `s`
returns to `s` infinitely often. -/
theorem poincare_recurrence_ae_mem_frequently {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → X} (hf : MeasurePreserving f μ μ) {s : Set X}
    (hs : MeasurableSet s) :
    ∀ᵐ x ∂μ, x ∈ s → ∃ᶠ n in atTop, f^[n] x ∈ s :=
  hf.conservative.ae_mem_imp_frequently_image_mem hs.nullMeasurableSet

end PoincareRecurrence

/-! ### 2. Distance Plot Matrix -/

section DistancePlot

/-- The pairwise distance plot matrix `R_{i, j} = dist (traj i) (traj j)` of a finite trajectory
`traj : Fin N → X` in a pseudometric space. -/
noncomputable def distancePlotMatrix {X : Type*} [PseudoMetricSpace X] {N : ℕ}
    (traj : Fin N → X) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ dist (traj i) (traj j)

theorem distancePlotMatrix_def {X : Type*} [PseudoMetricSpace X] {N : ℕ} (traj : Fin N → X) :
    distancePlotMatrix traj = Matrix.of fun i j ↦ dist (traj i) (traj j) := (rfl)

@[simp]
theorem distancePlotMatrix_apply {X : Type*} [PseudoMetricSpace X] {N : ℕ}
    (traj : Fin N → X) (i j : Fin N) :
    distancePlotMatrix traj i j = dist (traj i) (traj j) := (rfl)

/-- Every entry of a distance plot matrix is nonnegative. -/
theorem distancePlotMatrix_nonneg {X : Type*} [PseudoMetricSpace X] {N : ℕ}
    (traj : Fin N → X) (i j : Fin N) :
    0 ≤ distancePlotMatrix traj i j :=
  dist_nonneg

/-- Every diagonal entry of a distance plot matrix vanishes. -/
theorem distancePlotMatrix_diag {X : Type*} [PseudoMetricSpace X] {N : ℕ}
    (traj : Fin N → X) (i : Fin N) :
    distancePlotMatrix traj i i = 0 :=
  dist_self (traj i)

/-- A distance plot matrix is entrywise symmetric. -/
theorem distancePlotMatrix_symm {X : Type*} [PseudoMetricSpace X] {N : ℕ}
    (traj : Fin N → X) (i j : Fin N) :
    distancePlotMatrix traj i j = distancePlotMatrix traj j i :=
  dist_comm (traj i) (traj j)

/-- A distance plot matrix is a symmetric matrix. -/
theorem distancePlotMatrix_isSymm {X : Type*} [PseudoMetricSpace X] {N : ℕ}
    (traj : Fin N → X) :
    (distancePlotMatrix traj).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, dist_comm]

/-- The entries of a distance plot matrix satisfy the triangle inequality. -/
theorem distancePlotMatrix_triangle {X : Type*} [PseudoMetricSpace X] {N : ℕ}
    (traj : Fin N → X) (i j k : Fin N) :
    distancePlotMatrix traj i k ≤ distancePlotMatrix traj i j + distancePlotMatrix traj j k :=
  dist_triangle (traj i) (traj j) (traj k)

/-- In a metric space, an entry of a distance plot matrix vanishes if and only if the two
trajectory states coincide. -/
theorem distancePlotMatrix_eq_zero_iff {X : Type*} [MetricSpace X] {N : ℕ}
    (traj : Fin N → X) (i j : Fin N) :
    distancePlotMatrix traj i j = 0 ↔ traj i = traj j :=
  dist_eq_zero

/-- In a seminormed additive commutative group, the distance plot matrix entry equals the norm of
the difference of the corresponding trajectory states. -/
theorem distancePlotMatrix_norm_eq {E : Type*} [SeminormedAddCommGroup E] {N : ℕ}
    (traj : Fin N → E) (i j : Fin N) :
    distancePlotMatrix traj i j = ‖traj i - traj j‖ :=
  dist_eq_norm (traj i) (traj j)

/-- A distance plot matrix entry is strictly below `ε` if and only if the first state lies in the
open ball of radius `ε` centered at the second state. -/
theorem distancePlotMatrix_lt_iff_mem_ball {X : Type*} [PseudoMetricSpace X] {N : ℕ}
    (traj : Fin N → X) (i j : Fin N) (ε : ℝ) :
    distancePlotMatrix traj i j < ε ↔ traj i ∈ Metric.ball (traj j) ε := by
  simp [Metric.mem_ball]

end DistancePlot

/-! ### 3. Bartsev Counterexample: Definitions and Linear Flow -/

section BartsevDefs

/-- The monotone linear trend `x(t) = t / 2000`. -/
noncomputable def bartsevX (t : ℝ) : ℝ := t / 2000

theorem bartsevX_def : bartsevX = fun t ↦ t / 2000 := (rfl)

@[simp]
theorem bartsevX_apply (t : ℝ) : bartsevX t = t / 2000 := (rfl)

/-- The periodic sinusoidal signal `y(t) = sin ((π / 50) * t)`. -/
noncomputable def bartsevY (t : ℝ) : ℝ := Real.sin (Real.pi / 50 * t)

theorem bartsevY_def : bartsevY = fun t ↦ Real.sin (Real.pi / 50 * t) := (rfl)

@[simp]
theorem bartsevY_apply (t : ℝ) : bartsevY t = Real.sin (Real.pi / 50 * t) := (rfl)

/-- The constant-velocity real-time linear flow `(t, x) ↦ x + t / 2000` generating the monotone
trend `bartsevX`. -/
noncomputable def bartsevLinearFlow : Flow ℝ ℝ where
  toFun t x := x + t / 2000
  cont' := continuous_snd.add (continuous_fst.div_const 2000)
  map_add' t₁ t₂ x := by ring
  map_zero' x := by ring

theorem bartsevLinearFlow_def :
    (bartsevLinearFlow : ℝ → ℝ → ℝ) = fun t x ↦ x + t / 2000 := (rfl)

@[simp]
theorem bartsevLinearFlow_apply (t x : ℝ) : bartsevLinearFlow t x = x + t / 2000 := (rfl)

/-- The forward trajectory of `bartsevLinearFlow` starting at `0` coincides with `bartsevX`. -/
theorem bartsevLinearFlow_zero_eq_bartsevX (t : ℝ) : bartsevLinearFlow t 0 = bartsevX t := by
  simp

/-- Advancing `bartsevX t` by duration `s` under `bartsevLinearFlow` yields `bartsevX (t + s)`. -/
theorem bartsevLinearFlow_bartsevX (s t : ℝ) :
    bartsevLinearFlow s (bartsevX t) = bartsevX (t + s) := by
  simp only [bartsevLinearFlow_apply, bartsevX_apply]
  ring

end BartsevDefs

/-! ### 4. Non-Recurrence, Non-Attractor Property, and Absence of Finite Invariant Measures -/

section BartsevNonRecurrence

/-- The linear trend `bartsevX` is strictly increasing. -/
theorem bartsevX_strictMono : StrictMono bartsevX := by
  intro a b hab
  simp only [bartsevX_apply]
  linarith

/-- After time `t₀ + 2000 * ε`, the monotone trend `bartsevX` stays strictly outside the
`ε`-neighborhood of `bartsevX t₀`. -/
theorem bartsevX_escapes (t₀ : ℝ) {ε t : ℝ} (hε : 0 < ε) (ht : t₀ + 2000 * ε < t) :
    ε < |bartsevX t - bartsevX t₀| := by
  have hsub : ε < bartsevX t - bartsevX t₀ := by
    simp only [bartsevX_apply]
    linarith
  rwa [abs_of_pos (lt_trans hε hsub)]

/-- The integer-sampled trajectory of `bartsevX` is not recurrent: for every starting time `t₀`
and radius `ε > 0`, it does not revisit `bartsevX t₀` within distance `ε` infinitely often. -/
theorem bartsevX_not_recurrent (t₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ᶠ n : ℕ in atTop, |bartsevX (t₀ + n) - bartsevX t₀| < ε := by
  rw [Filter.not_frequently, Filter.eventually_atTop]
  obtain ⟨N, hN⟩ := exists_nat_gt (2000 * ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlt : t₀ + 2000 * ε < t₀ + (n : ℝ) := by
    have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  exact not_lt.mpr (bartsevX_escapes t₀ hε hlt).le

/-- The delay-coordinate map of `bartsevLinearFlow` with identity observable preserves distances
exactly in every positive embedding dimension `m`. -/
theorem bartsevLinearFlow_delayMap_dist (τ : ℝ) {m : ℕ} (hm : 0 < m) (x y : ℝ) :
    dist (delayMap bartsevLinearFlow id τ m x)
      (delayMap bartsevLinearFlow id τ m y) = |x - y| := by
  refine le_antisymm ?_ ?_
  · rw [dist_pi_le_iff (abs_nonneg _)]
    intro k
    have hsub :
        delayMap bartsevLinearFlow id τ m x k - delayMap bartsevLinearFlow id τ m y k =
          x - y := by
      simp only [delayMap_apply, id_eq, bartsevLinearFlow_apply]; ring
    rw [Real.dist_eq, hsub]
  · have hle := dist_le_pi_dist (delayMap bartsevLinearFlow id τ m x)
      (delayMap bartsevLinearFlow id τ m y) ⟨0, hm⟩
    simpa only [delayMap_zero_coord, id_eq, Real.dist_eq] using hle

/-- The reconstructed delay-coordinate shadow manifold of `bartsevX` escapes every `ε`-ball
around any prior state `bartsevX t₀` for all `t > t₀ + 2000 * ε`. -/
theorem bartsevLinearFlow_delayMap_escapes (τ : ℝ) {m : ℕ} (hm : 0 < m)
    (t₀ : ℝ) {ε t : ℝ} (hε : 0 < ε) (ht : t₀ + 2000 * ε < t) :
    ε < dist (delayMap bartsevLinearFlow id τ m (bartsevX t))
      (delayMap bartsevLinearFlow id τ m (bartsevX t₀)) := by
  rw [bartsevLinearFlow_delayMap_dist τ hm]
  exact bartsevX_escapes t₀ hε ht

/-- The integer-sampled delay-coordinate shadow trajectory of `bartsevX` is not recurrent for any
lag `τ` and positive embedding dimension `m`. -/
theorem bartsevLinearFlow_delayMap_not_recurrent (τ : ℝ) {m : ℕ} (hm : 0 < m)
    (t₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ᶠ n : ℕ in atTop,
      dist (delayMap bartsevLinearFlow id τ m (bartsevX (t₀ + n)))
        (delayMap bartsevLinearFlow id τ m (bartsevX t₀)) < ε := by
  simpa only [bartsevLinearFlow_delayMap_dist τ hm] using bartsevX_not_recurrent t₀ hε

/-- On integer sample times, the distance plot matrix of `bartsevX` grows linearly with index
separation `|i - j| / 2000`. -/
theorem bartsevX_distancePlotMatrix_apply {N : ℕ} (i j : Fin N) :
    distancePlotMatrix (fun k : Fin N ↦ bartsevX (k : ℝ)) i j = |(i : ℝ) - (j : ℝ)| / 2000 := by
  rw [distancePlotMatrix_apply, Real.dist_eq, bartsevX_apply, bartsevX_apply, ← sub_div, abs_div]
  norm_num

/-- No nonempty subset of `ℝ` bounded above can be forward-invariant under `bartsevLinearFlow`. -/
theorem bartsevLinearFlow_no_bddAbove_forwardInvariant {K : Set ℝ}
    (hK_ne : K.Nonempty) (hK_bdd : BddAbove K) :
    ¬ IsForwardInvariant bartsevLinearFlow K := by
  intro hinv
  obtain ⟨M, hM⟩ := hK_bdd
  obtain ⟨x₀, hx₀⟩ := hK_ne
  have hstep : ∀ t : ℝ, 0 ≤ t → x₀ + t / 2000 ≤ M := fun t ht ↦
    hM (by simpa only [bartsevLinearFlow_apply] using hinv ht hx₀)
  have hpos : (0 : ℝ) ≤ 2000 * (max (M - x₀) 0 + 1) := by positivity
  have hle := hstep (2000 * (max (M - x₀) 0 + 1)) hpos
  have hmax : M - x₀ ≤ max (M - x₀) 0 := le_max_left _ _
  linarith

/-- No nonempty compact subset of `ℝ` is forward-invariant under `bartsevLinearFlow`. -/
theorem bartsevLinearFlow_no_compact_forwardInvariant {K : Set ℝ}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) :
    ¬ IsForwardInvariant bartsevLinearFlow K :=
  bartsevLinearFlow_no_bddAbove_forwardInvariant hK_ne hK_comp.bddAbove

/-- The linear trend flow `bartsevLinearFlow` admits no compact attracting set. -/
theorem bartsevLinearFlow_no_compact_attractingSet :
    ¬ ∃ K : Set ℝ, IsCompact K ∧ IsAttractingSet bartsevLinearFlow K := by
  rintro ⟨K, hK_comp, hK_att⟩
  exact bartsevLinearFlow_no_compact_forwardInvariant hK_att.nonempty hK_comp
    hK_att.isForwardInvariant

/-- The linear trend flow `bartsevLinearFlow` admits no compact attractor. -/
theorem bartsevLinearFlow_no_compact_attractor :
    ¬ ∃ K : Set ℝ, IsCompact K ∧ IsAttractor bartsevLinearFlow K := by
  rintro ⟨K, hK_comp, hK_att⟩
  exact bartsevLinearFlow_no_compact_attractingSet ⟨K, hK_comp, hK_att.isAttractingSet⟩

private theorem bartsevLinearStep_iterate (n : ℕ) (x : ℝ) :
    (fun y : ℝ ↦ y + 1 / 2000)^[n] x = x + (n : ℝ) / 2000 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    push_cast
    ring

/-- The unit-time linear trend map `x ↦ x + 1 / 2000` preserves no nonzero finite Borel measure
on `ℝ`, as a direct consequence of Poincaré recurrence. -/
theorem bartsevLinearStep_no_nonzero_finite_invariant_measure {μ : Measure ℝ}
    (hmp : MeasurePreserving (fun x : ℝ ↦ x + 1 / 2000) μ μ)
    (hfin : IsFiniteMeasure μ) :
    μ = 0 := by
  have : IsFiniteMeasure μ := hfin
  have hae := poincare_recurrence_ae_ball hmp
  have hfalse : ∀ᵐ _ : ℝ ∂μ, False := by
    filter_upwards [hae] with x hx
    have hfreq := hx (1 / 2000) (by norm_num)
    have hev : ∀ᶠ n : ℕ in atTop, ¬ dist ((fun y : ℝ ↦ y + 1 / 2000)^[n] x) x < 1 / 2000 := by
      rw [Filter.eventually_atTop]
      refine ⟨1, fun n hn ↦ ?_⟩
      rw [bartsevLinearStep_iterate, Real.dist_eq]
      have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hdiff : x + (n : ℝ) / 2000 - x = (n : ℝ) / 2000 := by ring
      rw [hdiff, abs_of_nonneg (by positivity)]
      linarith
    exact (Filter.not_frequently.mpr hev) hfreq
  have huniv : μ Set.univ = 0 := by
    simpa only [MeasureTheory.ae_iff, not_false_eq_true, Set.ofPred_true] using hfalse
  exact Measure.measure_univ_eq_zero.mp huniv

end BartsevNonRecurrence

/-! ### 5. Periodicity and Recurrence of the Sinusoidal Signal -/

section BartsevPeriodic

/-- The sinusoidal signal `bartsevY` is periodic with period `100`. -/
theorem bartsevY_periodic : Function.Periodic bartsevY 100 := by
  intro t
  simp only [bartsevY_apply]
  have harg : Real.pi / 50 * (t + 100) = Real.pi / 50 * t + 2 * Real.pi := by ring
  rw [harg, Real.sin_add_two_pi]

/-- Shifting time by any natural multiple of `100` leaves `bartsevY` invariant. -/
theorem bartsevY_add_nat_mul_hundred (t : ℝ) (k : ℕ) :
    bartsevY (t + ((100 * k : ℕ) : ℝ)) = bartsevY t := by
  simp only [bartsevY_apply]
  have harg :
      Real.pi / 50 * (t + ((100 * k : ℕ) : ℝ)) = Real.pi / 50 * t + (k : ℕ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [harg, Real.sin_add_nat_mul_two_pi]

/-- Every state of `bartsevY` recurs exactly at infinitely many integer time shifts. -/
theorem bartsevY_exact_recurrent (t : ℝ) :
    ∃ᶠ n : ℕ in atTop, bartsevY (t + n) = bartsevY t := by
  rw [Filter.frequently_atTop]
  intro N
  refine ⟨100 * N, ?_, bartsevY_add_nat_mul_hundred t N⟩
  omega

/-- The integer-sampled trajectory of `bartsevY` is recurrent for every starting time `t` and
every tolerance `ε > 0`. -/
theorem bartsevY_recurrent (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, |bartsevY (t + n) - bartsevY t| < ε := by
  refine (bartsevY_exact_recurrent t).mono fun n hn ↦ ?_
  rw [hn, sub_self, abs_zero]
  exact hε

/-- On integer sample times, the distance plot matrix of `bartsevY` vanishes along every
off-diagonal stripe separated by a multiple of the period `100`. -/
theorem bartsevY_distancePlotMatrix_zero_of_add_mul_hundred {N : ℕ} (i j : Fin N) {k : ℕ}
    (hj : (j : ℕ) = (i : ℕ) + 100 * k) :
    distancePlotMatrix (fun n : Fin N ↦ bartsevY (n : ℝ)) i j = 0 := by
  rw [distancePlotMatrix_apply, Real.dist_eq, hj, Nat.cast_add, bartsevY_add_nat_mul_hundred,
    sub_self, abs_zero]

end BartsevPeriodic

/-! ### 6. Discrete Dynamics, Inverse Relation, and Errata Analysis -/

section BartsevDiscrete

/-- Exact unit-step recurrence for the monotone trend `bartsevX`. -/
theorem bartsevX_step (t : ℝ) : bartsevX (t + 1) = bartsevX t + 1 / 2000 := by
  simp only [bartsevX_apply]; ring

/-- Functional expression of the sinusoidal signal `bartsevY` in terms of `bartsevX`. -/
theorem bartsevY_eq_sin_forty_pi_bartsevX (t : ℝ) :
    bartsevY t = Real.sin (40 * Real.pi * bartsevX t) := by
  simp only [bartsevY_apply, bartsevX_apply]; congr 1; ring

/-- Repaired unit-step formula expressing `bartsevY (t + 1)` in terms of `bartsevX (t + 1)`,
with the phase increment `π / 50`. -/
theorem bartsevY_step_repaired (t : ℝ) :
    bartsevY (t + 1) =
      Real.sin (40 * Real.pi * (bartsevX (t + 1) - 1 / 2000) + Real.pi / 50) := by
  simp only [bartsevY_apply, bartsevX_apply]; congr 1; ring

/-- Counterexample at `t = 0` showing that omitting the factor `π` in the phase increment
`+ 1 / 50` makes the discrete formula for `bartsevY (t + 1)` false. -/
theorem bartsevY_step_paper_false :
    bartsevY (0 + 1) ≠
      Real.sin (40 * Real.pi * (bartsevX (0 + 1) - 1 / 2000) + 1 / 50) := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hargL : bartsevY (0 + 1) = Real.sin (Real.pi / 50) := by
    simp only [bartsevY_apply]; congr 1; ring
  have hargR :
      Real.sin (40 * Real.pi * (bartsevX (0 + 1) - 1 / 2000) + 1 / 50) = Real.sin (1 / 50) := by
    simp only [bartsevX_apply]; congr 1; ring
  rw [hargL, hargR]
  have h1_mem : (1 / 50 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, by linarith⟩
  have h2_mem : (Real.pi / 50 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, by linarith⟩
  exact ne_of_gt (Real.strictMonoOn_sin h1_mem h2_mem (by linarith))

/-- Exact trigonometric angle-addition recurrence for `bartsevY (t + 1)`. -/
theorem bartsevY_angle_addition (t : ℝ) :
    bartsevY (t + 1) =
      bartsevY t * Real.cos (Real.pi / 50) +
        Real.cos (Real.pi / 50 * t) * Real.sin (Real.pi / 50) := by
  simp only [bartsevY_apply]
  have harg : Real.pi / 50 * (t + 1) = Real.pi / 50 * t + Real.pi / 50 := by ring
  rw [harg, Real.sin_add]

/-- Counterexample at `t = 0` showing that the literal inverse formula with `- 1 / 50` (missing
the factor `π`) fails to recover `bartsevX (0 + 1)`. -/
theorem bartsevX_inverse_paper_false_at_zero :
    (Real.arcsin (bartsevY (0 + 1)) - 1 / 50) / (40 * Real.pi) + 1 / 2000 ≠
      bartsevX (0 + 1) := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hy : bartsevY (0 + 1) = Real.sin (Real.pi / 50) := by
    simp only [bartsevY_apply]; congr 1; ring
  have harc : Real.arcsin (bartsevY (0 + 1)) = Real.pi / 50 := by
    rw [hy]; exact Real.arcsin_sin (by linarith) (by linarith)
  rw [harc, bartsevX_apply]
  have hpos : 0 < (Real.pi / 50 - 1 / 50) / (40 * Real.pi) :=
    div_pos (by linarith) (by linarith)
  linarith

/-- For every `t : ℝ`, the principal-branch arcsine inverse expression always lies in the compact
interval `[-25 / 2000, 25 / 2000]`. -/
theorem bartsevX_inverse_repaired_mem_Icc (t : ℝ) :
    (Real.arcsin (bartsevY (t + 1)) - Real.pi / 50) / (40 * Real.pi) + 1 / 2000 ∈
      Set.Icc (-(25 / 2000 : ℝ)) (25 / 2000) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi40 : 0 < 40 * Real.pi := by positivity
  have hlo : -(Real.pi / 2) ≤ Real.arcsin (bartsevY (t + 1)) := Real.neg_pi_div_two_le_arcsin _
  have hhi : Real.arcsin (bartsevY (t + 1)) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  constructor
  · have hdiv :
        -(26 / 2000 : ℝ) ≤ (Real.arcsin (bartsevY (t + 1)) - Real.pi / 50) / (40 * Real.pi) := by
      rw [le_div_iff₀ hpi40]; linarith
    linarith
  · have hdiv :
        (Real.arcsin (bartsevY (t + 1)) - Real.pi / 50) / (40 * Real.pi) ≤ 24 / 2000 := by
      rw [div_le_iff₀ hpi40]; linarith
    linarith

/-- Sharp principal-branch repair of the inverse relation: for `-26 ≤ t ≤ 24`, the repaired
arcsine formula recovers `bartsevX (t + 1)` exactly. -/
theorem bartsevX_inverse_repaired_local {t : ℝ} (hlo : -26 ≤ t) (hhi : t ≤ 24) :
    (Real.arcsin (bartsevY (t + 1)) - Real.pi / 50) / (40 * Real.pi) + 1 / 2000 =
      bartsevX (t + 1) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have harc : Real.arcsin (bartsevY (t + 1)) = Real.pi / 50 * (t + 1) := by
    rw [bartsevY_apply]
    exact Real.arcsin_sin (by nlinarith) (by nlinarith)
  rw [harc, bartsevX_apply]
  have hne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hne]
  ring

/-- Exact validity domain of the repaired inverse formula: it recovers `bartsevX (t + 1)` if and
only if `t ∈ [-26, 24]`. -/
theorem bartsevX_inverse_repaired_iff (t : ℝ) :
    (Real.arcsin (bartsevY (t + 1)) - Real.pi / 50) / (40 * Real.pi) + 1 / 2000 =
      bartsevX (t + 1) ↔ -26 ≤ t ∧ t ≤ 24 := by
  constructor
  · intro h
    have hmem := bartsevX_inverse_repaired_mem_Icc t
    rw [h, bartsevX_apply] at hmem
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  · rintro ⟨hlo, hhi⟩
    exact bartsevX_inverse_repaired_local hlo hhi

/-- Counterexample at `t = 50` showing that even after restoring `π / 50`, the principal-branch
arcsine inverse formula does not hold globally. -/
theorem bartsevX_inverse_repaired_not_global :
    (Real.arcsin (bartsevY (50 + 1)) - Real.pi / 50) / (40 * Real.pi) + 1 / 2000 ≠
      bartsevX (50 + 1) := by
  rw [ne_eq, bartsevX_inverse_repaired_iff]
  norm_num

end BartsevDiscrete

end Papers.arxiv_2505_04815
