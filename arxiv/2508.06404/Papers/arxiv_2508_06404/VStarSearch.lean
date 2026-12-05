module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdullah Zareh Andaryan, Michael G. H.
   Bell, Mohsen Ramezani, Glenn Geers, "V*: An Efficient Motion Planning Algorithm for
   Autonomous Vehicles", arXiv:2508.06404, https://arxiv.org/abs/2508.06404v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abdullah Zareh Andaryan, Michael G. H. Bell,
Mohsen Ramezani, Glenn Geers, "V*: An Efficient Motion Planning Algorithm for Autonomous
Vehicles", arXiv:2508.06404 (v1), https://arxiv.org/abs/2508.06404v1. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2508_06404/README.md.
-/

public import PaperLib.Optimization.Combinatorial.HeuristicSearch.AStar
public import Papers.arxiv_2508_06404.Defs
public import Papers.arxiv_2508_06404.HexagonalLattice

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The V* Space-Time-Velocity Search Algorithm, Optimality, and Termination

This module formalizes dynamic hexagonal neighbor generation, the Euclidean time-to-go heuristic,
optimality (Proposition 1), and finite-time termination with stationary waiting actions
(Proposition 4) for the V* autonomous vehicle motion planning algorithm of Andaryan, Bell,
Ramezani, and Geers (`arXiv:2508.06404v1`), instantiated directly on the canonical A* search
formalization `Quiver.astarRun` from `PaperLib.Optimization.HeuristicSearch.AStar`.

## Main declarations

* `Papers.arxiv_2508_06404.hexIndexBound`,
  `Papers.arxiv_2508_06404.hexLatticeIndexPairs`,
  `Papers.arxiv_2508_06404.hexLatticeDisplacement`: candidate hexagonal index grid
  `[-I_max, I_max]² \ {(0, 0)}` with `I_max = ⌈v_max / m⌉ + 1` and lattice displacement vectors.
* `Papers.arxiv_2508_06404.IsAdmissibleNeighbourTransitionLiteral`,
  `Papers.arxiv_2508_06404.IsAdmissibleNeighbourTransition`,
  `Papers.arxiv_2508_06404.not_isAdmissibleNeighbourTransitionLiteral_straight_ahead`,
  `Papers.arxiv_2508_06404.isAdmissibleNeighbourTransition_straight_ahead`: literal and repaired
  steering-cone kinematic admissibility filters for `generate_neighbours`, with straight-ahead
  counterexample and repair verification on the benchmark vehicle parameters.
* `Papers.arxiv_2508_06404.IsArcGeometryRadiusSpeed`,
  `Papers.arxiv_2508_06404.IsGeneratedNeighbour`,
  `Papers.arxiv_2508_06404.IsGeneratedNeighbour.isVelocityBoundedStep`,
  `Papers.arxiv_2508_06404.isGeneratedNeighbour_straight_ahead`,
  `Papers.arxiv_2508_06404.isGeneratedNeighbour_turning`: full Algorithm 2 transition relation
  linking arc-geometry radius/speed computation to the velocity-bound hypothesis of Proposition 1,
  with straight-ahead (`δ_max = π / 6`) and `60°` turning (`δ_max = π / 3`) verification witnesses.
* `Papers.arxiv_2508_06404.vstarEuclideanHeuristic`,
  `Papers.arxiv_2508_06404.vstarEuclideanHeuristic_consistent`,
  `Papers.arxiv_2508_06404.vstarEuclideanHeuristic_admissible`,
  `Papers.arxiv_2508_06404.vstar_optimal_at_extract_goal`,
  `Papers.arxiv_2508_06404.vstar_optimal_at_extract_eps_goal`,
  `Papers.arxiv_2508_06404.vstar_optimal_at_termination`: consistency, admissibility, and
  exact/`ε`-threshold extraction and termination optimality of `Quiver.astarRun` with the
  Euclidean time-to-go heuristic.
* `Papers.arxiv_2508_06404.vstarLattice_card_le`,
  `Papers.arxiv_2508_06404.discreteTimeStepIndices`,
  `Papers.arxiv_2508_06404.vstarStationaryStates_card_le`,
  `Papers.arxiv_2508_06404.vstarStationaryStates_card_le_of_ge`,
  `Papers.arxiv_2508_06404.vstar_start_key_le_shortestPathDist`,
  `Papers.arxiv_2508_06404.vstar_min_key_le_shortestPathDist_of_notMem_closedSet`,
  `Papers.arxiv_2508_06404.vstar_never_expands_key_gt_shortestPathDist`,
  `Papers.arxiv_2508_06404.vstar_card_unexpanded_astarStep_lt`,
  `Papers.arxiv_2508_06404.vstar_terminates_within_lattice_card`,
  `Papers.arxiv_2508_06404.vstar_terminates_within_horizon_card`,
  `Papers.arxiv_2508_06404.IsVStarTerminalState`,
  `Papers.arxiv_2508_06404.vstar_exists_stop_step_le_lattice_card`,
  `Papers.arxiv_2508_06404.vstar_exists_first_stop_step_le_lattice_card`: finite state-space and
  stationary-waiting bounds, monotonic key bounds, strict decrease of unexpanded nodes, and finite
  termination of `Quiver.astarRun` within `|X| * |Y| * |Θ| * |V| * |T|` and horizon bounds.
* `Papers.arxiv_2508_06404.vstar_waiting_and_motion_verification`: intended-domain joint
  non-vacuity verification on a four-node space-time-velocity quiver combining stationary waiting
  and hexagonal motion.

## Source correspondence

* Algorithm `alg:generate_neighbours` (`main.tex` lines 462–492): `hexIndexBound`,
  `hexLatticeIndexPairs`, `hexLatticeDisplacement`, `IsAdmissibleNeighbourTransitionLiteral`,
  `IsAdmissibleNeighbourTransition`, `not_isAdmissibleNeighbourTransitionLiteral_straight_ahead`,
  `isAdmissibleNeighbourTransition_straight_ahead`, `IsArcGeometryRadiusSpeed`,
  `IsGeneratedNeighbour`, `IsGeneratedNeighbour.isVelocityBoundedStep`,
  `isGeneratedNeighbour_straight_ahead`, `isGeneratedNeighbour_turning`.
* Algorithm `alg:vstar` (`main.tex` lines 402–437) and Proposition `pr_optimal`
  (`main.tex` lines 508–534): `vstarEuclideanHeuristic`, `vstarEuclideanHeuristic_consistent`,
  `vstarEuclideanHeuristic_le_path_weight`, `vstarEuclideanHeuristic_admissible`,
  `vstarEuclideanHeuristic_admissible_eps`, `vstar_optimal_at_extract_goal`,
  `vstar_optimal_at_extract_eps_goal`, `vstar_optimal_at_termination`.
* Proposition `pr_terminate` (`main.tex` lines 678–706): `vstarLattice_card_le`,
  `discreteTimeStepIndices`, `vstarStationaryStates_card_le`,
  `vstarStationaryStates_card_le_of_ge`, `vstar_start_key_le_shortestPathDist`,
  `vstar_min_key_le_shortestPathDist_of_notMem_closedSet`,
  `vstar_never_expands_key_gt_shortestPathDist`, `vstar_card_unexpanded_astarStep_lt`,
  `vstar_terminates_within_lattice_card`, `vstar_terminates_within_horizon_card`,
  `IsVStarTerminalState`, `vstar_exists_stop_step_le_lattice_card`,
  `vstar_exists_first_stop_step_le_lattice_card`.

## Formalization Notes

See `README.md#formalization-notes` for the reversed inequality in the steering-cone filter of
Algorithm `alg:generate_neighbours` (`main.tex` line 476), witnessed by
`not_isAdmissibleNeighbourTransitionLiteral_straight_ahead` and repaired in
`IsAdmissibleNeighbourTransition`.
-/

public section

namespace Papers.arxiv_2508_06404

open PaperLib.Quiver _root_.Quiver

/-! ### 1. Dynamic Neighbor Generation (`alg:generate_neighbours`) -/

/-- The hexagonal lattice index bound `I_max = ⌈v_max / m⌉ + 1` used in `generate_neighbours` to
bound candidate lattice offsets per time step. -/
noncomputable def hexIndexBound (vMax m : ℝ) : ℤ :=
  ⌈vMax / m⌉ + 1

/-- Definitional expansion of `hexIndexBound`. -/
theorem hexIndexBound_def (vMax m : ℝ) :
    hexIndexBound vMax m = ⌈vMax / m⌉ + 1 := by
  rfl

/-- When `0 ≤ vMax` and `0 < m`, the hexagonal index bound satisfies `1 ≤ hexIndexBound vMax m`. -/
theorem one_le_hexIndexBound {vMax m : ℝ} (hv : 0 ≤ vMax) (hm : 0 < m) :
    1 ≤ hexIndexBound vMax m := by
  rw [hexIndexBound_def]
  have hc : (0 : ℤ) ≤ ⌈vMax / m⌉ := Int.ceil_nonneg (div_nonneg hv hm.le)
  omega

/-- The finite set of candidate hexagonal lattice index pairs
`(i, j) ∈ [-I_max, I_max]² \ {(0, 0)}` scanned by `generate_neighbours`. -/
noncomputable def hexLatticeIndexPairs (vMax m : ℝ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-hexIndexBound vMax m) (hexIndexBound vMax m) ×ˢ
    Finset.Icc (-hexIndexBound vMax m) (hexIndexBound vMax m)).erase (0, 0)

/-- Definitional expansion of `hexLatticeIndexPairs`. -/
theorem hexLatticeIndexPairs_def (vMax m : ℝ) :
    hexLatticeIndexPairs vMax m =
      (Finset.Icc (-hexIndexBound vMax m) (hexIndexBound vMax m) ×ˢ
        Finset.Icc (-hexIndexBound vMax m) (hexIndexBound vMax m)).erase (0, 0) := by
  rfl

/-- The zero offset `(0, 0)` is excluded from `hexLatticeIndexPairs`. -/
theorem zero_notMem_hexLatticeIndexPairs (vMax m : ℝ) :
    (0, 0) ∉ hexLatticeIndexPairs vMax m := by
  rw [hexLatticeIndexPairs_def]
  exact Finset.notMem_erase (0, 0) _

@[simp, grind =]
theorem mem_hexLatticeIndexPairs_iff (vMax m : ℝ) (ij : ℤ × ℤ) :
    ij ∈ hexLatticeIndexPairs vMax m ↔
      ij ≠ (0, 0) ∧
      -hexIndexBound vMax m ≤ ij.1 ∧ ij.1 ≤ hexIndexBound vMax m ∧
      -hexIndexBound vMax m ≤ ij.2 ∧ ij.2 ≤ hexIndexBound vMax m := by
  simp only [hexLatticeIndexPairs_def, Finset.mem_erase, ne_eq, Finset.mem_product,
    Finset.mem_Icc]
  tauto

/-- Hexagonal lattice displacement vector `i u₁ + j u₂` at angular increment `π / 3` and lattice
magnitude `m`. -/
noncomputable def hexLatticeDisplacement (m : ℝ) (i j : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  waypointLatticePoint 0 m (Real.pi / 3) i j

/-- Definitional expansion of `hexLatticeDisplacement`. -/
theorem hexLatticeDisplacement_def (m : ℝ) (i j : ℤ) :
    hexLatticeDisplacement m i j = waypointLatticePoint 0 m (Real.pi / 3) i j := by
  rfl

/-- For `0 < m` and any nonzero index pair `(i, j) ≠ (0, 0)`, the hexagonal lattice displacement
vector is nonzero. -/
theorem hexLatticeDisplacement_ne_zero {m : ℝ} (hm : 0 < m) {i j : ℤ} (hij : (i, j) ≠ (0, 0)) :
    hexLatticeDisplacement m i j ≠ 0 := by
  intro hEq
  rw [hexLatticeDisplacement_def] at hEq
  have hEq' : waypointLatticePoint 0 m (Real.pi / 3) i j =
      waypointLatticePoint 0 m (Real.pi / 3) 0 0 :=
    hEq.trans (waypointLatticePoint_zero_zero 0 m (Real.pi / 3)).symm
  rw [waypointLatticePoint_pi_div_three_eq_iff 0 hm] at hEq'
  rcases hEq' with ⟨rfl, rfl⟩
  exact hij rfl

/-- Literal steering-cone admissibility predicate from `generate_neighbours`, retaining the
reversed heading-cone inequality `(p₀ cos θ + p₁ sin θ) / ‖p‖ ≤ cos δ_max`. -/
def IsAdmissibleNeighbourTransitionLiteral (m L δMax vMax a r τ : ℝ)
    (n n' : VStarNode) (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  p ≠ 0 ∧
  n'.pos = n.pos + p ∧
  (p 0 * Real.cos n.heading + p 1 * Real.sin n.heading) / ‖p‖ ≤ Real.cos δMax ∧
  0 ≤ n'.speed ∧
  n.speed - a ≤ n'.speed ∧
  n'.speed ≤ n.speed + a ∧
  n'.speed ≤ vMax ∧
  L / m < r ∧
  n'.time = n.time + τ

/-- Definitional expansion of `IsAdmissibleNeighbourTransitionLiteral`. -/
theorem isAdmissibleNeighbourTransitionLiteral_def (m L δMax vMax a r τ : ℝ)
    (n n' : VStarNode) (p : EuclideanSpace ℝ (Fin 2)) :
    IsAdmissibleNeighbourTransitionLiteral m L δMax vMax a r τ n n' p =
      (p ≠ 0 ∧
      n'.pos = n.pos + p ∧
      (p 0 * Real.cos n.heading + p 1 * Real.sin n.heading) / ‖p‖ ≤ Real.cos δMax ∧
      0 ≤ n'.speed ∧
      n.speed - a ≤ n'.speed ∧
      n'.speed ≤ n.speed + a ∧
      n'.speed ≤ vMax ∧
      L / m < r ∧
      n'.time = n.time + τ) := by
  rfl

@[simp, grind =]
theorem isAdmissibleNeighbourTransitionLiteral_iff (m L δMax vMax a r τ : ℝ)
    (n n' : VStarNode) (p : EuclideanSpace ℝ (Fin 2)) :
    IsAdmissibleNeighbourTransitionLiteral m L δMax vMax a r τ n n' p ↔
      p ≠ 0 ∧
      n'.pos = n.pos + p ∧
      (p 0 * Real.cos n.heading + p 1 * Real.sin n.heading) / ‖p‖ ≤ Real.cos δMax ∧
      0 ≤ n'.speed ∧
      n.speed - a ≤ n'.speed ∧
      n'.speed ≤ n.speed + a ∧
      n'.speed ≤ vMax ∧
      L / m < r ∧
      n'.time = n.time + τ := by
  rfl

/-- Repaired geometric and kinematic admissibility filter of `generate_neighbours`: a nonzero
hexagonal lattice displacement `p` lies within the forward steering cone
`cos δ_max ≤ (p₀ cos θ + p₁ sin θ) / ‖p‖`, with speed in `[0, v_max] ∩ [v - a, v + a]`, turning
radius `r > L / m`, and time advancing by `τ`. -/
def IsAdmissibleNeighbourTransition (m L δMax vMax a r τ : ℝ)
    (n n' : VStarNode) (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  p ≠ 0 ∧
  n'.pos = n.pos + p ∧
  Real.cos δMax ≤ (p 0 * Real.cos n.heading + p 1 * Real.sin n.heading) / ‖p‖ ∧
  0 ≤ n'.speed ∧
  n.speed - a ≤ n'.speed ∧
  n'.speed ≤ n.speed + a ∧
  n'.speed ≤ vMax ∧
  L / m < r ∧
  n'.time = n.time + τ

/-- Definitional expansion of `IsAdmissibleNeighbourTransition`. -/
theorem isAdmissibleNeighbourTransition_def (m L δMax vMax a r τ : ℝ)
    (n n' : VStarNode) (p : EuclideanSpace ℝ (Fin 2)) :
    IsAdmissibleNeighbourTransition m L δMax vMax a r τ n n' p =
      (p ≠ 0 ∧
      n'.pos = n.pos + p ∧
      Real.cos δMax ≤ (p 0 * Real.cos n.heading + p 1 * Real.sin n.heading) / ‖p‖ ∧
      0 ≤ n'.speed ∧
      n.speed - a ≤ n'.speed ∧
      n'.speed ≤ n.speed + a ∧
      n'.speed ≤ vMax ∧
      L / m < r ∧
      n'.time = n.time + τ) := by
  rfl

@[simp, grind =]
theorem isAdmissibleNeighbourTransition_iff (m L δMax vMax a r τ : ℝ)
    (n n' : VStarNode) (p : EuclideanSpace ℝ (Fin 2)) :
    IsAdmissibleNeighbourTransition m L δMax vMax a r τ n n' p ↔
      p ≠ 0 ∧
      n'.pos = n.pos + p ∧
      Real.cos δMax ≤ (p 0 * Real.cos n.heading + p 1 * Real.sin n.heading) / ‖p‖ ∧
      0 ≤ n'.speed ∧
      n.speed - a ≤ n'.speed ∧
      n'.speed ≤ n.speed + a ∧
      n'.speed ≤ vMax ∧
      L / m < r ∧
      n'.time = n.time + τ := by
  rfl

/-- Every transition admitted by `IsAdmissibleNeighbourTransition` satisfies the combined speed
bounds `max 0 (v - a) ≤ v' ≤ min (v + a) v_max` and turning-radius bound `L / m < r`. -/
theorem IsAdmissibleNeighbourTransition.speed_and_radius_bounds
    {m L δMax vMax a r τ : ℝ} {n n' : VStarNode} {p : EuclideanSpace ℝ (Fin 2)}
    (h : IsAdmissibleNeighbourTransition m L δMax vMax a r τ n n' p) :
    max 0 (n.speed - a) ≤ n'.speed ∧ n'.speed ≤ min (n.speed + a) vMax ∧ L / m < r := by
  rcases h with ⟨_, _, _, h0, hmin, hmax, hvMax, hr, _⟩
  exact ⟨max_le h0 hmin, le_min hmax hvMax, hr⟩

private lemma hexLatticeDisplacement_one_one_zero :
    hexLatticeDisplacement 1 1 0 = planarVec 1 0 := by
  rw [hexLatticeDisplacement_def, ← planarVec_zero_zero, waypointLatticePoint_planarVec]
  simp

private lemma cos_pi_div_six_lt_one : Real.cos (Real.pi / 6) < 1 := by
  rw [Real.cos_pi_div_six]
  have hsq : Real.sqrt 3 < 2 := by
    calc Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-- Counterexample to the literal inequality in `generate_neighbours`: on the benchmark vehicle
parameters (`m = 1, L = 2, δ_max = π / 6, v_max = 4, a = 2, r = 4, τ = 1`), the straight-ahead
hexagonal lattice step `p = (1, 0)` from heading `0` has cosine alignment `1 > cos(π / 6) = √3 / 2`
and is rejected by `IsAdmissibleNeighbourTransitionLiteral`. -/
theorem not_isAdmissibleNeighbourTransitionLiteral_straight_ahead :
    let n : VStarNode := ⟨planarVec 0 0, 0, 2, 0⟩
    let n' : VStarNode := ⟨planarVec 1 0, 0, 2, 1⟩
    let p : EuclideanSpace ℝ (Fin 2) := hexLatticeDisplacement 1 1 0
    ¬ IsAdmissibleNeighbourTransitionLiteral 1 2 (Real.pi / 6) 4 2 4 1 n n' p := by
  intro n n' p hLit
  rcases hLit with ⟨_, _, hCone, _⟩
  have hp : p = planarVec 1 0 := hexLatticeDisplacement_one_one_zero
  have hCos : (p 0 * Real.cos n.heading + p 1 * Real.sin n.heading) / ‖p‖ = 1 := by
    rw [hp]
    simp [n]
  rw [hCos] at hCone
  linarith [cos_pi_div_six_lt_one]

/-- Repair verification: on the exact same benchmark parameters and straight-ahead hexagonal step
`p = (1, 0)`, the repaired forward-cone predicate `IsAdmissibleNeighbourTransition` admits the
transition. -/
theorem isAdmissibleNeighbourTransition_straight_ahead :
    let n : VStarNode := ⟨planarVec 0 0, 0, 2, 0⟩
    let n' : VStarNode := ⟨planarVec 1 0, 0, 2, 1⟩
    let p : EuclideanSpace ℝ (Fin 2) := hexLatticeDisplacement 1 1 0
    IsAdmissibleNeighbourTransition 1 2 (Real.pi / 6) 4 2 4 1 n n' p := by
  intro n n' p
  have hp : p = planarVec 1 0 := hexLatticeDisplacement_one_one_zero
  refine ⟨hexLatticeDisplacement_ne_zero (by norm_num) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [n, n', hp]
  · have hCos : (p 0 * Real.cos n.heading + p 1 * Real.sin n.heading) / ‖p‖ = 1 := by
      rw [hp]
      simp [n]
    rw [hCos]
    exact cos_pi_div_six_lt_one.le
  · norm_num [n']
  · norm_num [n, n']
  · norm_num [n, n']
  · norm_num [n']
  · norm_num
  · norm_num [n, n']

/-- Arc-geometry radius and speed relation from `generate_neighbours`: either straight-line motion
(`φ = 0`, `v' = ‖p‖ / T`, `r > 0`) or circular-arc motion (`φ ≠ 0`, `r > 0`, chord length
`‖p‖ = 2 r |sin(φ / 2)|`, and arc speed `v' = r |φ| / T`). -/
def IsArcGeometryRadiusSpeed (p : EuclideanSpace ℝ (Fin 2)) (φ T r v' : ℝ) : Prop :=
  (φ = 0 ∧ v' = ‖p‖ / T ∧ 0 < r) ∨
    (φ ≠ 0 ∧ 0 < r ∧ ‖p‖ = 2 * r * |Real.sin (φ / 2)| ∧ v' = r * |φ| / T)

/-- Definitional expansion of `IsArcGeometryRadiusSpeed`. -/
theorem isArcGeometryRadiusSpeed_def (p : EuclideanSpace ℝ (Fin 2)) (φ T r v' : ℝ) :
    IsArcGeometryRadiusSpeed p φ T r v' =
      ((φ = 0 ∧ v' = ‖p‖ / T ∧ 0 < r) ∨
        (φ ≠ 0 ∧ 0 < r ∧ ‖p‖ = 2 * r * |Real.sin (φ / 2)| ∧ v' = r * |φ| / T)) := by
  rfl

@[simp, grind =]
theorem isArcGeometryRadiusSpeed_iff (p : EuclideanSpace ℝ (Fin 2)) (φ T r v' : ℝ) :
    IsArcGeometryRadiusSpeed p φ T r v' ↔
      (φ = 0 ∧ v' = ‖p‖ / T ∧ 0 < r) ∨
        (φ ≠ 0 ∧ 0 < r ∧ ‖p‖ = 2 * r * |Real.sin (φ / 2)| ∧ v' = r * |φ| / T) := by
  rfl

/-- Full single-step neighbor transition relation of `generate_neighbours` under the repaired
steering-cone filter: there exist a candidate hexagonal offset
`(i, j) ∈ [-I_max, I_max]² \ {(0, 0)}` with displacement `p = i u₁ + j u₂`, a turning angle `φ`
matching `n'.heading - n.heading` modulo `2π`, and a positive turning radius `r` such that `p`
points along `n'.heading`, `(p, φ, T, r, n'.speed)` satisfies `IsArcGeometryRadiusSpeed`, and
`(n, n', p)` passes `IsAdmissibleNeighbourTransition` with discrete time increment `1`. -/
def IsGeneratedNeighbour (m L T δMax vMax a : ℝ) (n n' : VStarNode) : Prop :=
  ∃ i j : ℤ,
    (i, j) ∈ hexLatticeIndexPairs vMax m ∧
    let p := hexLatticeDisplacement m i j
    ∃ φ r : ℝ,
      p = planarVec (‖p‖ * Real.cos n'.heading) (‖p‖ * Real.sin n'.heading) ∧
      Real.cos φ = Real.cos (n'.heading - n.heading) ∧
      Real.sin φ = Real.sin (n'.heading - n.heading) ∧
      IsArcGeometryRadiusSpeed p φ T r n'.speed ∧
      IsAdmissibleNeighbourTransition m L δMax vMax a r 1 n n' p

/-- Definitional expansion of `IsGeneratedNeighbour`. -/
theorem isGeneratedNeighbour_def (m L T δMax vMax a : ℝ) (n n' : VStarNode) :
    IsGeneratedNeighbour m L T δMax vMax a n n' =
      (∃ i j : ℤ,
        (i, j) ∈ hexLatticeIndexPairs vMax m ∧
        let p := hexLatticeDisplacement m i j
        ∃ φ r : ℝ,
          p = planarVec (‖p‖ * Real.cos n'.heading) (‖p‖ * Real.sin n'.heading) ∧
          Real.cos φ = Real.cos (n'.heading - n.heading) ∧
          Real.sin φ = Real.sin (n'.heading - n.heading) ∧
          IsArcGeometryRadiusSpeed p φ T r n'.speed ∧
          IsAdmissibleNeighbourTransition m L δMax vMax a r 1 n n' p) := by
  rfl

@[simp, grind =]
theorem isGeneratedNeighbour_iff (m L T δMax vMax a : ℝ) (n n' : VStarNode) :
    IsGeneratedNeighbour m L T δMax vMax a n n' ↔
      ∃ i j : ℤ,
        (i, j) ∈ hexLatticeIndexPairs vMax m ∧
        let p := hexLatticeDisplacement m i j
        ∃ φ r : ℝ,
          p = planarVec (‖p‖ * Real.cos n'.heading) (‖p‖ * Real.sin n'.heading) ∧
          Real.cos φ = Real.cos (n'.heading - n.heading) ∧
          Real.sin φ = Real.sin (n'.heading - n.heading) ∧
          IsArcGeometryRadiusSpeed p φ T r n'.speed ∧
          IsAdmissibleNeighbourTransition m L δMax vMax a r 1 n n' p := by
  rfl

/-- Every transition generated by `generate_neighbours` over planning duration `T > 0` satisfies
the Euclidean displacement bound `dist n.pos n'.pos ≤ vMax * T` and unit time advance
`n'.time = n.time + 1`, bridging circular-arc neighbor generation to the velocity-bounded step
hypothesis of V* optimality. -/
theorem IsGeneratedNeighbour.isVelocityBoundedStep
    {m L T δMax vMax a : ℝ} {n n' : VStarNode} (hT : 0 < T)
    (hGen : IsGeneratedNeighbour m L T δMax vMax a n n') :
    dist n.pos n'.pos ≤ vMax * T ∧ n'.time = n.time + 1 := by
  rw [isGeneratedNeighbour_iff] at hGen
  rcases hGen with ⟨i, j, _, φ, r, _, _, _, hArc, hAdm⟩
  set p := hexLatticeDisplacement m i j
  rw [isAdmissibleNeighbourTransition_iff] at hAdm
  rcases hAdm with ⟨_, hPos, _, _, _, _, hvMax, _, hTime⟩
  refine ⟨?_, hTime⟩
  have hDist : dist n.pos n'.pos = ‖p‖ := by
    rw [hPos, dist_eq_norm, sub_add_cancel_left, norm_neg]
  rw [hDist]
  rw [isArcGeometryRadiusSpeed_iff] at hArc
  rcases hArc with ⟨_, hvEq, _⟩ | ⟨_, hrPos, hChord, hvEq⟩
  · have hpEq : ‖p‖ = n'.speed * T := by
      rw [hvEq, div_mul_cancel₀ _ (ne_of_gt hT)]
    rw [hpEq]
    exact mul_le_mul_of_nonneg_right hvMax hT.le
  · have hSin : |Real.sin (φ / 2)| ≤ |φ| / 2 := by
      calc |Real.sin (φ / 2)| ≤ |φ / 2| := Real.abs_sin_le_abs
        _ = |φ| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hChordLe : ‖p‖ ≤ r * |φ| := by
      calc ‖p‖ = 2 * r * |Real.sin (φ / 2)| := hChord
        _ ≤ 2 * r * (|φ| / 2) :=
          mul_le_mul_of_nonneg_left hSin (by positivity)
        _ = r * |φ| := by ring
    have hArcEq : r * |φ| = n'.speed * T := by
      rw [hvEq, div_mul_cancel₀ _ (ne_of_gt hT)]
    calc ‖p‖ ≤ r * |φ| := hChordLe
      _ = n'.speed * T := hArcEq
      _ ≤ vMax * T := mul_le_mul_of_nonneg_right hvMax hT.le

private lemma hexIndexBound_four_one : hexIndexBound 4 1 = 5 := by
  rw [hexIndexBound_def]
  norm_num

private lemma hexLatticeDisplacement_one_zero_three :
    hexLatticeDisplacement 1 0 3 = planarVec (3 / 2) (3 * Real.sqrt 3 / 2) := by
  rw [hexLatticeDisplacement_def, ← planarVec_zero_zero, waypointLatticePoint_planarVec,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  congr 1 <;> push_cast <;> ring

/-- Intended-domain straight-ahead neighbor generation check on the exact benchmark vehicle
parameters (`m = 1, L = 2, T = 1, δ_max = π / 6, v_max = 4, a = 2`): offset `(1, 0)` transitions
from `⟨0, 0, 1, 0⟩` to `⟨(1, 0), 0, 1, 1⟩`. -/
theorem isGeneratedNeighbour_straight_ahead :
    IsGeneratedNeighbour 1 2 1 (Real.pi / 6) 4 2
      ⟨0, 0, 1, 0⟩ ⟨planarVec 1 0, 0, 1, 1⟩ := by
  rw [isGeneratedNeighbour_iff]
  refine ⟨1, 0, ?_, 0, 3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_hexLatticeIndexPairs_iff, hexIndexBound_four_one]
    decide
  · have hp : hexLatticeDisplacement 1 1 0 = planarVec 1 0 := hexLatticeDisplacement_one_one_zero
    rw [hp]
    simp
  · simp
  · simp
  · rw [isArcGeometryRadiusSpeed_iff]
    left
    have hp : hexLatticeDisplacement 1 1 0 = planarVec 1 0 := hexLatticeDisplacement_one_one_zero
    rw [hp]
    simp
  · rw [isAdmissibleNeighbourTransition_iff]
    have hp : hexLatticeDisplacement 1 1 0 = planarVec 1 0 := hexLatticeDisplacement_one_one_zero
    refine ⟨hexLatticeDisplacement_ne_zero (by norm_num) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩
    · simp [hp]
    · rw [hp]
      simpa using cos_pi_div_six_lt_one.le
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num

/-- Intended-domain nontrivial `60°` turning neighbor generation check (`m = 1, L = 2, T = 1,
δ_max = π / 3, v_max = 4, a = 2`): offset `(0, 3)` transitions from `⟨0, 0, 2, 0⟩` to
`⟨(3 / 2, 3 √3 / 2), π / 3, π, 1⟩` with turning angle `φ = π / 3` and turning radius
`r = 3 > L / m = 2`. -/
theorem isGeneratedNeighbour_turning :
    IsGeneratedNeighbour 1 2 1 (Real.pi / 3) 4 2
      ⟨0, 0, 2, 0⟩ ⟨planarVec (3 / 2) (3 * Real.sqrt 3 / 2), Real.pi / 3, Real.pi, 1⟩ := by
  rw [isGeneratedNeighbour_iff]
  have hp : hexLatticeDisplacement 1 0 3 = planarVec (3 / 2) (3 * Real.sqrt 3 / 2) :=
    hexLatticeDisplacement_one_zero_three
  have hNorm : ‖hexLatticeDisplacement 1 0 3‖ = 3 := by
    rw [hp, norm_planarVec]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h9 : (3 / 2 : ℝ) ^ 2 + (3 * Real.sqrt 3 / 2) ^ 2 = 3 ^ 2 := by
      calc (3 / 2 : ℝ) ^ 2 + (3 * Real.sqrt 3 / 2) ^ 2
          = 9 / 4 + 9 * Real.sqrt 3 ^ 2 / 4 := by ring
        _ = 9 / 4 + 9 * 3 / 4 := by rw [hsq3]
        _ = 3 ^ 2 := by norm_num
    rw [h9, Real.sqrt_sq (by norm_num)]
  refine ⟨0, 3, ?_, Real.pi / 3, 3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_hexLatticeIndexPairs_iff, hexIndexBound_four_one]
    decide
  · rw [hNorm, hp, Real.cos_pi_div_three, Real.sin_pi_div_three]
    congr 1 <;> ring
  · simp
  · simp
  · rw [isArcGeometryRadiusSpeed_iff]
    right
    have hpiPos : 0 < Real.pi := Real.pi_pos
    refine ⟨by positivity, by norm_num, ?_, ?_⟩
    · have hHalf : Real.pi / 3 / 2 = Real.pi / 6 := by ring
      rw [hNorm, hHalf, Real.sin_pi_div_six]
      norm_num
    · rw [abs_of_pos (by positivity : 0 < Real.pi / 3)]
      ring
  · rw [isAdmissibleNeighbourTransition_iff]
    have hpiPos : 0 < Real.pi := Real.pi_pos
    have hpiLt4 : Real.pi < 4 := Real.pi_lt_four
    refine ⟨hexLatticeDisplacement_ne_zero (by norm_num) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩
    · simp [hp]
    · rw [hNorm, hp, Real.cos_pi_div_three]
      simp
      norm_num
    · linarith
    · linarith
    · linarith
    · linarith
    · norm_num
    · norm_num

/-! ### 2. Euclidean Heuristic and Optimality of V* (`pr_optimal`) -/

/-- The Euclidean time-to-go heuristic `h(u) = dist((node u).pos, goalPos) / vMax` valued in
`WithTop ℝ` for canonical `Quiver.astarRun`. -/
noncomputable def vstarEuclideanHeuristic {V : Type*} (node : V → VStarNode)
    (goalPos : EuclideanSpace ℝ (Fin 2)) (vMax : ℝ) (u : V) : WithTop ℝ :=
  ((dist (node u).pos goalPos / vMax : ℝ) : WithTop ℝ)

/-- Definitional expansion of `vstarEuclideanHeuristic`. -/
theorem vstarEuclideanHeuristic_def {V : Type*} (node : V → VStarNode)
    (goalPos : EuclideanSpace ℝ (Fin 2)) (vMax : ℝ) :
    vstarEuclideanHeuristic node goalPos vMax =
      fun u ↦ ((dist (node u).pos goalPos / vMax : ℝ) : WithTop ℝ) := by
  rfl

@[simp, grind =]
theorem vstarEuclideanHeuristic_apply {V : Type*} (node : V → VStarNode)
    (goalPos : EuclideanSpace ℝ (Fin 2)) (vMax : ℝ) (u : V) :
    vstarEuclideanHeuristic node goalPos vMax u =
      ((dist (node u).pos goalPos / vMax : ℝ) : WithTop ℝ) := by
  rfl

/-- The Euclidean time-to-go heuristic is finite at every vertex. -/
theorem vstarEuclideanHeuristic_ne_top {V : Type*} (node : V → VStarNode)
    (goalPos : EuclideanSpace ℝ (Fin 2)) (vMax : ℝ) (u : V) :
    vstarEuclideanHeuristic node goalPos vMax u ≠ ⊤ := by
  rw [vstarEuclideanHeuristic_apply]
  exact WithTop.coe_ne_top

/-- The Euclidean time-to-go heuristic vanishes at any vertex whose position equals `goalPos`. -/
theorem vstarEuclideanHeuristic_eq_zero_of_pos_eq {V : Type*} (node : V → VStarNode)
    (goalPos : EuclideanSpace ℝ (Fin 2)) (vMax : ℝ) {u : V} (hPos : (node u).pos = goalPos) :
    vstarEuclideanHeuristic node goalPos vMax u = 0 := by
  rw [vstarEuclideanHeuristic_apply, hPos, dist_self, zero_div, WithTop.coe_zero]

/-- The Euclidean time-to-go heuristic is nonnegative whenever `0 < vMax`. -/
theorem vstarEuclideanHeuristic_nonneg {V : Type*} (node : V → VStarNode)
    (goalPos : EuclideanSpace ℝ (Fin 2)) {vMax : ℝ} (hv : 0 < vMax) (u : V) :
    (0 : WithTop ℝ) ≤ vstarEuclideanHeuristic node goalPos vMax u := by
  rw [vstarEuclideanHeuristic_apply, ← WithTop.coe_zero, WithTop.coe_le_coe]
  exact div_nonneg dist_nonneg hv.le

/-- Consistency of the Euclidean time-to-go heuristic on any velocity-bounded V* quiver: if every
arc `e : a ⟶ b` satisfies `dist (node a).pos (node b).pos ≤ vMax * c e` and
`(node t).pos = goalPos`, then `vstarEuclideanHeuristic node goalPos vMax` is consistent for
`(c, t)`. -/
theorem vstarEuclideanHeuristic_consistent {V : Type*} [Quiver V] (node : V → VStarNode)
    (c : ∀ {a b : V}, (a ⟶ b) → ℝ) (goalPos : EuclideanSpace ℝ (Fin 2))
    {vMax : ℝ} (hv : 0 < vMax) {t : V} (ht : (node t).pos = goalPos)
    (hVel : ∀ ⦃a b : V⦄ (e : a ⟶ b), dist (node a).pos (node b).pos ≤ vMax * c e) :
    IsConsistentHeuristic c t (vstarEuclideanHeuristic node goalPos vMax) := by
  rw [isConsistentHeuristic_iff]
  refine ⟨vstarEuclideanHeuristic_eq_zero_of_pos_eq node goalPos vMax ht, fun a b e ↦ ?_⟩
  rw [vstarEuclideanHeuristic_apply, vstarEuclideanHeuristic_apply, ← WithTop.coe_add,
    WithTop.coe_le_coe]
  have hTri : dist (node a).pos goalPos ≤ vMax * c e + dist (node b).pos goalPos := by
    linarith [dist_triangle (node a).pos (node b).pos goalPos, hVel e]
  have hDiv : dist (node a).pos goalPos / vMax ≤
      (vMax * c e + dist (node b).pos goalPos) / vMax :=
    div_le_div_of_nonneg_right hTri hv.le
  have hSplit : (vMax * c e + dist (node b).pos goalPos) / vMax =
      c e + dist (node b).pos goalPos / vMax := by
    rw [add_div, mul_div_cancel_left₀ (c e) (ne_of_gt hv)]
  linarith

/-- Along any velocity-bounded path `p : Quiver.Path u t` ending at `goalPos`, the Euclidean
time-to-go heuristic never exceeds the path weight `p.addWeight c`. -/
theorem vstarEuclideanHeuristic_le_path_weight {V : Type*} [Quiver V] (node : V → VStarNode)
    (c : ∀ {a b : V}, (a ⟶ b) → ℝ) (goalPos : EuclideanSpace ℝ (Fin 2))
    {vMax : ℝ} (hv : 0 < vMax)
    (hVel : ∀ ⦃a b : V⦄ (e : a ⟶ b), dist (node a).pos (node b).pos ≤ vMax * c e)
    {u t : V} (p : Path u t) (ht : (node t).pos = goalPos) :
    vstarEuclideanHeuristic node goalPos vMax u ≤ ((p.addWeight c : ℝ) : WithTop ℝ) := by
  have hCons := vstarEuclideanHeuristic_consistent node c goalPos hv ht hVel
  have hle := hCons.addWeight_le p
  rw [hCons.at_target, add_zero] at hle
  exact hle

/-- Admissibility of the Euclidean time-to-go heuristic on a finite velocity-bounded V* quiver with
nonnegative arc costs. -/
theorem vstarEuclideanHeuristic_admissible {V : Type*} [Quiver V]
    [Finite V] [∀ a b : V, Finite (a ⟶ b)] (node : V → VStarNode)
    {c : ∀ {a b : V}, (a ⟶ b) → ℝ} (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e)
    (goalPos : EuclideanSpace ℝ (Fin 2)) {vMax : ℝ} (hv : 0 < vMax)
    {t : V} (ht : (node t).pos = goalPos)
    (hVel : ∀ ⦃a b : V⦄ (e : a ⟶ b), dist (node a).pos (node b).pos ≤ vMax * c e) :
    IsAdmissibleHeuristic c t (vstarEuclideanHeuristic node goalPos vMax) :=
  (vstarEuclideanHeuristic_consistent node c goalPos hv ht hVel).isAdmissible
    (isConservativeWeight_of_nonneg hc)

private lemma dist_le_mul_addWeight {V : Type*} [Quiver V] (node : V → VStarNode)
    (c : ∀ {a b : V}, (a ⟶ b) → ℝ) {vMax : ℝ}
    (hVel : ∀ ⦃a b : V⦄ (e : a ⟶ b), dist (node a).pos (node b).pos ≤ vMax * c e)
    {u w : V} (p : Path u w) :
    dist (node u).pos (node w).pos ≤ vMax * p.addWeight c := by
  induction p with
  | nil => simp
  | cons p' e ih =>
    rw [Path.addWeight_cons, mul_add]
    exact (dist_triangle (node u).pos (node _).pos (node _).pos).trans (add_le_add ih (hVel e))

/-- Threshold admissibility of the Euclidean time-to-go heuristic: for any path
`p : Quiver.Path u w` ending within distance `ε` of `goalPos`,
`dist((node u).pos, goalPos) / vMax - ε / vMax ≤ p.addWeight c`. -/
theorem vstarEuclideanHeuristic_admissible_eps {V : Type*} [Quiver V] (node : V → VStarNode)
    (c : ∀ {a b : V}, (a ⟶ b) → ℝ) (goalPos : EuclideanSpace ℝ (Fin 2))
    {vMax ε : ℝ} (hv : 0 < vMax)
    (hVel : ∀ ⦃a b : V⦄ (e : a ⟶ b), dist (node a).pos (node b).pos ≤ vMax * c e)
    {u w : V} (p : Path u w) (hw : dist (node w).pos goalPos ≤ ε) :
    dist (node u).pos goalPos / vMax - ε / vMax ≤ p.addWeight c := by
  have hTri : dist (node u).pos goalPos ≤ vMax * p.addWeight c + ε :=
    (dist_triangle (node u).pos (node w).pos goalPos).trans
      (add_le_add (dist_le_mul_addWeight node c hVel p) hw)
  have hDiv : dist (node u).pos goalPos / vMax ≤ (vMax * p.addWeight c + ε) / vMax :=
    div_le_div_of_nonneg_right hTri hv.le
  have hSplit : (vMax * p.addWeight c + ε) / vMax = p.addWeight c + ε / vMax := by
    rw [add_div, mul_div_cancel_left₀ (p.addWeight c) (ne_of_gt hv)]
  linarith

private lemma exists_frontier_crossing {V : Type*} [Quiver V] {C : Finset V} {s : V} (hs : s ∈ C) :
    ∀ {u : V} (p : Path s u), u ∉ C →
      ∃ (y v : V) (e : y ⟶ v) (p₁ : Path s y) (p₂ : Path v u),
        y ∈ C ∧ v ∉ C ∧ p = (p₁.cons e).comp p₂
  | _, .nil, hu => False.elim (hu hs)
  | _, .cons (b := w) p' e₀, hu => by
    by_cases hw : w ∈ C
    · exact ⟨w, _, e₀, p', .nil, hw, hu, by simp⟩
    · obtain ⟨y, v, e, p₁, p₂, hy, hv, hp'⟩ := exists_frontier_crossing hs p' hw
      exact ⟨y, v, e, p₁, p₂.cons e₀, hy, hv, by rw [hp', Path.comp_cons]⟩

private lemma min_key_le_addWeight_add_h_of_invariant
    {V : Type*} [Quiver V] [Finite V] [∀ a b : V, Finite (a ⟶ b)]
    {c : ∀ {a b : V}, (a ⟶ b) → ℝ} (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e)
    {s t : V} {h : V → WithTop ℝ} (hh : IsConsistentHeuristic c t h)
    {st : AStarState V ℝ} (hinv : IsAStarInvariant c s h st)
    {z : V} (hz : z ∉ st.closedSet) (hhz : h z ≠ ⊤) {u : V}
    (huMin : ∀ w ∈ st.openSet, st.key h u ≤ st.key h w)
    (p : Path s z) :
    st.key h u ≤ ((p.addWeight c : ℝ) : WithTop ℝ) + h z := by
  have hcCons : IsConservativeWeight c := isConservativeWeight_of_nonneg hc
  have hinv' := hinv
  rw [isAStarInvariant_def] at hinv'
  rcases hinv'.2.2.2.1 with hs_closed | ⟨hs_open, hgs⟩
  · obtain ⟨y, v, e, p₁, p₂, hy_closed, hv_not_closed, hp_eq⟩ :=
      exists_frontier_crossing hs_closed p hz
    have hhv_le : h v ≤ ((p₂.addWeight c : ℝ) : WithTop ℝ) + h z := hh.addWeight_le p₂
    have hhv_ne_top : h v ≠ ⊤ :=
      ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨WithTop.coe_ne_top, hhz⟩) hhv_le
    have hhy_ne_top : h y ≠ ⊤ :=
      ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨WithTop.coe_ne_top, hhv_ne_top⟩) (hh.step_le e)
    have hgy_le : st.g y ≤ ((p₁.addWeight c : ℝ) : WithTop ℝ) :=
      (hinv.g_eq_of_mem_closedSet hy_closed hhy_ne_top).trans_le
        (hcCons.shortestPathDist_le_addWeight p₁)
    have hgv_le : st.g v ≤ (((p₁.cons e).addWeight c : ℝ) : WithTop ℝ) := by
      calc st.g v
          ≤ st.g y + (c e : WithTop ℝ) := hinv'.2.2.2.2 hy_closed hhy_ne_top hv_not_closed e
        _ ≤ ((p₁.addWeight c : ℝ) : WithTop ℝ) + (c e : WithTop ℝ) := add_le_add_left hgy_le _
        _ = (((p₁.cons e).addWeight c : ℝ) : WithTop ℝ) := by
            rw [Path.addWeight_cons, WithTop.coe_add]
    have hv_open : v ∈ st.openSet :=
      (hinv'.2.2.1 v).mpr ⟨hv_not_closed, ne_top_of_le_ne_top WithTop.coe_ne_top hgv_le⟩
    calc st.key h u
        ≤ st.key h v := huMin v hv_open
      _ = st.g v + h v := by rw [AStarState.key_def]
      _ ≤ (((p₁.cons e).addWeight c : ℝ) : WithTop ℝ) +
            (((p₂.addWeight c : ℝ) : WithTop ℝ) + h z) :=
          add_le_add hgv_le hhv_le
      _ = ((((p₁.cons e).addWeight c : ℝ) : WithTop ℝ) +
            ((p₂.addWeight c : ℝ) : WithTop ℝ)) + h z := (add_assoc _ _ _).symm
      _ = ((p.addWeight c : ℝ) : WithTop ℝ) + h z := by
          rw [hp_eq, Path.addWeight_comp, WithTop.coe_add]
  · calc st.key h u
        ≤ st.key h s := huMin s hs_open
      _ = st.g s + h s := by rw [AStarState.key_def]
      _ = h s := by rw [hgs, zero_add]
      _ ≤ ((p.addWeight c : ℝ) : WithTop ℝ) + h z := hh.addWeight_le p

private lemma min_key_le_shortestPathDist_of_invariant
    {V : Type*} [Quiver V] [Finite V] [∀ a b : V, Finite (a ⟶ b)]
    {c : ∀ {a b : V}, (a ⟶ b) → ℝ} (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e)
    {s t : V} {h : V → WithTop ℝ} (hh : IsConsistentHeuristic c t h)
    {st : AStarState V ℝ} (hinv : IsAStarInvariant c s h st)
    (ht : t ∉ st.closedSet) {u : V}
    (huMin : ∀ w ∈ st.openSet, st.key h u ≤ st.key h w) :
    st.key h u ≤ shortestPathDist c s t := by
  have hcCons : IsConservativeWeight c := isConservativeWeight_of_nonneg hc
  rw [hcCons.le_shortestPathDist_iff]
  intro p
  have hht : h t = 0 := hh.at_target
  have hht_ne_top : h t ≠ ⊤ := by rw [hht]; exact WithTop.zero_ne_top
  have hle := min_key_le_addWeight_add_h_of_invariant hc hh hinv ht hht_ne_top huMin p
  rw [hht, add_zero] at hle
  exact hle

private lemma min_key_le_shortestPathDist_add_h_of_invariant
    {V : Type*} [Quiver V] [Finite V] [∀ a b : V, Finite (a ⟶ b)]
    {c : ∀ {a b : V}, (a ⟶ b) → ℝ} (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e)
    {s t : V} {h : V → WithTop ℝ} (hh : IsConsistentHeuristic c t h)
    {st : AStarState V ℝ} (hinv : IsAStarInvariant c s h st)
    {z : V} (hz : z ∉ st.closedSet) (hhz : h z ≠ ⊤) {u : V}
    (huMin : ∀ w ∈ st.openSet, st.key h u ≤ st.key h w) :
    st.key h u ≤ shortestPathDist c s z + h z := by
  by_cases hTop : shortestPathDist c s z = ⊤
  · rw [hTop, WithTop.top_add]
    exact le_top
  · let _ : Fintype V := Fintype.ofFinite V
    have hcCons : IsConservativeWeight c := isConservativeWeight_of_nonneg hc
    obtain ⟨p, -, -, hpWt⟩ :=
      hcCons.exists_lt_card_addWeight_eq_shortestPathDist
        (hcCons.shortestPathDist_ne_top_iff.mp hTop)
    rw [← hpWt]
    exact min_key_le_addWeight_add_h_of_invariant hc hh hinv hz hhz huMin p

/-- Terminal stopping condition of V* (`alg:vstar`): either `openSet` is exhausted (`openSet = ∅`)
or a minimum-key open vertex `u ∈ openSet` lies within distance `ε` of `goalPos`. -/
def IsVStarTerminalState {V : Type*} (node : V → VStarNode)
    (goalPos : EuclideanSpace ℝ (Fin 2)) (ε : ℝ)
    (h : V → WithTop ℝ) (st : AStarState V ℝ) : Prop :=
  st.openSet = ∅ ∨
    ∃ u ∈ st.openSet,
      (∀ w ∈ st.openSet, st.key h u ≤ st.key h w) ∧
      dist (node u).pos goalPos < ε

/-- Definitional expansion of `IsVStarTerminalState`. -/
theorem isVStarTerminalState_def {V : Type*} (node : V → VStarNode)
    (goalPos : EuclideanSpace ℝ (Fin 2)) (ε : ℝ)
    (h : V → WithTop ℝ) (st : AStarState V ℝ) :
    IsVStarTerminalState node goalPos ε h st =
      (st.openSet = ∅ ∨
        ∃ u ∈ st.openSet,
          (∀ w ∈ st.openSet, st.key h u ≤ st.key h w) ∧
          dist (node u).pos goalPos < ε) := by
  rfl

@[simp, grind =]
theorem isVStarTerminalState_iff {V : Type*} (node : V → VStarNode)
    (goalPos : EuclideanSpace ℝ (Fin 2)) (ε : ℝ)
    (h : V → WithTop ℝ) (st : AStarState V ℝ) :
    IsVStarTerminalState node goalPos ε h st ↔
      st.openSet = ∅ ∨
        ∃ u ∈ st.openSet,
          (∀ w ∈ st.openSet, st.key h u ≤ st.key h w) ∧
          dist (node u).pos goalPos < ε := by
  rfl

/-- Optimality of V* upon extracting a goal vertex at any step `k` of `Quiver.astarRun`:
if `u ∈ st.openSet` minimizes `st.key h` on `st.openSet` and `(node u).pos = goalPos`, then
1. `st.g u = shortestPathDist c s u`, and
2. if no goal vertex has been closed yet, then `st.g u ≤ shortestPathDist c s w` for every goal
   vertex `w` with `(node w).pos = goalPos`. -/
theorem vstar_optimal_at_extract_goal
    {V : Type*} [Quiver V] [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    (node : V → VStarNode) {c : ∀ {a b : V}, (a ⟶ b) → ℝ}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e)
    (goalPos : EuclideanSpace ℝ (Fin 2)) {vMax : ℝ} (hv : 0 < vMax)
    (hVel : ∀ ⦃a b : V⦄ (e : a ⟶ b), dist (node a).pos (node b).pos ≤ vMax * c e)
    (s : V) (k : ℕ) {u : V}
    (huOpen : u ∈ (astarRun c s (vstarEuclideanHeuristic node goalPos vMax) k).openSet)
    (huMin : ∀ w ∈ (astarRun c s (vstarEuclideanHeuristic node goalPos vMax) k).openSet,
      (astarRun c s (vstarEuclideanHeuristic node goalPos vMax) k).key
        (vstarEuclideanHeuristic node goalPos vMax) u ≤
      (astarRun c s (vstarEuclideanHeuristic node goalPos vMax) k).key
        (vstarEuclideanHeuristic node goalPos vMax) w)
    (huPos : (node u).pos = goalPos) :
    let h := vstarEuclideanHeuristic node goalPos vMax
    let st := astarRun c s h k
    st.g u = shortestPathDist c s u ∧
      ((∀ w ∈ st.closedSet, (node w).pos ≠ goalPos) →
        ∀ w : V, (node w).pos = goalPos → st.g u ≤ shortestPathDist c s w) := by
  intro h st
  have hConsU : IsConsistentHeuristic c u h :=
    vstarEuclideanHeuristic_consistent node c goalPos hv huPos hVel
  have hinvU : IsAStarInvariant c s h st := isAStarInvariant_astarRun hc hConsU k
  refine ⟨hinvU.g_eq_of_min_key hc hConsU huOpen huMin
    (vstarEuclideanHeuristic_ne_top node goalPos vMax u), ?_⟩
  intro hNoClosed w hwPos
  have hConsW : IsConsistentHeuristic c w h :=
    vstarEuclideanHeuristic_consistent node c goalPos hv hwPos hVel
  have hwNotClosed : w ∉ st.closedSet := fun hwMem ↦ hNoClosed w hwMem hwPos
  have hKey : st.key h u ≤ shortestPathDist c s w :=
    min_key_le_shortestPathDist_of_invariant hc hConsW
      (isAStarInvariant_astarRun hc hConsW k) hwNotClosed huMin
  have hhu : h u = 0 := vstarEuclideanHeuristic_eq_zero_of_pos_eq node goalPos vMax huPos
  simpa [AStarState.key_def, hhu] using hKey

/-- Threshold extraction optimality and near-optimality of V*: if `u ∈ st.openSet` minimizes
`st.key h` on `st.openSet` and satisfies `dist (node u).pos goalPos < ε` in the presence of an
exact-goal vertex `w` with `(node w).pos = goalPos`, then:
1. `st` satisfies the V* terminal stopping condition `IsVStarTerminalState node goalPos ε h st`;
2. `st.g u = shortestPathDist c s u`;
3. if no exact-goal vertex has been closed yet, then `st.g u ≤ shortestPathDist c s w`; and
4. for every unclosed vertex `z` in the `ε`-goal ball `dist (node z).pos goalPos ≤ ε`,
   `st.g u ≤ shortestPathDist c s z + ε / vMax`. -/
theorem vstar_optimal_at_extract_eps_goal
    {V : Type*} [Quiver V] [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    (node : V → VStarNode) {c : ∀ {a b : V}, (a ⟶ b) → ℝ}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e)
    (goalPos : EuclideanSpace ℝ (Fin 2)) {vMax ε : ℝ} (hv : 0 < vMax)
    (hVel : ∀ ⦃a b : V⦄ (e : a ⟶ b), dist (node a).pos (node b).pos ≤ vMax * c e)
    (s : V) (k : ℕ) {u w : V}
    (huOpen : u ∈ (astarRun c s (vstarEuclideanHeuristic node goalPos vMax) k).openSet)
    (huMin : ∀ v ∈ (astarRun c s (vstarEuclideanHeuristic node goalPos vMax) k).openSet,
      (astarRun c s (vstarEuclideanHeuristic node goalPos vMax) k).key
        (vstarEuclideanHeuristic node goalPos vMax) u ≤
      (astarRun c s (vstarEuclideanHeuristic node goalPos vMax) k).key
        (vstarEuclideanHeuristic node goalPos vMax) v)
    (huEps : dist (node u).pos goalPos < ε)
    (hwPos : (node w).pos = goalPos) :
    let h := vstarEuclideanHeuristic node goalPos vMax
    let st := astarRun c s h k
    IsVStarTerminalState node goalPos ε h st ∧
      st.g u = shortestPathDist c s u ∧
      ((∀ z ∈ st.closedSet, (node z).pos ≠ goalPos) → st.g u ≤ shortestPathDist c s w) ∧
      (∀ z : V, z ∉ st.closedSet → dist (node z).pos goalPos ≤ ε →
        st.g u ≤ shortestPathDist c s z + ((ε / vMax : ℝ) : WithTop ℝ)) := by
  intro h st
  have hConsW : IsConsistentHeuristic c w h :=
    vstarEuclideanHeuristic_consistent node c goalPos hv hwPos hVel
  have hinvW : IsAStarInvariant c s h st := isAStarInvariant_astarRun hc hConsW k
  have hguLeKey : st.g u ≤ st.key h u := by
    calc st.g u = st.g u + 0 := (add_zero _).symm
      _ ≤ st.g u + h u := add_le_add_right (vstarEuclideanHeuristic_nonneg node goalPos hv u) _
      _ = st.key h u := by rw [AStarState.key_def]
  refine ⟨Or.inr ⟨u, huOpen, huMin, huEps⟩,
    hinvW.g_eq_of_min_key hc hConsW huOpen huMin
      (vstarEuclideanHeuristic_ne_top node goalPos vMax u), ?_, ?_⟩
  · intro hNoClosed
    have hwNotClosed : w ∉ st.closedSet := fun hwMem ↦ hNoClosed w hwMem hwPos
    exact hguLeKey.trans
      (min_key_le_shortestPathDist_of_invariant hc hConsW hinvW hwNotClosed huMin)
  · intro z hzNotClosed hzEps
    have hKeyLe : st.key h u ≤ shortestPathDist c s z + h z :=
      min_key_le_shortestPathDist_add_h_of_invariant hc hConsW hinvW hzNotClosed
        (vstarEuclideanHeuristic_ne_top node goalPos vMax z) huMin
    have hhzLe : h z ≤ ((ε / vMax : ℝ) : WithTop ℝ) := by
      dsimp only [h]
      rw [vstarEuclideanHeuristic_apply, WithTop.coe_le_coe]
      exact div_le_div_of_nonneg_right hzEps hv.le
    exact (hguLeKey.trans hKeyLe).trans (add_le_add_right hhzLe _)

/-- Optimality of V* at full termination (`k = Fintype.card V`): every goal vertex `t` with
`(node t).pos = goalPos` has exact shortest-path label `st.g t = shortestPathDist c s t`, and lies
in `st.closedSet` if and only if it is reachable from `s`. -/
theorem vstar_optimal_at_termination
    {V : Type*} [Quiver V] [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    (node : V → VStarNode) {c : ∀ {a b : V}, (a ⟶ b) → ℝ}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e)
    (goalPos : EuclideanSpace ℝ (Fin 2)) {vMax : ℝ} (hv : 0 < vMax)
    (hVel : ∀ ⦃a b : V⦄ (e : a ⟶ b), dist (node a).pos (node b).pos ≤ vMax * c e)
    (s : V) :
    let h := vstarEuclideanHeuristic node goalPos vMax
    let st := astarRun c s h (Fintype.card V)
    ∀ t : V, (node t).pos = goalPos →
      st.g t = shortestPathDist c s t ∧
        (t ∈ st.closedSet ↔ shortestPathDist c s t ≠ ⊤) := by
  intro h st t htPos
  have hCons : IsConsistentHeuristic c t h :=
    vstarEuclideanHeuristic_consistent node c goalPos hv htPos hVel
  have hCard := astarRun_card_eq_shortestPathDist (s := s) hc hCons
  exact ⟨hCard.2.1, hCard.2.2.1⟩

/-! ### 3. Finite State Space, Stationary Waiting Bounds, and Termination (`pr_terminate`) -/

private def nodeCoordTuple (n : VStarNode) : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ :=
  ((((n.pos 0, n.pos 1), n.heading), n.speed), n.time)

private lemma nodeCoordTuple_injective : Function.Injective nodeCoordTuple := by
  intro n₁ n₂ hEq
  simp only [nodeCoordTuple, Prod.mk.injEq] at hEq
  rcases hEq with ⟨⟨⟨⟨hx, hy⟩, hθ⟩, hv⟩, ht⟩
  ext i
  · fin_cases i
    · exact hx
    · exact hy
  · exact hθ
  · exact hv
  · exact ht

/-- Finite state-space bound for the discretized V* lattice: any finite set `S` of V* nodes whose
coordinates lie in `X, Y, Θ, V, T` has cardinality at most `|X| * |Y| * |Θ| * |V| * |T|`. -/
theorem vstarLattice_card_le (X Y Θ V T : Finset ℝ) (S : Finset VStarNode)
    (hS : ∀ n ∈ S, n.pos 0 ∈ X ∧ n.pos 1 ∈ Y ∧ n.heading ∈ Θ ∧ n.speed ∈ V ∧ n.time ∈ T) :
    S.card ≤ X.card * Y.card * Θ.card * V.card * T.card := by
  classical
  let grid : Finset ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) := (((X ×ˢ Y) ×ˢ Θ) ×ˢ V) ×ˢ T
  have hMap : Set.MapsTo nodeCoordTuple (S : Set VStarNode) (grid : Set _) := by
    intro n hn
    rcases hS n hn with ⟨hx, hy, hθ, hv, ht⟩
    simp [grid, nodeCoordTuple, hx, hy, hθ, hv, ht]
  have hCard : S.card ≤ grid.card :=
    Finset.card_le_card_of_injOn nodeCoordTuple hMap nodeCoordTuple_injective.injOn
  simpa [grid, Finset.card_product] using hCard

/-- Discrete arrival step indices `{0, 1, …, ⌊TMax / τ⌋}` within planning horizon `TMax`. -/
noncomputable def discreteTimeStepIndices (TMax τ : ℝ) : Finset ℕ :=
  Finset.range (⌊TMax / τ⌋₊ + 1)

/-- Definitional expansion of `discreteTimeStepIndices`. -/
theorem discreteTimeStepIndices_def (TMax τ : ℝ) :
    discreteTimeStepIndices TMax τ = Finset.range (⌊TMax / τ⌋₊ + 1) := by
  rfl

@[simp, grind =]
theorem card_discreteTimeStepIndices (TMax τ : ℝ) :
    (discreteTimeStepIndices TMax τ).card = ⌊TMax / τ⌋₊ + 1 := by
  rw [discreteTimeStepIndices_def, Finset.card_range]

/-- For `0 ≤ TMax` and `0 < τ`, `k ∈ discreteTimeStepIndices TMax τ ↔ k * τ ≤ TMax`. -/
theorem mem_discreteTimeStepIndices_iff {TMax τ : ℝ} (hT : 0 ≤ TMax) (hτ : 0 < τ) (k : ℕ) :
    k ∈ discreteTimeStepIndices TMax τ ↔ (k : ℝ) * τ ≤ TMax := by
  rw [discreteTimeStepIndices_def, Finset.mem_range, Nat.lt_succ_iff,
    Nat.le_floor_iff (div_nonneg hT hτ.le), le_div_iff₀ hτ]

/-- Under the uniform lower bound `0 < ε ≤ τ`,
`(discreteTimeStepIndices TMax τ).card ≤ ⌊TMax / ε⌋ + 1`. -/
theorem card_discreteTimeStepIndices_le_of_ge {TMax τ ε : ℝ} (hε : 0 < ε) (hStep : ε ≤ τ) :
    (discreteTimeStepIndices TMax τ).card ≤ ⌊TMax / ε⌋₊ + 1 := by
  rw [card_discreteTimeStepIndices]
  by_cases hT : 0 ≤ TMax
  · gcongr
  · push Not at hT
    have h1 : TMax / τ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hT.le (lt_of_lt_of_le hε hStep).le
    have h2 : TMax / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg hT.le hε.le
    simp [Nat.floor_of_nonpos h1, Nat.floor_of_nonpos h2]

/-- Bounded stationary waiting states: any finite set `S_stat` of stationary V* nodes with
coordinates in `X, Y, Θ` and arrival times `k * τ ≤ TMax` has cardinality at most
`|X| * |Y| * |Θ| * (⌊TMax / τ⌋ + 1)`. -/
theorem vstarStationaryStates_card_le (X Y Θ : Finset ℝ) {TMax τ : ℝ}
    (hT : 0 ≤ TMax) (hτ : 0 < τ) (S_stat : Finset VStarNode)
    (hStat : ∀ n ∈ S_stat,
      n.pos 0 ∈ X ∧ n.pos 1 ∈ Y ∧ n.heading ∈ Θ ∧ n.IsStationary ∧
      ∃ k : ℕ, (k : ℝ) * τ ≤ TMax ∧ n.time = (k : ℝ) * τ) :
    S_stat.card ≤ X.card * Y.card * Θ.card * (⌊TMax / τ⌋₊ + 1) := by
  classical
  let TSet : Finset ℝ := (discreteTimeStepIndices TMax τ).image (fun k : ℕ ↦ (k : ℝ) * τ)
  have hSub : ∀ n ∈ S_stat,
      n.pos 0 ∈ X ∧ n.pos 1 ∈ Y ∧ n.heading ∈ Θ ∧ n.speed ∈ ({0} : Finset ℝ) ∧ n.time ∈ TSet := by
    intro n hn
    rcases hStat n hn with ⟨hx, hy, hθ, hSpeed, ⟨k, hkLe, hkTime⟩⟩
    refine ⟨hx, hy, hθ, Finset.mem_singleton.mpr ((VStarNode.isStationary_iff n).mp hSpeed), ?_⟩
    exact Finset.mem_image.mpr
      ⟨k, (mem_discreteTimeStepIndices_iff hT hτ k).mpr hkLe, hkTime.symm⟩
  calc S_stat.card
      ≤ X.card * Y.card * Θ.card * ({0} : Finset ℝ).card * TSet.card :=
        vstarLattice_card_le X Y Θ {0} TSet S_stat hSub
    _ = X.card * Y.card * Θ.card * TSet.card := by simp
    _ ≤ X.card * Y.card * Θ.card * (discreteTimeStepIndices TMax τ).card :=
        Nat.mul_le_mul_left _ Finset.card_image_le
    _ = X.card * Y.card * Θ.card * (⌊TMax / τ⌋₊ + 1) := by rw [card_discreteTimeStepIndices]

/-- Uniformly bounded stationary waiting states under `0 < ε ≤ τ`: cardinality is bounded by
`|X| * |Y| * |Θ| * (⌊TMax / ε⌋ + 1)`. -/
theorem vstarStationaryStates_card_le_of_ge (X Y Θ : Finset ℝ) {TMax τ ε : ℝ}
    (hT : 0 ≤ TMax) (hε : 0 < ε) (hStep : ε ≤ τ) (S_stat : Finset VStarNode)
    (hStat : ∀ n ∈ S_stat,
      n.pos 0 ∈ X ∧ n.pos 1 ∈ Y ∧ n.heading ∈ Θ ∧ n.IsStationary ∧
      ∃ k : ℕ, (k : ℝ) * τ ≤ TMax ∧ n.time = (k : ℝ) * τ) :
    S_stat.card ≤ X.card * Y.card * Θ.card * (⌊TMax / ε⌋₊ + 1) := by
  have h1 := vstarStationaryStates_card_le X Y Θ hT (lt_of_lt_of_le hε hStep) S_stat hStat
  have h2 : ⌊TMax / τ⌋₊ + 1 ≤ ⌊TMax / ε⌋₊ + 1 := by
    simpa [card_discreteTimeStepIndices] using
      card_discreteTimeStepIndices_le_of_ge (TMax := TMax) hε hStep
  exact h1.trans (Nat.mul_le_mul_left _ h2)

/-- Monotonic cost property at initialization: under nonnegative costs and a consistent heuristic
`h` for `t`, `(astarRun c s h 0).key h s = h s ≤ shortestPathDist c s t`. -/
theorem vstar_start_key_le_shortestPathDist
    {V : Type*} [Quiver V] [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    {c : ∀ {a b : V}, (a ⟶ b) → ℝ} (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e)
    {s t : V} {h : V → WithTop ℝ} (hh : IsConsistentHeuristic c t h) :
    (astarRun c s h 0).key h s = h s ∧
      (astarRun c s h 0).key h s ≤ shortestPathDist c s t := by
  have hEq : (astarRun c s h 0).key h s = h s := by
    simp [astarRun_zero, AStarState.init_def]
  have hAdm := hh.isAdmissible (isConservativeWeight_of_nonneg hc)
  exact ⟨hEq, hEq ▸ hAdm.le_dist s⟩

/-- Monotonic cost property before closing `t`: at any step `k` of `Quiver.astarRun`, if
`t ∉ (astarRun c s h k).closedSet` and `u` minimizes `key h` on `openSet`, then
`(astarRun c s h k).key h u ≤ shortestPathDist c s t`. -/
theorem vstar_min_key_le_shortestPathDist_of_notMem_closedSet
    {V : Type*} [Quiver V] [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    {c : ∀ {a b : V}, (a ⟶ b) → ℝ} (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e)
    {s t : V} {h : V → WithTop ℝ} (hh : IsConsistentHeuristic c t h) (k : ℕ)
    (ht : t ∉ (astarRun c s h k).closedSet) {u : V}
    (huMin : ∀ w ∈ (astarRun c s h k).openSet,
      (astarRun c s h k).key h u ≤ (astarRun c s h k).key h w) :
    (astarRun c s h k).key h u ≤ shortestPathDist c s t :=
  min_key_le_shortestPathDist_of_invariant hc hh (isAStarInvariant_astarRun hc hh k) ht huMin

/-- Monotonic expansion bound: V* never expands a vertex `u` with key strictly greater than the
optimal goal distance `shortestPathDist c s t` while `t` remains unclosed. -/
theorem vstar_never_expands_key_gt_shortestPathDist
    {V : Type*} [Quiver V] [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    {c : ∀ {a b : V}, (a ⟶ b) → ℝ} (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e)
    {s t : V} {h : V → WithTop ℝ} (hh : IsConsistentHeuristic c t h) (k : ℕ)
    (ht : t ∉ (astarRun c s h k).closedSet) {u : V}
    (huMin : ∀ w ∈ (astarRun c s h k).openSet,
      (astarRun c s h k).key h u ≤ (astarRun c s h k).key h w) :
    ¬ (shortestPathDist c s t < (astarRun c s h k).key h u) :=
  not_lt_of_ge (vstar_min_key_le_shortestPathDist_of_notMem_closedSet hc hh k ht huMin)

/-- No infinite cycles: whenever `st.openSet` is nonempty, a single `astarStep` strictly decreases
the cardinality of the unexpanded vertex set `Finset.univ \ st.closedSet`. -/
theorem vstar_card_unexpanded_astarStep_lt
    {V : Type*} [Quiver V] [Fintype V] [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)]
    (c : ∀ {a b : V}, (a ⟶ b) → ℝ) (h : V → WithTop ℝ) {st : AStarState V ℝ}
    (hne : st.openSet.Nonempty) :
    (Finset.univ \ (astarStep c h st).closedSet).card < (Finset.univ \ st.closedSet).card := by
  obtain ⟨u, huOpen⟩ := hne
  have huNotClosed : u ∉ st.closedSet := Finset.disjoint_left.mp st.disjoint huOpen
  have hClosedLt : st.closedSet.card < Fintype.card V := by
    have hle := Finset.card_le_card (Finset.subset_univ (insert u st.closedSet))
    rw [Finset.card_insert_of_notMem huNotClosed, Finset.card_univ] at hle
    omega
  have hStepCard := card_astarStep_closedSet_of_nonempty c h ⟨u, huOpen⟩
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
    Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
    Finset.card_univ, hStepCard]
  omega

/-- Finite termination of V* on a discretized space-time-velocity lattice `S ⊆ X × Y × Θ × V × T`
with uniform positive edge lower bound `ε ≤ c e` and consistent heuristic `h`: for every step count
`n ≥ |X| * |Y| * |Θ| * |V| * |T|`, `astarRun c s h n` has empty `openSet`, exact label
`g t = shortestPathDist c s t`, and settles `t` if and only if `t` is reachable from `s`. -/
theorem vstar_terminates_within_lattice_card
    (X Y Θ V T : Finset ℝ) (S : Finset VStarNode)
    (hS : ∀ n ∈ S, n.pos 0 ∈ X ∧ n.pos 1 ∈ Y ∧ n.heading ∈ Θ ∧ n.speed ∈ V ∧ n.time ∈ T)
    [Quiver {n // n ∈ S}] [∀ a b : {n // n ∈ S}, Fintype (a ⟶ b)]
    {c : ∀ {a b : {n // n ∈ S}}, (a ⟶ b) → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hc : ∀ ⦃a b : {n // n ∈ S}⦄ (e : a ⟶ b), ε ≤ c e)
    {s t : {n // n ∈ S}} {h : {n // n ∈ S} → WithTop ℝ}
    (hh : IsConsistentHeuristic c t h) {n : ℕ}
    (hn : X.card * Y.card * Θ.card * V.card * T.card ≤ n) :
    let st := astarRun c s h n
    st.openSet = ∅ ∧
      st.g t = shortestPathDist c s t ∧
      (t ∈ st.closedSet ↔ shortestPathDist c s t ≠ ⊤) := by
  intro st
  have hc0 : ∀ ⦃a b : {n // n ∈ S}⦄ (e : a ⟶ b), 0 ≤ c e := fun _ _ e ↦ hε.le.trans (hc e)
  have hCardLe : Fintype.card {n // n ∈ S} ≤ n := by
    rw [Fintype.card_coe]
    exact (vstarLattice_card_le X Y Θ V T S hS).trans hn
  have hemp : st.openSet = ∅ := astarRun_openSet_eq_empty_of_card_le c s h hCardLe
  have hinv : IsAStarInvariant c s h st := isAStarInvariant_astarRun hc0 hh n
  obtain ⟨hgt, hunreach⟩ := hinv.g_target_eq_of_openSet_eq_empty hc0 hh hemp
  refine ⟨hemp, hgt, ⟨fun htMem htop ↦ ?_, fun hneTop ↦ ?_⟩⟩
  · exact hinv.g_ne_top_of_mem_closedSet htMem (hgt.trans htop)
  · by_contra htNot
    exact hneTop (hunreach htNot)

/-- Horizon-explicit finite termination of V*: when all lattice states lie in `X × Y × Θ × V` with
discrete arrival times `k * τ ≤ TMax` under uniform step bound `0 < ε ≤ τ` and edge lower bound
`ε ≤ c e`, running `Quiver.astarRun` for at least `|X| * |Y| * |Θ| * |V| * (⌊TMax / ε⌋ + 1)`
steps exhausts `openSet`, settles `g t = shortestPathDist c s t`, and closes `t` if and only if
`t` is reachable from `s`. -/
theorem vstar_terminates_within_horizon_card
    (X Y Θ V : Finset ℝ) {TMax τ ε : ℝ}
    (hT : 0 ≤ TMax) (hε : 0 < ε) (hStep : ε ≤ τ) (S : Finset VStarNode)
    (hS : ∀ n ∈ S,
      n.pos 0 ∈ X ∧ n.pos 1 ∈ Y ∧ n.heading ∈ Θ ∧ n.speed ∈ V ∧
      ∃ k : ℕ, (k : ℝ) * τ ≤ TMax ∧ n.time = (k : ℝ) * τ)
    [Quiver {n // n ∈ S}] [∀ a b : {n // n ∈ S}, Fintype (a ⟶ b)]
    {c : ∀ {a b : {n // n ∈ S}}, (a ⟶ b) → ℝ}
    (hc : ∀ ⦃a b : {n // n ∈ S}⦄ (e : a ⟶ b), ε ≤ c e)
    {s t : {n // n ∈ S}} {h : {n // n ∈ S} → WithTop ℝ}
    (hh : IsConsistentHeuristic c t h) {n : ℕ}
    (hn : X.card * Y.card * Θ.card * V.card * (⌊TMax / ε⌋₊ + 1) ≤ n) :
    let st := astarRun c s h n
    st.openSet = ∅ ∧
      st.g t = shortestPathDist c s t ∧
      (t ∈ st.closedSet ↔ shortestPathDist c s t ≠ ⊤) := by
  classical
  let TSet : Finset ℝ := (discreteTimeStepIndices TMax τ).image (fun k : ℕ ↦ (k : ℝ) * τ)
  have hτ : 0 < τ := lt_of_lt_of_le hε hStep
  have hST : ∀ m ∈ S,
      m.pos 0 ∈ X ∧ m.pos 1 ∈ Y ∧ m.heading ∈ Θ ∧ m.speed ∈ V ∧ m.time ∈ TSet := by
    intro m hm
    rcases hS m hm with ⟨hx, hy, hθ, hv, ⟨k, hkLe, hkTime⟩⟩
    exact ⟨hx, hy, hθ, hv, Finset.mem_image.mpr
      ⟨k, (mem_discreteTimeStepIndices_iff hT hτ k).mpr hkLe, hkTime.symm⟩⟩
  have hTCard : TSet.card ≤ ⌊TMax / ε⌋₊ + 1 :=
    Finset.card_image_le.trans (card_discreteTimeStepIndices_le_of_ge hε hStep)
  have hn' : X.card * Y.card * Θ.card * V.card * TSet.card ≤ n :=
    (Nat.mul_le_mul_left _ hTCard).trans hn
  exact vstar_terminates_within_lattice_card X Y Θ V TSet S hST hε hc hh hn'

/-- Existence of a terminal stopping step within the discretized lattice bound
`|X| * |Y| * |Θ| * |V| * |T|` for `Quiver.astarRun`. -/
theorem vstar_exists_stop_step_le_lattice_card
    (X Y Θ V T : Finset ℝ) (S : Finset VStarNode)
    (hS : ∀ n ∈ S, n.pos 0 ∈ X ∧ n.pos 1 ∈ Y ∧ n.heading ∈ Θ ∧ n.speed ∈ V ∧ n.time ∈ T)
    [Quiver {n // n ∈ S}] [∀ a b : {n // n ∈ S}, Fintype (a ⟶ b)]
    (c : ∀ {a b : {n // n ∈ S}}, (a ⟶ b) → ℝ) (s : {n // n ∈ S})
    (goalPos : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) (h : {n // n ∈ S} → WithTop ℝ) :
    ∃ k ≤ X.card * Y.card * Θ.card * V.card * T.card,
      IsVStarTerminalState Subtype.val goalPos ε h (astarRun c s h k) := by
  refine ⟨S.card, vstarLattice_card_le X Y Θ V T S hS, Or.inl ?_⟩
  apply astarRun_openSet_eq_empty_of_card_le c s h
  rw [Fintype.card_coe]

/-- Existence of a unique earliest terminal stopping step `k ≤ |X| * |Y| * |Θ| * |V| * |T|` at
which `IsVStarTerminalState` holds and no strictly earlier step `j < k` is terminal. -/
theorem vstar_exists_first_stop_step_le_lattice_card
    (X Y Θ V T : Finset ℝ) (S : Finset VStarNode)
    (hS : ∀ n ∈ S, n.pos 0 ∈ X ∧ n.pos 1 ∈ Y ∧ n.heading ∈ Θ ∧ n.speed ∈ V ∧ n.time ∈ T)
    [Quiver {n // n ∈ S}] [∀ a b : {n // n ∈ S}, Fintype (a ⟶ b)]
    (c : ∀ {a b : {n // n ∈ S}}, (a ⟶ b) → ℝ) (s : {n // n ∈ S})
    (goalPos : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) (h : {n // n ∈ S} → WithTop ℝ) :
    ∃ k ≤ X.card * Y.card * Θ.card * V.card * T.card,
      IsVStarTerminalState Subtype.val goalPos ε h (astarRun c s h k) ∧
      ∀ j < k, ¬ IsVStarTerminalState Subtype.val goalPos ε h (astarRun c s h j) := by
  classical
  obtain ⟨k₀, hk₀Le, hk₀Term⟩ :=
    vstar_exists_stop_step_le_lattice_card X Y Θ V T S hS c s goalPos ε h
  have hEx : ∃ m : ℕ, IsVStarTerminalState Subtype.val goalPos ε h (astarRun c s h m) :=
    ⟨k₀, hk₀Term⟩
  refine ⟨Nat.find hEx, (Nat.find_min' hEx hk₀Term).trans hk₀Le,
    Nat.find_spec hEx, fun j hj ↦ Nat.find_min hEx hj⟩

/-! ### 4. Intended-Domain Joint Non-Vacuity Witness (Waiting + Hexagonal Motion) -/

/-- Concrete four-node V* space-time-velocity assignment on `Fin 4`:
`0 ↦ (0, 0, 0, 0, 0)`, `1 ↦ waitStep (node 0) 1 = (0, 0, 0, 0, 1)`,
`2 ↦ (1, 0, 0, 1, 2)`, `3 ↦ (2, 0, 0, 1, 3)`. -/
noncomputable def vstarFin4Node : Fin 4 → VStarNode
  | ⟨0, _⟩ => ⟨planarVec 0 0, 0, 0, 0⟩
  | ⟨1, _⟩ => (⟨planarVec 0 0, 0, 0, 0⟩ : VStarNode).waitStep 1
  | ⟨2, _⟩ => ⟨planarVec 1 0, 0, 1, 2⟩
  | ⟨3, _⟩ => ⟨planarVec 2 0, 0, 1, 3⟩

@[simp, grind =]
theorem vstarFin4Node_zero : vstarFin4Node 0 = ⟨planarVec 0 0, 0, 0, 0⟩ := by
  rfl

@[simp, grind =]
theorem vstarFin4Node_one :
    vstarFin4Node 1 = (⟨planarVec 0 0, 0, 0, 0⟩ : VStarNode).waitStep 1 := by
  rfl

@[simp, grind =]
theorem vstarFin4Node_two : vstarFin4Node 2 = ⟨planarVec 1 0, 0, 1, 2⟩ := by
  rfl

@[simp, grind =]
theorem vstarFin4Node_three : vstarFin4Node 3 = ⟨planarVec 2 0, 0, 1, 3⟩ := by
  rfl

/-- Four-node V* transition quiver on `Fin 4` containing stationary wait `0 ⟶ 1`, hexagonal motion
edges `1 ⟶ 2` and `2 ⟶ 3`, and a suboptimal direct detour `0 ⟶ 2`. -/
@[expose, instance_reducible]
def vstarFin4Quiver : Quiver (Fin 4) where
  Hom u v :=
    PLift ((u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 3) ∨
      (u.1 = 0 ∧ v.1 = 2))

/-- Definitional expansion of `vstarFin4Quiver`. -/
theorem vstarFin4Quiver_def :
    vstarFin4Quiver =
      ⟨fun u v : Fin 4 ↦
        PLift ((u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 3) ∨
          (u.1 = 0 ∧ v.1 = 2))⟩ := by
  rfl

section Fin4Witness

attribute [local instance] vstarFin4Quiver

/-- Finite arrow instance on `vstarFin4Quiver`. -/
local instance instFintypeVStarFin4Hom (u v : Fin 4) :
    @Fintype (@Quiver.Hom (Fin 4) vstarFin4Quiver u v) :=
  if h : (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 3) ∨
      (u.1 = 0 ∧ v.1 = 2) then
    { elems := {⟨h⟩}
      complete := fun _ ↦ Finset.mem_singleton.mpr rfl }
  else
    { elems := ∅
      complete := fun e ↦ False.elim (h e.down) }

/-- Transition costs on `vstarFin4Quiver`: cost `1` on `0 ⟶ 1 ⟶ 2 ⟶ 3` and cost `5` on the
suboptimal detour `0 ⟶ 2`. -/
def vstarFin4Cost {u v : Fin 4} (_ : u ⟶ v) : ℝ :=
  if u.1 = 0 ∧ v.1 = 2 then 5 else 1

@[simp, grind =]
theorem vstarFin4Cost_apply {u v : Fin 4} (e : u ⟶ v) :
    vstarFin4Cost e = if u.1 = 0 ∧ v.1 = 2 then 5 else 1 := by
  rfl

/-- Joint intended-domain non-vacuity witness on `vstarFin4Quiver`: combining a stationary waiting
transition `0 ⟶ 1` (`node 1 = (node 0).waitStep 1 ≠ node 0`), hexagonal motion steps `1 ⟶ 2 ⟶ 3`,
and a suboptimal detour `0 ⟶ 2` of cost `5` with `vMax = 1` and `goalPos = (2, 0)`, the Euclidean
heuristic is consistent and admissible, `shortestPathDist = 3`, and `Quiver.astarRun` terminates
within `4` steps with empty `openSet` and optimal goal cost `g 3 = 3`. -/
theorem vstar_waiting_and_motion_verification :
    let h := vstarEuclideanHeuristic vstarFin4Node (planarVec 2 0) 1
    IsConsistentHeuristic vstarFin4Cost (3 : Fin 4) h ∧
      IsAdmissibleHeuristic vstarFin4Cost (3 : Fin 4) h ∧
      shortestPathDist vstarFin4Cost (0 : Fin 4) (3 : Fin 4) = ((3 : ℝ) : WithTop ℝ) ∧
      (astarRun vstarFin4Cost (0 : Fin 4) h 4).openSet = ∅ ∧
      (astarRun vstarFin4Cost (0 : Fin 4) h 4).g (3 : Fin 4) = ((3 : ℝ) : WithTop ℝ) ∧
      vstarFin4Node (1 : Fin 4) = (vstarFin4Node (0 : Fin 4)).waitStep 1 ∧
      vstarFin4Node (1 : Fin 4) ≠ vstarFin4Node (0 : Fin 4) := by
  intro h
  have hcNonneg : ∀ ⦃u v : Fin 4⦄ (e : u ⟶ v), 0 ≤ vstarFin4Cost e := by
    intro u v e
    rw [vstarFin4Cost_apply]
    split_ifs <;> norm_num
  have hVel : ∀ ⦃u v : Fin 4⦄ (e : u ⟶ v),
      dist (vstarFin4Node u).pos (vstarFin4Node v).pos ≤ 1 * vstarFin4Cost e := by
    intro u v e
    rcases e.down with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hu0 : u = 0 := Fin.ext hu
      have hv1 : v = 1 := Fin.ext hv
      subst hu0; subst hv1
      simp [vstarFin4Cost_apply]
    · have hu1 : u = 1 := Fin.ext hu
      have hv2 : v = 2 := Fin.ext hv
      subst hu1; subst hv2
      simp [vstarFin4Cost_apply]
    · have hu2 : u = 2 := Fin.ext hu
      have hv3 : v = 3 := Fin.ext hv
      subst hu2; subst hv3
      simp [vstarFin4Cost_apply]
      norm_num
    · have hu0 : u = 0 := Fin.ext hu
      have hv2 : v = 2 := Fin.ext hv
      subst hu0; subst hv2
      simp [vstarFin4Cost_apply]
  have hGoalPos : (vstarFin4Node (3 : Fin 4)).pos = planarVec 2 0 := by rfl
  have hCons : IsConsistentHeuristic vstarFin4Cost (3 : Fin 4) h :=
    vstarEuclideanHeuristic_consistent vstarFin4Node vstarFin4Cost (planarVec 2 0)
      (by norm_num) hGoalPos hVel
  have hAdm : IsAdmissibleHeuristic vstarFin4Cost (3 : Fin 4) h :=
    vstarEuclideanHeuristic_admissible vstarFin4Node hcNonneg (planarVec 2 0)
      (by norm_num) hGoalPos hVel
  have hcCons : IsConservativeWeight vstarFin4Cost := isConservativeWeight_of_nonneg hcNonneg
  have hDist : shortestPathDist vstarFin4Cost (0 : Fin 4) (3 : Fin 4) = ((3 : ℝ) : WithTop ℝ) := by
    apply le_antisymm
    · let e01 : (0 : Fin 4) ⟶ (1 : Fin 4) := ⟨Or.inl ⟨rfl, rfl⟩⟩
      let e12 : (1 : Fin 4) ⟶ (2 : Fin 4) := ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      let e23 : (2 : Fin 4) ⟶ (3 : Fin 4) := ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      let p : Quiver.Path (0 : Fin 4) (3 : Fin 4) :=
        ((Quiver.Path.nil.cons e01).cons e12).cons e23
      have hpWt : p.addWeight vstarFin4Cost = 3 := by
        simp [p, e01, e12, e23, vstarFin4Cost_apply]
        norm_num
      simpa [hpWt] using hcCons.shortestPathDist_le_addWeight p
    · let π : Fin 4 → ℝ := fun u ↦ (u.1 : ℝ)
      have hπ : IsFeasiblePotential vstarFin4Cost π := by
        rw [isFeasiblePotential_iff]
        intro u v e
        rcases e.down with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
          simp [π, vstarFin4Cost_apply, hu, hv] <;> norm_num
      rw [hcCons.le_shortestPathDist_iff]
      intro p
      have hSub : π (3 : Fin 4) - π (0 : Fin 4) ≤ p.addWeight vstarFin4Cost :=
        hπ.sub_le_addWeight p
      have h3 : (3 : ℝ) ≤ p.addWeight vstarFin4Cost := by
        simpa [π] using hSub
      exact WithTop.coe_le_coe.mpr h3
  have hEmpty : (astarRun vstarFin4Cost (0 : Fin 4) h 4).openSet = ∅ :=
    astarRun_openSet_eq_empty_of_card_le vstarFin4Cost (0 : Fin 4) h (by simp)
  have hTerm :=
    vstar_optimal_at_termination vstarFin4Node hcNonneg (planarVec 2 0)
      (by norm_num) hVel (0 : Fin 4) (3 : Fin 4) hGoalPos
  have hG3 : (astarRun vstarFin4Cost (0 : Fin 4) h 4).g (3 : Fin 4) = ((3 : ℝ) : WithTop ℝ) := by
    have h4 : Fintype.card (Fin 4) = 4 := by simp
    simpa [h4, hDist] using hTerm.1
  have hWaitNe : vstarFin4Node (1 : Fin 4) ≠ vstarFin4Node (0 : Fin 4) := by
    intro hEq
    have hTime := congrArg VStarNode.time hEq
    simp at hTime
  exact ⟨hCons, hAdm, hDist, hEmpty, hG3, rfl, hWaitNe⟩

end Fin4Witness

end Papers.arxiv_2508_06404

end
