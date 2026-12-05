module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Hemmati, Yonas Ayalew, Ahmad
   Mohammadi, Reza Ahmari, Parham Kebria, Abdollah Homaifar, Mehrdad Saif, "Conflict-Free Flight
   Scheduling Using Strategic Demand Capacity Balancing for Urban Air Mobility Operations",
   arXiv:2511.11854 (v1), https://arxiv.org/abs/2511.11854v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Pairwise Conflict Avoidance by Departure Delay

This module formalizes the pairwise conflict avoidance (PCA) kinematics, closest-approach calculus,
minimum-separation quadratic structure, intended-domain sign-erratum counterexample, and exact
two-dimensional delay-root interval geometry for constant-velocity flight trajectories in Lean with
standard axioms.

Two flights $A$ and $B$ in a real inner-product space $E$ follow constant-velocity affine paths
$\vec{P}_A(t) = \vec{P}_A^\circ + t \vec{V}_A$ and $\vec{P}_B(t) = \vec{P}_B^\circ + t \vec{V}_B$.
When flight $A$ departs $t_d$ units before flight $B$, their relative separation at time $t$ after
$B$'s departure is $\vec{R}(t) = \vec{P}_A(t + t_d) - \vec{P}_B(t) = t \vec{U} + \vec{P}$, where
$\vec{U} = \vec{V}_A - \vec{V}_B$ and $\vec{P} = \vec{P}_A^\circ + t_d \vec{V}_A - \vec{P}_B^\circ$.
For $\vec{V}_A \neq \vec{V}_B$, $\|\vec{R}(t)\|^2$ achieves its unique global minimum at
$t_{\min} = -\langle \vec{U}, \vec{P} \rangle / \|\vec{U}\|^2$ with value
$\|\vec{P}\|^2 - \langle \vec{U}, \vec{P} \rangle^2 / \|\vec{U}\|^2$. In `EuclideanSpace ℝ (Fin 2)`,
the two-dimensional Lagrange identity yields closed-form roots `pcaRootLower` and `pcaRootUpper`,
an open conflict interval `pcaConflictInterval`, tangential buffer passage at both roots, and exact
reflection of roots under reversal of departure order.

## Main declarations

* `Papers.arxiv_2511_11854.Airspace2D`, `Papers.arxiv_2511_11854.vec2`: canonical 2D Euclidean
  airspace `EuclideanSpace ℝ (Fin 2)` and coordinate constructor with inner-product and norm API.
* `Papers.arxiv_2511_11854.Flight`, `Papers.arxiv_2511_11854.Flight2D`,
  `Papers.arxiv_2511_11854.Flight.position`, `Papers.arxiv_2511_11854.Flight.delayedStartPos`:
  constant-velocity flight carrier and affine trajectory evaluation.
* `Papers.arxiv_2511_11854.relVelocity`, `Papers.arxiv_2511_11854.relStartPos`,
  `Papers.arxiv_2511_11854.relPosition`, `Papers.arxiv_2511_11854.IsPairwiseConflictFree`,
  `Papers.arxiv_2511_11854.IsForwardConflictFree`,
  `Papers.arxiv_2511_11854.norm_relPosition_sq`: pairwise relative kinematics and buffer
  separation predicates.
* `Papers.arxiv_2511_11854.closestApproachTime`,
  `Papers.arxiv_2511_11854.deriv_norm_relPosition_sq_eq_zero_iff`,
  `Papers.arxiv_2511_11854.inner_relVelocity_relPosition_closestApproachTime`,
  `Papers.arxiv_2511_11854.csInf_range_norm_relPosition_sq`: critical-time derivative root,
  orthogonality at closest approach, and global infimum of squared separation.
* `Papers.arxiv_2511_11854.minSeparationSq`, `Papers.arxiv_2511_11854.pcaQuadA`,
  `Papers.arxiv_2511_11854.pcaQuadB`, `Papers.arxiv_2511_11854.pcaQuadC`,
  `Papers.arxiv_2511_11854.pcaQuadA_nonneg`,
  `Papers.arxiv_2511_11854.isPairwiseConflictFree_iff_minSeparationSq`,
  `Papers.arxiv_2511_11854.isForwardConflictFree_iff_minSeparationSq_or_relStartPos`: repaired
  minimum squared separation formula, complete forward-time characterization, and quadratic
  polynomial structure in $t_d$.
* `Papers.arxiv_2511_11854.errataFlightA`, `Papers.arxiv_2511_11854.errataFlightB`,
  `Papers.arxiv_2511_11854.errataBufferH`, `Papers.arxiv_2511_11854.printedEq006LHS`,
  `Papers.arxiv_2511_11854.printedEq007_no_solution_errataFlights`: intended-domain 2D flight pair
  demonstrating the sign discrepancy in the printed minimum-separation equation.
* `Papers.arxiv_2511_11854.cross2D`, `Papers.arxiv_2511_11854.pcaCenterDelay`,
  `Papers.arxiv_2511_11854.pcaHalfWidth`, `Papers.arxiv_2511_11854.pcaRootLower`,
  `Papers.arxiv_2511_11854.pcaRootUpper`, `Papers.arxiv_2511_11854.pcaConflictInterval`,
  `Papers.arxiv_2511_11854.pcaQuad_discriminant_eq`,
  `Papers.arxiv_2511_11854.pcaRootLower_eq_quadratic_formula`,
  `Papers.arxiv_2511_11854.pcaRootUpper_eq_quadratic_formula`,
  `Papers.arxiv_2511_11854.isPairwiseConflictFree_iff_of_cross2D_eq_zero`,
  `Papers.arxiv_2511_11854.tangential_passage_at_pcaRoots`,
  `Papers.arxiv_2511_11854.relPosition_pcaCenterDelay_closestApproachTime_eq_zero`,
  `Papers.arxiv_2511_11854.relPosition_closestApproachTime_pcaRootUpper_eq_neg_pcaRootLower`,
  `Papers.arxiv_2511_11854.delayedStartPos_pcaRootUpper_sub_pcaRootLower`,
  `Papers.arxiv_2511_11854.isPairwiseConflictFree_swap_iff_neg`: exact 2D quadratic root
  formulas, collinear-velocity degeneracy, open conflict delay interval, tangential and antipodal
  buffer passage, positive-root benchmark, and departure-order reversal symmetry.

## Source correspondence

All declarations correspond to `arXiv:2511.11854v1` (`root.tex`):
* Section III.A, Figure 1, Equation (1) (`\label{eqn:eq001}`, lines 146–163):
  `Flight`, `Flight.position`, `Flight.delayedStartPos`, `IsPairwiseConflictFree`,
  `IsForwardConflictFree`.
* Section III.A, Equations (2)–(4) (`\label{eqn:eq002}`–`\label{eqn:eq004}`, lines 165–194):
  `relVelocity`, `relStartPos`, `relPosition`, `relPosition_eq_vel_sub_add_delayedStartPos`,
  `relPosition_eq_relVelocity_smul_add_relStartPos`, `norm_relPosition_sq_eq_inner`,
  `norm_relPosition_sq`.
* Section III.A, Equation (5) (`\label{eqn:eq005}`, lines 201–215): `closestApproachTime`,
  `hasDerivAt_norm_relPosition_sq`, `deriv_norm_relPosition_sq`,
  `deriv_norm_relPosition_sq_eq_zero_iff`, `norm_relPosition_sq_eq_closestApproach_add`,
  `isMinOn_norm_relPosition_sq`, `csInf_range_norm_relPosition_sq`,
  `isForwardConflictFree_iff_of_closestApproachTime_nonpos`,
  `isForwardConflictFree_iff_minSeparationSq_or_relStartPos`.
* Section III.A, Equations (6)–(7) (`\label{eqn:eq006}`–`\label{eqn:eq007}`, lines 217–236):
  `minSeparationSq`, `norm_relPosition_closestApproachTime_sq`, `minSeparationSq_expanded`,
  `isPairwiseConflictFree_iff_minSeparationSq`, `pcaQuadA_nonneg`, `minSeparationSq_eq_quadratic`.
* Section III.A, Figure 2 (`\label{fig:pic02}`, lines 241–250), Section III.C (lines 323–347):
  `cross2D`, `pcaRootLower`, `pcaRootUpper`, `pcaConflictInterval`,
  `pcaQuadA_eq_cross2D_sq_div`, `pcaQuadB_eq_cross2D_div`, `pcaQuadC_eq_cross2D_sq_div`,
  `pcaQuad_discriminant_eq`, `pcaRootLower_eq_quadratic_formula`,
  `pcaRootUpper_eq_quadratic_formula`, `minSeparationSq_of_cross2D_eq_zero`,
  `isPairwiseConflictFree_iff_of_cross2D_eq_zero`, `minSeparationSq_eq_sq_iff_pcaRoots`,
  `isPairwiseConflictFree_iff_notMem_pcaConflictInterval`, `tangential_passage_at_pcaRoots`,
  `relPosition_pcaCenterDelay_closestApproachTime_eq_zero`,
  `relPosition_closestApproachTime_pcaRootUpper_eq_neg_pcaRootLower`,
  `delayedStartPos_pcaRootUpper_sub_pcaRootLower`, `pcaRootLower_errataFlights_pos`,
  `isPairwiseConflictFree_swap_iff_neg`, `pcaRootLower_swap`, `pcaRootUpper_swap`.

## Formalization Notes

In `arXiv:2511.11854v1`, Section III.A, printed Equations (6)–(7) (`\label{eqn:eq006}`–
`\label{eqn:eq007}`, lines 219–236) write $(\vec{U}\cdot\vec{P})^2/\|\vec{U}\|^2 + \|\vec{P}\|^2
= h^2$ with a `+` sign. Substituting $t_{\min} = -(\vec{U}\cdot\vec{P})/\|\vec{U}\|^2$ into
Equation (4) gives $\|\vec{P}\|^2 - (\vec{U}\cdot\vec{P})^2/\|\vec{U}\|^2$ with a `-` sign
(`minSeparationSq`, `norm_relPosition_closestApproachTime_sq`). On `errataFlightA` and
`errataFlightB` satisfying all Section III.C simulation assumptions (`[0, 20] × [0, 20]` boundary
vertiports, $h = 3/2$, speeds in $[0.66, 1.89]$, travel times in $[15, 30]$, collision at
$t_d = 9/2$, $t = 8$), `printedEq006LHS ≥ 100 > (3/2)^2` for all $t_d \in \mathbb{R}$
(`printedEq006LHS_gt_sq_errataFlights`, `printedEq007_no_solution_errataFlights`), whereas
`minSeparationSq` yields the positive roots `pcaRootLower` and `pcaRootUpper` of Figure 2.
-/

public section

namespace Papers.arxiv_2511_11854

open scoped InnerProductSpace

/-! ### Canonical Airspace and Flight Trajectory Carrier -/

/-- Canonical two-dimensional Euclidean airspace $\mathbb{R}^2$ with the $L^2$ norm and inner
product. -/
abbrev Airspace2D : Type := EuclideanSpace ℝ (Fin 2)

/-- Constructs a coordinate vector $(x, y)$ in `Airspace2D`. -/
noncomputable def vec2 (x y : ℝ) : Airspace2D := !₂[x, y]

/-- Unfolding characterization of `vec2` in terms of `!₂[x, y]`. -/
theorem vec2_def (x y : ℝ) : vec2 x y = !₂[x, y] := by rfl

/-- First coordinate of `vec2 x y`. -/
@[simp, grind =] theorem vec2_apply_zero (x y : ℝ) : vec2 x y 0 = x := by rfl

/-- Second coordinate of `vec2 x y`. -/
@[simp, grind =] theorem vec2_apply_one (x y : ℝ) : vec2 x y 1 = y := by rfl

/-- Coordinatewise addition of two-dimensional airspace vectors. -/
theorem vec2_add (x₁ y₁ x₂ y₂ : ℝ) : vec2 x₁ y₁ + vec2 x₂ y₂ = vec2 (x₁ + x₂) (y₁ + y₂) := by
  ext i; fin_cases i <;> simp [vec2]

/-- Coordinatewise subtraction of two-dimensional airspace vectors. -/
theorem vec2_sub (x₁ y₁ x₂ y₂ : ℝ) : vec2 x₁ y₁ - vec2 x₂ y₂ = vec2 (x₁ - x₂) (y₁ - y₂) := by
  ext i; fin_cases i <;> simp [vec2]

/-- Coordinatewise real scalar multiplication on `vec2`. -/
theorem vec2_smul (c x y : ℝ) : c • vec2 x y = vec2 (c * x) (c * y) := by
  ext i; fin_cases i <;> simp [vec2]

/-- Zero vector in `Airspace2D` expressed via `vec2`. -/
@[simp] theorem vec2_zero : vec2 0 0 = 0 := by ext i; fin_cases i <;> simp [vec2]

/-- Euclidean inner product of two vectors constructed via `vec2`. -/
theorem inner_vec2 (x₁ y₁ x₂ y₂ : ℝ) : ⟪vec2 x₁ y₁, vec2 x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [vec2, dotProduct, Fin.sum_univ_two, mul_comm]

/-- Squared Euclidean norm of `vec2 x y`. -/
theorem norm_sq_vec2 (x y : ℝ) : ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp

/-- Constant-velocity flight specified by nominal initial position and velocity vector. -/
@[ext]
structure Flight (E : Type*) where
  /-- Initial position $\vec{P}^\circ$ of the flight at nominal departure. -/
  initialPos : E
  /-- Constant velocity vector $\vec{V}$ of the flight along its mission path. -/
  velocity : E

/-- Constant-velocity flight in the canonical two-dimensional Euclidean airspace `Airspace2D`. -/
abbrev Flight2D : Type := Flight Airspace2D

/-- Position $\vec{P}(t) = \vec{P}^\circ + t \vec{V}$ of a flight at time $t \in \mathbb{R}$. -/
def Flight.position {E : Type*} [Add E] [SMul ℝ E] (f : Flight E) (t : ℝ) : E :=
  f.initialPos + t • f.velocity

/-- Unfolding characterization of `Flight.position`. -/
theorem Flight.position_def {E : Type*} [Add E] [SMul ℝ E] (f : Flight E) (t : ℝ) :
    f.position t = f.initialPos + t • f.velocity := by rfl

/-- At elapsed mission time $0$, `Flight.position` equals the nominal initial position. -/
@[simp, grind =] theorem Flight.position_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : Flight E) : f.position 0 = f.initialPos := by simp [Flight.position_def]

/-- Affine time-addition law for constant-velocity flight trajectories. -/
theorem Flight.position_add {E : Type*} [AddCommGroup E] [Module ℝ E] (f : Flight E) (t₁ t₂ : ℝ) :
    f.position (t₁ + t₂) = f.position t₁ + t₂ • f.velocity := by
  rw [Flight.position_def, Flight.position_def, add_smul, add_assoc]

/-! ### Pairwise Relative Kinematics -/

/-- Position $\vec{P}_A = \vec{P}_A^\circ + t_d \vec{V}_A$ reached by flight $A$ at delay $t_d$. -/
def Flight.delayedStartPos {E : Type*} [Add E] [SMul ℝ E] (fA : Flight E) (td : ℝ) : E :=
  fA.initialPos + td • fA.velocity

/-- Unfolding characterization of `Flight.delayedStartPos`. -/
theorem Flight.delayedStartPos_def {E : Type*} [Add E] [SMul ℝ E] (fA : Flight E) (td : ℝ) :
    fA.delayedStartPos td = fA.initialPos + td • fA.velocity := by rfl

/-- `Flight.delayedStartPos` coincides with `Flight.position` evaluated at the delay $t_d$. -/
@[simp] theorem Flight.delayedStartPos_eq_position {E : Type*} [Add E] [SMul ℝ E]
    (fA : Flight E) (td : ℝ) : fA.delayedStartPos td = fA.position td := by rfl

/-- Relative velocity $\vec{U} = \vec{V}_A - \vec{V}_B$ of flight $A$ relative to flight $B$. -/
def relVelocity {E : Type*} [AddCommGroup E] (fA fB : Flight E) : E := fA.velocity - fB.velocity

/-- Unfolding characterization of `relVelocity`. -/
theorem relVelocity_def {E : Type*} [AddCommGroup E] (fA fB : Flight E) :
    relVelocity fA fB = fA.velocity - fB.velocity := by rfl

/-- Relative velocity vanishes if and only if both flights share the same velocity vector. -/
@[simp] theorem relVelocity_eq_zero_iff {E : Type*} [AddCommGroup E] (fA fB : Flight E) :
    relVelocity fA fB = 0 ↔ fA.velocity = fB.velocity := sub_eq_zero

/-- Swapping the order of two flights negates their relative velocity. -/
theorem relVelocity_swap {E : Type*} [AddCommGroup E] (fA fB : Flight E) :
    relVelocity fB fA = -relVelocity fA fB := (neg_sub fA.velocity fB.velocity).symm

section ModuleKinematics
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Relative position $\vec{P} = \vec{P}_A - \vec{P}_B^\circ$ at flight $B$'s departure. -/
def relStartPos (fA fB : Flight E) (td : ℝ) : E := fA.delayedStartPos td - fB.initialPos

/-- Unfolding characterization of `relStartPos`. -/
theorem relStartPos_def (fA fB : Flight E) (td : ℝ) :
    relStartPos fA fB td = fA.delayedStartPos td - fB.initialPos := by rfl

/-- Affine decomposition of `relStartPos` into nominal initial offset plus delay displacement. -/
theorem relStartPos_eq (fA fB : Flight E) (td : ℝ) :
    relStartPos fA fB td = (fA.initialPos - fB.initialPos) + td • fA.velocity := by
  rw [relStartPos_def, Flight.delayedStartPos_def]; abel

/-- Relative position vector $\vec{R}(t) = \vec{P}_A(t + t_d) - \vec{P}_B(t)$ at time $t$. -/
def relPosition (fA fB : Flight E) (td t : ℝ) : E := fA.position (t + td) - fB.position t

/-- Unfolding characterization of `relPosition`. -/
theorem relPosition_def (fA fB : Flight E) (td t : ℝ) :
    relPosition fA fB td t = fA.position (t + td) - fB.position t := by rfl

/-- Decomposition $\vec{R}(t) = t (\vec{V}_A - \vec{V}_B) + (\vec{P}_A - \vec{P}_B^\circ)$. -/
theorem relPosition_eq_vel_sub_add_delayedStartPos (fA fB : Flight E) (td t : ℝ) :
    relPosition fA fB td t =
      t • (fA.velocity - fB.velocity) + (fA.delayedStartPos td - fB.initialPos) := by
  rw [relPosition_def, Flight.position_def, Flight.position_def, Flight.delayedStartPos_def,
    add_smul, smul_sub]; abel

/-- Compact affine form $\vec{R}(t) = t \vec{U} + \vec{P}$ of the relative position vector. -/
theorem relPosition_eq_relVelocity_smul_add_relStartPos (fA fB : Flight E) (td t : ℝ) :
    relPosition fA fB td t = t • relVelocity fA fB + relStartPos fA fB td := by
  rw [relPosition_eq_vel_sub_add_delayedStartPos, relVelocity_def, relStartPos_def]

end ModuleKinematics

section SeminormedKinematics
variable {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]

/-- All-time pairwise conflict-free predicate: separation at least $h$ for all $t \in \mathbb{R}$.
-/
def IsPairwiseConflictFree (fA fB : Flight E) (h td : ℝ) : Prop :=
  ∀ t : ℝ, h ≤ ‖fA.position (t + td) - fB.position t‖

/-- Unfolding equivalence for `IsPairwiseConflictFree`. -/
@[simp, grind =] theorem isPairwiseConflictFree_iff (fA fB : Flight E) (h td : ℝ) :
    IsPairwiseConflictFree fA fB h td ↔
      ∀ t : ℝ, h ≤ ‖fA.position (t + td) - fB.position t‖ := by rfl

/-- Characterization of `IsPairwiseConflictFree` in terms of `relPosition`. -/
theorem isPairwiseConflictFree_iff_relPosition (fA fB : Flight E) (h td : ℝ) :
    IsPairwiseConflictFree fA fB h td ↔ ∀ t : ℝ, h ≤ ‖relPosition fA fB td t‖ := by rfl

/-- Forward-time pairwise conflict-free predicate for all $t \ge 0$ after flight $B$'s departure. -/
def IsForwardConflictFree (fA fB : Flight E) (h td : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → h ≤ ‖fA.position (t + td) - fB.position t‖

/-- Unfolding equivalence for `IsForwardConflictFree`. -/
@[simp, grind =] theorem isForwardConflictFree_iff (fA fB : Flight E) (h td : ℝ) :
    IsForwardConflictFree fA fB h td ↔
      ∀ t : ℝ, 0 ≤ t → h ≤ ‖fA.position (t + td) - fB.position t‖ := by rfl

/-- All-time pairwise conflict avoidance implies forward-time separation after departure. -/
theorem IsPairwiseConflictFree.isForwardConflictFree {fA fB : Flight E} {h td : ℝ}
    (hcf : IsPairwiseConflictFree fA fB h td) : IsForwardConflictFree fA fB h td :=
  fun t _ ↦ hcf t

/-- Flights with departure shifts $t_A$ and $t_B$ maintain separation $h$ at all times if and only
if `IsPairwiseConflictFree` holds at relative delay $t_A - t_B$. -/
theorem isPairwiseConflictFree_sub_iff (fA fB : Flight E) (h tA tB : ℝ) :
    IsPairwiseConflictFree fA fB h (tA - tB) ↔
      ∀ t : ℝ, h ≤ ‖fA.position (t + tA) - fB.position (t + tB)‖ := by
  simp only [isPairwiseConflictFree_iff]
  refine ⟨fun hcf t ↦ ?_, fun hcf s ↦ ?_⟩
  · have ht := hcf (t + tB)
    have hadd : t + tB + (tA - tB) = t + tA := by ring
    rwa [hadd] at ht
  · have hs := hcf (s - tB)
    have hadd₁ : s - tB + tA = s + (tA - tB) := by ring
    have hadd₂ : s - tB + tB = s := by ring
    rwa [hadd₁, hadd₂] at hs

/-- Equal-velocity boundary case reducing `IsPairwiseConflictFree` to initial separation. -/
theorem isPairwiseConflictFree_of_velocity_eq {fA fB : Flight E} {h td : ℝ}
    (hV : fA.velocity = fB.velocity) :
    IsPairwiseConflictFree fA fB h td ↔ h ≤ ‖fA.delayedStartPos td - fB.initialPos‖ := by
  rw [isPairwiseConflictFree_iff_relPosition]
  have hconst : ∀ t : ℝ, relPosition fA fB td t = fA.delayedStartPos td - fB.initialPos := by
    intro t; rw [relPosition_eq_vel_sub_add_delayedStartPos, hV, sub_self, smul_zero, zero_add]
  simp [hconst]

/-- The range of squared separation distances $t \mapsto \|\vec{R}(t)\|^2$ is bounded below. -/
theorem bddBelow_range_norm_relPosition_sq (fA fB : Flight E) (td : ℝ) :
    BddBelow (Set.range fun t ↦ ‖relPosition fA fB td t‖ ^ 2) :=
  ⟨0, by rintro _ ⟨_, rfl⟩; exact sq_nonneg _⟩

/-- The range of squared separation distances $t \mapsto \|\vec{R}(t)\|^2$ is nonempty. -/
theorem range_norm_relPosition_sq_nonempty (fA fB : Flight E) (td : ℝ) :
    (Set.range fun t ↦ ‖relPosition fA fB td t‖ ^ 2).Nonempty := Set.range_nonempty _

end SeminormedKinematics

private theorem norm_relVelocity_sq_pos {E : Type*} [NormedAddCommGroup E] {fA fB : Flight E}
    (hV : fA.velocity ≠ fB.velocity) : 0 < ‖relVelocity fA fB‖ ^ 2 :=
  sq_pos_of_pos (norm_pos_iff.mpr ((relVelocity_eq_zero_iff fA fB).not.mpr hV))

section InnerProductKinematics
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Squared separation norm as $\langle t \vec{U} + \vec{P}, t \vec{U} + \vec{P} \rangle$. -/
theorem norm_relPosition_sq_eq_inner (fA fB : Flight E) (td t : ℝ) :
    ‖relPosition fA fB td t‖ ^ 2 =
      ⟪t • relVelocity fA fB + relStartPos fA fB td,
        t • relVelocity fA fB + relStartPos fA fB td⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, relPosition_eq_relVelocity_smul_add_relStartPos]

/-- Quadratic expansion $\|\vec{R}(t)\|^2 = \|\vec{U}\|^2 t^2 + 2\langle\vec{U},\vec{P}\rangle t
+ \|\vec{P}\|^2$. -/
theorem norm_relPosition_sq (fA fB : Flight E) (td t : ℝ) :
    ‖relPosition fA fB td t‖ ^ 2 =
      ‖relVelocity fA fB‖ ^ 2 * t ^ 2 +
        2 * ⟪relVelocity fA fB, relStartPos fA fB td⟫_ℝ * t + ‖relStartPos fA fB td‖ ^ 2 := by
  rw [relPosition_eq_relVelocity_smul_add_relStartPos, norm_add_sq_real, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left]
  simp only [conj_trivial]; ring

/-! ### Closest-Approach Time, Derivative, and Global Minimum of Squared Separation -/

/-- Critical time $t_{\min} = -\langle \vec{U}, \vec{P} \rangle / \|\vec{U}\|^2$ of minimum
separation. -/
noncomputable def closestApproachTime (fA fB : Flight E) (td : ℝ) : ℝ :=
  -⟪relVelocity fA fB, relStartPos fA fB td⟫_ℝ / ‖relVelocity fA fB‖ ^ 2

/-- Unfolding characterization of `closestApproachTime`. -/
theorem closestApproachTime_def (fA fB : Flight E) (td : ℝ) :
    closestApproachTime fA fB td =
      -⟪relVelocity fA fB, relStartPos fA fB td⟫_ℝ / ‖relVelocity fA fB‖ ^ 2 := by rfl

/-- `HasDerivAt` formula for the squared relative distance $s \mapsto \|\vec{R}(s)\|^2$. -/
theorem hasDerivAt_norm_relPosition_sq (fA fB : Flight E) (td t : ℝ) :
    HasDerivAt (fun s ↦ ‖relPosition fA fB td s‖ ^ 2)
      (2 * ‖relVelocity fA fB‖ ^ 2 * t + 2 * ⟪relVelocity fA fB, relStartPos fA fB td⟫_ℝ) t := by
  have hfun : (fun s ↦ ‖relPosition fA fB td s‖ ^ 2) = fun s ↦
      ‖relVelocity fA fB‖ ^ 2 * s ^ 2 +
        2 * ⟪relVelocity fA fB, relStartPos fA fB td⟫_ℝ * s + ‖relStartPos fA fB td‖ ^ 2 := by
    ext s; exact norm_relPosition_sq fA fB td s
  rw [hfun]
  have hd₁ : HasDerivAt (fun s : ℝ ↦ ‖relVelocity fA fB‖ ^ 2 * s ^ 2) _ t :=
    ((hasDerivAt_id' t).pow 2).const_mul (‖relVelocity fA fB‖ ^ 2)
  have hd₂ : HasDerivAt (fun s : ℝ ↦ 2 * ⟪relVelocity fA fB, relStartPos fA fB td⟫_ℝ * s) _ t :=
    (hasDerivAt_id' t).const_mul (2 * ⟪relVelocity fA fB, relStartPos fA fB td⟫_ℝ)
  have hd₃ := hasDerivAt_const t (‖relStartPos fA fB td‖ ^ 2)
  convert (hd₁.add hd₂).add hd₃ using 1; simp; ring

/-- Time derivative of the squared relative distance $s \mapsto \|\vec{R}(s)\|^2$. -/
theorem deriv_norm_relPosition_sq (fA fB : Flight E) (td t : ℝ) :
    deriv (fun s ↦ ‖relPosition fA fB td s‖ ^ 2) t =
      2 * ‖relVelocity fA fB‖ ^ 2 * t + 2 * ⟪relVelocity fA fB, relStartPos fA fB td⟫_ℝ :=
  (hasDerivAt_norm_relPosition_sq fA fB td t).deriv

/-- For distinct velocities, the derivative of $\|\vec{R}(t)\|^2$ vanishes iff
$t = \mathrm{closestApproachTime}$. -/
theorem deriv_norm_relPosition_sq_eq_zero_iff {fA fB : Flight E} (hV : fA.velocity ≠ fB.velocity)
    (td t : ℝ) :
    deriv (fun s ↦ ‖relPosition fA fB td s‖ ^ 2) t = 0 ↔ t = closestApproachTime fA fB td := by
  rw [deriv_norm_relPosition_sq, closestApproachTime_def,
    eq_div_iff (norm_relVelocity_sq_pos hV).ne']
  constructor <;> intro h <;> linarith

/-- At `closestApproachTime`, the relative velocity is orthogonal to the relative position. -/
theorem inner_relVelocity_relPosition_closestApproachTime {fA fB : Flight E}
    (hV : fA.velocity ≠ fB.velocity) (td : ℝ) :
    ⟪relVelocity fA fB, relPosition fA fB td (closestApproachTime fA fB td)⟫_ℝ = 0 := by
  rw [relPosition_eq_relVelocity_smul_add_relStartPos, inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq, closestApproachTime_def,
    div_mul_cancel₀ _ (norm_relVelocity_sq_pos hV).ne']; ring

/-- Completing-the-square decomposition of $\|\vec{R}(t)\|^2$ around `closestApproachTime`. -/
theorem norm_relPosition_sq_eq_closestApproach_add {fA fB : Flight E}
    (hV : fA.velocity ≠ fB.velocity) (td t : ℝ) :
    ‖relPosition fA fB td t‖ ^ 2 =
      ‖relPosition fA fB td (closestApproachTime fA fB td)‖ ^ 2 +
        ‖relVelocity fA fB‖ ^ 2 * (t - closestApproachTime fA fB td) ^ 2 := by
  let t₀ := closestApproachTime fA fB td
  have hdecomp : relPosition fA fB td t =
      relPosition fA fB td t₀ + (t - t₀) • relVelocity fA fB := by
    rw [relPosition_eq_relVelocity_smul_add_relStartPos,
      relPosition_eq_relVelocity_smul_add_relStartPos, sub_smul]; abel
  have horth : ⟪relPosition fA fB td t₀, (t - t₀) • relVelocity fA fB⟫_ℝ = 0 := by
    rw [inner_smul_right, real_inner_comm,
      inner_relVelocity_relPosition_closestApproachTime hV td, mul_zero]
  rw [hdecomp, norm_add_sq_real, horth, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring

/-- $t \mapsto \|\vec{R}(t)\|^2$ achieves its global minimum over `Set.univ` at
`closestApproachTime`. -/
theorem isMinOn_norm_relPosition_sq {fA fB : Flight E} (hV : fA.velocity ≠ fB.velocity) (td : ℝ) :
    IsMinOn (fun t ↦ ‖relPosition fA fB td t‖ ^ 2) Set.univ (closestApproachTime fA fB td) := by
  intro t _
  change ‖relPosition fA fB td (closestApproachTime fA fB td)‖ ^ 2 ≤ ‖relPosition fA fB td t‖ ^ 2
  rw [norm_relPosition_sq_eq_closestApproach_add hV td t]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- For distinct velocities, `sInf` of $\|\vec{R}(t)\|^2$ over $\mathbb{R}$ equals its value at
`closestApproachTime`. -/
theorem csInf_range_norm_relPosition_sq {fA fB : Flight E} (hV : fA.velocity ≠ fB.velocity)
    (td : ℝ) :
    sInf (Set.range fun t ↦ ‖relPosition fA fB td t‖ ^ 2) =
      ‖relPosition fA fB td (closestApproachTime fA fB td)‖ ^ 2 := by
  refine le_antisymm
    (csInf_le (bddBelow_range_norm_relPosition_sq fA fB td) ⟨closestApproachTime fA fB td, rfl⟩)
    (le_csInf (range_norm_relPosition_sq_nonempty fA fB td) ?_)
  rintro _ ⟨t, rfl⟩; exact isMinOn_norm_relPosition_sq hV td (Set.mem_univ t)

/-- When `0 ≤ closestApproachTime`, forward-time and all-time conflict avoidance coincide. -/
theorem isForwardConflictFree_iff_isPairwiseConflictFree_of_closestApproachTime_nonneg
    {fA fB : Flight E} {h td : ℝ} (hV : fA.velocity ≠ fB.velocity)
    (ht : 0 ≤ closestApproachTime fA fB td) :
    IsForwardConflictFree fA fB h td ↔ IsPairwiseConflictFree fA fB h td := by
  refine ⟨fun hfwd t ↦ ?_, IsPairwiseConflictFree.isForwardConflictFree⟩
  have hsq := isMinOn_norm_relPosition_sq hV td (Set.mem_univ t)
  exact (hfwd _ ht).trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)

/-! ### Repaired Minimum-Separation Formula, Quadratic Structure, and Sign-Erratum Counterexample -/

/-- Minimum squared separation $\|\vec{P}\|^2 - \langle\vec{U},\vec{P}\rangle^2 / \|\vec{U}\|^2$. -/
noncomputable def minSeparationSq (fA fB : Flight E) (td : ℝ) : ℝ :=
  ‖relStartPos fA fB td‖ ^ 2 -
    ⟪relVelocity fA fB, relStartPos fA fB td⟫_ℝ ^ 2 / ‖relVelocity fA fB‖ ^ 2

/-- Unfolding characterization of `minSeparationSq`. -/
theorem minSeparationSq_def (fA fB : Flight E) (td : ℝ) :
    minSeparationSq fA fB td =
      ‖relStartPos fA fB td‖ ^ 2 -
        ⟪relVelocity fA fB, relStartPos fA fB td⟫_ℝ ^ 2 / ‖relVelocity fA fB‖ ^ 2 := by rfl

/-- Evaluating $\|\vec{R}(t)\|^2$ at `closestApproachTime` yields `minSeparationSq`. -/
theorem norm_relPosition_closestApproachTime_sq {fA fB : Flight E}
    (hV : fA.velocity ≠ fB.velocity) (td : ℝ) :
    ‖relPosition fA fB td (closestApproachTime fA fB td)‖ ^ 2 = minSeparationSq fA fB td := by
  have hne : ‖relVelocity fA fB‖ ^ 2 ≠ 0 := (norm_relVelocity_sq_pos hV).ne'
  rw [norm_relPosition_sq, closestApproachTime_def, minSeparationSq_def]; field_simp [hne]; ring

/-- `minSeparationSq` is nonnegative for all flights and all departure delays. -/
theorem minSeparationSq_nonneg (fA fB : Flight E) (td : ℝ) : 0 ≤ minSeparationSq fA fB td := by
  by_cases hV : fA.velocity = fB.velocity
  · simp [minSeparationSq_def, (relVelocity_eq_zero_iff fA fB).mpr hV]
  · rw [← norm_relPosition_closestApproachTime_sq hV td]; exact sq_nonneg _

/-- Expanded form of `minSeparationSq` in terms of initial positions, velocities, and $t_d$. -/
theorem minSeparationSq_expanded (fA fB : Flight E) (td : ℝ) :
    minSeparationSq fA fB td =
      ‖fA.initialPos + td • fA.velocity - fB.initialPos‖ ^ 2 -
        ⟪fA.velocity - fB.velocity, fA.initialPos + td • fA.velocity - fB.initialPos⟫_ℝ ^ 2 /
          ‖fA.velocity - fB.velocity‖ ^ 2 := by rfl

/-- For distinct velocities and $h \ge 0$, `IsPairwiseConflictFree` iff
$h^2 \le \mathrm{minSeparationSq}$. -/
theorem isPairwiseConflictFree_iff_minSeparationSq {fA fB : Flight E} {h td : ℝ}
    (hV : fA.velocity ≠ fB.velocity) (hh : 0 ≤ h) :
    IsPairwiseConflictFree fA fB h td ↔ h ^ 2 ≤ minSeparationSq fA fB td := by
  rw [isPairwiseConflictFree_iff_relPosition]
  refine ⟨fun hcf ↦ ?_, fun hsq t ↦ ?_⟩
  · rw [← norm_relPosition_closestApproachTime_sq hV td]
    exact (sq_le_sq₀ hh (norm_nonneg _)).mpr (hcf (closestApproachTime fA fB td))
  · have hmin : h ^ 2 ≤ ‖relPosition fA fB td t‖ ^ 2 := by
      rw [norm_relPosition_sq_eq_closestApproach_add hV td t,
        norm_relPosition_closestApproachTime_sq hV td]
      exact hsq.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    exact (sq_le_sq₀ hh (norm_nonneg _)).mp hmin

/-- When `closestApproachTime ≤ 0`, forward-time ($t \ge 0$) conflict avoidance reduces to
separation at flight $B$'s departure $t = 0$. -/
theorem isForwardConflictFree_iff_of_closestApproachTime_nonpos
    {fA fB : Flight E} {h td : ℝ} (hV : fA.velocity ≠ fB.velocity)
    (hh : 0 ≤ h) (ht : closestApproachTime fA fB td ≤ 0) :
    IsForwardConflictFree fA fB h td ↔ h ≤ ‖relStartPos fA fB td‖ := by
  have h0 : relPosition fA fB td 0 = relStartPos fA fB td := by
    rw [relPosition_eq_relVelocity_smul_add_relStartPos, zero_smul, zero_add]
  refine ⟨fun hfwd ↦ ?_, fun hP t ht0 ↦ ?_⟩
  · have hsep := hfwd 0 le_rfl
    rwa [← relPosition_def, h0] at hsep
  · have hsqP : h ^ 2 ≤ ‖relPosition fA fB td 0‖ ^ 2 := by
      rw [h0]
      exact (sq_le_sq₀ hh (norm_nonneg _)).mpr hP
    have hdt : (0 - closestApproachTime fA fB td) ^ 2 ≤
        (t - closestApproachTime fA fB td) ^ 2 :=
      (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)
    have hsq : ‖relPosition fA fB td 0‖ ^ 2 ≤ ‖relPosition fA fB td t‖ ^ 2 := by
      rw [norm_relPosition_sq_eq_closestApproach_add hV td 0,
        norm_relPosition_sq_eq_closestApproach_add hV td t]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hdt (sq_nonneg _)) _
    exact (sq_le_sq₀ hh (norm_nonneg _)).mp (hsqP.trans hsq)

/-- Complete forward-time ($t \ge 0$) conflict-free characterization for distinct velocities and
$h \ge 0$, splitting on the sign of `closestApproachTime`. -/
theorem isForwardConflictFree_iff_minSeparationSq_or_relStartPos
    {fA fB : Flight E} {h td : ℝ} (hV : fA.velocity ≠ fB.velocity) (hh : 0 ≤ h) :
    IsForwardConflictFree fA fB h td ↔
      if 0 ≤ closestApproachTime fA fB td then h ^ 2 ≤ minSeparationSq fA fB td
      else h ≤ ‖relStartPos fA fB td‖ := by
  split_ifs with ht
  · rw [isForwardConflictFree_iff_isPairwiseConflictFree_of_closestApproachTime_nonneg hV ht,
      isPairwiseConflictFree_iff_minSeparationSq hV hh]
  · exact isForwardConflictFree_iff_of_closestApproachTime_nonpos hV hh (le_of_not_ge ht)

/-- Quadratic leading coefficient of `minSeparationSq` as a polynomial in $t_d$. -/
noncomputable def pcaQuadA (fA fB : Flight E) : ℝ :=
  ‖fA.velocity‖ ^ 2 - ⟪relVelocity fA fB, fA.velocity⟫_ℝ ^ 2 / ‖relVelocity fA fB‖ ^ 2

/-- Unfolding characterization of `pcaQuadA`. -/
theorem pcaQuadA_def (fA fB : Flight E) :
    pcaQuadA fA fB =
      ‖fA.velocity‖ ^ 2 - ⟪relVelocity fA fB, fA.velocity⟫_ℝ ^ 2 / ‖relVelocity fA fB‖ ^ 2 := by rfl

/-- Linear coefficient of `minSeparationSq` as a polynomial in $t_d$. -/
noncomputable def pcaQuadB (fA fB : Flight E) : ℝ :=
  2 * ⟪fA.velocity, fA.initialPos - fB.initialPos⟫_ℝ -
    2 * ⟪relVelocity fA fB, fA.velocity⟫_ℝ *
      ⟪relVelocity fA fB, fA.initialPos - fB.initialPos⟫_ℝ / ‖relVelocity fA fB‖ ^ 2

/-- Unfolding characterization of `pcaQuadB`. -/
theorem pcaQuadB_def (fA fB : Flight E) :
    pcaQuadB fA fB =
      2 * ⟪fA.velocity, fA.initialPos - fB.initialPos⟫_ℝ -
        2 * ⟪relVelocity fA fB, fA.velocity⟫_ℝ *
          ⟪relVelocity fA fB, fA.initialPos - fB.initialPos⟫_ℝ / ‖relVelocity fA fB‖ ^ 2 := by rfl

/-- Constant coefficient of `minSeparationSq` as a polynomial in $t_d$. -/
noncomputable def pcaQuadC (fA fB : Flight E) : ℝ :=
  ‖fA.initialPos - fB.initialPos‖ ^ 2 -
    ⟪relVelocity fA fB, fA.initialPos - fB.initialPos⟫_ℝ ^ 2 / ‖relVelocity fA fB‖ ^ 2

/-- Unfolding characterization of `pcaQuadC`. -/
theorem pcaQuadC_def (fA fB : Flight E) :
    pcaQuadC fA fB =
      ‖fA.initialPos - fB.initialPos‖ ^ 2 -
        ⟪relVelocity fA fB, fA.initialPos - fB.initialPos⟫_ℝ ^ 2 / ‖relVelocity fA fB‖ ^ 2 := by
  rfl

/-- Exact quadratic expansion of `minSeparationSq` with respect to the departure delay $t_d$. -/
theorem minSeparationSq_eq_quadratic (fA fB : Flight E) (td : ℝ) :
    minSeparationSq fA fB td =
      pcaQuadA fA fB * td ^ 2 + pcaQuadB fA fB * td + pcaQuadC fA fB := by
  rw [minSeparationSq_def, relStartPos_eq, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, inner_smul_right, real_inner_comm fA.velocity (fA.initialPos - fB.initialPos),
    inner_add_right, inner_smul_right, pcaQuadA_def, pcaQuadB_def, pcaQuadC_def]
  simp only [div_eq_mul_inv]; ring

/-- Leading quadratic coefficient `pcaQuadA` is always nonnegative. -/
theorem pcaQuadA_nonneg (fA fB : Flight E) : 0 ≤ pcaQuadA fA fB := by
  rw [pcaQuadA_def]
  by_cases hV : fA.velocity = fB.velocity
  · simp [(relVelocity_eq_zero_iff fA fB).mpr hV]
  · have hpos : 0 < ‖relVelocity fA fB‖ ^ 2 := norm_relVelocity_sq_pos hV
    rw [sub_nonneg, div_le_iff₀ hpos, mul_comm]
    have hcs : |⟪relVelocity fA fB, fA.velocity⟫_ℝ| ≤ ‖relVelocity fA fB‖ * ‖fA.velocity‖ :=
      abs_real_inner_le_norm _ _
    have hsq := (sq_le_sq₀ (abs_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hcs
    rwa [sq_abs, mul_pow] at hsq

/-- Sum expression $\langle \vec{U}, \vec{P} \rangle^2 / \|\vec{U}\|^2 + \|\vec{P}\|^2$ with a `+`
sign in place of `-`. -/
noncomputable def printedEq006LHS (fA fB : Flight E) (td : ℝ) : ℝ :=
  ⟪relVelocity fA fB, relStartPos fA fB td⟫_ℝ ^ 2 / ‖relVelocity fA fB‖ ^ 2 +
    ‖relStartPos fA fB td‖ ^ 2

/-- Unfolding characterization of `printedEq006LHS`. -/
theorem printedEq006LHS_def (fA fB : Flight E) (td : ℝ) :
    printedEq006LHS fA fB td =
      ⟪relVelocity fA fB, relStartPos fA fB td⟫_ℝ ^ 2 / ‖relVelocity fA fB‖ ^ 2 +
        ‖relStartPos fA fB td‖ ^ 2 := by rfl

end InnerProductKinematics

/-- Benchmark eastbound flight departing from $(0, 10)$ at speed $4/5\,\mathrm{m/s}$. -/
noncomputable def errataFlightA : Flight2D := ⟨vec2 0 10, vec2 (4 / 5) 0⟩

/-- Unfolding characterization of `errataFlightA`. -/
theorem errataFlightA_def : errataFlightA = ⟨vec2 0 10, vec2 (4 / 5) 0⟩ := by rfl

/-- Benchmark northbound flight departing from $(10, 0)$ at speed $5/4\,\mathrm{m/s}$. -/
noncomputable def errataFlightB : Flight2D := ⟨vec2 10 0, vec2 0 (5 / 4)⟩

/-- Unfolding characterization of `errataFlightB`. -/
theorem errataFlightB_def : errataFlightB = ⟨vec2 10 0, vec2 0 (5 / 4)⟩ := by rfl

/-- Benchmark circular separation buffer radius $h = 3/2\,\mathrm{m}$. -/
noncomputable def errataBufferH : ℝ := 3 / 2

/-- Unfolding characterization of `errataBufferH`. -/
theorem errataBufferH_def : errataBufferH = 3 / 2 := by rfl

/-- Boundary endpoints and $25$-second travel duration of `errataFlightA` on $[0, 20]^2$. -/
theorem errataFlightA_boundary_and_duration :
    errataFlightA.initialPos = vec2 0 10 ∧
      errataFlightA.position 25 = vec2 20 10 ∧ (25 : ℝ) ∈ Set.Icc 15 30 := by
  refine ⟨by rfl, ?_, by norm_num⟩
  rw [Flight.position_def, errataFlightA_def, vec2_smul, vec2_add]; congr 1 <;> norm_num

/-- Boundary endpoints and $16$-second travel duration of `errataFlightB` on $[0, 20]^2$. -/
theorem errataFlightB_boundary_and_duration :
    errataFlightB.initialPos = vec2 10 0 ∧
      errataFlightB.position 16 = vec2 10 20 ∧ (16 : ℝ) ∈ Set.Icc 15 30 := by
  refine ⟨by rfl, ?_, by norm_num⟩
  rw [Flight.position_def, errataFlightB_def, vec2_smul, vec2_add]; congr 1 <;> norm_num

/-- Speed of `errataFlightA` equals $4/5$ and lies in $[66/100, 189/100]$. -/
theorem norm_errataFlightA_velocity :
    ‖errataFlightA.velocity‖ = 4 / 5 ∧
      ‖errataFlightA.velocity‖ ∈ Set.Icc (66 / 100 : ℝ) (189 / 100) := by
  have hsq : ‖errataFlightA.velocity‖ ^ 2 = (4 / 5 : ℝ) ^ 2 := by
    rw [errataFlightA_def, norm_sq_vec2]; ring
  have hnorm := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  exact ⟨hnorm, by rw [hnorm]; norm_num⟩

/-- Speed of `errataFlightB` equals $5/4$ and lies in $[66/100, 189/100]$. -/
theorem norm_errataFlightB_velocity :
    ‖errataFlightB.velocity‖ = 5 / 4 ∧
      ‖errataFlightB.velocity‖ ∈ Set.Icc (66 / 100 : ℝ) (189 / 100) := by
  have hsq : ‖errataFlightB.velocity‖ ^ 2 = (5 / 4 : ℝ) ^ 2 := by
    rw [errataFlightB_def, norm_sq_vec2]; ring
  have hnorm := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  exact ⟨hnorm, by rw [hnorm]; norm_num⟩

/-- Nominal paths of `errataFlightA` and `errataFlightB` intersect at $(10, 10)$. -/
theorem errataFlights_nominal_intersection :
    errataFlightA.position (25 / 2) = vec2 10 10 ∧ errataFlightB.position 8 = vec2 10 10 := by
  constructor
  · rw [Flight.position_def, errataFlightA_def, vec2_smul, vec2_add]; congr 1 <;> norm_num
  · rw [Flight.position_def, errataFlightB_def, vec2_smul, vec2_add]; congr 1 <;> norm_num

/-- At delay $t_d = 9/2$, `errataFlightA` and `errataFlightB` collide ($\vec{R}(8) = 0$). -/
theorem relPosition_errataFlights_collision :
    relPosition errataFlightA errataFlightB (9 / 2) 8 = 0 := by
  rw [relPosition_def, Flight.position_def, Flight.position_def, errataFlightA_def,
    errataFlightB_def, vec2_smul, vec2_add, vec2_smul, vec2_add, vec2_sub, ← vec2_zero]
  congr 1 <;> norm_num

/-- Delay $t_d = 9/2$ violates `IsPairwiseConflictFree` for `errataFlightA` and `errataFlightB`. -/
theorem not_isPairwiseConflictFree_errataFlights_collision :
    ¬ IsPairwiseConflictFree errataFlightA errataFlightB errataBufferH (9 / 2) := by
  rw [isPairwiseConflictFree_iff_relPosition]
  intro hcf; have h8 := hcf 8
  rw [relPosition_errataFlights_collision, norm_zero, errataBufferH_def] at h8; linarith

private theorem relStartPos_errataFlights (td : ℝ) :
    relStartPos errataFlightA errataFlightB td = vec2 (td * (4 / 5) - 10) 10 := by
  rw [relStartPos_eq, errataFlightA_def, errataFlightB_def, vec2_sub, vec2_smul, vec2_add]
  congr 1 <;> ring

private theorem relVelocity_errataFlights :
    relVelocity errataFlightA errataFlightB = vec2 (4 / 5) (-5 / 4) := by
  rw [relVelocity_def, errataFlightA_def, errataFlightB_def, vec2_sub]; congr 1 <;> norm_num

/-- `printedEq006LHS` strictly exceeds `errataBufferH ^ 2` for every real delay $t_d$. -/
theorem printedEq006LHS_gt_sq_errataFlights (td : ℝ) :
    errataBufferH ^ 2 < printedEq006LHS errataFlightA errataFlightB td := by
  rw [printedEq006LHS_def, errataBufferH_def]
  have hnorm_sq : 100 ≤ ‖relStartPos errataFlightA errataFlightB td‖ ^ 2 := by
    rw [relStartPos_errataFlights td, norm_sq_vec2]; nlinarith [sq_nonneg (td * (4 / 5) - 10)]
  have hdiv : 0 ≤ ⟪relVelocity errataFlightA errataFlightB,
      relStartPos errataFlightA errataFlightB td⟫_ℝ ^ 2 /
        ‖relVelocity errataFlightA errataFlightB‖ ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

/-- `printedEq006LHS = h ^ 2` has no real solution $t_d$ for `errataFlightA` and `errataFlightB`. -/
theorem printedEq007_no_solution_errataFlights :
    ¬ ∃ td : ℝ, printedEq006LHS errataFlightA errataFlightB td = errataBufferH ^ 2 := by
  rintro ⟨td, htd⟩; exact (printedEq006LHS_gt_sq_errataFlights td).ne' htd

/-! ### Exact 2D Root Formula, Conflict Interval, Tangential Passage, and Order Reversal -/

/-- Two-dimensional scalar cross product $u_0 w_1 - u_1 w_0$ on `Airspace2D`. -/
def cross2D (u w : Airspace2D) : ℝ := u 0 * w 1 - u 1 * w 0

/-- Unfolding characterization of `cross2D`. -/
theorem cross2D_def (u w : Airspace2D) : cross2D u w = u 0 * w 1 - u 1 * w 0 := by rfl

/-- Evaluation of `cross2D` on coordinate vectors constructed via `vec2`. -/
@[simp] theorem cross2D_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    cross2D (vec2 x₁ y₁) (vec2 x₂ y₂) = x₁ * y₂ - y₁ * x₂ := by rfl

/-- Antisymmetry of the two-dimensional scalar cross product. -/
theorem cross2D_antisymm (u w : Airspace2D) : cross2D u w = -cross2D w u := by
  simp only [cross2D_def]; ring

/-- Nonvanishing of `cross2D u w` implies that the two vectors are distinct. -/
theorem ne_of_cross2D_ne_zero {u w : Airspace2D} (hCross : cross2D u w ≠ 0) : u ≠ w := by
  intro heq; apply hCross; rw [heq, cross2D_def]; ring

/-- Nonvanishing velocity cross product implies distinct flight velocity vectors. -/
theorem ne_of_cross2D_velocity_ne_zero {fA fB : Flight2D}
    (hCross : cross2D fA.velocity fB.velocity ≠ 0) : fA.velocity ≠ fB.velocity :=
  ne_of_cross2D_ne_zero hCross

/-- 2D Lagrange identity $\|u\|^2 \|w\|^2 - \langle u, w \rangle^2 = (u_0 w_1 - u_1 w_0)^2$. -/
theorem norm_sq_mul_norm_sq_sub_inner_sq_eq_cross2D_sq (u w : Airspace2D) :
    ‖u‖ ^ 2 * ‖w‖ ^ 2 - ⟪u, w⟫_ℝ ^ 2 = (cross2D u w) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.inner_eq_star_dotProduct, cross2D_def]
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, conj_trivial]; ring

/-- In 2D airspace, `minSeparationSq` factors as a squared affine function of $t_d$ over
$\|\vec{U}\|^2$. -/
theorem minSeparationSq_eq_cross2D_sq_div {fA fB : Flight2D} (hV : fA.velocity ≠ fB.velocity)
    (td : ℝ) :
    minSeparationSq fA fB td =
      (cross2D (relVelocity fA fB) (fA.initialPos - fB.initialPos) +
          td * cross2D fA.velocity fB.velocity) ^ 2 / ‖relVelocity fA fB‖ ^ 2 := by
  have hne : ‖relVelocity fA fB‖ ^ 2 ≠ 0 := (norm_relVelocity_sq_pos hV).ne'
  have hcross : cross2D (relVelocity fA fB) (relStartPos fA fB td) =
      cross2D (relVelocity fA fB) (fA.initialPos - fB.initialPos) +
        td * cross2D fA.velocity fB.velocity := by
    simp only [cross2D_def, relVelocity_def, relStartPos_def, Flight.delayedStartPos_def,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [minSeparationSq_def, sub_div' hne, mul_comm (‖relStartPos fA fB td‖ ^ 2),
    norm_sq_mul_norm_sq_sub_inner_sq_eq_cross2D_sq, hcross]

/-- Center delay at which two non-collinear 2D flight trajectories intersect. -/
noncomputable def pcaCenterDelay (fA fB : Flight2D) : ℝ :=
  -cross2D (relVelocity fA fB) (fA.initialPos - fB.initialPos) / cross2D fA.velocity fB.velocity

/-- Unfolding characterization of `pcaCenterDelay`. -/
theorem pcaCenterDelay_def (fA fB : Flight2D) :
    pcaCenterDelay fA fB = -cross2D (relVelocity fA fB) (fA.initialPos - fB.initialPos) /
      cross2D fA.velocity fB.velocity := by rfl

/-- Delay half-width $h \|\vec{U}\| / |\mathrm{cross2D}(\vec{V}_A, \vec{V}_B)|$ around
`pcaCenterDelay`. -/
noncomputable def pcaHalfWidth (fA fB : Flight2D) (h : ℝ) : ℝ :=
  h * ‖relVelocity fA fB‖ / |cross2D fA.velocity fB.velocity|

/-- Unfolding characterization of `pcaHalfWidth`. -/
theorem pcaHalfWidth_def (fA fB : Flight2D) (h : ℝ) :
    pcaHalfWidth fA fB h = h * ‖relVelocity fA fB‖ / |cross2D fA.velocity fB.velocity| := by rfl

/-- Smaller real root $t_{d,-} = t_c - \Delta t_d$ of the 2D minimum-separation equation. -/
noncomputable def pcaRootLower (fA fB : Flight2D) (h : ℝ) : ℝ :=
  pcaCenterDelay fA fB - pcaHalfWidth fA fB h

/-- Unfolding characterization of `pcaRootLower`. -/
theorem pcaRootLower_def (fA fB : Flight2D) (h : ℝ) :
    pcaRootLower fA fB h = pcaCenterDelay fA fB - pcaHalfWidth fA fB h := by rfl

/-- Larger real root $t_{d,+} = t_c + \Delta t_d$ of the 2D minimum-separation equation. -/
noncomputable def pcaRootUpper (fA fB : Flight2D) (h : ℝ) : ℝ :=
  pcaCenterDelay fA fB + pcaHalfWidth fA fB h

/-- Unfolding characterization of `pcaRootUpper`. -/
theorem pcaRootUpper_def (fA fB : Flight2D) (h : ℝ) :
    pcaRootUpper fA fB h = pcaCenterDelay fA fB + pcaHalfWidth fA fB h := by rfl

/-- Open interval `(pcaRootLower fA fB h, pcaRootUpper fA fB h)` of conflicting departure delays. -/
noncomputable def pcaConflictInterval (fA fB : Flight2D) (h : ℝ) : Set ℝ :=
  Set.Ioo (pcaRootLower fA fB h) (pcaRootUpper fA fB h)

/-- Unfolding characterization of `pcaConflictInterval`. -/
theorem pcaConflictInterval_def (fA fB : Flight2D) (h : ℝ) :
    pcaConflictInterval fA fB h = Set.Ioo (pcaRootLower fA fB h) (pcaRootUpper fA fB h) := by rfl

/-- Membership characterization for `pcaConflictInterval`. -/
@[simp, grind =] theorem mem_pcaConflictInterval_iff (fA fB : Flight2D) (h td : ℝ) :
    td ∈ pcaConflictInterval fA fB h ↔
      pcaRootLower fA fB h < td ∧ td < pcaRootUpper fA fB h := by rfl

private theorem minSeparationSq_eq_abs_sub_center_sq {fA fB : Flight2D}
    (hCross : cross2D fA.velocity fB.velocity ≠ 0) (td : ℝ) :
    minSeparationSq fA fB td =
      (|cross2D fA.velocity fB.velocity| * |td - pcaCenterDelay fA fB| /
        ‖relVelocity fA fB‖) ^ 2 := by
  have hV : fA.velocity ≠ fB.velocity := ne_of_cross2D_ne_zero hCross
  rw [minSeparationSq_eq_cross2D_sq_div hV td, div_pow, mul_pow, sq_abs, sq_abs]; congr 1
  have hlin : cross2D (relVelocity fA fB) (fA.initialPos - fB.initialPos) +
      td * cross2D fA.velocity fB.velocity =
        cross2D fA.velocity fB.velocity * (td - pcaCenterDelay fA fB) := by
    rw [pcaCenterDelay_def]; field_simp [hCross]; ring
  rw [hlin, mul_pow]

/-- For non-collinear 2D velocities and $h > 0$, `pcaHalfWidth` is strictly positive. -/
theorem pcaHalfWidth_pos {fA fB : Flight2D} {h : ℝ}
    (hCross : cross2D fA.velocity fB.velocity ≠ 0) (hh : 0 < h) :
    0 < pcaHalfWidth fA fB h := by
  rw [pcaHalfWidth_def]
  have hU : 0 < ‖relVelocity fA fB‖ :=
    norm_pos_iff.mpr ((relVelocity_eq_zero_iff fA fB).not.mpr (ne_of_cross2D_ne_zero hCross))
  exact div_pos (mul_pos hh hU) (abs_pos.mpr hCross)

/-- For non-collinear 2D velocities and $h > 0$, `pcaRootLower < pcaRootUpper`. -/
theorem pcaRootLower_lt_pcaRootUpper {fA fB : Flight2D} {h : ℝ}
    (hCross : cross2D fA.velocity fB.velocity ≠ 0) (hh : 0 < h) :
    pcaRootLower fA fB h < pcaRootUpper fA fB h := by
  rw [pcaRootLower_def, pcaRootUpper_def]; linarith [pcaHalfWidth_pos hCross hh]

/-- For non-collinear 2D velocities and $h > 0$, `minSeparationSq = h^2` iff $t_d$ is a PCA root. -/
theorem minSeparationSq_eq_sq_iff_pcaRoots {fA fB : Flight2D} {h td : ℝ}
    (hCross : cross2D fA.velocity fB.velocity ≠ 0) (hh : 0 < h) :
    minSeparationSq fA fB td = h ^ 2 ↔
      td = pcaRootLower fA fB h ∨ td = pcaRootUpper fA fB h := by
  have hU_pos : 0 < ‖relVelocity fA fB‖ :=
    norm_pos_iff.mpr ((relVelocity_eq_zero_iff fA fB).not.mpr (ne_of_cross2D_ne_zero hCross))
  have hc_pos : 0 < |cross2D fA.velocity fB.velocity| := abs_pos.mpr hCross
  have hlhs : 0 ≤ |cross2D fA.velocity fB.velocity| * |td - pcaCenterDelay fA fB| /
      ‖relVelocity fA fB‖ := div_nonneg (mul_nonneg hc_pos.le (abs_nonneg _)) hU_pos.le
  rw [minSeparationSq_eq_abs_sub_center_sq hCross td, sq_eq_sq₀ hlhs hh.le,
    div_eq_iff hU_pos.ne', mul_comm, ← eq_div_iff hc_pos.ne', ← pcaHalfWidth_def,
    abs_eq (pcaHalfWidth_pos hCross hh).le, pcaRootLower_def, pcaRootUpper_def]
  constructor <;> rintro (h₁ | h₂) <;> [right; left; right; left] <;> linarith

/-- Constant coefficient `pcaQuadC` in 2D airspace expressed via `cross2D`. -/
theorem pcaQuadC_eq_cross2D_sq_div {fA fB : Flight2D} (hV : fA.velocity ≠ fB.velocity) :
    pcaQuadC fA fB =
      (cross2D (relVelocity fA fB) (fA.initialPos - fB.initialPos)) ^ 2 /
        ‖relVelocity fA fB‖ ^ 2 := by
  have h0 := minSeparationSq_eq_cross2D_sq_div hV 0
  rw [minSeparationSq_eq_quadratic] at h0
  simpa using h0

/-- Leading coefficient `pcaQuadA` in 2D airspace equals
`(cross2D fA.velocity fB.velocity)^2 / ‖relVelocity fA fB‖^2`. -/
theorem pcaQuadA_eq_cross2D_sq_div {fA fB : Flight2D} (hV : fA.velocity ≠ fB.velocity) :
    pcaQuadA fA fB = (cross2D fA.velocity fB.velocity) ^ 2 / ‖relVelocity fA fB‖ ^ 2 := by
  have hne : ‖relVelocity fA fB‖ ^ 2 ≠ 0 := (norm_relVelocity_sq_pos hV).ne'
  rw [pcaQuadA_def, sub_div' hne, mul_comm (‖fA.velocity‖ ^ 2),
    norm_sq_mul_norm_sq_sub_inner_sq_eq_cross2D_sq]
  have hcross : cross2D (relVelocity fA fB) fA.velocity = cross2D fA.velocity fB.velocity := by
    simp only [cross2D_def, relVelocity_def, PiLp.sub_apply]; ring
  rw [hcross]

/-- In 2D airspace with distinct velocities, `0 < pcaQuadA` iff the velocities are non-collinear.
-/
theorem pcaQuadA_pos_iff {fA fB : Flight2D} (hV : fA.velocity ≠ fB.velocity) :
    0 < pcaQuadA fA fB ↔ cross2D fA.velocity fB.velocity ≠ 0 := by
  rw [pcaQuadA_eq_cross2D_sq_div hV, div_pos_iff_of_pos_right (norm_relVelocity_sq_pos hV),
    sq_pos_iff]

/-- Linear coefficient `pcaQuadB` in 2D airspace expressed via `cross2D`. -/
theorem pcaQuadB_eq_cross2D_div {fA fB : Flight2D} (hV : fA.velocity ≠ fB.velocity) :
    pcaQuadB fA fB =
      2 * cross2D (relVelocity fA fB) (fA.initialPos - fB.initialPos) *
        cross2D fA.velocity fB.velocity / ‖relVelocity fA fB‖ ^ 2 := by
  have h1 := minSeparationSq_eq_cross2D_sq_div hV 1
  have hm1 := minSeparationSq_eq_cross2D_sq_div hV (-1)
  rw [minSeparationSq_eq_quadratic] at h1 hm1
  have hsub :
      (pcaQuadA fA fB * 1 ^ 2 + pcaQuadB fA fB * 1 + pcaQuadC fA fB) -
        (pcaQuadA fA fB * (-1) ^ 2 + pcaQuadB fA fB * (-1) + pcaQuadC fA fB) =
      (cross2D (relVelocity fA fB) (fA.initialPos - fB.initialPos) +
          1 * cross2D fA.velocity fB.velocity) ^ 2 / ‖relVelocity fA fB‖ ^ 2 -
        (cross2D (relVelocity fA fB) (fA.initialPos - fB.initialPos) +
          (-1) * cross2D fA.velocity fB.velocity) ^ 2 / ‖relVelocity fA fB‖ ^ 2 := by
    rw [h1, hm1]
  have h2B : 2 * pcaQuadB fA fB =
      4 * cross2D (relVelocity fA fB) (fA.initialPos - fB.initialPos) *
        cross2D fA.velocity fB.velocity / ‖relVelocity fA fB‖ ^ 2 := by
    calc
      2 * pcaQuadB fA fB =
          (pcaQuadA fA fB * 1 ^ 2 + pcaQuadB fA fB * 1 + pcaQuadC fA fB) -
            (pcaQuadA fA fB * (-1) ^ 2 + pcaQuadB fA fB * (-1) + pcaQuadC fA fB) := by ring
      _ = (cross2D (relVelocity fA fB) (fA.initialPos - fB.initialPos) +
            1 * cross2D fA.velocity fB.velocity) ^ 2 / ‖relVelocity fA fB‖ ^ 2 -
          (cross2D (relVelocity fA fB) (fA.initialPos - fB.initialPos) +
            (-1) * cross2D fA.velocity fB.velocity) ^ 2 / ‖relVelocity fA fB‖ ^ 2 := hsub
      _ = 4 * cross2D (relVelocity fA fB) (fA.initialPos - fB.initialPos) *
            cross2D fA.velocity fB.velocity / ‖relVelocity fA fB‖ ^ 2 := by ring
  calc
    pcaQuadB fA fB = (2 * pcaQuadB fA fB) / 2 := by ring
    _ = (4 * cross2D (relVelocity fA fB) (fA.initialPos - fB.initialPos) *
          cross2D fA.velocity fB.velocity / ‖relVelocity fA fB‖ ^ 2) / 2 := by rw [h2B]
    _ = 2 * cross2D (relVelocity fA fB) (fA.initialPos - fB.initialPos) *
          cross2D fA.velocity fB.velocity / ‖relVelocity fA fB‖ ^ 2 := by ring

/-- Discriminant of the 2D quadratic minimum-separation equation `minSeparationSq = h^2`. -/
theorem pcaQuad_discriminant_eq {fA fB : Flight2D} (hV : fA.velocity ≠ fB.velocity) (h : ℝ) :
    (pcaQuadB fA fB) ^ 2 - 4 * pcaQuadA fA fB * (pcaQuadC fA fB - h ^ 2) =
      4 * pcaQuadA fA fB * h ^ 2 := by
  rw [pcaQuadA_eq_cross2D_sq_div hV, pcaQuadB_eq_cross2D_div hV, pcaQuadC_eq_cross2D_sq_div hV]
  ring

/-- Lower delay root `pcaRootLower` expressed via the standard quadratic root formula. -/
theorem pcaRootLower_eq_quadratic_formula {fA fB : Flight2D} {h : ℝ}
    (hCross : cross2D fA.velocity fB.velocity ≠ 0) (hh : 0 ≤ h) :
    pcaRootLower fA fB h =
      (-pcaQuadB fA fB -
        Real.sqrt ((pcaQuadB fA fB) ^ 2 - 4 * pcaQuadA fA fB * (pcaQuadC fA fB - h ^ 2))) /
          (2 * pcaQuadA fA fB) := by
  have hV : fA.velocity ≠ fB.velocity := ne_of_cross2D_ne_zero hCross
  have hU_pos : 0 < ‖relVelocity fA fB‖ :=
    norm_pos_iff.mpr ((relVelocity_eq_zero_iff fA fB).not.mpr hV)
  have hsqrt :
      Real.sqrt ((pcaQuadB fA fB) ^ 2 - 4 * pcaQuadA fA fB * (pcaQuadC fA fB - h ^ 2)) =
        2 * h * |cross2D fA.velocity fB.velocity| / ‖relVelocity fA fB‖ := by
    rw [pcaQuad_discriminant_eq hV h, pcaQuadA_eq_cross2D_sq_div hV]
    have hrewrite :
        4 * ((cross2D fA.velocity fB.velocity) ^ 2 / ‖relVelocity fA fB‖ ^ 2) * h ^ 2 =
          (2 * h * |cross2D fA.velocity fB.velocity| / ‖relVelocity fA fB‖) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, sq_abs]; ring
    rw [hrewrite, Real.sqrt_sq
      (div_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) hU_pos.le)]
  rw [hsqrt, pcaQuadA_eq_cross2D_sq_div hV, pcaQuadB_eq_cross2D_div hV,
    pcaRootLower_def, pcaCenterDelay_def, pcaHalfWidth_def]
  have hneU : ‖relVelocity fA fB‖ ≠ 0 := hU_pos.ne'
  have hneC : |cross2D fA.velocity fB.velocity| ≠ 0 := (abs_pos.mpr hCross).ne'
  field_simp [hneU, hneC, hCross]
  ring_nf
  rw [sq_abs]

/-- Upper delay root `pcaRootUpper` expressed via the standard quadratic root formula. -/
theorem pcaRootUpper_eq_quadratic_formula {fA fB : Flight2D} {h : ℝ}
    (hCross : cross2D fA.velocity fB.velocity ≠ 0) (hh : 0 ≤ h) :
    pcaRootUpper fA fB h =
      (-pcaQuadB fA fB +
        Real.sqrt ((pcaQuadB fA fB) ^ 2 - 4 * pcaQuadA fA fB * (pcaQuadC fA fB - h ^ 2))) /
          (2 * pcaQuadA fA fB) := by
  have hV : fA.velocity ≠ fB.velocity := ne_of_cross2D_ne_zero hCross
  have hU_pos : 0 < ‖relVelocity fA fB‖ :=
    norm_pos_iff.mpr ((relVelocity_eq_zero_iff fA fB).not.mpr hV)
  have hsqrt :
      Real.sqrt ((pcaQuadB fA fB) ^ 2 - 4 * pcaQuadA fA fB * (pcaQuadC fA fB - h ^ 2)) =
        2 * h * |cross2D fA.velocity fB.velocity| / ‖relVelocity fA fB‖ := by
    rw [pcaQuad_discriminant_eq hV h, pcaQuadA_eq_cross2D_sq_div hV]
    have hrewrite :
        4 * ((cross2D fA.velocity fB.velocity) ^ 2 / ‖relVelocity fA fB‖ ^ 2) * h ^ 2 =
          (2 * h * |cross2D fA.velocity fB.velocity| / ‖relVelocity fA fB‖) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, sq_abs]; ring
    rw [hrewrite, Real.sqrt_sq
      (div_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) hU_pos.le)]
  rw [hsqrt, pcaQuadA_eq_cross2D_sq_div hV, pcaQuadB_eq_cross2D_div hV,
    pcaRootUpper_def, pcaCenterDelay_def, pcaHalfWidth_def]
  have hneU : ‖relVelocity fA fB‖ ≠ 0 := hU_pos.ne'
  have hneC : |cross2D fA.velocity fB.velocity| ≠ 0 := (abs_pos.mpr hCross).ne'
  field_simp [hneU, hneC, hCross]
  ring_nf
  rw [sq_abs]

/-- Degenerate collinear-velocity case (`cross2D fA.velocity fB.velocity = 0` with distinct
velocities): `minSeparationSq` is independent of departure delay $t_d$. -/
theorem minSeparationSq_of_cross2D_eq_zero {fA fB : Flight2D} (hV : fA.velocity ≠ fB.velocity)
    (hCol : cross2D fA.velocity fB.velocity = 0) (td : ℝ) :
    minSeparationSq fA fB td =
      (cross2D (relVelocity fA fB) (fA.initialPos - fB.initialPos)) ^ 2 /
        ‖relVelocity fA fB‖ ^ 2 := by
  rw [minSeparationSq_eq_cross2D_sq_div hV td, hCol, mul_zero, add_zero]

/-- When 2D velocities are distinct and collinear, pairwise conflict avoidance is independent of the
departure delay $t_d$. -/
theorem isPairwiseConflictFree_iff_of_cross2D_eq_zero {fA fB : Flight2D} {h : ℝ}
    (hV : fA.velocity ≠ fB.velocity) (hCol : cross2D fA.velocity fB.velocity = 0) (hh : 0 ≤ h)
    (td : ℝ) :
    IsPairwiseConflictFree fA fB h td ↔
      h ^ 2 ≤ (cross2D (relVelocity fA fB) (fA.initialPos - fB.initialPos)) ^ 2 /
        ‖relVelocity fA fB‖ ^ 2 := by
  rw [isPairwiseConflictFree_iff_minSeparationSq hV hh,
    minSeparationSq_of_cross2D_eq_zero hV hCol td]

/-- Buffer violation $\|\vec{R}(t)\| < h$ occurs iff `td ∈ pcaConflictInterval fA fB h`. -/
theorem exists_norm_relPosition_lt_iff_mem_pcaConflictInterval {fA fB : Flight2D} {h td : ℝ}
    (hCross : cross2D fA.velocity fB.velocity ≠ 0) (hh : 0 < h) :
    (∃ t : ℝ, ‖relPosition fA fB td t‖ < h) ↔ td ∈ pcaConflictInterval fA fB h := by
  have hV : fA.velocity ≠ fB.velocity := ne_of_cross2D_ne_zero hCross
  have hU_pos : 0 < ‖relVelocity fA fB‖ :=
    norm_pos_iff.mpr ((relVelocity_eq_zero_iff fA fB).not.mpr hV)
  have hc_pos : 0 < |cross2D fA.velocity fB.velocity| := abs_pos.mpr hCross
  have hnot : (∃ t : ℝ, ‖relPosition fA fB td t‖ < h) ↔ ¬ IsPairwiseConflictFree fA fB h td := by
    rw [isPairwiseConflictFree_iff_relPosition]; push Not; rfl
  rw [hnot, isPairwiseConflictFree_iff_minSeparationSq hV hh.le, not_le,
    minSeparationSq_eq_abs_sub_center_sq hCross td]
  have hlhs : 0 ≤ |cross2D fA.velocity fB.velocity| * |td - pcaCenterDelay fA fB| /
      ‖relVelocity fA fB‖ := div_nonneg (mul_nonneg hc_pos.le (abs_nonneg _)) hU_pos.le
  rw [sq_lt_sq₀ hlhs hh.le, div_lt_iff₀ hU_pos, mul_comm, ← lt_div_iff₀ hc_pos,
    ← pcaHalfWidth_def, abs_lt, mem_pcaConflictInterval_iff, pcaRootLower_def, pcaRootUpper_def]
  constructor <;> intro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Pairwise conflict avoidance holds at delay $t_d$ iff `td ∉ pcaConflictInterval fA fB h`. -/
theorem isPairwiseConflictFree_iff_notMem_pcaConflictInterval {fA fB : Flight2D} {h td : ℝ}
    (hCross : cross2D fA.velocity fB.velocity ≠ 0) (hh : 0 < h) :
    IsPairwiseConflictFree fA fB h td ↔ td ∉ pcaConflictInterval fA fB h := by
  rw [← exists_norm_relPosition_lt_iff_mem_pcaConflictInterval hCross hh,
    isPairwiseConflictFree_iff_relPosition]
  push Not; rfl

/-- At the lower delay root `pcaRootLower`, the two flights are pairwise conflict-free. -/
theorem isPairwiseConflictFree_pcaRootLower {fA fB : Flight2D} {h : ℝ}
    (hCross : cross2D fA.velocity fB.velocity ≠ 0) (hh : 0 < h) :
    IsPairwiseConflictFree fA fB h (pcaRootLower fA fB h) := by
  rw [isPairwiseConflictFree_iff_notMem_pcaConflictInterval hCross hh, mem_pcaConflictInterval_iff]
  intro ⟨hlt, _⟩; exact lt_irrefl _ hlt

/-- At the upper delay root `pcaRootUpper`, the two flights are pairwise conflict-free. -/
theorem isPairwiseConflictFree_pcaRootUpper {fA fB : Flight2D} {h : ℝ}
    (hCross : cross2D fA.velocity fB.velocity ≠ 0) (hh : 0 < h) :
    IsPairwiseConflictFree fA fB h (pcaRootUpper fA fB h) := by
  rw [isPairwiseConflictFree_iff_notMem_pcaConflictInterval hCross hh, mem_pcaConflictInterval_iff]
  intro ⟨_, hlt⟩; exact lt_irrefl _ hlt

/-- At `pcaRootLower`, the closest-approach separation distance equals $h$. -/
theorem norm_closestApproach_pcaRootLower {fA fB : Flight2D} {h : ℝ}
    (hCross : cross2D fA.velocity fB.velocity ≠ 0) (hh : 0 < h) :
    ‖relPosition fA fB (pcaRootLower fA fB h)
        (closestApproachTime fA fB (pcaRootLower fA fB h))‖ = h := by
  have hsq : ‖relPosition fA fB (pcaRootLower fA fB h)
        (closestApproachTime fA fB (pcaRootLower fA fB h))‖ ^ 2 = h ^ 2 := by
    rw [norm_relPosition_closestApproachTime_sq (ne_of_cross2D_ne_zero hCross),
      minSeparationSq_eq_sq_iff_pcaRoots hCross hh]; exact Or.inl rfl
  exact (sq_eq_sq₀ (norm_nonneg _) hh.le).mp hsq

/-- At `pcaRootUpper`, the closest-approach separation distance equals $h$. -/
theorem norm_closestApproach_pcaRootUpper {fA fB : Flight2D} {h : ℝ}
    (hCross : cross2D fA.velocity fB.velocity ≠ 0) (hh : 0 < h) :
    ‖relPosition fA fB (pcaRootUpper fA fB h)
        (closestApproachTime fA fB (pcaRootUpper fA fB h))‖ = h := by
  have hsq : ‖relPosition fA fB (pcaRootUpper fA fB h)
        (closestApproachTime fA fB (pcaRootUpper fA fB h))‖ ^ 2 = h ^ 2 := by
    rw [norm_relPosition_closestApproachTime_sq (ne_of_cross2D_ne_zero hCross),
      minSeparationSq_eq_sq_iff_pcaRoots hCross hh]; exact Or.inr rfl
  exact (sq_eq_sq₀ (norm_nonneg _) hh.le).mp hsq

/-- Tangential buffer passage at both boundary roots: conflict-free trajectory, closest-approach
distance equal to $h$, and orthogonal relative velocity at closest approach. -/
theorem tangential_passage_at_pcaRoots {fA fB : Flight2D} {h td : ℝ}
    (hCross : cross2D fA.velocity fB.velocity ≠ 0) (hh : 0 < h)
    (hRoot : td = pcaRootLower fA fB h ∨ td = pcaRootUpper fA fB h) :
    IsPairwiseConflictFree fA fB h td ∧
      ‖relPosition fA fB td (closestApproachTime fA fB td)‖ = h ∧
      ⟪relVelocity fA fB, relPosition fA fB td (closestApproachTime fA fB td)⟫_ℝ = 0 := by
  have hV : fA.velocity ≠ fB.velocity := ne_of_cross2D_ne_zero hCross
  rcases hRoot with rfl | rfl
  · exact ⟨isPairwiseConflictFree_pcaRootLower hCross hh,
      norm_closestApproach_pcaRootLower hCross hh,
      inner_relVelocity_relPosition_closestApproachTime hV _⟩
  · exact ⟨isPairwiseConflictFree_pcaRootUpper hCross hh,
      norm_closestApproach_pcaRootUpper hCross hh,
      inner_relVelocity_relPosition_closestApproachTime hV _⟩

/-- At `pcaCenterDelay`, the two flights collide exactly at `closestApproachTime`. -/
theorem relPosition_pcaCenterDelay_closestApproachTime_eq_zero {fA fB : Flight2D}
    (hCross : cross2D fA.velocity fB.velocity ≠ 0) :
    relPosition fA fB (pcaCenterDelay fA fB)
      (closestApproachTime fA fB (pcaCenterDelay fA fB)) = 0 := by
  have hV : fA.velocity ≠ fB.velocity := ne_of_cross2D_ne_zero hCross
  rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_relPosition_closestApproachTime_sq hV,
    minSeparationSq_eq_abs_sub_center_sq hCross, sub_self, abs_zero, mul_zero, zero_div,
      zero_pow two_ne_zero]

private theorem relPosition_closestApproachTime_shift (fA fB : Flight2D) (td delta : ℝ) :
    relPosition fA fB (td + delta) (closestApproachTime fA fB (td + delta)) =
      relPosition fA fB td (closestApproachTime fA fB td) +
        delta • (fA.velocity -
          (⟪relVelocity fA fB, fA.velocity⟫_ℝ / ‖relVelocity fA fB‖ ^ 2) • relVelocity fA fB) := by
  rw [relPosition_eq_relVelocity_smul_add_relStartPos,
    relPosition_eq_relVelocity_smul_add_relStartPos,
    closestApproachTime_def, closestApproachTime_def, relStartPos_eq, relStartPos_eq]
  have hcoeff :
      -⟪relVelocity fA fB, fA.initialPos - fB.initialPos + (td + delta) • fA.velocity⟫_ℝ /
          ‖relVelocity fA fB‖ ^ 2 =
        -⟪relVelocity fA fB, fA.initialPos - fB.initialPos + td • fA.velocity⟫_ℝ /
            ‖relVelocity fA fB‖ ^ 2 -
          delta * (⟪relVelocity fA fB, fA.velocity⟫_ℝ / ‖relVelocity fA fB‖ ^ 2) := by
    rw [inner_add_right, inner_smul_right, inner_add_right, inner_smul_right]
    ring
  rw [hcoeff, sub_smul, add_smul, smul_sub, smul_smul]
  abel

/-- Figure 2 antipodal tangency: at `pcaRootUpper` vs `pcaRootLower`, the closest-approach relative
position vectors are exact negatives of one another. -/
theorem relPosition_closestApproachTime_pcaRootUpper_eq_neg_pcaRootLower {fA fB : Flight2D}
    (hCross : cross2D fA.velocity fB.velocity ≠ 0) (h : ℝ) :
    relPosition fA fB (pcaRootUpper fA fB h)
        (closestApproachTime fA fB (pcaRootUpper fA fB h)) =
      -relPosition fA fB (pcaRootLower fA fB h)
        (closestApproachTime fA fB (pcaRootLower fA fB h)) := by
  have hcol := relPosition_pcaCenterDelay_closestApproachTime_eq_zero hCross
  have hup : pcaRootUpper fA fB h = pcaCenterDelay fA fB + pcaHalfWidth fA fB h :=
    pcaRootUpper_def fA fB h
  have hlo : pcaRootLower fA fB h = pcaCenterDelay fA fB + (-pcaHalfWidth fA fB h) := by
    rw [pcaRootLower_def, sub_eq_add_neg]
  rw [hup, hlo, relPosition_closestApproachTime_shift, relPosition_closestApproachTime_shift,
    hcol, zero_add, zero_add, neg_smul, neg_neg]

/-- Figure 2 spatial separation along flight $A$'s trajectory between the delayed starts at
`pcaRootUpper` and `pcaRootLower`. -/
theorem delayedStartPos_pcaRootUpper_sub_pcaRootLower (fA fB : Flight2D) (h : ℝ) :
    fA.delayedStartPos (pcaRootUpper fA fB h) - fA.delayedStartPos (pcaRootLower fA fB h) =
      (2 * pcaHalfWidth fA fB h) • fA.velocity := by
  rw [Flight.delayedStartPos_def, Flight.delayedStartPos_def, pcaRootUpper_def, pcaRootLower_def]
  have hsub :
      (pcaCenterDelay fA fB + pcaHalfWidth fA fB h) • fA.velocity -
        (pcaCenterDelay fA fB - pcaHalfWidth fA fB h) • fA.velocity =
      (2 * pcaHalfWidth fA fB h) • fA.velocity := by
    rw [← sub_smul]
    congr 1
    ring
  rw [add_sub_add_left_eq_sub, hsub]

private theorem cross2D_errataFlights_velocity :
    cross2D errataFlightA.velocity errataFlightB.velocity = 1 := by
  rw [errataFlightA_def, errataFlightB_def, cross2D_vec2]; norm_num

private theorem pcaCenterDelay_errataFlights :
    pcaCenterDelay errataFlightA errataFlightB = 9 / 2 := by
  have hdiff : errataFlightA.initialPos - errataFlightB.initialPos = vec2 (-10) 10 := by
    rw [errataFlightA_def, errataFlightB_def, vec2_sub]; congr 1 <;> norm_num
  rw [pcaCenterDelay_def, cross2D_errataFlights_velocity, relVelocity_errataFlights, hdiff,
    cross2D_vec2]; norm_num

private theorem pcaHalfWidth_errataFlights_lt :
    pcaHalfWidth errataFlightA errataFlightB errataBufferH < 9 / 4 := by
  rw [pcaHalfWidth_def, cross2D_errataFlights_velocity, errataBufferH_def, abs_one, div_one]
  have hsq : ‖relVelocity errataFlightA errataFlightB‖ ^ 2 < (3 / 2 : ℝ) ^ 2 := by
    rw [relVelocity_errataFlights, norm_sq_vec2]; norm_num
  linarith [(sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp hsq]

/-- Lower delay root of the benchmark flight pair is strictly positive. -/
theorem pcaRootLower_errataFlights_pos :
    0 < pcaRootLower errataFlightA errataFlightB errataBufferH := by
  rw [pcaRootLower_def, pcaCenterDelay_errataFlights]; linarith [pcaHalfWidth_errataFlights_lt]

/-- Upper delay root of the benchmark flight pair is strictly positive. -/
theorem pcaRootUpper_errataFlights_pos :
    0 < pcaRootUpper errataFlightA errataFlightB errataBufferH := by
  have hCross : cross2D errataFlightA.velocity errataFlightB.velocity ≠ 0 := by
    rw [cross2D_errataFlights_velocity]; norm_num
  have hh : 0 < errataBufferH := by rw [errataBufferH_def]; norm_num
  exact pcaRootLower_errataFlights_pos.trans (pcaRootLower_lt_pcaRootUpper hCross hh)

/-- Across `[pcaRootLower, pcaRootUpper]` of the benchmark pair, $t_{\min} > 0$. -/
theorem closestApproachTime_errataFlights_pos_of_mem_Icc {td : ℝ}
    (htd : td ∈ Set.Icc (pcaRootLower errataFlightA errataFlightB errataBufferH)
      (pcaRootUpper errataFlightA errataFlightB errataBufferH)) :
    0 < closestApproachTime errataFlightA errataFlightB td := by
  have hupp : td < 27 / 4 := by
    have hle : td ≤ pcaRootUpper errataFlightA errataFlightB errataBufferH := htd.2
    rw [pcaRootUpper_def, pcaCenterDelay_errataFlights] at hle
    linarith [pcaHalfWidth_errataFlights_lt]
  rw [closestApproachTime_def, relVelocity_errataFlights, relStartPos_errataFlights td,
    inner_vec2, norm_sq_vec2]
  exact div_pos (by linarith) (by norm_num)

/-- Departure-order reversal symmetry: `(fB, fA)` at $t_d$ is conflict-free iff `(fA, fB)` at
$-t_d$ is conflict-free. -/
theorem isPairwiseConflictFree_swap_iff_neg {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (fA fB : Flight E) (h td : ℝ) :
    IsPairwiseConflictFree fB fA h td ↔ IsPairwiseConflictFree fA fB h (-td) := by
  simp only [isPairwiseConflictFree_iff]
  refine ⟨fun hBA s ↦ ?_, fun hAB t ↦ ?_⟩
  · have ht := hBA (s - td)
    rw [sub_add_cancel s td, norm_sub_rev] at ht; simpa [sub_eq_add_neg] using ht
  · have hs := hAB (t + td)
    have hadd : t + td + -td = t := by ring
    rw [hadd, norm_sub_rev] at hs; exact hs

/-- Swapping the two 2D flights negates `pcaCenterDelay`. -/
theorem pcaCenterDelay_swap (fA fB : Flight2D) :
    pcaCenterDelay fB fA = -pcaCenterDelay fA fB := by
  rw [pcaCenterDelay_def, pcaCenterDelay_def, cross2D_antisymm fB.velocity fA.velocity]
  have hnum : cross2D (relVelocity fB fA) (fB.initialPos - fA.initialPos) =
      cross2D (relVelocity fA fB) (fA.initialPos - fB.initialPos) := by
    simp only [cross2D_def, relVelocity_def, PiLp.sub_apply]; ring
  rw [hnum, div_neg]

/-- Swapping the two 2D flights leaves `pcaHalfWidth` invariant. -/
theorem pcaHalfWidth_swap (fA fB : Flight2D) (h : ℝ) :
    pcaHalfWidth fB fA h = pcaHalfWidth fA fB h := by
  rw [pcaHalfWidth_def, pcaHalfWidth_def, relVelocity_swap, norm_neg,
    cross2D_antisymm fB.velocity fA.velocity, abs_neg]

/-- Under departure-order reversal, `pcaRootLower fB fA h = -pcaRootUpper fA fB h`. -/
theorem pcaRootLower_swap (fA fB : Flight2D) (h : ℝ) :
    pcaRootLower fB fA h = -pcaRootUpper fA fB h := by
  rw [pcaRootLower_def, pcaRootUpper_def, pcaCenterDelay_swap, pcaHalfWidth_swap]; ring

/-- Under departure-order reversal, `pcaRootUpper fB fA h = -pcaRootLower fA fB h`. -/
theorem pcaRootUpper_swap (fA fB : Flight2D) (h : ℝ) :
    pcaRootUpper fB fA h = -pcaRootLower fA fB h := by
  rw [pcaRootUpper_def, pcaRootLower_def, pcaCenterDelay_swap, pcaHalfWidth_swap]; ring

/-- `td ∈ pcaConflictInterval fB fA h` iff `-td ∈ pcaConflictInterval fA fB h`. -/
theorem mem_pcaConflictInterval_swap_iff (fA fB : Flight2D) (h td : ℝ) :
    td ∈ pcaConflictInterval fB fA h ↔ -td ∈ pcaConflictInterval fA fB h := by
  rw [mem_pcaConflictInterval_iff, mem_pcaConflictInterval_iff,
    pcaRootLower_swap fA fB h, pcaRootUpper_swap fA fB h]
  constructor <;> intro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

/-- When `pcaRootUpper fA fB h < 0`, reversing departure order makes `pcaRootLower fB fA h > 0`. -/
theorem pcaRootLower_swap_pos_of_pcaRootUpper_neg {fA fB : Flight2D} {h : ℝ}
    (hNeg : pcaRootUpper fA fB h < 0) : 0 < pcaRootLower fB fA h := by
  rw [pcaRootLower_swap]; linarith

end Papers.arxiv_2511_11854
