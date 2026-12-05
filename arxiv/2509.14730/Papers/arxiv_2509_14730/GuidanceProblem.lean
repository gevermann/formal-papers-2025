module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Shimane, Purnanand Elango, Avishai
   Weiss, "Multi-Vehicle Guidance for Formation Flight on Libration Point Orbits",
   arXiv:2509.14730, https://arxiv.org/abs/2509.14730v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Papers.arxiv_2509_14730.Dynamics

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Baseline Trajectory Kinematics and Multi-Vehicle Guidance Problem Formulation

This module formalizes the baseline trajectory orbital kinematics (specific angular momentum,
radial velocity, and osculating true anomaly), ellipsoidal terminal targeting constraints,
inter-vehicle index pair sets and cumulative $\Delta v$ fuel cost, and the multiple-shooting
Multi-Vehicle Guidance Problem (MVGP) formulations across unconstrained, nodal, continuous-time,
and hierarchical separation regimes under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_14730.GuidanceProblem.specificAngularMomentum`,
  `Papers.arxiv_2509_14730.GuidanceProblem.radialVelocity`,
  `Papers.arxiv_2509_14730.GuidanceProblem.osculatingTrueAnomaly`,
  `Papers.arxiv_2509_14730.GuidanceProblem.osculatingTrueAnomaly_mem_Ioc`,
  `Papers.arxiv_2509_14730.GuidanceProblem.circular_orbit_radial_balance`: baseline osculating
  true anomaly and periapsis, apoapsis, and circular-orbit characterizations.
- `Papers.arxiv_2509_14730.GuidanceProblem.InTargetEllipsoid`: ellipsoidal terminal position
  and post-maneuver velocity targeting constraint.
- `Papers.arxiv_2509_14730.GuidanceProblem.distinctPairs`,
  `Papers.arxiv_2509_14730.GuidanceProblem.unorderedPairs`,
  `Papers.arxiv_2509_14730.GuidanceProblem.totalControlCost`: distinct and unordered spacecraft
  pair index sets of cardinalities $M(M-1)$ and $\binom{M}{2}$, and cumulative impulsive fuel
  cost.
- `Papers.arxiv_2509_14730.GuidanceProblem.MvgpInstance`,
  `Papers.arxiv_2509_14730.GuidanceProblem.MvgpInstance.IsUnconstrainedSepFeasible`,
  `Papers.arxiv_2509_14730.GuidanceProblem.MvgpInstance.IsNodalSepFeasible`,
  `Papers.arxiv_2509_14730.GuidanceProblem.MvgpInstance.IsContinuousSepFeasible`,
  `Papers.arxiv_2509_14730.GuidanceProblem.MvgpInstance.IsHierarchicalFeasible`,
  `Papers.arxiv_2509_14730.GuidanceProblem.MvgpInstance.optimalCost_unconstrained_le_nodal`,
  `Papers.arxiv_2509_14730.GuidanceProblem.MvgpInstance.optimalCost_nodal_le_continuous`,
  `Papers.arxiv_2509_14730.GuidanceProblem.MvgpInstance.optimalCost_cooperative_le_hierarchical`:
  multiple-shooting MVGP problem instance, feasibility hierarchy, separation feasibility bound,
  and optimal fuel cost monotonicity theorems.
- `GuidanceProblem.exists_twoVehicle_earthMoonSun_strictMono_mvgp_feasible`,
  `GuidanceProblem.exists_unconditional_circularKepler_twoVehicle_mvgp_feasible`:
  conditional Earth–Moon–Sun natural-trajectory instantiation and unconditional analytic circular
  Kepler two-vehicle non-degenerate witness.

## Source correspondence

- `main.tex`, Section 2.2 and Section 3.1.1 (lines 280–343):
  `specificAngularMomentum`, `radialVelocity`, `osculatingTrueAnomaly`, `IsManeuverNodeTime`,
  `InTargetEllipsoid`.
- `main.tex`, Section 3.2 (`\label{eq:MVGP}`, lines 345–416) and
  Section 6 (lines 873–875): `distinctPairs`, `unorderedPairs`, `totalControlCost`,
  `MvgpInstance`, `IsUnconstrainedSepFeasible`, `IsNodalSepFeasible`, `IsContinuousSepFeasible`,
  `IsHierarchicalFeasible`, optimal cost ordering theorems, and concrete two-vehicle
  instantiations.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2509_14730

namespace GuidanceProblem

/-! ### Baseline Trajectory Kinematics and Osculating True Anomaly -/

/-- Specific angular momentum magnitude $h = \|\boldsymbol{r} \times \boldsymbol{v}\|_2$ of a
spacecraft with position $\boldsymbol{r}$ and velocity $\boldsymbol{v}$. -/
@[expose] def specificAngularMomentum (r v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm
    (crossProduct (EuclideanSpace.equiv (Fin 3) ℝ r) (EuclideanSpace.equiv (Fin 3) ℝ v))‖

/-- Explicit formula for `specificAngularMomentum`. -/
theorem specificAngularMomentum_def (r v : EuclideanSpace ℝ (Fin 3)) :
    specificAngularMomentum r v =
      ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm
        (crossProduct (EuclideanSpace.equiv (Fin 3) ℝ r)
          (EuclideanSpace.equiv (Fin 3) ℝ v))‖ := rfl

/-- Non-negativity of the specific angular momentum magnitude. -/
theorem specificAngularMomentum_nonneg (r v : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ specificAngularMomentum r v :=
  norm_nonneg _

@[simp, grind =]
theorem specificAngularMomentum_self (r : EuclideanSpace ℝ (Fin 3)) :
    specificAngularMomentum r r = 0 := by
  simp [specificAngularMomentum]

@[simp, grind =]
theorem specificAngularMomentum_zero_left (v : EuclideanSpace ℝ (Fin 3)) :
    specificAngularMomentum 0 v = 0 := by
  simp [specificAngularMomentum]

@[simp, grind =]
theorem specificAngularMomentum_zero_right (r : EuclideanSpace ℝ (Fin 3)) :
    specificAngularMomentum r 0 = 0 := by
  simp [specificAngularMomentum]

/-- Symmetry of specific angular momentum magnitude under swapping position and velocity. -/
theorem specificAngularMomentum_comm (r v : EuclideanSpace ℝ (Fin 3)) :
    specificAngularMomentum r v = specificAngularMomentum v r := by
  rw [specificAngularMomentum, specificAngularMomentum,
    ← cross_anticomm (EuclideanSpace.equiv (Fin 3) ℝ r) (EuclideanSpace.equiv (Fin 3) ℝ v),
    map_neg, norm_neg]

/-- Lagrange's identity $h^2 = \|\boldsymbol{r}\|_2^2 \|\boldsymbol{v}\|_2^2 - \langle
\boldsymbol{r}, \boldsymbol{v}\rangle^2$ for the specific angular momentum magnitude. -/
theorem specificAngularMomentum_sq (r v : EuclideanSpace ℝ (Fin 3)) :
    specificAngularMomentum r v ^ 2 = ‖r‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ r v ^ 2 := by
  rw [specificAngularMomentum, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  have hcross : (∑ i : Fin 3,
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm
        (crossProduct (EuclideanSpace.equiv (Fin 3) ℝ r)
          (EuclideanSpace.equiv (Fin 3) ℝ v))) i ^ 2) =
      (crossProduct (EuclideanSpace.equiv (Fin 3) ℝ r) (EuclideanSpace.equiv (Fin 3) ℝ v)) ⬝ᵥ
        (crossProduct (EuclideanSpace.equiv (Fin 3) ℝ r) (EuclideanSpace.equiv (Fin 3) ℝ v)) := by
    simp [dotProduct, sq]
  have hrr : (∑ i : Fin 3, r i ^ 2) =
      (EuclideanSpace.equiv (Fin 3) ℝ r) ⬝ᵥ (EuclideanSpace.equiv (Fin 3) ℝ r) := by
    simp [dotProduct, sq]
  have hvv : (∑ i : Fin 3, v i ^ 2) =
      (EuclideanSpace.equiv (Fin 3) ℝ v) ⬝ᵥ (EuclideanSpace.equiv (Fin 3) ℝ v) := by
    simp [dotProduct, sq]
  have hrv : inner ℝ r v =
      (EuclideanSpace.equiv (Fin 3) ℝ r) ⬝ᵥ (EuclideanSpace.equiv (Fin 3) ℝ v) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  rw [hcross, hrr, hvv, hrv, cross_dot_cross,
    dotProduct_comm ((EuclideanSpace.equiv (Fin 3) ℝ) v) ((EuclideanSpace.equiv (Fin 3) ℝ) r), sq]

/-- Radial velocity component $v_r = \langle \boldsymbol{r}, \boldsymbol{v}\rangle /
\|\boldsymbol{r}\|_2$ along the position vector. -/
@[expose] def radialVelocity (r v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  inner ℝ r v / ‖r‖

/-- Explicit formula for `radialVelocity`. -/
theorem radialVelocity_def (r v : EuclideanSpace ℝ (Fin 3)) :
    radialVelocity r v = inner ℝ r v / ‖r‖ := rfl

@[simp, grind =]
theorem radialVelocity_zero_left (v : EuclideanSpace ℝ (Fin 3)) :
    radialVelocity 0 v = 0 := by
  simp [radialVelocity]

@[simp, grind =]
theorem radialVelocity_zero_right (r : EuclideanSpace ℝ (Fin 3)) :
    radialVelocity r 0 = 0 := by
  simp [radialVelocity]

/-- Orthogonal position and velocity vectors have zero radial velocity. -/
theorem radialVelocity_eq_zero_of_inner_eq_zero {r v : EuclideanSpace ℝ (Fin 3)}
    (h : inner ℝ r v = 0) :
    radialVelocity r v = 0 := by
  simp [radialVelocity, h]

/-- Osculating true anomaly
$\theta = \mathrm{atan2}(h v_r, h^2 / \|\boldsymbol{r}\|_2 - \mu) =
\arg\!\left((h^2 / \|\boldsymbol{r}\|_2 - \mu) + (h v_r) i\right)$ with respect to a central
body of gravitational parameter $\mu$. -/
@[expose] def osculatingTrueAnomaly (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Complex.arg
    ((specificAngularMomentum r v ^ 2 / ‖r‖ - μ : ℝ) +
      (specificAngularMomentum r v * radialVelocity r v : ℝ) * Complex.I)

/-- Explicit formula for `osculatingTrueAnomaly`. -/
theorem osculatingTrueAnomaly_def (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    osculatingTrueAnomaly μ r v =
      Complex.arg
        ((specificAngularMomentum r v ^ 2 / ‖r‖ - μ : ℝ) +
          (specificAngularMomentum r v * radialVelocity r v : ℝ) * Complex.I) := rfl

/-- The osculating true anomaly always lies in the half-open principal interval $(-\pi, \pi]$. -/
theorem osculatingTrueAnomaly_mem_Ioc (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    osculatingTrueAnomaly μ r v ∈ Set.Ioc (-Real.pi) Real.pi :=
  ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

/-- At periapsis ($v_r = 0$ and specific momentum excess $h^2 / \|\boldsymbol{r}\|_2 > \mu$),
the osculating true anomaly equals $0$. -/
theorem osculatingTrueAnomaly_eq_zero_of_periapsis {μ : ℝ} {r v : EuclideanSpace ℝ (Fin 3)}
    (hvr : radialVelocity r v = 0) (hperi : μ < specificAngularMomentum r v ^ 2 / ‖r‖) :
    osculatingTrueAnomaly μ r v = 0 := by
  rw [osculatingTrueAnomaly_def, hvr, mul_zero, Complex.ofReal_zero, zero_mul, add_zero]
  exact Complex.arg_ofReal_of_nonneg (sub_nonneg.2 hperi.le)

/-- At apoapsis ($v_r = 0$ and $h^2 / \|\boldsymbol{r}\|_2 < \mu$), the osculating true anomaly
equals $\pi$. -/
theorem osculatingTrueAnomaly_eq_pi_of_apoapsis {μ : ℝ} {r v : EuclideanSpace ℝ (Fin 3)}
    (hvr : radialVelocity r v = 0) (hapo : specificAngularMomentum r v ^ 2 / ‖r‖ < μ) :
    osculatingTrueAnomaly μ r v = Real.pi := by
  rw [osculatingTrueAnomaly_def, hvr, mul_zero, Complex.ofReal_zero, zero_mul, add_zero]
  exact Complex.arg_ofReal_of_neg (sub_neg.2 hapo)

/-- Circular-orbit balance identity: if $\|\boldsymbol{r}\|_2 \|\boldsymbol{v}\|_2^2 = \mu$ and
$\langle \boldsymbol{r}, \boldsymbol{v}\rangle = 0$, then $h^2 / \|\boldsymbol{r}\|_2 - \mu = 0$
and $v_r = 0$. -/
theorem circular_orbit_radial_balance {μ : ℝ} {r v : EuclideanSpace ℝ (Fin 3)}
    (hcirc : ‖r‖ * ‖v‖ ^ 2 = μ) (horth : inner ℝ r v = 0) :
    specificAngularMomentum r v ^ 2 / ‖r‖ - μ = 0 ∧ radialVelocity r v = 0 := by
  refine ⟨?_, radialVelocity_eq_zero_of_inner_eq_zero horth⟩
  have hsq : specificAngularMomentum r v ^ 2 = ‖r‖ * μ := by
    rw [specificAngularMomentum_sq, horth]
    calc ‖r‖ ^ 2 * ‖v‖ ^ 2 - 0 ^ 2 = ‖r‖ * (‖r‖ * ‖v‖ ^ 2) := by ring
      _ = ‖r‖ * μ := by rw [hcirc]
  rw [hsq]
  by_cases hr : ‖r‖ = 0
  · have hμ : μ = 0 := by rw [← hcirc, hr, zero_mul]
    simp [hr, hμ]
  · rw [mul_div_cancel_left₀ _ hr, sub_self]

/-- On a circular Keplerian state ($\|\boldsymbol{r}\|_2 \|\boldsymbol{v}\|_2^2 = \mu$ and
$\langle \boldsymbol{r}, \boldsymbol{v}\rangle = 0$), the osculating true anomaly equals $0$. -/
theorem osculatingTrueAnomaly_eq_zero_of_circular {μ : ℝ} {r v : EuclideanSpace ℝ (Fin 3)}
    (hcirc : ‖r‖ * ‖v‖ ^ 2 = μ) (horth : inner ℝ r v = 0) :
    osculatingTrueAnomaly μ r v = 0 := by
  rcases circular_orbit_radial_balance hcirc horth with ⟨hbal, hvr⟩
  rw [osculatingTrueAnomaly_def, hvr, mul_zero, hbal, Complex.ofReal_zero, zero_mul, add_zero]
  exact Complex.arg_zero

/-- Predicate asserting that epoch $t$ is a valid station-keeping maneuver node time for baseline
trajectory $\boldsymbol{x}_{\mathrm{bsln}}$ at target osculating true anomaly
$\theta_{\mathrm{man}}$. -/
@[expose] def IsManeuverNodeTime (μ : ℝ) (xBsln : ℝ → Dynamics.SpacecraftState)
    (θMan t : ℝ) : Prop :=
  osculatingTrueAnomaly μ (xBsln t).1 (xBsln t).2 = θMan

/-- Explicit formula for `IsManeuverNodeTime`. -/
theorem isManeuverNodeTime_def (μ : ℝ) (xBsln : ℝ → Dynamics.SpacecraftState) (θMan t : ℝ) :
    IsManeuverNodeTime μ xBsln θMan t =
      (osculatingTrueAnomaly μ (xBsln t).1 (xBsln t).2 = θMan) := rfl

@[simp, grind =]
theorem isManeuverNodeTime_iff (μ : ℝ) (xBsln : ℝ → Dynamics.SpacecraftState) (θMan t : ℝ) :
    IsManeuverNodeTime μ xBsln θMan t ↔
      osculatingTrueAnomaly μ (xBsln t).1 (xBsln t).2 = θMan := Iff.rfl

/-! ### Ellipsoidal Terminal Targeting Constraint -/

/-- Ellipsoidal terminal targeting constraint requiring position error $\|\boldsymbol{r} -
\boldsymbol{r}_{\mathrm{ref}}\|_2 \leq \epsilon_r$ and post-impulse velocity error
$\|\boldsymbol{v} + \boldsymbol{u} - \boldsymbol{v}_{\mathrm{ref}}\|_2 \leq \epsilon_v$. -/
@[expose] def InTargetEllipsoid (xRef x : Dynamics.SpacecraftState)
    (u : EuclideanSpace ℝ (Fin 3)) (εr εv : ℝ) : Prop :=
  ‖x.1 - xRef.1‖ ≤ εr ∧ ‖x.2 + u - xRef.2‖ ≤ εv

/-- Explicit formula for `InTargetEllipsoid`. -/
theorem inTargetEllipsoid_def (xRef x : Dynamics.SpacecraftState) (u : EuclideanSpace ℝ (Fin 3))
    (εr εv : ℝ) :
    InTargetEllipsoid xRef x u εr εv = (‖x.1 - xRef.1‖ ≤ εr ∧ ‖x.2 + u - xRef.2‖ ≤ εv) := rfl

@[simp, grind =]
theorem inTargetEllipsoid_iff (xRef x : Dynamics.SpacecraftState) (u : EuclideanSpace ℝ (Fin 3))
    (εr εv : ℝ) :
    InTargetEllipsoid xRef x u εr εv ↔ ‖x.1 - xRef.1‖ ≤ εr ∧ ‖x.2 + u - xRef.2‖ ≤ εv := Iff.rfl

/-- Monotonicity of `InTargetEllipsoid` with respect to enlarging the position and velocity
ellipsoid radii. -/
theorem InTargetEllipsoid.mono {xRef x : Dynamics.SpacecraftState} {u : EuclideanSpace ℝ (Fin 3)}
    {εr₁ εr₂ εv₁ εv₂ : ℝ} (h : InTargetEllipsoid xRef x u εr₁ εv₁)
    (hr : εr₁ ≤ εr₂) (hv : εv₁ ≤ εv₂) :
    InTargetEllipsoid xRef x u εr₂ εv₂ :=
  ⟨h.1.trans hr, h.2.trans hv⟩

/-- Specialization of `InTargetEllipsoid` at zero terminal impulse $\boldsymbol{u} = 0$, matching
the single-vehicle targeting ellipsoid constraint. -/
theorem inTargetEllipsoid_zero_iff (xRef x : Dynamics.SpacecraftState) (εr εv : ℝ) :
    InTargetEllipsoid xRef x 0 εr εv ↔ ‖x.1 - xRef.1‖ ≤ εr ∧ ‖x.2 - xRef.2‖ ≤ εv := by
  simp

/-- The reference state with zero terminal impulse lies inside every non-negative targeting
ellipsoid centered at itself. -/
theorem inTargetEllipsoid_self_zero {xRef : Dynamics.SpacecraftState} {εr εv : ℝ}
    (hεr : 0 ≤ εr) (hεv : 0 ≤ εv) :
    InTargetEllipsoid xRef xRef 0 εr εv := by
  simp [hεr, hεv]

/-- Applying an impulsive velocity change `u` shifts the terminal targeting condition onto
the post-impulse state `x + Dynamics.impulseEmbed u`. -/
theorem inTargetEllipsoid_iff_add_impulseEmbed (xRef x : Dynamics.SpacecraftState)
    (u : EuclideanSpace ℝ (Fin 3)) (εr εv : ℝ) :
    InTargetEllipsoid xRef x u εr εv ↔
      InTargetEllipsoid xRef (x + Dynamics.impulseEmbed u) 0 εr εv := by
  simp [Dynamics.impulseEmbed_apply]

/-! ### Vehicle Pair Sets and Cumulative Fuel Cost Objective -/

/-- Set $\mathcal{C} = \{(i, j) \in \mathrm{Fin}\,M \times \mathrm{Fin}\,M \mid i \neq j\}$ of
ordered distinct spacecraft pairs. -/
@[expose] def distinctPairs (M : ℕ) : Finset (Fin M × Fin M) :=
  Finset.univ.filter fun p : Fin M × Fin M ↦ p.1 ≠ p.2

/-- Explicit formula for `distinctPairs`. -/
theorem distinctPairs_def (M : ℕ) :
    distinctPairs M = Finset.univ.filter fun p : Fin M × Fin M ↦ p.1 ≠ p.2 := rfl

@[simp, grind =]
theorem mem_distinctPairs {M : ℕ} (p : Fin M × Fin M) :
    p ∈ distinctPairs M ↔ p.1 ≠ p.2 := by
  simp [distinctPairs]

/-- The set $\mathcal{C}$ of ordered distinct pairs among $M$ spacecraft has cardinality
$M(M - 1)$. -/
theorem card_distinctPairs (M : ℕ) : (distinctPairs M).card = M * (M - 1) := by
  have heq : distinctPairs M = (Finset.univ : Finset (Fin M)).offDiag := by
    ext p
    simp
  rw [heq, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_left_distrib,
    mul_one]

/-- Set $\{(i, j) \in \mathrm{Fin}\,M \times \mathrm{Fin}\,M \mid i < j\}$ of strictly ordered
(unordered) spacecraft pairs. -/
@[expose] def unorderedPairs (M : ℕ) : Finset (Fin M × Fin M) :=
  Finset.univ.filter fun p : Fin M × Fin M ↦ p.1 < p.2

/-- Explicit formula for `unorderedPairs`. -/
theorem unorderedPairs_def (M : ℕ) :
    unorderedPairs M = Finset.univ.filter fun p : Fin M × Fin M ↦ p.1 < p.2 := rfl

@[simp, grind =]
theorem mem_unorderedPairs {M : ℕ} (p : Fin M × Fin M) :
    p ∈ unorderedPairs M ↔ p.1 < p.2 := by
  simp [unorderedPairs]

/-- Every strictly ordered spacecraft pair belongs to the set of ordered distinct pairs. -/
theorem unorderedPairs_subset_distinctPairs (M : ℕ) :
    unorderedPairs M ⊆ distinctPairs M := by
  intro p hp
  rw [mem_unorderedPairs] at hp
  rw [mem_distinctPairs]
  exact ne_of_lt hp

/-- The set of unordered spacecraft pairs among $M$ vehicles has cardinality $\binom{M}{2}$. -/
theorem card_unorderedPairs (M : ℕ) : (unorderedPairs M).card = Nat.choose M 2 := by
  let swapEmb : (Fin M × Fin M) ↪ (Fin M × Fin M) :=
    (Equiv.prodComm (Fin M) (Fin M)).toEmbedding
  have hdisj : Disjoint (unorderedPairs M) ((unorderedPairs M).map swapEmb) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_map] at hp2
    rcases hp2 with ⟨q, hq, rfl⟩
    rw [mem_unorderedPairs] at hp1 hq
    exact lt_asymm hp1 hq
  have hunion : distinctPairs M = unorderedPairs M ∪ (unorderedPairs M).map swapEmb := by
    ext ⟨i, j⟩
    simp only [mem_distinctPairs, Finset.mem_union, mem_unorderedPairs, Finset.mem_map,
      Equiv.coe_toEmbedding, Equiv.prodComm_apply, swapEmb]
    constructor
    · intro hne
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact Or.inl hij
      · exact Or.inr ⟨(j, i), hji, rfl⟩
    · rintro (hij | ⟨⟨a, b⟩, hab, hpair⟩)
      · exact ne_of_lt hij
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        exact ne_of_gt hab
  have hcard : (distinctPairs M).card = 2 * (unorderedPairs M).card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, two_mul]
  have hchoose : Nat.choose M 2 = M * (M - 1) / 2 := Nat.choose_two_right M
  have hdist : (distinctPairs M).card = M * (M - 1) := card_distinctPairs M
  omega

/-- For any symmetric pairwise relation $P$, quantification over ordered distinct pairs
$\mathcal{C}$ is equivalent to quantification over unordered pairs $i < j$. -/
theorem forall_mem_distinctPairs_iff_unorderedPairs {M : ℕ} {P : Fin M → Fin M → Prop}
    (hsym : Std.Symm P) :
    (∀ p ∈ distinctPairs M, P p.1 p.2) ↔ (∀ p ∈ unorderedPairs M, P p.1 p.2) := by
  refine ⟨fun h p hp ↦ h p (unorderedPairs_subset_distinctPairs M hp), fun h ⟨i, j⟩ hp ↦ ?_⟩
  rw [mem_distinctPairs] at hp
  rcases lt_or_gt_of_ne hp with hij | hji
  · exact h (i, j) (by simpa)
  · exact hsym.symm _ _ (h (j, i) (by simpa))

/-- Cumulative $\Delta v$ fuel cost $\sum_{i=0}^{M-1} \sum_{k=0}^{N-1} \|\boldsymbol{u}_{i,k}\|_2$
over all $M$ spacecraft and $N$ maneuver nodes. -/
@[expose] def totalControlCost {M N : ℕ} (U : Fin N → Dynamics.MultiVehicleControl M) : ℝ :=
  ∑ i : Fin M, ∑ k : Fin N, ‖U k i‖

/-- Explicit formula for `totalControlCost`. -/
theorem totalControlCost_def {M N : ℕ} (U : Fin N → Dynamics.MultiVehicleControl M) :
    totalControlCost U = ∑ i : Fin M, ∑ k : Fin N, ‖U k i‖ := rfl

/-- Non-negativity of the cumulative multi-vehicle $\Delta v$ cost. -/
theorem totalControlCost_nonneg {M N : ℕ} (U : Fin N → Dynamics.MultiVehicleControl M) :
    0 ≤ totalControlCost U :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

@[simp, grind =]
theorem totalControlCost_zero (M N : ℕ) :
    totalControlCost (0 : Fin N → Dynamics.MultiVehicleControl M) = 0 := by
  simp [totalControlCost]

/-- The cumulative fuel cost vanishes if and only if every spacecraft executes zero impulse at
every maneuver node. -/
theorem totalControlCost_eq_zero_iff {M N : ℕ} (U : Fin N → Dynamics.MultiVehicleControl M) :
    totalControlCost U = 0 ↔ ∀ k i, U k i = 0 := by
  rw [totalControlCost_def,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _]
  simp only [Finset.mem_univ, forall_true_left]
  refine ⟨fun h k i ↦ ?_, fun h i ↦ Finset.sum_eq_zero fun k _ ↦ by simp [h k i]⟩
  have hi := h i
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _] at hi
  exact norm_eq_zero.1 (hi k (Finset.mem_univ k))

/-- Absolute scalar homogeneity of the cumulative $\Delta v$ cost. -/
theorem totalControlCost_smul {M N : ℕ} (c : ℝ) (U : Fin N → Dynamics.MultiVehicleControl M) :
    totalControlCost (c • U) = |c| * totalControlCost U := by
  simp only [totalControlCost_def, Pi.smul_apply, norm_smul, Real.norm_eq_abs, ← Finset.mul_sum]

/-- Triangle inequality for the cumulative $\Delta v$ cost under superposition of control
sequences. -/
theorem totalControlCost_add_le {M N : ℕ} (U V : Fin N → Dynamics.MultiVehicleControl M) :
    totalControlCost (U + V) ≤ totalControlCost U + totalControlCost V := by
  simp only [totalControlCost_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
  exact norm_add_le (U k i) (V k i)

/-! ### Multiple-Shooting MVGP Formulations and Optimal Fuel Cost Ordering -/

/-- Data defining an $M$-vehicle, $N$-node multiple-shooting Multi-Vehicle Guidance Problem
(MVGP) instance at a single MPC invocation epoch. -/
@[ext]
structure MvgpInstance (ι : Type*) (M N : ℕ) where
  /-- Vehicle-specific high-fidelity ephemeris dynamics parameters. -/
  P : Fin M → Dynamics.HfemParams ι
  /-- Fixed maneuver-node epochs $t_{0|j}, \ldots, t_{N-1|j}$. -/
  tNode : Fin N → ℝ
  /-- Estimated initial multi-vehicle state $\hat{\boldsymbol{X}}(t_j)$ at the epoch $t_j$. -/
  xHat0 : Dynamics.MultiVehicleState M
  /-- Precomputed baseline trajectory $\boldsymbol{x}_{\mathrm{bsln},i}(t)$ tracked by each
  vehicle $i \in \mathrm{Fin}\,M$. -/
  xBsln : Fin M → ℝ → Dynamics.SpacecraftState
  /-- Terminal position targeting ellipsoid radius $\epsilon_r$. -/
  εr : ℝ
  /-- Terminal velocity targeting ellipsoid radius $\epsilon_v$. -/
  εv : ℝ
  /-- Minimum inter-spacecraft separation bound $\Delta r_{\min}$. -/
  ΔrMin : ℝ
  /-- Maximum inter-spacecraft separation bound $\Delta r_{\max}$. -/
  ΔrMax : ℝ

namespace MvgpInstance

variable {ι : Type*} {M N : ℕ}

/-- Continuous-time planning horizon $[t_{0|j}, t_{N-1|j}]$ for an $N$-node MVGP instance (empty
when $N = 0$). -/
@[expose] def horizonIcc (inst : MvgpInstance ι M N) : Set ℝ :=
  if hN : 0 < N then
    Set.Icc (inst.tNode { val := 0, isLt := hN })
      (inst.tNode { val := N - 1, isLt := Nat.sub_lt hN zero_lt_one })
  else
    ∅

/-- Explicit representation of `horizonIcc` when $0 < N$. -/
theorem horizonIcc_of_pos (inst : MvgpInstance ι M N) (hN : 0 < N) :
    inst.horizonIcc =
      Set.Icc (inst.tNode { val := 0, isLt := hN })
        (inst.tNode { val := N - 1, isLt := Nat.sub_lt hN zero_lt_one }) := by
  simp [horizonIcc, hN]

/-- Under monotone node times, every maneuver node epoch lies in `inst.horizonIcc`. -/
theorem tNode_mem_horizonIcc (inst : MvgpInstance ι M N) (hmono : Monotone inst.tNode)
    (k : Fin N) :
    inst.tNode k ∈ inst.horizonIcc := by
  have hN : 0 < N := k.pos
  rw [inst.horizonIcc_of_pos hN]
  refine ⟨hmono (Fin.mk_le_mk.2 (Nat.zero_le k.1)), hmono ?_⟩
  exact Fin.mk_le_mk.2 (Nat.le_sub_one_of_lt k.isLt)

section Feasibility

variable [Fintype ι]

/-- Case (a) feasibility: multiple-shooting HFEM trajectory continuity, initial state matching,
and terminal ellipsoidal targeting without inter-spacecraft separation path constraints. -/
@[expose] def IsUnconstrainedSepFeasible (inst : MvgpInstance ι M N)
    (XNode : Fin N → Dynamics.MultiVehicleState M)
    (UNode : Fin N → Dynamics.MultiVehicleControl M)
    (XTraj : ℝ → Dynamics.MultiVehicleState M) : Prop :=
  (∀ (k : ℕ) (hk : k + 1 < N),
    XNode ⟨k + 1, hk⟩ =
      XNode ⟨k, Nat.lt_of_succ_lt hk⟩ +
        Dynamics.multiImpulseEmbed M (UNode ⟨k, Nat.lt_of_succ_lt hk⟩) +
        ∫ τ in inst.tNode ⟨k, Nat.lt_of_succ_lt hk⟩..inst.tNode ⟨k + 1, hk⟩,
          Dynamics.multiHfemField inst.P (XTraj τ) τ) ∧
  (∀ (k : ℕ) (hk : k + 1 < N),
    ∀ t ∈ Set.Ico (inst.tNode ⟨k, Nat.lt_of_succ_lt hk⟩) (inst.tNode ⟨k + 1, hk⟩),
      XTraj t =
        XNode ⟨k, Nat.lt_of_succ_lt hk⟩ +
          Dynamics.multiImpulseEmbed M (UNode ⟨k, Nat.lt_of_succ_lt hk⟩) +
          ∫ τ in inst.tNode ⟨k, Nat.lt_of_succ_lt hk⟩..t,
            Dynamics.multiHfemField inst.P (XTraj τ) τ) ∧
  (∀ hN : 0 < N,
    XTraj (inst.tNode { val := N - 1, isLt := Nat.sub_lt hN zero_lt_one }) =
      XNode { val := N - 1, isLt := Nat.sub_lt hN zero_lt_one }) ∧
  (∀ hN : 0 < N, XNode { val := 0, isLt := hN } = inst.xHat0) ∧
  (∀ hN : 0 < N, ∀ i : Fin M,
    InTargetEllipsoid
      (inst.xBsln i (inst.tNode { val := N - 1, isLt := Nat.sub_lt hN zero_lt_one }))
      (XNode { val := N - 1, isLt := Nat.sub_lt hN zero_lt_one } i)
      (UNode { val := N - 1, isLt := Nat.sub_lt hN zero_lt_one } i)
      inst.εr inst.εv)

/-- Case (b) feasibility: Case (a) shooting and terminal targeting constraints augmented with
discrete-time inter-spacecraft separation bounds enforced at every maneuver node $t_{k|j}$. -/
@[expose] def IsNodalSepFeasible (inst : MvgpInstance ι M N)
    (XNode : Fin N → Dynamics.MultiVehicleState M)
    (UNode : Fin N → Dynamics.MultiVehicleControl M)
    (XTraj : ℝ → Dynamics.MultiVehicleState M) : Prop :=
  inst.IsUnconstrainedSepFeasible XNode UNode XTraj ∧
    (∀ p ∈ distinctPairs M, ∀ k : Fin N, inst.ΔrMin ≤ ‖(XNode k p.1).1 - (XNode k p.2).1‖) ∧
    (∀ p ∈ distinctPairs M, ∀ k : Fin N, ‖(XNode k p.1).1 - (XNode k p.2).1‖ ≤ inst.ΔrMax)

/-- Case (c) feasibility (full nominal MVGP): Case (a) shooting and terminal targeting constraints
augmented with continuous-time inter-spacecraft separation bounds enforced for all
$t \in [t_{0|j}, t_{N-1|j}]$. -/
@[expose] def IsContinuousSepFeasible (inst : MvgpInstance ι M N)
    (XNode : Fin N → Dynamics.MultiVehicleState M)
    (UNode : Fin N → Dynamics.MultiVehicleControl M)
    (XTraj : ℝ → Dynamics.MultiVehicleState M) : Prop :=
  inst.IsUnconstrainedSepFeasible XNode UNode XTraj ∧
    (∀ p ∈ distinctPairs M, ∀ t ∈ inst.horizonIcc,
      inst.ΔrMin ≤ ‖(XTraj t p.1).1 - (XTraj t p.2).1‖) ∧
    (∀ p ∈ distinctPairs M, ∀ t ∈ inst.horizonIcc,
      ‖(XTraj t p.1).1 - (XTraj t p.2).1‖ ≤ inst.ΔrMax)

/-- Hierarchical MVGP feasibility: Case (c) continuous-time separation feasibility subject to
fixing the maneuver sequences of a prioritized subset of vehicles to a priori values `uPrior`. -/
@[expose] def IsHierarchicalFeasible (inst : MvgpInstance ι M N)
    (prioritized : Finset (Fin M)) (uPrior : Fin N → Dynamics.MultiVehicleControl M)
    (XNode : Fin N → Dynamics.MultiVehicleState M)
    (UNode : Fin N → Dynamics.MultiVehicleControl M)
    (XTraj : ℝ → Dynamics.MultiVehicleState M) : Prop :=
  inst.IsContinuousSepFeasible XNode UNode XTraj ∧
    ∀ k : Fin N, ∀ i ∈ prioritized, UNode k i = uPrior k i

/-- Case (b) nodal-separation feasibility implies Case (a) unconstrained-separation
feasibility. -/
theorem IsNodalSepFeasible.toIsUnconstrainedSepFeasible {inst : MvgpInstance ι M N}
    {XNode : Fin N → Dynamics.MultiVehicleState M}
    {UNode : Fin N → Dynamics.MultiVehicleControl M}
    {XTraj : ℝ → Dynamics.MultiVehicleState M}
    (h : inst.IsNodalSepFeasible XNode UNode XTraj) :
    inst.IsUnconstrainedSepFeasible XNode UNode XTraj :=
  h.1

private theorem traj_pos_eq_node_pos_of_unconstrained {inst : MvgpInstance ι M N}
    {XNode : Fin N → Dynamics.MultiVehicleState M}
    {UNode : Fin N → Dynamics.MultiVehicleControl M}
    {XTraj : ℝ → Dynamics.MultiVehicleState M}
    (h : inst.IsUnconstrainedSepFeasible XNode UNode XTraj)
    (hmono : Monotone inst.tNode) :
    ∀ (d : ℕ) (k : Fin N), N - 1 - k.1 = d → ∀ i : Fin M,
      (XTraj (inst.tNode k) i).1 = (XNode k i).1 := by
  intro d
  induction d with
  | zero =>
    intro k hk i
    have hN : 0 < N := k.pos
    have hkeq : k = { val := N - 1, isLt := Nat.sub_lt hN zero_lt_one } :=
      Fin.ext (by dsimp; omega)
    subst hkeq
    rw [h.2.2.1 hN]
  | succ d ih =>
    intro k hk i
    have hk_succ : k.1 + 1 < N := by omega
    let k1 : Fin N := ⟨k.1 + 1, hk_succ⟩
    have hle : inst.tNode k ≤ inst.tNode k1 := hmono (Nat.le_succ k.1)
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hmem : inst.tNode k ∈ Set.Ico (inst.tNode k) (inst.tNode k1) := ⟨le_rfl, hlt⟩
      have harc := congr_fun (h.2.1 k.1 hk_succ (inst.tNode k) hmem) i
      rw [intervalIntegral.integral_same, add_zero] at harc
      have hpos := congr_arg Prod.fst harc
      simpa [Dynamics.multiImpulseEmbed_apply, Dynamics.impulseEmbed_apply] using hpos
    · have hshoot := congr_fun (h.1 k.1 hk_succ) i
      rw [heq, intervalIntegral.integral_same, add_zero] at hshoot
      have hpos := congr_arg Prod.fst hshoot
      simp only [Pi.add_apply, Dynamics.multiImpulseEmbed_apply, Dynamics.impulseEmbed_apply,
        Prod.fst_add, add_zero] at hpos
      have hk1 : N - 1 - k1.1 = d := by
        change N - 1 - (k.1 + 1) = d
        omega
      rw [heq, ih k1 hk1 i, hpos]

/-- Case (c) continuous-time separation feasibility implies Case (b) nodal-separation feasibility
whenever the maneuver node epochs are non-decreasing. -/
theorem IsContinuousSepFeasible.toIsNodalSepFeasible {inst : MvgpInstance ι M N}
    {XNode : Fin N → Dynamics.MultiVehicleState M}
    {UNode : Fin N → Dynamics.MultiVehicleControl M}
    {XTraj : ℝ → Dynamics.MultiVehicleState M}
    (h : inst.IsContinuousSepFeasible XNode UNode XTraj)
    (hmono : Monotone inst.tNode) :
    inst.IsNodalSepFeasible XNode UNode XTraj := by
  refine ⟨h.1, fun p hp k ↦ ?_, fun p hp k ↦ ?_⟩
  · have htmem := inst.tNode_mem_horizonIcc hmono k
    have hp1 := traj_pos_eq_node_pos_of_unconstrained h.1 hmono (N - 1 - k.1) k rfl p.1
    have hp2 := traj_pos_eq_node_pos_of_unconstrained h.1 hmono (N - 1 - k.1) k rfl p.2
    rw [← hp1, ← hp2]
    exact h.2.1 p hp (inst.tNode k) htmem
  · have htmem := inst.tNode_mem_horizonIcc hmono k
    have hp1 := traj_pos_eq_node_pos_of_unconstrained h.1 hmono (N - 1 - k.1) k rfl p.1
    have hp2 := traj_pos_eq_node_pos_of_unconstrained h.1 hmono (N - 1 - k.1) k rfl p.2
    rw [← hp1, ← hp2]
    exact h.2.2 p hp (inst.tNode k) htmem

/-- Hierarchical feasibility implies cooperative continuous-time separation feasibility. -/
theorem IsHierarchicalFeasible.toIsContinuousSepFeasible {inst : MvgpInstance ι M N}
    {prioritized : Finset (Fin M)} {uPrior : Fin N → Dynamics.MultiVehicleControl M}
    {XNode : Fin N → Dynamics.MultiVehicleState M}
    {UNode : Fin N → Dynamics.MultiVehicleControl M}
    {XTraj : ℝ → Dynamics.MultiVehicleState M}
    (h : inst.IsHierarchicalFeasible prioritized uPrior XNode UNode XTraj) :
    inst.IsContinuousSepFeasible XNode UNode XTraj :=
  h.1

/-- When no vehicles have fixed prior control sequences (`prioritized = ∅`), hierarchical
feasibility coincides identically with cooperative continuous-time separation feasibility. -/
theorem isHierarchicalFeasible_empty_iff (inst : MvgpInstance ι M N)
    (uPrior : Fin N → Dynamics.MultiVehicleControl M)
    (XNode : Fin N → Dynamics.MultiVehicleState M)
    (UNode : Fin N → Dynamics.MultiVehicleControl M)
    (XTraj : ℝ → Dynamics.MultiVehicleState M) :
    inst.IsHierarchicalFeasible ∅ uPrior XNode UNode XTraj ↔
      inst.IsContinuousSepFeasible XNode UNode XTraj := by
  simp [IsHierarchicalFeasible]

/-- Enlarging the set of prioritized vehicles with fixed controls shrinks the hierarchical
feasible set. -/
theorem IsHierarchicalFeasible.mono_prioritized {inst : MvgpInstance ι M N}
    {prioritized₁ prioritized₂ : Finset (Fin M)} (hsub : prioritized₁ ⊆ prioritized₂)
    {uPrior : Fin N → Dynamics.MultiVehicleControl M}
    {XNode : Fin N → Dynamics.MultiVehicleState M}
    {UNode : Fin N → Dynamics.MultiVehicleControl M}
    {XTraj : ℝ → Dynamics.MultiVehicleState M}
    (h : inst.IsHierarchicalFeasible prioritized₂ uPrior XNode UNode XTraj) :
    inst.IsHierarchicalFeasible prioritized₁ uPrior XNode UNode XTraj :=
  ⟨h.1, fun k i hi ↦ h.2 k i (hsub hi)⟩

/-- Separation feasibility bound: if at least two spacecraft operate over a non-empty horizon
$t_{0|j} \leq t_{N-1|j}$ and continuous-time separation feasibility holds, then
$\Delta r_{\min} \leq \Delta r_{\max}$. -/
theorem ΔrMin_le_ΔrMax_of_isContinuousSepFeasible {inst : MvgpInstance ι M N}
    (hM : 2 ≤ M) (hN : 0 < N)
    (ht : inst.tNode { val := 0, isLt := hN } ≤
      inst.tNode { val := N - 1, isLt := Nat.sub_lt hN zero_lt_one })
    {XNode : Fin N → Dynamics.MultiVehicleState M}
    {UNode : Fin N → Dynamics.MultiVehicleControl M}
    {XTraj : ℝ → Dynamics.MultiVehicleState M}
    (h : inst.IsContinuousSepFeasible XNode UNode XTraj) :
    inst.ΔrMin ≤ inst.ΔrMax := by
  let p01 : Fin M × Fin M := ({ val := 0, isLt := by omega }, { val := 1, isLt := by omega })
  have hp01 : p01 ∈ distinctPairs M := by
    rw [mem_distinctPairs]
    intro heq
    have h01 := congr_arg Fin.val heq
    norm_num at h01
  have ht0 : inst.tNode { val := 0, isLt := hN } ∈ inst.horizonIcc := by
    rw [inst.horizonIcc_of_pos hN]
    exact ⟨le_rfl, ht⟩
  exact (h.2.1 p01 hp01 (inst.tNode { val := 0, isLt := hN }) ht0).trans
    (h.2.2 p01 hp01 (inst.tNode { val := 0, isLt := hN }) ht0)

/-! ### Feasible Fuel Cost Sets and Optimal Objective Ordering -/

/-- Set of achievable cumulative $\Delta v$ costs under Case (a) unconstrained-separation
feasibility. -/
@[expose] def unconstrainedSepCostSet (inst : MvgpInstance ι M N) : Set ℝ :=
  { c : ℝ | ∃ XNode UNode XTraj,
    inst.IsUnconstrainedSepFeasible XNode UNode XTraj ∧ c = totalControlCost UNode }

/-- Set of achievable cumulative $\Delta v$ costs under Case (b) nodal-separation
feasibility. -/
@[expose] def nodalSepCostSet (inst : MvgpInstance ι M N) : Set ℝ :=
  { c : ℝ | ∃ XNode UNode XTraj,
    inst.IsNodalSepFeasible XNode UNode XTraj ∧ c = totalControlCost UNode }

/-- Set of achievable cumulative $\Delta v$ costs under Case (c) continuous-time separation
feasibility. -/
@[expose] def continuousSepCostSet (inst : MvgpInstance ι M N) : Set ℝ :=
  { c : ℝ | ∃ XNode UNode XTraj,
    inst.IsContinuousSepFeasible XNode UNode XTraj ∧ c = totalControlCost UNode }

/-- Set of achievable cumulative $\Delta v$ costs under hierarchical MVGP feasibility. -/
@[expose] def hierarchicalCostSet (inst : MvgpInstance ι M N) (prioritized : Finset (Fin M))
    (uPrior : Fin N → Dynamics.MultiVehicleControl M) : Set ℝ :=
  { c : ℝ | ∃ XNode UNode XTraj,
    inst.IsHierarchicalFeasible prioritized uPrior XNode UNode XTraj ∧
      c = totalControlCost UNode }

/-- Infimal cumulative $\Delta v$ fuel cost $J^*_{(a)}$ for Case (a). -/
@[expose] def optimalCostUnconstrained (inst : MvgpInstance ι M N) : ℝ :=
  sInf inst.unconstrainedSepCostSet

/-- Infimal cumulative $\Delta v$ fuel cost $J^*_{(b)}$ for Case (b). -/
@[expose] def optimalCostNodal (inst : MvgpInstance ι M N) : ℝ :=
  sInf inst.nodalSepCostSet

/-- Infimal cumulative $\Delta v$ fuel cost $J^*_{(c)}$ for Case (c) (cooperative MVGP). -/
@[expose] def optimalCostContinuous (inst : MvgpInstance ι M N) : ℝ :=
  sInf inst.continuousSepCostSet

/-- Infimal cumulative $\Delta v$ fuel cost $J^*_{\mathrm{hier}}$ for the hierarchical MVGP. -/
@[expose] def optimalCostHierarchical (inst : MvgpInstance ι M N) (prioritized : Finset (Fin M))
    (uPrior : Fin N → Dynamics.MultiVehicleControl M) : ℝ :=
  sInf (inst.hierarchicalCostSet prioritized uPrior)

private theorem bddBelow_unconstrainedSepCostSet (inst : MvgpInstance ι M N) :
    BddBelow inst.unconstrainedSepCostSet :=
  ⟨0, by rintro c ⟨_, UNode, _, _, rfl⟩; exact totalControlCost_nonneg UNode⟩

private theorem bddBelow_nodalSepCostSet (inst : MvgpInstance ι M N) :
    BddBelow inst.nodalSepCostSet :=
  ⟨0, by rintro c ⟨_, UNode, _, _, rfl⟩; exact totalControlCost_nonneg UNode⟩

private theorem bddBelow_continuousSepCostSet (inst : MvgpInstance ι M N) :
    BddBelow inst.continuousSepCostSet :=
  ⟨0, by rintro c ⟨_, UNode, _, _, rfl⟩; exact totalControlCost_nonneg UNode⟩

/-- Optimal fuel cost ordering $J^*_{(a)} \leq J^*_{(b)}$ between unconstrained and nodal
separation formulations. -/
theorem optimalCost_unconstrained_le_nodal (inst : MvgpInstance ι M N)
    (hne : ∃ XNode UNode XTraj, inst.IsNodalSepFeasible XNode UNode XTraj) :
    inst.optimalCostUnconstrained ≤ inst.optimalCostNodal := by
  rcases hne with ⟨XNode, UNode, XTraj, hfeas⟩
  refine csInf_le_csInf (bddBelow_unconstrainedSepCostSet inst)
    ⟨totalControlCost UNode, XNode, UNode, XTraj, hfeas, rfl⟩ ?_
  rintro c ⟨X, U, T, hU, rfl⟩
  exact ⟨X, U, T, hU.toIsUnconstrainedSepFeasible, rfl⟩

/-- Optimal fuel cost ordering $J^*_{(b)} \leq J^*_{(c)}$ between nodal and continuous-time
separation formulations. -/
theorem optimalCost_nodal_le_continuous (inst : MvgpInstance ι M N) (hmono : Monotone inst.tNode)
    (hne : ∃ XNode UNode XTraj, inst.IsContinuousSepFeasible XNode UNode XTraj) :
    inst.optimalCostNodal ≤ inst.optimalCostContinuous := by
  rcases hne with ⟨XNode, UNode, XTraj, hfeas⟩
  refine csInf_le_csInf (bddBelow_nodalSepCostSet inst)
    ⟨totalControlCost UNode, XNode, UNode, XTraj, hfeas, rfl⟩ ?_
  rintro c ⟨X, U, T, hU, rfl⟩
  exact ⟨X, U, T, hU.toIsNodalSepFeasible hmono, rfl⟩

/-- Optimal fuel cost ordering $J^*_{\mathrm{coop}} \leq J^*_{\mathrm{hier}}$ between
cooperative and hierarchical multi-vehicle guidance formulations. -/
theorem optimalCost_cooperative_le_hierarchical (inst : MvgpInstance ι M N)
    (prioritized : Finset (Fin M)) (uPrior : Fin N → Dynamics.MultiVehicleControl M)
    (hne : ∃ XNode UNode XTraj,
      inst.IsHierarchicalFeasible prioritized uPrior XNode UNode XTraj) :
    inst.optimalCostContinuous ≤ inst.optimalCostHierarchical prioritized uPrior := by
  rcases hne with ⟨XNode, UNode, XTraj, hfeas⟩
  refine csInf_le_csInf (bddBelow_continuousSepCostSet inst)
    ⟨totalControlCost UNode, XNode, UNode, XTraj, hfeas, rfl⟩ ?_
  rintro c ⟨X, U, T, hU, rfl⟩
  exact ⟨X, U, T, hU.toIsContinuousSepFeasible, rfl⟩

end Feasibility

end MvgpInstance

/-! ### Natural Baseline Feasibility and Two-Vehicle Instantiations -/

section ConcreteInstantiation

/-- Any natural HFEM trajectory tracking the baseline with non-negative target tolerances and
separation bounds within $[\Delta r_{\min}, \Delta r_{\max}]$ across $[t_{0|j}, t_{N-1|j}]$ is
feasible under zero impulsive control (`UNode = 0`). -/
theorem MvgpInstance.isContinuousSepFeasible_of_natural_baseline {ι : Type*} [Fintype ι]
    {M N : ℕ} (inst : MvgpInstance ι M N) (hmono : Monotone inst.tNode)
    (hεr : 0 ≤ inst.εr) (hεv : 0 ≤ inst.εv)
    (hinit : ∀ hN : 0 < N, ∀ i : Fin M,
      inst.xBsln i (inst.tNode { val := 0, isLt := hN }) = inst.xHat0 i)
    (hode : ∀ i : Fin M, ∀ τ ∈ inst.horizonIcc,
      HasDerivWithinAt (inst.xBsln i) ((inst.P i).hfemField (inst.xBsln i τ) τ)
        inst.horizonIcc τ)
    (hcont : ∀ i : Fin M,
      ContinuousOn (fun τ ↦ (inst.P i).hfemField (inst.xBsln i τ) τ) inst.horizonIcc)
    (hmin : ∀ p ∈ distinctPairs M, ∀ t ∈ inst.horizonIcc,
      inst.ΔrMin ≤ ‖(inst.xBsln p.1 t).1 - (inst.xBsln p.2 t).1‖)
    (hmax : ∀ p ∈ distinctPairs M, ∀ t ∈ inst.horizonIcc,
      ‖(inst.xBsln p.1 t).1 - (inst.xBsln p.2 t).1‖ ≤ inst.ΔrMax) :
    inst.IsContinuousSepFeasible
      (fun k i ↦ inst.xBsln i (inst.tNode k))
      0
      (fun t i ↦ inst.xBsln i t) := by
  have harc : ∀ (k : ℕ) (hk : k + 1 < N),
      ∀ t ∈ Set.Icc (inst.tNode ⟨k, Nat.lt_of_succ_lt hk⟩) (inst.tNode ⟨k + 1, hk⟩),
        (fun i ↦ inst.xBsln i t) =
          (fun i ↦ inst.xBsln i (inst.tNode ⟨k, Nat.lt_of_succ_lt hk⟩)) +
            Dynamics.multiImpulseEmbed M (0 : Dynamics.MultiVehicleControl M) +
            ∫ τ in inst.tNode ⟨k, Nat.lt_of_succ_lt hk⟩..t,
              Dynamics.multiHfemField inst.P (fun j ↦ inst.xBsln j τ) τ := by
    intro k hk t ht
    let k0 : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    let k1 : Fin N := ⟨k + 1, hk⟩
    have hN : 0 < N := k1.pos
    have h0_mem : inst.tNode k0 ∈ inst.horizonIcc := inst.tNode_mem_horizonIcc hmono k0
    have h1_mem : inst.tNode k1 ∈ inst.horizonIcc := inst.tNode_mem_horizonIcc hmono k1
    rw [inst.horizonIcc_of_pos hN] at h0_mem h1_mem
    have hsub : Set.Icc (inst.tNode k0) (inst.tNode k1) ⊆ inst.horizonIcc := by
      rw [inst.horizonIcc_of_pos hN]
      exact Set.Icc_subset_Icc h0_mem.1 h1_mem.2
    have hle01 : inst.tNode k0 ≤ inst.tNode k1 := hmono (Nat.le_succ k)
    have hint_all : ∀ i : Fin M,
        IntervalIntegrable (fun τ ↦ (inst.P i).hfemField (inst.xBsln i τ) τ) volume
          (inst.tNode k0) t := by
      intro i
      have hsub_t : Set.Icc (inst.tNode k0) t ⊆ inst.horizonIcc :=
        (Set.Icc_subset_Icc_right ht.2).trans hsub
      exact ((hcont i).mono hsub_t).intervalIntegrable_of_Icc ht.1
    ext i : 1
    have hftc := (Dynamics.impulsivePropagate_eq_iff_hasDerivWithinAt_Icc hle01
      ((hcont i).mono hsub)).2
      ⟨by rw [Dynamics.impulseEmbed_apply, Prod.add_def, add_zero, add_zero],
        fun τ hτ ↦ (hode i τ (hsub hτ)).mono hsub⟩ t ht
    rw [Dynamics.impulsivePropagate_def, Dynamics.impulseEmbed_apply] at hftc
    let projI : Dynamics.MultiVehicleState M →L[ℝ] Dynamics.SpacecraftState :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ Dynamics.SpacecraftState) i
    have hint_pi : IntegrableOn
        (fun τ ↦ Dynamics.multiHfemField inst.P (fun j ↦ inst.xBsln j τ) τ)
        (Set.Ioc (inst.tNode k0) t) volume := by
      have hdecomp : (fun τ ↦ Dynamics.multiHfemField inst.P (fun j ↦ inst.xBsln j τ) τ) =
          fun τ ↦ ∑ j : Fin M,
            (ContinuousLinearMap.single (R := ℝ)
              (φ := fun _ : Fin M ↦ Dynamics.SpacecraftState) j)
              ((inst.P j).hfemField (inst.xBsln j τ) τ) := by
        ext τ j : 2
        simp [Dynamics.multiHfemField_apply, ContinuousLinearMap.single_apply]
      rw [hdecomp]
      have hsum : ∀ s : Finset (Fin M), IntegrableOn
          (fun τ ↦ ∑ j ∈ s,
            (ContinuousLinearMap.single (R := ℝ)
              (φ := fun _ : Fin M ↦ Dynamics.SpacecraftState) j)
              ((inst.P j).hfemField (inst.xBsln j τ) τ))
          (Set.Ioc (inst.tNode k0) t) volume := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simp
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact ((ContinuousLinearMap.single (R := ℝ)
            (φ := fun _ : Fin M ↦ Dynamics.SpacecraftState) a).integrable_comp
              (hint_all a).1).add ih
      exact hsum Finset.univ
    have heval : (∫ τ in inst.tNode ⟨k, Nat.lt_of_succ_lt hk⟩..t,
        Dynamics.multiHfemField inst.P (fun j ↦ inst.xBsln j τ) τ) i =
        ∫ τ in inst.tNode k0..t, (inst.P i).hfemField (inst.xBsln i τ) τ := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      change projI (∫ τ in Set.Ioc (inst.tNode k0) t,
        Dynamics.multiHfemField inst.P (fun j ↦ inst.xBsln j τ) τ) = _
      rw [← projI.integral_comp_comm hint_pi]
      rfl
    change inst.xBsln i t = inst.xBsln i (inst.tNode k0) + 0 +
      ∫ τ in inst.tNode k0..t, (inst.P i).hfemField (inst.xBsln i τ) τ at hftc
    rw [add_zero] at hftc
    simp only [Pi.add_apply, map_zero, add_zero, heval]
    exact hftc
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hmin, hmax⟩
  · intro k hk
    exact harc k hk (inst.tNode ⟨k + 1, hk⟩)
      (Set.right_mem_Icc.2 (hmono (Nat.le_succ k)))
  · intro k hk t ht
    exact harc k hk t (Set.Ico_subset_Icc_self ht)
  · intro hN
    rfl
  · intro hN
    ext i : 1
    exact hinit hN i
  · intro hN i
    exact inTargetEllipsoid_self_zero hεr hεv

/-- Conditional two-vehicle, six-node MVGP instantiation on the full Earth–Moon–Sun HFEM dynamics
`earthMoonSunParams`, a strictly increasing $6.55$-day ($565{,}920\,\mathrm{s}$) revolution node
grid, initial state `lunarFormationInitialState`, and nominal targeting and separation tolerances
($\epsilon_r = 20\,\mathrm{km}$, $\epsilon_v = 5\,\mathrm{m/s}$, $\Delta r_{\min} =
10\,\mathrm{km}$,
$\Delta r_{\max} = 200\,\mathrm{km}$): conditional on a given continuous natural HFEM formation
trajectory `XNat` starting at `lunarFormationInitialState` and staying within
$[10, 200]\,\mathrm{km}$ range across the $5$-revolution horizon, yields a feasible zero-impulse
(`totalControlCost 0 = 0`) solution tracking `XNat` as its baseline. -/
theorem exists_twoVehicle_earthMoonSun_strictMono_mvgp_feasible
    (XNat : ℝ → Dynamics.MultiVehicleState 2)
    (hinit : XNat 0 = Dynamics.lunarFormationInitialState)
    (hderiv : ∀ (i : Fin 2) (τ : ℝ), τ ∈ Set.Icc (0 : ℝ) 2829600 →
      HasDerivWithinAt (fun t ↦ XNat t i)
        (Dynamics.earthMoonSunParams.hfemField (XNat τ i) τ) (Set.Icc (0 : ℝ) 2829600) τ)
    (hcont : ∀ i : Fin 2, ContinuousOn
      (fun τ : ℝ ↦ Dynamics.earthMoonSunParams.hfemField (XNat τ i) τ) (Set.Icc (0 : ℝ) 2829600))
    (hsep : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 2829600 →
      10 ≤ ‖(XNat t 0).1 - (XNat t 1).1‖ ∧ ‖(XNat t 0).1 - (XNat t 1).1‖ ≤ 200) :
    ∃ inst : MvgpInstance (Fin 2) 2 6,
      inst.P = (fun _ : Fin 2 ↦ Dynamics.earthMoonSunParams) ∧
      inst.xHat0 = Dynamics.lunarFormationInitialState ∧
      StrictMono inst.tNode ∧
      inst.εr = 20 ∧
      inst.εv = 5 / 1000 ∧
      inst.ΔrMin = 10 ∧
      inst.ΔrMax = 200 ∧
      inst.IsContinuousSepFeasible (fun k ↦ XNat (inst.tNode k)) 0 XNat ∧
      totalControlCost (0 : Fin 6 → Dynamics.MultiVehicleControl 2) = 0 := by
  let tNode : Fin 6 → ℝ := fun k ↦ (k.1 : ℝ) * 565920
  let inst : MvgpInstance (Fin 2) 2 6 :=
    { P := fun _ ↦ Dynamics.earthMoonSunParams
      tNode := tNode
      xHat0 := Dynamics.lunarFormationInitialState
      xBsln := fun i t ↦ XNat t i
      εr := 20
      εv := 5 / 1000
      ΔrMin := 10
      ΔrMax := 200 }
  have hstrict : StrictMono tNode := by
    intro a b hab
    simp only [tNode]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.2 hab) (by norm_num)
  have hhor : inst.horizonIcc = Set.Icc (0 : ℝ) 2829600 := by
    rw [inst.horizonIcc_of_pos (by omega)]
    change Set.Icc ((0 : ℕ) * 565920 : ℝ) ((5 : ℕ) * 565920 : ℝ) = _
    norm_num
  have hfeas := inst.isContinuousSepFeasible_of_natural_baseline hstrict.monotone
    (by norm_num) (by norm_num)
    (fun k i ↦ by
      dsimp only [inst, tNode]
      simp only [Nat.cast_zero, zero_mul]
      exact congr_fun hinit i)
    (fun i τ hτ ↦ by
      rw [hhor] at hτ ⊢
      exact hderiv i τ hτ)
    (fun i ↦ by
      rw [hhor]
      exact hcont i)
    (fun p hp t ht ↦ by
      rw [mem_distinctPairs] at hp
      rw [hhor] at ht
      dsimp only [inst]
      rcases hsep t ht with ⟨hmin, _⟩
      rcases p with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hp
      · exact hmin
      · rw [norm_sub_rev]; exact hmin)
    (fun p hp t ht ↦ by
      rw [mem_distinctPairs] at hp
      rw [hhor] at ht
      dsimp only [inst]
      rcases hsep t ht with ⟨_, hmax⟩
      rcases p with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hp
      · exact hmax
      · rw [norm_sub_rev]; exact hmax)
  exact ⟨inst, rfl, rfl, hstrict, rfl, rfl, rfl, rfl, hfeas, totalControlCost_zero 2 6⟩

private def circularKeplerParams : Dynamics.HfemParams Empty where
  mu := 1000000
  muBody := Empty.elim
  rBody := Empty.elim
  pSun := 0
  au := 1
  cr := 0
  areaOverMass := 0
  rSun := fun _ ↦ 0

private def circularKeplerPos (φ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![100 * Real.cos (t + φ), 100 * Real.sin (t + φ), 0]

private def circularKeplerVel (φ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![-100 * Real.sin (t + φ), 100 * Real.cos (t + φ), 0]

private def circularKeplerState (φ t : ℝ) : Dynamics.SpacecraftState :=
  (circularKeplerPos φ t, circularKeplerVel φ t)

private theorem norm_circularKeplerPos (φ t : ℝ) :
    ‖circularKeplerPos φ t‖ = 100 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]
  change (100 * Real.cos (t + φ)) ^ 2 + (100 * Real.sin (t + φ)) ^ 2 + (0 : ℝ) ^ 2 = 100 ^ 2
  calc
    (100 * Real.cos (t + φ)) ^ 2 + (100 * Real.sin (t + φ)) ^ 2 + (0 : ℝ) ^ 2 =
        100 ^ 2 * (Real.cos (t + φ) ^ 2 + Real.sin (t + φ) ^ 2) := by ring
    _ = 100 ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
    _ = 100 ^ 2 := by ring

private theorem circularKeplerParams_hfemAccel (φ t : ℝ) :
    circularKeplerParams.hfemAccel (circularKeplerPos φ t) t = -circularKeplerPos φ t := by
  rw [Dynamics.hfemAccel_def, Fintype.sum_empty, add_zero,
    Dynamics.cannonballSRPAccel_eq_invCubeVec]
  simp only [circularKeplerParams, zero_mul, zero_smul, add_zero, Dynamics.centralGravityAccel,
    Dynamics.invCubeVec, norm_circularKeplerPos, smul_smul]
  have hc : (-1000000 : ℝ) * (100 ^ 3 : ℝ)⁻¹ = -1 := by norm_num
  rw [hc, neg_one_smul]

private theorem hasDerivAt_circularKeplerPos (φ t : ℝ) :
    HasDerivAt (circularKeplerPos φ) (circularKeplerVel φ t) t := by
  have hpi : HasDerivAt
      (fun s : ℝ ↦ ![100 * Real.cos (s + φ), 100 * Real.sin (s + φ), (0 : ℝ)])
      ![-100 * Real.sin (t + φ), 100 * Real.cos (t + φ), (0 : ℝ)] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have h := ((Real.hasDerivAt_cos (t + φ)).comp t ((hasDerivAt_id t).add_const φ)).const_mul
        100
      simpa [mul_neg, mul_one] using h
    · have h := ((Real.hasDerivAt_sin (t + φ)).comp t ((hasDerivAt_id t).add_const φ)).const_mul
        100
      simpa [mul_one] using h
    · exact hasDerivAt_const t (0 : ℝ)
  exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt
    t hpi

private theorem hasDerivAt_circularKeplerVel (φ t : ℝ) :
    HasDerivAt (circularKeplerVel φ) (-circularKeplerPos φ t) t := by
  have hpi : HasDerivAt
      (fun s : ℝ ↦ ![-100 * Real.sin (s + φ), 100 * Real.cos (s + φ), (0 : ℝ)])
      ![-(100 * Real.cos (t + φ)), -(100 * Real.sin (t + φ)), (0 : ℝ)] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have h := ((Real.hasDerivAt_sin (t + φ)).comp t ((hasDerivAt_id t).add_const φ)).const_mul
        (-100)
      simpa [neg_mul, mul_one] using h
    · have h := ((Real.hasDerivAt_cos (t + φ)).comp t ((hasDerivAt_id t).add_const φ)).const_mul
        100
      simpa [mul_neg, mul_one] using h
    · exact hasDerivAt_const t (0 : ℝ)
  have hclm :=
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t hpi
  have hneg : (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![-(100 * Real.cos (t + φ)), -(100 * Real.sin (t + φ)), (0 : ℝ)] =
      -circularKeplerPos φ t := by
    ext i
    fin_cases i <;> simp [circularKeplerPos]
  rw [← hneg]
  exact hclm

private theorem hasDerivAt_circularKeplerState (φ t : ℝ) :
    HasDerivAt (circularKeplerState φ)
      (circularKeplerParams.hfemField (circularKeplerState φ t) t) t := by
  have hvel : HasDerivAt (circularKeplerVel φ)
      (circularKeplerParams.hfemAccel (circularKeplerPos φ t) t) t := by
    rw [circularKeplerParams_hfemAccel]
    exact hasDerivAt_circularKeplerVel φ t
  exact (hasDerivAt_circularKeplerPos φ t).prodMk hvel

private theorem continuous_circularKeplerField (φ : ℝ) :
    Continuous (fun τ ↦ circularKeplerParams.hfemField (circularKeplerState φ τ) τ) := by
  have heq : (fun τ ↦ circularKeplerParams.hfemField (circularKeplerState φ τ) τ) =
      fun τ ↦ (circularKeplerVel φ τ, -circularKeplerPos φ τ) := by
    funext τ
    exact Prod.ext rfl (circularKeplerParams_hfemAccel φ τ)
  rw [heq]
  have hpos : Continuous (circularKeplerPos φ) :=
    continuous_iff_continuousAt.2 fun τ ↦ (hasDerivAt_circularKeplerPos φ τ).continuousAt
  have hvel : Continuous (circularKeplerVel φ) :=
    continuous_iff_continuousAt.2 fun τ ↦ (hasDerivAt_circularKeplerVel φ τ).continuousAt
  exact hvel.prodMk hpos.neg

private theorem norm_circularKeplerPos_sub_pi_div_three (t : ℝ) :
    ‖circularKeplerPos 0 t - circularKeplerPos (Real.pi / 3) t‖ = 100 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]
  simp only [PiLp.sub_apply]
  change (100 * Real.cos (t + 0) - 100 * Real.cos (t + Real.pi / 3)) ^ 2 +
      (100 * Real.sin (t + 0) - 100 * Real.sin (t + Real.pi / 3)) ^ 2 + ((0 : ℝ) - 0) ^ 2 =
      100 ^ 2
  rw [add_zero]
  have h1 : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  have h2 : Real.cos (t + Real.pi / 3) ^ 2 + Real.sin (t + Real.pi / 3) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (t + Real.pi / 3)
  have h3 : Real.cos t * Real.cos (t + Real.pi / 3) +
      Real.sin t * Real.sin (t + Real.pi / 3) = 1 / 2 := by
    rw [← Real.cos_sub]
    have hsub : t - (t + Real.pi / 3) = -(Real.pi / 3) := by ring
    rw [hsub, Real.cos_neg, Real.cos_pi_div_three]
  calc
    (100 * Real.cos t - 100 * Real.cos (t + Real.pi / 3)) ^ 2 +
        (100 * Real.sin t - 100 * Real.sin (t + Real.pi / 3)) ^ 2 + ((0 : ℝ) - 0) ^ 2 =
        100 ^ 2 * ((Real.cos t ^ 2 + Real.sin t ^ 2) +
          (Real.cos (t + Real.pi / 3) ^ 2 + Real.sin (t + Real.pi / 3) ^ 2) -
          2 * (Real.cos t * Real.cos (t + Real.pi / 3) +
            Real.sin t * Real.sin (t + Real.pi / 3))) := by ring
    _ = 100 ^ 2 * (1 + 1 - 2 * (1 / 2)) := by rw [h1, h2, h3]
    _ = 100 ^ 2 := by ring

private theorem sInf_eq_zero_of_zero_mem {S : Set ℝ} (h0 : (0 : ℝ) ∈ S)
    (hnonneg : ∀ c ∈ S, 0 ≤ c) : sInf S = 0 :=
  le_antisymm (csInf_le ⟨0, hnonneg⟩ h0) (le_csInf ⟨0, h0⟩ hnonneg)

/-- Unconditional, zero-hypothesis, non-degenerate two-vehicle, six-node MVGP witness on an exact
analytic circular two-body Kepler orbit (`mu = 1000000`, orbital radius $100$, unit angular
frequency, phase offset $\pi / 3$, and constant inter-spacecraft separation $100$): exhibits an
`MvgpInstance Empty 2 6` with strictly positive central gravity, strictly increasing node epochs,
nominal targeting and separation tolerances ($\epsilon_r = 20$, $\epsilon_v = 5 / 1000$,
$\Delta r_{\min} = 10$, $\Delta r_{\max} = 200$), non-vanishing initial dynamical acceleration, a
zero-impulse continuous-time and hierarchical feasible trajectory, and matching zero infimal fuel
costs across all four MVGP regimes. -/
theorem exists_unconditional_circularKepler_twoVehicle_mvgp_feasible :
    ∃ inst : MvgpInstance Empty 2 6,
      0 < (inst.P 0).mu ∧
      0 < (inst.P 1).mu ∧
      StrictMono inst.tNode ∧
      inst.εr = 20 ∧
      inst.εv = 5 / 1000 ∧
      inst.ΔrMin = 10 ∧
      inst.ΔrMax = 200 ∧
      (inst.P 0).hfemAccel (inst.xHat0 0).1 0 ≠ 0 ∧
      (∃ XNode UNode XTraj,
        inst.IsContinuousSepFeasible XNode UNode XTraj ∧
        inst.IsHierarchicalFeasible {0} 0 XNode UNode XTraj ∧
        totalControlCost UNode = 0) ∧
      inst.optimalCostUnconstrained = 0 ∧
      inst.optimalCostNodal = 0 ∧
      inst.optimalCostContinuous = 0 ∧
      inst.optimalCostHierarchical {0} 0 = 0 := by
  let phase : Fin 2 → ℝ := ![0, Real.pi / 3]
  let tNode : Fin 6 → ℝ := fun k ↦ (k.1 : ℝ)
  let xBsln : Fin 2 → ℝ → Dynamics.SpacecraftState := fun i t ↦ circularKeplerState (phase i) t
  let inst : MvgpInstance Empty 2 6 :=
    { P := fun _ ↦ circularKeplerParams
      tNode := tNode
      xHat0 := fun i ↦ xBsln i 0
      xBsln := xBsln
      εr := 20
      εv := 5 / 1000
      ΔrMin := 10
      ΔrMax := 200 }
  have hstrict : StrictMono tNode := by
    intro a b hab
    exact Nat.cast_lt.2 hab
  have hacc0 : (inst.P 0).hfemAccel (inst.xHat0 0).1 0 ≠ 0 := by
    intro hzero
    have hval : circularKeplerParams.hfemAccel (circularKeplerPos 0 0) 0 =
        -circularKeplerPos 0 0 := circularKeplerParams_hfemAccel 0 0
    have hz : (-circularKeplerPos 0 0) 0 = 0 := by
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) (hval.symm.trans hzero)
      exact h0
    change -(100 * Real.cos ((0 : ℝ) + 0)) = 0 at hz
    rw [add_zero, Real.cos_zero] at hz
    norm_num at hz
  have hfeasCont : inst.IsContinuousSepFeasible
      (fun k i ↦ inst.xBsln i (inst.tNode k))
      0
      (fun t i ↦ inst.xBsln i t) :=
    inst.isContinuousSepFeasible_of_natural_baseline hstrict.monotone
      (by norm_num) (by norm_num)
      (fun _ i ↦ by
        change xBsln i ((0 : ℕ) : ℝ) = xBsln i 0
        rw [Nat.cast_zero])
      (fun i τ _ ↦ (hasDerivAt_circularKeplerState (phase i) τ).hasDerivWithinAt)
      (fun i ↦ (continuous_circularKeplerField (phase i)).continuousOn)
      (fun p hp t _ ↦ by
        rw [mem_distinctPairs] at hp
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hp
        · change (10 : ℝ) ≤ ‖circularKeplerPos 0 t - circularKeplerPos (Real.pi / 3) t‖
          rw [norm_circularKeplerPos_sub_pi_div_three]; norm_num
        · change (10 : ℝ) ≤ ‖circularKeplerPos (Real.pi / 3) t - circularKeplerPos 0 t‖
          rw [norm_sub_rev, norm_circularKeplerPos_sub_pi_div_three]; norm_num)
      (fun p hp t _ ↦ by
        rw [mem_distinctPairs] at hp
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hp
        · change ‖circularKeplerPos 0 t - circularKeplerPos (Real.pi / 3) t‖ ≤ (200 : ℝ)
          rw [norm_circularKeplerPos_sub_pi_div_three]; norm_num
        · change ‖circularKeplerPos (Real.pi / 3) t - circularKeplerPos 0 t‖ ≤ (200 : ℝ)
          rw [norm_sub_rev, norm_circularKeplerPos_sub_pi_div_three]; norm_num)
  have hfeasHier : inst.IsHierarchicalFeasible {0} 0
      (fun k i ↦ inst.xBsln i (inst.tNode k))
      0
      (fun t i ↦ inst.xBsln i t) :=
    ⟨hfeasCont, fun _ _ _ ↦ rfl⟩
  have hfeasNodal := hfeasCont.toIsNodalSepFeasible hstrict.monotone
  have hfeasUncon := hfeasNodal.toIsUnconstrainedSepFeasible
  have hcost0 : totalControlCost (0 : Fin 6 → Dynamics.MultiVehicleControl 2) = 0 :=
    totalControlCost_zero 2 6
  have hoptUncon : inst.optimalCostUnconstrained = 0 :=
    sInf_eq_zero_of_zero_mem ⟨_, 0, _, hfeasUncon, hcost0.symm⟩
      (by rintro c ⟨_, U, _, _, rfl⟩; exact totalControlCost_nonneg U)
  have hoptNodal : inst.optimalCostNodal = 0 :=
    sInf_eq_zero_of_zero_mem ⟨_, 0, _, hfeasNodal, hcost0.symm⟩
      (by rintro c ⟨_, U, _, _, rfl⟩; exact totalControlCost_nonneg U)
  have hoptCont : inst.optimalCostContinuous = 0 :=
    sInf_eq_zero_of_zero_mem ⟨_, 0, _, hfeasCont, hcost0.symm⟩
      (by rintro c ⟨_, U, _, _, rfl⟩; exact totalControlCost_nonneg U)
  have hoptHier : inst.optimalCostHierarchical {0} 0 = 0 :=
    sInf_eq_zero_of_zero_mem ⟨_, 0, _, hfeasHier, hcost0.symm⟩
      (by rintro c ⟨_, U, _, _, rfl⟩; exact totalControlCost_nonneg U)
  refine ⟨inst, by norm_num [inst, circularKeplerParams],
    by norm_num [inst, circularKeplerParams], hstrict, rfl, rfl, rfl, rfl, hacc0,
    ⟨_, 0, _, hfeasCont, hfeasHier, hcost0⟩, hoptUncon, hoptNodal, hoptCont, hoptHier⟩

end ConcreteInstantiation

end GuidanceProblem

end Papers.arxiv_2509_14730

end
