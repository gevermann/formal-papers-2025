module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingqi Liu, Tianlu Pan, Jingjun Tan, Renxin
   Zhong, Can Chen, "Integrated Take-off Management and Trajectory Optimization for Merging
   Control in Urban Air Mobility Corridors", arXiv:2508.15395v1, https://arxiv.org/abs/2508.15395v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15395.ObservationZoneAndSafety
public import Papers.arxiv_2508_15395.AttitudeUplift

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Trajectory Admissibility, Merging-Pair Classification, and Validity Equivalence

Formalization of Problem 1 trajectory admissibility, literal source thrust bounds vs. physical
thrust bounds, minimum admissible arrival times, the merging-pair validity principle, three-way
tactical pair classification, and Proposition 3.1 (equivalence between validity and timely
reachability of the farthest merging point) from Liu, Pan, Tan, Zhong, and Chen
(`arXiv:2508.15395v1`), proved under standard Lean axioms.

## Main declarations

- **Trajectory admissibility & minimum arrival time**: `IsProb1Admissible`,
  `IsProb1Admissible.exists_thrust_pitch`, `IsProb1SourceAdmissible`,
  `sourceThrustBounds_iff_physical_of_phi_zero`, `admissibleArrivalTimes`, `minTimeToPoint`,
  `admissibleArrivalTimes_bddBelow`, `minTimeToPoint_le_of_exists`, `exists_of_minTimeToPoint_lt`,
  `exists_le_iff_minTimeToPoint_le_of_attained`.
- **Validity principle & three-way classification**: `MeetsValidityPrinciple`,
  `meetsValidityPrinciple_iff_minTimeToPoint`, `ReachesFarthestMergeInTime`,
  `reachesFarthestMergeInTime_iff_minTimeToPoint`,
  `meetsValidityPrinciple_of_reachesFarthestMergeInTime`, `IsSafeValidMergingPair`,
  `IsFailedMergingPair`, `IsUnsafeMergingPair`, `classifyMergingPair`,
  `mergingPair_classification_trichotomy`.
- **Proposition 3.1**: `proposition_3_1`, `proposition_3_1_empty_obs`,
  `proposition_3_1_of_passesTerminalSafety`, `proposition_3_1_of_init_safety`,
  `proposition_3_1_minTimeToPoint`.
-/

public section

namespace Papers.arxiv_2508_15395

/-! ### 1. Trajectory admissibility and minimum arrival times -/

section TrajectoryAdmissibility

/-- Admissibility of a planar take-off climb and merging trajectory `(x, z, vx, vz, ux, uz)` on
`[t_v, t_f]` reaching `(x_target, G.corridorTopZ)` at speed `(h_k.vx, 0)`, subject to piecewise
double-integrator dynamics (off a finite breakpoint set `F`), continuity on `[t_v, t_f]`, speed
and climb-rate bounds, thrust disk constraint, collision avoidance with `(h_k, h_next)` and all
`c ∈ obsPos`, TM-section range bounds, OLS clearance, and boundary conditions. -/
@[expose] def IsProb1Admissible (G : CorridorGeometry) (E : EvtolVehicle)
    (h_k h_next : CorridorAircraft) (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (t_v t_f x_target : ℝ) (x z vx vz ux uz : ℝ → ℝ) : Prop :=
  t_v ≤ t_f ∧
  (∃ F : Finset ℝ,
    IsDoubleIntegratorMotion (Set.Ioo t_v t_f \ (F : Set ℝ)) x z vx vz ux uz E.g G.φ) ∧
  ContinuousOn x (Set.Icc t_v t_f) ∧ ContinuousOn z (Set.Icc t_v t_f) ∧
  ContinuousOn vx (Set.Icc t_v t_f) ∧ ContinuousOn vz (Set.Icc t_v t_f) ∧
  (∀ t ∈ Set.Icc t_v t_f,
    Real.sqrt (vx t ^ 2 + vz t ^ 2) ≤ E.V_max ∧
    (E.m * ux t) ^ 2 + (E.m * uz t) ^ 2 ≤
      E.F_max ^ 2 - (E.m * E.g * Real.sin G.φ) ^ 2 ∧
    vz t * Real.cos G.φ < E.roc_max ∧
    G.s_f ^ 2 ≤ (x t - h_k.x t) ^ 2 + (z t - h_k.z t) ^ 2 ∧
    G.s_f ^ 2 ≤ (x t - h_next.x t) ^ 2 + (z t - h_next.z t) ^ 2 ∧
    (∀ c ∈ obsPos, G.s_f ^ 2 ≤ (x t - c t 0) ^ 2 + (z t - c t 1) ^ 2) ∧
    0 ≤ x t ∧ x t ≤ G.L_m ∧ 0 ≤ z t ∧ z t ≤ G.corridorTopZ ∧
    x t * Real.tan G.Θ_dep ≤ z t * Real.cos G.φ) ∧
  x t_v = 0 ∧ z t_v = 0 ∧ vx t_v = 0 ∧ vz t_v = E.v_TOSS ∧
  x t_f = x_target ∧ z t_f = G.corridorTopZ ∧ vx t_f = h_k.vx ∧ vz t_f = 0
/-- Definitional expansion of `IsProb1Admissible`. -/
theorem isProb1Admissible_def (G : CorridorGeometry) (E : EvtolVehicle)
    (h_k h_next : CorridorAircraft) (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (t_v t_f x_target : ℝ) (x z vx vz ux uz : ℝ → ℝ) :
    IsProb1Admissible G E h_k h_next obsPos t_v t_f x_target x z vx vz ux uz ↔
      t_v ≤ t_f ∧
      (∃ F : Finset ℝ,
        IsDoubleIntegratorMotion (Set.Ioo t_v t_f \ (F : Set ℝ)) x z vx vz ux uz E.g G.φ) ∧
      ContinuousOn x (Set.Icc t_v t_f) ∧ ContinuousOn z (Set.Icc t_v t_f) ∧
      ContinuousOn vx (Set.Icc t_v t_f) ∧ ContinuousOn vz (Set.Icc t_v t_f) ∧
      (∀ t ∈ Set.Icc t_v t_f,
        Real.sqrt (vx t ^ 2 + vz t ^ 2) ≤ E.V_max ∧
        (E.m * ux t) ^ 2 + (E.m * uz t) ^ 2 ≤
          E.F_max ^ 2 - (E.m * E.g * Real.sin G.φ) ^ 2 ∧
        vz t * Real.cos G.φ < E.roc_max ∧
        G.s_f ^ 2 ≤ (x t - h_k.x t) ^ 2 + (z t - h_k.z t) ^ 2 ∧
        G.s_f ^ 2 ≤ (x t - h_next.x t) ^ 2 + (z t - h_next.z t) ^ 2 ∧
        (∀ c ∈ obsPos, G.s_f ^ 2 ≤ (x t - c t 0) ^ 2 + (z t - c t 1) ^ 2) ∧
        0 ≤ x t ∧ x t ≤ G.L_m ∧ 0 ≤ z t ∧ z t ≤ G.corridorTopZ ∧
        x t * Real.tan G.Θ_dep ≤ z t * Real.cos G.φ) ∧
      x t_v = 0 ∧ z t_v = 0 ∧ vx t_v = 0 ∧ vz t_v = E.v_TOSS ∧
      x t_f = x_target ∧ z t_f = G.corridorTopZ ∧ vx t_f = h_k.vx ∧ vz t_f = 0 :=
  Iff.rfl

/-- Every admissible planar trajectory lifts pointwise on `[t_v, t_f]` to physical thrust
`F ∈ [E.m * |E.g * sin G.φ|, E.F_max]` and tip-path-plane pitch `θ ∈ [-π, π]`. -/
theorem IsProb1Admissible.exists_thrust_pitch {G : CorridorGeometry} {E : EvtolVehicle}
    {h_k h_next : CorridorAircraft} {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {t_v t_f x_target : ℝ} {x z vx vz ux uz : ℝ → ℝ}
    (hE : IsWellFormedEvtolVehicle E)
    (hadm : IsProb1Admissible G E h_k h_next obsPos t_v t_f x_target x z vx vz ux uz)
    {t : ℝ} (ht : t ∈ Set.Icc t_v t_f) :
    let F := upliftThrust E.m E.g G.φ (ux t) (uz t)
    (E.m * |E.g * Real.sin G.φ| ≤ F ∧ F ≤ E.F_max) ∧
      ∃ θ : ℝ, -Real.pi ≤ θ ∧ θ ≤ Real.pi ∧
        toDoubleIntegratorU E.m E.g G.φ F θ = (ux t, uz t) ∧
        (uz t ≠ 0 → Real.tan θ = ux t / uz t) := by
  have hE' := (isWellFormedEvtolVehicle_iff E).mp hE
  exact exists_thrust_pitch_of_doubleIntegratorU hE'.1.1 hE'.1.2.1.le (hadm.2.2.2.2.2.2.1 t ht).2.1

/-- Literal Problem 1 admissibility predicate in physical variables `(F, θ)` using the source
thrust constraint `0 ≤ F t ∧ F t ≤ Real.sqrt (E.F_max ^ 2 - (E.m * E.g * Real.sin G.φ) ^ 2)`. -/
@[expose] noncomputable def IsProb1SourceAdmissible (G : CorridorGeometry) (E : EvtolVehicle)
    (h_k h_next : CorridorAircraft) (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (t_v t_f x_target : ℝ) (x z vx vz F θ : ℝ → ℝ) : Prop :=
  t_v ≤ t_f ∧
  (∃ S : Finset ℝ, IsReducedPlanarMotion (Set.Ioo t_v t_f \ (S : Set ℝ))
    x z vx vz F θ E.m E.g G.φ) ∧
  ContinuousOn x (Set.Icc t_v t_f) ∧ ContinuousOn z (Set.Icc t_v t_f) ∧
  ContinuousOn vx (Set.Icc t_v t_f) ∧ ContinuousOn vz (Set.Icc t_v t_f) ∧
  (∀ t ∈ Set.Icc t_v t_f,
    Real.sqrt (vx t ^ 2 + vz t ^ 2) ≤ E.V_max ∧
    (-Real.pi ≤ θ t ∧ θ t ≤ Real.pi) ∧
    (0 ≤ F t ∧ F t ≤ Real.sqrt (E.F_max ^ 2 - (E.m * E.g * Real.sin G.φ) ^ 2)) ∧
    vz t * Real.cos G.φ < E.roc_max ∧
    G.s_f ^ 2 ≤ (x t - h_k.x t) ^ 2 + (z t - h_k.z t) ^ 2 ∧
    G.s_f ^ 2 ≤ (x t - h_next.x t) ^ 2 + (z t - h_next.z t) ^ 2 ∧
    (∀ c ∈ obsPos, G.s_f ^ 2 ≤ (x t - c t 0) ^ 2 + (z t - c t 1) ^ 2) ∧
    0 ≤ x t ∧ x t ≤ G.L_m ∧ 0 ≤ z t ∧ z t ≤ G.corridorTopZ ∧
    x t * Real.tan G.Θ_dep ≤ z t * Real.cos G.φ) ∧
  x t_v = 0 ∧ z t_v = 0 ∧ vx t_v = 0 ∧ vz t_v = E.v_TOSS ∧
  x t_f = x_target ∧ z t_f = G.corridorTopZ ∧ vx t_f = h_k.vx ∧ vz t_f = 0
/-- Definitional expansion of `IsProb1SourceAdmissible`. -/
theorem isProb1SourceAdmissible_def (G : CorridorGeometry) (E : EvtolVehicle)
    (h_k h_next : CorridorAircraft) (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (t_v t_f x_target : ℝ) (x z vx vz F θ : ℝ → ℝ) :
    IsProb1SourceAdmissible G E h_k h_next obsPos t_v t_f x_target x z vx vz F θ ↔
      t_v ≤ t_f ∧
      (∃ S : Finset ℝ, IsReducedPlanarMotion (Set.Ioo t_v t_f \ (S : Set ℝ))
        x z vx vz F θ E.m E.g G.φ) ∧
      ContinuousOn x (Set.Icc t_v t_f) ∧ ContinuousOn z (Set.Icc t_v t_f) ∧
      ContinuousOn vx (Set.Icc t_v t_f) ∧ ContinuousOn vz (Set.Icc t_v t_f) ∧
      (∀ t ∈ Set.Icc t_v t_f,
        Real.sqrt (vx t ^ 2 + vz t ^ 2) ≤ E.V_max ∧
        (-Real.pi ≤ θ t ∧ θ t ≤ Real.pi) ∧
        (0 ≤ F t ∧ F t ≤ Real.sqrt (E.F_max ^ 2 - (E.m * E.g * Real.sin G.φ) ^ 2)) ∧
        vz t * Real.cos G.φ < E.roc_max ∧
        G.s_f ^ 2 ≤ (x t - h_k.x t) ^ 2 + (z t - h_k.z t) ^ 2 ∧
        G.s_f ^ 2 ≤ (x t - h_next.x t) ^ 2 + (z t - h_next.z t) ^ 2 ∧
        (∀ c ∈ obsPos, G.s_f ^ 2 ≤ (x t - c t 0) ^ 2 + (z t - c t 1) ^ 2) ∧
        0 ≤ x t ∧ x t ≤ G.L_m ∧ 0 ≤ z t ∧ z t ≤ G.corridorTopZ ∧
        x t * Real.tan G.Θ_dep ≤ z t * Real.cos G.φ) ∧
      x t_v = 0 ∧ z t_v = 0 ∧ vx t_v = 0 ∧ vz t_v = E.v_TOSS ∧
      x t_f = x_target ∧ z t_f = G.corridorTopZ ∧ vx t_f = h_k.vx ∧ vz t_f = 0 :=
  Iff.rfl

/-- When `G.φ = 0` and `0 ≤ E.F_max`, the literal source thrust interval
`[0, Real.sqrt (E.F_max ^ 2 - (E.m * E.g * Real.sin G.φ) ^ 2)]` agrees with the physical
thrust interval `[E.m * |E.g * Real.sin G.φ|, E.F_max]`. -/
theorem sourceThrustBounds_iff_physical_of_phi_zero
    {G : CorridorGeometry} {E : EvtolVehicle} {F : ℝ}
    (hφ : G.φ = 0) (hFmax : 0 ≤ E.F_max) :
    (0 ≤ F ∧ F ≤ Real.sqrt (E.F_max ^ 2 - (E.m * E.g * Real.sin G.φ) ^ 2)) ↔
      (E.m * |E.g * Real.sin G.φ| ≤ F ∧ F ≤ E.F_max) := by
  rw [hφ, Real.sin_zero, mul_zero, mul_zero, abs_zero, mul_zero, zero_pow two_ne_zero, sub_zero,
    Real.sqrt_sq hFmax]

/-- Set of arrival times `t_f` admitting an admissible take-off climb and merging trajectory to
longitudinal target `x_target`. -/
@[expose] def admissibleArrivalTimes (G : CorridorGeometry) (E : EvtolVehicle)
    (h_k h_next : CorridorAircraft) (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (t_v x_target : ℝ) : Set ℝ :=
  {t_f : ℝ | ∃ x z vx vz ux uz,
    IsProb1Admissible G E h_k h_next obsPos t_v t_f x_target x z vx vz ux uz}
/-- Definitional expansion of `admissibleArrivalTimes`. -/
theorem admissibleArrivalTimes_def (G : CorridorGeometry) (E : EvtolVehicle)
    (h_k h_next : CorridorAircraft) (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (t_v x_target : ℝ) :
    admissibleArrivalTimes G E h_k h_next obsPos t_v x_target =
      {t_f : ℝ | ∃ x z vx vz ux uz,
        IsProb1Admissible G E h_k h_next obsPos t_v t_f x_target x z vx vz ux uz} := rfl

/-- Minimum admissible arrival time `sInf (admissibleArrivalTimes ...)` to reach `x_target`. -/
@[expose] noncomputable def minTimeToPoint (G : CorridorGeometry) (E : EvtolVehicle)
    (h_k h_next : CorridorAircraft) (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (t_v x_target : ℝ) : ℝ :=
  sInf (admissibleArrivalTimes G E h_k h_next obsPos t_v x_target)
/-- Definitional expansion of `minTimeToPoint`. -/
theorem minTimeToPoint_def (G : CorridorGeometry) (E : EvtolVehicle)
    (h_k h_next : CorridorAircraft) (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (t_v x_target : ℝ) :
    minTimeToPoint G E h_k h_next obsPos t_v x_target =
      sInf (admissibleArrivalTimes G E h_k h_next obsPos t_v x_target) := rfl

/-- Every admissible arrival time is at least `t_v`, so `admissibleArrivalTimes` is bounded below.
-/
theorem admissibleArrivalTimes_bddBelow (G : CorridorGeometry) (E : EvtolVehicle)
    (h_k h_next : CorridorAircraft) (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (t_v x_target : ℝ) :
    BddBelow (admissibleArrivalTimes G E h_k h_next obsPos t_v x_target) :=
  ⟨t_v, fun _ ⟨_, _, _, _, _, _, hadm⟩ ↦ hadm.1⟩

/-- Any admissible arrival time `t_f ≤ T` bounds `minTimeToPoint ≤ T`. -/
theorem minTimeToPoint_le_of_exists {G : CorridorGeometry} {E : EvtolVehicle}
    {h_k h_next : CorridorAircraft} {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {t_v x_target T : ℝ}
    (hex : ∃ t_f, t_f ≤ T ∧ ∃ x z vx vz ux uz,
      IsProb1Admissible G E h_k h_next obsPos t_v t_f x_target x z vx vz ux uz) :
    minTimeToPoint G E h_k h_next obsPos t_v x_target ≤ T := by
  obtain ⟨t_f, ht_le, hmem⟩ := hex
  exact le_trans (csInf_le (admissibleArrivalTimes_bddBelow G E h_k h_next obsPos t_v x_target)
    hmem) ht_le

/-- If `admissibleArrivalTimes` is nonempty and `minTimeToPoint < T`, there exists an admissible
arrival time strictly before `T`. -/
theorem exists_of_minTimeToPoint_lt {G : CorridorGeometry} {E : EvtolVehicle}
    {h_k h_next : CorridorAircraft} {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {t_v x_target T : ℝ}
    (hne : (admissibleArrivalTimes G E h_k h_next obsPos t_v x_target).Nonempty)
    (hlt : minTimeToPoint G E h_k h_next obsPos t_v x_target < T) :
    ∃ t_f, t_f < T ∧ ∃ x z vx vz ux uz,
      IsProb1Admissible G E h_k h_next obsPos t_v t_f x_target x z vx vz ux uz := by
  obtain ⟨t_f, hmem, hlt'⟩ := exists_lt_of_csInf_lt hne hlt
  exact ⟨t_f, hlt', hmem⟩

/-- When the minimum time is attained in `admissibleArrivalTimes`, existence of an arrival time
`≤ T` is equivalent to `minTimeToPoint ≤ T`. -/
theorem exists_le_iff_minTimeToPoint_le_of_attained {G : CorridorGeometry} {E : EvtolVehicle}
    {h_k h_next : CorridorAircraft} {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {t_v x_target T : ℝ}
    (hatt : minTimeToPoint G E h_k h_next obsPos t_v x_target ∈
      admissibleArrivalTimes G E h_k h_next obsPos t_v x_target) :
    (∃ t_f, t_f ≤ T ∧ ∃ x z vx vz ux uz,
      IsProb1Admissible G E h_k h_next obsPos t_v t_f x_target x z vx vz ux uz) ↔
      minTimeToPoint G E h_k h_next obsPos t_v x_target ≤ T :=
  ⟨minTimeToPoint_le_of_exists, fun hle ↦ ⟨_, hle, hatt⟩⟩

end TrajectoryAdmissibility

/-! ### 2. Merging-pair validity principle, classification, and Proposition 3.1 -/

section ValidityPrincipleAndProposition31

/-- **Validity principle for a candidate merging pair**: there exists a feasible point
`p_f = [x'_f, corridorTopZ]` with `0 ≤ x'_f ≤ G.L_m` such that the merging eVTOL can reach
`p_{lf} = [x'_f - G.L_s, corridorTopZ]` via an admissible trajectory no later than `h_k` reaches
`p_f`. -/
@[expose] def MeetsValidityPrinciple (G : CorridorGeometry) (E : EvtolVehicle)
    (h_k h_next : CorridorAircraft) (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (t_v t_q : ℝ) : Prop :=
  ∃ x'_f, 0 ≤ x'_f ∧ x'_f ≤ G.L_m ∧
    ∃ t_f, t_v ≤ t_f ∧ t_f ≤ reachTime h_k x'_f t_q ∧
      ∃ x z vx vz ux uz,
        IsProb1Admissible G E h_k h_next obsPos t_v t_f (x'_f - G.L_s) x z vx vz ux uz
/-- Definitional expansion of `MeetsValidityPrinciple`. -/
theorem meetsValidityPrinciple_def (G : CorridorGeometry) (E : EvtolVehicle)
    (h_k h_next : CorridorAircraft) (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (t_v t_q : ℝ) :
    MeetsValidityPrinciple G E h_k h_next obsPos t_v t_q ↔
      ∃ x'_f, 0 ≤ x'_f ∧ x'_f ≤ G.L_m ∧
        ∃ t_f, t_v ≤ t_f ∧ t_f ≤ reachTime h_k x'_f t_q ∧
          ∃ x z vx vz ux uz,
            IsProb1Admissible G E h_k h_next obsPos t_v t_f (x'_f - G.L_s) x z vx vz ux uz :=
  Iff.rfl

/-- Minimum-time characterization of `MeetsValidityPrinciple` whenever minimum arrival times are
attained. -/
theorem meetsValidityPrinciple_iff_minTimeToPoint {G : CorridorGeometry} {E : EvtolVehicle}
    {h_k h_next : CorridorAircraft} {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {t_v t_q : ℝ}
    (hatt : ∀ x'_f, 0 ≤ x'_f → x'_f ≤ G.L_m →
      (admissibleArrivalTimes G E h_k h_next obsPos t_v (x'_f - G.L_s)).Nonempty →
      minTimeToPoint G E h_k h_next obsPos t_v (x'_f - G.L_s) ∈
        admissibleArrivalTimes G E h_k h_next obsPos t_v (x'_f - G.L_s)) :
    MeetsValidityPrinciple G E h_k h_next obsPos t_v t_q ↔
      ∃ x'_f, 0 ≤ x'_f ∧ x'_f ≤ G.L_m ∧
        (admissibleArrivalTimes G E h_k h_next obsPos t_v (x'_f - G.L_s)).Nonempty ∧
        minTimeToPoint G E h_k h_next obsPos t_v (x'_f - G.L_s) ≤ reachTime h_k x'_f t_q := by
  constructor
  · rintro ⟨x'_f, hx0, hxLm, t_f, _, ht_reach, hadm⟩
    exact ⟨x'_f, hx0, hxLm, ⟨t_f, hadm⟩, minTimeToPoint_le_of_exists ⟨t_f, ht_reach, hadm⟩⟩
  · rintro ⟨x'_f, hx0, hxLm, hne, hmin⟩
    obtain ⟨x, z, vx, vz, ux, uz, hadm⟩ := hatt x'_f hx0 hxLm hne
    exact ⟨x'_f, hx0, hxLm, _, hadm.1, hmin, x, z, vx, vz, ux, uz, hadm⟩

/-- **Farthest allowable merge reachability**: the merging eVTOL can reach `p^a = [G.L_m - G.L_s,
G.corridorTopZ]` via an admissible trajectory no later than `exitTime G h_k t_q`. -/
@[expose] def ReachesFarthestMergeInTime (G : CorridorGeometry) (E : EvtolVehicle)
    (h_k h_next : CorridorAircraft) (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (t_v t_q : ℝ) : Prop :=
  ∃ t_f, t_v ≤ t_f ∧ t_f ≤ exitTime G h_k t_q ∧
    ∃ x z vx vz ux uz,
      IsProb1Admissible G E h_k h_next obsPos t_v t_f (G.L_m - G.L_s) x z vx vz ux uz
/-- Definitional expansion of `ReachesFarthestMergeInTime`. -/
theorem reachesFarthestMergeInTime_def (G : CorridorGeometry) (E : EvtolVehicle)
    (h_k h_next : CorridorAircraft) (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (t_v t_q : ℝ) :
    ReachesFarthestMergeInTime G E h_k h_next obsPos t_v t_q ↔
      ∃ t_f, t_v ≤ t_f ∧ t_f ≤ exitTime G h_k t_q ∧
        ∃ x z vx vz ux uz,
          IsProb1Admissible G E h_k h_next obsPos t_v t_f (G.L_m - G.L_s) x z vx vz ux uz :=
  Iff.rfl

/-- Minimum-time characterization of `ReachesFarthestMergeInTime` whenever the minimum arrival time
at `G.L_m - G.L_s` is attained. -/
theorem reachesFarthestMergeInTime_iff_minTimeToPoint {G : CorridorGeometry} {E : EvtolVehicle}
    {h_k h_next : CorridorAircraft} {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {t_v t_q : ℝ}
    (hatt : minTimeToPoint G E h_k h_next obsPos t_v (G.L_m - G.L_s) ∈
      admissibleArrivalTimes G E h_k h_next obsPos t_v (G.L_m - G.L_s)) :
    ReachesFarthestMergeInTime G E h_k h_next obsPos t_v t_q ↔
      minTimeToPoint G E h_k h_next obsPos t_v (G.L_m - G.L_s) ≤ exitTime G h_k t_q := by
  constructor
  · rintro ⟨t_f, _, hle, hadm⟩
    exact minTimeToPoint_le_of_exists ⟨t_f, hle, hadm⟩
  · intro hle
    obtain ⟨x, z, vx, vz, ux, uz, hadm⟩ := hatt
    exact ⟨_, hadm.1, hle, x, z, vx, vz, ux, uz, hadm⟩

/-- Unconditional sufficiency of reaching the farthest allowable merge point `G.L_m - G.L_s`
before `exitTime G h_k t_q` for `MeetsValidityPrinciple`, assuming `0 ≤ G.L_m`. -/
theorem meetsValidityPrinciple_of_reachesFarthestMergeInTime
    {G : CorridorGeometry} {E : EvtolVehicle}
    {h_k h_next : CorridorAircraft} {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {t_v t_q : ℝ}
    (hLm : 0 ≤ G.L_m)
    (hreach : ReachesFarthestMergeInTime G E h_k h_next obsPos t_v t_q) :
    MeetsValidityPrinciple G E h_k h_next obsPos t_v t_q := by
  rcases hreach with ⟨t_f, htv_f, htf_exit, x, z, vx, vz, ux, uz, hadm⟩
  refine ⟨G.L_m, hLm, le_rfl, t_f, htv_f, ?_, x, z, vx, vz, ux, uz, hadm⟩
  simpa only [reachTime_Lm] using htf_exit

/-- A candidate merging pair is *safe and valid* if it passes terminal safety and satisfies
`MeetsValidityPrinciple`. -/
@[expose] def IsSafeValidMergingPair (G : CorridorGeometry) (E : EvtolVehicle)
    (h_k h_next : CorridorAircraft) (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (t_v t_q : ℝ) : Prop :=
  PassesTerminalSafety G h_k h_next ∧ MeetsValidityPrinciple G E h_k h_next obsPos t_v t_q
/-- Definitional expansion of `IsSafeValidMergingPair`. -/
theorem isSafeValidMergingPair_def (G : CorridorGeometry) (E : EvtolVehicle)
    (h_k h_next : CorridorAircraft) (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (t_v t_q : ℝ) :
    IsSafeValidMergingPair G E h_k h_next obsPos t_v t_q ↔
      PassesTerminalSafety G h_k h_next ∧ MeetsValidityPrinciple G E h_k h_next obsPos t_v t_q :=
  Iff.rfl

/-- A candidate merging pair is *failed* if it passes terminal safety but fails
`MeetsValidityPrinciple`. -/
@[expose] def IsFailedMergingPair (G : CorridorGeometry) (E : EvtolVehicle)
    (h_k h_next : CorridorAircraft) (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (t_v t_q : ℝ) : Prop :=
  PassesTerminalSafety G h_k h_next ∧ ¬ MeetsValidityPrinciple G E h_k h_next obsPos t_v t_q
/-- Definitional expansion of `IsFailedMergingPair`. -/
theorem isFailedMergingPair_def (G : CorridorGeometry) (E : EvtolVehicle)
    (h_k h_next : CorridorAircraft) (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (t_v t_q : ℝ) :
    IsFailedMergingPair G E h_k h_next obsPos t_v t_q ↔
      PassesTerminalSafety G h_k h_next ∧ ¬ MeetsValidityPrinciple G E h_k h_next obsPos t_v t_q :=
  Iff.rfl

/-- A candidate merging pair is *unsafe* if its terminal gap falls strictly below `2 * G.L_s`. -/
@[expose] def IsUnsafeMergingPair (G : CorridorGeometry) (h_k h_next : CorridorAircraft) : Prop :=
  ¬ PassesTerminalSafety G h_k h_next
/-- Definitional expansion of `IsUnsafeMergingPair`. -/
theorem isUnsafeMergingPair_def (G : CorridorGeometry) (h_k h_next : CorridorAircraft) :
    IsUnsafeMergingPair G h_k h_next ↔ ¬ PassesTerminalSafety G h_k h_next := Iff.rfl

/-- Classifier assigning each candidate merging pair `(h_k, h_next)` to its unique
`MergingPairCategory`. -/
@[expose] noncomputable def classifyMergingPair (G : CorridorGeometry) (E : EvtolVehicle)
    (h_k h_next : CorridorAircraft) (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (t_v t_q : ℝ) : MergingPairCategory :=
  let _ := Classical.propDecidable
  if PassesTerminalSafety G h_k h_next then
    if MeetsValidityPrinciple G E h_k h_next obsPos t_v t_q then .safeAndValid else .failedPair
  else .unsafePair
/-- Definitional expansion of `classifyMergingPair`. -/
theorem classifyMergingPair_def (G : CorridorGeometry) (E : EvtolVehicle)
    (h_k h_next : CorridorAircraft) (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (t_v t_q : ℝ) :
    classifyMergingPair G E h_k h_next obsPos t_v t_q =
      let _ := Classical.propDecidable
      if PassesTerminalSafety G h_k h_next then
        if MeetsValidityPrinciple G E h_k h_next obsPos t_v t_q then .safeAndValid else .failedPair
      else .unsafePair := rfl

/-- Exact exhaustive and mutually exclusive characterization of `classifyMergingPair` across the
three merging-pair categories. -/
theorem mergingPair_classification_trichotomy (G : CorridorGeometry) (E : EvtolVehicle)
    (h_k h_next : CorridorAircraft) (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (t_v t_q : ℝ) :
    (classifyMergingPair G E h_k h_next obsPos t_v t_q = .safeAndValid ↔
        IsSafeValidMergingPair G E h_k h_next obsPos t_v t_q) ∧
      (classifyMergingPair G E h_k h_next obsPos t_v t_q = .failedPair ↔
        IsFailedMergingPair G E h_k h_next obsPos t_v t_q) ∧
      (classifyMergingPair G E h_k h_next obsPos t_v t_q = .unsafePair ↔
        IsUnsafeMergingPair G h_k h_next) := by
  classical
  simp only [classifyMergingPair_def, isSafeValidMergingPair_def, isFailedMergingPair_def,
    isUnsafeMergingPair_def]
  by_cases hs : PassesTerminalSafety G h_k h_next <;>
    by_cases hv : MeetsValidityPrinciple G E h_k h_next obsPos t_v t_q <;> simp [hs, hv]

private lemma ite_pos' {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun h' ↦ absurd h h'

private lemma ite_neg' {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun h' ↦ absurd h' h

private lemma continuousOn_concat {f₁ f₂ : ℝ → ℝ} {t_v t_f t_a : ℝ}
    (hv : t_v ≤ t_f) (ha : t_f ≤ t_a)
    (hc₁ : ContinuousOn f₁ (Set.Icc t_v t_f)) (hc₂ : ContinuousOn f₂ (Set.Icc t_f t_a))
    (hmatch : f₁ t_f = f₂ t_f) :
    ContinuousOn (fun t ↦ if t ≤ t_f then f₁ t else f₂ t) (Set.Icc t_v t_a) := by
  rw [(Set.Icc_union_Icc_eq_Icc hv ha).symm]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · exact hc₁.congr fun t ht ↦ ite_pos' ht.2
  · refine hc₂.congr fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · exact (ite_pos' le_rfl).trans hmatch
    · exact ite_neg' (not_le.mpr hlt)

private lemma isDoubleIntegratorMotion_concat
    {F : Finset ℝ} {t_v t_f t_a x'_f : ℝ} {G : CorridorGeometry} {E : EvtolVehicle}
    {h_k : CorridorAircraft} {x z vx vz ux uz : ℝ → ℝ}
    (hdyn : IsDoubleIntegratorMotion (Set.Ioo t_v t_f \ (F : Set ℝ)) x z vx vz ux uz E.g G.φ) :
    IsDoubleIntegratorMotion (Set.Ioo t_v t_a \ ((insert t_f F : Finset ℝ) : Set ℝ))
      (fun t ↦ if t ≤ t_f then x t else (x'_f - G.L_s) + h_k.vx * (t - t_f))
      (fun t ↦ if t ≤ t_f then z t else G.corridorTopZ)
      (fun t ↦ if t ≤ t_f then vx t else h_k.vx)
      (fun t ↦ if t ≤ t_f then vz t else 0)
      (fun t ↦ if t ≤ t_f then ux t else 0)
      (fun t ↦ if t ≤ t_f then uz t else E.g * Real.cos G.φ)
      E.g G.φ := by
  rw [isDoubleIntegratorMotion_def] at hdyn ⊢
  intro t ht
  have hntf : t ≠ t_f := fun heq ↦ ht.2 (Finset.mem_coe.mpr (by simp [heq]))
  have hnF : t ∉ F := fun hmem ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hmem))
  rcases lt_or_gt_of_ne hntf with hlt | hgt
  · have hev : Set.Iio t_f ∈ nhds t := Iio_mem_nhds hlt
    have hd := hdyn t ⟨⟨ht.1.1, hlt⟩, hnF⟩
    rw [ite_pos' hlt.le, ite_pos' hlt.le, ite_pos' hlt.le, ite_pos' hlt.le]
    exact ⟨hd.1.congr_of_eventuallyEq (Filter.eventually_of_mem hev fun _ hs ↦ ite_pos' hs.le),
      hd.2.1.congr_of_eventuallyEq (Filter.eventually_of_mem hev fun _ hs ↦ ite_pos' hs.le),
      hd.2.2.1.congr_of_eventuallyEq (Filter.eventually_of_mem hev fun _ hs ↦ ite_pos' hs.le),
      hd.2.2.2.congr_of_eventuallyEq (Filter.eventually_of_mem hev fun _ hs ↦ ite_pos' hs.le)⟩
  · have hev : Set.Ioi t_f ∈ nhds t := Ioi_mem_nhds hgt
    have hnl : ¬ t ≤ t_f := not_le.mpr hgt
    have hdx : HasDerivAt (fun s ↦ (x'_f - G.L_s) + h_k.vx * (s - t_f)) h_k.vx t := by
      have hsub : HasDerivAt (fun s ↦ s - t_f) 1 t := by
        simpa using (hasDerivAt_id t).fun_sub (hasDerivAt_const t t_f)
      simpa using (hasDerivAt_const t (x'_f - G.L_s)).fun_add (hsub.const_mul h_k.vx)
    rw [ite_neg' hnl, ite_neg' hnl, ite_neg' hnl, ite_neg' hnl, sub_self]
    exact ⟨hdx.congr_of_eventuallyEq
        (Filter.eventually_of_mem hev fun _ hs ↦ ite_neg' (not_le.mpr hs)),
      (hasDerivAt_const t G.corridorTopZ).congr_of_eventuallyEq
        (Filter.eventually_of_mem hev fun _ hs ↦ ite_neg' (not_le.mpr hs)),
      (hasDerivAt_const t h_k.vx).congr_of_eventuallyEq
        (Filter.eventually_of_mem hev fun _ hs ↦ ite_neg' (not_le.mpr hs)),
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem hev fun _ hs ↦ ite_neg' (not_le.mpr hs))⟩

/-- **Necessary and sufficient validity condition**: when `(h_k, h_next)` satisfies the safety
principle `IsSafePair G h_k h_next t_f` on any merging-validity witness `(x'_f, t_f)` and
concurrent obstacle trajectories `obsPos` stay clear of the post-merge cruise segment
`[t_f, t_f + (G.L_m - x'_f) / h_k.vx]`, the merging pair satisfies `MeetsValidityPrinciple` if and
only if it satisfies `ReachesFarthestMergeInTime`. -/
theorem proposition_3_1
    {G : CorridorGeometry} {E : EvtolVehicle}
    {h_k h_next : CorridorAircraft} {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {t_v t_q : ℝ}
    (hG : IsWellFormedGeometry G) (hE : IsWellFormedEvtolVehicle E)
    (hk : IsCorridorCruising G h_k) (hnext : IsCorridorCruising G h_next)
    (hsafe : ∀ ⦃x'_f t_f x z vx vz ux uz⦄,
      0 ≤ x'_f → x'_f ≤ G.L_m → t_v ≤ t_f → t_f ≤ reachTime h_k x'_f t_q →
      IsProb1Admissible G E h_k h_next obsPos t_v t_f (x'_f - G.L_s) x z vx vz ux uz →
      IsSafePair G h_k h_next t_f)
    (hobs : ∀ ⦃x'_f t_f x z vx vz ux uz⦄,
      0 ≤ x'_f → x'_f ≤ G.L_m → t_v ≤ t_f → t_f ≤ reachTime h_k x'_f t_q →
      IsProb1Admissible G E h_k h_next obsPos t_v t_f (x'_f - G.L_s) x z vx vz ux uz →
      ∀ c ∈ obsPos, ∀ t ∈ Set.Icc t_f (t_f + (G.L_m - x'_f) / h_k.vx),
        G.s_f ^ 2 ≤ ((x'_f - G.L_s) + h_k.vx * (t - t_f) - c t 0) ^ 2 +
          (G.corridorTopZ - c t 1) ^ 2) :
    MeetsValidityPrinciple G E h_k h_next obsPos t_v t_q ↔
      ReachesFarthestMergeInTime G E h_k h_next obsPos t_v t_q := by
  rcases (isWellFormedGeometry_iff G).mp hG with
    ⟨⟨_, _⟩, ⟨hLm_pos, _⟩, ⟨hsf_pos, hsfLs⟩, ⟨hφ_bd, hΘ0, hΘpi⟩, hOLS⟩
  rcases (isWellFormedEvtolVehicle_iff E).mp hE with
    ⟨⟨hm_pos, _, _, hg_pos⟩, _, _, hroc_pos, hmg_lt⟩
  constructor
  · rintro ⟨x'_f, hx'_0, hx'_Lm, t_f, htv_f, htf_reach, x, z, vx, vz, ux, uz, hadm⟩
    rcases eq_or_lt_of_le hx'_Lm with rfl | hx'_lt
    · exact ⟨t_f, htv_f, by simpa only [reachTime_Lm] using htf_reach, x, z, vx, vz, ux, uz, hadm⟩
    · have hadm0 := hadm
      obtain ⟨_, ⟨F, hdyn⟩, hcx, hcz, hcvx, hcvz, hpt,
        hxtv, hztv, hvxtv, hvztv, hxtf, hztf, hvxtf, hvztf⟩ := hadm
      let t_a := t_f + (G.L_m - x'_f) / h_k.vx
      have hta_gt : t_f < t_a := lt_add_of_pos_right _ (div_pos (sub_pos.mpr hx'_lt) hk.vx_pos)
      have hta_le_exit : t_a ≤ exitTime G h_k t_q := by
        dsimp [t_a]; rw [exitTime_eq_reachTime_add G h_k x'_f t_q]; linarith only [htf_reach]
      have htv_a : t_v ≤ t_a := le_trans htv_f hta_gt.le
      have hpt_f := hpt t_f (Set.right_mem_Icc.mpr htv_f)
      have hvmax : h_k.vx ≤ E.V_max := by
        have hs := hpt_f.1
        rw [hvxtf, hvztf, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hk.vx_pos.le] at hs
        exact hs
      have hsafe_Icc : ∀ s ∈ Set.Icc t_f (exitTime G h_k h_k.t0),
          2 * G.L_s ≤ pairLength h_k h_next s := by
        have hlt_exit : t_f < exitTime G h_k h_k.t0 := by
          rw [← exitTime_const G hk.vx_pos.ne' t_q]; exact lt_of_lt_of_le hta_gt hta_le_exit
        have hcont_pair : Continuous (pairLength h_k h_next) := by
          change Continuous (fun t ↦ pairLength h_k h_next t)
          simp only [pairLength_def, CorridorAircraft.x_def]; fun_prop
        rw [← closure_Ioo hlt_exit.ne]
        exact (isClosed_le continuous_const hcont_pair).closure_subset_iff.mpr
          (hsafe hx'_0 hx'_Lm htv_f htf_reach hadm0)
      let x_c := fun t ↦ if t ≤ t_f then x t else (x'_f - G.L_s) + h_k.vx * (t - t_f)
      let z_c := fun t ↦ if t ≤ t_f then z t else G.corridorTopZ
      let vx_c := fun t ↦ if t ≤ t_f then vx t else h_k.vx
      let vz_c := fun t ↦ if t ≤ t_f then vz t else 0
      let ux_c := fun t ↦ if t ≤ t_f then ux t else 0
      let uz_c := fun t ↦ if t ≤ t_f then uz t else E.g * Real.cos G.φ
      refine ⟨t_a, htv_a, hta_le_exit, x_c, z_c, vx_c, vz_c, ux_c, uz_c,
        htv_a, ⟨insert t_f F, isDoubleIntegratorMotion_concat hdyn⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine continuousOn_concat htv_f hta_gt.le hcx ?_ (by simp [hxtf])
        exact Continuous.continuousOn (continuous_const.add
          (continuous_const.mul (continuous_id.sub continuous_const)))
      · exact continuousOn_concat htv_f hta_gt.le hcz continuousOn_const hztf
      · exact continuousOn_concat htv_f hta_gt.le hcvx continuousOn_const hvxtf
      · exact continuousOn_concat htv_f hta_gt.le hcvz continuousOn_const hvztf
      · intro t ht
        by_cases htf : t ≤ t_f
        · dsimp only [x_c, z_c, vx_c, vz_c, ux_c, uz_c]
          rw [ite_pos' htf, ite_pos' htf, ite_pos' htf, ite_pos' htf, ite_pos' htf, ite_pos' htf]
          exact hpt t ⟨ht.1, htf⟩
        · have hgt : t_f < t := lt_of_not_ge htf
          dsimp only [x_c, z_c, vx_c, vz_c, ux_c, uz_c]
          rw [ite_neg' htf, ite_neg' htf, ite_neg' htf, ite_neg' htf, ite_neg' htf, ite_neg' htf]
          have hspeed : Real.sqrt (h_k.vx ^ 2 + 0 ^ 2) ≤ E.V_max := by
            rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hk.vx_pos.le]; exact hvmax
          have hdisk : (E.m * 0) ^ 2 + (E.m * (E.g * Real.cos G.φ)) ^ 2 ≤
              E.F_max ^ 2 - (E.m * E.g * Real.sin G.φ) ^ 2 := by
            rw [mul_zero, zero_pow two_ne_zero, zero_add]
            have hsc : (E.m * (E.g * Real.cos G.φ)) ^ 2 + (E.m * E.g * Real.sin G.φ) ^ 2 =
                (E.m * E.g) ^ 2 := by
              linear_combination (E.m * E.g) ^ 2 * Real.cos_sq_add_sin_sq G.φ
            linarith only [hsc, pow_le_pow_left₀ (mul_nonneg hm_pos.le hg_pos.le) hmg_lt.le 2]
          have hdiff_k : (x'_f - G.L_s) + h_k.vx * (t - t_f) - h_k.x t = x t_f - h_k.x t_f := by
            rw [hxtf]; linarith only [h_k.x_sub_x t t_f]
          have hk_f := hpt_f.2.2.2.1
          rw [hztf, hk.z_eq t_f, sub_self, zero_pow two_ne_zero, add_zero] at hk_f
          have hk_sep : G.s_f ^ 2 ≤
              ((x'_f - G.L_s) + h_k.vx * (t - t_f) - h_k.x t) ^ 2 +
                (G.corridorTopZ - h_k.z t) ^ 2 := by
            rw [hdiff_k, hk.z_eq t, sub_self, zero_pow two_ne_zero, add_zero]; exact hk_f
          have hnext_sep : G.s_f ^ 2 ≤
              ((x'_f - G.L_s) + h_k.vx * (t - t_f) - h_next.x t) ^ 2 +
                (G.corridorTopZ - h_next.z t) ^ 2 := by
            have hk_gap_le : h_k.x t - ((x'_f - G.L_s) + h_k.vx * (t - t_f)) ≤ G.L_s := by
              rw [← neg_sub ((x'_f - G.L_s) + h_k.vx * (t - t_f)) (h_k.x t), hdiff_k, hxtf]
              linarith only [x_le_of_le_reachTime hk.vx_pos htf_reach]
            have hpair_t : 2 * G.L_s ≤ h_k.x t - h_next.x t := by
              have ht_exit' : t ∈ Set.Icc t_f (exitTime G h_k h_k.t0) := ⟨hgt.le, le_trans ht.2
                (by rw [← exitTime_const G hk.vx_pos.ne' t_q]; exact hta_le_exit)⟩
              simpa only [pairLength_def] using hsafe_Icc t ht_exit'
            have hnext_horiz : G.s_f ≤ (x'_f - G.L_s) + h_k.vx * (t - t_f) - h_next.x t := by
              rcases le_or_gt (x t_f) (h_k.x t_f) with hle | hlt
              · linarith only [hsfLs, hk_gap_le, hpair_t]
              · have hdiff_pos : G.s_f ≤ x t_f - h_k.x t_f := by
                  have hsq := sq_le_sq.mp hk_f
                  rwa [abs_of_pos hsf_pos, abs_of_pos (sub_pos.mpr hlt)] at hsq
                linarith only [hdiff_pos, hdiff_k, hpair_t, show 0 ≤ 2 * G.L_s by
                  linarith only [hsf_pos, hsfLs]]
            rw [hnext.z_eq t, sub_self, zero_pow two_ne_zero, add_zero]
            exact pow_le_pow_left₀ hsf_pos.le hnext_horiz 2
          have hx_nonneg : 0 ≤ (x'_f - G.L_s) + h_k.vx * (t - t_f) := by
            rw [← hxtf]
            exact add_nonneg hpt_f.2.2.2.2.2.2.1 (mul_nonneg hk.vx_pos.le (sub_nonneg.mpr hgt.le))
          have hx_le_far : (x'_f - G.L_s) + h_k.vx * (t - t_f) ≤ G.L_m - G.L_s := by
            have hdt : t - t_f ≤ (G.L_m - x'_f) / h_k.vx := by
              have := ht.2; dsimp [t_a] at this; linarith only [this]
            linarith only [(mul_le_mul_of_nonneg_left hdt hk.vx_pos.le).trans_eq
              (mul_div_cancel₀ _ hk.vx_pos.ne')]
          have hols : ((x'_f - G.L_s) + h_k.vx * (t - t_f)) * Real.tan G.Θ_dep ≤
              G.corridorTopZ * Real.cos G.φ := by
            rw [G.corridorTopZ_mul_cos (cos_pos_of_abs_lt_pi_div_two hφ_bd).ne']
            exact le_trans (mul_le_mul_of_nonneg_right hx_le_far
              (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hΘ0 hΘpi.le)) hOLS
          exact ⟨hspeed, hdisk, by rw [zero_mul]; exact hroc_pos, hk_sep, hnext_sep,
            fun c hc ↦ hobs hx'_0 hx'_Lm htv_f htf_reach hadm0 c hc t ⟨hgt.le, ht.2⟩,
            hx_nonneg, by linarith only [hx_le_far, hsf_pos, hsfLs],
            hG.corridorTopZ_pos.le, le_rfl, hols⟩
      · dsimp only [x_c, z_c, vx_c, vz_c]
        rw [ite_pos' htv_f, ite_pos' htv_f, ite_pos' htv_f, ite_pos' htv_f]
        refine ⟨hxtv, hztv, hvxtv, hvztv, ?_, ?_, ?_, ?_⟩ <;> split_ifs with hle
        · exact False.elim ((not_le_of_gt hta_gt) hle)
        · dsimp [t_a]
          have : t_f + (G.L_m - x'_f) / h_k.vx - t_f = (G.L_m - x'_f) / h_k.vx := by ring
          rw [this, mul_div_cancel₀ _ hk.vx_pos.ne']; ring
        · exact False.elim ((not_le_of_gt hta_gt) hle)
        · rfl
        · exact False.elim ((not_le_of_gt hta_gt) hle)
        · rfl
        · exact False.elim ((not_le_of_gt hta_gt) hle)
        · rfl
  · exact meetsValidityPrinciple_of_reachesFarthestMergeInTime hLm_pos.le

/-- **Necessary and sufficient validity condition (no unmerged obstacles)**: when `obsPos = []`,
no post-merge obstacle clearance hypothesis is required. -/
theorem proposition_3_1_empty_obs
    {G : CorridorGeometry} {E : EvtolVehicle}
    {h_k h_next : CorridorAircraft} {t_v t_q : ℝ}
    (hG : IsWellFormedGeometry G) (hE : IsWellFormedEvtolVehicle E)
    (hk : IsCorridorCruising G h_k) (hnext : IsCorridorCruising G h_next)
    (hsafe : ∀ ⦃x'_f t_f x z vx vz ux uz⦄,
      0 ≤ x'_f → x'_f ≤ G.L_m → t_v ≤ t_f → t_f ≤ reachTime h_k x'_f t_q →
      IsProb1Admissible G E h_k h_next [] t_v t_f (x'_f - G.L_s) x z vx vz ux uz →
      IsSafePair G h_k h_next t_f) :
    MeetsValidityPrinciple G E h_k h_next [] t_v t_q ↔
      ReachesFarthestMergeInTime G E h_k h_next [] t_v t_q :=
  proposition_3_1 hG hE hk hnext hsafe fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc ↦ by simp at hc

/-- **Necessary and sufficient validity condition (non-increasing pair-length regime)**: when
`h_k.vx ≤ h_next.vx` and `(h_k, h_next)` passes the terminal safety check, `IsSafePair` holds
automatically for every merge completion time. -/
theorem proposition_3_1_of_passesTerminalSafety
    {G : CorridorGeometry} {E : EvtolVehicle}
    {h_k h_next : CorridorAircraft} {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {t_v t_q : ℝ}
    (hG : IsWellFormedGeometry G) (hE : IsWellFormedEvtolVehicle E)
    (hk : IsCorridorCruising G h_k) (hnext : IsCorridorCruising G h_next)
    (hv : h_k.vx ≤ h_next.vx) (hpass : PassesTerminalSafety G h_k h_next)
    (hobs : ∀ ⦃x'_f t_f x z vx vz ux uz⦄,
      0 ≤ x'_f → x'_f ≤ G.L_m → t_v ≤ t_f → t_f ≤ reachTime h_k x'_f t_q →
      IsProb1Admissible G E h_k h_next obsPos t_v t_f (x'_f - G.L_s) x z vx vz ux uz →
      ∀ c ∈ obsPos, ∀ t ∈ Set.Icc t_f (t_f + (G.L_m - x'_f) / h_k.vx),
        G.s_f ^ 2 ≤ ((x'_f - G.L_s) + h_k.vx * (t - t_f) - c t 0) ^ 2 +
          (G.corridorTopZ - c t 1) ^ 2) :
    MeetsValidityPrinciple G E h_k h_next obsPos t_v t_q ↔
      ReachesFarthestMergeInTime G E h_k h_next obsPos t_v t_q :=
  proposition_3_1 hG hE hk hnext
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ isSafePair_of_passesTerminalSafety hv hpass) hobs

/-- **Necessary and sufficient validity condition (non-decreasing pair-length regime)**: when
`h_next.vx ≤ h_k.vx` and the initial separation at `t_f ≥ t_v` is at least `2 * G.L_s`,
`IsSafePair` holds automatically via `isSafePair_of_le_of_init`. -/
theorem proposition_3_1_of_init_safety
    {G : CorridorGeometry} {E : EvtolVehicle}
    {h_k h_next : CorridorAircraft} {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {t_v t_q : ℝ}
    (hG : IsWellFormedGeometry G) (hE : IsWellFormedEvtolVehicle E)
    (hk : IsCorridorCruising G h_k) (hnext : IsCorridorCruising G h_next)
    (hv : h_next.vx ≤ h_k.vx)
    (hinit : ∀ t_f, t_v ≤ t_f → 2 * G.L_s ≤ pairLength h_k h_next t_f)
    (hobs : ∀ ⦃x'_f t_f x z vx vz ux uz⦄,
      0 ≤ x'_f → x'_f ≤ G.L_m → t_v ≤ t_f → t_f ≤ reachTime h_k x'_f t_q →
      IsProb1Admissible G E h_k h_next obsPos t_v t_f (x'_f - G.L_s) x z vx vz ux uz →
      ∀ c ∈ obsPos, ∀ t ∈ Set.Icc t_f (t_f + (G.L_m - x'_f) / h_k.vx),
        G.s_f ^ 2 ≤ ((x'_f - G.L_s) + h_k.vx * (t - t_f) - c t 0) ^ 2 +
          (G.corridorTopZ - c t 1) ^ 2) :
    MeetsValidityPrinciple G E h_k h_next obsPos t_v t_q ↔
      ReachesFarthestMergeInTime G E h_k h_next obsPos t_v t_q :=
  proposition_3_1 hG hE hk hnext
    (fun _ _ _ _ _ _ _ _ _ _ htv _ _ ↦ isSafePair_of_le_of_init hv (hinit _ htv)) hobs

/-- **Necessary and sufficient validity condition in minimum-time form**: when the minimum arrival
time at `G.L_m - G.L_s` is attained, `MeetsValidityPrinciple` holds if and only if
`minTimeToPoint G E h_k h_next obsPos t_v (G.L_m - G.L_s) ≤ exitTime G h_k t_q`. -/
theorem proposition_3_1_minTimeToPoint
    {G : CorridorGeometry} {E : EvtolVehicle}
    {h_k h_next : CorridorAircraft} {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {t_v t_q : ℝ}
    (hG : IsWellFormedGeometry G) (hE : IsWellFormedEvtolVehicle E)
    (hk : IsCorridorCruising G h_k) (hnext : IsCorridorCruising G h_next)
    (hatt : minTimeToPoint G E h_k h_next obsPos t_v (G.L_m - G.L_s) ∈
      admissibleArrivalTimes G E h_k h_next obsPos t_v (G.L_m - G.L_s))
    (hsafe : ∀ ⦃x'_f t_f x z vx vz ux uz⦄,
      0 ≤ x'_f → x'_f ≤ G.L_m → t_v ≤ t_f → t_f ≤ reachTime h_k x'_f t_q →
      IsProb1Admissible G E h_k h_next obsPos t_v t_f (x'_f - G.L_s) x z vx vz ux uz →
      IsSafePair G h_k h_next t_f)
    (hobs : ∀ ⦃x'_f t_f x z vx vz ux uz⦄,
      0 ≤ x'_f → x'_f ≤ G.L_m → t_v ≤ t_f → t_f ≤ reachTime h_k x'_f t_q →
      IsProb1Admissible G E h_k h_next obsPos t_v t_f (x'_f - G.L_s) x z vx vz ux uz →
      ∀ c ∈ obsPos, ∀ t ∈ Set.Icc t_f (t_f + (G.L_m - x'_f) / h_k.vx),
        G.s_f ^ 2 ≤ ((x'_f - G.L_s) + h_k.vx * (t - t_f) - c t 0) ^ 2 +
          (G.corridorTopZ - c t 1) ^ 2) :
    MeetsValidityPrinciple G E h_k h_next obsPos t_v t_q ↔
      minTimeToPoint G E h_k h_next obsPos t_v (G.L_m - G.L_s) ≤ exitTime G h_k t_q :=
  (proposition_3_1 hG hE hk hnext hsafe hobs).trans
    (reachesFarthestMergeInTime_iff_minTimeToPoint hatt)

end ValidityPrincipleAndProposition31

end Papers.arxiv_2508_15395
