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

public import Papers.arxiv_2508_15395.MergingPairValidity

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Operational Optimal Control Formulations and Cost Functional Comparison (`arXiv:2508.15395v1`)

Physical thrust-pitch vs. double-integrator optimal control admissibility predicates, source-vs.-
physical thrust equivalence at zero tilt (`φ = 0`), operational trajectory uplift, and exact
objective-functional comparison between physical and double-integrator formulations from Liu, Pan,
Tan, Zhong, and Chen (`arXiv:2508.15395v1`), proved under standard Lean axioms.

## Main declarations

- **Physical vs. double-integrator admissibility**: `IsProb1PhysicalAdmissible`,
  `prob1Physical_equiv_prob3`, `isProb1SourceAdmissible_iff_physical_of_phi_zero`.
- **Operational control formulations**: `IsProb2Admissible`,
  `isProb2Admissible_iff_isProb1PhysicalAdmissible`, `IsProb4Admissible`,
  `isProb4Admissible_iff_isProb1Admissible`, `prob2_equiv_prob4_admissible`,
  `isProb4Admissible_exists_uplift`, `isProb4Admissible_of_reachTime`,
  `exists_isProb2Admissible_of_reachTime`.
- **Cost functional comparison**: `prob2Cost`, `prob4Cost`, `prob2Cost_eq_prob4Cost_add`,
  `prob2Cost_eq_prob4Cost_of_phi_zero`, `prob2Cost_le_iff_prob4Cost_le_of_phi_zero`.
-/

public section

namespace Papers.arxiv_2508_15395

section OptimalControlAndCost

/-- Admissibility predicate for the physical minimum-time take-off climb and merging problem in
thrust `F` and tip-path-plane pitch angle `θ` over `[t_v, t_f]`, using the reduced planar
dynamics and the physical thrust lower/upper bounds `E.m * |E.g * sin G.φ| ≤ F t ≤ E.F_max`. -/
def IsProb1PhysicalAdmissible (G : CorridorGeometry) (E : EvtolVehicle)
    (h_k h_next : CorridorAircraft) (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (t_v t_f x_target : ℝ) (x z vx vz F θ : ℝ → ℝ) : Prop :=
  t_v ≤ t_f ∧ (∃ S : Finset ℝ, IsReducedPlanarMotion (Set.Ioo t_v t_f \ (S : Set ℝ))
    x z vx vz F θ E.m E.g G.φ) ∧
  ContinuousOn x (Set.Icc t_v t_f) ∧ ContinuousOn z (Set.Icc t_v t_f) ∧
  ContinuousOn vx (Set.Icc t_v t_f) ∧ ContinuousOn vz (Set.Icc t_v t_f) ∧
  (∀ t ∈ Set.Icc t_v t_f, Real.sqrt (vx t ^ 2 + vz t ^ 2) ≤ E.V_max ∧
    (-Real.pi ≤ θ t ∧ θ t ≤ Real.pi) ∧ (E.m * |E.g * Real.sin G.φ| ≤ F t ∧ F t ≤ E.F_max) ∧
    vz t * Real.cos G.φ < E.roc_max ∧ G.s_f ^ 2 ≤ (x t - h_k.x t) ^ 2 + (z t - h_k.z t) ^ 2 ∧
    G.s_f ^ 2 ≤ (x t - h_next.x t) ^ 2 + (z t - h_next.z t) ^ 2 ∧
    (∀ c ∈ obsPos, G.s_f ^ 2 ≤ (x t - c t 0) ^ 2 + (z t - c t 1) ^ 2) ∧
    0 ≤ x t ∧ x t ≤ G.L_m ∧ 0 ≤ z t ∧ z t ≤ G.corridorTopZ ∧
    x t * Real.tan G.Θ_dep ≤ z t * Real.cos G.φ) ∧
  x t_v = 0 ∧ z t_v = 0 ∧ vx t_v = 0 ∧ vz t_v = E.v_TOSS ∧
  x t_f = x_target ∧ z t_f = G.corridorTopZ ∧ vx t_f = h_k.vx ∧ vz t_f = 0

/-- Definitional expansion of `IsProb1PhysicalAdmissible`. -/
theorem isProb1PhysicalAdmissible_def (G : CorridorGeometry) (E : EvtolVehicle)
    (h_k h_next : CorridorAircraft) (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (t_v t_f x_target : ℝ) (x z vx vz F θ : ℝ → ℝ) :
    IsProb1PhysicalAdmissible G E h_k h_next obsPos t_v t_f x_target x z vx vz F θ ↔
      t_v ≤ t_f ∧ (∃ S : Finset ℝ, IsReducedPlanarMotion (Set.Ioo t_v t_f \ (S : Set ℝ))
        x z vx vz F θ E.m E.g G.φ) ∧
      ContinuousOn x (Set.Icc t_v t_f) ∧ ContinuousOn z (Set.Icc t_v t_f) ∧
      ContinuousOn vx (Set.Icc t_v t_f) ∧ ContinuousOn vz (Set.Icc t_v t_f) ∧
      (∀ t ∈ Set.Icc t_v t_f, Real.sqrt (vx t ^ 2 + vz t ^ 2) ≤ E.V_max ∧
        (-Real.pi ≤ θ t ∧ θ t ≤ Real.pi) ∧ (E.m * |E.g * Real.sin G.φ| ≤ F t ∧ F t ≤ E.F_max) ∧
        vz t * Real.cos G.φ < E.roc_max ∧ G.s_f ^ 2 ≤ (x t - h_k.x t) ^ 2 + (z t - h_k.z t) ^ 2 ∧
        G.s_f ^ 2 ≤ (x t - h_next.x t) ^ 2 + (z t - h_next.z t) ^ 2 ∧
        (∀ c ∈ obsPos, G.s_f ^ 2 ≤ (x t - c t 0) ^ 2 + (z t - c t 1) ^ 2) ∧
        0 ≤ x t ∧ x t ≤ G.L_m ∧ 0 ≤ z t ∧ z t ≤ G.corridorTopZ ∧
        x t * Real.tan G.Θ_dep ≤ z t * Real.cos G.φ) ∧
      x t_v = 0 ∧ z t_v = 0 ∧ vx t_v = 0 ∧ vz t_v = E.v_TOSS ∧
      x t_f = x_target ∧ z t_f = G.corridorTopZ ∧ vx t_f = h_k.vx ∧ vz t_f = 0 := Iff.rfl

private lemma prob1Physical_to_prob1 {G : CorridorGeometry} {E : EvtolVehicle}
    {h_k h_next : CorridorAircraft} {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {t_v t_f x_target : ℝ} {x z vx vz F θ : ℝ → ℝ} (hm_pos : 0 < E.m)
    (hadm : IsProb1PhysicalAdmissible G E h_k h_next obsPos t_v t_f x_target x z vx vz F θ) :
    IsProb1Admissible G E h_k h_next obsPos t_v t_f x_target x z vx vz
      (fun t ↦ (toDoubleIntegratorU E.m E.g G.φ (F t) (θ t)).1)
      (fun t ↦ (toDoubleIntegratorU E.m E.g G.φ (F t) (θ t)).2) := by
  rcases hadm with ⟨htv, ⟨S, hred⟩, hcx, hcz, hcvx, hcvz, hpt, hbc⟩
  refine ⟨htv, ⟨S, isDoubleIntegratorMotion_of_isReducedPlanarMotion hred⟩,
    hcx, hcz, hcvx, hcvz, fun t ht ↦ ?_, hbc⟩
  rcases hpt t ht with ⟨hspd, _, hFbd, hroc, hhk, hhn, hobs, hx0, hxLm, hz0, hztop, hols⟩
  exact ⟨hspd, (toDoubleIntegratorU_mem_disk (θ := θ t) hm_pos hFbd.1 hFbd.2).1,
    hroc, hhk, hhn, hobs, hx0, hxLm, hz0, hztop, hols⟩

private lemma prob1_to_prob1Physical {G : CorridorGeometry} {E : EvtolVehicle}
    {h_k h_next : CorridorAircraft} {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {t_v t_f x_target : ℝ} {x z vx vz ux uz : ℝ → ℝ} (hE : IsWellFormedEvtolVehicle E)
    (hadm : IsProb1Admissible G E h_k h_next obsPos t_v t_f x_target x z vx vz ux uz) :
    ∃ θ : ℝ → ℝ, IsProb1PhysicalAdmissible G E h_k h_next obsPos t_v t_f x_target
      x z vx vz (fun t ↦ upliftThrust E.m E.g G.φ (ux t) (uz t)) θ := by
  classical
  rcases hadm with ⟨htv, ⟨S, hdi⟩, hcx, hcz, hcvx, hcvz, hpt, hbc⟩
  have hθ_pt : ∀ t : ℝ, ∃ θt : ℝ, (t ∈ Set.Icc t_v t_f →
      (-Real.pi ≤ θt ∧ θt ≤ Real.pi) ∧ toDoubleIntegratorU E.m E.g G.φ
        (upliftThrust E.m E.g G.φ (ux t) (uz t)) θt = (ux t, uz t)) := fun t ↦ by
    by_cases ht : t ∈ Set.Icc t_v t_f
    · obtain ⟨_, θt, hlo, hhi, hto, _⟩ := IsProb1Admissible.exists_thrust_pitch hE
        ⟨htv, ⟨S, hdi⟩, hcx, hcz, hcvx, hcvz, hpt, hbc⟩ ht
      exact ⟨θt, fun _ ↦ ⟨⟨hlo, hhi⟩, hto⟩⟩
    · exact ⟨0, fun h ↦ absurd h ht⟩
  choose θ hθ_spec using hθ_pt
  refine ⟨θ, htv, ⟨S, ?_⟩, hcx, hcz, hcvx, hcvz, fun t ht ↦ ?_, hbc⟩
  · rw [isReducedPlanarMotion_def]; rw [isDoubleIntegratorMotion_def] at hdi
    intro t ht
    have hto := (hθ_spec t ⟨ht.1.1.le, ht.1.2.le⟩).2
    have h1 := congrArg Prod.fst hto; have h2 := congrArg Prod.snd hto
    rw [toDoubleIntegratorU_fst] at h1; rw [toDoubleIntegratorU_snd] at h2
    rcases hdi t ht with ⟨hx, hz, hvx, hvz⟩
    exact ⟨hx, hz, by simpa only [h1] using hvx, by simpa only [h2] using hvz⟩
  · rcases hpt t ht with ⟨hspd, _, hroc, hhk, hhn, hobs, hx0, hxLm, hz0, hztop, hols⟩
    exact ⟨hspd, (hθ_spec t ht).1, (IsProb1Admissible.exists_thrust_pitch hE
      ⟨htv, ⟨S, hdi⟩, hcx, hcz, hcvx, hcvz, hpt, hbc⟩ ht).1,
      hroc, hhk, hhn, hobs, hx0, hxLm, hz0, hztop, hols⟩

/-- **Physical-to-double-integrator trajectory equivalence**: under well-formed vehicle
parameters, a state trajectory `(x, z, vx, vz)` is physically admissible in thrust and pitch
`(F, θ)` if and only if it is admissible in double-integrator control variables `(ux, uz)`. -/
theorem prob1Physical_equiv_prob3 {G : CorridorGeometry} {E : EvtolVehicle}
    {h_k h_next : CorridorAircraft} {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {t_v t_f x_target : ℝ} {x z vx vz : ℝ → ℝ} (hE : IsWellFormedEvtolVehicle E) :
    (∃ F θ, IsProb1PhysicalAdmissible G E h_k h_next obsPos t_v t_f x_target x z vx vz F θ) ↔
      (∃ ux uz, IsProb1Admissible G E h_k h_next obsPos t_v t_f x_target x z vx vz ux uz) := by
  have hm_pos : 0 < E.m := ((isWellFormedEvtolVehicle_iff E).mp hE).1.1
  exact ⟨fun ⟨_, _, hadm⟩ ↦ ⟨_, _, prob1Physical_to_prob1 hm_pos hadm⟩, fun ⟨_, _, hadm⟩ ↦
    let ⟨θ, hphys⟩ := prob1_to_prob1Physical hE hadm; ⟨_, θ, hphys⟩⟩

/-- When the climb plane is vertical (`G.φ = 0`) and `0 ≤ E.F_max`, literal source admissibility
`IsProb1SourceAdmissible` is equivalent to physical admissibility `IsProb1PhysicalAdmissible`. -/
theorem isProb1SourceAdmissible_iff_physical_of_phi_zero
    {G : CorridorGeometry} {E : EvtolVehicle}
    {h_k h_next : CorridorAircraft} {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {t_v t_f x_target : ℝ} {x z vx vz F θ : ℝ → ℝ}
    (hφ : G.φ = 0) (hFmax : 0 ≤ E.F_max) :
    IsProb1SourceAdmissible G E h_k h_next obsPos t_v t_f x_target x z vx vz F θ ↔
      IsProb1PhysicalAdmissible G E h_k h_next obsPos t_v t_f x_target x z vx vz F θ := by
  rw [isProb1SourceAdmissible_def, isProb1PhysicalAdmissible_def]
  simp only [sourceThrustBounds_iff_physical_of_phi_zero hφ hFmax]

/-- Admissibility predicate for operational optimal control in physical variables `(F, θ)` over
`[t_v, t_f]` targeting the dynamic merging point of `(h_d, h_next)` evaluated from request time
`t_q`, including square-integrability of `F / E.m`. -/
def IsProb2Admissible (G : CorridorGeometry) (E : EvtolVehicle)
    (h_d h_next : CorridorAircraft) (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (t_v t_f t_q : ℝ) (x z vx vz F θ : ℝ → ℝ) : Prop :=
  IsProb1PhysicalAdmissible G E h_d h_next obsPos t_v t_f
    (h_d.x t_q + h_d.vx * (t_f - t_q) - G.L_s) x z vx vz F θ ∧
  IntervalIntegrable (fun t ↦ (F t / E.m) ^ 2) MeasureTheory.volume t_v t_f

/-- Definitional expansion of `IsProb2Admissible`. -/
theorem isProb2Admissible_def (G : CorridorGeometry) (E : EvtolVehicle)
    (h_d h_next : CorridorAircraft) (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (t_v t_f t_q : ℝ) (x z vx vz F θ : ℝ → ℝ) :
    IsProb2Admissible G E h_d h_next obsPos t_v t_f t_q x z vx vz F θ ↔
      t_v ≤ t_f ∧ (∃ S : Finset ℝ, IsReducedPlanarMotion (Set.Ioo t_v t_f \ (S : Set ℝ))
        x z vx vz F θ E.m E.g G.φ) ∧
      ContinuousOn x (Set.Icc t_v t_f) ∧ ContinuousOn z (Set.Icc t_v t_f) ∧
      ContinuousOn vx (Set.Icc t_v t_f) ∧ ContinuousOn vz (Set.Icc t_v t_f) ∧
      IntervalIntegrable (fun t ↦ (F t / E.m) ^ 2) MeasureTheory.volume t_v t_f ∧
      (∀ t ∈ Set.Icc t_v t_f, Real.sqrt (vx t ^ 2 + vz t ^ 2) ≤ E.V_max ∧
        (-Real.pi ≤ θ t ∧ θ t ≤ Real.pi) ∧ (E.m * |E.g * Real.sin G.φ| ≤ F t ∧ F t ≤ E.F_max) ∧
        vz t * Real.cos G.φ < E.roc_max ∧ G.s_f ^ 2 ≤ (x t - h_d.x t) ^ 2 + (z t - h_d.z t) ^ 2 ∧
        G.s_f ^ 2 ≤ (x t - h_next.x t) ^ 2 + (z t - h_next.z t) ^ 2 ∧
        (∀ c ∈ obsPos, G.s_f ^ 2 ≤ (x t - c t 0) ^ 2 + (z t - c t 1) ^ 2) ∧
        0 ≤ x t ∧ x t ≤ G.L_m ∧ 0 ≤ z t ∧ z t ≤ G.corridorTopZ ∧
        x t * Real.tan G.Θ_dep ≤ z t * Real.cos G.φ) ∧
      x t_v = 0 ∧ z t_v = 0 ∧ vx t_v = 0 ∧ vz t_v = E.v_TOSS ∧
      x t_f = h_d.x t_q + h_d.vx * (t_f - t_q) - G.L_s ∧
      z t_f = G.corridorTopZ ∧ vx t_f = h_d.vx ∧ vz t_f = 0 := by
  dsimp [IsProb2Admissible, IsProb1PhysicalAdmissible]; tauto

/-- Characterization of `IsProb2Admissible` via `IsProb1PhysicalAdmissible` and square-integrability
of `F / E.m`. -/
theorem isProb2Admissible_iff_isProb1PhysicalAdmissible (G : CorridorGeometry) (E : EvtolVehicle)
    (h_d h_next : CorridorAircraft) (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (t_v t_f t_q : ℝ) (x z vx vz F θ : ℝ → ℝ) :
    IsProb2Admissible G E h_d h_next obsPos t_v t_f t_q x z vx vz F θ ↔
      IsProb1PhysicalAdmissible G E h_d h_next obsPos t_v t_f
        (h_d.x t_q + h_d.vx * (t_f - t_q) - G.L_s) x z vx vz F θ ∧
      IntervalIntegrable (fun t ↦ (F t / E.m) ^ 2) MeasureTheory.volume t_v t_f := Iff.rfl

/-- Admissibility predicate for operational optimal control in double-integrator variables
`(ux, uz)` over `[t_v, t_f]` targeting the dynamic merging point of `(h_d, h_next)` evaluated from
request time `t_q`, including square-integrability of `ux ^ 2 + uz ^ 2`. -/
def IsProb4Admissible (G : CorridorGeometry) (E : EvtolVehicle)
    (h_d h_next : CorridorAircraft) (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (t_v t_f t_q : ℝ) (x z vx vz ux uz : ℝ → ℝ) : Prop :=
  IsProb1Admissible G E h_d h_next obsPos t_v t_f
    (h_d.x t_q + h_d.vx * (t_f - t_q) - G.L_s) x z vx vz ux uz ∧
  IntervalIntegrable (fun t ↦ ux t ^ 2 + uz t ^ 2) MeasureTheory.volume t_v t_f

/-- Definitional expansion of `IsProb4Admissible`. -/
theorem isProb4Admissible_def (G : CorridorGeometry) (E : EvtolVehicle)
    (h_d h_next : CorridorAircraft) (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (t_v t_f t_q : ℝ) (x z vx vz ux uz : ℝ → ℝ) :
    IsProb4Admissible G E h_d h_next obsPos t_v t_f t_q x z vx vz ux uz ↔
      t_v ≤ t_f ∧ (∃ S : Finset ℝ, IsDoubleIntegratorMotion (Set.Ioo t_v t_f \ (S : Set ℝ))
        x z vx vz ux uz E.g G.φ) ∧
      ContinuousOn x (Set.Icc t_v t_f) ∧ ContinuousOn z (Set.Icc t_v t_f) ∧
      ContinuousOn vx (Set.Icc t_v t_f) ∧ ContinuousOn vz (Set.Icc t_v t_f) ∧
      IntervalIntegrable (fun t ↦ ux t ^ 2 + uz t ^ 2) MeasureTheory.volume t_v t_f ∧
      (∀ t ∈ Set.Icc t_v t_f, Real.sqrt (vx t ^ 2 + vz t ^ 2) ≤ E.V_max ∧
        (E.m * ux t) ^ 2 + (E.m * uz t) ^ 2 ≤ E.F_max ^ 2 - (E.m * E.g * Real.sin G.φ) ^ 2 ∧
        vz t * Real.cos G.φ < E.roc_max ∧ G.s_f ^ 2 ≤ (x t - h_d.x t) ^ 2 + (z t - h_d.z t) ^ 2 ∧
        G.s_f ^ 2 ≤ (x t - h_next.x t) ^ 2 + (z t - h_next.z t) ^ 2 ∧
        (∀ c ∈ obsPos, G.s_f ^ 2 ≤ (x t - c t 0) ^ 2 + (z t - c t 1) ^ 2) ∧
        0 ≤ x t ∧ x t ≤ G.L_m ∧ 0 ≤ z t ∧ z t ≤ G.corridorTopZ ∧
        x t * Real.tan G.Θ_dep ≤ z t * Real.cos G.φ) ∧
      x t_v = 0 ∧ z t_v = 0 ∧ vx t_v = 0 ∧ vz t_v = E.v_TOSS ∧
      x t_f = h_d.x t_q + h_d.vx * (t_f - t_q) - G.L_s ∧
      z t_f = G.corridorTopZ ∧ vx t_f = h_d.vx ∧ vz t_f = 0 := by
  dsimp [IsProb4Admissible]; rw [isProb1Admissible_def]; tauto

/-- Characterization of `IsProb4Admissible` via `IsProb1Admissible` and square-integrability of
`ux ^ 2 + uz ^ 2`. -/
theorem isProb4Admissible_iff_isProb1Admissible (G : CorridorGeometry) (E : EvtolVehicle)
    (h_d h_next : CorridorAircraft) (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (t_v t_f t_q : ℝ) (x z vx vz ux uz : ℝ → ℝ) :
    IsProb4Admissible G E h_d h_next obsPos t_v t_f t_q x z vx vz ux uz ↔
      IsProb1Admissible G E h_d h_next obsPos t_v t_f
        (h_d.x t_q + h_d.vx * (t_f - t_q) - G.L_s) x z vx vz ux uz ∧
      IntervalIntegrable (fun t ↦ ux t ^ 2 + uz t ^ 2) MeasureTheory.volume t_v t_f := Iff.rfl

/-- **Operational trajectory-admissibility equivalence**: under well-formed vehicle parameters,
a state trajectory `(x, z, vx, vz)` is admissible in the physical thrust-pitch operational
formulation if and only if it is admissible in the double-integrator operational formulation. -/
theorem prob2_equiv_prob4_admissible {G : CorridorGeometry} {E : EvtolVehicle}
    {h_d h_next : CorridorAircraft} {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {t_v t_f t_q : ℝ} {x z vx vz : ℝ → ℝ} (hE : IsWellFormedEvtolVehicle E) :
    (∃ F θ, IsProb2Admissible G E h_d h_next obsPos t_v t_f t_q x z vx vz F θ) ↔
      (∃ ux uz, IsProb4Admissible G E h_d h_next obsPos t_v t_f t_q x z vx vz ux uz) := by
  have hm_pos : 0 < E.m := ((isWellFormedEvtolVehicle_iff E).mp hE).1.1
  constructor
  · rintro ⟨F, θ, hadm1p, hintF⟩
    refine ⟨_, _, prob1Physical_to_prob1 hm_pos hadm1p,
      (hintF.sub (intervalIntegrable_const (c := (E.g * Real.sin G.φ) ^ 2))).congr_ae ?_⟩
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [Set.uIoc_of_le hadm1p.1] at ht
    have hFbd := (hadm1p.2.2.2.2.2.2.1 t ⟨ht.1.le, ht.2⟩).2.2.1
    have hsq := upliftThrust_sq E.m E.g G.φ
      (toDoubleIntegratorU E.m E.g G.φ (F t) (θ t)).1
      (toDoubleIntegratorU E.m E.g G.φ (F t) (θ t)).2
    rw [(toDoubleIntegratorU_mem_disk (θ := θ t) hm_pos hFbd.1 hFbd.2).2] at hsq
    field_simp [hm_pos.ne']; linarith [hsq]
  · rintro ⟨ux, uz, hadm1, hint_u⟩
    have hm_ne : E.m ≠ 0 := hm_pos.ne'
    obtain ⟨θ, hadm1p⟩ := prob1_to_prob1Physical hE hadm1
    exact ⟨_, θ, hadm1p,
      (hint_u.add (intervalIntegrable_const (c := (E.g * Real.sin G.φ) ^ 2))).congr_ae
        (Filter.Eventually.of_forall fun t ↦ by
          dsimp only; rw [div_pow, upliftThrust_sq]; field_simp [hm_ne])⟩

/-- Every double-integrator admissible trajectory lifts via `upliftThrust` to a physically
admissible trajectory in `IsProb2Admissible` for some pitch profile `θ`. -/
theorem isProb4Admissible_exists_uplift {G : CorridorGeometry} {E : EvtolVehicle}
    {h_d h_next : CorridorAircraft} {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {t_v t_f t_q : ℝ} {x z vx vz ux uz : ℝ → ℝ} (hE : IsWellFormedEvtolVehicle E)
    (hadm4 : IsProb4Admissible G E h_d h_next obsPos t_v t_f t_q x z vx vz ux uz) :
    ∃ θ : ℝ → ℝ, IsProb2Admissible G E h_d h_next obsPos t_v t_f t_q
      x z vx vz (fun t ↦ upliftThrust E.m E.g G.φ (ux t) (uz t)) θ := by
  have hm_pos : 0 < E.m := ((isWellFormedEvtolVehicle_iff E).mp hE).1.1
  obtain ⟨θ, hadm1p⟩ := prob1_to_prob1Physical hE hadm4.1
  exact ⟨θ, hadm1p,
    (hadm4.2.add (intervalIntegrable_const (c := (E.g * Real.sin G.φ) ^ 2))).congr_ae
      (Filter.Eventually.of_forall fun t ↦ by
        dsimp only; rw [div_pow, upliftThrust_sq]; field_simp [hm_pos.ne'])⟩

/-- Any square-integrable trajectory admissible to `x'_f - G.L_s` at arrival time
`t_f = reachTime h_d x'_f t_q` (with `h_d.vx ≠ 0`) meets the dynamic merging point of `h_d` and
satisfies `IsProb4Admissible`. -/
theorem isProb4Admissible_of_reachTime {G : CorridorGeometry} {E : EvtolVehicle}
    {h_d h_next : CorridorAircraft} {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {t_v x'_f t_q : ℝ} {x z vx vz ux uz : ℝ → ℝ} (hvx : h_d.vx ≠ 0)
    (hadm1 : IsProb1Admissible G E h_d h_next obsPos t_v (reachTime h_d x'_f t_q)
      (x'_f - G.L_s) x z vx vz ux uz)
    (hint : IntervalIntegrable (fun t ↦ ux t ^ 2 + uz t ^ 2) MeasureTheory.volume
      t_v (reachTime h_d x'_f t_q)) :
    IsProb4Admissible G E h_d h_next obsPos t_v (reachTime h_d x'_f t_q) t_q
      x z vx vz ux uz := by
  refine ⟨?_, hint⟩
  have hxeq : h_d.x t_q + h_d.vx * (reachTime h_d x'_f t_q - t_q) - G.L_s = x'_f - G.L_s := by
    rw [reachTime_def]; field_simp [hvx]; ring
  rwa [hxeq]

/-- Any square-integrable trajectory admissible to `x'_f - G.L_s` at arrival time
`t_f = reachTime h_d x'_f t_q` (with `h_d.vx ≠ 0` and well-formed `E`) lifts via `upliftThrust`
to a physically admissible operational trajectory satisfying `IsProb2Admissible`. -/
theorem exists_isProb2Admissible_of_reachTime {G : CorridorGeometry} {E : EvtolVehicle}
    {h_d h_next : CorridorAircraft} {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {t_v x'_f t_q : ℝ} {x z vx vz ux uz : ℝ → ℝ}
    (hE : IsWellFormedEvtolVehicle E) (hvx : h_d.vx ≠ 0)
    (hadm1 : IsProb1Admissible G E h_d h_next obsPos t_v (reachTime h_d x'_f t_q)
      (x'_f - G.L_s) x z vx vz ux uz)
    (hint : IntervalIntegrable (fun t ↦ ux t ^ 2 + uz t ^ 2) MeasureTheory.volume
      t_v (reachTime h_d x'_f t_q)) :
    ∃ θ : ℝ → ℝ, IsProb2Admissible G E h_d h_next obsPos t_v (reachTime h_d x'_f t_q) t_q
      x z vx vz (fun t ↦ upliftThrust E.m E.g G.φ (ux t) (uz t)) θ :=
  isProb4Admissible_exists_uplift hE (isProb4Admissible_of_reachTime hvx hadm1 hint)

/-- Physical operational cost functional combining normalized net-thrust effort and duration
penalty over `[t_v, t_f]`. -/
noncomputable def prob2Cost (E : EvtolVehicle) (lam t_v t_f : ℝ) (F : ℝ → ℝ) : ℝ :=
  ∫ t in t_v..t_f, ((1 / 2 : ℝ) * (F t / E.m) ^ 2 + lam)

/-- Definitional expansion of `prob2Cost`. -/
theorem prob2Cost_def (E : EvtolVehicle) (lam t_v t_f : ℝ) (F : ℝ → ℝ) :
    prob2Cost E lam t_v t_f F = ∫ t in t_v..t_f, ((1 / 2 : ℝ) * (F t / E.m) ^ 2 + lam) := by
  unfold prob2Cost; rfl

/-- Double-integrator operational cost functional combining squared planar acceleration effort and
duration penalty over `[t_v, t_f]`. -/
noncomputable def prob4Cost (lam t_v t_f : ℝ) (ux uz : ℝ → ℝ) : ℝ :=
  ∫ t in t_v..t_f, ((1 / 2 : ℝ) * (ux t ^ 2 + uz t ^ 2 + 2 * lam))

/-- Definitional expansion of `prob4Cost`. -/
theorem prob4Cost_def (lam t_v t_f : ℝ) (ux uz : ℝ → ℝ) :
    prob4Cost lam t_v t_f ux uz =
      ∫ t in t_v..t_f, ((1 / 2 : ℝ) * (ux t ^ 2 + uz t ^ 2 + 2 * lam)) := by
  unfold prob4Cost; rfl

/-- **Exact objective-functional relation**: when thrust `F` is lifted from planar control
`(ux, uz)` on `[t_v, t_f]`, `prob2Cost` exceeds `prob4Cost` by the tilt-gravity duration term
`(1 / 2) * (E.g * sin G.φ) ^ 2 * (t_f - t_v)`. -/
theorem prob2Cost_eq_prob4Cost_add {G : CorridorGeometry} {E : EvtolVehicle}
    {lam t_v t_f : ℝ} {F ux uz : ℝ → ℝ} (hm : 0 < E.m) (hle : t_v ≤ t_f)
    (hF : ∀ t ∈ Set.Icc t_v t_f, F t = upliftThrust E.m E.g G.φ (ux t) (uz t))
    (hint : IntervalIntegrable (fun t ↦ ux t ^ 2 + uz t ^ 2) MeasureTheory.volume t_v t_f) :
    prob2Cost E lam t_v t_f F =
      prob4Cost lam t_v t_f ux uz + (1 / 2 : ℝ) * (E.g * Real.sin G.φ) ^ 2 * (t_f - t_v) := by
  rw [prob2Cost_def, prob4Cost_def]
  have hcongr : ∫ t in t_v..t_f, ((1 / 2 : ℝ) * (F t / E.m) ^ 2 + lam) =
      ∫ t in t_v..t_f, ((1 / 2 : ℝ) * (ux t ^ 2 + uz t ^ 2 + 2 * lam) +
        (1 / 2 : ℝ) * (E.g * Real.sin G.φ) ^ 2) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hle] at ht; rw [hF t ht, div_pow, upliftThrust_sq]
      field_simp [hm.ne']; ring
  rw [hcongr, intervalIntegral.integral_add ((hint.add intervalIntegrable_const).const_mul (1 / 2))
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]; ring

/-- When the climb plane is vertical (`G.φ = 0`), the physical and double-integrator objective
functionals agree identically for lifted thrust `F`. -/
theorem prob2Cost_eq_prob4Cost_of_phi_zero {G : CorridorGeometry} {E : EvtolVehicle}
    {lam t_v t_f : ℝ} {F ux uz : ℝ → ℝ} (hm : 0 < E.m) (hle : t_v ≤ t_f) (hφ : G.φ = 0)
    (hF : ∀ t ∈ Set.Icc t_v t_f, F t = upliftThrust E.m E.g G.φ (ux t) (uz t))
    (hint : IntervalIntegrable (fun t ↦ ux t ^ 2 + uz t ^ 2) MeasureTheory.volume t_v t_f) :
    prob2Cost E lam t_v t_f F = prob4Cost lam t_v t_f ux uz := by
  rw [prob2Cost_eq_prob4Cost_add hm hle hF hint, hφ, Real.sin_zero, mul_zero,
    zero_pow two_ne_zero, mul_zero, zero_mul, add_zero]

/-- When the climb plane is vertical (`G.φ = 0`), comparing physical operational costs `prob2Cost`
of two lifted trajectories is equivalent to comparing their double-integrator costs `prob4Cost`. -/
theorem prob2Cost_le_iff_prob4Cost_le_of_phi_zero {G : CorridorGeometry} {E : EvtolVehicle}
    {lam t_v t_f₁ t_f₂ : ℝ} {F₁ F₂ ux₁ uz₁ ux₂ uz₂ : ℝ → ℝ}
    (hm : 0 < E.m) (hφ : G.φ = 0) (hle₁ : t_v ≤ t_f₁) (hle₂ : t_v ≤ t_f₂)
    (hF₁ : ∀ t ∈ Set.Icc t_v t_f₁, F₁ t = upliftThrust E.m E.g G.φ (ux₁ t) (uz₁ t))
    (hF₂ : ∀ t ∈ Set.Icc t_v t_f₂, F₂ t = upliftThrust E.m E.g G.φ (ux₂ t) (uz₂ t))
    (hint₁ : IntervalIntegrable (fun t ↦ ux₁ t ^ 2 + uz₁ t ^ 2) MeasureTheory.volume t_v t_f₁)
    (hint₂ : IntervalIntegrable (fun t ↦ ux₂ t ^ 2 + uz₂ t ^ 2) MeasureTheory.volume t_v t_f₂) :
    prob2Cost E lam t_v t_f₁ F₁ ≤ prob2Cost E lam t_v t_f₂ F₂ ↔
      prob4Cost lam t_v t_f₁ ux₁ uz₁ ≤ prob4Cost lam t_v t_f₂ ux₂ uz₂ := by
  rw [prob2Cost_eq_prob4Cost_of_phi_zero hm hle₁ hφ hF₁ hint₁,
    prob2Cost_eq_prob4Cost_of_phi_zero hm hle₂ hφ hF₂ hint₂]

end OptimalControlAndCost

end Papers.arxiv_2508_15395
