module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hötten, Jenny Niebsch, Ronny Ramlau,
   Walter Zulehner, "Heat Conduction with Phase Change in Permafrost Modules of Vegetation
   Models", arXiv:2504.02475, https://arxiv.org/abs/2504.02475. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_02475.ImplicitSystem

import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Katzenelson Algorithm for the Implicit Nonlinear System

Formalization of Section 5.3 (`\subsection{Katzenelson algorithm for the implicit system}`,
lines 777–813) and Appendix B (`\section{Pseudocode of the used Katzenelson algorithm}`,
lines 925–957) of David Hötten, Jenny Niebsch, Ronny Ramlau, and Walter Zulehner, *"Heat
Conduction with Phase Change in Permafrost Modules of Vegetation Models"* (`arXiv:2504.02475v1`).

## Main declarations

- `nonempty_phasePolyhedron`, `implicitSystemMap_eq_on_closure_phasePolyhedron`: nonemptiness of
  every phase polyhedron `P_z` and extension of the affine representation
  `\Phi(x) = J_z x + b_z` to the topological closure `\overline{P_z}` by continuity.
- `isUnit_implicitJacobian`, `katzenelsonNewtonDir`,
  `implicitJacobian_mulVec_katzenelsonNewtonDir`, `katzenelson_step_residual_scale`,
  `katzenelson_full_step_eq_zero`, `norm_implicitSystemMap_add_smul_katzenelsonNewtonDir`:
  invertibility of each cell Jacobian `J_z`, the Newton increment `v = -J_z^{-1} \Phi(x)`, the
  exact affine residual scaling law `\Phi(x + \lambda v) = (1 - \lambda) \Phi(x)` along any
  segment in `\overline{P_z}`, root attainment when `x + v \in \overline{P_z}`, and strict residual
  norm contraction for `0 < \lambda \le 1`.
- `katzenelsonCoordExitBound`, `katzenelsonBoundExit`,
  `mem_closure_phasePolyhedron_add_smul_iff`,
  `mem_closure_phasePolyhedron_of_le_katzenelsonBoundExit`,
  `not_mem_closure_phasePolyhedron_of_gt_katzenelsonBoundExit`,
  `exists_boundary_hit_at_katzenelsonBoundExit`: exact characterization of the maximum boundary
  step size `\lambda = \max\{\lambda > 0 \mid x + \lambda v \in \overline{P_z}\}` and active
  phase-interface crossing at exit.
- `IsKatzenelsonTrajectory`, `katzenelsonTrajectory_residual_ray`,
  `katzenelsonTrajectory_zone_injective`, `katzenelsonTrajectory_steps_le_three_pow`:
  polyhedral solution-curve tracing, zone non-repetition, and finite-step termination in at most
  `3^κ` iterations (`lines 808–811`).
- `KatzenelsonTolerances`, `defaultSoilTolerances`, `katzenelsonStopCond`,
  `katzenelsonCandidateRatios`, `katzenelsonSortedRatios`, `katzenelsonAlgStep`,
  `norm_katzenelsonAlgStep_corner_sub_midpoint_le`: Appendix B algorithmic step, tolerance
  stopping criterion, sorted positive step-ratio selection, and near-corner perturbation bound
  (`alg:katzenelson`, `lines 928–957`).
- `samplePermafrost_katzenelson_converges`: concrete Crank–Nicolson (`θ = 1 / 2`) non-vacuity
  witness for a Katzenelson trajectory and Appendix B stopping criterion on `sampleSpatialMesh`
  and `sampleDiscreteSoilData`.

## Source correspondence

- Closed-cell affine formula, Newton increment `v^{(k)} = -J_{z^{(k)}}^{-1} \Phi(x^{(k)})`, and
  boundary-exit step `\lambda^{(k)}`: `main.tex` (lines 777–806).
- Solution-curve tracing and finite-step convergence bound `≤ 3^κ`:
  `main.tex` (lines 808–812).
- Appendix B Katzenelson pseudocode (`alg:katzenelson`) and soil-heat tolerance parameters:
  `main.tex` (lines 925–957).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_02475

open Filter Set Topology
open scoped BigOperators Matrix

/-! ### 1. Closed-Cell Affine Extension and Newton Residual Contraction -/

/-- Every phase polyhedron `P_z` (`eq:prop_dom_part3`) is nonempty when `0 < L_{i+1}` for all
nodes. -/
theorem nonempty_phasePolyhedron {κ : ℕ} (d : DiscreteSoilData κ) (z : Fin κ → PhaseZone) :
    (phasePolyhedron d z).Nonempty := by
  refine ⟨fun i ↦ match z i with
    | .frozen => -1
    | .mushy => 0
    | .unfrozen => d.L i.succ + 1, fun i ↦ ?_⟩
  have hL : 0 < d.L i.succ := d.hL i.succ
  cases hzi : z i
  · simp [hzi]
  · simp [hzi, hL.le]
  · simp [hzi, hL]

/-- By continuity of `\Phi` (`continuous_implicitSystemMap`), the affine representation
`\Phi(x) = J_z x + b_z` extends from `P_z` to its topological closure `\overline{P_z}`. -/
theorem implicitSystemMap_eq_on_closure_phasePolyhedron {κ : ℕ} (m : SpatialMesh κ)
    (d : DiscreteSoilData κ) (θ Δt s_prev s_next : ℝ) (η_prev : Fin κ → ℝ)
    (z : Fin κ → PhaseZone) {x : Fin κ → ℝ} (hx : x ∈ closure (phasePolyhedron d z)) :
    implicitSystemMap m d θ Δt s_prev s_next η_prev x =
      implicitJacobian m d θ Δt z *ᵥ x + implicitZoneOffset m d θ Δt s_prev s_next η_prev z := by
  have hcont_lhs : Continuous (implicitSystemMap m d θ Δt s_prev s_next η_prev) :=
    continuous_implicitSystemMap m d θ Δt s_prev s_next η_prev
  have hcont_rhs : Continuous fun y : Fin κ → ℝ ↦
      implicitJacobian m d θ Δt z *ᵥ y + implicitZoneOffset m d θ Δt s_prev s_next η_prev z := by
    refine Continuous.add (continuous_pi fun i ↦ ?_) continuous_const
    simp only [Matrix.mulVec, dotProduct]
    induction (Finset.univ : Finset (Fin κ)) using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        exact (continuous_const.mul (continuous_apply j)).add ih
  have heqOn :
      Set.EqOn (implicitSystemMap m d θ Δt s_prev s_next η_prev)
        (fun y : Fin κ → ℝ ↦
          implicitJacobian m d θ Δt z *ᵥ y + implicitZoneOffset m d θ Δt s_prev s_next η_prev z)
        (phasePolyhedron d z) :=
    fun _ hy ↦ implicitSystemMap_eq_on_phasePolyhedron m d θ Δt s_prev s_next η_prev z hy
  exact heqOn.closure hcont_lhs hcont_rhs hx

/-- For `0 ≤ θ` and `0 < Δt`, every cell Jacobian `J_z` is invertible (`IsUnit`), since its
determinant equals its order-`κ` leading principal minor
(`leadingPrincipalMinor_implicitJacobian_pos`). -/
theorem isUnit_implicitJacobian {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    {θ Δt : ℝ} (hθ : 0 ≤ θ) (hΔt : 0 < Δt) (z : Fin κ → PhaseZone) :
    IsUnit (implicitJacobian m d θ Δt z) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : 0 < (implicitJacobian m d θ Δt z).det := by
    rw [← Matrix.leadingPrincipalMinor_self]
    exact leadingPrincipalMinor_implicitJacobian_pos m d hθ hΔt z κ le_rfl
  exact isUnit_iff_ne_zero.mpr hdet.ne'

/-- Newton increment `v := -J_z^{-1} \Phi(x)` in phase zone `z` (`line 784`). -/
noncomputable def katzenelsonNewtonDir {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (θ Δt s_prev s_next : ℝ) (η_prev : Fin κ → ℝ) (z : Fin κ → PhaseZone) (x : Fin κ → ℝ) :
    Fin κ → ℝ :=
  -((implicitJacobian m d θ Δt z)⁻¹ *ᵥ implicitSystemMap m d θ Δt s_prev s_next η_prev x)

/-- Definitional unfolding of `katzenelsonNewtonDir`. -/
theorem katzenelsonNewtonDir_def {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (θ Δt s_prev s_next : ℝ) (η_prev : Fin κ → ℝ) (z : Fin κ → PhaseZone) (x : Fin κ → ℝ) :
    katzenelsonNewtonDir m d θ Δt s_prev s_next η_prev z x =
      -((implicitJacobian m d θ Δt z)⁻¹ *ᵥ implicitSystemMap m d θ Δt s_prev s_next η_prev x) :=
  rfl

/-- Defining linear equation `J_z v = -\Phi(x)` satisfied by `katzenelsonNewtonDir` when `0 ≤ θ`
and `0 < Δt` (`line 784`). -/
theorem implicitJacobian_mulVec_katzenelsonNewtonDir {κ : ℕ} (m : SpatialMesh κ)
    (d : DiscreteSoilData κ) {θ Δt : ℝ} (hθ : 0 ≤ θ) (hΔt : 0 < Δt)
    (s_prev s_next : ℝ) (η_prev : Fin κ → ℝ) (z : Fin κ → PhaseZone) (x : Fin κ → ℝ) :
    implicitJacobian m d θ Δt z *ᵥ
        katzenelsonNewtonDir m d θ Δt s_prev s_next η_prev z x =
      -implicitSystemMap m d θ Δt s_prev s_next η_prev x := by
  have hu : IsUnit (implicitJacobian m d θ Δt z) := isUnit_implicitJacobian m d hθ hΔt z
  rw [katzenelsonNewtonDir_def, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mulVec]

/-- **Residual scaling law along a segment in `\overline{P_z}`** (`lines 786–797`, `808`):
whenever both `x` and `x + λ • v` belong to `\overline{P_z}`,
`\Phi(x + λ • v) = (1 - λ) • \Phi(x)`. -/
theorem katzenelson_step_residual_scale {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    {θ Δt : ℝ} (hθ : 0 ≤ θ) (hΔt : 0 < Δt) (s_prev s_next : ℝ) (η_prev : Fin κ → ℝ)
    (z : Fin κ → PhaseZone) {x : Fin κ → ℝ} (hx : x ∈ closure (phasePolyhedron d z))
    {lam : ℝ}
    (hx_next : x + lam • katzenelsonNewtonDir m d θ Δt s_prev s_next η_prev z x ∈
      closure (phasePolyhedron d z)) :
    implicitSystemMap m d θ Δt s_prev s_next η_prev
        (x + lam • katzenelsonNewtonDir m d θ Δt s_prev s_next η_prev z x) =
      (1 - lam) • implicitSystemMap m d θ Δt s_prev s_next η_prev x := by
  rw [implicitSystemMap_eq_on_closure_phasePolyhedron m d θ Δt s_prev s_next η_prev z hx_next,
    implicitSystemMap_eq_on_closure_phasePolyhedron m d θ Δt s_prev s_next η_prev z hx,
    Matrix.mulVec_add, Matrix.mulVec_smul,
    implicitJacobian_mulVec_katzenelsonNewtonDir m d hθ hΔt s_prev s_next η_prev z x,
    implicitSystemMap_eq_on_closure_phasePolyhedron m d θ Δt s_prev s_next η_prev z hx]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

/-- **Exact root attainment for a full Newton step** (`lines 786–789`): if `x + v ∈ \overline{P_z}`
(in particular if `x + v ∈ P_z`), then `\Phi(x + v) = 0`. -/
theorem katzenelson_full_step_eq_zero {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    {θ Δt : ℝ} (hθ : 0 ≤ θ) (hΔt : 0 < Δt) (s_prev s_next : ℝ) (η_prev : Fin κ → ℝ)
    (z : Fin κ → PhaseZone) {x : Fin κ → ℝ} (hx : x ∈ closure (phasePolyhedron d z))
    (hx_full : x + katzenelsonNewtonDir m d θ Δt s_prev s_next η_prev z x ∈
      closure (phasePolyhedron d z)) :
    implicitSystemMap m d θ Δt s_prev s_next η_prev
      (x + katzenelsonNewtonDir m d θ Δt s_prev s_next η_prev z x) = 0 := by
  have hx1 : x + (1 : ℝ) • katzenelsonNewtonDir m d θ Δt s_prev s_next η_prev z x ∈
      closure (phasePolyhedron d z) := by
    simpa using hx_full
  have hscale := katzenelson_step_residual_scale m d hθ hΔt s_prev s_next η_prev z hx hx1
  simpa using hscale

/-- Residual norm contraction `‖\Phi(x + λ • v)‖ = |1 - λ| * ‖\Phi(x)‖` along any segment in
`\overline{P_z}`. -/
theorem norm_implicitSystemMap_add_smul_katzenelsonNewtonDir {κ : ℕ} (m : SpatialMesh κ)
    (d : DiscreteSoilData κ) {θ Δt : ℝ} (hθ : 0 ≤ θ) (hΔt : 0 < Δt)
    (s_prev s_next : ℝ) (η_prev : Fin κ → ℝ) (z : Fin κ → PhaseZone)
    {x : Fin κ → ℝ} (hx : x ∈ closure (phasePolyhedron d z)) {lam : ℝ}
    (hx_next : x + lam • katzenelsonNewtonDir m d θ Δt s_prev s_next η_prev z x ∈
      closure (phasePolyhedron d z)) :
    ‖implicitSystemMap m d θ Δt s_prev s_next η_prev
        (x + lam • katzenelsonNewtonDir m d θ Δt s_prev s_next η_prev z x)‖ =
      |1 - lam| * ‖implicitSystemMap m d θ Δt s_prev s_next η_prev x‖ := by
  rw [katzenelson_step_residual_scale m d hθ hΔt s_prev s_next η_prev z hx hx_next, norm_smul,
    Real.norm_eq_abs]

/-! ### 2. Polyhedral Boundary-Exit Step Size `\lambda^{(k)}` -/

/-- Coordinatewise maximum nonnegative step length `b ≥ 0` before `x_i + λ v_i` exits the closed
1D phase interval `phaseZoneClosedInterval L pz` (`none` if `x_i + λ v_i` remains inside for all
`λ ≥ 0`). -/
noncomputable def katzenelsonCoordExitBound (L xi vi : ℝ) : PhaseZone → Option ℝ
  | .frozen => if 0 < vi then some (-xi / vi) else none
  | .mushy =>
      if 0 < vi then some ((L - xi) / vi)
      else if vi < 0 then some (-xi / vi)
      else none
  | .unfrozen => if vi < 0 then some ((L - xi) / vi) else none

/-- Whenever `xi ∈ phaseZoneClosedInterval L pz`, any finite `katzenelsonCoordExitBound` is
nonnegative (`0 ≤ b`). -/
theorem katzenelsonCoordExitBound_nonneg {L xi vi b : ℝ} {pz : PhaseZone}
    (hxi : xi ∈ phaseZoneClosedInterval L pz)
    (hb : katzenelsonCoordExitBound L xi vi pz = some b) :
    0 ≤ b := by
  cases pz
  · dsimp only [katzenelsonCoordExitBound] at hb
    split_ifs at hb with hv
    cases hb
    have hxi' : xi ≤ 0 := hxi
    exact div_nonneg (neg_nonneg.mpr hxi') hv.le
  · dsimp only [katzenelsonCoordExitBound] at hb
    rcases hxi with ⟨h0, hL⟩
    split_ifs at hb with hv1 hv2
    · cases hb
      exact div_nonneg (sub_nonneg.mpr hL) hv1.le
    · cases hb
      rw [← neg_div_neg_eq, neg_neg]
      exact div_nonneg h0 (neg_nonneg.mpr hv2.le)
  · dsimp only [katzenelsonCoordExitBound] at hb
    split_ifs at hb with hv
    cases hb
    have hxi' : L ≤ xi := hxi
    rw [← neg_div_neg_eq]
    exact div_nonneg (neg_nonneg.mpr (sub_nonpos.mpr hxi')) (neg_nonneg.mpr hv.le)

/-- Exact 1D characterization of `xi + lam * vi ∈ phaseZoneClosedInterval L pz` for `0 ≤ lam`. -/
theorem add_mul_mem_phaseZoneClosedInterval_iff {L xi vi lam : ℝ} {pz : PhaseZone}
    (hxi : xi ∈ phaseZoneClosedInterval L pz) (hlam : 0 ≤ lam) :
    xi + lam * vi ∈ phaseZoneClosedInterval L pz ↔
      ∀ b : ℝ, katzenelsonCoordExitBound L xi vi pz = some b → lam ≤ b := by
  cases pz
  · simp only [phaseZoneClosedInterval_frozen, Set.mem_Iic, katzenelsonCoordExitBound] at hxi ⊢
    split_ifs with hv
    · simp only [Option.some.injEq, forall_eq']
      rw [le_div_iff₀ hv]
      constructor <;> intro h <;> linarith
    · simp only [IsEmpty.forall_iff, implies_true, iff_true]
      have hv' : vi ≤ 0 := not_lt.mp hv
      have hprod : lam * vi ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam hv'
      linarith
  · simp only [phaseZoneClosedInterval_mushy, Set.mem_Icc, katzenelsonCoordExitBound] at hxi ⊢
    rcases hxi with ⟨h0, hL⟩
    split_ifs with hv1 hv2
    · simp only [Option.some.injEq, forall_eq']
      rw [le_div_iff₀ hv1]
      have hprod : 0 ≤ lam * vi := mul_nonneg hlam hv1.le
      constructor
      · intro h
        linarith [h.2]
      · intro h
        exact ⟨by linarith, by linarith⟩
    · simp only [Option.some.injEq, forall_eq']
      rw [le_div_iff_of_neg hv2]
      have hprod : lam * vi ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam hv2.le
      constructor
      · intro h
        linarith [h.1]
      · intro h
        exact ⟨by linarith, by linarith⟩
    · simp only [IsEmpty.forall_iff, implies_true, iff_true]
      have hv0 : vi = 0 := le_antisymm (not_lt.mp hv1) (not_lt.mp hv2)
      simp [hv0, h0, hL]
  · simp only [phaseZoneClosedInterval_unfrozen, Set.mem_Ici, katzenelsonCoordExitBound] at hxi ⊢
    split_ifs with hv
    · simp only [Option.some.injEq, forall_eq']
      rw [le_div_iff_of_neg hv]
      constructor <;> intro h <;> linarith
    · simp only [IsEmpty.forall_iff, implies_true, iff_true]
      have hv' : 0 ≤ vi := not_lt.mp hv
      have hprod : 0 ≤ lam * vi := mul_nonneg hlam hv'
      linarith

/-- At a finite coordinate exit bound `b`, `xi + b * vi` lies on the phase boundary `{0, L}`. -/
theorem add_mul_eq_boundary_of_katzenelsonCoordExitBound {L xi vi b : ℝ} {pz : PhaseZone}
    (hb : katzenelsonCoordExitBound L xi vi pz = some b) :
    xi + b * vi = 0 ∨ xi + b * vi = L := by
  cases pz
  · dsimp only [katzenelsonCoordExitBound] at hb
    split_ifs at hb with hv
    cases hb
    left
    rw [div_mul_cancel₀ _ hv.ne']
    ring
  · dsimp only [katzenelsonCoordExitBound] at hb
    split_ifs at hb with hv1 hv2
    · cases hb
      right
      rw [div_mul_cancel₀ _ hv1.ne']
      ring
    · cases hb
      left
      rw [div_mul_cancel₀ _ hv2.ne]
      ring
  · dsimp only [katzenelsonCoordExitBound] at hb
    split_ifs at hb with hv
    cases hb
    right
    rw [div_mul_cancel₀ _ hv.ne]
    ring

/-- Minimum of a list of optional upper bounds (`none` represents `+∞`). -/
def optMinList : List (Option ℝ) → Option ℝ
  | [] => none
  | none :: tl => optMinList tl
  | some a :: tl =>
      match optMinList tl with
      | none => some a
      | some b => some (min a b)

private theorem optMinList_eq_none_iff :
    ∀ l : List (Option ℝ), optMinList l = none ↔ ∀ x ∈ l, x = none
  | [] => by simp [optMinList]
  | none :: tl => by
      simp [optMinList, optMinList_eq_none_iff tl]
  | some a :: tl => by
      dsimp only [optMinList]
      cases htl : optMinList tl <;> simp

private theorem optMinList_eq_some_iff :
    ∀ (l : List (Option ℝ)) (c : ℝ),
      optMinList l = some c ↔
        some c ∈ l ∧ ∀ x ∈ l, ∀ b : ℝ, x = some b → c ≤ b
  | [], c => by simp [optMinList]
  | none :: tl, c => by
      simp [optMinList, optMinList_eq_some_iff tl c]
  | some a :: tl, c => by
      dsimp only [optMinList]
      cases htl : optMinList tl
      · rw [optMinList_eq_none_iff] at htl
        simp only [Option.some.injEq, List.mem_cons, forall_eq_or_imp, forall_eq']
        constructor
        · rintro rfl
          exact ⟨Or.inl rfl, le_rfl, fun x hx b hxb ↦ by rw [htl x hx] at hxb; cases hxb⟩
        · rintro ⟨rfl | hmem, _, _⟩
          · rfl
          · have := htl (some c) hmem
            cases this
      · rename_i b
        rw [optMinList_eq_some_iff] at htl
        obtain ⟨hb_mem, hb_min⟩ := htl
        simp only [Option.some.injEq, List.mem_cons, forall_eq_or_imp, forall_eq']
        rcases le_total a b with hab | hba
        · rw [min_eq_left hab]
          constructor
          · rintro rfl
            exact ⟨Or.inl rfl, le_rfl, fun x hx d hxd ↦ le_trans hab (hb_min x hx d hxd)⟩
          · rintro ⟨rfl | hmem, hca, hall⟩
            · rfl
            · exact le_antisymm (le_trans hab (hb_min (some c) hmem c rfl)) hca
        · rw [min_eq_right hba]
          constructor
          · rintro rfl
            exact ⟨Or.inr hb_mem, hba, hb_min⟩
          · rintro ⟨rfl | hmem, _, hall⟩
            · exact le_antisymm hba (hall (some b) hb_mem b rfl)
            · exact le_antisymm (hb_min (some c) hmem c rfl) (hall (some b) hb_mem b rfl)

/-- Maximum boundary-exit step length `\lambda_{\max} = \max\{\lambda > 0 \mid x + \lambda v \in
\overline{P_z}\}` (`line 792`), returning `none` when the ray `x + λ • v` (`λ ≥ 0`) never exits
`\overline{P_z}`. -/
noncomputable def katzenelsonBoundExit {κ : ℕ} (d : DiscreteSoilData κ)
    (z : Fin κ → PhaseZone) (x v : Fin κ → ℝ) : Option ℝ :=
  optMinList
    ((List.finRange κ).map fun i ↦ katzenelsonCoordExitBound (d.L i.succ) (x i) (v i) (z i))

/-- Characterization of `katzenelsonBoundExit d z x v = none`. -/
theorem katzenelsonBoundExit_eq_none_iff {κ : ℕ} (d : DiscreteSoilData κ)
    (z : Fin κ → PhaseZone) (x v : Fin κ → ℝ) :
    katzenelsonBoundExit d z x v = none ↔
      ∀ i : Fin κ, katzenelsonCoordExitBound (d.L i.succ) (x i) (v i) (z i) = none := by
  rw [katzenelsonBoundExit, optMinList_eq_none_iff]
  simp [List.mem_finRange]

/-- Characterization of `katzenelsonBoundExit d z x v = some lam_max`. -/
theorem katzenelsonBoundExit_eq_some_iff {κ : ℕ} (d : DiscreteSoilData κ)
    (z : Fin κ → PhaseZone) (x v : Fin κ → ℝ) (lam_max : ℝ) :
    katzenelsonBoundExit d z x v = some lam_max ↔
      (∃ i : Fin κ, katzenelsonCoordExitBound (d.L i.succ) (x i) (v i) (z i) = some lam_max) ∧
        ∀ (i : Fin κ) (b : ℝ),
          katzenelsonCoordExitBound (d.L i.succ) (x i) (v i) (z i) = some b → lam_max ≤ b := by
  rw [katzenelsonBoundExit, optMinList_eq_some_iff]
  simp [List.mem_finRange]

/-- Whenever `x ∈ \overline{P_z}`, any finite exit step bound `lam_max` is nonnegative
(`0 ≤ lam_max`). -/
theorem katzenelsonBoundExit_nonneg {κ : ℕ} (d : DiscreteSoilData κ)
    (z : Fin κ → PhaseZone) {x v : Fin κ → ℝ} (hx : x ∈ closure (phasePolyhedron d z))
    {lam_max : ℝ} (hbound : katzenelsonBoundExit d z x v = some lam_max) :
    0 ≤ lam_max := by
  obtain ⟨⟨i, hi⟩, _⟩ := (katzenelsonBoundExit_eq_some_iff d z x v lam_max).mp hbound
  rw [closure_phasePolyhedron_eq] at hx
  exact katzenelsonCoordExitBound_nonneg (hx i) hi

/-- Exact membership criterion `x + λ • v ∈ \overline{P_z}` for `0 ≤ λ` in terms of
`katzenelsonBoundExit`. -/
theorem mem_closure_phasePolyhedron_add_smul_iff {κ : ℕ} (d : DiscreteSoilData κ)
    (z : Fin κ → PhaseZone) {x : Fin κ → ℝ} (hx : x ∈ closure (phasePolyhedron d z))
    (v : Fin κ → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    x + lam • v ∈ closure (phasePolyhedron d z) ↔
      ∀ lam_max : ℝ, katzenelsonBoundExit d z x v = some lam_max → lam ≤ lam_max := by
  rw [closure_phasePolyhedron_eq] at hx ⊢
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hcoord :
      (∀ i : Fin κ, x i + lam * v i ∈ phaseZoneClosedInterval (d.L i.succ) (z i)) ↔
        ∀ (i : Fin κ) (b : ℝ),
          katzenelsonCoordExitBound (d.L i.succ) (x i) (v i) (z i) = some b → lam ≤ b :=
    forall_congr' fun i ↦ add_mul_mem_phaseZoneClosedInterval_iff (hx i) hlam
  rw [hcoord]
  constructor
  · intro h lam_max hbound
    obtain ⟨⟨i, hi⟩, _⟩ := (katzenelsonBoundExit_eq_some_iff d z x v lam_max).mp hbound
    exact h i lam_max hi
  · intro h i b hb
    cases hbound : katzenelsonBoundExit d z x v
    · rw [katzenelsonBoundExit_eq_none_iff] at hbound
      have := hbound i
      rw [hb] at this
      cases this
    · rename_i lam_max
      obtain ⟨_, hmin⟩ := (katzenelsonBoundExit_eq_some_iff d z x v lam_max).mp hbound
      exact le_trans (h lam_max hbound) (hmin i b hb)

/-- For `0 ≤ λ ≤ lam_max`, the segment `x + λ • v` lies entirely inside `\overline{P_z}`. -/
theorem mem_closure_phasePolyhedron_of_le_katzenelsonBoundExit {κ : ℕ} (d : DiscreteSoilData κ)
    (z : Fin κ → PhaseZone) {x : Fin κ → ℝ} (hx : x ∈ closure (phasePolyhedron d z))
    (v : Fin κ → ℝ) {lam lam_max : ℝ} (hlam : 0 ≤ lam)
    (hbound : katzenelsonBoundExit d z x v = some lam_max) (hle : lam ≤ lam_max) :
    x + lam • v ∈ closure (phasePolyhedron d z) := by
  rw [mem_closure_phasePolyhedron_add_smul_iff d z hx v hlam]
  intro b hb
  rw [hbound] at hb
  cases hb
  exact hle

/-- If `katzenelsonBoundExit d z x v = none`, the ray `x + λ • v` stays in `\overline{P_z}` for
every `λ ≥ 0`. -/
theorem mem_closure_phasePolyhedron_of_katzenelsonBoundExit_eq_none {κ : ℕ}
    (d : DiscreteSoilData κ) (z : Fin κ → PhaseZone) {x : Fin κ → ℝ}
    (hx : x ∈ closure (phasePolyhedron d z)) (v : Fin κ → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hbound : katzenelsonBoundExit d z x v = none) :
    x + lam • v ∈ closure (phasePolyhedron d z) := by
  rw [mem_closure_phasePolyhedron_add_smul_iff d z hx v hlam]
  intro b hb
  rw [hbound] at hb
  cases hb

/-- For any `λ > lam_max`, `x + λ • v` exits `\overline{P_z}` (`line 792`). -/
theorem not_mem_closure_phasePolyhedron_of_gt_katzenelsonBoundExit {κ : ℕ}
    (d : DiscreteSoilData κ) (z : Fin κ → PhaseZone) {x : Fin κ → ℝ}
    (hx : x ∈ closure (phasePolyhedron d z)) (v : Fin κ → ℝ) {lam lam_max : ℝ}
    (hbound : katzenelsonBoundExit d z x v = some lam_max) (hgt : lam_max < lam) :
    x + lam • v ∉ closure (phasePolyhedron d z) := by
  have hnonneg : 0 ≤ lam_max := katzenelsonBoundExit_nonneg d z hx hbound
  have hlam : 0 ≤ lam := le_trans hnonneg hgt.le
  rw [mem_closure_phasePolyhedron_add_smul_iff d z hx v hlam]
  intro h
  exact not_lt.mpr (h lam_max hbound) hgt

/-- At the boundary exit `x' = x + lam_max • v` (`line 796`), at least one node `i` hits a
phase-transition hyperplane `x'_i = 0` or `x'_i = L_{i+1}`. -/
theorem exists_boundary_hit_at_katzenelsonBoundExit {κ : ℕ} (d : DiscreteSoilData κ)
    (z : Fin κ → PhaseZone) (x v : Fin κ → ℝ) {lam_max : ℝ}
    (hbound : katzenelsonBoundExit d z x v = some lam_max) :
    ∃ i : Fin κ,
      (x + lam_max • v) i = 0 ∨ (x + lam_max • v) i = d.L i.succ := by
  obtain ⟨⟨i, hi⟩, _⟩ := (katzenelsonBoundExit_eq_some_iff d z x v lam_max).mp hbound
  refine ⟨i, ?_⟩
  simpa using add_mul_eq_boundary_of_katzenelsonCoordExitBound hi

/-! ### 3. Solution-Curve Tracing and Finite-Step Convergence (`≤ 3^κ`) -/

/-- A non-degenerate `N`-step Katzenelson trajectory (`lines 781–811`) starting at `x 0` in cell
`z 0` with `\Phi(x 0) ≠ 0`: at each step `k < N`, either the full Newton step stays in
`\overline{P_{z k}}` and terminates at a root (`k + 1 = N`, `\Phi(x (k + 1)) = 0`), or the ray
exits `\overline{P_{z k}}` at a strictly positive boundary step `0 < λ < 1` into an adjacent
closed cell `\overline{P_{z (k + 1)}}`. -/
structure IsKatzenelsonTrajectory {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (θ Δt s_prev s_next : ℝ) (η_prev : Fin κ → ℝ) (N : ℕ)
    (x : ℕ → (Fin κ → ℝ)) (z : ℕ → (Fin κ → PhaseZone)) : Prop where
  /-- Nonzero initial residual. -/
  hres_init : implicitSystemMap m d θ Δt s_prev s_next η_prev (x 0) ≠ 0
  /-- Every iterate `x k` (`k ≤ N`) lies in the closed cell `\overline{P_{z k}}`. -/
  hmem : ∀ k ≤ N, x k ∈ closure (phasePolyhedron d (z k))
  /-- Step-by-step Newton / boundary-exit update rule (`lines 784–800`). -/
  hstep : ∀ k < N,
    let vk := katzenelsonNewtonDir m d θ Δt s_prev s_next η_prev (z k) (x k)
    (k + 1 = N ∧ x k + vk ∈ closure (phasePolyhedron d (z k)) ∧ x (k + 1) = x k + vk) ∨
      (∃ lam : ℝ,
        0 < lam ∧ lam < 1 ∧
        katzenelsonBoundExit d (z k) (x k) vk = some lam ∧
        x (k + 1) = x k + lam • vk)

/-- Along any Katzenelson trajectory, every residual `\Phi(x k)` lies on the ray
`{μ • \Phi(x 0) : 0 ≤ μ ≤ 1}` with strictly decreasing scalar factors `1 = μ 0 > μ 1 > … > μ N ≥ 0`
(`line 808`). -/
theorem katzenelsonTrajectory_residual_ray {κ : ℕ} {m : SpatialMesh κ} {d : DiscreteSoilData κ}
    {θ Δt s_prev s_next : ℝ} {η_prev : Fin κ → ℝ} {N : ℕ}
    {x : ℕ → (Fin κ → ℝ)} {z : ℕ → (Fin κ → PhaseZone)}
    (hθ : 0 ≤ θ) (hΔt : 0 < Δt)
    (htraj : IsKatzenelsonTrajectory m d θ Δt s_prev s_next η_prev N x z) :
    ∃ μ : ℕ → ℝ,
      μ 0 = 1 ∧
      (∀ k ≤ N, 0 ≤ μ k) ∧
      (∀ k < N, 0 < μ k) ∧
      (∀ k < N, μ (k + 1) < μ k) ∧
      (∀ k ≤ N,
        implicitSystemMap m d θ Δt s_prev s_next η_prev (x k) =
          μ k • implicitSystemMap m d θ Δt s_prev s_next η_prev (x 0)) := by
  have hstep_lam : ∀ k < N, ∃ lam : ℝ,
      0 < lam ∧ lam ≤ 1 ∧
      (lam = 1 → k + 1 = N) ∧
      x (k + 1) = x k + lam • katzenelsonNewtonDir m d θ Δt s_prev s_next η_prev (z k) (x k) ∧
      x k + lam • katzenelsonNewtonDir m d θ Δt s_prev s_next η_prev (z k) (x k) ∈
        closure (phasePolyhedron d (z k)) := by
    intro k hk
    rcases htraj.hstep k hk with ⟨hkN, hfull, hxeq⟩ | ⟨lam, hlam0, hlam1, hbound, hxeq⟩
    · refine ⟨1, zero_lt_one, le_rfl, fun _ ↦ hkN, ?_, ?_⟩
      · simpa using hxeq
      · simpa using hfull
    · refine ⟨lam, hlam0, hlam1.le, fun h1 ↦ absurd h1 hlam1.ne, hxeq, ?_⟩
      exact mem_closure_phasePolyhedron_of_le_katzenelsonBoundExit d (z k) (htraj.hmem k hk.le)
        _ hlam0.le hbound le_rfl
  choose lam hlam0 hlam1 hlam_end hxeq hx_clos using hstep_lam
  let μ : ℕ → ℝ := Nat.rec 1 (fun k acc ↦ if hk : k < N then (1 - lam k hk) * acc else acc)
  have hμ0 : μ 0 = 1 := rfl
  have hμ_succ : ∀ (k : ℕ) (hk : k < N), μ (k + 1) = (1 - lam k hk) * μ k := by
    intro k hk
    dsimp only [μ]
    exact dite_eq_left hk
  have hμ_bounds : ∀ k ≤ N, 0 ≤ μ k ∧ (k < N → 0 < μ k) := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨zero_le_one, fun _ ↦ zero_lt_one⟩
    | succ k ih =>
        intro hkN
        have hk : k < N := Nat.lt_of_succ_le hkN
        obtain ⟨_, hμk_pos⟩ := ih hk.le
        rw [hμ_succ k hk]
        have h1m : 0 ≤ 1 - lam k hk := sub_nonneg.mpr (hlam1 k hk)
        refine ⟨mul_nonneg h1m (hμk_pos hk).le, fun hk1N ↦ ?_⟩
        have hne1 : lam k hk ≠ 1 := fun h1 ↦ absurd (hlam_end k hk h1) hk1N.ne
        have hlt1 : lam k hk < 1 := lt_of_le_of_ne (hlam1 k hk) hne1
        exact mul_pos (sub_pos.mpr hlt1) (hμk_pos hk)
  refine ⟨μ, hμ0, fun k hk ↦ (hμ_bounds k hk).1, fun k hk ↦ (hμ_bounds k hk.le).2 hk, ?_, ?_⟩
  · intro k hk
    rw [hμ_succ k hk]
    have hμk_pos : 0 < μ k := (hμ_bounds k hk.le).2 hk
    have hlam_pos : 0 < lam k hk := hlam0 k hk
    nlinarith
  · intro k
    induction k with
    | zero =>
        intro _
        simp [hμ0]
    | succ k ih =>
        intro hkN
        have hk : k < N := Nat.lt_of_succ_le hkN
        rw [hμ_succ k hk, hxeq k hk,
          katzenelson_step_residual_scale m d hθ hΔt s_prev s_next η_prev (z k)
            (htraj.hmem k hk.le) (hx_clos k hk),
          ih hk.le, mul_smul]

/-- **Polyhedral cell non-repetition (`lines 808–811`)**: a non-degenerate Katzenelson trajectory
never visits the same phase cell `P_z` twice before termination (`z k₁ ≠ z k₂` for `k₁ < k₂ < N`).
-/
theorem katzenelsonTrajectory_zone_injective {κ : ℕ} {m : SpatialMesh κ} {d : DiscreteSoilData κ}
    {θ Δt s_prev s_next : ℝ} {η_prev : Fin κ → ℝ} {N : ℕ}
    {x : ℕ → (Fin κ → ℝ)} {z : ℕ → (Fin κ → PhaseZone)}
    (hθ : 0 ≤ θ) (hΔt : 0 < Δt)
    (htraj : IsKatzenelsonTrajectory m d θ Δt s_prev s_next η_prev N x z) :
    Function.Injective fun i : Fin N ↦ z i.val := by
  obtain ⟨μ, _, _, hμ_pos, hμ_strict, hres⟩ :=
    katzenelsonTrajectory_residual_ray hθ hΔt htraj
  have hμ_anti : ∀ {a b : ℕ}, a ≤ b → b ≤ N → μ b ≤ μ a := by
    intro a b hab hbN
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih =>
        exact le_trans (hμ_strict m (lt_of_lt_of_le (Nat.lt_succ_self m) hbN)).le
          (ih (Nat.le_of_succ_le hbN))
  intro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hzeq
  suffices h : ∀ a b : ℕ, a < b → b < N → z a ≠ z b by
    rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
    · exact absurd hzeq (h k₁ k₂ hlt hk₂)
    · exact Fin.ext heq
    · exact absurd hzeq.symm (h k₂ k₁ hgt hk₁)
  intro a b hab hbN hzab
  have haN : a < N := lt_trans hab hbN
  -- Step `a` did not terminate early since `a + 1 ≤ b < N`, so it exited `closure (P_{z a})`
  -- at `lam_a ∈ (0, 1)`.
  rcases htraj.hstep a haN with ⟨ha_end, _, _⟩ | ⟨lam_a, hlam_a0, hlam_a1, hbound_a, hxa1⟩
  · omega
  let va := katzenelsonNewtonDir m d θ Δt s_prev s_next η_prev (z a) (x a)
  have hxa_mem : x a ∈ closure (phasePolyhedron d (z a)) := htraj.hmem a haN.le
  have hxb_mem : x b ∈ closure (phasePolyhedron d (z a)) := hzab ▸ htraj.hmem b hbN.le
  have hxa1_mem : x a + lam_a • va ∈ closure (phasePolyhedron d (z a)) :=
    mem_closure_phasePolyhedron_of_le_katzenelsonBoundExit d (z a) hxa_mem va hlam_a0.le
      hbound_a le_rfl
  -- Compare `μ (a + 1)` with `(1 - lam_a) * μ a`.
  have hres_a1_scale :=
    katzenelson_step_residual_scale m d hθ hΔt s_prev s_next η_prev (z a) hxa_mem hxa1_mem
  have hres_a1 :
      implicitSystemMap m d θ Δt s_prev s_next η_prev (x (a + 1)) =
        ((1 - lam_a) * μ a) • implicitSystemMap m d θ Δt s_prev s_next η_prev (x 0) := by
    rw [hxa1, hres_a1_scale, hres a haN.le, mul_smul]
  have hμa1_eq : μ (a + 1) = (1 - lam_a) * μ a := by
    have hdiff : (μ (a + 1) - (1 - lam_a) * μ a) •
        implicitSystemMap m d θ Δt s_prev s_next η_prev (x 0) = 0 := by
      rw [sub_smul, ← hres (a + 1) haN, ← hres_a1, sub_self]
    rcases smul_eq_zero.mp hdiff with hzero | hphi0
    · exact sub_eq_zero.mp hzero
    · exact absurd hphi0 htraj.hres_init
  -- Express `x b` along the affine ray `x a + t • va` inside `closure (P_{z a})`.
  have hu : IsUnit (implicitJacobian m d θ Δt (z a)) := isUnit_implicitJacobian m d hθ hΔt (z a)
  let t : ℝ := (μ a - μ b) / μ a
  have hμa_pos : 0 < μ a := hμ_pos a haN
  have hμb_le_a1 : μ b ≤ μ (a + 1) := hμ_anti hab hbN.le
  have ht_ge : lam_a ≤ t := by
    dsimp only [t]
    rw [le_div_iff₀ hμa_pos]
    linarith [hμb_le_a1, hμa1_eq]
  have hxb_eq : x b = x a + t • va := by
    have haff_a := implicitSystemMap_eq_on_closure_phasePolyhedron m d θ Δt s_prev s_next η_prev
      (z a) hxa_mem
    have haff_b := implicitSystemMap_eq_on_closure_phasePolyhedron m d θ Δt s_prev s_next η_prev
      (z a) hxb_mem
    have hJ_diff :
        implicitJacobian m d θ Δt (z a) *ᵥ (x b - x a) =
          implicitJacobian m d θ Δt (z a) *ᵥ (t • va) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul,
        implicitJacobian_mulVec_katzenelsonNewtonDir m d hθ hΔt s_prev s_next η_prev (z a) (x a)]
      have hphi_diff :
          implicitSystemMap m d θ Δt s_prev s_next η_prev (x b) -
            implicitSystemMap m d θ Δt s_prev s_next η_prev (x a) =
            -(t • implicitSystemMap m d θ Δt s_prev s_next η_prev (x a)) := by
        rw [hres b hbN.le, hres a haN.le]
        have ht_mul : t * μ a = μ a - μ b := div_mul_cancel₀ _ hμa_pos.ne'
        ext i
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        calc
          μ b * implicitSystemMap m d θ Δt s_prev s_next η_prev (x 0) i -
              μ a * implicitSystemMap m d θ Δt s_prev s_next η_prev (x 0) i =
              -(t * μ a) * implicitSystemMap m d θ Δt s_prev s_next η_prev (x 0) i := by
            rw [ht_mul]; ring
          _ = -(t * (μ a * implicitSystemMap m d θ Δt s_prev s_next η_prev (x 0) i)) := by ring
      calc
        implicitJacobian m d θ Δt (z a) *ᵥ x b - implicitJacobian m d θ Δt (z a) *ᵥ x a =
            implicitSystemMap m d θ Δt s_prev s_next η_prev (x b) -
              implicitSystemMap m d θ Δt s_prev s_next η_prev (x a) := by
          rw [haff_b, haff_a]
          ext i
          simp
        _ = -(t • implicitSystemMap m d θ Δt s_prev s_next η_prev (x a)) := hphi_diff
        _ = t • -implicitSystemMap m d θ Δt s_prev s_next η_prev (x a) := by
          ext i
          simp
    have hmul_eq :
        ((implicitJacobian m d θ Δt (z a))⁻¹ * implicitJacobian m d θ Δt (z a)) *ᵥ (x b - x a) =
          ((implicitJacobian m d θ Δt (z a))⁻¹ * implicitJacobian m d θ Δt (z a)) *ᵥ (t • va) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hJ_diff]
    rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
      Matrix.one_mulVec, Matrix.one_mulVec] at hmul_eq
    exact sub_eq_iff_eq_add'.mp hmul_eq
  -- Since `x b ∈ closure (P_{z a})`, `t ≤ lam_a`, forcing `t = lam_a`, `b = a + 1`, and a
  -- contradiction with positive exit step `lam_b > 0` in cell `z b = z a`.
  have ht_le : t ≤ lam_a := by
    have h0t : 0 ≤ t := le_trans hlam_a0.le ht_ge
    have hmem_t : x a + t • va ∈ closure (phasePolyhedron d (z a)) := hxb_eq ▸ hxb_mem
    exact (mem_closure_phasePolyhedron_add_smul_iff d (z a) hxa_mem va h0t).mp hmem_t
      lam_a hbound_a
  have ht_eq : t = lam_a := le_antisymm ht_le ht_ge
  have hμb_eq : μ b = μ (a + 1) := by
    have ht_mul : t * μ a = μ a - μ b := div_mul_cancel₀ _ hμa_pos.ne'
    rw [ht_eq] at ht_mul
    linarith [ht_mul, hμa1_eq]
  have hb_eq : b = a + 1 := by
    have hab1 : a + 1 ≤ b := hab
    rcases lt_or_eq_of_le hab1 with hgt_succ | heq_succ
    · have hgt2 : a + 1 + 1 ≤ b := hgt_succ
      exact absurd
        (lt_of_le_of_lt (hμ_anti (a := a + 1 + 1) (b := b) hgt2 hbN.le)
          (hμ_strict (a + 1) (lt_trans hgt_succ hbN)))
        (by linarith)
    · exact heq_succ.symm
  subst hb_eq
  have hxb_eq_a1 : x (a + 1) = x a + lam_a • va := hxa1
  let vb := katzenelsonNewtonDir m d θ Δt s_prev s_next η_prev (z a) (x (a + 1))
  have hvb_eq : vb = (1 - lam_a) • va := by
    have hres_scaled :
        implicitSystemMap m d θ Δt s_prev s_next η_prev (x (a + 1)) =
          (1 - lam_a) • implicitSystemMap m d θ Δt s_prev s_next η_prev (x a) := by
      rw [hxb_eq_a1]
      exact hres_a1_scale
    dsimp only [vb, katzenelsonNewtonDir, va]
    rw [hres_scaled, Matrix.mulVec_smul, smul_neg]
  -- At step `a + 1 < N`, the trajectory moves by some `δ > 0` in direction `vb` inside
  -- `closure (P_{z (a + 1)}) = closure (P_{z a})`, contradicting maximality of `lam_a`.
  have hδ_step : ∃ δ : ℝ, 0 < δ ∧
      x (a + 1) + δ • katzenelsonNewtonDir m d θ Δt s_prev s_next η_prev (z (a + 1)) (x (a + 1)) ∈
        closure (phasePolyhedron d (z (a + 1))) := by
    rcases htraj.hstep (a + 1) hbN with ⟨_, hfull, _⟩ | ⟨lam_b, hlam_b0, _, hbound_b, _⟩
    · exact ⟨1, zero_lt_one, by simpa using hfull⟩
    · exact ⟨lam_b, hlam_b0, mem_closure_phasePolyhedron_of_le_katzenelsonBoundExit d (z (a + 1))
        (htraj.hmem (a + 1) hbN.le) _ hlam_b0.le hbound_b le_rfl⟩
  obtain ⟨δ, hδ0, hδ_mem⟩ := hδ_step
  have hδ_mem' : x a + (lam_a + δ * (1 - lam_a)) • va ∈ closure (phasePolyhedron d (z a)) := by
    have hrw :
        x (a + 1) +
            δ • katzenelsonNewtonDir m d θ Δt s_prev s_next η_prev (z (a + 1)) (x (a + 1)) =
          x a + (lam_a + δ * (1 - lam_a)) • va := by
      rw [← hzab]
      dsimp only [vb] at hvb_eq
      rw [hvb_eq, hxb_eq_a1, smul_smul, add_assoc, ← add_smul]
    rw [← hrw, hzab]
    exact hδ_mem
  have hgt_lam_a : lam_a < lam_a + δ * (1 - lam_a) := by
    have hpos : 0 < δ * (1 - lam_a) := mul_pos hδ0 (sub_pos.mpr hlam_a1)
    linarith
  exact not_mem_closure_phasePolyhedron_of_gt_katzenelsonBoundExit d (z a) hxa_mem va hbound_a
    hgt_lam_a hδ_mem'

/-- **Finite-step convergence bound (`N ≤ 3^κ`, `lines 808–811`)**: every non-degenerate
Katzenelson trajectory in `ℝ^κ` terminates in at most `3^κ` iterations. -/
theorem katzenelsonTrajectory_steps_le_three_pow {κ : ℕ} {m : SpatialMesh κ}
    {d : DiscreteSoilData κ} {θ Δt s_prev s_next : ℝ} {η_prev : Fin κ → ℝ} {N : ℕ}
    {x : ℕ → (Fin κ → ℝ)} {z : ℕ → (Fin κ → PhaseZone)}
    (hθ : 0 ≤ θ) (hΔt : 0 < Δt)
    (htraj : IsKatzenelsonTrajectory m d θ Δt s_prev s_next η_prev N x z) :
    N ≤ 3 ^ κ := by
  have hinj := katzenelsonTrajectory_zone_injective hθ hΔt htraj
  have hcard := Fintype.card_le_of_injective _ hinj
  simpa [Fintype.card_fin, Fintype.card_fun, card_phaseZone] using hcard

/-! ### 4. Appendix B Algorithmic Step and Stopping Criterion -/

/-- Tolerance and characteristic scale parameters `(t_a, t_r, s_x)` for the Appendix B
Katzenelson algorithm (`alg:katzenelson`, `lines 932`, `957`). -/
structure KatzenelsonTolerances where
  /-- Absolute residual tolerance `t_a > 0`. -/
  t_a : ℝ
  /-- Relative residual tolerance `t_r > 0`. -/
  t_r : ℝ
  /-- Characteristic enthalpy scale `s_x > 0`. -/
  s_x : ℝ
  /-- Positivity of `t_a`. -/
  ht_a : 0 < t_a
  /-- Positivity of `t_r`. -/
  ht_r : 0 < t_r
  /-- Positivity of `s_x`. -/
  hs_x : 0 < s_x

/-- Default permafrost simulation tolerances `t_r = 10^{-12}`, `t_a = 10^{-6}`, `s_x = 10^6`
(`line 957`). -/
noncomputable def defaultSoilTolerances : KatzenelsonTolerances where
  t_a := 1e-6
  t_r := 1e-12
  s_x := 1e6
  ht_a := by norm_num
  ht_r := by norm_num
  hs_x := by norm_num

/-- Residual stopping criterion `‖r‖ ≤ r_ini * t_r + t_a` (`alg:katzenelson`, `line 936`). -/
def katzenelsonStopCond {κ : ℕ} (tol : KatzenelsonTolerances) (r_ini r : Fin κ → ℝ) : Prop :=
  ‖r‖ ≤ ‖r_ini‖ * tol.t_r + tol.t_a

/-- An exact root `r = 0` always satisfies `katzenelsonStopCond`. -/
theorem katzenelsonStopCond_zero {κ : ℕ} (tol : KatzenelsonTolerances) (r_ini : Fin κ → ℝ) :
    katzenelsonStopCond tol r_ini 0 := by
  dsimp only [katzenelsonStopCond]
  rw [norm_zero]
  have hnonneg : 0 ≤ ‖r_ini‖ * tol.t_r := mul_nonneg (norm_nonneg r_ini) tol.ht_r.le
  linarith [tol.ht_a]

/-- Candidate boundary-crossing ratios `\Lambda = (-x ⊘ v, (L - x) ⊘ v)` (`alg:katzenelson`,
`lines 939–940`). -/
noncomputable def katzenelsonCandidateRatios {κ : ℕ} (d : DiscreteSoilData κ)
    (x v : Fin κ → ℝ) : Fin κ ⊕ Fin κ → ℝ
  | Sum.inl i => -x i / v i
  | Sum.inr i => (d.L i.succ - x i) / v i

/-- Filtered and ascending-sorted list `\Lambda^s` of admissible positive ratios
`\{\Lambda_i \mid \Lambda_i > t_r ∧ (i > κ → L_{i - κ} > s_x * t_r)\}` (`alg:katzenelson`,
`line 941`). -/
noncomputable def katzenelsonSortedRatios {κ : ℕ} (d : DiscreteSoilData κ)
    (tol : KatzenelsonTolerances) (x v : Fin κ → ℝ) : List ℝ :=
  let raw : List ℝ :=
    (List.finRange κ).filterMap (fun i ↦
      let r := -x i / v i
      if tol.t_r < r then some r else none) ++
    (List.finRange κ).filterMap (fun i ↦
      let r := (d.L i.succ - x i) / v i
      if tol.t_r < r ∧ tol.s_x * tol.t_r < d.L i.succ then some r else none)
  raw.mergeSort (· ≤ ·)

/-- Single algorithmic iteration of `alg:katzenelson` (`lines 937–951`) given current iterate `x`,
active cell `z`, and unit-box perturbation vector `ξ : Fin κ → ℝ` (representing `rand() ∈ [-1, 1]`
in `line 948`): returns the next iterate `x_next` and midpoint probe `x_probe` used to evaluate
`J_next = D\Phi(x_probe)`. -/
noncomputable def katzenelsonAlgStep {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (tol : KatzenelsonTolerances) (θ Δt s_prev s_next : ℝ) (η_prev : Fin κ → ℝ)
    (z : Fin κ → PhaseZone) (x ξ : Fin κ → ℝ) : (Fin κ → ℝ) × (Fin κ → ℝ) :=
  let v := katzenelsonNewtonDir m d θ Δt s_prev s_next η_prev z x
  let ls := katzenelsonSortedRatios d tol x v
  let lam1 := min (ls.headD 1) 1
  let lam2 := min ((ls.drop 1).headD 1) 1
  if tol.t_r < |lam1 - lam2| ∨ 1 - tol.t_r < lam1 then
    let x_probe := x + ((lam1 + lam2) / 2) • v
    let x_next := x + lam1 • v
    (x_next, x_probe)
  else
    let x_next := x + (lam1 / 2) • v + (tol.s_x * 1e-8) • ξ
    (x_next, x_next)

/-- In the near-corner perturbation branch (`lines 947–949`), when `‖ξ‖ ≤ 1` (`rand() ∈ [-1, 1]`),
the perturbed iterate stays within `s_x * 10^{-8}` of the half-step midpoint `x + (λ₁ / 2) v`. -/
theorem norm_katzenelsonAlgStep_corner_sub_midpoint_le {κ : ℕ} (m : SpatialMesh κ)
    (d : DiscreteSoilData κ) (tol : KatzenelsonTolerances) (θ Δt s_prev s_next : ℝ)
    (η_prev : Fin κ → ℝ) (z : Fin κ → PhaseZone) (x ξ : Fin κ → ℝ)
    (hbranch : ¬(tol.t_r <
      |min ((katzenelsonSortedRatios d tol x
            (katzenelsonNewtonDir m d θ Δt s_prev s_next η_prev z x)).headD 1) 1 -
          min (((katzenelsonSortedRatios d tol x
            (katzenelsonNewtonDir m d θ Δt s_prev s_next η_prev z x)).drop 1).headD 1) 1| ∨
      1 - tol.t_r <
        min ((katzenelsonSortedRatios d tol x
          (katzenelsonNewtonDir m d θ Δt s_prev s_next η_prev z x)).headD 1) 1))
    (hξ : ‖ξ‖ ≤ 1) :
    ‖(katzenelsonAlgStep m d tol θ Δt s_prev s_next η_prev z x ξ).1 -
        (x + (min ((katzenelsonSortedRatios d tol x
          (katzenelsonNewtonDir m d θ Δt s_prev s_next η_prev z x)).headD 1) 1 / 2) •
          katzenelsonNewtonDir m d θ Δt s_prev s_next η_prev z x)‖ ≤
      tol.s_x * 1e-8 := by
  dsimp only [katzenelsonAlgStep]
  rw [ite_eq_right hbranch]
  have hsub :
      x + (min ((katzenelsonSortedRatios d tol x
            (katzenelsonNewtonDir m d θ Δt s_prev s_next η_prev z x)).headD 1) 1 / 2) •
          katzenelsonNewtonDir m d θ Δt s_prev s_next η_prev z x +
        (tol.s_x * 1e-8) • ξ -
      (x + (min ((katzenelsonSortedRatios d tol x
            (katzenelsonNewtonDir m d θ Δt s_prev s_next η_prev z x)).headD 1) 1 / 2) •
          katzenelsonNewtonDir m d θ Δt s_prev s_next η_prev z x) =
      (tol.s_x * 1e-8) • ξ := add_sub_cancel_left _ _
  rw [hsub, norm_smul, Real.norm_eq_abs]
  have hpos : 0 < tol.s_x * 1e-8 := mul_pos tol.hs_x (by norm_num)
  rw [abs_of_pos hpos]
  nlinarith

/-! ### 5. Non-Vacuity Witness on `sampleSpatialMesh` and `sampleDiscreteSoilData` -/

/-- Concrete Crank–Nicolson (`θ = 1 / 2`, `Δt = 1`) non-vacuity witness on `sampleSpatialMesh`
and `sampleDiscreteSoilData`: starting from a non-equilibrium frozen state `x 0` under cooling
surface temperatures (`s_prev = -2`, `s_next = -3`), there exists a `1`-step Katzenelson
trajectory (`1 ≤ 3^2`) reaching an exact root `\Phi(x 1) = 0` that satisfies the Appendix B
stopping criterion `katzenelsonStopCond defaultSoilTolerances`. -/
theorem samplePermafrost_katzenelson_converges :
    ∃ (x : ℕ → (Fin 2 → ℝ)) (z : ℕ → (Fin 2 → PhaseZone)),
      IsKatzenelsonTrajectory sampleSpatialMesh sampleDiscreteSoilData
        (1 / 2) 1 (-2) (-3) ![-1750000, -1600000] 1 x z ∧
      implicitSystemMap sampleSpatialMesh sampleDiscreteSoilData
        (1 / 2) 1 (-2) (-3) ![-1750000, -1600000] (x 1) = 0 ∧
      katzenelsonStopCond defaultSoilTolerances
        (implicitSystemMap sampleSpatialMesh sampleDiscreteSoilData
          (1 / 2) 1 (-2) (-3) ![-1750000, -1600000] (x 0))
        (implicitSystemMap sampleSpatialMesh sampleDiscreteSoilData
          (1 / 2) 1 (-2) (-3) ![-1750000, -1600000] (x 1)) := by
  let z0 : Fin 2 → PhaseZone := fun _ ↦ .frozen
  let hPhi := implicitSystemHomeomorph sampleSpatialMesh sampleDiscreteSoilData
    (by norm_num : (0 : ℝ) ≤ 1 / 2) zero_lt_one (-2) (-3) ![-1750000, -1600000]
  let xstar : Fin 2 → ℝ := hPhi.symm 0
  have hroot_star :
      implicitSystemMap sampleSpatialMesh sampleDiscreteSoilData
        (1 / 2) 1 (-2) (-3) ![-1750000, -1600000] xstar = 0 :=
    hPhi.apply_symm_apply 0
  let hu := isUnit_implicitJacobian sampleSpatialMesh sampleDiscreteSoilData
    (by norm_num : (0 : ℝ) ≤ 1 / 2) zero_lt_one z0
  have hprev_zone :
      (![-1750000, -1600000] : Fin 2 → ℝ) ∈ phasePolyhedron sampleDiscreteSoilData z0 := by
    intro i
    fin_cases i <;> simp [z0]
  have hprev_flux :
      stepFluxOp sampleSpatialMesh sampleDiscreteSoilData (-2)
          (nodalBeta sampleDiscreteSoilData ![-1750000, -1600000]) =
        fluxZoneMatrix sampleSpatialMesh sampleDiscreteSoilData z0 *ᵥ
            ((![-1750000, -1600000] : Fin 2 → ℝ) -
              zoneShiftVec sampleDiscreteSoilData z0) +
          bdryFluxVec sampleSpatialMesh sampleDiscreteSoilData (-2) :=
    stepFluxOp_nodalBeta_eq_on_phasePolyhedron sampleSpatialMesh sampleDiscreteSoilData z0 (-2)
      hprev_zone
  let y : Fin 2 → ℝ :=
    -((implicitJacobian sampleSpatialMesh sampleDiscreteSoilData (1 / 2) 1 z0)⁻¹ *ᵥ
      implicitZoneOffset sampleSpatialMesh sampleDiscreteSoilData
        (1 / 2) 1 (-2) (-3) ![-1750000, -1600000] z0)
  have hy_zone : y ∈ phasePolyhedron sampleDiscreteSoilData z0 := by
    intro i
    dsimp only [z0, y]
    rw [phaseZoneOf_eq_frozen_iff, implicitZoneOffset_def, hprev_flux]
    fin_cases i <;>
      simp only [Matrix.inv_def, Matrix.det_fin_two, Matrix.adjugate_fin_two,
        Ring.inverse_eq_inv, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply, smul_eq_mul,
        Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      simp only [implicitJacobian_def, Matrix.tridiag_def,
        Matrix.of_apply, implicitJacDiag_def, implicitJacSubdiag_def, implicitJacSuperdiag_def,
        fluxZoneDiag_def, fluxZoneSubdiag_def, fluxZoneSuperdiag_def,
        elemConductanceRate_def, nodalInvHeatCap_def, fluxZoneMatrix_def, zoneShiftVec_def,
        bdryFluxVec_def, massMatrix_def, SpatialMesh.elemSize_def, elemThermalCond_def,
        sampleSpatialMesh_x, sampleDiscreteSoilData_k_f, sampleDiscreteSoilData_c_f,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.castSucc_zero, Fin.castSucc_one,
        ite_true, z0] <;>
      norm_num
  have hy_root :
      implicitSystemMap sampleSpatialMesh sampleDiscreteSoilData
        (1 / 2) 1 (-2) (-3) ![-1750000, -1600000] y = 0 := by
    rw [implicitSystemMap_eq_on_phasePolyhedron sampleSpatialMesh sampleDiscreteSoilData
      (1 / 2) 1 (-2) (-3) ![-1750000, -1600000] z0 hy_zone]
    dsimp only [y]
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mulVec,
      neg_add_cancel]
  have hxstar_zone : xstar ∈ phasePolyhedron sampleDiscreteSoilData z0 := by
    have hxy : xstar = y := hPhi.injective (hroot_star.trans hy_root.symm)
    rwa [hxy]
  let x0 : Fin 2 → ℝ := xstar + ![-100000, -100000]
  have hx0_zone : x0 ∈ phasePolyhedron sampleDiscreteSoilData z0 := by
    intro i
    have hsi : xstar i < 0 := phaseZoneOf_eq_frozen_iff.mp (hxstar_zone i)
    fin_cases i <;> dsimp [z0] at hsi ⊢ <;> rw [phaseZoneOf_eq_frozen_iff] <;>
      simp only [x0, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> linarith
  have hx0_res :
      implicitSystemMap sampleSpatialMesh sampleDiscreteSoilData
        (1 / 2) 1 (-2) (-3) ![-1750000, -1600000] x0 ≠ 0 := by
    intro h0
    have hxeq : x0 = xstar := hPhi.injective (h0.trans hroot_star.symm)
    have h0' := congr_fun hxeq 0
    simp only [x0, Pi.add_apply, Matrix.cons_val_zero] at h0'
    linarith
  have hv0 :
      katzenelsonNewtonDir sampleSpatialMesh sampleDiscreteSoilData
        (1 / 2) 1 (-2) (-3) ![-1750000, -1600000] z0 x0 =
      xstar - x0 := by
    have hJ :
        implicitJacobian sampleSpatialMesh sampleDiscreteSoilData (1 / 2) 1 z0 *ᵥ
            katzenelsonNewtonDir sampleSpatialMesh sampleDiscreteSoilData
              (1 / 2) 1 (-2) (-3) ![-1750000, -1600000] z0 x0 =
          implicitJacobian sampleSpatialMesh sampleDiscreteSoilData (1 / 2) 1 z0 *ᵥ
            (xstar - x0) := by
      rw [implicitJacobian_mulVec_katzenelsonNewtonDir sampleSpatialMesh sampleDiscreteSoilData
        (by norm_num : (0 : ℝ) ≤ 1 / 2) zero_lt_one, Matrix.mulVec_sub,
        implicitSystemMap_eq_on_phasePolyhedron sampleSpatialMesh sampleDiscreteSoilData
          (1 / 2) 1 (-2) (-3) ![-1750000, -1600000] z0 hx0_zone]
      have haff_star := implicitSystemMap_eq_on_phasePolyhedron sampleSpatialMesh
        sampleDiscreteSoilData (1 / 2) 1 (-2) (-3) ![-1750000, -1600000] z0 hxstar_zone
      rw [hroot_star] at haff_star
      ext i
      have hi := congr_fun haff_star i
      simp only [Pi.add_apply, Pi.zero_apply] at hi
      simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply]
      linarith
    have hmul :
        ((implicitJacobian sampleSpatialMesh sampleDiscreteSoilData (1 / 2) 1 z0)⁻¹ *
            implicitJacobian sampleSpatialMesh sampleDiscreteSoilData (1 / 2) 1 z0) *ᵥ
          katzenelsonNewtonDir sampleSpatialMesh sampleDiscreteSoilData
            (1 / 2) 1 (-2) (-3) ![-1750000, -1600000] z0 x0 =
        ((implicitJacobian sampleSpatialMesh sampleDiscreteSoilData (1 / 2) 1 z0)⁻¹ *
            implicitJacobian sampleSpatialMesh sampleDiscreteSoilData (1 / 2) 1 z0) *ᵥ
          (xstar - x0) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hJ]
    rwa [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
      Matrix.one_mulVec, Matrix.one_mulVec] at hmul
  let x : ℕ → (Fin 2 → ℝ) := fun k ↦ if k = 0 then x0 else xstar
  let z : ℕ → (Fin 2 → PhaseZone) := fun _ ↦ z0
  refine ⟨x, z, ?_, hroot_star, ?_⟩
  · refine ⟨hx0_res, ?_, ?_⟩
    · intro k hk
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
      · exact subset_closure hx0_zone
      · exact subset_closure hxstar_zone
    · intro k hk
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      left
      refine ⟨rfl, ?_, ?_⟩
      · have hsum : x 0 + katzenelsonNewtonDir sampleSpatialMesh sampleDiscreteSoilData
            (1 / 2) 1 (-2) (-3) ![-1750000, -1600000] (z 0) (x 0) = xstar := by
          change x0 + katzenelsonNewtonDir sampleSpatialMesh sampleDiscreteSoilData
            (1 / 2) 1 (-2) (-3) ![-1750000, -1600000] z0 x0 = xstar
          rw [hv0, add_sub_cancel]
        rw [hsum]
        exact subset_closure hxstar_zone
      · change xstar = x0 + katzenelsonNewtonDir sampleSpatialMesh sampleDiscreteSoilData
          (1 / 2) 1 (-2) (-3) ![-1750000, -1600000] z0 x0
        rw [hv0, add_sub_cancel]
  · rw [show x 1 = xstar from rfl, hroot_star]
    exact katzenelsonStopCond_zero defaultSoilTolerances _

end Papers.arxiv_2504_02475
