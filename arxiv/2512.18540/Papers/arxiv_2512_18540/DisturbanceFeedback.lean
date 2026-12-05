module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cao, Luca Furieri, "Distributed
   Control of Network Systems in the Space of Stabilizing Graph Neural Network Policies",
   arXiv:2512.18540 (v2), https://arxiv.org/abs/2512.18540. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18540.SequenceOperators
public import PaperLib.Optimization.Control.StateRollout

/-!
# Strictly Causal Plants and Disturbance-Feedback Equivalence

Formalizes strictly causal nonlinear plants, constructive closed-loop trajectories, the
Youla / MAD disturbance-feedback equivalence (Theorem 1), the discrete-time shift-dynamics
operator bridged to `Dynamics.stateRollout`, and a damped linear non-vacuity witness from
`arXiv:2512.18540v2` (Section 2.1 and Section 3.1).

## Main declarations

- **Strictly causal nonlinear plants and closed-loop trajectories**: `IsStrictlyCausalPlant`,
  `isStrictlyCausalPlant_def`, `isStrictlyCausalPlant_iff`, `plantTrajectory`, `plantTrajectory_eq`,
  `eq_plantTrajectory_iff`, `isCausal_plantTrajectory`, `closedLoopState`, `closedLoopState_eq`,
  `eq_closedLoopState_iff`, `isCausal_closedLoopState`, `isCausal_closedLoopControl`,
  `disturbanceFeedbackController`, `disturbanceFeedbackController_eq`,
  `isCausal_disturbanceFeedbackController`, `closedLoopState_disturbanceFeedbackController`.
- **Disturbance-feedback equivalence and state-rollout bridge**: `theorem_1_forward`,
  `theorem_1_converse`, `theorem_1_iff`, `theorem_1_exists_iff`, `shiftDynamicsOp`,
  `shiftDynamicsOp_def`, `shiftDynamicsOp_zero`, `shiftDynamicsOp_succ`,
  `isStrictlyCausalPlant_shiftDynamicsOp`, `plantTrajectory_shiftDynamicsOp_eq_stateRollout`,
  `exists_theorem_1_witness`.

## Source correspondence

- `arXiv:2512.18540v2`, Section 2.1 & Section 3.1 (*Theorem 1*): `IsStrictlyCausalPlant`,
  `plantTrajectory`, `closedLoopState`, `disturbanceFeedbackController`, `theorem_1_forward`,
  `theorem_1_converse`, `theorem_1_iff`, `theorem_1_exists_iff`.
-/

@[expose] public section

open PaperLib
open scoped ENNReal

namespace Papers.arxiv_2512_18540

/-! ### 1. Strictly causal nonlinear plants and closed-loop trajectories -/

section StrictlyCausalPlant

/-- A two-argument sequence operator `F : (ℕ → X) → (ℕ → U) → (ℕ → X)` is a *strictly causal
plant* if `F x u t` depends only on `x s` and `u s` for strictly earlier times `s < t`. -/
def IsStrictlyCausalPlant {X U : Type*} (F : (ℕ → X) → (ℕ → U) → (ℕ → X)) : Prop :=
  ∀ x₁ x₂ u₁ u₂ t, (∀ s < t, x₁ s = x₂ s) → (∀ s < t, u₁ s = u₂ s) → F x₁ u₁ t = F x₂ u₂ t

/-- Definitional unfolding of `IsStrictlyCausalPlant`. -/
theorem isStrictlyCausalPlant_def {X U : Type*} (F : (ℕ → X) → (ℕ → U) → (ℕ → X)) :
    IsStrictlyCausalPlant F =
      ∀ x₁ x₂ u₁ u₂ t,
        (∀ s < t, x₁ s = x₂ s) → (∀ s < t, u₁ s = u₂ s) → F x₁ u₁ t = F x₂ u₂ t := rfl

/-- Characterization of `IsStrictlyCausalPlant`. -/
@[simp, grind =]
lemma isStrictlyCausalPlant_iff {X U : Type*} (F : (ℕ → X) → (ℕ → U) → (ℕ → X)) :
    IsStrictlyCausalPlant F ↔
      ∀ x₁ x₂ u₁ u₂ t,
        (∀ s < t, x₁ s = x₂ s) → (∀ s < t, u₁ s = u₂ s) → F x₁ u₁ t = F x₂ u₂ t := Iff.rfl

/-- Constructive closed-loop state trajectory induced by input `u` and disturbance `w` on a
plant `F`, defined by strong recursion on `t : ℕ`. -/
def plantTrajectory {X U : Type*} [Zero X] [Add X]
    (F : (ℕ → X) → (ℕ → U) → (ℕ → X)) (u : ℕ → U) (w : ℕ → X) (t : ℕ) : X :=
  F (fun s ↦ if _h : s < t then plantTrajectory F u w s else 0) u t + w t
termination_by t

private lemma plantTrajectory_unfold {X U : Type*} [Zero X] [Add X]
    (F : (ℕ → X) → (ℕ → U) → (ℕ → X)) (u : ℕ → U) (w : ℕ → X) (t : ℕ) :
    plantTrajectory F u w t =
      F (fun s ↦ if _h : s < t then plantTrajectory F u w s else 0) u t + w t := by
  rw [plantTrajectory]

/-- Fixed-point equation `plantTrajectory F u w t = F (plantTrajectory F u w) u t + w t` for a
strictly causal plant `F`. -/
theorem plantTrajectory_eq {X U : Type*} [Zero X] [Add X]
    {F : (ℕ → X) → (ℕ → U) → (ℕ → X)} (hF : IsStrictlyCausalPlant F)
    (u : ℕ → U) (w : ℕ → X) (t : ℕ) :
    plantTrajectory F u w t = F (plantTrajectory F u w) u t + w t := by
  rw [plantTrajectory_unfold]
  congr 1
  exact hF _ _ u u t (fun s hs ↦ by split_ifs; rfl) (fun _ _ ↦ rfl)

/-- Existence and uniqueness of the plant trajectory: `x` satisfies `x t = F x u t + w t` for all
`t` if and only if `x = plantTrajectory F u w`. -/
theorem eq_plantTrajectory_iff {X U : Type*} [Zero X] [Add X]
    {F : (ℕ → X) → (ℕ → U) → (ℕ → X)} (hF : IsStrictlyCausalPlant F)
    (u : ℕ → U) (w : ℕ → X) (x : ℕ → X) :
    (∀ t, x t = F x u t + w t) ↔ x = plantTrajectory F u w := by
  refine ⟨fun hx ↦ funext fun t ↦ ?_, fun h t ↦ ?_⟩
  · induction t using Nat.strong_induction_on with
    | ind t ih =>
      rw [hx t, plantTrajectory_unfold]
      congr 1
      refine hF x _ u u t (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
      split_ifs
      exact ih s hs
  · subst h
    exact plantTrajectory_eq hF u w t

/-- The open-loop plant map `uw ↦ plantTrajectory F (Prod.fst ∘ uw) (Prod.snd ∘ uw)` is causal
whenever `F` is a strictly causal plant. -/
theorem isCausal_plantTrajectory {X U : Type*} [Zero X] [Add X]
    {F : (ℕ → X) → (ℕ → U) → (ℕ → X)} (hF : IsStrictlyCausalPlant F) :
    IsCausal (fun uw : ℕ → U × X ↦ plantTrajectory F (Prod.fst ∘ uw) (Prod.snd ∘ uw)) := by
  intro uw₁ uw₂ t
  induction t using Nat.strong_induction_on generalizing uw₁ uw₂ with
  | ind t ih =>
    intro huw
    dsimp only
    rw [plantTrajectory_eq hF, plantTrajectory_eq hF]
    congr 1
    · refine hF _ _ _ _ t (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · exact ih s hs uw₁ uw₂ fun r hr ↦ huw r (hr.trans hs.le)
      · exact congrArg Prod.fst (huw s hs.le)
    · exact congrArg Prod.snd (huw t le_rfl)

/-- Constructive closed-loop state trajectory under a state-feedback controller `π` and disturbance
`w`, defined by strong recursion on `t : ℕ`. -/
def closedLoopState {X U : Type*} [Zero X] [Add X]
    (F : (ℕ → X) → (ℕ → U) → (ℕ → X)) (π : (ℕ → X) → (ℕ → U)) (w : ℕ → X) (t : ℕ) : X :=
  let xPrev : ℕ → X := fun s ↦ if _h : s < t then closedLoopState F π w s else 0
  F xPrev (π xPrev) t + w t
termination_by t

private lemma closedLoopState_unfold {X U : Type*} [Zero X] [Add X]
    (F : (ℕ → X) → (ℕ → U) → (ℕ → X)) (π : (ℕ → X) → (ℕ → U)) (w : ℕ → X) (t : ℕ) :
    closedLoopState F π w t =
      F (fun s ↦ if _h : s < t then closedLoopState F π w s else 0)
        (π (fun s ↦ if _h : s < t then closedLoopState F π w s else 0)) t + w t := by
  rw [closedLoopState]

/-- Closed-loop state equation `closedLoopState F π w t = F x (π x) t + w t` for a strictly
causal plant `F` and causal controller `π`. -/
theorem closedLoopState_eq {X U : Type*} [Zero X] [Add X]
    {F : (ℕ → X) → (ℕ → U) → (ℕ → X)} (hF : IsStrictlyCausalPlant F)
    {π : (ℕ → X) → (ℕ → U)} (hπ : IsCausal π) (w : ℕ → X) (t : ℕ) :
    closedLoopState F π w t =
      F (closedLoopState F π w) (π (closedLoopState F π w)) t + w t := by
  rw [closedLoopState_unfold]
  congr 1
  refine hF _ _ _ _ t (fun s hs ↦ ?_) (fun s hs ↦ hπ _ _ s fun r hr ↦ ?_)
  · split_ifs
    rfl
  · have hrt : r < t := hr.trans_lt hs
    split_ifs
    rfl

/-- Existence and uniqueness of the closed-loop state trajectory under a causal state-feedback
controller `π`. -/
theorem eq_closedLoopState_iff {X U : Type*} [Zero X] [Add X]
    {F : (ℕ → X) → (ℕ → U) → (ℕ → X)} (hF : IsStrictlyCausalPlant F)
    {π : (ℕ → X) → (ℕ → U)} (hπ : IsCausal π) (w : ℕ → X) (x : ℕ → X) :
    (∀ t, x t = F x (π x) t + w t) ↔ x = closedLoopState F π w := by
  refine ⟨fun hx ↦ funext fun t ↦ ?_, fun h t ↦ ?_⟩
  · induction t using Nat.strong_induction_on with
    | ind t ih =>
      rw [hx t, closedLoopState_unfold]
      congr 1
      refine hF x _ (π x) _ t (fun s hs ↦ ?_) (fun s hs ↦ hπ x _ s fun r hr ↦ ?_)
      · split_ifs
        exact ih s hs
      · have hrt : r < t := hr.trans_lt hs
        split_ifs
        exact ih r hrt
  · subst h
    exact closedLoopState_eq hF hπ w t

/-- The closed-loop disturbance-to-state map `w ↦ closedLoopState F π w` is causal whenever `F`
is strictly causal and `π` is causal. -/
theorem isCausal_closedLoopState {X U : Type*} [Zero X] [Add X]
    {F : (ℕ → X) → (ℕ → U) → (ℕ → X)} (hF : IsStrictlyCausalPlant F)
    {π : (ℕ → X) → (ℕ → U)} (hπ : IsCausal π) :
    IsCausal (closedLoopState F π) := by
  intro w₁ w₂ t
  induction t using Nat.strong_induction_on generalizing w₁ w₂ with
  | ind t ih =>
    intro hw
    rw [closedLoopState_eq hF hπ, closedLoopState_eq hF hπ]
    congr 1
    · refine hF _ _ _ _ t (fun s hs ↦ ?_) (fun s hs ↦ hπ _ _ s fun r hr ↦ ?_)
      · exact ih s hs w₁ w₂ fun r hr ↦ hw r (hr.trans hs.le)
      · have hrt : r < t := hr.trans_lt hs
        exact ih r hrt w₁ w₂ fun q hq ↦ hw q (hq.trans hrt.le)
    · exact hw t le_rfl

/-- The closed-loop disturbance-to-control map `w ↦ π (closedLoopState F π w)` is causal
whenever `F` is strictly causal and `π` is causal. -/
theorem isCausal_closedLoopControl {X U : Type*} [Zero X] [Add X]
    {F : (ℕ → X) → (ℕ → U) → (ℕ → X)} (hF : IsStrictlyCausalPlant F)
    {π : (ℕ → X) → (ℕ → U)} (hπ : IsCausal π) :
    IsCausal (fun w ↦ π (closedLoopState F π w)) :=
  hπ.comp (isCausal_closedLoopState hF hπ)

/-- Causal state-feedback controller realized by a causal disturbance-feedback operator `M` via
reconstructing the disturbance estimate `x - F x u` online. -/
def disturbanceFeedbackController {X U : Type*} [Zero U] [Sub X]
    (F : (ℕ → X) → (ℕ → U) → (ℕ → X)) (M : (ℕ → X) → (ℕ → U))
    (x : ℕ → X) (t : ℕ) : U :=
  let uPrev : ℕ → U :=
    fun s ↦ if _h : s < t then disturbanceFeedbackController F M x s else 0
  M (fun s ↦ x s - F x uPrev s) t
termination_by t

private lemma disturbanceFeedbackController_unfold {X U : Type*} [Zero U] [Sub X]
    (F : (ℕ → X) → (ℕ → U) → (ℕ → X)) (M : (ℕ → X) → (ℕ → U))
    (x : ℕ → X) (t : ℕ) :
    disturbanceFeedbackController F M x t =
      M (fun s ↦ x s - F x
        (fun r ↦ if _h : r < t then disturbanceFeedbackController F M x r else 0) s) t := by
  rw [disturbanceFeedbackController]

/-- Fixed-point identity for `disturbanceFeedbackController` when `F` is strictly causal and `M`
is causal. -/
theorem disturbanceFeedbackController_eq {X U : Type*} [Zero U] [Sub X]
    {F : (ℕ → X) → (ℕ → U) → (ℕ → X)} (hF : IsStrictlyCausalPlant F)
    {M : (ℕ → X) → (ℕ → U)} (hM : IsCausal M) (x : ℕ → X) (t : ℕ) :
    disturbanceFeedbackController F M x t =
      M (fun s ↦ x s - F x (disturbanceFeedbackController F M x) s) t := by
  rw [disturbanceFeedbackController_unfold]
  refine hM _ _ t fun s hs ↦ ?_
  congr 1
  refine hF x x _ _ s (fun _ _ ↦ rfl) fun r hr ↦ ?_
  have hrt : r < t := hr.trans_le hs
  split_ifs
  rfl

/-- `disturbanceFeedbackController F M` is causal whenever `F` is strictly causal and `M` is
causal. -/
theorem isCausal_disturbanceFeedbackController {X U : Type*} [Zero U] [Sub X]
    {F : (ℕ → X) → (ℕ → U) → (ℕ → X)} (hF : IsStrictlyCausalPlant F)
    {M : (ℕ → X) → (ℕ → U)} (hM : IsCausal M) :
    IsCausal (disturbanceFeedbackController F M) := by
  intro x₁ x₂ t
  induction t using Nat.strong_induction_on generalizing x₁ x₂ with
  | ind t ih =>
    intro hx
    rw [disturbanceFeedbackController_unfold, disturbanceFeedbackController_unfold]
    refine hM _ _ t fun s hs ↦ ?_
    congr 1
    · exact hx s hs
    · refine hF _ _ _ _ s (fun r hr ↦ hx r (hr.le.trans hs)) fun r hr ↦ ?_
      have hrt : r < t := hr.trans_le hs
      split_ifs
      exact ih r hrt x₁ x₂ fun q hq ↦ hx q (hq.trans hrt.le)

/-- Deploying `disturbanceFeedbackController F M` in closed loop with `F` reproduces the exact
open-loop trajectory `plantTrajectory F (M w) w` and control `M w` for every disturbance `w`. -/
theorem closedLoopState_disturbanceFeedbackController {X U : Type*} [AddCommGroup X] [Zero U]
    {F : (ℕ → X) → (ℕ → U) → (ℕ → X)} (hF : IsStrictlyCausalPlant F)
    {M : (ℕ → X) → (ℕ → U)} (hM : IsCausal M) (w : ℕ → X) :
    let π := disturbanceFeedbackController F M
    closedLoopState F π w = plantTrajectory F (M w) w ∧ π (closedLoopState F π w) = M w := by
  intro π
  have hπx : disturbanceFeedbackController F M (plantTrajectory F (M w) w) = M w := by
    ext t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      rw [disturbanceFeedbackController_eq hF hM]
      refine hM _ w t fun s hs ↦ ?_
      have hF_eq :
          F (plantTrajectory F (M w) w)
            (disturbanceFeedbackController F M (plantTrajectory F (M w) w)) s =
          F (plantTrajectory F (M w) w) (M w) s :=
        hF _ _ _ (M w) s (fun _ _ ↦ rfl) fun r hr ↦ ih r (hr.trans_le hs)
      rw [hF_eq, plantTrajectory_eq hF (M w) w s, add_sub_cancel_left]
  have hx_cl : plantTrajectory F (M w) w = closedLoopState F π w :=
    (eq_closedLoopState_iff hF (isCausal_disturbanceFeedbackController hF hM) w _).mp fun t ↦ by
      have hFu :
          F (plantTrajectory F (M w) w)
            (disturbanceFeedbackController F M (plantTrajectory F (M w) w)) t =
          F (plantTrajectory F (M w) w) (M w) t :=
        congrArg (fun f ↦ F (plantTrajectory F (M w) w) f t) hπx
      change plantTrajectory F (M w) w t =
        F (plantTrajectory F (M w) w)
          (disturbanceFeedbackController F M (plantTrajectory F (M w) w)) t + w t
      rw [hFu, plantTrajectory_eq hF (M w) w t]
  exact ⟨hx_cl.symm, by rw [← hx_cl]; exact hπx⟩

end StrictlyCausalPlant

/-! ### 2. Youla / MAD disturbance-feedback equivalence and state-rollout bridge -/

section Theorem1

/-- Forward direction of the disturbance-feedback equivalence: if `F` is a strictly causal plant
whose open-loop trajectory map is `IsLpStable p`, and `M` is `IsLpStable p`, then `u := M w` and
`x := plantTrajectory F u w` satisfy `u = M (x - F x u)` and `w ↦ (x, u)` is `IsLpStable p`. -/
theorem theorem_1_forward
    {X U : Type*} [NormedAddCommGroup X] [NormedAddCommGroup U]
    {p : ℝ} {F : (ℕ → X) → (ℕ → U) → (ℕ → X)} (hF : IsStrictlyCausalPlant F)
    (hPlant : IsLpStable p
      (fun uw : ℕ → U × X ↦ plantTrajectory F (Prod.fst ∘ uw) (Prod.snd ∘ uw)))
    {M : (ℕ → X) → (ℕ → U)} (hM : IsLpStable p M) :
    (∀ w : ℕ → X,
      let u := M w
      let x := plantTrajectory F u w
      u = M (fun t ↦ x t - F x u t)) ∧
    IsLpStable p (fun w t ↦ (plantTrajectory F (M w) w t, M w t)) := by
  refine ⟨fun w ↦ ?_, hPlant.prod_pair hM⟩
  dsimp only
  have hsub : (fun t ↦ plantTrajectory F (M w) w t - F (plantTrajectory F (M w) w) (M w) t) = w :=
    funext fun t ↦ by rw [plantTrajectory_eq hF (M w) w t, add_sub_cancel_left]
  rw [hsub]

/-- Converse direction of the disturbance-feedback equivalence: if `F` is strictly causal and `π`
is a causal state-feedback controller whose closed-loop map `w ↦ (x, π x)` is `IsLpStable p`, then
`M := fun w ↦ π (closedLoopState F π w)` is `IsLpStable p` and induces the identical closed-loop
state and control trajectories. -/
theorem theorem_1_converse
    {X U : Type*} [NormedAddCommGroup X] [NormedAddCommGroup U]
    {p : ℝ} {F : (ℕ → X) → (ℕ → U) → (ℕ → X)} (hF : IsStrictlyCausalPlant F)
    {π : (ℕ → X) → (ℕ → U)} (hπ : IsCausal π)
    (hCL : IsLpStable p
      (fun w t ↦ (closedLoopState F π w t, π (closedLoopState F π w) t))) :
    let M : (ℕ → X) → (ℕ → U) := fun w ↦ π (closedLoopState F π w)
    IsLpStable p M ∧
      ∀ w, plantTrajectory F (M w) w = closedLoopState F π w ∧
        M w = π (closedLoopState F π w) := by
  intro M
  refine ⟨⟨isCausal_closedLoopControl hF hπ, fun w hw ↦ ?_⟩, fun w ↦ ⟨?_, rfl⟩⟩
  · exact (hCL.2 w hw).mono' fun t ↦ (le_max_right _ _).trans_eq (Prod.norm_mk _ _).symm
  · exact ((eq_plantTrajectory_iff hF (M w) w (closedLoopState F π w)).mp
      (closedLoopState_eq hF hπ w)).symm

/-- Full trajectory-level equivalence between causal stabilizing state-feedback controllers `π`
and `IsLpStable p` disturbance-feedback operators `M` on an `IsLpStable p` strictly causal
plant `F`. -/
theorem theorem_1_iff
    {X U : Type*} [NormedAddCommGroup X] [NormedAddCommGroup U]
    {p : ℝ} {F : (ℕ → X) → (ℕ → U) → (ℕ → X)} (hF : IsStrictlyCausalPlant F)
    (hPlant : IsLpStable p
      (fun uw : ℕ → U × X ↦ plantTrajectory F (Prod.fst ∘ uw) (Prod.snd ∘ uw)))
    (Φ : (ℕ → X) → (ℕ → X × U)) :
    (∃ π : (ℕ → X) → (ℕ → U), IsCausal π ∧
      IsLpStable p
        (fun w t ↦ (closedLoopState F π w t, π (closedLoopState F π w) t)) ∧
      ∀ w, Φ w = fun t ↦ (closedLoopState F π w t, π (closedLoopState F π w) t)) ↔
    (∃ M : (ℕ → X) → (ℕ → U), IsLpStable p M ∧
      ∀ w, Φ w = fun t ↦ (plantTrajectory F (M w) w t, M w t)) := by
  refine ⟨fun ⟨π, hπ, hCL, hΦ⟩ ↦ ?_, fun ⟨M, hM, hΦ⟩ ↦ ?_⟩
  · obtain ⟨hM, htraj⟩ := theorem_1_converse hF hπ hCL
    refine ⟨_, hM, fun w ↦ ?_⟩
    rw [hΦ w]
    ext t <;> simp [(htraj w).1]
  · refine ⟨disturbanceFeedbackController F M,
      isCausal_disturbanceFeedbackController hF hM.1, ?_, fun w ↦ ?_⟩
    · have hpair := (theorem_1_forward hF hPlant hM).2
      have heq :
          (fun w t ↦ (closedLoopState F (disturbanceFeedbackController F M) w t,
            disturbanceFeedbackController F M
              (closedLoopState F (disturbanceFeedbackController F M) w) t)) =
          (fun w t ↦ (plantTrajectory F (M w) w t, M w t)) := by
        ext w t
        · exact congrFun (closedLoopState_disturbanceFeedbackController hF hM.1 w).1 t
        · exact congrFun (closedLoopState_disturbanceFeedbackController hF hM.1 w).2 t
      rwa [heq]
    · rw [hΦ w]
      ext t
      · exact (congrFun (closedLoopState_disturbanceFeedbackController hF hM.1 w).1 t).symm
      · exact (congrFun (closedLoopState_disturbanceFeedbackController hF hM.1 w).2 t).symm

/-- Policy-existence equivalence: a strictly causal `IsLpStable p` plant admits a causal
`IsLpStable p` state-feedback controller if and only if it admits an `IsLpStable p`
disturbance-feedback operator. -/
theorem theorem_1_exists_iff
    {X U : Type*} [NormedAddCommGroup X] [NormedAddCommGroup U]
    {p : ℝ} {F : (ℕ → X) → (ℕ → U) → (ℕ → X)} (hF : IsStrictlyCausalPlant F)
    (hPlant : IsLpStable p
      (fun uw : ℕ → U × X ↦ plantTrajectory F (Prod.fst ∘ uw) (Prod.snd ∘ uw))) :
    (∃ π : (ℕ → X) → (ℕ → U), IsCausal π ∧
      IsLpStable p
        (fun w t ↦ (closedLoopState F π w t, π (closedLoopState F π w) t))) ↔
    (∃ M : (ℕ → X) → (ℕ → U), IsLpStable p M) := by
  refine ⟨fun ⟨π, hπ, hCL⟩ ↦ ⟨_, (theorem_1_converse hF hπ hCL).1⟩, fun ⟨M, hM⟩ ↦ ?_⟩
  obtain ⟨π, hπ, hCL, _⟩ :=
    (theorem_1_iff hF hPlant (fun w t ↦ (plantTrajectory F (M w) w t, M w t))).mpr
      ⟨M, hM, fun _ ↦ rfl⟩
  exact ⟨π, hπ, hCL⟩

/-- Strictly causal shift-dynamics operator induced by a one-step transition law
`f : ℕ → X → U → X`. -/
def shiftDynamicsOp {X U : Type*} [Zero X]
    (f : ℕ → X → U → X) (x : ℕ → X) (u : ℕ → U) : ℕ → X
  | 0 => 0
  | k + 1 => f k (x k) (u k)

/-- Definitional equation for `shiftDynamicsOp`. -/
theorem shiftDynamicsOp_def {X U : Type*} [Zero X]
    (f : ℕ → X → U → X) (x : ℕ → X) (u : ℕ → U) (t : ℕ) :
    shiftDynamicsOp f x u t = match t with | 0 => 0 | k + 1 => f k (x k) (u k) := by
  cases t <;> rfl

/-- Initial value `shiftDynamicsOp f x u 0 = 0`. -/
@[simp, grind =]
lemma shiftDynamicsOp_zero {X U : Type*} [Zero X]
    (f : ℕ → X → U → X) (x : ℕ → X) (u : ℕ → U) :
    shiftDynamicsOp f x u 0 = 0 := rfl

/-- Step evaluation `shiftDynamicsOp f x u (k + 1) = f k (x k) (u k)`. -/
@[simp, grind =]
lemma shiftDynamicsOp_succ {X U : Type*} [Zero X]
    (f : ℕ → X → U → X) (x : ℕ → X) (u : ℕ → U) (k : ℕ) :
    shiftDynamicsOp f x u (k + 1) = f k (x k) (u k) := rfl

/-- Every shift-dynamics operator `shiftDynamicsOp f` is a strictly causal plant. -/
theorem isStrictlyCausalPlant_shiftDynamicsOp {X U : Type*} [Zero X] (f : ℕ → X → U → X) :
    IsStrictlyCausalPlant (shiftDynamicsOp f) := by
  intro x₁ x₂ u₁ u₂ t hx hu
  cases t with
  | zero => simp
  | succ k =>
    simp only [shiftDynamicsOp_succ]
    rw [hx k (Nat.lt_succ_self k), hu k (Nat.lt_succ_self k)]

/-- `plantTrajectory (shiftDynamicsOp f) u w` coincides with `Dynamics.stateRollout` under
process noise `w`. -/
theorem plantTrajectory_shiftDynamicsOp_eq_stateRollout {X U : Type*} [AddZeroClass X]
    (f : ℕ → X → U → X) (u : ℕ → U) (w : ℕ → X) :
    plantTrajectory (shiftDynamicsOp f) u w =
      Dynamics.stateRollout (fun k xk uk ↦ f k xk uk + w (k + 1)) (w 0) u := by
  refine ((eq_plantTrajectory_iff (isStrictlyCausalPlant_shiftDynamicsOp f) u w _).mp
    fun t ↦ ?_).symm
  cases t with
  | zero => simp [Dynamics.stateRollout_zero]
  | succ k => simp [Dynamics.stateRollout_succ]

/-- Non-vacuity witness: the damped scalar plant `x_{t+1} = (1 / 2) x_t + u_t + w_{t+1}` and
causal proportional controller `u_t = -(1 / 4) x_t` satisfy all hypotheses of `theorem_1_forward`,
`theorem_1_converse`, and `theorem_1_iff` with `p = 1`. -/
theorem exists_theorem_1_witness :
    let F : (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) := shiftDynamicsOp fun _ x u ↦ (1 / 2 : ℝ) * x + u
    let π : (ℕ → ℝ) → (ℕ → ℝ) := fun x t ↦ -(1 / 4 : ℝ) * x t
    IsStrictlyCausalPlant F ∧
      IsLpStable 1
        (fun uw : ℕ → ℝ × ℝ ↦ plantTrajectory F (Prod.fst ∘ uw) (Prod.snd ∘ uw)) ∧
      IsCausal π ∧
      IsLpStable 1
        (fun w t ↦ (closedLoopState F π w t, π (closedLoopState F π w) t)) := by
  intro F π
  have hF : IsStrictlyCausalPlant F := isStrictlyCausalPlant_shiftDynamicsOp _
  have hπ : IsCausal π := fun x y t hxy ↦ by simp only [π, hxy t le_rfl]
  have hmem_recur : ∀ (a : ℝ), 0 ≤ a → a < 1 → ∀ (x d : ℕ → ℝ),
      |x 0| ≤ |d 0| → (∀ t, |x (t + 1)| ≤ a * |x t| + |d (t + 1)|) →
      Memℓp d (ENNReal.ofReal 1) → Memℓp x (ENNReal.ofReal 1) := by
    intro a ha0 ha1 x d hx0 hstep hd
    have hd_sum : Summable (fun t : ℕ ↦ |d t|) := by
      simpa using (memℓp_iff_summable_rpow zero_lt_one d).mp hd
    refine memℓp_gen' (p := ENNReal.ofReal 1) (C := (∑' t : ℕ, |d t|) / (1 - a)) fun s ↦ ?_
    have hsum_range : ∀ N : ℕ, ∑ t ∈ Finset.range (N + 1), |x t| ≤
        (∑' t : ℕ, |d t|) / (1 - a) := by
      intro N
      have hlin : ∑ t ∈ Finset.range (N + 1), |x t| ≤
          |d 0| + (a * ∑ t ∈ Finset.range N, |x t| + ∑ t ∈ Finset.range N, |d (t + 1)|) := by
        induction N with
        | zero =>
          simp only [zero_add, Finset.sum_range_one, Finset.range_zero, Finset.sum_empty,
            mul_zero, add_zero]
          exact hx0
        | succ k ih =>
          rw [Finset.sum_range_succ (fun t ↦ |x t|) (k + 1)]
          have hk := hstep k
          have hxk : ∑ t ∈ Finset.range (k + 1), |x t| =
              ∑ t ∈ Finset.range k, |x t| + |x k| := Finset.sum_range_succ _ k
          have hdk : ∑ t ∈ Finset.range (k + 1), |d (t + 1)| =
              ∑ t ∈ Finset.range k, |d (t + 1)| + |d (k + 1)| := Finset.sum_range_succ _ k
          rw [hxk, hdk, mul_add]
          linarith
      have hleN : ∑ t ∈ Finset.range N, |x t| ≤ ∑ t ∈ Finset.range (N + 1), |x t| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
          fun _ _ _ ↦ abs_nonneg _
      have hd_le : |d 0| + ∑ t ∈ Finset.range N, |d (t + 1)| ≤ ∑' t : ℕ, |d t| := by
        have hsplit : ∑ t ∈ Finset.range (N + 1), |d t| =
            |d 0| + ∑ t ∈ Finset.range N, |d (t + 1)| := by
          rw [Finset.sum_range_succ']
          ring
        rw [← hsplit]
        exact hd_sum.sum_le_tsum (Finset.range (N + 1)) fun _ _ ↦ abs_nonneg _
      have haS : a * ∑ t ∈ Finset.range N, |x t| ≤ a * ∑ t ∈ Finset.range (N + 1), |x t| :=
        mul_le_mul_of_nonneg_left hleN ha0
      have h1a : 0 < 1 - a := sub_pos.mpr ha1
      rw [le_div_iff₀ h1a]
      nlinarith
    have hsub : s ⊆ Finset.range (s.sup id + 1) := fun t ht ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) ht))
    simpa [ENNReal.toReal_one, Real.rpow_one] using
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
        (hsum_range (s.sup id))
  have hPlant : IsLpStable 1
      (fun uw : ℕ → ℝ × ℝ ↦ plantTrajectory F (Prod.fst ∘ uw) (Prod.snd ∘ uw)) := by
    refine ⟨isCausal_plantTrajectory hF, fun uw huw ↦ ?_⟩
    let x := plantTrajectory F (Prod.fst ∘ uw) (Prod.snd ∘ uw)
    let d : ℕ → ℝ := fun t ↦ match t with
      | 0 => (uw 0).2
      | k + 1 => (uw k).1 + (uw (k + 1)).2
    have hd : Memℓp d (ENNReal.ofReal 1) := by
      rw [memℓp_iff_summable_rpow (E := ℝ) zero_lt_one]
      have hu1 : Summable (fun t : ℕ ↦ ‖(uw t).1‖) := by
        simpa using (memℓp_iff_summable_rpow zero_lt_one _).mp
          (huw.mono' fun t ↦ (le_max_left _ _).trans_eq (Prod.norm_mk _ _).symm)
      have hu2 : Summable (fun t : ℕ ↦ ‖(uw t).2‖) := by
        simpa using (memℓp_iff_summable_rpow zero_lt_one _).mp
          (huw.mono' fun t ↦ (le_max_right _ _).trans_eq (Prod.norm_mk _ _).symm)
      have hshift : Summable (fun k : ℕ ↦ ‖(uw k).1‖ + ‖(uw (k + 1)).2‖) :=
        hu1.add ((summable_nat_add_iff 1).mpr hu2)
      rw [← summable_nat_add_iff 1]
      refine hshift.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
      simpa [d] using norm_add_le (uw k).1 (uw (k + 1)).2
    refine hmem_recur (1 / 2 : ℝ) (by norm_num) (by norm_num) x d ?_ (fun t ↦ ?_) hd
    · dsimp only [x]
      rw [plantTrajectory_eq hF]
      simp [F, d]
    · dsimp only [x]
      rw [plantTrajectory_eq hF]
      simp only [F, shiftDynamicsOp_succ, Function.comp_apply]
      have h1 : |(1 / 2 : ℝ) * plantTrajectory F (Prod.fst ∘ uw) (Prod.snd ∘ uw) t +
          ((uw t).1 + (uw (t + 1)).2)| ≤
          (1 / 2 : ℝ) * |plantTrajectory F (Prod.fst ∘ uw) (Prod.snd ∘ uw) t| +
            |(uw t).1 + (uw (t + 1)).2| := by
        calc
          |(1 / 2 : ℝ) * plantTrajectory F (Prod.fst ∘ uw) (Prod.snd ∘ uw) t +
              ((uw t).1 + (uw (t + 1)).2)|
            ≤ |(1 / 2 : ℝ) * plantTrajectory F (Prod.fst ∘ uw) (Prod.snd ∘ uw) t| +
              |(uw t).1 + (uw (t + 1)).2| := abs_add_le _ _
          _ = (1 / 2 : ℝ) * |plantTrajectory F (Prod.fst ∘ uw) (Prod.snd ∘ uw) t| +
              |(uw t).1 + (uw (t + 1)).2| := by
            rw [abs_mul, abs_of_nonneg (by norm_num)]
      simpa [F, d, add_assoc] using h1
  refine ⟨hF, hPlant, hπ, ⟨fun w₁ w₂ t hw ↦ ?_, fun w hw ↦ ?_⟩⟩
  · have hcs := isCausal_closedLoopState hF hπ w₁ w₂ t hw
    exact Prod.ext hcs (hπ _ _ t fun s hs ↦ isCausal_closedLoopState hF hπ w₁ w₂ s
      fun r hr ↦ hw r (hr.trans hs))
  · let x := closedLoopState F π w
    have hx : Memℓp x (ENNReal.ofReal 1) := by
      refine hmem_recur (1 / 4 : ℝ) (by norm_num) (by norm_num) x w ?_ (fun t ↦ ?_) hw
      · dsimp only [x]
        rw [closedLoopState_eq hF hπ]
        simp [F]
      · dsimp only [x]
        rw [closedLoopState_eq hF hπ]
        simp only [F, π, shiftDynamicsOp_succ]
        have hcomb : (1 / 2 : ℝ) * closedLoopState F π w t +
            -(1 / 4 : ℝ) * closedLoopState F π w t + w (t + 1) =
            (1 / 4 : ℝ) * closedLoopState F π w t + w (t + 1) := by ring
        rw [hcomb]
        calc
          |(1 / 4 : ℝ) * closedLoopState F π w t + w (t + 1)|
            ≤ |(1 / 4 : ℝ) * closedLoopState F π w t| + |w (t + 1)| := abs_add_le _ _
          _ = (1 / 4 : ℝ) * |closedLoopState F π w t| + |w (t + 1)| := by
            rw [abs_mul, abs_of_nonneg (by norm_num)]
    have hu : Memℓp (π x) (ENNReal.ofReal 1) := by
      convert hx.const_smul (-(1 / 4 : ℝ)) using 1
    exact memℓp_prod hx hu

end Theorem1

end Papers.arxiv_2512_18540
