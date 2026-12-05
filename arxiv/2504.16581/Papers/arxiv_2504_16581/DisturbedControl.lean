module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijeth Hebbar, Cédric Langbort,
   "Revisiting Regret Benchmarks in Online Non-Stochastic Control", arXiv:2504.16581,
   https://arxiv.org/abs/2504.16581. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16581.System

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disturbed Online Linear Control, DAC Benchmarks, and Input-Dependent Costs

Formalization of disturbed online non-stochastic control, disturbance-action controller (DAC)
benchmarks, and input-dependent steady-state regret from Hebbar and Langbort (`arXiv:2504.16581`):
nominal problem and gradient equivalence (`prop1_problem_equivalence`,
`nominal_gradient_along_traj`), Algorithm 1 on disturbed LTI systems (`olcDisturbedState`,
`olcDisturbedTarget`, `olcDisturbedInput`, `IsOlcDisturbedRun`, `thm2_disturbed_regret_bound`),
DAC and fixed-input benchmarks (`dacInput`, `dacTraj`, `dacPolicySet`, `dacBenchmark`,
`fixedInputBenchmark`, `fixedInputBenchmark_sub_steadyState_nominal_le`), and input-dependent
costs (`augmentedSteadyStateSet`, `inputDependentRegret`, `disturbed_control_nonvacuity_witness`).

## Main declarations

- `Papers.arxiv_2504_16581.prop1_problem_equivalence_general`,
  `Papers.arxiv_2504_16581.prop1_problem_equivalence`,
  `Papers.arxiv_2504_16581.nominal_gradient_along_traj`,
  `Papers.arxiv_2504_16581.nominal_gradient_disturbedTraj`.
- `Papers.arxiv_2504_16581.olcDisturbedState`, `Papers.arxiv_2504_16581.olcDisturbedTarget`,
  `Papers.arxiv_2504_16581.olcDisturbedInput`, `Papers.arxiv_2504_16581.IsOlcDisturbedRun`,
  `Papers.arxiv_2504_16581.thm2_disturbed_regret_bound_of_run_stronger`,
  `Papers.arxiv_2504_16581.thm2_disturbed_regret_bound_of_run`,
  `Papers.arxiv_2504_16581.thm2_disturbed_regret_bound_stronger`,
  `Papers.arxiv_2504_16581.thm2_disturbed_regret_bound`.
- `Papers.arxiv_2504_16581.dacInput`, `Papers.arxiv_2504_16581.dacTraj`,
  `Papers.arxiv_2504_16581.dacPolicySet`, `Papers.arxiv_2504_16581.dacBenchmark`,
  `Papers.arxiv_2504_16581.fixedInputBenchmark`,
  `Papers.arxiv_2504_16581.fixedInputBenchmark_sub_steadyState_nominal_le`,
  `Papers.arxiv_2504_16581.steadyState_nominal_sub_fixedInputBenchmark_le`.
- `Papers.arxiv_2504_16581.augmentedSteadyStateSet`,
  `Papers.arxiv_2504_16581.inputDependentRegret`,
  `Papers.arxiv_2504_16581.disturbed_control_nonvacuity_witness`.

## Source correspondence

Corresponds to `root.tex`: `\label{prop:equiv_prob}`, `\label{eq:regret_xu}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2504_16581

/-! ### Nominal Problem Equivalence and Gradient Identity -/

section ProblemEquivalence

variable {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)

private lemma gradient_nominalCost_eq (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (xd : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    gradient (nominalCost f xd t) x = gradient (f t) (x + xd t) := by
  by_cases hf : DifferentiableAt ℝ (f t) (x + xd t)
  · exact gradient_nominalCost xd hf
  · have hnot : ¬ DifferentiableAt ℝ (nominalCost f xd t) x := by
      intro hnom
      have hnom' : DifferentiableAt ℝ (nominalCost f xd t) ((x + xd t) - xd t) := by
        simpa [sub_add_cancel] using hnom
      have hcomp := hnom'.comp (x + xd t) (differentiableAt_id.sub_const (xd t))
      have heq : (nominalCost f xd t ∘ fun y ↦ id y - xd t) = f t := by
        ext y; simp [nominalCost_apply]
      rw [heq] at hcomp; exact hf hcomp
    simp only [gradient, fderiv_zero_of_not_differentiableAt hnot,
      fderiv_zero_of_not_differentiableAt hf, map_zero]

/-- General problem equivalence for disturbed LTI control: if `x t = xBar t + disturbanceTraj A w t`
for all `t`, then `constantInputRegret A B U x₁ w f x T` equals the nominal constant-input regret
of `xBar` under shifted costs `nominalCost f (disturbanceTraj A w)` and zero disturbances. -/
theorem prop1_problem_equivalence_general (U : Set (EuclideanSpace ℝ (Fin M)))
    (x₁ : EuclideanSpace ℝ (Fin N)) (w : ℕ → EuclideanSpace ℝ (Fin N))
    (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) {x xBar : ℕ → EuclideanSpace ℝ (Fin N)}
    (hx : ∀ t, x t = xBar t + disturbanceTraj A w t) (T : ℕ) :
    constantInputRegret A B U x₁ w f x T =
      constantInputRegret A B U x₁ 0 (nominalCost f (disturbanceTraj A w)) xBar T := by
  rw [constantInputRegret_def, constantInputRegret_def]
  have htraj : ∑ t ∈ Finset.range T, f t (x t) =
      ∑ t ∈ Finset.range T, nominalCost f (disturbanceTraj A w) t (xBar t) :=
    Finset.sum_congr rfl fun t _ ↦ by rw [nominalCost_apply, hx t]
  have hcomp : (fun u ↦ ∑ t ∈ Finset.range T, f t (disturbedTraj A B x₁ (fun _ ↦ u) w t)) =
      (fun u ↦ ∑ t ∈ Finset.range T, nominalCost f (disturbanceTraj A w) t
        (disturbedTraj A B x₁ (fun _ ↦ u) 0 t)) := by
    ext u; exact Finset.sum_congr rfl fun t _ ↦ by
      rw [← undisturbedTraj_def, nominalCost_undisturbedTraj]
  rw [htraj, hcomp]

/-- Problem equivalence for disturbed LTI control: the constant-input regret of
`disturbedTraj A B x₁ u w` equals that of `undisturbedTraj A B x₁ u` under `nominalCost`. -/
theorem prop1_problem_equivalence (U : Set (EuclideanSpace ℝ (Fin M)))
    (x₁ : EuclideanSpace ℝ (Fin N)) (u : ℕ → EuclideanSpace ℝ (Fin M))
    (w : ℕ → EuclideanSpace ℝ (Fin N)) (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (T : ℕ) :
    constantInputRegret A B U x₁ w f (disturbedTraj A B x₁ u w) T =
      constantInputRegret A B U x₁ 0 (nominalCost f (disturbanceTraj A w))
        (undisturbedTraj A B x₁ u) T :=
  prop1_problem_equivalence_general A B U x₁ w f (superposition_eq A B x₁ u w) T

/-- Nominal gradient equivalence along trajectories when
`x t = undisturbedTraj A B x₁ u t + disturbanceTraj A w t`. -/
theorem nominal_gradient_along_traj (x₁ : EuclideanSpace ℝ (Fin N))
    (u : ℕ → EuclideanSpace ℝ (Fin M)) (w : ℕ → EuclideanSpace ℝ (Fin N))
    (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) {x : ℕ → EuclideanSpace ℝ (Fin N)} {t : ℕ}
    (hx : x t = undisturbedTraj A B x₁ u t + disturbanceTraj A w t) :
    gradient (nominalCost f (disturbanceTraj A w) t) (undisturbedTraj A B x₁ u t) =
      gradient (f t) (x t) := by rw [hx, gradient_nominalCost_eq]

/-- Nominal gradient equivalence specialized to `disturbedTraj A B x₁ u w`. -/
theorem nominal_gradient_disturbedTraj (x₁ : EuclideanSpace ℝ (Fin N))
    (u : ℕ → EuclideanSpace ℝ (Fin M)) (w : ℕ → EuclideanSpace ℝ (Fin N))
    (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (t : ℕ) :
    gradient (nominalCost f (disturbanceTraj A w) t) (undisturbedTraj A B x₁ u t) =
      gradient (f t) (disturbedTraj A B x₁ u w t) :=
  nominal_gradient_along_traj A B x₁ u w f (superposition_eq A B x₁ u w t)

end ProblemEquivalence

/-! ### Algorithm 1 on Disturbed Systems and Regret Bounds -/

section DisturbedAlgorithmAndRegret

section OlcRollout

variable {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
  (U : Set (EuclideanSpace ℝ (Fin M))) (x₁ : EuclideanSpace ℝ (Fin N))
  (w : ℕ → EuclideanSpace ℝ (Fin N)) (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (η : ℝ)
  (z₀ : EuclideanSpace ℝ (Fin N))

/-- Canonical state trajectory generated by Algorithm 1 on the disturbed LTI system `(A, B)`. -/
noncomputable def olcDisturbedState (t : ℕ) : EuclideanSpace ℝ (Fin N) :=
  (Nat.rec (motive := fun _ ↦ EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) (x₁, z₀)
    (fun s p ↦ (mulEuclidean A p.1 + mulEuclidean B (steadyStateInput A B U p.2) + w s,
      Optimization.metricProj (steadyStateSet A B U) (p.2 - η • gradient (f s) p.1))) t).1

/-- Canonical target-state trajectory generated by Algorithm 1 on the disturbed LTI system. -/
noncomputable def olcDisturbedTarget (t : ℕ) : EuclideanSpace ℝ (Fin N) :=
  (Nat.rec (motive := fun _ ↦ EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) (x₁, z₀)
    (fun s p ↦ (mulEuclidean A p.1 + mulEuclidean B (steadyStateInput A B U p.2) + w s,
      Optimization.metricProj (steadyStateSet A B U) (p.2 - η • gradient (f s) p.1))) t).2

/-- Canonical control input sequence `u t = steadyStateInput A B U (z t)` of Algorithm 1. -/
noncomputable def olcDisturbedInput (t : ℕ) : EuclideanSpace ℝ (Fin M) :=
  steadyStateInput A B U (olcDisturbedTarget A B U x₁ w f η z₀ t)

/-- Definitional unfolding of `olcDisturbedInput`. -/
theorem olcDisturbedInput_def :
    olcDisturbedInput A B U x₁ w f η z₀ =
      fun t ↦ steadyStateInput A B U (olcDisturbedTarget A B U x₁ w f η z₀ t) := rfl

/-- Pointwise evaluation of `olcDisturbedInput`. -/
@[simp, grind =]
theorem olcDisturbedInput_apply (t : ℕ) :
    olcDisturbedInput A B U x₁ w f η z₀ t =
      steadyStateInput A B U (olcDisturbedTarget A B U x₁ w f η z₀ t) := rfl

/-- Initial state `olcDisturbedState A B U x₁ w f η z₀ 0 = x₁`. -/
@[simp, grind =]
theorem olcDisturbedState_zero : olcDisturbedState A B U x₁ w f η z₀ 0 = x₁ := rfl

/-- One-step state transition equation for `olcDisturbedState`. -/
@[simp, grind =]
theorem olcDisturbedState_succ (t : ℕ) :
    olcDisturbedState A B U x₁ w f η z₀ (t + 1) =
      mulEuclidean A (olcDisturbedState A B U x₁ w f η z₀ t) +
        mulEuclidean B (olcDisturbedInput A B U x₁ w f η z₀ t) + w t := rfl

/-- Structural recursion characterization of `olcDisturbedState`. -/
theorem olcDisturbedState_def : olcDisturbedState A B U x₁ w f η z₀ = fun t ↦ match t with
    | 0 => x₁ | s + 1 => mulEuclidean A (olcDisturbedState A B U x₁ w f η z₀ s) +
        mulEuclidean B (olcDisturbedInput A B U x₁ w f η z₀ s) + w s := by
  funext t; cases t <;> rfl

/-- Initial target state `olcDisturbedTarget A B U x₁ w f η z₀ 0 = z₀`. -/
@[simp, grind =]
theorem olcDisturbedTarget_zero : olcDisturbedTarget A B U x₁ w f η z₀ 0 = z₀ := rfl

/-- One-step projected gradient update for `olcDisturbedTarget`. -/
@[simp, grind =]
theorem olcDisturbedTarget_succ (t : ℕ) :
    olcDisturbedTarget A B U x₁ w f η z₀ (t + 1) = Optimization.metricProj (steadyStateSet A B U)
      (olcDisturbedTarget A B U x₁ w f η z₀ t -
        η • gradient (f t) (olcDisturbedState A B U x₁ w f η z₀ t)) := rfl

/-- Structural recursion characterization of `olcDisturbedTarget`. -/
theorem olcDisturbedTarget_def : olcDisturbedTarget A B U x₁ w f η z₀ = fun t ↦ match t with
    | 0 => z₀ | s + 1 => Optimization.metricProj (steadyStateSet A B U)
        (olcDisturbedTarget A B U x₁ w f η z₀ s -
          η • gradient (f s) (olcDisturbedState A B U x₁ w f η z₀ s)) := by
  funext t; cases t <;> rfl

/-- Identification of `olcDisturbedState` with `disturbedTraj` driven by `olcDisturbedInput`. -/
theorem olcDisturbedState_eq_disturbedTraj (t : ℕ) :
    olcDisturbedState A B U x₁ w f η z₀ t =
      disturbedTraj A B x₁ (olcDisturbedInput A B U x₁ w f η z₀) w t := by
  induction t with | zero => rfl | succ s ih => rw [olcDisturbedState_succ, disturbedTraj_succ, ih]

end OlcRollout

section OlcFeasible

variable {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (B : Matrix (Fin N) (Fin M) ℝ)
  {U : Set (EuclideanSpace ℝ (Fin M))} (hA : IsUnit (1 - A)) (hU_closed : IsClosed U)
  (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U) (x₁ : EuclideanSpace ℝ (Fin N))
  (w : ℕ → EuclideanSpace ℝ (Fin N)) (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (η : ℝ)
  {z₀ : EuclideanSpace ℝ (Fin N)} (hz₀ : z₀ ∈ steadyStateSet A B U)

include hA hU_closed hU_conv hU_bdd hz₀

/-- Feasibility of `olcDisturbedTarget` in `steadyStateSet A B U`. -/
theorem olcDisturbedTarget_mem (t : ℕ) :
    olcDisturbedTarget A B U x₁ w f η z₀ t ∈ steadyStateSet A B U := by
  have hclosed := steadyStateSet_isClosed B hA hU_closed hU_bdd
  have hconv := steadyStateSet_convex A B hU_conv
  induction t with
  | zero => exact hz₀
  | succ s _ =>
      rw [olcDisturbedTarget_succ]; exact Optimization.metricProj_mem ⟨z₀, hz₀⟩ hclosed hconv _

/-- Input feasibility `olcDisturbedInput ... t ∈ U`. -/
theorem olcDisturbedInput_mem (t : ℕ) : olcDisturbedInput A B U x₁ w f η z₀ t ∈ U :=
  steadyStateInput_mem (olcDisturbedTarget_mem B hA hU_closed hU_conv hU_bdd x₁ w f η hz₀ t)

/-- Equilibrium identity `B u_t = (I - A) z_t` along the canonical disturbed rollout. -/
theorem mulEuclidean_olcDisturbedInput (t : ℕ) :
    mulEuclidean B (olcDisturbedInput A B U x₁ w f η z₀ t) =
      mulEuclidean (1 - A) (olcDisturbedTarget A B U x₁ w f η z₀ t) :=
  mulEuclidean_steadyStateInput
    (olcDisturbedTarget_mem B hA hU_closed hU_conv hU_bdd x₁ w f η hz₀ t)

end OlcFeasible

/-- Predicate characterizing any valid execution `(u, x, z)` of Algorithm 1 on the disturbed
LTI system `(A, B)` with disturbance sequence `w`. -/
def IsOlcDisturbedRun {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin M))) (x₁ : EuclideanSpace ℝ (Fin N))
    (w : ℕ → EuclideanSpace ℝ (Fin N)) (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (η : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin N)) (u : ℕ → EuclideanSpace ℝ (Fin M))
    (x z : ℕ → EuclideanSpace ℝ (Fin N)) : Prop :=
  x 0 = x₁ ∧ z 0 = z₀ ∧
    (∀ t, u t ∈ U ∧ mulEuclidean B (u t) = mulEuclidean (1 - A) (z t)) ∧
    (∀ t, x (t + 1) = mulEuclidean A (x t) + mulEuclidean B (u t) + w t) ∧
    (∀ t, z (t + 1) = Optimization.metricProj (steadyStateSet A B U)
      (z t - η • gradient (nominalCost f (disturbanceTraj A w) t)
        (undisturbedTraj A B x₁ u t)))

/-- Any state sequence `x` in `IsOlcDisturbedRun` coincides with `disturbedTraj A B x₁ u w`. -/
theorem isOlcDisturbedRun_state_eq_disturbedTraj {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {x₁ : EuclideanSpace ℝ (Fin N)}
    {w : ℕ → EuclideanSpace ℝ (Fin N)} {u : ℕ → EuclideanSpace ℝ (Fin M)}
    {x : ℕ → EuclideanSpace ℝ (Fin N)} (hx0 : x 0 = x₁)
    (hxsucc : ∀ t, x (t + 1) = mulEuclidean A (x t) + mulEuclidean B (u t) + w t) (t : ℕ) :
    x t = disturbedTraj A B x₁ u w t := by
  induction t with | zero => exact hx0 | succ s ih => rw [hxsucc s, disturbedTraj_succ, ih]

/-- Equivalence between `IsOlcDisturbedRun` and direct state-feedback updates. -/
theorem isOlcDisturbedRun_iff_gradient_state {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (U : Set (EuclideanSpace ℝ (Fin M)))
    (x₁ : EuclideanSpace ℝ (Fin N)) (w : ℕ → EuclideanSpace ℝ (Fin N))
    (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (η : ℝ) (z₀ : EuclideanSpace ℝ (Fin N))
    (u : ℕ → EuclideanSpace ℝ (Fin M)) (x z : ℕ → EuclideanSpace ℝ (Fin N)) :
    IsOlcDisturbedRun A B U x₁ w f η z₀ u x z ↔ x 0 = x₁ ∧ z 0 = z₀ ∧
      (∀ t, u t ∈ U ∧ mulEuclidean B (u t) = mulEuclidean (1 - A) (z t)) ∧
      (∀ t, x (t + 1) = mulEuclidean A (x t) + mulEuclidean B (u t) + w t) ∧
      (∀ t, z (t + 1) = Optimization.metricProj (steadyStateSet A B U)
        (z t - η • gradient (f t) (x t))) := by
  refine ⟨?_, ?_⟩ <;> rintro ⟨hx0, hz0, huz, hxsucc, hzsucc⟩ <;>
    refine ⟨hx0, hz0, huz, hxsucc, fun t ↦ ?_⟩ <;>
    have hxt := (isOlcDisturbedRun_state_eq_disturbedTraj hx0 hxsucc t).trans
      (superposition_eq A B x₁ u w t)
  · rw [← nominal_gradient_along_traj A B x₁ u w f hxt]; exact hzsucc t
  · rw [nominal_gradient_along_traj A B x₁ u w f hxt]; exact hzsucc t

section OlcRunFeasible

variable {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (B : Matrix (Fin N) (Fin M) ℝ)
  {U : Set (EuclideanSpace ℝ (Fin M))} (hA : IsUnit (1 - A)) (hU_closed : IsClosed U)
  (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U)

include hA hU_closed hU_conv hU_bdd

/-- The canonical rollout `(olcDisturbedInput, olcDisturbedState, olcDisturbedTarget)` satisfies
`IsOlcDisturbedRun`. -/
theorem isOlcDisturbedRun_canonical (x₁ : EuclideanSpace ℝ (Fin N))
    (w : ℕ → EuclideanSpace ℝ (Fin N)) (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (η : ℝ)
    {z₀ : EuclideanSpace ℝ (Fin N)} (hz₀ : z₀ ∈ steadyStateSet A B U) :
    IsOlcDisturbedRun A B U x₁ w f η z₀ (olcDisturbedInput A B U x₁ w f η z₀)
      (olcDisturbedState A B U x₁ w f η z₀) (olcDisturbedTarget A B U x₁ w f η z₀) :=
  (isOlcDisturbedRun_iff_gradient_state _ _ _ _ _ _ _ _ _ _ _).mpr
    ⟨rfl, rfl, fun t ↦ ⟨olcDisturbedInput_mem B hA hU_closed hU_conv hU_bdd x₁ w f η hz₀ t,
      mulEuclidean_olcDisturbedInput B hA hU_closed hU_conv hU_bdd x₁ w f η hz₀ t⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Target-state feasibility for any valid execution `IsOlcDisturbedRun`. -/
theorem isOlcDisturbedRun_target_mem {x₁ : EuclideanSpace ℝ (Fin N)}
    {w : ℕ → EuclideanSpace ℝ (Fin N)} {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} {η : ℝ}
    {z₀ : EuclideanSpace ℝ (Fin N)} (hz₀ : z₀ ∈ steadyStateSet A B U)
    {u : ℕ → EuclideanSpace ℝ (Fin M)} {x z : ℕ → EuclideanSpace ℝ (Fin N)}
    (hrun : IsOlcDisturbedRun A B U x₁ w f η z₀ u x z) (t : ℕ) :
    z t ∈ steadyStateSet A B U := by
  rcases (isOlcDisturbedRun_iff_gradient_state A B U x₁ w f η z₀ u x z).mp hrun with
    ⟨_, hz0, _, _, hzsucc⟩
  induction t with
  | zero => exact hz0 ▸ hz₀
  | succ s _ =>
      rw [hzsucc s]
      exact Optimization.metricProj_mem ⟨z₀, hz₀⟩ (steadyStateSet_isClosed B hA hU_closed hU_bdd)
        (steadyStateSet_convex A B hU_conv) _

end OlcRunFeasible

/-- Identification of `z` in `IsOlcDisturbedRun` with `Optimization.ogdTraj`. -/
theorem isOlcDisturbedRun_target_eq_ogdTraj {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))}
    {x₁ : EuclideanSpace ℝ (Fin N)} {w : ℕ → EuclideanSpace ℝ (Fin N)}
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} {η : ℝ} {z₀ : EuclideanSpace ℝ (Fin N)}
    {u : ℕ → EuclideanSpace ℝ (Fin M)} {x z : ℕ → EuclideanSpace ℝ (Fin N)}
    (hrun : IsOlcDisturbedRun A B U x₁ w f η z₀ u x z) (t : ℕ) :
    z t = Optimization.ogdTraj (steadyStateSet A B U) η z₀
      (fun s ↦ gradient (f s) (x s)) t := by
  rcases (isOlcDisturbedRun_iff_gradient_state A B U x₁ w f η z₀ u x z).mp hrun with
    ⟨_, hz0, _, _, hzsucc⟩
  induction t with
  | zero => rw [hz0, Optimization.ogdTraj_zero]
  | succ s ih => rw [hzsucc s, Optimization.ogdTraj_succ, ih]

private lemma inv_one_sub_mul_fix {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (B : Matrix (Fin N) (Fin M) ℝ) (hdet : IsUnit (1 - A).det)
    (uStar : EuclideanSpace ℝ (Fin M)) :
    let xStar := mulEuclidean (1 - A)⁻¹ (mulEuclidean B uStar)
    xStar = mulEuclidean A xStar + mulEuclidean B uStar := by
  intro xStar
  have hone_sub : mulEuclidean (1 - A) xStar = mulEuclidean B uStar := by
    have hmul := congr_arg
      (fun g : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) ↦ g (mulEuclidean B uStar))
      (mulEuclidean_mul (1 - A) (1 - A)⁻¹)
    rw [Matrix.mul_nonsing_inv (1 - A) hdet, mulEuclidean_one, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply] at hmul
    exact hmul.symm
  rw [mulEuclidean_sub_matrix, sub_apply, mulEuclidean_one, ContinuousLinearMap.id_apply,
    sub_eq_iff_eq_add'] at hone_sub
  exact hone_sub

private lemma sum_one_sub_pow_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (T : ℕ) :
    ∑ t ∈ Finset.range T, (1 - γ) ^ t ≤ 1 / γ :=
  ((summable_geometric_of_lt_one (sub_nonneg.mpr hγ1) (sub_lt_self 1 hγ0)).sum_le_tsum
    (Finset.range T) fun t _ ↦ pow_nonneg (sub_nonneg.mpr hγ1) t).trans_eq
    (by rw [tsum_geometric_of_lt_one (sub_nonneg.mpr hγ1) (sub_lt_self 1 hγ0),
      sub_sub_cancel, one_div])

private lemma tracking_error_recurrence {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {x₁ z₀ : EuclideanSpace ℝ (Fin N)}
    {w : ℕ → EuclideanSpace ℝ (Fin N)} {u : ℕ → EuclideanSpace ℝ (Fin M)}
    {x z : ℕ → EuclideanSpace ℝ (Fin N)} (hx0 : x 0 = x₁) (hz0 : z 0 = z₀)
    (huz : ∀ t, mulEuclidean B (u t) = mulEuclidean (1 - A) (z t))
    (hxsucc : ∀ t, x (t + 1) = mulEuclidean A (x t) + mulEuclidean B (u t) + w t)
    {xStar : EuclideanSpace ℝ (Fin N)} {uStar : EuclideanSpace ℝ (Fin M)}
    (hfix : xStar = mulEuclidean A xStar + mulEuclidean B uStar) (t : ℕ) :
    (x t - disturbedTraj A B x₁ (fun _ ↦ uStar) w t) - (z t - xStar) =
      mulEuclidean (A ^ t) (xStar - z₀) +
        disturbedTraj A (0 : Matrix (Fin N) (Fin 0) ℝ) 0 0 (fun k ↦ z k - z (k + 1)) t := by
  let x_uStar : ℕ → EuclideanSpace ℝ (Fin N) := disturbedTraj A B x₁ (fun _ ↦ uStar) w
  let d : ℕ → EuclideanSpace ℝ (Fin N) := fun k ↦ z k - z (k + 1)
  change (x t - x_uStar t) - (z t - xStar) =
    mulEuclidean (A ^ t) (xStar - z₀) + disturbedTraj A 0 0 0 d t
  induction t with
  | zero =>
      simp only [x_uStar, disturbedTraj_zero, pow_zero, mulEuclidean_one,
        ContinuousLinearMap.id_apply, add_zero]; rw [hx0, hz0]; abel
  | succ s ih =>
      have hBu : mulEuclidean B (u s) = z s - mulEuclidean A (z s) := by
        rw [huz s, mulEuclidean_sub_matrix, sub_apply, mulEuclidean_one,
          ContinuousLinearMap.id_apply]
      have hstep_x : x (s + 1) - x_uStar (s + 1) =
          mulEuclidean A ((x s - x_uStar s) - (z s - xStar)) + (z s - xStar) := by
        dsimp only [x_uStar]
        rw [hxsucc s, disturbedTraj_succ, hBu, eq_sub_of_add_eq' hfix.symm]
        simp only [map_sub]; abel
      rw [hstep_x, ih, disturbedTraj_succ, map_add, mulEuclidean_pow_succ,
        ContinuousLinearMap.comp_apply, mulEuclidean_zero, zero_apply, add_zero]; dsimp [d]; abel

private lemma sum_tracking_error_inner_le {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {κ γ D L η : ℝ} (hA : Matrix.IsStrongStable A κ γ)
    (hD0 : 0 ≤ D) (hL : 0 ≤ L) (hη : 0 ≤ η) {x₁ z₀ : EuclideanSpace ℝ (Fin N)}
    {w : ℕ → EuclideanSpace ℝ (Fin N)} {u : ℕ → EuclideanSpace ℝ (Fin M)}
    {x z : ℕ → EuclideanSpace ℝ (Fin N)} (hx0 : x 0 = x₁) (hz0 : z 0 = z₀)
    (huz : ∀ t, mulEuclidean B (u t) = mulEuclidean (1 - A) (z t))
    (hxsucc : ∀ t, x (t + 1) = mulEuclidean A (x t) + mulEuclidean B (u t) + w t)
    {xStar : EuclideanSpace ℝ (Fin N)} {uStar : EuclideanSpace ℝ (Fin M)}
    (hfix : xStar = mulEuclidean A xStar + mulEuclidean B uStar)
    (hinit : ‖xStar - z₀‖ ≤ 2 * D) (hstep : ∀ k, ‖z (k + 1) - z k‖ ≤ η * (L * D))
    (δ : ℕ → EuclideanSpace ℝ (Fin N)) (hδ : ∀ t, ‖δ t‖ ≤ L * D) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        ⟪δ t, (x t - disturbedTraj A B x₁ (fun _ ↦ uStar) w t) - (z t - xStar)⟫_ℝ ≤
      2 * κ * L * D ^ 2 / γ + (T : ℝ) * η * κ * L ^ 2 * D ^ 2 / γ := by
  let e : ℕ → EuclideanSpace ℝ (Fin N) :=
    fun t ↦ (x t - disturbedTraj A B x₁ (fun _ ↦ uStar) w t) - (z t - xStar)
  have hLD : 0 ≤ L * D := mul_nonneg hL hD0
  have hRw : 0 ≤ η * (L * D) := mul_nonneg hη hLD
  have hnorm_e : ∀ t : ℕ, ‖e t‖ ≤ 2 * D * κ * (1 - γ) ^ t + η * κ * L * D / γ := fun t ↦ by
    dsimp [e]; rw [tracking_error_recurrence hx0 hz0 huz hxsucc hfix t]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((norm_mulEuclidean_le (A ^ t) (xStar - z₀)).trans
        (mul_le_mul_of_nonneg_right (hA.l2_opNorm_pow_le t) (norm_nonneg _))).trans
        ((mul_le_mul_of_nonneg_left hinit
          (mul_nonneg hA.pos_kappa.le (pow_nonneg (sub_nonneg.mpr hA.gamma_le_one) t))).trans_eq
          (by ring))
    · exact (norm_disturbedTraj_le_of_norm_le (0 : Matrix (Fin N) (Fin 0) ℝ)
        (0 : EuclideanSpace ℝ (Fin N)) (u := (0 : ℕ → EuclideanSpace ℝ (Fin 0)))
        (w := fun k ↦ z k - z (k + 1)) hA le_rfl hRw t (fun _ _ ↦ by simp)
        (fun k _ ↦ by simpa [norm_sub_rev] using hstep k)).trans_eq
        (by simp only [norm_zero, mul_zero, zero_add]; ring)
  have hcoeff : 0 ≤ 2 * κ * L * D ^ 2 := by have hκ := hA.pos_kappa.le; positivity
  have hgeom := mul_le_mul_of_nonneg_left (sum_one_sub_pow_le hA.pos_gamma hA.gamma_le_one T) hcoeff
  have hterm : ∀ t ∈ Finset.range T,
      ⟪δ t, e t⟫_ℝ ≤ (2 * κ * L * D ^ 2) * (1 - γ) ^ t + η * κ * L ^ 2 * D ^ 2 / γ := fun t _ ↦
    (real_inner_le_norm _ _).trans
      ((mul_le_mul (hδ t) (hnorm_e t) (norm_nonneg _) hLD).trans_eq (by ring))
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact (add_le_add hgeom le_rfl).trans_eq (by ring)

private lemma regret_step_size_algebra {κ γ D L η : ℝ} {T : ℕ}
    (hκ_one : 1 ≤ κ) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) (hL_pos : 0 < L) (hT_pos : 0 < T)
    (hη : η = 2 * γ / (L * Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)))) :
    (2 * D) ^ 2 / (2 * η) + (η / 2) * (T : ℝ) * (L * D) ^ 2 +
        (2 * κ * L * D ^ 2 / γ + (T : ℝ) * η * κ * L ^ 2 * D ^ 2 / γ) ≤
      (2 * L * D ^ 2 / γ) * (Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)) + κ) := by
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ_one
  let S : ℝ := Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2))
  have hT_real : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hη_pos : 0 < η := by rw [hη]; positivity
  have hκ_ratio : κ / γ ≤ 2 * κ ^ 2 / γ ^ 2 := by
    rw [div_le_div_iff₀ hγ_pos (sq_pos_of_pos hγ_pos)]
    have h1 := mul_le_mul_of_nonneg_left (show γ ^ 2 ≤ 1 * γ by nlinarith) hκ_pos.le
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ_one hγ_pos.le) hκ_pos.le
    nlinarith [sq_nonneg κ]
  have hγ_inv : 1 ≤ 1 / γ ^ 2 := (one_le_div (sq_pos_of_pos hγ_pos)).mpr (by nlinarith)
  have hle := mul_le_mul_of_nonneg_left
    (add_le_add hγ_inv (mul_le_mul_of_nonneg_left hκ_ratio two_pos.le))
    (show 0 ≤ (η / 2) * (T : ℝ) * L ^ 2 * D ^ 2 by positivity)
  have hS_sq : S ^ 2 = (T : ℝ) * (1 + 4 * κ ^ 2) := Real.sq_sqrt (by positivity)
  have halg : (2 * D) ^ 2 / (2 * η) + (η / 2) * S ^ 2 * L ^ 2 * D ^ 2 / γ ^ 2 +
      2 * κ * L * D ^ 2 / γ = (2 * L * D ^ 2 / γ) * (S + κ) := by
    rw [hη]; field_simp; ring
  rw [hS_sq] at halg
  linarith [show (η / 2) * (T : ℝ) * (L * D) ^ 2 + (T : ℝ) * η * κ * L ^ 2 * D ^ 2 / γ =
    (η / 2) * (T : ℝ) * L ^ 2 * D ^ 2 * (1 + 2 * (κ / γ)) from by ring,
    show (η / 2) * (T : ℝ) * L ^ 2 * D ^ 2 * (1 / γ ^ 2 + 2 * (2 * κ ^ 2 / γ ^ 2)) =
    (η / 2) * ((T : ℝ) * (1 + 4 * κ ^ 2)) * L ^ 2 * D ^ 2 / γ ^ 2 from by ring]

section RegretBounds

variable {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (B : Matrix (Fin N) (Fin M) ℝ)
  {U : Set (EuclideanSpace ℝ (Fin M))} {W : Set (EuclideanSpace ℝ (Fin N))} {κ γ D L : ℝ}
  (hA : Matrix.IsStrongStable A κ γ) (hU_ne : U.Nonempty) (hU_closed : IsClosed U)
  (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U) (hW_ne : W.Nonempty)
  (x₁ : EuclideanSpace ℝ (Fin N)) {z₀ : EuclideanSpace ℝ (Fin N)}
  (hz₀ : z₀ ∈ steadyStateSet A B U)
  (hD : ∀ (u' : ℕ → EuclideanSpace ℝ (Fin M)) (w' : ℕ → EuclideanSpace ℝ (Fin N)),
    (∀ t, u' t ∈ U) → (∀ t, w' t ∈ W) → ∀ t, ‖disturbedTraj A B x₁ u' w' t‖ ≤ D)
  {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t))
  (hf_diff : ∀ t, Differentiable ℝ (f t)) (hL : 0 ≤ L)
  (hf_grad : ∀ t y, ‖y‖ ≤ D → ‖gradient (f t) y‖ ≤ L * D)
  {w : ℕ → EuclideanSpace ℝ (Fin N)} (hw : ∀ t, w t ∈ W) (T : ℕ)

include hA hU_ne hU_closed hU_conv hU_bdd hW_ne hz₀ hD hf_conv hf_diff hL hf_grad hw T

/-- Sharpened constant-input regret bound for any valid execution `IsOlcDisturbedRun` of
Algorithm 1 on a disturbed LTI system: achieves `(2 * L * D ^ 2 / γ) * (√(T * (1 + 4 * κ ^ 2)) + κ)`
even when `0 ∉ W`. -/
theorem thm2_disturbed_regret_bound_of_run_stronger {η : ℝ}
    (hη : η = 2 * γ / (L * Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2))))
    {u : ℕ → EuclideanSpace ℝ (Fin M)} {x z : ℕ → EuclideanSpace ℝ (Fin N)}
    (hrun : IsOlcDisturbedRun A B U x₁ w f η z₀ u x z) :
    constantInputRegret A B U x₁ w f x T ≤
      (2 * L * D ^ 2 / γ) * (Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)) + κ) := by
  refine constantInputRegret_le_of_forall x₁ w hU_ne hU_closed hU_bdd
    (fun t ↦ (hf_diff t).continuous) x T fun uStar huStar ↦ ?_
  have hκ_pos := hA.pos_kappa; have hγ_pos := hA.pos_gamma
  have hrhs_nn : 0 ≤ (2 * L * D ^ 2 / γ) * (Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)) + κ) := by
    positivity
  rcases isEmpty_or_nonempty (Fin N) with hEmpty | hNonempty
  · have hx_eq : ∀ t, x t = disturbedTraj A B x₁ (fun _ ↦ uStar) w t := fun t ↦ by
      ext i; exact hEmpty.elim i
    simp_rw [hx_eq, sub_self]; exact hrhs_nn
  have ⟨w₀, hw₀⟩ := hW_ne
  have hD0 : 0 ≤ D :=
    (norm_nonneg x₁).trans (hD (fun _ ↦ uStar) (fun _ ↦ w₀) (fun _ ↦ huStar) (fun _ ↦ hw₀) 0)
  rcases (isOlcDisturbedRun_iff_gradient_state A B U x₁ w f η z₀ u x z).mp hrun with
    ⟨hx0, hz0, huz, hxsucc, _⟩
  let δ : ℕ → EuclideanSpace ℝ (Fin N) := fun t ↦ gradient (f t) (x t)
  have hδ : ∀ t, ‖δ t‖ ≤ L * D := fun t ↦ hf_grad t (x t) (by
    rw [isOlcDisturbedRun_state_eq_disturbedTraj hx0 hxsucc t]
    exact hD u w (fun s ↦ (huz s).1) hw t)
  rcases Nat.eq_zero_or_pos T with rfl | hT_pos
  · simp only [Finset.range_zero, Finset.sum_empty, sub_self]; exact hrhs_nn
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun t _ ↦ ?_).trans_eq Finset.sum_const_zero |>.trans hrhs_nn
    have hsub := (hf_conv t).inner_gradient_sub_le (hf_diff t (x t))
      (disturbedTraj A B x₁ (fun _ ↦ uStar) w t)
    change ⟪δ t, disturbedTraj A B x₁ (fun _ ↦ uStar) w t - x t⟫_ℝ ≤ _ at hsub
    rw [norm_le_zero_iff.mp ((hδ t).trans_eq (zero_mul D)), inner_zero_left] at hsub; linarith
  let xStar : EuclideanSpace ℝ (Fin N) := mulEuclidean (1 - A)⁻¹ (mulEuclidean B uStar)
  have hfix := inv_one_sub_mul_fix B hA.isUnit_det_one_sub uStar
  have hxStar : xStar ∈ steadyStateSet A B U :=
    (mem_steadyStateSet_iff A B U xStar).mpr ⟨uStar, huStar, hfix⟩
  have hSS_closed := steadyStateSet_isClosed B hA.isUnit_one_sub hU_closed hU_bdd
  have hSS_conv := steadyStateSet_convex A B hU_conv
  have hdiam0 := norm_sub_le_of_mem_steadyStateSet hA hW_ne hD hz₀ hxStar
  have hz_ogd := isOlcDisturbedRun_target_eq_ogdTraj hrun
  have hη_pos : 0 < η := by rw [hη]; positivity
  have hogd_sum : ∑ t ∈ Finset.range T, ⟪δ t, z t - xStar⟫_ℝ ≤
      (2 * D) ^ 2 / (2 * η) + (η / 2) * (T : ℝ) * (L * D) ^ 2 := by
    rw [show (∑ t ∈ Finset.range T, ⟪δ t, z t - xStar⟫_ℝ) =
        ∑ t ∈ Finset.range T, ⟪δ t, Optimization.ogdTraj (steadyStateSet A B U) η z₀
          (fun s ↦ gradient (f s) (x s)) t - xStar⟫_ℝ from
      Finset.sum_congr rfl fun t _ ↦ by rw [hz_ogd t]]
    exact Optimization.ogd_linear_regret_const_bound_le hSS_closed hSS_conv hη_pos hxStar
      hdiam0 (fun t _ ↦ hδ t)
  have hz_step : ∀ k, ‖z (k + 1) - z k‖ ≤ η * (L * D) := fun k ↦ by
    rw [hz_ogd (k + 1), hz_ogd k]
    have hlip := Optimization.norm_ogdTraj_succ_sub_le hSS_closed hSS_conv η hz₀ δ k
    rw [abs_of_pos hη_pos] at hlip; exact hlip.trans (mul_le_mul_of_nonneg_left (hδ k) hη_pos.le)
  have herr_sum := sum_tracking_error_inner_le hA hD0 hL hη_pos.le hx0 hz0 (fun t ↦ (huz t).2)
    hxsucc hfix (by rw [norm_sub_rev]; exact hdiam0) hz_step δ hδ T
  have hconv_sum : ∑ t ∈ Finset.range T, f t (x t) -
        ∑ t ∈ Finset.range T, f t (disturbedTraj A B x₁ (fun _ ↦ uStar) w t) ≤
      ∑ t ∈ Finset.range T, ⟪δ t, z t - xStar⟫_ℝ + ∑ t ∈ Finset.range T,
        ⟪δ t, (x t - disturbedTraj A B x₁ (fun _ ↦ uStar) w t) - (z t - xStar)⟫_ℝ := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    set xu := disturbedTraj A B x₁ (fun _ ↦ uStar) w t
    have hsub := (hf_conv t).inner_gradient_sub_le (hf_diff t (x t)) xu
    change ⟪δ t, xu - x t⟫_ℝ ≤ f t xu - f t (x t) at hsub
    rw [show xu - x t = -((z t - xStar) + ((x t - xu) - (z t - xStar))) by abel,
      inner_neg_right, inner_add_right] at hsub; linarith
  have halg := regret_step_size_algebra (@Matrix.IsStrongStable.one_le_kappa (Fin N) _ _
    hNonempty A κ γ hA) hγ_pos hA.gamma_le_one hL_pos hT_pos hη (D := D)
  linarith

/-- Constant-input regret bound for any valid execution `IsOlcDisturbedRun` of Algorithm 1 on a
disturbed LTI system: achieves `(2 * L * D ^ 2 / γ) * (√(T * (1 + 4 * κ ^ 2)) + 2 * κ)`. -/
theorem thm2_disturbed_regret_bound_of_run {η : ℝ}
    (hη : η = 2 * γ / (L * Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2))))
    {u : ℕ → EuclideanSpace ℝ (Fin M)} {x z : ℕ → EuclideanSpace ℝ (Fin N)}
    (hrun : IsOlcDisturbedRun A B U x₁ w f η z₀ u x z) :
    constantInputRegret A B U x₁ w f x T ≤
      (2 * L * D ^ 2 / γ) * (Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)) + 2 * κ) := by
  have hstrong := thm2_disturbed_regret_bound_of_run_stronger B hA hU_ne hU_closed hU_conv
    hU_bdd hW_ne x₁ hz₀ hD hf_conv hf_diff hL hf_grad hw T hη hrun
  have hγ_pos := hA.pos_gamma; have hκ_pos := hA.pos_kappa
  exact hstrong.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- Sharpened constant-input regret bound for `olcDisturbedState` achieving
`(2 * L * D ^ 2 / γ) * (√(T * (1 + 4 * κ ^ 2)) + κ)`. -/
theorem thm2_disturbed_regret_bound_stronger :
    let η := 2 * γ / (L * Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)))
    constantInputRegret A B U x₁ w f (olcDisturbedState A B U x₁ w f η z₀) T ≤
      (2 * L * D ^ 2 / γ) * (Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)) + κ) := by
  intro η
  exact thm2_disturbed_regret_bound_of_run_stronger B hA hU_ne hU_closed hU_conv hU_bdd
    hW_ne x₁ hz₀ hD hf_conv hf_diff hL hf_grad hw T rfl
    (isOlcDisturbedRun_canonical B hA.isUnit_one_sub hU_closed hU_conv hU_bdd x₁ w f η hz₀)

/-- Constant-input regret bound for `olcDisturbedState` achieving
`(2 * L * D ^ 2 / γ) * (√(T * (1 + 4 * κ ^ 2)) + 2 * κ)`. -/
theorem thm2_disturbed_regret_bound :
    let η := 2 * γ / (L * Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)))
    constantInputRegret A B U x₁ w f (olcDisturbedState A B U x₁ w f η z₀) T ≤
      (2 * L * D ^ 2 / γ) * (Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)) + 2 * κ) := by
  intro η
  exact thm2_disturbed_regret_bound_of_run B hA hU_ne hU_closed hU_conv hU_bdd
    hW_ne x₁ hz₀ hD hf_conv hf_diff hL hf_grad hw T rfl
    (isOlcDisturbedRun_canonical B hA.isUnit_one_sub hU_closed hU_conv hU_bdd x₁ w f η hz₀)

end RegretBounds

end DisturbedAlgorithmAndRegret

/-! ### Disturbance Action Controllers and Benchmarks -/

section DisturbanceActionAndBenchmarks

variable {N M : ℕ}

private lemma mulEuclidean_smul_matrix {p q : ℕ} (a : ℝ) (A : Matrix (Fin p) (Fin q) ℝ) :
    mulEuclidean (a • A) = a • mulEuclidean A := by ext x i; simp [Matrix.smul_mulVec]

/-- Disturbance action controller (DAC) input `∑ i : Fin H, M_seq i w_{t - 1 - i}` at step `t`. -/
noncomputable def dacInput (H : ℕ) (M_seq : Fin H → Matrix (Fin M) (Fin N) ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) : EuclideanSpace ℝ (Fin M) :=
  ∑ i : Fin H, if (i : ℕ) < t then mulEuclidean (M_seq i) (w (t - 1 - (i : ℕ))) else 0

/-- Definitional unfolding of `dacInput`. -/
theorem dacInput_def (H : ℕ) (M_seq : Fin H → Matrix (Fin M) (Fin N) ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    dacInput H M_seq w t =
      ∑ i : Fin H, if (i : ℕ) < t then mulEuclidean (M_seq i) (w (t - 1 - (i : ℕ))) else 0 := rfl

/-- At initial time `t = 0`, `dacInput H M_seq w 0 = 0`. -/
@[simp, grind =]
theorem dacInput_zero (H : ℕ) (M_seq : Fin H → Matrix (Fin M) (Fin N) ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin N)) : dacInput H M_seq w 0 = 0 := by simp [dacInput_def]

/-- Filtered-sum characterization of `dacInput` at successor step `t + 1`. -/
theorem dacInput_succ_eq_sum (H : ℕ) (M_seq : Fin H → Matrix (Fin M) (Fin N) ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    dacInput H M_seq w (t + 1) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin H ↦ (i : ℕ) ≤ t),
        mulEuclidean (M_seq i) (w (t - (i : ℕ))) := by
  rw [dacInput_def, Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : (i : ℕ) ≤ t
  · rw [ite_eq_left (Nat.lt_succ_of_le hi), ite_eq_left hi, Nat.add_sub_cancel]
  · rw [ite_eq_right (by omega : ¬ ((i : ℕ) < t + 1)), ite_eq_right hi]

/-- Full-horizon sum characterization of `dacInput` when `H ≤ t`. -/
theorem dacInput_eq_sum_of_le {H : ℕ} (M_seq : Fin H → Matrix (Fin M) (Fin N) ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin N)) {t : ℕ} (ht : H ≤ t) :
    dacInput H M_seq w t = ∑ i : Fin H, mulEuclidean (M_seq i) (w (t - 1 - (i : ℕ))) :=
  Finset.sum_congr rfl fun i _ ↦ ite_eq_left (lt_of_lt_of_le i.isLt ht)

/-- Linearity of `dacInput` in the matrix parameter sequence `M_seq`. -/
theorem dacInput_linear_in_M (H : ℕ) (a b : ℝ) (M₁ M₂ : Fin H → Matrix (Fin M) (Fin N) ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    dacInput H (a • M₁ + b • M₂) w t = a • dacInput H M₁ w t + b • dacInput H M₂ w t := by
  rw [dacInput_def, dacInput_def, dacInput_def, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : (i : ℕ) < t
  · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi]
    change mulEuclidean (a • M₁ i + b • M₂ i) _ =
      a • mulEuclidean (M₁ i) _ + b • mulEuclidean (M₂ i) _
    rw [mulEuclidean_add_matrix, mulEuclidean_smul_matrix, mulEuclidean_smul_matrix,
      add_apply, smul_apply, smul_apply]
  · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi]; simp only [smul_zero, add_zero]

/-- Additivity of `dacInput` in the matrix parameter sequence `M_seq`. -/
theorem dacInput_add (H : ℕ) (M₁ M₂ : Fin H → Matrix (Fin M) (Fin N) ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    dacInput H (M₁ + M₂) w t = dacInput H M₁ w t + dacInput H M₂ w t := by
  simpa using dacInput_linear_in_M H 1 1 M₁ M₂ w t

/-- Homogeneity of `dacInput` in the matrix parameter sequence `M_seq`. -/
theorem dacInput_smul (H : ℕ) (a : ℝ) (M_seq : Fin H → Matrix (Fin M) (Fin N) ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    dacInput H (a • M_seq) w t = a • dacInput H M_seq w t := by
  simpa using dacInput_linear_in_M H a 0 M_seq 0 w t

/-- Canonical exponentially decaying DAC policy class
`{M_seq | ∀ i : Fin H, ‖M_seq i‖ ≤ κ * (1 - γ) ^ ((i : ℕ) + 1)}`. -/
def dacPolicySet (H : ℕ) (κ γ : ℝ) : Set (Fin H → Matrix (Fin M) (Fin N) ℝ) :=
  {M_seq | ∀ i : Fin H, ‖M_seq i‖ ≤ κ * (1 - γ) ^ ((i : ℕ) + 1)}

/-- Definitional unfolding of `dacPolicySet`. -/
theorem dacPolicySet_def (H : ℕ) (κ γ : ℝ) : dacPolicySet (N := N) (M := M) H κ γ =
    {M_seq | ∀ i : Fin H, ‖M_seq i‖ ≤ κ * (1 - γ) ^ ((i : ℕ) + 1)} := rfl

/-- Membership characterization for `dacPolicySet`. -/
@[simp, grind =]
theorem mem_dacPolicySet_iff (H : ℕ) (κ γ : ℝ) (M_seq : Fin H → Matrix (Fin M) (Fin N) ℝ) :
    M_seq ∈ dacPolicySet H κ γ ↔ ∀ i : Fin H, ‖M_seq i‖ ≤ κ * (1 - γ) ^ ((i : ℕ) + 1) := Iff.rfl

section DacSystem

variable (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)

/-- Disturbed LTI state trajectory starting at `x₁` under a DAC policy `M_seq`. -/
noncomputable def dacTraj (x₁ : EuclideanSpace ℝ (Fin N)) (H : ℕ)
    (M_seq : Fin H → Matrix (Fin M) (Fin N) ℝ) (w : ℕ → EuclideanSpace ℝ (Fin N)) :
    ℕ → EuclideanSpace ℝ (Fin N) :=
  disturbedTraj A B x₁ (dacInput H M_seq w) w

/-- Definitional unfolding of `dacTraj`. -/
theorem dacTraj_def (x₁ : EuclideanSpace ℝ (Fin N)) (H : ℕ)
    (M_seq : Fin H → Matrix (Fin M) (Fin N) ℝ) (w : ℕ → EuclideanSpace ℝ (Fin N)) :
    dacTraj A B x₁ H M_seq w = disturbedTraj A B x₁ (dacInput H M_seq w) w := rfl

/-- Initial state `dacTraj A B x₁ H M_seq w 0 = x₁`. -/
@[simp, grind =]
theorem dacTraj_zero (x₁ : EuclideanSpace ℝ (Fin N)) (H : ℕ)
    (M_seq : Fin H → Matrix (Fin M) (Fin N) ℝ) (w : ℕ → EuclideanSpace ℝ (Fin N)) :
    dacTraj A B x₁ H M_seq w 0 = x₁ := rfl

/-- One-step state transition equation for `dacTraj`. -/
@[simp, grind =]
theorem dacTraj_succ (x₁ : EuclideanSpace ℝ (Fin N)) (H : ℕ)
    (M_seq : Fin H → Matrix (Fin M) (Fin N) ℝ) (w : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    dacTraj A B x₁ H M_seq w (t + 1) =
      mulEuclidean A (dacTraj A B x₁ H M_seq w t) +
        mulEuclidean B (dacInput H M_seq w t) + w t := rfl

/-- Superposition decomposition of `dacTraj`. -/
theorem dacTraj_eq_superposition (x₁ : EuclideanSpace ℝ (Fin N)) (H : ℕ)
    (M_seq : Fin H → Matrix (Fin M) (Fin N) ℝ) (w : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    dacTraj A B x₁ H M_seq w t =
      undisturbedTraj A B x₁ (dacInput H M_seq w) t + disturbanceTraj A w t :=
  superposition_eq A B x₁ (dacInput H M_seq w) w t

/-- Best-in-hindsight DAC cumulative cost benchmark over policy class `ℳ` and horizon `T`. -/
noncomputable def dacBenchmark (H : ℕ) (ℳ : Set (Fin H → Matrix (Fin M) (Fin N) ℝ))
    (x₁ : EuclideanSpace ℝ (Fin N)) (w : ℕ → EuclideanSpace ℝ (Fin N))
    (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (T : ℕ) : ℝ :=
  sInf ((fun M_seq ↦ ∑ t ∈ Finset.range T, f t (dacTraj A B x₁ H M_seq w t)) '' ℳ)

/-- Definitional unfolding of `dacBenchmark`. -/
theorem dacBenchmark_def (H : ℕ) (ℳ : Set (Fin H → Matrix (Fin M) (Fin N) ℝ))
    (x₁ : EuclideanSpace ℝ (Fin N)) (w : ℕ → EuclideanSpace ℝ (Fin N))
    (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (T : ℕ) :
    dacBenchmark A B H ℳ x₁ w f T =
      sInf ((fun M_seq ↦ ∑ t ∈ Finset.range T, f t (dacTraj A B x₁ H M_seq w t)) '' ℳ) := rfl

/-- Nominal cost reformulation of `dacBenchmark`. -/
theorem dacBenchmark_eq_nominal (H : ℕ) (ℳ : Set (Fin H → Matrix (Fin M) (Fin N) ℝ))
    (x₁ : EuclideanSpace ℝ (Fin N)) (w : ℕ → EuclideanSpace ℝ (Fin N))
    (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (T : ℕ) :
    dacBenchmark A B H ℳ x₁ w f T = sInf ((fun M_seq ↦ ∑ t ∈ Finset.range T,
      nominalCost f (disturbanceTraj A w) t
        (undisturbedTraj A B x₁ (dacInput H M_seq w) t)) '' ℳ) := by
  rw [dacBenchmark_def]
  have hfn : (fun M_seq ↦ ∑ t ∈ Finset.range T, f t (dacTraj A B x₁ H M_seq w t)) =
      (fun M_seq ↦ ∑ t ∈ Finset.range T, nominalCost f (disturbanceTraj A w) t
        (undisturbedTraj A B x₁ (dacInput H M_seq w) t)) := by
    ext M_seq; exact Finset.sum_congr rfl fun t _ ↦ by rw [dacTraj_def, nominalCost_undisturbedTraj]
  rw [hfn]

/-- Best-in-hindsight fixed-input cumulative cost benchmark over input set `U` and horizon `T`. -/
noncomputable def fixedInputBenchmark (U : Set (EuclideanSpace ℝ (Fin M)))
    (x₁ : EuclideanSpace ℝ (Fin N)) (w : ℕ → EuclideanSpace ℝ (Fin N))
    (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (T : ℕ) : ℝ :=
  sInf ((fun u ↦ ∑ t ∈ Finset.range T, f t (disturbedTraj A B x₁ (fun _ ↦ u) w t)) '' U)

/-- Definitional unfolding of `fixedInputBenchmark`. -/
theorem fixedInputBenchmark_def (U : Set (EuclideanSpace ℝ (Fin M)))
    (x₁ : EuclideanSpace ℝ (Fin N)) (w : ℕ → EuclideanSpace ℝ (Fin N))
    (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (T : ℕ) :
    fixedInputBenchmark A B U x₁ w f T =
      sInf ((fun u ↦ ∑ t ∈ Finset.range T, f t (disturbedTraj A B x₁ (fun _ ↦ u) w t)) '' U) := rfl

/-- Expression of `constantInputRegret` in terms of `fixedInputBenchmark`. -/
theorem constantInputRegret_eq_sub_fixedInputBenchmark (U : Set (EuclideanSpace ℝ (Fin M)))
    (x₁ : EuclideanSpace ℝ (Fin N)) (w : ℕ → EuclideanSpace ℝ (Fin N))
    (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin N)) (T : ℕ) :
    constantInputRegret A B U x₁ w f x T =
      ∑ t ∈ Finset.range T, f t (x t) - fixedInputBenchmark A B U x₁ w f T := rfl

/-- Nominal cost reformulation of `fixedInputBenchmark`. -/
theorem fixedInputBenchmark_eq_nominal (U : Set (EuclideanSpace ℝ (Fin M)))
    (x₁ : EuclideanSpace ℝ (Fin N)) (w : ℕ → EuclideanSpace ℝ (Fin N))
    (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (T : ℕ) :
    fixedInputBenchmark A B U x₁ w f T =
      fixedInputBenchmark A B U x₁ 0 (nominalCost f (disturbanceTraj A w)) T := by
  rw [fixedInputBenchmark_def, fixedInputBenchmark_def]
  have hfn : (fun u ↦ ∑ t ∈ Finset.range T, f t (disturbedTraj A B x₁ (fun _ ↦ u) w t)) =
      (fun u ↦ ∑ t ∈ Finset.range T,
        nominalCost f (disturbanceTraj A w) t (disturbedTraj A B x₁ (fun _ ↦ u) 0 t)) := by
    ext u; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← undisturbedTraj_def, nominalCost_undisturbedTraj]
  rw [hfn]

end DacSystem

private lemma continuous_range_sum {E : Type*} [TopologicalSpace E]
    (f : ℕ → E → ℝ) (hf : ∀ t, Continuous (f t)) (T : ℕ) :
    Continuous (fun x ↦ ∑ t ∈ Finset.range T, f t x) := by
  induction T with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact continuous_const
  | succ T ih => simp only [Finset.sum_range_succ]; exact ih.add (hf T)

private lemma sInf_image_eq_of_isMinOn {α : Type*} {g : α → ℝ} {S : Set α} {a : α}
    (ha : a ∈ S) (hmin : IsMinOn g S a) : sInf (g '' S) = g a :=
  le_antisymm (csInf_le ⟨g a, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩ ⟨a, ha, rfl⟩)
    (le_csInf ⟨g a, a, ha, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hmin hy))

private lemma disturbanceTraj_shift_add_eq (A : Matrix (Fin N) (Fin N) ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin N)) (s t : ℕ) :
    disturbanceTraj A (fun j ↦ if j < s then 0 else w (j - s)) (s + t) =
      disturbanceTraj A w t := by
  have hpref : ∀ k ≤ s, disturbanceTraj A (fun j ↦ if j < s then 0 else w (j - s)) k = 0 := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih => rw [disturbanceTraj_succ, ih (Nat.le_of_lt hk), map_zero, zero_add,
        ite_eq_left (Nat.lt_of_succ_le hk)]
  induction t with
  | zero => rw [add_zero, disturbanceTraj_zero]; exact hpref s le_rfl
  | succ t ih => rw [← add_assoc, disturbanceTraj_succ, disturbanceTraj_succ, ih,
      ite_eq_right (by omega : ¬ (s + t < s)), Nat.add_sub_cancel_left]

private lemma norm_steadyState_add_disturbance_le {A : Matrix (Fin N) (Fin N) ℝ}
    (B : Matrix (Fin N) (Fin M) ℝ) {U : Set (EuclideanSpace ℝ (Fin M))}
    {W : Set (EuclideanSpace ℝ (Fin N))} {κ γ D : ℝ} (hA : Matrix.IsStrongStable A κ γ)
    (x₁ : EuclideanSpace ℝ (Fin N)) (hW0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ W)
    (hD : ∀ (u' : ℕ → EuclideanSpace ℝ (Fin M)) (w' : ℕ → EuclideanSpace ℝ (Fin N)),
      (∀ t, u' t ∈ U) → (∀ t, w' t ∈ W) → ∀ t, ‖disturbedTraj A B x₁ u' w' t‖ ≤ D)
    {w : ℕ → EuclideanSpace ℝ (Fin N)} (hw : ∀ t, w t ∈ W)
    {xStar : EuclideanSpace ℝ (Fin N)} {uStar : EuclideanSpace ℝ (Fin M)}
    (huStar : uStar ∈ U) (hfix : xStar = mulEuclidean A xStar + mulEuclidean B uStar) (t : ℕ) :
    ‖xStar + disturbanceTraj A w t‖ ≤ D := by
  have hbound : ∀ s : ℕ,
      ‖xStar + disturbanceTraj A w t‖ ≤ D + κ * (1 - γ) ^ (s + t) * ‖x₁ - xStar‖ := fun s ↦ by
    let ws : ℕ → EuclideanSpace ℝ (Fin N) := fun j ↦ if j < s then 0 else w (j - s)
    have hws : ∀ j, ws j ∈ W := fun j ↦ by by_cases hj : j < s <;> simp [ws, hj, hW0, hw]
    have he := sub_eq_iff_eq_add'.mp (undisturbedTraj_const_sub_steadyState x₁ hfix (s + t))
    rw [show xStar + disturbanceTraj A w t = disturbedTraj A B x₁ (fun _ ↦ uStar) ws (s + t) -
      mulEuclidean (A ^ (s + t)) (x₁ - xStar) from by
        rw [superposition_eq, he, disturbanceTraj_shift_add_eq A w s t]; abel]
    exact (norm_sub_le _ _).trans (add_le_add (hD (fun _ ↦ uStar) ws (fun _ ↦ huStar) hws (s + t))
      ((norm_mulEuclidean_le (A ^ (s + t)) (x₁ - xStar)).trans
        (mul_le_mul_of_nonneg_right (hA.l2_opNorm_pow_le (s + t)) (norm_nonneg _))))
  have hpow : Tendsto (fun s : ℕ ↦ (1 - γ) ^ (s + t)) atTop (𝓝 0) := by
    simpa [pow_add] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (sub_nonneg.mpr hA.gamma_le_one) (sub_lt_self 1 hA.pos_gamma)).mul_const ((1 - γ) ^ t)
  exact ge_of_tendsto (by simpa using
    tendsto_const_nhds.add ((tendsto_const_nhds.mul hpow).mul_const ‖x₁ - xStar‖))
    (Eventually.of_forall hbound)

private lemma sum_nominal_const_sub_steadyState_le {A : Matrix (Fin N) (Fin N) ℝ}
    (B : Matrix (Fin N) (Fin M) ℝ) {U : Set (EuclideanSpace ℝ (Fin M))}
    {W : Set (EuclideanSpace ℝ (Fin N))} {κ γ D L : ℝ} (hA : Matrix.IsStrongStable A κ γ)
    (x₁ : EuclideanSpace ℝ (Fin N)) (hW0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ W)
    (hD : ∀ (u' : ℕ → EuclideanSpace ℝ (Fin M)) (w' : ℕ → EuclideanSpace ℝ (Fin N)),
      (∀ t, u' t ∈ U) → (∀ t, w' t ∈ W) → ∀ t, ‖disturbedTraj A B x₁ u' w' t‖ ≤ D)
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t))
    (hf_diff : ∀ t, Differentiable ℝ (f t)) (hL : 0 ≤ L)
    (hf_grad : ∀ t y, ‖y‖ ≤ D → ‖gradient (f t) y‖ ≤ L * D)
    {w : ℕ → EuclideanSpace ℝ (Fin N)} (hw : ∀ t, w t ∈ W)
    {xStar : EuclideanSpace ℝ (Fin N)} (hxStar : xStar ∈ steadyStateSet A B U)
    {uStar : EuclideanSpace ℝ (Fin M)} (huStar : uStar ∈ U)
    (hfix : xStar = mulEuclidean A xStar + mulEuclidean B uStar) (T : ℕ) :
    |∑ t ∈ Finset.range T,
        nominalCost f (disturbanceTraj A w) t (undisturbedTraj A B x₁ (fun _ ↦ uStar) t) -
      ∑ t ∈ Finset.range T, nominalCost f (disturbanceTraj A w) t xStar| ≤
      2 * κ * L * D ^ 2 / γ := by
  let g := nominalCost f (disturbanceTraj A w)
  have hg_conv := convexOn_nominalCost hf_conv (disturbanceTraj A w)
  have hg_diff := differentiable_nominalCost hf_diff (disturbanceTraj A w)
  have hD_undist : ∀ u' : ℕ → EuclideanSpace ℝ (Fin M), (∀ t, u' t ∈ U) →
      ∀ t, ‖undisturbedTraj A B x₁ u' t‖ ≤ D := fun u' hu' t ↦ by
    rw [undisturbedTraj_def]; exact hD u' 0 hu' (fun _ ↦ hW0) t
  have hx₁ : ‖x₁‖ ≤ D := hD_undist (fun _ ↦ uStar) (fun _ ↦ huStar) 0
  have hxStar_norm := norm_le_of_mem_steadyStateSet hA hD_undist xStar hxStar
  have hD0 : 0 ≤ D := (norm_nonneg x₁).trans hx₁
  have hdiff₀ : ‖x₁ - xStar‖ ≤ 2 * D := (norm_sub_le x₁ xStar).trans (by linarith)
  have hstep : ∀ t : ℕ, |g t (undisturbedTraj A B x₁ (fun _ ↦ uStar) t) - g t xStar| ≤
      (2 * κ * L * D ^ 2) * (1 - γ) ^ t := fun t ↦ by
    set xt := undisturbedTraj A B x₁ (fun _ ↦ uStar) t
    have hgrad1 : ‖gradient (g t) xt‖ ≤ L * D := by
      rw [gradient_nominalCost (disturbanceTraj A w) (hf_diff t _), ← superposition_eq]
      exact hf_grad t _ (hD (fun _ ↦ uStar) w (fun _ ↦ huStar) hw t)
    have hgrad2 : ‖gradient (g t) xStar‖ ≤ L * D := by
      rw [gradient_nominalCost (disturbanceTraj A w) (hf_diff t _)]
      exact hf_grad t _ (norm_steadyState_add_disturbance_le B hA x₁ hW0 hD hw huStar hfix t)
    have hupper : g t xt - g t xStar ≤ L * D * ‖xt - xStar‖ := by
      have hsub := (hg_conv t).inner_gradient_sub_le (hg_diff t xt) xStar
      change ⟪gradient (g t) xt, xStar - xt⟫_ℝ ≤ g t xStar - g t xt at hsub
      rw [show xStar - xt = -(xt - xStar) by abel, inner_neg_right] at hsub
      exact (by linarith : g t xt - g t xStar ≤ ⟪gradient (g t) xt, xt - xStar⟫_ℝ).trans
        ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgrad1 (norm_nonneg _)))
    have hlower : g t xStar - g t xt ≤ L * D * ‖xt - xStar‖ := by
      have hsub := (hg_conv t).inner_gradient_sub_le (hg_diff t xStar) xt
      change ⟪gradient (g t) xStar, xt - xStar⟫_ℝ ≤ g t xt - g t xStar at hsub
      rw [show xt - xStar = -(xStar - xt) by abel, inner_neg_right] at hsub
      exact (by linarith : g t xStar - g t xt ≤ ⟪gradient (g t) xStar, xStar - xt⟫_ℝ).trans
        ((real_inner_le_norm _ _).trans
          (by rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right hgrad2 (norm_nonneg _)))
    have hxt_norm : ‖xt - xStar‖ ≤ κ * (1 - γ) ^ t * (2 * D) := by
      rw [undisturbedTraj_const_sub_steadyState x₁ hfix t]
      exact ((norm_mulEuclidean_le (A ^ t) (x₁ - xStar)).trans
        (mul_le_mul_of_nonneg_right (hA.l2_opNorm_pow_le t) (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left hdiff₀
          (mul_nonneg hA.pos_kappa.le (pow_nonneg (sub_nonneg.mpr hA.gamma_le_one) t)))
    exact (abs_sub_le_iff.mpr ⟨hupper, hlower⟩).trans
      ((mul_le_mul_of_nonneg_left hxt_norm (mul_nonneg hL hD0)).trans_eq (by ring))
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun t _ ↦ hstep t).trans ?_)
  rw [← Finset.mul_sum]; have hκ := hA.pos_kappa.le
  exact (mul_le_mul_of_nonneg_left (sum_one_sub_pow_le hA.pos_gamma hA.gamma_le_one T)
    (by positivity)).trans_eq (mul_one_div _ _)

section BenchmarkEquiv

variable {A : Matrix (Fin N) (Fin N) ℝ} (B : Matrix (Fin N) (Fin M) ℝ)
  {U : Set (EuclideanSpace ℝ (Fin M))} {W : Set (EuclideanSpace ℝ (Fin N))} {κ γ D L : ℝ}
  (hA : Matrix.IsStrongStable A κ γ) (hU_ne : U.Nonempty) (hU_closed : IsClosed U)
  (hU_bdd : Bornology.IsBounded U) (x₁ : EuclideanSpace ℝ (Fin N))
  (hW0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ W)
  (hD : ∀ (u' : ℕ → EuclideanSpace ℝ (Fin M)) (w' : ℕ → EuclideanSpace ℝ (Fin N)),
    (∀ t, u' t ∈ U) → (∀ t, w' t ∈ W) → ∀ t, ‖disturbedTraj A B x₁ u' w' t‖ ≤ D)
  {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t))
  (hf_diff : ∀ t, Differentiable ℝ (f t)) (hL : 0 ≤ L)
  (hf_grad : ∀ t y, ‖y‖ ≤ D → ‖gradient (f t) y‖ ≤ L * D)
  {w : ℕ → EuclideanSpace ℝ (Fin N)} (hw : ∀ t, w t ∈ W) (T : ℕ)

include hA hU_ne hU_closed hU_bdd hW0 hD hf_conv hf_diff hL hf_grad hw

/-- Equivalence between `fixedInputBenchmark` and the nominal steady-state benchmark:
`fixedInputBenchmark` exceeds the minimal cumulative shifted nominal cost over
`steadyStateSet A B U` by at most `2 * κ * L * D ^ 2 / γ`. -/
theorem fixedInputBenchmark_sub_steadyState_nominal_le :
    fixedInputBenchmark A B U x₁ w f T -
        sInf ((fun z ↦ ∑ t ∈ Finset.range T,
          nominalCost f (disturbanceTraj A w) t z) '' steadyStateSet A B U) ≤
      2 * κ * L * D ^ 2 / γ := by
  let g := nominalCost f (disturbanceTraj A w)
  have hg_cont : ∀ t, Continuous (g t) := fun t ↦
    (differentiable_nominalCost hf_diff (disturbanceTraj A w) t).continuous
  obtain ⟨xStar, hxStar, hmin⟩ :=
    exists_isMinOn_steadyStateSet B hA.isUnit_one_sub hU_ne hU_closed hU_bdd hg_cont T
  have hcont_u : Continuous
      (fun u ↦ ∑ t ∈ Finset.range T, f t (disturbedTraj A B x₁ (fun _ ↦ u) w t)) := by
    refine continuous_range_sum _ (fun t ↦ (hf_diff t).continuous.comp ?_) T
    induction t with
    | zero => simp only [disturbedTraj_zero]; exact continuous_const
    | succ _ ih =>
        simp only [disturbedTraj_succ]
        exact (((ContinuousLinearMap.continuous (mulEuclidean A)).comp ih).add
          (ContinuousLinearMap.continuous (mulEuclidean B))).add continuous_const
  have hB_le : fixedInputBenchmark A B U x₁ w f T ≤ ∑ t ∈ Finset.range T,
      g t (undisturbedTraj A B x₁ (fun _ ↦ steadyStateInput A B U xStar) t) :=
    csInf_le ((Metric.isCompact_of_isClosed_isBounded hU_closed hU_bdd).image hcont_u).bddBelow
      ⟨steadyStateInput A B U xStar, steadyStateInput_mem hxStar, (Finset.sum_congr rfl fun t _ ↦
        nominalCost_undisturbedTraj A B x₁ (fun _ ↦ steadyStateInput A B U xStar) w f t).symm⟩
  have hsub_le := (abs_le.mp (sum_nominal_const_sub_steadyState_le B hA x₁ hW0 hD hf_conv hf_diff hL
    hf_grad hw hxStar (steadyStateInput_mem hxStar) (eq_add_steadyStateInput hxStar) T)).2
  rw [sInf_image_eq_of_isMinOn hxStar hmin]; linarith

/-- Reverse equivalence between the nominal steady-state benchmark and `fixedInputBenchmark`. -/
theorem steadyState_nominal_sub_fixedInputBenchmark_le :
    sInf ((fun z ↦ ∑ t ∈ Finset.range T,
          nominalCost f (disturbanceTraj A w) t z) '' steadyStateSet A B U) -
        fixedInputBenchmark A B U x₁ w f T ≤ 2 * κ * L * D ^ 2 / γ := by
  let g := nominalCost f (disturbanceTraj A w)
  have hg_cont : ∀ t, Continuous (g t) := fun t ↦
    (differentiable_nominalCost hf_diff (disturbanceTraj A w) t).continuous
  obtain ⟨uStar, huStar, hmin⟩ :=
    exists_isMinOn_constantInput A B x₁ 0 hU_ne hU_closed hU_bdd hg_cont T
  have hB_eq : fixedInputBenchmark A B U x₁ w f T =
      ∑ t ∈ Finset.range T, g t (undisturbedTraj A B x₁ (fun _ ↦ uStar) t) := by
    rw [fixedInputBenchmark_eq_nominal, fixedInputBenchmark_def]; simp_rw [← undisturbedTraj_def]
    exact sInf_image_eq_of_isMinOn huStar hmin
  let xStar : EuclideanSpace ℝ (Fin N) := mulEuclidean (1 - A)⁻¹ (mulEuclidean B uStar)
  have hfix := inv_one_sub_mul_fix B hA.isUnit_det_one_sub uStar
  have hxStar : xStar ∈ steadyStateSet A B U :=
    (mem_steadyStateSet_iff A B U xStar).mpr ⟨uStar, huStar, hfix⟩
  have hss_le : sInf ((fun z ↦ ∑ t ∈ Finset.range T, g t z) '' steadyStateSet A B U) ≤
      ∑ t ∈ Finset.range T, g t xStar :=
    csInf_le ((steadyStateSet_isCompact B hA.isUnit_one_sub hU_closed hU_bdd).image
      (continuous_range_sum g hg_cont T)).bddBelow ⟨xStar, hxStar, rfl⟩
  linarith [(abs_le.mp (sum_nominal_const_sub_steadyState_le B hA x₁ hW0 hD hf_conv hf_diff hL
    hf_grad hw hxStar huStar hfix T)).1]

end BenchmarkEquiv

end DisturbanceActionAndBenchmarks

/-! ### Input-Dependent Costs Extension -/

section InputDependentCosts

variable {N M : ℕ}

/-- Augmented steady-state manifold `{(x, u) ∈ ℝ^N × U | x = A x + B u}`. -/
def augmentedSteadyStateSet (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin M))) :
    Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) :=
  {p | p.2 ∈ U ∧ p.1 = mulEuclidean A p.1 + mulEuclidean B p.2}

/-- Definitional unfolding of `augmentedSteadyStateSet`. -/
theorem augmentedSteadyStateSet_def (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin M))) : augmentedSteadyStateSet A B U =
    {p | p.2 ∈ U ∧ p.1 = mulEuclidean A p.1 + mulEuclidean B p.2} := rfl

/-- Membership characterization for `augmentedSteadyStateSet`. -/
@[simp, grind =]
theorem mem_augmentedSteadyStateSet_iff (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (U : Set (EuclideanSpace ℝ (Fin M)))
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) :
    p ∈ augmentedSteadyStateSet A B U ↔
      p.2 ∈ U ∧ p.1 = mulEuclidean A p.1 + mulEuclidean B p.2 := Iff.rfl

/-- Characterization of membership in `augmentedSteadyStateSet` via `(I - A) x = B u`. -/
theorem mem_augmentedSteadyStateSet_iff_mulEuclidean_one_sub (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (U : Set (EuclideanSpace ℝ (Fin M)))
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) :
    p ∈ augmentedSteadyStateSet A B U ↔
      p.2 ∈ U ∧ mulEuclidean (1 - A) p.1 = mulEuclidean B p.2 := by
  rw [mem_augmentedSteadyStateSet_iff]; refine and_congr_right fun _ ↦ ?_
  rw [mulEuclidean_sub_matrix, sub_apply, mulEuclidean_one,
    ContinuousLinearMap.id_apply, sub_eq_iff_eq_add', eq_comm]

/-- Input-dependent steady-state regret over horizon `T`. -/
noncomputable def inputDependentRegret (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin M)))
    (f : ℕ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin N)) (u : ℕ → EuclideanSpace ℝ (Fin M)) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, f t (x t, u t) -
    sInf ((fun p ↦ ∑ t ∈ Finset.range T, f t p) '' augmentedSteadyStateSet A B U)

/-- Definitional unfolding of `inputDependentRegret`. -/
theorem inputDependentRegret_def (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin M)))
    (f : ℕ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin N)) (u : ℕ → EuclideanSpace ℝ (Fin M)) (T : ℕ) :
    inputDependentRegret A B U f x u T = ∑ t ∈ Finset.range T, f t (x t, u t) -
      sInf ((fun p ↦ ∑ t ∈ Finset.range T, f t p) '' augmentedSteadyStateSet A B U) := rfl

/-- Consistency of `inputDependentRegret` with `steadyStateRegret` on state-only costs. -/
theorem inputDependentRegret_eq_steadyStateRegret_of_stateOnly (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (U : Set (EuclideanSpace ℝ (Fin M)))
    (f₀ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin N))
    (u : ℕ → EuclideanSpace ℝ (Fin M)) (T : ℕ) :
    inputDependentRegret A B U (fun t p ↦ f₀ t p.1) x u T =
      steadyStateRegret A B U f₀ x T := by
  rw [inputDependentRegret_def, steadyStateRegret_def]
  have himg : ((fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        ∑ t ∈ Finset.range T, f₀ t p.1) '' augmentedSteadyStateSet A B U) =
      ((fun z : EuclideanSpace ℝ (Fin N) ↦ ∑ t ∈ Finset.range T, f₀ t z) ''
        steadyStateSet A B U) := by
    ext r; simp only [Set.mem_image, mem_augmentedSteadyStateSet_iff, mem_steadyStateSet_iff]
    exact ⟨fun ⟨⟨z, v⟩, ⟨hv, hfix⟩, h⟩ ↦ ⟨z, ⟨v, hv, hfix⟩, h⟩,
      fun ⟨z, ⟨v, hv, hfix⟩, h⟩ ↦ ⟨(z, v), ⟨hv, hfix⟩, h⟩⟩
  rw [himg]

/-- Graph-image characterization of `augmentedSteadyStateSet A B U` when `1 - A` is invertible. -/
theorem augmentedSteadyStateSet_eq_image {A : Matrix (Fin N) (Fin N) ℝ}
    (B : Matrix (Fin N) (Fin M) ℝ) (U : Set (EuclideanSpace ℝ (Fin M))) (hA : IsUnit (1 - A)) :
    augmentedSteadyStateSet A B U =
      (fun u ↦ (mulEuclidean (1 - A)⁻¹ (mulEuclidean B u), u)) '' U := by
  obtain ⟨unitA, hunitA⟩ := hA
  have hdet : IsUnit (1 - A).det := by
    rw [← hunitA]; exact Matrix.isUnit_det_of_right_inverse unitA.mul_inv
  ext ⟨x, u⟩; rw [mem_augmentedSteadyStateSet_iff_mulEuclidean_one_sub, Set.mem_image]
  refine ⟨fun ⟨hu, hfx⟩ ↦ ⟨u, hu, ?_⟩, fun ⟨v, hv, hp⟩ ↦ ?_⟩
  · have hx' := congr_arg (mulEuclidean (1 - A)⁻¹) hfx
    rw [← ContinuousLinearMap.comp_apply, ← mulEuclidean_mul,
      Matrix.nonsing_inv_mul (1 - A) hdet, mulEuclidean_one, ContinuousLinearMap.id_apply] at hx'
    exact Prod.ext hx'.symm rfl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    rw [mulEuclidean_sub_matrix, sub_apply, mulEuclidean_one, ContinuousLinearMap.id_apply,
      sub_eq_iff_eq_add', eq_comm]
    exact ⟨hv, (inv_one_sub_mul_fix B hdet v).symm⟩

/-- Convexity of `augmentedSteadyStateSet A B U` when `U` is convex. -/
theorem augmentedSteadyStateSet_convex (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) {U : Set (EuclideanSpace ℝ (Fin M))} (hU : Convex ℝ U) :
    Convex ℝ (augmentedSteadyStateSet A B U) := by
  rintro ⟨x, u⟩ ⟨hu, hx⟩ ⟨y, v⟩ ⟨hv, hy⟩ a b ha hb hab
  refine ⟨hU hu hv ha hb hab, ?_⟩
  change a • x + b • y = mulEuclidean A (a • x + b • y) + mulEuclidean B (a • u + b • v)
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  calc a • x + b • y = a • (mulEuclidean A x + mulEuclidean B u) +
        b • (mulEuclidean A y + mulEuclidean B v) := by rw [← hx, ← hy]
    _ = (a • mulEuclidean A x + b • mulEuclidean A y) +
        (a • mulEuclidean B u + b • mulEuclidean B v) := by rw [smul_add, smul_add]; abel

/-- Closedness of `augmentedSteadyStateSet A B U` whenever `U` is closed. -/
theorem augmentedSteadyStateSet_isClosed (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) {U : Set (EuclideanSpace ℝ (Fin M))} (hU_closed : IsClosed U) :
    IsClosed (augmentedSteadyStateSet A B U) := by
  rw [show augmentedSteadyStateSet A B U = (Prod.snd ⁻¹' U) ∩
      ((fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        p.1 - (mulEuclidean A p.1 + mulEuclidean B p.2)) ⁻¹' {0}) from
    by ext p; simp [mem_augmentedSteadyStateSet_iff, sub_eq_zero]]
  exact (hU_closed.preimage continuous_snd).inter (isClosed_singleton.preimage (by fun_prop))

/-- Evaluation of `inputDependentRegret` at a minimizer `pStar ∈ augmentedSteadyStateSet A B U`. -/
theorem inputDependentRegret_eq_sub_of_isMinOn {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))}
    {f : ℕ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) → ℝ}
    (x : ℕ → EuclideanSpace ℝ (Fin N)) (u : ℕ → EuclideanSpace ℝ (Fin M)) (T : ℕ)
    {pStar : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)}
    (hpStar : pStar ∈ augmentedSteadyStateSet A B U)
    (hmin : IsMinOn (fun p ↦ ∑ t ∈ Finset.range T, f t p) (augmentedSteadyStateSet A B U) pStar) :
    inputDependentRegret A B U f x u T =
      ∑ t ∈ Finset.range T, f t (x t, u t) - ∑ t ∈ Finset.range T, f t pStar :=
  by rw [inputDependentRegret_def, sInf_image_eq_of_isMinOn hpStar hmin]

/-- Nonemptiness of `augmentedSteadyStateSet A B U`. -/
theorem augmentedSteadyStateSet_nonempty {A : Matrix (Fin N) (Fin N) ℝ}
    (B : Matrix (Fin N) (Fin M) ℝ) {U : Set (EuclideanSpace ℝ (Fin M))} (hA : IsUnit (1 - A))
    (hU : U.Nonempty) : (augmentedSteadyStateSet A B U).Nonempty := by
  rw [augmentedSteadyStateSet_eq_image B U hA]; exact hU.image _

/-- Compactness of `augmentedSteadyStateSet A B U` when `1 - A` is invertible and `U` is closed
and bounded. -/
theorem augmentedSteadyStateSet_isCompact {A : Matrix (Fin N) (Fin N) ℝ}
    (B : Matrix (Fin N) (Fin M) ℝ) {U : Set (EuclideanSpace ℝ (Fin M))} (hA : IsUnit (1 - A))
    (hU_closed : IsClosed U) (hU_bdd : Bornology.IsBounded U) :
    IsCompact (augmentedSteadyStateSet A B U) := by
  rw [augmentedSteadyStateSet_eq_image B U hA]
  exact (Metric.isCompact_of_isClosed_isBounded hU_closed hU_bdd).image (by fun_prop)

/-- Existence of a cumulative-cost minimizer in `augmentedSteadyStateSet A B U`. -/
theorem exists_isMinOn_augmentedSteadyStateSet {A : Matrix (Fin N) (Fin N) ℝ}
    (B : Matrix (Fin N) (Fin M) ℝ) {U : Set (EuclideanSpace ℝ (Fin M))} (hA : IsUnit (1 - A))
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_bdd : Bornology.IsBounded U)
    {f : ℕ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) → ℝ}
    (hf : ∀ t, Continuous (f t)) (T : ℕ) :
    ∃ pStar ∈ augmentedSteadyStateSet A B U,
      IsMinOn (fun p ↦ ∑ t ∈ Finset.range T, f t p) (augmentedSteadyStateSet A B U) pStar :=
  (augmentedSteadyStateSet_isCompact B hA hU_closed hU_bdd).exists_isMinOn
    (augmentedSteadyStateSet_nonempty B hA hU_ne) (continuous_range_sum f hf T).continuousOn

/-- Pointwise comparator lower bound for `inputDependentRegret`. -/
theorem le_inputDependentRegret {A : Matrix (Fin N) (Fin N) ℝ} (B : Matrix (Fin N) (Fin M) ℝ)
    {U : Set (EuclideanSpace ℝ (Fin M))} (hA : IsUnit (1 - A)) (hU_closed : IsClosed U)
    (hU_bdd : Bornology.IsBounded U)
    {f : ℕ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) → ℝ}
    (hf : ∀ t, Continuous (f t)) (x : ℕ → EuclideanSpace ℝ (Fin N))
    (u : ℕ → EuclideanSpace ℝ (Fin M)) (T : ℕ)
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)}
    (hp : p ∈ augmentedSteadyStateSet A B U) :
    ∑ t ∈ Finset.range T, f t (x t, u t) - ∑ t ∈ Finset.range T, f t p ≤
      inputDependentRegret A B U f x u T :=
  sub_le_sub_left (csInf_le ((augmentedSteadyStateSet_isCompact B hA hU_closed hU_bdd).image
    (continuous_range_sum f hf T)).bddBelow ⟨p, hp, rfl⟩) _

/-- Universal comparator upper bound for `inputDependentRegret`. -/
theorem inputDependentRegret_le_of_forall {A : Matrix (Fin N) (Fin N) ℝ}
    (B : Matrix (Fin N) (Fin M) ℝ) {U : Set (EuclideanSpace ℝ (Fin M))} (hA : IsUnit (1 - A))
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_bdd : Bornology.IsBounded U)
    {f : ℕ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) → ℝ}
    (hf : ∀ t, Continuous (f t)) (x : ℕ → EuclideanSpace ℝ (Fin N))
    (u : ℕ → EuclideanSpace ℝ (Fin M)) (T : ℕ) {R : ℝ}
    (hR : ∀ p ∈ augmentedSteadyStateSet A B U,
      ∑ t ∈ Finset.range T, f t (x t, u t) - ∑ t ∈ Finset.range T, f t p ≤ R) :
    inputDependentRegret A B U f x u T ≤ R := by
  obtain ⟨pStar, hpStar, hmin⟩ :=
    exists_isMinOn_augmentedSteadyStateSet B hA hU_ne hU_closed hU_bdd hf T
  rw [inputDependentRegret_eq_sub_of_isMinOn x u T hpStar hmin]; exact hR pStar hpStar

end InputDependentCosts

/-! ### Non-Vacuity Witness on a Disturbed 2-State LTI System -/

section Witnesses

private lemma hasGradientAt_neg_inner_fin2 (c x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y ↦ -⟪c, y⟫_ℝ) (-c) x := by
  rw [hasGradientAt_iff_hasFDerivAt, show (fun y ↦ -⟪c, y⟫_ℝ) =
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (-c) from
    by ext y; simp [InnerProductSpace.toDual_apply_apply]]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (-c)).hasFDerivAt

/-- Non-vacuity witness on a concrete 2-state, 1-input strongly stable LTI system with nonzero
disturbance: verifies that the hypotheses of the disturbed regret bound and augmented steady-state
compactness are jointly inhabited and yield a concrete finite-horizon regret bound. -/
theorem disturbed_control_nonvacuity_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![(1 : ℝ); 0]
    let U : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let W : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 (1 / 2)
    let x₁ : EuclideanSpace ℝ (Fin 2) := 0
    let z₀ : EuclideanSpace ℝ (Fin 2) := 0
    let w : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 (1 / 4 : ℝ)
    let c : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ -⟪c, x⟫_ℝ
    let κ : ℝ := 1
    let γ : ℝ := 1 / 2
    let D : ℝ := biboBound κ γ B x₁ U W
    let L : ℝ := 1
    let T : ℕ := 4
    let η : ℝ := 2 * γ / (L * Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)))
    Matrix.IsStrongStable A κ γ ∧ w 0 ≠ 0 ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ W ∧
      IsCompact (augmentedSteadyStateSet A B U) ∧
      constantInputRegret A B U x₁ w f (olcDisturbedState A B U x₁ w f η z₀) T ≤
        (2 * L * D ^ 2 / γ) * (Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)) + 2 * κ) := by
  intro A B U W x₁ z₀ w c f κ γ D L T η
  have hAnorm : ‖A‖ ≤ 1 - γ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num [γ]) fun x ↦ ?_
    rw [show Matrix.toEuclideanCLM (𝕜 := ℝ) A x = (1 / 2 : ℝ) • x from
      by ext i; fin_cases i <;> simp [A], norm_smul, Real.norm_of_nonneg (by norm_num)]
    norm_num [γ]
  have hA := Matrix.isStrongStable_of_l2_opNorm_le
    (le_refl 1) (by norm_num [γ]) (by norm_num [γ]) hAnorm
  have hU_bdd : Bornology.IsBounded U := Metric.isBounded_closedBall
  have hD_ge_one : 1 ≤ D := by
    let u₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    have h1 : (1 : ℝ) ≤ ‖B‖ := by
      have hle := norm_mulEuclidean_le B u₀
      rw [show mulEuclidean B u₀ = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) from
        by ext i; fin_cases i <;> simp [B, u₀]] at hle; simpa [u₀] using hle
    have hsU : 1 ≤ sSup (norm '' U) := le_csSup
      (let ⟨C, hC⟩ := hU_bdd.exists_norm_le; ⟨C, by rintro _ ⟨u, hu, rfl⟩; exact hC u hu⟩)
      ⟨u₀, by simp [U, u₀], by simp [u₀]⟩
    have hsW : 0 ≤ sSup (norm '' W) :=
      Real.sSup_nonneg (by rintro _ ⟨v, _, rfl⟩; exact norm_nonneg v)
    have hprod : 1 ≤ ‖B‖ * sSup (norm '' U) := by nlinarith [norm_nonneg B]
    dsimp [D]; rw [biboBound_def]; simp only [x₁, norm_zero, mul_zero, zero_add, κ, γ]; linarith
  dsimp only [D, κ, W] at hD_ge_one
  refine ⟨hA, fun h0 ↦ (by
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; norm_num [w] at hc),
    by simp [W],
    augmentedSteadyStateSet_isCompact B hA.isUnit_one_sub Metric.isClosed_closedBall hU_bdd,
    thm2_disturbed_regret_bound B hA ⟨0, by simp⟩ Metric.isClosed_closedBall
      (convex_closedBall 0 1) hU_bdd ⟨0, by simp⟩ x₁
      ((mem_steadyStateSet_iff A B U z₀).mpr ⟨0, by simp [U], by
        rw [show z₀ = 0 from rfl, map_zero, map_zero, add_zero]⟩)
      (fun u' w' hu' hw' t ↦
        norm_disturbedTraj_le_biboBound B x₁ hA hU_bdd Metric.isBounded_closedBall hu' hw' t)
      (fun _ ↦ ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
        simp only [inner_add_right, inner_smul_right, smul_eq_mul]; linarith⟩)
      (fun _ x ↦ (hasGradientAt_neg_inner_fin2 c x).differentiableAt) (by norm_num [L])
      (fun _ y _ ↦ by
        rw [(hasGradientAt_neg_inner_fin2 c y).gradient, norm_neg, show ‖c‖ = 1 by simp [c]]
        dsimp [L]; rw [one_mul]; exact hD_ge_one)
      (fun _ ↦ by rw [Metric.mem_closedBall, dist_zero_right]; simp [w]; norm_num) T⟩

end Witnesses

end Papers.arxiv_2504_16581
