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
# Disturbance-Free Online Linear Control (OLC) and Regret Analysis

This module formalizes the disturbance-free online linear control algorithm, target-drift and
tracking-error bounds, and `O(√T)` steady-state and constant-input regret guarantees from Hebbar
and Langbort (`arXiv:2504.16581`):

1. **Complex Neumann series**: `isUnit_one_sub_complex` and `neumann_series_complex` for complex
   square matrices with spectral radius strictly less than `1`.
2. **Disturbance-free OLC algorithm**: canonical state, target, and control sequences
   (`olcUndisturbedState`, `olcUndisturbedTarget`, `olcUndisturbedInput`), their recursive and
   feasibility APIs, and the general execution predicate `IsOlcUndisturbedRun` together with
   `isOlcUndisturbedRun_canonical`.
3. **Target drift and tracking error bounds**: projected-OGD identification
   `IsOlcUndisturbedRun.target_eq_ogdTraj`, feasibility `IsOlcUndisturbedRun.target_mem`, trajectory
   identification `IsOlcUndisturbedRun.state_eq_undisturbedTraj`, the multi-step target drift bound
   `olc_target_diff_le`, exact tracking-error expansions (`olc_tracking_error_eq`,
   `olc_tracking_error_paper_eq`), and exponential plus arithmetic-geometric tracking-error bounds
   (`olc_tracking_error_norm_le`, `olc_tracking_error_paper_norm_le`).
4. **Undisturbed regret bounds**: `O(√T)` steady-state regret bounds for arbitrary valid runs
   (`thm1_undisturbed_regret_bound_of_run`) and for canonical OLC trajectories
   (`thm1_undisturbed_regret_bound`), as well as the corresponding disturbance-free constant-input
   regret bounds (`thm1_undisturbed_constant_input_regret_bound_of_run`,
   `thm1_undisturbed_constant_input_regret_bound`).

## Main declarations

- `Papers.arxiv_2504_16581.isUnit_one_sub_complex`,
  `Papers.arxiv_2504_16581.neumann_series_complex`.
- `Papers.arxiv_2504_16581.olcUndisturbedState`,
  `Papers.arxiv_2504_16581.olcUndisturbedTarget`,
  `Papers.arxiv_2504_16581.olcUndisturbedInput`,
  `Papers.arxiv_2504_16581.olcUndisturbedState_zero`,
  `Papers.arxiv_2504_16581.olcUndisturbedState_succ`,
  `Papers.arxiv_2504_16581.olcUndisturbedTarget_zero`,
  `Papers.arxiv_2504_16581.olcUndisturbedTarget_succ`,
  `Papers.arxiv_2504_16581.olcUndisturbedInput_def`,
  `Papers.arxiv_2504_16581.olcUndisturbedTarget_mem`,
  `Papers.arxiv_2504_16581.olcUndisturbedInput_mem`,
  `Papers.arxiv_2504_16581.mulEuclidean_olcUndisturbedInput`,
  `Papers.arxiv_2504_16581.olcUndisturbedState_eq_undisturbedTraj`.
- `Papers.arxiv_2504_16581.IsOlcUndisturbedRun`,
  `Papers.arxiv_2504_16581.isOlcUndisturbedRun_def`,
  `Papers.arxiv_2504_16581.isOlcUndisturbedRun_iff`,
  `Papers.arxiv_2504_16581.isOlcUndisturbedRun_canonical`.
- `Papers.arxiv_2504_16581.IsOlcUndisturbedRun.target_eq_ogdTraj`,
  `Papers.arxiv_2504_16581.IsOlcUndisturbedRun.target_mem`,
  `Papers.arxiv_2504_16581.IsOlcUndisturbedRun.state_eq_undisturbedTraj`,
  `Papers.arxiv_2504_16581.olc_target_diff_le`,
  `Papers.arxiv_2504_16581.olc_tracking_error_eq`,
  `Papers.arxiv_2504_16581.olc_tracking_error_paper_eq`,
  `Papers.arxiv_2504_16581.olc_tracking_error_norm_le`,
  `Papers.arxiv_2504_16581.olc_tracking_error_paper_norm_le`.
- `Papers.arxiv_2504_16581.thm1_undisturbed_regret_bound_of_run`,
  `Papers.arxiv_2504_16581.thm1_undisturbed_regret_bound`,
  `Papers.arxiv_2504_16581.thm1_undisturbed_constant_input_regret_bound_of_run`,
  `Papers.arxiv_2504_16581.thm1_undisturbed_constant_input_regret_bound`.

## Source correspondence

Corresponds to `root.tex` (`\label{sec:undisturbed_sec}` and
`\label{app:proofs}`), with `1`-indexed source time steps `t = 1, ..., T` and initial target
`z_1` represented as `0`-indexed Lean sequences with `x 0 = x₁` and `z 0 = z₀`:
- `\label{alg:OLC}`: `olcUndisturbedState`, `olcUndisturbedTarget`, `olcUndisturbedInput`,
  `IsOlcUndisturbedRun`, `isOlcUndisturbedRun_canonical`.
- `\label{lem:neumann}`: `isUnit_one_sub_complex`, `neumann_series_complex`.
- `\label{lem:diff-z}`: `olc_target_diff_le`.
- `\label{thm:undist_regret_bound}`: `olc_tracking_error_eq`, `olc_tracking_error_paper_eq`,
  `olc_tracking_error_norm_le`, `olc_tracking_error_paper_norm_le`,
  `thm1_undisturbed_regret_bound_of_run`, `thm1_undisturbed_regret_bound`.

## Formalization Notes

- In `\label{lem:diff-z}` of `root.tex`, the displayed statement omits the uniform state-bound
  factor `D` (writing `\|z^{t+\tau} - z^t\| \leq \eta \tau L`), whereas its proof and the
  subsequent tracking-error derivation use `(τ : ℝ) * |η| * (L * D)`; formalized in
  `olc_target_diff_le` with the repaired bound `(τ : ℝ) * |η| * (L * D)`.
-/

public section

open Filter
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2504_16581

/-! ### Complex Neumann Series -/

section NeumannSeries

/-- Invertibility of `1 - A` for any complex square matrix `A : Matrix (Fin n) (Fin n) ℂ`
with `spectralRadius ℂ A < 1`. -/
theorem isUnit_one_sub_complex {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hρ : spectralRadius ℂ A < 1) :
    IsUnit (1 - A) :=
  Matrix.isUnit_one_sub_of_spectralRadius_lt_one A hρ

/-- **Complex Neumann Series**: if `A : Matrix (Fin n) (Fin n) ℂ` satisfies
`spectralRadius ℂ A < 1`, then `∑' k : ℕ, A ^ k = (1 - A)⁻¹`. -/
theorem neumann_series_complex {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hρ : spectralRadius ℂ A < 1) :
    ∑' k : ℕ, A ^ k = (1 - A)⁻¹ := by
  have hs : Summable (fun k : ℕ ↦ A ^ k) :=
    Matrix.summable_pow_of_spectralRadius_lt_one A hρ
  have hu : IsUnit (1 - A) :=
    Matrix.isUnit_one_sub_of_spectralRadius_lt_one A hρ
  obtain ⟨unitA, hunitA⟩ := hu
  have hdet : IsUnit (1 - A).det := by
    rw [← hunitA]
    exact Matrix.isUnit_det_of_right_inverse unitA.mul_inv
  have hS : ∑' k : ℕ, A ^ k = 1 + A * ∑' k : ℕ, A ^ k := by
    conv_lhs => rw [hs.tsum_eq_zero_add, pow_zero]
    congr 1
    simp_rw [pow_succ']
    exact (hs.hasSum.mul_left A).tsum_eq
  have hmul : (1 - A) * ∑' k : ℕ, A ^ k = 1 := by
    rw [sub_mul, one_mul]
    nth_rw 1 [hS]
    abel
  calc ∑' k : ℕ, A ^ k
      = 1 * ∑' k : ℕ, A ^ k := (one_mul _).symm
    _ = ((1 - A)⁻¹ * (1 - A)) * ∑' k : ℕ, A ^ k := by
        rw [Matrix.nonsing_inv_mul (1 - A) hdet]
    _ = (1 - A)⁻¹ * ((1 - A) * ∑' k : ℕ, A ^ k) := mul_assoc _ _ _
    _ = (1 - A)⁻¹ := by rw [hmul, mul_one]

end NeumannSeries

/-! ### Disturbance-Free Online Linear Control Algorithm -/

section Algorithm

private noncomputable def olcUndisturbedPair {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (U : Set (EuclideanSpace ℝ (Fin M)))
    (x₁ : EuclideanSpace ℝ (Fin N)) (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (η : ℝ) (z₀ : EuclideanSpace ℝ (Fin N)) :
    ℕ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)
  | 0 => (x₁, z₀)
  | t + 1 =>
      let p := olcUndisturbedPair A B U x₁ f η z₀ t
      (mulEuclidean A p.1 + mulEuclidean B (steadyStateInput A B U p.2),
        Optimization.metricProj (steadyStateSet A B U) (p.2 - η • gradient (f t) p.1))

/-- State trajectory `x t` generated by the disturbance-free online linear control (OLC)
algorithm starting from initial state `x₁` and initial target `z₀` under step size `η`. -/
noncomputable def olcUndisturbedState {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (U : Set (EuclideanSpace ℝ (Fin M)))
    (x₁ : EuclideanSpace ℝ (Fin N)) (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (η : ℝ) (z₀ : EuclideanSpace ℝ (Fin N)) (t : ℕ) : EuclideanSpace ℝ (Fin N) :=
  (olcUndisturbedPair A B U x₁ f η z₀ t).1

/-- Target state trajectory `z t` generated by projected online gradient descent onto
`steadyStateSet A B U` in the disturbance-free OLC algorithm. -/
noncomputable def olcUndisturbedTarget {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (U : Set (EuclideanSpace ℝ (Fin M)))
    (x₁ : EuclideanSpace ℝ (Fin N)) (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (η : ℝ) (z₀ : EuclideanSpace ℝ (Fin N)) (t : ℕ) : EuclideanSpace ℝ (Fin N) :=
  (olcUndisturbedPair A B U x₁ f η z₀ t).2

/-- Control input `u t = steadyStateInput A B U (olcUndisturbedTarget A B U x₁ f η z₀ t)`
selected at time `t` by the disturbance-free OLC algorithm. -/
@[expose] noncomputable def olcUndisturbedInput {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (U : Set (EuclideanSpace ℝ (Fin M)))
    (x₁ : EuclideanSpace ℝ (Fin N)) (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (η : ℝ) (z₀ : EuclideanSpace ℝ (Fin N)) (t : ℕ) : EuclideanSpace ℝ (Fin M) :=
  steadyStateInput A B U (olcUndisturbedTarget A B U x₁ f η z₀ t)

/-- Initial state `olcUndisturbedState A B U x₁ f η z₀ 0 = x₁`. -/
@[simp, grind =]
theorem olcUndisturbedState_zero {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (U : Set (EuclideanSpace ℝ (Fin M)))
    (x₁ : EuclideanSpace ℝ (Fin N)) (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (η : ℝ) (z₀ : EuclideanSpace ℝ (Fin N)) :
    olcUndisturbedState A B U x₁ f η z₀ 0 = x₁ := by rfl

/-- One-step state update for `olcUndisturbedState`. -/
@[simp, grind =]
theorem olcUndisturbedState_succ {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (U : Set (EuclideanSpace ℝ (Fin M)))
    (x₁ : EuclideanSpace ℝ (Fin N)) (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (η : ℝ) (z₀ : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    olcUndisturbedState A B U x₁ f η z₀ (t + 1) =
      mulEuclidean A (olcUndisturbedState A B U x₁ f η z₀ t) +
        mulEuclidean B (olcUndisturbedInput A B U x₁ f η z₀ t) := by rfl

/-- Initial target state `olcUndisturbedTarget A B U x₁ f η z₀ 0 = z₀`. -/
@[simp, grind =]
theorem olcUndisturbedTarget_zero {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (U : Set (EuclideanSpace ℝ (Fin M)))
    (x₁ : EuclideanSpace ℝ (Fin N)) (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (η : ℝ) (z₀ : EuclideanSpace ℝ (Fin N)) :
    olcUndisturbedTarget A B U x₁ f η z₀ 0 = z₀ := by rfl

/-- One-step projected gradient update for `olcUndisturbedTarget`. -/
@[simp, grind =]
theorem olcUndisturbedTarget_succ {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (U : Set (EuclideanSpace ℝ (Fin M)))
    (x₁ : EuclideanSpace ℝ (Fin N)) (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (η : ℝ) (z₀ : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    olcUndisturbedTarget A B U x₁ f η z₀ (t + 1) =
      Optimization.metricProj (steadyStateSet A B U)
        (olcUndisturbedTarget A B U x₁ f η z₀ t -
          η • gradient (f t) (olcUndisturbedState A B U x₁ f η z₀ t)) := by rfl

/-- Definitional unfolding of `olcUndisturbedInput`. -/
theorem olcUndisturbedInput_def {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (U : Set (EuclideanSpace ℝ (Fin M)))
    (x₁ : EuclideanSpace ℝ (Fin N)) (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (η : ℝ) (z₀ : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    olcUndisturbedInput A B U x₁ f η z₀ t =
      steadyStateInput A B U (olcUndisturbedTarget A B U x₁ f η z₀ t) := rfl

/-- Feasibility of the target sequence: `olcUndisturbedTarget A B U x₁ f η z₀ t` remains in
`steadyStateSet A B U` for all `t : ℕ`. -/
theorem olcUndisturbedTarget_mem {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))}
    (hA : IsUnit (1 - A)) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (hU_bdd : Bornology.IsBounded U) (x₁ : EuclideanSpace ℝ (Fin N))
    (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (η : ℝ)
    {z₀ : EuclideanSpace ℝ (Fin N)} (hz₀ : z₀ ∈ steadyStateSet A B U) (t : ℕ) :
    olcUndisturbedTarget A B U x₁ f η z₀ t ∈ steadyStateSet A B U := by
  induction t with
  | zero => exact hz₀
  | succ t _ =>
    rw [olcUndisturbedTarget_succ]
    exact Optimization.metricProj_mem ⟨z₀, hz₀⟩
      (steadyStateSet_isClosed B hA hU_closed hU_bdd) (steadyStateSet_convex A B hU_conv) _

/-- Feasibility of the control inputs: `olcUndisturbedInput A B U x₁ f η z₀ t ∈ U` for all
`t : ℕ`. -/
theorem olcUndisturbedInput_mem {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))}
    (hA : IsUnit (1 - A)) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (hU_bdd : Bornology.IsBounded U) (x₁ : EuclideanSpace ℝ (Fin N))
    (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (η : ℝ)
    {z₀ : EuclideanSpace ℝ (Fin N)} (hz₀ : z₀ ∈ steadyStateSet A B U) (t : ℕ) :
    olcUndisturbedInput A B U x₁ f η z₀ t ∈ U :=
  steadyStateInput_mem (olcUndisturbedTarget_mem hA hU_closed hU_conv hU_bdd x₁ f η hz₀ t)

/-- Steady-state input relation `B (u t) = (I - A) (z t)` for the canonical OLC sequence. -/
theorem mulEuclidean_olcUndisturbedInput {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))}
    (hA : IsUnit (1 - A)) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (hU_bdd : Bornology.IsBounded U) (x₁ : EuclideanSpace ℝ (Fin N))
    (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (η : ℝ)
    {z₀ : EuclideanSpace ℝ (Fin N)} (hz₀ : z₀ ∈ steadyStateSet A B U) (t : ℕ) :
    mulEuclidean B (olcUndisturbedInput A B U x₁ f η z₀ t) =
      mulEuclidean (1 - A) (olcUndisturbedTarget A B U x₁ f η z₀ t) :=
  mulEuclidean_steadyStateInput
    (olcUndisturbedTarget_mem hA hU_closed hU_conv hU_bdd x₁ f η hz₀ t)

/-- Identification of `olcUndisturbedState` with `undisturbedTraj` driven by
`olcUndisturbedInput`. -/
theorem olcUndisturbedState_eq_undisturbedTraj {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (U : Set (EuclideanSpace ℝ (Fin M)))
    (x₁ : EuclideanSpace ℝ (Fin N)) (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (η : ℝ) (z₀ : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    olcUndisturbedState A B U x₁ f η z₀ t =
      undisturbedTraj A B x₁ (olcUndisturbedInput A B U x₁ f η z₀) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [olcUndisturbedState_succ, undisturbedTraj_succ, ih]

/-- Predicate characterizing any valid execution `(u, x, z)` of Algorithm 1 (`alg:OLC`) on the
disturbance-free LTI system `(A, B)` with input set `U`, initial state `x₁`, initial target
`z₀`, cost sequence `f`, and step size `η`. -/
@[expose] def IsOlcUndisturbedRun {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (U : Set (EuclideanSpace ℝ (Fin M)))
    (x₁ : EuclideanSpace ℝ (Fin N)) (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (η : ℝ) (z₀ : EuclideanSpace ℝ (Fin N))
    (u : ℕ → EuclideanSpace ℝ (Fin M))
    (x z : ℕ → EuclideanSpace ℝ (Fin N)) : Prop :=
  x 0 = x₁ ∧ z 0 = z₀ ∧
    (∀ t, u t ∈ U ∧ mulEuclidean B (u t) = mulEuclidean (1 - A) (z t)) ∧
    (∀ t, x (t + 1) = mulEuclidean A (x t) + mulEuclidean B (u t)) ∧
    (∀ t, z (t + 1) = Optimization.metricProj (steadyStateSet A B U)
      (z t - η • gradient (f t) (x t)))

/-- Definitional unfolding of `IsOlcUndisturbedRun`. -/
theorem isOlcUndisturbedRun_def {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (U : Set (EuclideanSpace ℝ (Fin M)))
    (x₁ : EuclideanSpace ℝ (Fin N)) (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (η : ℝ) (z₀ : EuclideanSpace ℝ (Fin N))
    (u : ℕ → EuclideanSpace ℝ (Fin M))
    (x z : ℕ → EuclideanSpace ℝ (Fin N)) :
    IsOlcUndisturbedRun A B U x₁ f η z₀ u x z =
      (x 0 = x₁ ∧ z 0 = z₀ ∧
        (∀ t, u t ∈ U ∧ mulEuclidean B (u t) = mulEuclidean (1 - A) (z t)) ∧
        (∀ t, x (t + 1) = mulEuclidean A (x t) + mulEuclidean B (u t)) ∧
        (∀ t, z (t + 1) = Optimization.metricProj (steadyStateSet A B U)
          (z t - η • gradient (f t) (x t)))) := rfl

/-- Characterization of `IsOlcUndisturbedRun` by its five defining trajectory conditions. -/
theorem isOlcUndisturbedRun_iff {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (U : Set (EuclideanSpace ℝ (Fin M)))
    (x₁ : EuclideanSpace ℝ (Fin N)) (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (η : ℝ) (z₀ : EuclideanSpace ℝ (Fin N))
    (u : ℕ → EuclideanSpace ℝ (Fin M))
    (x z : ℕ → EuclideanSpace ℝ (Fin N)) :
    IsOlcUndisturbedRun A B U x₁ f η z₀ u x z ↔
      x 0 = x₁ ∧ z 0 = z₀ ∧
        (∀ t, u t ∈ U ∧ mulEuclidean B (u t) = mulEuclidean (1 - A) (z t)) ∧
        (∀ t, x (t + 1) = mulEuclidean A (x t) + mulEuclidean B (u t)) ∧
        (∀ t, z (t + 1) = Optimization.metricProj (steadyStateSet A B U)
          (z t - η • gradient (f t) (x t))) := Iff.rfl

/-- The canonical OLC triple `(olcUndisturbedInput, olcUndisturbedState, olcUndisturbedTarget)`
satisfies `IsOlcUndisturbedRun` whenever `1 - A` is invertible, `U` is nonempty, closed, convex,
and bounded, and `z₀ ∈ steadyStateSet A B U`. -/
theorem isOlcUndisturbedRun_canonical {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))}
    (hA : IsUnit (1 - A)) (hU_ne : U.Nonempty) (hU_closed : IsClosed U)
    (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U)
    (x₁ : EuclideanSpace ℝ (Fin N)) (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (η : ℝ) {z₀ : EuclideanSpace ℝ (Fin N)} (hz₀ : z₀ ∈ steadyStateSet A B U) :
    IsOlcUndisturbedRun A B U x₁ f η z₀
      (olcUndisturbedInput A B U x₁ f η z₀)
      (olcUndisturbedState A B U x₁ f η z₀)
      (olcUndisturbedTarget A B U x₁ f η z₀) := by
  have htarget : ∀ t, olcUndisturbedTarget A B U x₁ f η z₀ t ∈ steadyStateSet A B U := by
    intro t
    induction t with
    | zero => exact hz₀
    | succ t _ =>
      rw [olcUndisturbedTarget_succ]
      exact Optimization.metricProj_mem (steadyStateSet_nonempty B hA hU_ne)
        (steadyStateSet_isClosed B hA hU_closed hU_bdd) (steadyStateSet_convex A B hU_conv) _
  exact ⟨rfl, rfl, fun t ↦ ⟨steadyStateInput_mem (htarget t),
    mulEuclidean_steadyStateInput (htarget t)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

end Algorithm

/-! ### Target Drift and Tracking Error Bounds -/

section TrackingError

/-- Target trajectory of any valid OLC execution coincides with projected OGD
`Optimization.ogdTraj` onto `steadyStateSet A B U`. -/
theorem IsOlcUndisturbedRun.target_eq_ogdTraj {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))}
    {x₁ : EuclideanSpace ℝ (Fin N)} {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {η : ℝ} {z₀ : EuclideanSpace ℝ (Fin N)}
    {u : ℕ → EuclideanSpace ℝ (Fin M)} {x z : ℕ → EuclideanSpace ℝ (Fin N)}
    (hrun : IsOlcUndisturbedRun A B U x₁ f η z₀ u x z) :
    z = Optimization.ogdTraj (steadyStateSet A B U) η z₀ (fun s ↦ gradient (f s) (x s)) := by
  funext t
  induction t with
  | zero => rw [hrun.2.1, Optimization.ogdTraj_zero]
  | succ t ih => rw [hrun.2.2.2.2 t, Optimization.ogdTraj_succ, ih]

/-- Every target iterate `z t` of a valid OLC execution lies in `steadyStateSet A B U`. -/
theorem IsOlcUndisturbedRun.target_mem {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))}
    {x₁ : EuclideanSpace ℝ (Fin N)} {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {η : ℝ} {z₀ : EuclideanSpace ℝ (Fin N)}
    {u : ℕ → EuclideanSpace ℝ (Fin M)} {x z : ℕ → EuclideanSpace ℝ (Fin N)}
    (hrun : IsOlcUndisturbedRun A B U x₁ f η z₀ u x z)
    (hA : IsUnit (1 - A)) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (hU_bdd : Bornology.IsBounded U) (hz₀ : z₀ ∈ steadyStateSet A B U) (t : ℕ) :
    z t ∈ steadyStateSet A B U := by
  rw [hrun.target_eq_ogdTraj]
  exact Optimization.ogdTraj_mem (steadyStateSet_isClosed B hA hU_closed hU_bdd)
    (steadyStateSet_convex A B hU_conv) η hz₀ _ t

/-- The state trajectory `x` of any valid OLC execution equals `undisturbedTraj A B x₁ u`. -/
theorem IsOlcUndisturbedRun.state_eq_undisturbedTraj {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))}
    {x₁ : EuclideanSpace ℝ (Fin N)} {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {η : ℝ} {z₀ : EuclideanSpace ℝ (Fin N)}
    {u : ℕ → EuclideanSpace ℝ (Fin M)} {x z : ℕ → EuclideanSpace ℝ (Fin N)}
    (hrun : IsOlcUndisturbedRun A B U x₁ f η z₀ u x z) (t : ℕ) :
    x t = undisturbedTraj A B x₁ u t := by
  induction t with
  | zero => rw [hrun.1, undisturbedTraj_zero]
  | succ t ih => rw [hrun.2.2.2.1 t, undisturbedTraj_succ, ih]

private lemma IsOlcUndisturbedRun.norm_state_le {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))}
    {x₁ : EuclideanSpace ℝ (Fin N)} {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {η : ℝ} {z₀ : EuclideanSpace ℝ (Fin N)}
    {u : ℕ → EuclideanSpace ℝ (Fin M)} {x z : ℕ → EuclideanSpace ℝ (Fin N)}
    (hrun : IsOlcUndisturbedRun A B U x₁ f η z₀ u x z) {D : ℝ}
    (hD : ∀ u' : ℕ → EuclideanSpace ℝ (Fin M), (∀ t, u' t ∈ U) →
      ∀ t, ‖undisturbedTraj A B x₁ u' t‖ ≤ D) (t : ℕ) :
    ‖x t‖ ≤ D := by
  rw [hrun.state_eq_undisturbedTraj t]
  exact hD u (fun s ↦ (hrun.2.2.1 s).1) t

/-- Multi-step target drift bound: for any valid OLC execution under `(κ, γ)`-strong stability
and uniform state bound `D` and gradient bound `L * D`, consecutive targets satisfy
`‖z (t + τ) - z t‖ ≤ (τ : ℝ) * |η| * (L * D)`. -/
theorem olc_target_diff_le {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))}
    {x₁ : EuclideanSpace ℝ (Fin N)} {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {η : ℝ} {z₀ : EuclideanSpace ℝ (Fin N)}
    {u : ℕ → EuclideanSpace ℝ (Fin M)} {x z : ℕ → EuclideanSpace ℝ (Fin N)}
    (hrun : IsOlcUndisturbedRun A B U x₁ f η z₀ u x z)
    {κ γ D L : ℝ} (hA : Matrix.IsStrongStable A κ γ)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U)
    (hz₀ : z₀ ∈ steadyStateSet A B U)
    (hD : ∀ u' : ℕ → EuclideanSpace ℝ (Fin M), (∀ t, u' t ∈ U) →
      ∀ t, ‖undisturbedTraj A B x₁ u' t‖ ≤ D)
    (hL : 0 ≤ L) (hf_grad : ∀ t y, ‖y‖ ≤ D → ‖gradient (f t) y‖ ≤ L * D)
    (t τ : ℕ) :
    ‖z (t + τ) - z t‖ ≤ (τ : ℝ) * |η| * (L * D) := by
  cases τ with
  | zero =>
    have hx₁ : ‖x₁‖ ≤ D := by simpa [hrun.1] using hrun.norm_state_le hD 0
    have hLD : 0 ≤ L * D := mul_nonneg hL ((norm_nonneg x₁).trans hx₁)
    rw [add_zero, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg 0) (abs_nonneg η)) hLD
  | succ k =>
    have hg : ∀ s < t + (k + 1), ‖gradient (f s) (x s)‖ ≤ L * D :=
      fun s _ ↦ hf_grad s (x s) (hrun.norm_state_le hD s)
    rw [hrun.target_eq_ogdTraj]
    exact Optimization.norm_ogdTraj_add_sub_le
      (steadyStateSet_isClosed B hA.isUnit_one_sub hU_closed hU_bdd)
      (steadyStateSet_convex A B hU_conv) η hz₀ t (k + 1) hg

private lemma IsOlcUndisturbedRun.state_sub_target_succ {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))}
    {x₁ : EuclideanSpace ℝ (Fin N)} {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {η : ℝ} {z₀ : EuclideanSpace ℝ (Fin N)}
    {u : ℕ → EuclideanSpace ℝ (Fin M)} {x z : ℕ → EuclideanSpace ℝ (Fin N)}
    (hrun : IsOlcUndisturbedRun A B U x₁ f η z₀ u x z) (t : ℕ) :
    x (t + 1) - z (t + 1) = mulEuclidean A (x t - z t) + (z t - z (t + 1)) := by
  rw [hrun.2.2.2.1 t, (hrun.2.2.1 t).2, mulEuclidean_sub_matrix, sub_apply,
    mulEuclidean_one, ContinuousLinearMap.id_apply, map_sub]
  abel

/-- Exact tracking-error expansion in terms of initial offset and single-step target increments:
`x t - z t = A ^ t (x₁ - z₀) + ∑ τ ∈ Finset.range t, A ^ τ (z (t - 1 - τ) - z (t - τ))`. -/
theorem olc_tracking_error_eq {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))}
    {x₁ : EuclideanSpace ℝ (Fin N)} {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {η : ℝ} {z₀ : EuclideanSpace ℝ (Fin N)}
    {u : ℕ → EuclideanSpace ℝ (Fin M)} {x z : ℕ → EuclideanSpace ℝ (Fin N)}
    (hrun : IsOlcUndisturbedRun A B U x₁ f η z₀ u x z) (t : ℕ) :
    x t - z t = mulEuclidean (A ^ t) (x₁ - z₀) +
      ∑ τ ∈ Finset.range t, mulEuclidean (A ^ τ) (z (t - 1 - τ) - z (t - τ)) := by
  induction t with
  | zero => simp [hrun.1, hrun.2.1]
  | succ t ih =>
    rw [hrun.state_sub_target_succ t, ih, map_add, map_sum, mulEuclidean_pow_succ,
      ContinuousLinearMap.comp_apply, Finset.sum_range_succ']
    have hshift :
        ∑ τ ∈ Finset.range t, mulEuclidean A (mulEuclidean (A ^ τ) (z (t - 1 - τ) - z (t - τ))) =
          ∑ τ ∈ Finset.range t,
            mulEuclidean (A ^ (τ + 1)) (z (t + 1 - 1 - (τ + 1)) - z (t + 1 - (τ + 1))) := by
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      have hlt : τ < t := Finset.mem_range.mp hτ
      have h1 : t + 1 - 1 - (τ + 1) = t - 1 - τ := by omega
      have h2 : t + 1 - (τ + 1) = t - τ := by omega
      rw [h1, h2, mulEuclidean_pow_succ, ContinuousLinearMap.comp_apply]
    have hzero : z t - z (t + 1) =
        mulEuclidean (A ^ 0) (z (t + 1 - 1 - 0) - z (t + 1 - 0)) := by
      simp
    rw [hshift, hzero]
    abel

/-- Paper-form tracking-error expansion:
`x t - z t = A ^ t (x₁ - z t) + ∑ τ ∈ Finset.range t, A ^ τ (I - A) (z (t - 1 - τ) - z t)`. -/
theorem olc_tracking_error_paper_eq {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))}
    {x₁ : EuclideanSpace ℝ (Fin N)} {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {η : ℝ} {z₀ : EuclideanSpace ℝ (Fin N)}
    {u : ℕ → EuclideanSpace ℝ (Fin M)} {x z : ℕ → EuclideanSpace ℝ (Fin N)}
    (hrun : IsOlcUndisturbedRun A B U x₁ f η z₀ u x z) (t : ℕ) :
    x t - z t = mulEuclidean (A ^ t) (x₁ - z t) +
      ∑ τ ∈ Finset.range t, mulEuclidean (A ^ τ * (1 - A)) (z (t - 1 - τ) - z t) := by
  rw [olc_tracking_error_eq hrun t]
  let g : ℕ → EuclideanSpace ℝ (Fin N) := fun τ ↦ mulEuclidean (A ^ τ) (z (t - τ) - z t)
  have htel :
      ∑ τ ∈ Finset.range t,
          (mulEuclidean (A ^ τ) (z (t - 1 - τ) - z (t - τ)) -
            mulEuclidean (A ^ τ * (1 - A)) (z (t - 1 - τ) - z t)) =
        mulEuclidean (A ^ t) (z₀ - z t) := by
    have hterm : ∀ τ ∈ Finset.range t,
        mulEuclidean (A ^ τ) (z (t - 1 - τ) - z (t - τ)) -
          mulEuclidean (A ^ τ * (1 - A)) (z (t - 1 - τ) - z t) =
        g (τ + 1) - g τ := fun τ hτ ↦ by
      have hlt : τ < t := Finset.mem_range.mp hτ
      have hidx : t - (τ + 1) = t - 1 - τ := by omega
      have hpow_comm : A ^ τ * A = A ^ (τ + 1) := by rw [← pow_succ]
      dsimp only [g]
      rw [hidx, mul_sub, mul_one, hpow_comm, mulEuclidean_sub_matrix, sub_apply,
        map_sub, map_sub, map_sub, map_sub]
      abel
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub g t]
    simp [g, hrun.2.1]
  rw [Finset.sum_sub_distrib, sub_eq_iff_eq_add] at htel
  rw [htel]
  have hinit : mulEuclidean (A ^ t) (x₁ - z₀) + mulEuclidean (A ^ t) (z₀ - z t) =
      mulEuclidean (A ^ t) (x₁ - z t) := by
    rw [← map_add]
    congr 1
    abel
  calc mulEuclidean (A ^ t) (x₁ - z₀) +
        (mulEuclidean (A ^ t) (z₀ - z t) +
          ∑ τ ∈ Finset.range t, mulEuclidean (A ^ τ * (1 - A)) (z (t - 1 - τ) - z t))
      = (mulEuclidean (A ^ t) (x₁ - z₀) + mulEuclidean (A ^ t) (z₀ - z t)) +
          ∑ τ ∈ Finset.range t, mulEuclidean (A ^ τ * (1 - A)) (z (t - 1 - τ) - z t) := by abel
    _ = mulEuclidean (A ^ t) (x₁ - z t) +
          ∑ τ ∈ Finset.range t, mulEuclidean (A ^ τ * (1 - A)) (z (t - 1 - τ) - z t) := by
        rw [hinit]

private lemma sum_one_sub_pow_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (T : ℕ) :
    ∑ t ∈ Finset.range T, (1 - γ) ^ t ≤ 1 / γ := by
  have hgeom : Summable (fun t : ℕ ↦ (1 - γ) ^ t) :=
    summable_geometric_of_lt_one (sub_nonneg.mpr hγ1) (sub_lt_self 1 hγ0)
  have hle : ∑ t ∈ Finset.range T, (1 - γ) ^ t ≤ ∑' t : ℕ, (1 - γ) ^ t :=
    hgeom.sum_le_tsum (Finset.range T) fun t _ ↦ pow_nonneg (sub_nonneg.mpr hγ1) t
  have htsum : ∑' t : ℕ, (1 - γ) ^ t = 1 / γ := by
    rw [tsum_geometric_of_lt_one (sub_nonneg.mpr hγ1) (sub_lt_self 1 hγ0),
      sub_sub_cancel, one_div]
  exact hle.trans_eq htsum

private lemma sum_add_one_mul_one_sub_pow_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (T : ℕ) :
    ∑ τ ∈ Finset.range T, ((τ : ℝ) + 1) * (1 - γ) ^ τ ≤ 1 / γ ^ 2 := by
  set r : ℝ := 1 - γ
  have hr0 : 0 ≤ r := sub_nonneg.mpr hγ1
  have hshift : ∑ τ ∈ Finset.range T, ((τ : ℝ) + 1) * r ^ (τ + 1) =
      (∑ τ ∈ Finset.range T, (τ : ℝ) * r ^ τ) + (T : ℝ) * r ^ T := by
    have h1 : ∑ τ ∈ Finset.range (T + 1), (τ : ℝ) * r ^ τ =
        ∑ τ ∈ Finset.range T, ((τ : ℝ) + 1) * r ^ (τ + 1) := by
      rw [Finset.sum_range_succ']
      simp
    have h2 : ∑ τ ∈ Finset.range (T + 1), (τ : ℝ) * r ^ τ =
        (∑ τ ∈ Finset.range T, (τ : ℝ) * r ^ τ) + (T : ℝ) * r ^ T := by
      rw [Finset.sum_range_succ]
    exact h1.symm.trans h2
  have hid : γ * ∑ τ ∈ Finset.range T, ((τ : ℝ) + 1) * r ^ τ =
      (∑ τ ∈ Finset.range T, r ^ τ) - (T : ℝ) * r ^ T := by
    have hγr : γ = 1 - r := by dsimp only [r]; ring
    rw [hγr, Finset.mul_sum]
    have hsplit : ∑ τ ∈ Finset.range T, (1 - r) * (((τ : ℝ) + 1) * r ^ τ) =
        ∑ τ ∈ Finset.range T, ((τ : ℝ) + 1) * r ^ τ -
          ∑ τ ∈ Finset.range T, ((τ : ℝ) + 1) * r ^ (τ + 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      ring
    rw [hsplit, hshift]
    have hdiff : ∑ τ ∈ Finset.range T, ((τ : ℝ) + 1) * r ^ τ -
        ∑ τ ∈ Finset.range T, (τ : ℝ) * r ^ τ = ∑ τ ∈ Finset.range T, r ^ τ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      ring
    linarith
  have hle1 : γ * ∑ τ ∈ Finset.range T, ((τ : ℝ) + 1) * r ^ τ ≤ 1 / γ := by
    have htail : 0 ≤ (T : ℝ) * r ^ T := by positivity
    have hsum_le : ∑ τ ∈ Finset.range T, r ^ τ ≤ 1 / γ := sum_one_sub_pow_le hγ0 hγ1 T
    linarith
  calc ∑ τ ∈ Finset.range T, ((τ : ℝ) + 1) * (1 - γ) ^ τ
      = (γ * ∑ τ ∈ Finset.range T, ((τ : ℝ) + 1) * r ^ τ) / γ := by
          dsimp only [r]
          field_simp [hγ0.ne']
    _ ≤ (1 / γ) / γ := div_le_div_of_nonneg_right hle1 hγ0.le
    _ = 1 / γ ^ 2 := by ring

/-- Geometric tracking-error bound for disturbance-free OLC:
`‖x t - z t‖ ≤ 2 * D * κ * (1 - γ) ^ t + η * κ * L * D / γ`. -/
theorem olc_tracking_error_norm_le {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))}
    {x₁ : EuclideanSpace ℝ (Fin N)} {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {η : ℝ} {z₀ : EuclideanSpace ℝ (Fin N)}
    {u : ℕ → EuclideanSpace ℝ (Fin M)} {x z : ℕ → EuclideanSpace ℝ (Fin N)}
    (hrun : IsOlcUndisturbedRun A B U x₁ f η z₀ u x z)
    {κ γ D L : ℝ} (hA : Matrix.IsStrongStable A κ γ)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U)
    (hz₀ : z₀ ∈ steadyStateSet A B U)
    (hD : ∀ u' : ℕ → EuclideanSpace ℝ (Fin M), (∀ t, u' t ∈ U) →
      ∀ t, ‖undisturbedTraj A B x₁ u' t‖ ≤ D)
    (hL : 0 ≤ L) (hf_grad : ∀ t y, ‖y‖ ≤ D → ‖gradient (f t) y‖ ≤ L * D)
    (hη : 0 ≤ η) (t : ℕ) :
    ‖x t - z t‖ ≤ 2 * D * κ * (1 - γ) ^ t + η * κ * L * D / γ := by
  have hx₁ : ‖x₁‖ ≤ D := by simpa [hrun.1] using hrun.norm_state_le hD 0
  have hz₀_norm : ‖z₀‖ ≤ D := norm_le_of_mem_steadyStateSet hA hD z₀ hz₀
  have hD0 : 0 ≤ D := (norm_nonneg x₁).trans hx₁
  have hκ : 0 ≤ κ := hA.pos_kappa.le
  have hinit : ‖mulEuclidean (A ^ t) (x₁ - z₀)‖ ≤ 2 * D * κ * (1 - γ) ^ t := by
    have hdiff : ‖x₁ - z₀‖ ≤ 2 * D := (norm_sub_le x₁ z₀).trans (by linarith)
    have hpow : 0 ≤ κ * (1 - γ) ^ t :=
      mul_nonneg hκ (pow_nonneg (sub_nonneg.mpr hA.gamma_le_one) t)
    calc ‖mulEuclidean (A ^ t) (x₁ - z₀)‖
        ≤ ‖A ^ t‖ * ‖x₁ - z₀‖ := norm_mulEuclidean_le _ _
      _ ≤ κ * (1 - γ) ^ t * (2 * D) :=
          mul_le_mul (hA.l2_opNorm_pow_le t) hdiff (norm_nonneg _) hpow
      _ = 2 * D * κ * (1 - γ) ^ t := by ring
  have hterm : ∀ τ ∈ Finset.range t,
      ‖mulEuclidean (A ^ τ) (z (t - 1 - τ) - z (t - τ))‖ ≤
        (η * κ * L * D) * (1 - γ) ^ τ := fun τ hτ ↦ by
    have hlt : τ < t := Finset.mem_range.mp hτ
    have hstep_idx : (t - 1 - τ) + 1 = t - τ := by omega
    have hdrift : ‖z (t - 1 - τ) - z (t - τ)‖ ≤ η * (L * D) := by
      have h0 := olc_target_diff_le hrun hA hU_closed hU_conv hU_bdd hz₀ hD hL hf_grad
        (t - 1 - τ) 1
      rw [hstep_idx, norm_sub_rev] at h0
      simpa [abs_of_nonneg hη] using h0
    have hpow : 0 ≤ κ * (1 - γ) ^ τ :=
      mul_nonneg hκ (pow_nonneg (sub_nonneg.mpr hA.gamma_le_one) τ)
    calc ‖mulEuclidean (A ^ τ) (z (t - 1 - τ) - z (t - τ))‖
        ≤ ‖A ^ τ‖ * ‖z (t - 1 - τ) - z (t - τ)‖ := norm_mulEuclidean_le _ _
      _ ≤ κ * (1 - γ) ^ τ * (η * (L * D)) :=
          mul_le_mul (hA.l2_opNorm_pow_le τ) hdrift (norm_nonneg _) hpow
      _ = (η * κ * L * D) * (1 - γ) ^ τ := by ring
  have hcoeff : 0 ≤ η * κ * L * D := by positivity
  have hsum :
      ‖∑ τ ∈ Finset.range t, mulEuclidean (A ^ τ) (z (t - 1 - τ) - z (t - τ))‖ ≤
        η * κ * L * D / γ := by
    calc ‖∑ τ ∈ Finset.range t, mulEuclidean (A ^ τ) (z (t - 1 - τ) - z (t - τ))‖
        ≤ ∑ τ ∈ Finset.range t, (η * κ * L * D) * (1 - γ) ^ τ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ = (η * κ * L * D) * ∑ τ ∈ Finset.range t, (1 - γ) ^ τ := by rw [← Finset.mul_sum]
      _ ≤ (η * κ * L * D) * (1 / γ) :=
          mul_le_mul_of_nonneg_left (sum_one_sub_pow_le hA.pos_gamma hA.gamma_le_one t) hcoeff
      _ = η * κ * L * D / γ := mul_one_div _ _
  rw [olc_tracking_error_eq hrun t]
  exact (norm_add_le _ _).trans (add_le_add hinit hsum)

/-- Paper-form tracking-error bound using the arithmetic-geometric series bound:
`‖x t - z t‖ ≤ 2 * D * κ * (1 - γ) ^ t + 2 * η * κ ^ 2 * L * D / γ ^ 2`. -/
theorem olc_tracking_error_paper_norm_le {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))}
    {x₁ : EuclideanSpace ℝ (Fin N)} {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {η : ℝ} {z₀ : EuclideanSpace ℝ (Fin N)}
    {u : ℕ → EuclideanSpace ℝ (Fin M)} {x z : ℕ → EuclideanSpace ℝ (Fin N)}
    (hrun : IsOlcUndisturbedRun A B U x₁ f η z₀ u x z)
    {κ γ D L : ℝ} (hA : Matrix.IsStrongStable A κ γ)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U)
    (hz₀ : z₀ ∈ steadyStateSet A B U)
    (hD : ∀ u' : ℕ → EuclideanSpace ℝ (Fin M), (∀ t, u' t ∈ U) →
      ∀ t, ‖undisturbedTraj A B x₁ u' t‖ ≤ D)
    (hL : 0 ≤ L) (hf_grad : ∀ t y, ‖y‖ ≤ D → ‖gradient (f t) y‖ ≤ L * D)
    (hη : 0 ≤ η) (t : ℕ) :
    ‖x t - z t‖ ≤ 2 * D * κ * (1 - γ) ^ t + 2 * η * κ ^ 2 * L * D / γ ^ 2 := by
  have hx₁ : ‖x₁‖ ≤ D := by simpa [hrun.1] using hrun.norm_state_le hD 0
  have hzt_mem : z t ∈ steadyStateSet A B U :=
    hrun.target_mem hA.isUnit_one_sub hU_closed hU_conv hU_bdd hz₀ t
  have hzt_norm : ‖z t‖ ≤ D := norm_le_of_mem_steadyStateSet hA hD (z t) hzt_mem
  have hD0 : 0 ≤ D := (norm_nonneg x₁).trans hx₁
  have hκ : 0 ≤ κ := hA.pos_kappa.le
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hA.gamma_le_one
  have hinit : ‖mulEuclidean (A ^ t) (x₁ - z t)‖ ≤ 2 * D * κ * (1 - γ) ^ t := by
    have hdiff : ‖x₁ - z t‖ ≤ 2 * D := (norm_sub_le x₁ (z t)).trans (by linarith)
    have hpow : 0 ≤ κ * (1 - γ) ^ t := mul_nonneg hκ (pow_nonneg h1γ t)
    calc ‖mulEuclidean (A ^ t) (x₁ - z t)‖
        ≤ ‖A ^ t‖ * ‖x₁ - z t‖ := norm_mulEuclidean_le _ _
      _ ≤ κ * (1 - γ) ^ t * (2 * D) :=
          mul_le_mul (hA.l2_opNorm_pow_le t) hdiff (norm_nonneg _) hpow
      _ = 2 * D * κ * (1 - γ) ^ t := by ring
  have hterm : ∀ τ ∈ Finset.range t,
      ‖mulEuclidean (A ^ τ * (1 - A)) (z (t - 1 - τ) - z t)‖ ≤
        (2 * η * κ ^ 2 * L * D) * (((τ : ℝ) + 1) * (1 - γ) ^ τ) := fun τ hτ ↦ by
    have hlt : τ < t := Finset.mem_range.mp hτ
    have hstep_idx : (t - 1 - τ) + (τ + 1) = t := by omega
    have hdrift : ‖z (t - 1 - τ) - z t‖ ≤ ((τ : ℝ) + 1) * η * (L * D) := by
      have h0 := olc_target_diff_le hrun hA hU_closed hU_conv hU_bdd hz₀ hD hL hf_grad
        (t - 1 - τ) (τ + 1)
      rw [hstep_idx, norm_sub_rev] at h0
      simpa [abs_of_nonneg hη, Nat.cast_add, Nat.cast_one] using h0
    have hpow : 0 ≤ κ * (1 - γ) ^ τ := mul_nonneg hκ (pow_nonneg h1γ τ)
    have hmat : ‖A ^ τ * (1 - A)‖ ≤ 2 * κ ^ 2 * (1 - γ) ^ τ := by
      calc ‖A ^ τ * (1 - A)‖
          ≤ ‖A ^ τ‖ * ‖1 - A‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (κ * (1 - γ) ^ τ) * (2 * κ) :=
            mul_le_mul (hA.l2_opNorm_pow_le τ) hA.l2_opNorm_one_sub_le (norm_nonneg _) hpow
        _ = 2 * κ ^ 2 * (1 - γ) ^ τ := by ring
    have hmat_nn : 0 ≤ 2 * κ ^ 2 * (1 - γ) ^ τ := by positivity
    calc ‖mulEuclidean (A ^ τ * (1 - A)) (z (t - 1 - τ) - z t)‖
        ≤ ‖A ^ τ * (1 - A)‖ * ‖z (t - 1 - τ) - z t‖ := norm_mulEuclidean_le _ _
      _ ≤ (2 * κ ^ 2 * (1 - γ) ^ τ) * (((τ : ℝ) + 1) * η * (L * D)) :=
          mul_le_mul hmat hdrift (norm_nonneg _) hmat_nn
      _ = (2 * η * κ ^ 2 * L * D) * (((τ : ℝ) + 1) * (1 - γ) ^ τ) := by ring
  have hcoeff : 0 ≤ 2 * η * κ ^ 2 * L * D := by positivity
  have hsum :
      ‖∑ τ ∈ Finset.range t, mulEuclidean (A ^ τ * (1 - A)) (z (t - 1 - τ) - z t)‖ ≤
        2 * η * κ ^ 2 * L * D / γ ^ 2 := by
    calc ‖∑ τ ∈ Finset.range t, mulEuclidean (A ^ τ * (1 - A)) (z (t - 1 - τ) - z t)‖
        ≤ ∑ τ ∈ Finset.range t, (2 * η * κ ^ 2 * L * D) * (((τ : ℝ) + 1) * (1 - γ) ^ τ) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ = (2 * η * κ ^ 2 * L * D) *
            ∑ τ ∈ Finset.range t, ((τ : ℝ) + 1) * (1 - γ) ^ τ := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * η * κ ^ 2 * L * D) * (1 / γ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (sum_add_one_mul_one_sub_pow_le hA.pos_gamma hA.gamma_le_one t) hcoeff
      _ = 2 * η * κ ^ 2 * L * D / γ ^ 2 := mul_one_div _ _
  rw [olc_tracking_error_paper_eq hrun t]
  exact (norm_add_le _ _).trans (add_le_add hinit hsum)

end TrackingError

/-! ### Undisturbed Regret Bounds -/

section RegretBounds

private lemma olc_undisturbed_regret_le_of_pos {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))} {κ γ D L : ℝ}
    (hA : Matrix.IsStrongStable A κ γ) (hU_ne : U.Nonempty) (hU_closed : IsClosed U)
    (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U)
    (x₁ : EuclideanSpace ℝ (Fin N)) {z₀ : EuclideanSpace ℝ (Fin N)}
    (hz₀ : z₀ ∈ steadyStateSet A B U)
    (hD : ∀ u' : ℕ → EuclideanSpace ℝ (Fin M), (∀ t, u' t ∈ U) →
      ∀ t, ‖undisturbedTraj A B x₁ u' t‖ ≤ D)
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t)) (hf_diff : ∀ t, Differentiable ℝ (f t))
    (hL : 0 ≤ L) (hf_grad : ∀ t y, ‖y‖ ≤ D → ‖gradient (f t) y‖ ≤ L * D)
    {η : ℝ} (hη : 0 < η) (T : ℕ)
    {u : ℕ → EuclideanSpace ℝ (Fin M)} {x z : ℕ → EuclideanSpace ℝ (Fin N)}
    (hrun : IsOlcUndisturbedRun A B U x₁ f η z₀ u x z) :
    steadyStateRegret A B U f x T ≤
      2 * D ^ 2 / η + η * L ^ 2 * D ^ 2 * (T : ℝ) * (1 + 4 * κ ^ 2) / (2 * γ ^ 2) +
        2 * L * D ^ 2 * κ / γ := by
  have hcont : ∀ t, Continuous (f t) := fun t ↦ (hf_diff t).continuous
  refine steadyStateRegret_le_of_forall hA.isUnit_one_sub hU_ne hU_closed hU_bdd hcont x T
    fun xStar hxStar ↦ ?_
  have hx₁ : ‖x₁‖ ≤ D := by simpa [hrun.1] using hrun.norm_state_le hD 0
  have hD0 : 0 ≤ D := (norm_nonneg x₁).trans hx₁
  have hz₀_norm : ‖z₀‖ ≤ D := norm_le_of_mem_steadyStateSet hA hD z₀ hz₀
  have hxStar_norm : ‖xStar‖ ≤ D := norm_le_of_mem_steadyStateSet hA hD xStar hxStar
  have hdiam : ‖z₀ - xStar‖ ≤ 2 * D := (norm_sub_le z₀ xStar).trans (by linarith)
  let g : ℕ → EuclideanSpace ℝ (Fin N) := fun t ↦ gradient (f t) (x t)
  have hg : ∀ t < T, ‖g t‖ ≤ L * D := fun t _ ↦ hf_grad t (x t) (hrun.norm_state_le hD t)
  have hogd :
      ∑ t ∈ Finset.range T, ⟪g t, z t - xStar⟫_ℝ ≤
        (2 * D) ^ 2 / (2 * η) + (η / 2) * (T : ℝ) * (L * D) ^ 2 := by
    rw [hrun.target_eq_ogdTraj]
    exact Optimization.ogd_linear_regret_const_bound_le
      (steadyStateSet_isClosed B hA.isUnit_one_sub hU_closed hU_bdd)
      (steadyStateSet_convex A B hU_conv) hη hxStar hdiam hg
  have htrack_term : ∀ t ∈ Finset.range T,
      ⟪g t, x t - z t⟫_ℝ ≤
        (2 * L * D ^ 2 * κ) * (1 - γ) ^ t + 2 * η * κ ^ 2 * L ^ 2 * D ^ 2 / γ ^ 2 :=
    fun t _ ↦ by
      have hcs : ⟪g t, x t - z t⟫_ℝ ≤ ‖g t‖ * ‖x t - z t‖ := real_inner_le_norm _ _
      have hgt : ‖g t‖ ≤ L * D := hf_grad t (x t) (hrun.norm_state_le hD t)
      have hxt : ‖x t - z t‖ ≤ 2 * D * κ * (1 - γ) ^ t + 2 * η * κ ^ 2 * L * D / γ ^ 2 :=
        olc_tracking_error_paper_norm_le hrun hA hU_closed hU_conv hU_bdd hz₀ hD hL hf_grad
          hη.le t
      have hLD : 0 ≤ L * D := mul_nonneg hL hD0
      calc ⟪g t, x t - z t⟫_ℝ
          ≤ ‖g t‖ * ‖x t - z t‖ := hcs
        _ ≤ (L * D) * (2 * D * κ * (1 - γ) ^ t + 2 * η * κ ^ 2 * L * D / γ ^ 2) :=
            mul_le_mul hgt hxt (norm_nonneg _) hLD
        _ = (2 * L * D ^ 2 * κ) * (1 - γ) ^ t + 2 * η * κ ^ 2 * L ^ 2 * D ^ 2 / γ ^ 2 := by
            ring
  have hκ : 0 ≤ κ := hA.pos_kappa.le
  have hcoeff_track : 0 ≤ 2 * L * D ^ 2 * κ := by positivity
  have htrack :
      ∑ t ∈ Finset.range T, ⟪g t, x t - z t⟫_ℝ ≤
        2 * L * D ^ 2 * κ / γ + 2 * η * κ ^ 2 * L ^ 2 * D ^ 2 * (T : ℝ) / γ ^ 2 := by
    calc ∑ t ∈ Finset.range T, ⟪g t, x t - z t⟫_ℝ
        ≤ ∑ t ∈ Finset.range T,
            ((2 * L * D ^ 2 * κ) * (1 - γ) ^ t + 2 * η * κ ^ 2 * L ^ 2 * D ^ 2 / γ ^ 2) :=
          Finset.sum_le_sum htrack_term
      _ = (2 * L * D ^ 2 * κ) * (∑ t ∈ Finset.range T, (1 - γ) ^ t) +
            (T : ℝ) * (2 * η * κ ^ 2 * L ^ 2 * D ^ 2 / γ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
      _ ≤ (2 * L * D ^ 2 * κ) * (1 / γ) +
            (T : ℝ) * (2 * η * κ ^ 2 * L ^ 2 * D ^ 2 / γ ^ 2) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (sum_one_sub_pow_le hA.pos_gamma hA.gamma_le_one T)
              hcoeff_track)
            le_rfl
      _ = 2 * L * D ^ 2 * κ / γ + 2 * η * κ ^ 2 * L ^ 2 * D ^ 2 * (T : ℝ) / γ ^ 2 := by
          ring
  have hconv_step : ∀ t : ℕ,
      f t (x t) - f t xStar ≤ ⟪g t, z t - xStar⟫_ℝ + ⟪g t, x t - z t⟫_ℝ := fun t ↦ by
    have hsub := (hf_conv t).inner_gradient_sub_le (hf_diff t (x t)) xStar
    have hsplit : xStar - x t = -((z t - xStar) + (x t - z t)) := by abel
    have hgt_eq : gradient (f t) (x t) = g t := rfl
    rw [hgt_eq, hsplit, inner_neg_right, inner_add_right] at hsub
    linarith
  have htotal :
      ∑ t ∈ Finset.range T, f t (x t) - ∑ t ∈ Finset.range T, f t xStar ≤
        ((2 * D) ^ 2 / (2 * η) + (η / 2) * (T : ℝ) * (L * D) ^ 2) +
          (2 * L * D ^ 2 * κ / γ + 2 * η * κ ^ 2 * L ^ 2 * D ^ 2 * (T : ℝ) / γ ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ t ∈ Finset.range T, (f t (x t) - f t xStar)
        ≤ ∑ t ∈ Finset.range T, (⟪g t, z t - xStar⟫_ℝ + ⟪g t, x t - z t⟫_ℝ) :=
          Finset.sum_le_sum fun t _ ↦ hconv_step t
      _ = (∑ t ∈ Finset.range T, ⟪g t, z t - xStar⟫_ℝ) +
            ∑ t ∈ Finset.range T, ⟪g t, x t - z t⟫_ℝ := Finset.sum_add_distrib
      _ ≤ ((2 * D) ^ 2 / (2 * η) + (η / 2) * (T : ℝ) * (L * D) ^ 2) +
            (2 * L * D ^ 2 * κ / γ + 2 * η * κ ^ 2 * L ^ 2 * D ^ 2 * (T : ℝ) / γ ^ 2) :=
          add_le_add hogd htrack
  have hγ_ne : γ ≠ 0 := hA.pos_gamma.ne'
  have hγ_sq : γ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ hA.pos_gamma.le hA.gamma_le_one 2
  have hη_term :
      (η / 2) * (T : ℝ) * (L * D) ^ 2 + 2 * η * κ ^ 2 * L ^ 2 * D ^ 2 * (T : ℝ) / γ ^ 2 ≤
        η * L ^ 2 * D ^ 2 * (T : ℝ) * (1 + 4 * κ ^ 2) / (2 * γ ^ 2) := by
    have hdiff :
        η * L ^ 2 * D ^ 2 * (T : ℝ) * (1 + 4 * κ ^ 2) / (2 * γ ^ 2) -
          ((η / 2) * (T : ℝ) * (L * D) ^ 2 +
            2 * η * κ ^ 2 * L ^ 2 * D ^ 2 * (T : ℝ) / γ ^ 2) =
          η * L ^ 2 * D ^ 2 * (T : ℝ) * (1 - γ ^ 2) / (2 * γ ^ 2) := by
      field_simp
      ring
    have h1γ2 : 0 ≤ 1 - γ ^ 2 := sub_nonneg.mpr hγ_sq
    have hnonneg : 0 ≤ η * L ^ 2 * D ^ 2 * (T : ℝ) * (1 - γ ^ 2) / (2 * γ ^ 2) := by
      positivity
    linarith
  have hinit_term : (2 * D) ^ 2 / (2 * η) = 2 * D ^ 2 / η := by ring
  linarith

/-- **Undisturbed OLC Regret Bound (General Execution)**: any valid execution `(u, x, z)` of
the disturbance-free OLC algorithm with step size
`η = 2 * γ / (L * Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)))` incurs steady-state regret at most
`(2 * L * D ^ 2 / γ) * (Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)) + κ)`. -/
theorem thm1_undisturbed_regret_bound_of_run {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))} {κ γ D L : ℝ}
    (hA : Matrix.IsStrongStable A κ γ) (hU_ne : U.Nonempty) (hU_closed : IsClosed U)
    (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U)
    (x₁ : EuclideanSpace ℝ (Fin N)) {z₀ : EuclideanSpace ℝ (Fin N)}
    (hz₀ : z₀ ∈ steadyStateSet A B U)
    (hD : ∀ u' : ℕ → EuclideanSpace ℝ (Fin M), (∀ t, u' t ∈ U) →
      ∀ t, ‖undisturbedTraj A B x₁ u' t‖ ≤ D)
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t)) (hf_diff : ∀ t, Differentiable ℝ (f t))
    (hL : 0 ≤ L) (hf_grad : ∀ t y, ‖y‖ ≤ D → ‖gradient (f t) y‖ ≤ L * D)
    (T : ℕ) {u : ℕ → EuclideanSpace ℝ (Fin M)} {x z : ℕ → EuclideanSpace ℝ (Fin N)}
    (hrun : IsOlcUndisturbedRun A B U x₁ f
      (2 * γ / (L * Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)))) z₀ u x z) :
    steadyStateRegret A B U f x T ≤
      (2 * L * D ^ 2 / γ) * (Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)) + κ) := by
  have hκ : 0 < κ := hA.pos_kappa
  have hγ : 0 < γ := hA.pos_gamma
  rcases Nat.eq_zero_or_pos T with rfl | hT_pos
  · have himg : (fun z ↦ ∑ t ∈ Finset.range 0, f t z) '' steadyStateSet A B U = {0} := by
      ext y
      simp only [Finset.range_zero, Finset.sum_empty, Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨z₀, hz₀, hy.symm⟩⟩
    rw [steadyStateRegret_def, himg, csInf_singleton]
    simp only [Finset.range_zero, Finset.sum_empty, sub_self]
    positivity
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · have hcont : ∀ t, Continuous (f t) := fun t ↦ (hf_diff t).continuous
    have hreg_le : steadyStateRegret A B U f x T ≤ 0 := by
      refine steadyStateRegret_le_of_forall hA.isUnit_one_sub hU_ne hU_closed hU_bdd hcont x T
        fun xStar _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_nonpos fun t _ ↦ ?_
      have hgrad0 : gradient (f t) (x t) = 0 := by
        have hle := hf_grad t (x t) (hrun.norm_state_le hD t)
        rw [zero_mul] at hle
        exact norm_le_zero_iff.mp hle
      have hsub := (hf_conv t).inner_gradient_sub_le (hf_diff t (x t)) xStar
      rw [hgrad0, inner_zero_left] at hsub
      linarith
    simpa using hreg_le
  · set S : ℝ := Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2))
    set η : ℝ := 2 * γ / (L * S)
    have hT_real : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
    have hquad_pos : 0 < (T : ℝ) * (1 + 4 * κ ^ 2) := by positivity
    have hS_pos : 0 < S := Real.sqrt_pos.mpr hquad_pos
    have hη_pos : 0 < η := by positivity
    have hbound := olc_undisturbed_regret_le_of_pos hA hU_ne hU_closed hU_conv hU_bdd x₁ hz₀ hD
      hf_conv hf_diff hL hf_grad hη_pos T hrun
    have hS_sq : S ^ 2 = (T : ℝ) * (1 + 4 * κ ^ 2) := Real.sq_sqrt hquad_pos.le
    have halg :
        2 * D ^ 2 / η + η * L ^ 2 * D ^ 2 * (T : ℝ) * (1 + 4 * κ ^ 2) / (2 * γ ^ 2) +
            2 * L * D ^ 2 * κ / γ =
          (2 * L * D ^ 2 / γ) * (S + κ) := by
      have hprod : (T : ℝ) * (1 + 4 * κ ^ 2) = S ^ 2 := hS_sq.symm
      rw [mul_assoc (η * L ^ 2 * D ^ 2) (T : ℝ) (1 + 4 * κ ^ 2), hprod]
      dsimp only [η]
      field_simp [hγ.ne', hL_pos.ne', hS_pos.ne']
      ring
    exact hbound.trans_eq halg

/-- **Undisturbed OLC Regret Bound**: running the canonical disturbance-free OLC state sequence
`olcUndisturbedState` with step size `η = 2 * γ / (L * Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)))`
guarantees steady-state regret at most
`(2 * L * D ^ 2 / γ) * (Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)) + κ)`. -/
theorem thm1_undisturbed_regret_bound {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))} {κ γ D L : ℝ}
    (hA : Matrix.IsStrongStable A κ γ) (hU_ne : U.Nonempty) (hU_closed : IsClosed U)
    (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U)
    (x₁ : EuclideanSpace ℝ (Fin N)) {z₀ : EuclideanSpace ℝ (Fin N)}
    (hz₀ : z₀ ∈ steadyStateSet A B U)
    (hD : ∀ u' : ℕ → EuclideanSpace ℝ (Fin M), (∀ t, u' t ∈ U) →
      ∀ t, ‖undisturbedTraj A B x₁ u' t‖ ≤ D)
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t)) (hf_diff : ∀ t, Differentiable ℝ (f t))
    (hL : 0 ≤ L) (hf_grad : ∀ t y, ‖y‖ ≤ D → ‖gradient (f t) y‖ ≤ L * D)
    (T : ℕ) :
    let η := 2 * γ / (L * Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)))
    steadyStateRegret A B U f (olcUndisturbedState A B U x₁ f η z₀) T ≤
      (2 * L * D ^ 2 / γ) * (Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)) + κ) := by
  intro η
  exact thm1_undisturbed_regret_bound_of_run hA hU_ne hU_closed hU_conv hU_bdd x₁ hz₀ hD
    hf_conv hf_diff hL hf_grad T
    (isOlcUndisturbedRun_canonical hA.isUnit_one_sub hU_ne hU_closed hU_conv hU_bdd x₁ f η hz₀)

/-- **Undisturbed Constant-Input Regret Bound (General Execution)**: combining the steady-state
regret bound with the benchmark equivalence bound yields
`constantInputRegret A B U x₁ 0 f x T ≤ (2 * L * D ^ 2 / γ) * (Real.sqrt ((T : ℝ) *`
`(1 + 4 * κ ^ 2)) + 2 * κ)` for any valid disturbance-free OLC execution. -/
theorem thm1_undisturbed_constant_input_regret_bound_of_run {N M : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} {B : Matrix (Fin N) (Fin M) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin M))} {κ γ D L : ℝ}
    (hA : Matrix.IsStrongStable A κ γ) (hU_ne : U.Nonempty) (hU_closed : IsClosed U)
    (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U)
    (x₁ : EuclideanSpace ℝ (Fin N)) {z₀ : EuclideanSpace ℝ (Fin N)}
    (hz₀ : z₀ ∈ steadyStateSet A B U)
    (hD : ∀ u' : ℕ → EuclideanSpace ℝ (Fin M), (∀ t, u' t ∈ U) →
      ∀ t, ‖undisturbedTraj A B x₁ u' t‖ ≤ D)
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t)) (hf_diff : ∀ t, Differentiable ℝ (f t))
    (hL : 0 ≤ L) (hf_grad : ∀ t y, ‖y‖ ≤ D → ‖gradient (f t) y‖ ≤ L * D)
    (T : ℕ) {u : ℕ → EuclideanSpace ℝ (Fin M)} {x z : ℕ → EuclideanSpace ℝ (Fin N)}
    (hrun : IsOlcUndisturbedRun A B U x₁ f
      (2 * γ / (L * Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)))) z₀ u x z) :
    constantInputRegret A B U x₁ 0 f x T ≤
      (2 * L * D ^ 2 / γ) * (Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)) + 2 * κ) := by
  have h1 := lemma1_regret_equivalence hA hU_ne hU_closed hU_bdd x₁ hD hf_conv hf_diff hL
    hf_grad x T
  have h2 := thm1_undisturbed_regret_bound_of_run hA hU_ne hU_closed hU_conv hU_bdd x₁ hz₀ hD
    hf_conv hf_diff hL hf_grad T hrun
  calc constantInputRegret A B U x₁ 0 f x T
      = (constantInputRegret A B U x₁ 0 f x T - steadyStateRegret A B U f x T) +
          steadyStateRegret A B U f x T := by ring
    _ ≤ 2 * κ * L * D ^ 2 / γ +
          (2 * L * D ^ 2 / γ) * (Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)) + κ) :=
        add_le_add h1 h2
    _ = (2 * L * D ^ 2 / γ) * (Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)) + 2 * κ) := by ring

/-- **Undisturbed Constant-Input Regret Bound**: running the canonical disturbance-free OLC state
sequence `olcUndisturbedState` with step size
`η = 2 * γ / (L * Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)))` guarantees constant-input regret at
most `(2 * L * D ^ 2 / γ) * (Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)) + 2 * κ)`. -/
theorem thm1_undisturbed_constant_input_regret_bound {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))} {κ γ D L : ℝ}
    (hA : Matrix.IsStrongStable A κ γ) (hU_ne : U.Nonempty) (hU_closed : IsClosed U)
    (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U)
    (x₁ : EuclideanSpace ℝ (Fin N)) {z₀ : EuclideanSpace ℝ (Fin N)}
    (hz₀ : z₀ ∈ steadyStateSet A B U)
    (hD : ∀ u' : ℕ → EuclideanSpace ℝ (Fin M), (∀ t, u' t ∈ U) →
      ∀ t, ‖undisturbedTraj A B x₁ u' t‖ ≤ D)
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t)) (hf_diff : ∀ t, Differentiable ℝ (f t))
    (hL : 0 ≤ L) (hf_grad : ∀ t y, ‖y‖ ≤ D → ‖gradient (f t) y‖ ≤ L * D)
    (T : ℕ) :
    let η := 2 * γ / (L * Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)))
    constantInputRegret A B U x₁ 0 f (olcUndisturbedState A B U x₁ f η z₀) T ≤
      (2 * L * D ^ 2 / γ) * (Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)) + 2 * κ) := by
  intro η
  exact thm1_undisturbed_constant_input_regret_bound_of_run hA hU_ne hU_closed hU_conv hU_bdd
    x₁ hz₀ hD hf_conv hf_diff hL hf_grad T
    (isOlcUndisturbedRun_canonical hA.isUnit_one_sub hU_ne hU_closed hU_conv hU_bdd x₁ f η hz₀)

end RegretBounds

end Papers.arxiv_2504_16581
