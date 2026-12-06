module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agustin Castellano, Shijie Pan, Enrique
   Mallada, "Data-driven Acceleration of MPC with Guarantees", arXiv:2511.13588 (v2),
   https://arxiv.org/abs/2511.13588. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13588.Algorithm1Sampling
public import Papers.arxiv_2511_13588.Algorithm2Verification

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Joint Intended-Domain Non-Vacuity Witness

Provides a genuine 2-dimensional constrained linear optimal-control witness on `Fin 2 → ℝ`
(`joint_nonvacuity_2d_system` and `joint_nonvacuity_algorithms_2d`) simultaneously satisfying
every standing assumption and end-to-end guarantee of `ProblemSetup`, `Feasibility`,
`Performance`, `Algorithm1Sampling`, and `Algorithm2Verification` on the canonical `optCostInf`
and `conservativeCostInf` functionals.

## Source correspondence

- Joint intended-domain non-vacuity for Sections 2–5 (`ProblemSetup` through
  `Algorithm2Verification`): `joint_nonvacuity_2d_system`, `joint_nonvacuity_algorithms_2d`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open PaperLib

namespace Papers.arxiv_2511_13588

section JointNonVacuityWitness

/-- Two-dimensional state constraint hypercube $[-1, 1]^2 \subset \mathbb{R}^2$. -/
@[nolint defsWithUnderscore]
def witness2dX : Set (Fin 2 → ℝ) :=
  Set.Icc (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ : Fin 2 ↦ 1)

/-- Scalar input constraint interval $[-1, 1] \subset \mathbb{R}$. -/
@[nolint defsWithUnderscore]
def witness2dU : Set ℝ :=
  Set.Icc (-1 : ℝ) 1

/-- Coupled 2-dimensional linear dynamics $f(x, u) = (x_1 / 4,\, u / 4)$. -/
@[nolint defsWithUnderscore]
def witness2dDynamics (x : Fin 2 → ℝ) (u : ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then (1 / 4 : ℝ) * x 1 else (1 / 4 : ℝ) * u

/-- Positive-definite stage cost $c(x, u) = \|x\|_\infty + |u|$. -/
@[nolint defsWithUnderscore]
def witness2dCost (x : Fin 2 → ℝ) (u : ℝ) : ℝ :=
  ‖x‖ + |u|

/-- Trajectory-closed 11-state sample grid in `witness2dX`. -/
@[nolint defsWithUnderscore]
def witness2dStates : Fin 11 → (Fin 2 → ℝ)
  | 0 => fun _ ↦ 0
  | 1 => fun i ↦ if i = 0 then -1 / 2 else -1 / 2
  | 2 => fun i ↦ if i = 0 then -1 / 2 else 0
  | 3 => fun i ↦ if i = 0 then -1 / 2 else 1 / 2
  | 4 => fun i ↦ if i = 0 then 0 else -1 / 2
  | 5 => fun i ↦ if i = 0 then 0 else 1 / 2
  | 6 => fun i ↦ if i = 0 then 1 / 2 else -1 / 2
  | 7 => fun i ↦ if i = 0 then 1 / 2 else 0
  | 8 => fun i ↦ if i = 0 then 1 / 2 else 1 / 2
  | 9 => fun i ↦ if i = 0 then -1 / 8 else 0
  | 10 => fun i ↦ if i = 0 then 1 / 8 else 0

private lemma w2X_compact : IsCompact witness2dX := by
  have hpi : witness2dX = Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1) := by
    ext x
    simp [witness2dX]
  rw [hpi]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma w2_mem_eroded_half {y : Fin 2 → ℝ} (hy : ‖y‖ ≤ 1 / 2) :
    y ∈ erodedSet witness2dX (1 / 2) := by
  rw [mem_erodedSet_iff]
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hzn : ‖z‖ ≤ 1 := by
    calc
      ‖z‖ = ‖(z - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add hz hy
      _ = 1 := by norm_num
  rw [pi_norm_le_iff_of_nonneg zero_le_one] at hzn
  exact ⟨fun i ↦ (abs_le.mp (by simpa [Real.norm_eq_abs] using hzn i)).1,
    fun i ↦ (abs_le.mp (by simpa [Real.norm_eq_abs] using hzn i)).2⟩

private lemma w2_rollout_zero_one (x₀ : Fin 2 → ℝ) :
    Dynamics.stateRollout (fun _ ↦ witness2dDynamics) x₀ (fun _ ↦ 0) 1 =
      (fun i ↦ if i = 0 then (1 / 4 : ℝ) * x₀ 1 else 0) := by
  rw [Dynamics.stateRollout_succ, Dynamics.stateRollout_zero]
  funext i
  simp [witness2dDynamics]

private lemma w2_rollout_zero_ge_two (x₀ : Fin 2 → ℝ) (t : ℕ) :
    Dynamics.stateRollout (fun _ ↦ witness2dDynamics) x₀ (fun _ ↦ 0) (t + 2) = 0 := by
  induction t with
  | zero =>
    rw [Dynamics.stateRollout_succ, w2_rollout_zero_one]
    funext i
    fin_cases i <;> simp [witness2dDynamics]
  | succ k ih =>
    rw [Dynamics.stateRollout_succ, ih]
    funext i
    fin_cases i <;> simp [witness2dDynamics]

private lemma w2_norm_fx0 (x : Fin 2 → ℝ) :
    ‖fun i : Fin 2 ↦ if i = 0 then (1 / 4 : ℝ) * x 1 else 0‖ = (1 / 4 : ℝ) * |x 1| := by
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    fin_cases i <;> simp
  · have h0 := norm_le_pi_norm
      (fun i : Fin 2 ↦ if i = 0 then (1 / 4 : ℝ) * x 1 else 0) 0
    simpa [Real.norm_eq_abs, abs_mul, show |(1 / 4 : ℝ)| = 1 / 4 by norm_num] using h0

private lemma w2_exact_cost_of_mem {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ∈ witness2dX) :
    optCostInf witness2dDynamics witness2dCost (1 / 2) witness2dX witness2dU x₀ =
        ENNReal.ofReal (‖x₀‖ + (1 / 8) * |x₀ 1|) ∧
      conservativeCostInf witness2dDynamics witness2dCost (1 / 2) witness2dX witness2dU (1 / 2) x₀ =
        ENNReal.ofReal (‖x₀‖ + (1 / 8) * |x₀ 1|) := by
  have hx₀1 : |x₀ 1| ≤ 1 := by
    rw [abs_le]
    exact ⟨hx₀.1 1, hx₀.2 1⟩
  have hzero_adm : IsInfAdmissible witness2dDynamics (erodedSet witness2dX (1 / 2))
      witness2dU x₀ (fun _ ↦ 0) := by
    rw [isInfAdmissible_iff]
    refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun t ↦ ?_⟩
    cases t with
    | zero =>
      rw [w2_rollout_zero_one]
      refine w2_mem_eroded_half ?_
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      fin_cases i
      · simp only [Fin.zero_eta, ↓reduceIte, Real.norm_eq_abs, abs_mul]
        nlinarith [abs_nonneg (x₀ 1), show |(1 / 4 : ℝ)| = 1 / 4 by norm_num]
      · simp
    | succ k =>
      rw [w2_rollout_zero_ge_two]
      exact w2_mem_eroded_half (by simp)
  have hzero_cost : trajCostInf witness2dDynamics witness2dCost (1 / 2) x₀ (fun _ ↦ 0) =
      ENNReal.ofReal (‖x₀‖ + (1 / 8) * |x₀ 1|) := by
    rw [trajCostInf_def]
    have hsum2 : (∑' t : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ t *
        witness2dCost (Dynamics.stateRollout (fun _ ↦ witness2dDynamics) x₀ (fun _ ↦ 0) t) 0)) =
        ∑ t ∈ ({0, 1} : Finset ℕ), ENNReal.ofReal ((1 / 2 : ℝ) ^ t *
          witness2dCost
            (Dynamics.stateRollout (fun _ ↦ witness2dDynamics) x₀ (fun _ ↦ 0) t) 0) := by
      refine tsum_eq_sum fun b hb ↦ ?_
      rcases b with _ | _ | k
      · exact False.elim (hb (by simp))
      · exact False.elim (hb (by simp))
      · rw [w2_rollout_zero_ge_two]
        simp [witness2dCost]
    rw [hsum2, Finset.sum_pair (by decide)]
    have ht0 : ENNReal.ofReal ((1 / 2 : ℝ) ^ 0 *
        witness2dCost (Dynamics.stateRollout (fun _ ↦ witness2dDynamics) x₀ (fun _ ↦ 0) 0) 0) =
        ENNReal.ofReal ‖x₀‖ := by
      simp [witness2dCost, Dynamics.stateRollout_zero]
    have ht1 : ENNReal.ofReal ((1 / 2 : ℝ) ^ 1 *
        witness2dCost (Dynamics.stateRollout (fun _ ↦ witness2dDynamics) x₀ (fun _ ↦ 0) 1) 0) =
        ENNReal.ofReal ((1 / 8) * |x₀ 1|) := by
      rw [w2_rollout_zero_one]
      simp only [pow_one, witness2dCost, abs_zero, add_zero, w2_norm_fx0]
      ring_nf
    rw [ht0, ht1, ENNReal.ofReal_add (norm_nonneg _) (by positivity)]
  have hlb : ∀ u : ℕ → ℝ,
      ENNReal.ofReal (‖x₀‖ + (1 / 8) * |x₀ 1|) ≤
        trajCostInf witness2dDynamics witness2dCost (1 / 2) x₀ u := by
    intro u
    rw [trajCostInf_def]
    have hsum2 : (∑ t ∈ Finset.range 2, ENNReal.ofReal ((1 / 2 : ℝ) ^ t *
        witness2dCost (Dynamics.stateRollout (fun _ ↦ witness2dDynamics) x₀ u t) (u t))) ≤
        ∑' t : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ t *
          witness2dCost (Dynamics.stateRollout (fun _ ↦ witness2dDynamics) x₀ u t) (u t)) :=
      sum_le_tsum (Finset.range 2)
    refine le_trans ?_ hsum2
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have ht0 : ‖x₀‖ ≤ (1 / 2 : ℝ) ^ 0 *
        witness2dCost (Dynamics.stateRollout (fun _ ↦ witness2dDynamics) x₀ u 0) (u 0) := by
      simp [witness2dCost, Dynamics.stateRollout_zero, abs_nonneg]
    have ht1 : (1 / 8 : ℝ) * |x₀ 1| ≤ (1 / 2 : ℝ) ^ 1 *
        witness2dCost (Dynamics.stateRollout (fun _ ↦ witness2dDynamics) x₀ u 1) (u 1) := by
      have hx1 : (1 / 4 : ℝ) * |x₀ 1| ≤
          ‖Dynamics.stateRollout (fun _ ↦ witness2dDynamics) x₀ u 1‖ := by
        have hcomp := norm_le_pi_norm
          (Dynamics.stateRollout (fun _ ↦ witness2dDynamics) x₀ u 1) 0
        rw [Dynamics.stateRollout_succ, Dynamics.stateRollout_zero] at hcomp
        simpa [witness2dDynamics, Real.norm_eq_abs, abs_mul,
          show |(1 / 4 : ℝ)| = 1 / 4 by norm_num] using hcomp
      simp only [pow_one, witness2dCost]
      linarith [abs_nonneg (u 1)]
    have hadd := add_le_add (ENNReal.ofReal_le_ofReal ht0) (ENNReal.ofReal_le_ofReal ht1)
    rwa [← ENNReal.ofReal_add (norm_nonneg _) (by positivity)] at hadd
  have hcons_eq :
      conservativeCostInf witness2dDynamics witness2dCost (1 / 2) witness2dX witness2dU (1 / 2) x₀ =
      ENNReal.ofReal (‖x₀‖ + (1 / 8) * |x₀ 1|) := by
    refine le_antisymm ?_ ?_
    · rw [conservativeCostInf_def, optCostInf_def]
      refine sInf_le ?_
      exact ⟨fun _ ↦ 0, hzero_adm, hzero_cost.symm⟩
    · rw [conservativeCostInf_def, optCostInf_def]
      refine le_sInf ?_
      rintro v ⟨u, _, rfl⟩
      exact hlb u
  have hopt_eq : optCostInf witness2dDynamics witness2dCost (1 / 2) witness2dX witness2dU x₀ =
      ENNReal.ofReal (‖x₀‖ + (1 / 8) * |x₀ 1|) := by
    refine le_antisymm ?_ ?_
    · exact (optCostInf_le_conservativeCostInf witness2dDynamics witness2dCost (1 / 2)
        witness2dX witness2dU (by norm_num) x₀).trans_eq hcons_eq
    · rw [optCostInf_def]
      refine le_sInf ?_
      rintro v ⟨u, _, rfl⟩
      exact hlb u
  exact ⟨hopt_eq, hcons_eq⟩

private lemma w2_eq : IsEquilibriumOrigin witness2dDynamics witness2dX witness2dU := by
  rw [isEquilibriumOrigin_iff]
  refine ⟨⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  funext i
  fin_cases i <;> simp [witness2dDynamics]

private lemma w2_lip :
    IsLipschitzDynamics witness2dDynamics witness2dX witness2dU (1 / 4) (1 / 4) := by
  rw [isLipschitzDynamics_iff]
  refine ⟨by norm_num, by norm_num, fun x _ x' _ u _ u' _ ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  fin_cases i
  · have h1 := norm_le_pi_norm (x - x') 1
    simp only [Fin.zero_eta, Pi.sub_apply, witness2dDynamics, ↓reduceIte, Real.norm_eq_abs]
      at h1 ⊢
    rw [← mul_sub, abs_mul, show |(1 / 4 : ℝ)| = 1 / 4 by norm_num]
    linarith [abs_nonneg (u - u')]
  · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, Pi.sub_apply, witness2dDynamics,
      Real.norm_eq_abs]
    rw [← mul_sub, abs_mul, show |(1 / 4 : ℝ)| = 1 / 4 by norm_num]
    linarith [norm_nonneg (x - x')]

private lemma w2_bell :
    let J_ε : (Fin 2 → ℝ) → ℝ := fun x ↦
      (conservativeCostInf witness2dDynamics witness2dCost (1 / 2)
        witness2dX witness2dU (1 / 2) x).toReal
    IsStationaryBellman witness2dDynamics witness2dCost (1 / 2) witness2dX
      (erodedSet witness2dX (1 / 2)) witness2dU J_ε (fun _ ↦ 0) := by
  intro J_ε
  have hJ_formula : ∀ x ∈ witness2dX, J_ε x = ‖x‖ + (1 / 8) * |x 1| := fun x hx ↦ by
    dsimp [J_ε]
    rw [(w2_exact_cost_of_mem hx).2, ENNReal.toReal_ofReal (add_nonneg (norm_nonneg _)
      (by positivity))]
  rw [isStationaryBellman_iff]
  intro x hx
  have hx_er : witness2dDynamics x 0 ∈ erodedSet witness2dX (1 / 2) := by
    refine w2_mem_eroded_half ?_
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i
    · have h1 : |x 1| ≤ 1 := abs_le.mpr ⟨hx.1 1, hx.2 1⟩
      simp only [Fin.zero_eta, ↓reduceIte, Real.norm_eq_abs, witness2dDynamics, abs_mul,
        show |(1 / 4 : ℝ)| = 1 / 4 by norm_num]
      linarith
    · simp [witness2dDynamics]
  have hfx_mem : witness2dDynamics x 0 ∈ witness2dX :=
    erodedSet_subset witness2dX (by norm_num) hx_er
  have hfx0 : witness2dDynamics x 0 = fun i ↦ if i = 0 then (1 / 4 : ℝ) * x 1 else 0 := by
    funext i
    simp [witness2dDynamics]
  refine ⟨⟨by norm_num, by norm_num⟩, hx_er, ?_⟩
  rw [hJ_formula x hx, hJ_formula (witness2dDynamics x 0) hfx_mem]
  dsimp [witness2dCost]
  rw [hfx0, w2_norm_fx0]
  simp
  ring

private lemma w2_value_lip :
    let J_ε : (Fin 2 → ℝ) → ℝ := fun x ↦
      (conservativeCostInf witness2dDynamics witness2dCost (1 / 2)
        witness2dX witness2dU (1 / 2) x).toReal
    IsValueLipschitz J_ε witness2dX (8 / 7) := by
  intro J_ε
  have hJ_formula : ∀ x ∈ witness2dX, J_ε x = ‖x‖ + (1 / 8) * |x 1| := fun x hx ↦ by
    dsimp [J_ε]
    rw [(w2_exact_cost_of_mem hx).2, ENNReal.toReal_ofReal (add_nonneg (norm_nonneg _)
      (by positivity))]
  rw [isValueLipschitz_iff]
  refine ⟨by norm_num, fun x hx x' hx' ↦ ?_⟩
  rw [hJ_formula x hx, hJ_formula x' hx']
  have h1 : ‖x‖ - ‖x'‖ ≤ ‖x - x'‖ := norm_sub_norm_le x x'
  have h2 : |x 1| - |x' 1| ≤ ‖x - x'‖ := by
    have ha : |x 1| - |x' 1| ≤ |x 1 - x' 1| := abs_sub_abs_le_abs_sub _ _
    have hb := norm_le_pi_norm (x - x') 1
    simp only [Pi.sub_apply, Real.norm_eq_abs] at hb
    exact ha.trans hb
  linarith [norm_nonneg (x - x')]

/-- **Joint intended-domain non-vacuity witness**:
on the 2-dimensional constrained control system `witness2dDynamics` over
`witness2dX = [-1, 1]^2` (`Fin 2 → ℝ`) and `witness2dU = [-1, 1]` with stage cost
`witness2dCost x u = ‖x‖ + |u|`, `γ = 1/2`, `ε = 1/2`, and the `N = 11` trajectory-closed dataset
`witness2dStates`, every standing assumption (`IsEquilibriumOrigin`, `IsLipschitzDynamics`,
`IsShrunkFeasible`, `IsStationaryBellman`, `IsPerturbLipschitz`, `IsValueLipschitz` on literal
`conservativeCostInf`, `IsDatasetConsistent`, trajectory closure, tightened cover) and the main
conclusions of `Feasibility` and `Performance` (`IsRecursivelyFeasible`,
`policyCost_nonparamPolicy_le_jUb`, and `relGap_original_le`) hold simultaneously. -/
theorem joint_nonvacuity_2d_system :
    let J_0 : (Fin 2 → ℝ) → ℝ := fun x ↦
      (optCostInf witness2dDynamics witness2dCost (1 / 2) witness2dX witness2dU x).toReal
    let J_ε : (Fin 2 → ℝ) → ℝ := fun x ↦
      (conservativeCostInf witness2dDynamics witness2dCost (1 / 2)
        witness2dX witness2dU (1 / 2) x).toReal
    let uD : Fin 11 → ℝ := fun _ ↦ 0
    let jD : Fin 11 → ℝ := fun i ↦ J_ε (witness2dStates i)
    let lam : ℝ := 2
    let π := nonparamPolicy witness2dStates uD jD lam
    IsEquilibriumOrigin witness2dDynamics witness2dX witness2dU ∧
      IsLipschitzDynamics witness2dDynamics witness2dX witness2dU (1 / 4) (1 / 4) ∧
      IsShrunkFeasible witness2dDynamics witness2dX witness2dU (1 / 2) ∧
      IsStationaryBellman witness2dDynamics witness2dCost (1 / 2) witness2dX
        (erodedSet witness2dX (1 / 2)) witness2dU J_ε (fun _ ↦ 0) ∧
      IsPerturbLipschitz J_ε J_0 witness2dX (1 / 2) 1 ∧
      IsValueLipschitz J_ε witness2dX (8 / 7) ∧
      IsDatasetConsistent witness2dDynamics witness2dCost (1 / 2) witness2dX witness2dU (1 / 2)
        J_ε witness2dStates uD jD ∧
      (∀ i : Fin 11, ∃ j : Fin 11,
        witness2dStates j = witness2dDynamics (witness2dStates i) (uD i)) ∧
      IsRecursivelyFeasible witness2dDynamics witness2dX witness2dU π ∧
      (∀ x ∈ witness2dX,
        policyCost witness2dDynamics witness2dCost (1 / 2) π x ≤
          jUb witness2dStates jD lam x) ∧
      sSup ((fun x ↦
        (policyCost witness2dDynamics witness2dCost (1 / 2) π x - J_0 x) / (J_0 x + 2)) ''
          witness2dX) ≤ 5 := by
  intro J_0 J_ε uD jD lam π
  have hXne : witness2dX.Nonempty := ⟨0, ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩⟩
  have hJ_formula : ∀ x ∈ witness2dX, J_ε x = ‖x‖ + (1 / 8) * |x 1| ∧
      J_0 x = ‖x‖ + (1 / 8) * |x 1| := by
    intro x hx
    obtain ⟨h0, hε⟩ := w2_exact_cost_of_mem hx
    dsimp [J_ε, J_0]
    rw [hε, h0, ENNReal.toReal_ofReal (add_nonneg (norm_nonneg _) (by positivity))]
    exact ⟨rfl, rfl⟩
  have hshrunk : IsShrunkFeasible witness2dDynamics witness2dX witness2dU (1 / 2) := by
    rw [isShrunkFeasible_iff]
    refine ⟨by norm_num, fun x₀ hx₀ ↦ ⟨fun _ ↦ 0, ?_⟩⟩
    rw [isInfAdmissible_iff]
    refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun t ↦ ?_⟩
    cases t with
    | zero =>
      rw [w2_rollout_zero_one]
      refine w2_mem_eroded_half ?_
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      fin_cases i
      · have h1 : |x₀ 1| ≤ 1 := abs_le.mpr ⟨hx₀.1 1, hx₀.2 1⟩
        simp only [Fin.zero_eta, ↓reduceIte, Real.norm_eq_abs, abs_mul,
          show |(1 / 4 : ℝ)| = 1 / 4 by norm_num]
        linarith
      · simp
    | succ k =>
      rw [w2_rollout_zero_ge_two]
      exact w2_mem_eroded_half (by simp)
  have hpert : IsPerturbLipschitz J_ε J_0 witness2dX (1 / 2) 1 := by
    rw [isPerturbLipschitz_iff]
    refine ⟨zero_lt_one, fun x hx ↦ ?_⟩
    rw [(hJ_formula x hx).1, (hJ_formula x hx).2]
    norm_num
  have hxD_mem : ∀ i : Fin 11, witness2dStates i ∈ witness2dX := by
    intro i
    fin_cases i <;> exact ⟨fun j ↦ by fin_cases j <;> norm_num [witness2dStates],
      fun j ↦ by fin_cases j <;> norm_num [witness2dStates]⟩
  have hdata : IsDatasetConsistent witness2dDynamics witness2dCost (1 / 2)
      witness2dX witness2dU (1 / 2) J_ε witness2dStates uD jD := by
    rw [isDatasetConsistent_iff]
    intro i
    have hbi := (isStationaryBellman_iff.mp w2_bell) (witness2dStates i) (hxD_mem i)
    exact ⟨hxD_mem i, hbi.1, hbi.2.1, rfl, hbi.2.2⟩
  have htraj : ∀ i : Fin 11, ∃ j : Fin 11,
      witness2dStates j = witness2dDynamics (witness2dStates i) (uD i) := by
    intro i
    fin_cases i
    · exact ⟨0, by funext k; fin_cases k <;> norm_num [witness2dStates, witness2dDynamics, uD]⟩
    · exact ⟨9, by funext k; fin_cases k <;> norm_num [witness2dStates, witness2dDynamics, uD]⟩
    · exact ⟨0, by funext k; fin_cases k <;> norm_num [witness2dStates, witness2dDynamics, uD]⟩
    · exact ⟨10, by funext k; fin_cases k <;> norm_num [witness2dStates, witness2dDynamics, uD]⟩
    · exact ⟨9, by funext k; fin_cases k <;> norm_num [witness2dStates, witness2dDynamics, uD]⟩
    · exact ⟨10, by funext k; fin_cases k <;> norm_num [witness2dStates, witness2dDynamics, uD]⟩
    · exact ⟨9, by funext k; fin_cases k <;> norm_num [witness2dStates, witness2dDynamics, uD]⟩
    · exact ⟨0, by funext k; fin_cases k <;> norm_num [witness2dStates, witness2dDynamics, uD]⟩
    · exact ⟨10, by funext k; fin_cases k <;> norm_num [witness2dStates, witness2dDynamics, uD]⟩
    · exact ⟨0, by funext k; fin_cases k <;> norm_num [witness2dStates, witness2dDynamics, uD]⟩
    · exact ⟨0, by funext k; fin_cases k <;> norm_num [witness2dStates, witness2dDynamics, uD]⟩
  have hcov_half : ∀ x ∈ witness2dX, ∃ i : Fin 11, ‖x - witness2dStates i‖ ≤ 1 / 2 := by
    intro x hx
    have hcoord : ∀ c : Fin 2, ∃ s : ℤ, (s = -1 ∨ s = 0 ∨ s = 1) ∧
        |x c - (s : ℝ) / 2| ≤ 1 / 2 := by
      intro c
      have hc : -1 ≤ x c ∧ x c ≤ 1 := ⟨hx.1 c, hx.2 c⟩
      by_cases h1 : x c ≤ 0
      · exact ⟨-1, Or.inl rfl, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · exact ⟨1, Or.inr (Or.inr rfl), abs_le.mpr ⟨by linarith, by linarith⟩⟩
    obtain ⟨s0, hs0, hx0⟩ := hcoord 0
    obtain ⟨s1, hs1, hx1⟩ := hcoord 1
    have hpick : ∃ i : Fin 11,
        witness2dStates i 0 = (s0 : ℝ) / 2 ∧ witness2dStates i 1 = (s1 : ℝ) / 2 := by
      rcases hs0 with rfl | rfl | rfl <;> rcases hs1 with rfl | rfl | rfl
      · exact ⟨1, by norm_num [witness2dStates], by norm_num [witness2dStates]⟩
      · exact ⟨2, by norm_num [witness2dStates], by norm_num [witness2dStates]⟩
      · exact ⟨3, by norm_num [witness2dStates], by norm_num [witness2dStates]⟩
      · exact ⟨4, by norm_num [witness2dStates], by norm_num [witness2dStates]⟩
      · exact ⟨0, by norm_num [witness2dStates], by norm_num [witness2dStates]⟩
      · exact ⟨5, by norm_num [witness2dStates], by norm_num [witness2dStates]⟩
      · exact ⟨6, by norm_num [witness2dStates], by norm_num [witness2dStates]⟩
      · exact ⟨7, by norm_num [witness2dStates], by norm_num [witness2dStates]⟩
      · exact ⟨8, by norm_num [witness2dStates], by norm_num [witness2dStates]⟩
    obtain ⟨i, hi0, hi1⟩ := hpick
    refine ⟨i, (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun c ↦ ?_⟩
    fin_cases c
    · simpa [Real.norm_eq_abs, hi0] using hx0
    · simpa [Real.norm_eq_abs, hi1] using hx1
  have hcov_reg : Metric.IsCover
      (Real.toNNReal (((lam - 8 / 7) / (lam + 8 / 7)) * ((1 / 2 : ℝ) / (1 / 4))))
      witness2dX (Set.range witness2dStates) := by
    intro x hx
    obtain ⟨i, hi⟩ := hcov_half x hx
    refine ⟨witness2dStates i, ⟨i, rfl⟩, ?_⟩
    change edist x (witness2dStates i) ≤ _
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_eq_norm]
    exact hi.trans (by norm_num [lam])
  have hrec : IsRecursivelyFeasible witness2dDynamics witness2dX witness2dU π :=
    recursivelyFeasible_nonparamPolicy_of_cover w2X_compact (by norm_num : (0 : ℝ) ≤ 1 / 2)
      w2_lip (by norm_num) w2_value_lip (by norm_num [lam])
      (fun i ↦ isOneStepFeasibleConservative_iff.mpr
        ⟨hxD_mem i, (isDatasetConsistent_iff.mp hdata i).2.1,
          (isDatasetConsistent_iff.mp hdata i).2.2.1⟩)
      (fun _ ↦ rfl) hcov_reg
  have hc_nn : ∀ x ∈ witness2dX, ∀ u ∈ witness2dU, 0 ≤ witness2dCost x u := fun x _ u _ ↦
    add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hc_lip : ∀ x ∈ witness2dX, ∀ x' ∈ witness2dX, ∀ u ∈ witness2dU,
      |witness2dCost x u - witness2dCost x' u| ≤ 1 * ‖x - x'‖ := by
    intro x _ x' _ u _
    have h1 : |‖x‖ - ‖x'‖| ≤ ‖x - x'‖ := abs_norm_sub_norm_le x x'
    simpa [witness2dCost] using h1
  have hJ_nn : ∀ x ∈ witness2dX, 0 ≤ J_ε x := fun x hx ↦ by
    rw [(hJ_formula x hx).1]
    positivity
  have hupper : ∀ x ∈ witness2dX,
      policyCost witness2dDynamics witness2dCost (1 / 2) π x ≤
        jUb witness2dStates jD lam x := fun x hx ↦
    (policyCost_nonparamPolicy_le_jUb (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) hc_nn w2_lip (by norm_num) w2_value_lip zero_le_one
      hc_lip (by norm_num) (fun i ↦ hJ_nn (witness2dStates i) (hxD_mem i)) hdata htraj hrec
      (by norm_num [lam]) hx).2
  have hcov_perf : ∀ x ∈ witness2dX, ∃ i : Fin 11,
      ‖x - witness2dStates i‖ ≤ (2 / ((2 + 2) * lam)) * (jD i + 2) := by
    intro x hx
    obtain ⟨i, hi⟩ := hcov_half x hx
    refine ⟨i, hi.trans ?_⟩
    have hji_nn : 0 ≤ jD i := hJ_nn (witness2dStates i) (hxD_mem i)
    dsimp [lam]
    linarith
  have hgap_cons :=
    (relGap_conservative_le hXne (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
      w2_value_lip (by norm_num [lam]) hJ_nn hxD_mem (fun _ ↦ rfl) hupper hcov_perf).1
  have hgap_orig :=
    (relGap_original_le hXne (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 2)
      (by norm_num : (0 : ℝ) < 2) hpert (by norm_num) hJ_nn hgap_cons).2
  have hnum_eq : ((2 : ℝ) * 2 + 1 * (1 / 2)) / (2 - 1 * (1 / 2)) ≤ 5 := by norm_num
  exact ⟨w2_eq, w2_lip, hshrunk, w2_bell, hpert, w2_value_lip, hdata, htraj, hrec, hupper,
    hgap_orig.trans hnum_eq⟩

/-- **Joint algorithmic non-vacuity witness**:
on the exact same 2-dimensional system `(witness2dDynamics, witness2dCost, witness2dX, witness2dU)`,
both the finite-sample hypercube rollout PAC bound (`algorithm1_rollout_sample_complexity_hypercube`
on `alg1RolloutStates witness2dDynamics (fun _ ↦ 0) 2 ω`, as an implication-free conjunction event)
and the Stage (a) and Stage (b) hypercube-trisection verification bounds
(`refine_feasibility_terminates`, `refine_optimality_terminates`) are simultaneously satisfied and
non-vacuous. -/
theorem joint_nonvacuity_algorithms_2d :
    let c₀ : HypercubeCell 2 := ⟨0, 1⟩
    let J_0 : (Fin 2 → ℝ) → ℝ := fun x ↦
      (optCostInf witness2dDynamics witness2dCost (1 / 2) witness2dX witness2dU x).toReal
    let J_ε : (Fin 2 → ℝ) → ℝ := fun x ↦
      (conservativeCostInf witness2dDynamics witness2dCost (1 / 2)
        witness2dX witness2dU (1 / 2) x).toReal
    let r := sampleRadiusReg (1 / 2) (1 / 4) (8 / 7) 1 2 2 2
    let M := (Metric.coveringNumber r.toNNReal witness2dX).toNat
    let K : ℕ := Nat.ceil ((8 / Real.log 2) * (M : ℝ) * Real.log M * Real.log 2) + 1
    let μ := ProbabilityTheory.cond
      (MeasureTheory.volume : MeasureTheory.Measure (Fin 2 → ℝ)) witness2dX
    let μK := MeasureTheory.Measure.pi (fun _ : Fin K ↦ μ)
    have : NeZero K := ⟨Nat.succ_ne_zero _⟩
    2 ≤ M ∧
      ENNReal.ofReal (1 / 2) ≤ μK {ω : Fin K → (Fin 2 → ℝ) |
        (∀ i : Fin K, ω i ∈ witness2dX) ∧
        Metric.IsCover (Real.toNNReal (2 * r)) witness2dX (Set.range ω) ∧
        IsRecursivelyFeasible witness2dDynamics witness2dX witness2dU
          (alg1RolloutPolicy witness2dDynamics (fun _ ↦ (0 : ℝ)) J_ε 2 2 ω) ∧
        sSup ((fun x ↦
          (policyCost witness2dDynamics witness2dCost (1 / 2)
            (alg1RolloutPolicy witness2dDynamics (fun _ ↦ (0 : ℝ)) J_ε 2 2 ω) x - J_0 x) /
            (J_0 x + 2)) '' witness2dX) ≤ 2} ∧
      (∀ x ∈ witness2dX, ∃ l : HypercubeCell 2,
        x ∈ cellSet l ∧ IsOneStepFeasible witness2dDynamics witness2dX witness2dU x (0 : ℝ)) ∧
      (CellTree.refine (fun c : HypercubeCell 2 ↦ c.center ∈ witness2dX ∧
        0 < J_ε c.center + 2 - 2 * c.halfWidth ∧
        relErrorBound (J_ε c.center) 2 c.halfWidth 2 ≤ 2)
        (Nat.ceil (Real.log (1 * (2 + 2) * 2 / (2 * 2)) / Real.log 3)) c₀).AllLeaves
        (fun c ↦ relErrorBound (J_ε c.center) 2 c.halfWidth 2 ≤ 2) := by
  intro c₀ J_0 J_ε r M K μ μK
  have hNeK : NeZero K := ⟨Nat.succ_ne_zero _⟩
  have hc₀_eq : cellSet c₀ = witness2dX := by
    ext x
    rw [mem_cellSet_iff (by norm_num : (0 : ℝ) ≤ 1)]
    constructor
    · intro hx
      exact ⟨fun i ↦ (abs_le.mp (by simpa [c₀] using hx i)).1,
        fun i ↦ (abs_le.mp (by simpa [c₀] using hx i)).2⟩
    · intro hx i
      simpa [c₀] using abs_le.mpr ⟨hx.1 i, hx.2 i⟩
  have hJ_nn : ∀ x ∈ witness2dX, 0 ≤ J_ε x := fun _ _ ↦ ENNReal.toReal_nonneg
  have htraj_feas : ∀ x ∈ witness2dX,
      IsOneStepFeasibleConservative witness2dDynamics witness2dX witness2dU (1 / 2) x 0 := by
    intro x hx
    have hbi := (isStationaryBellman_iff.mp w2_bell) x hx
    exact isOneStepFeasibleConservative_iff.mpr ⟨hx, hbi.1, hbi.2.1⟩
  have hfeas_alg2 := refine_feasibility_terminates w2X_compact (by norm_num : (0 : ℝ) < 1 / 2)
    w2_lip (by norm_num) (fun _ ↦ (0 : ℝ)) htraj_feas (c₀ := c₀) (by norm_num) hc₀_eq.le
  have hopt_alg2 := refine_optimality_terminates (J_ε := J_ε) (X := witness2dX)
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
    hJ_nn (c₀ := c₀) (by norm_num) hc₀_eq.le
  have hr_eq : r = 5 / 26 := by
    dsimp [r]
    rw [sampleRadiusReg_def, sampleRadiusBeta_def, sampleRadiusFeasReg_def]
    norm_num
  have hr_pos : 0 < r := by rw [hr_eq]; norm_num
  have hM2 : 2 ≤ M := by
    by_contra hlt
    have hM1 : M ≤ 1 := by omega
    have hr_ne0 : r.toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hr_pos)
    obtain ⟨C₀, hC₀_sub, hC₀_fin, hC₀_cov⟩ :=
      Metric.exists_finite_isCover_of_isCompact hr_ne0 w2X_compact
    have hcov_lt_top : Metric.coveringNumber r.toNNReal witness2dX < ⊤ :=
      (hC₀_cov.coveringNumber_le_encard hC₀_sub).trans_lt hC₀_fin.encard_lt_top
    obtain ⟨C, _, hC_fin, hC_cov, hC_card⟩ :=
      Metric.exists_set_encard_eq_coveringNumber hcov_lt_top.ne
    have hC_card_le : C.encard ≤ 1 := by
      have hm_nat : (Metric.coveringNumber r.toNNReal witness2dX) = (M : ℕ∞) := by
        simpa [M] using (ENat.natCast_toNat hcov_lt_top.ne).symm
      rw [hC_card, hm_nat]
      exact_mod_cast hM1
    have hp1 : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ witness2dX :=
      ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
    have hm1 : (fun _ : Fin 2 ↦ (-1 : ℝ)) ∈ witness2dX :=
      ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
    obtain ⟨c1, hc1, h1⟩ := hC_cov hp1
    obtain ⟨c2, hc2, h2⟩ := hC_cov hm1
    have hc_eq : c1 = c2 := by
      rcases Set.encard_le_one_iff.mp hC_card_le c1 c2 hc1 hc2 with rfl
      rfl
    have hd1 : dist (fun _ : Fin 2 ↦ (1 : ℝ)) c1 ≤ r := by
      have ha : dist (fun _ : Fin 2 ↦ (1 : ℝ)) c1 ≤ (r.toNNReal : ℝ) := by
        simpa [edist_dist] using h1
      rwa [Real.coe_toNNReal r hr_pos.le] at ha
    have hd2 : dist (fun _ : Fin 2 ↦ (-1 : ℝ)) c1 ≤ r := by
      rw [← hc_eq] at h2
      have ha : dist (fun _ : Fin 2 ↦ (-1 : ℝ)) c1 ≤ (r.toNNReal : ℝ) := by
        simpa [edist_dist] using h2
      rwa [Real.coe_toNNReal r hr_pos.le] at ha
    have hdist2 : dist (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (-1 : ℝ)) ≤ 2 * r := by
      calc
        dist (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (-1 : ℝ))
            ≤ dist (fun _ : Fin 2 ↦ (1 : ℝ)) c1 + dist c1 (fun _ : Fin 2 ↦ (-1 : ℝ)) :=
              dist_triangle _ _ _
        _ = dist (fun _ : Fin 2 ↦ (1 : ℝ)) c1 + dist (fun _ : Fin 2 ↦ (-1 : ℝ)) c1 := by
              rw [dist_comm c1]
        _ ≤ r + r := add_le_add hd1 hd2
        _ = 2 * r := by ring
    have hlow : (2 : ℝ) ≤ dist (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (-1 : ℝ)) := by
      rw [dist_eq_norm]
      have h0 := norm_le_pi_norm ((fun _ : Fin 2 ↦ (1 : ℝ)) - (fun _ : Fin 2 ↦ (-1 : ℝ))) 0
      have h2 : (2 : ℝ) ≤ |(1 : ℝ) - (-1)| := by norm_num
      exact h2.trans (by simpa [Real.norm_eq_abs] using h0)
    rw [hr_eq] at hdist2
    linarith
  have hpert : IsPerturbLipschitz J_ε J_0 witness2dX (1 / 2) 1 := by
    rw [isPerturbLipschitz_iff]
    refine ⟨zero_lt_one, fun x hx ↦ ?_⟩
    obtain ⟨h0, hε⟩ := w2_exact_cost_of_mem hx
    dsimp [J_ε, J_0]
    rw [hε, h0]
    norm_num
  have htraj_opt : ∀ x ∈ witness2dX,
      IsOneStepFeasibleConservative witness2dDynamics witness2dX witness2dU (1 / 2) x 0 ∧
        J_ε x = witness2dCost x 0 + (1 / 2) * J_ε (witness2dDynamics x 0) := by
    intro x hx
    dsimp [J_ε]
    exact ⟨htraj_feas x hx, ((isStationaryBellman_iff.mp w2_bell) x hx).2.2⟩
  have hclose : ∀ x ∈ witness2dX,
      ∃ s ≤ 2, policyRollout witness2dDynamics (fun _ ↦ (0 : ℝ)) x (2 + 1) =
        policyRollout witness2dDynamics (fun _ ↦ (0 : ℝ)) x s := by
    intro x _
    refine ⟨2, le_rfl, ?_⟩
    rw [policyRollout_eq_stateRollout]
    simpa using (w2_rollout_zero_ge_two x 1).trans (w2_rollout_zero_ge_two x 0).symm
  have hc_nn : ∀ x ∈ witness2dX, ∀ u ∈ witness2dU, 0 ≤ witness2dCost x u := fun _ _ _ _ ↦
    add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hc_lip : ∀ x ∈ witness2dX, ∀ x' ∈ witness2dX, ∀ u ∈ witness2dU,
      |witness2dCost x u - witness2dCost x' u| ≤ 1 * ‖x - x'‖ :=
    fun x _ x' _ _ _ ↦ by simpa [witness2dCost] using abs_norm_sub_norm_le x x'
  have hK_le : ((2 : ℝ) ^ (2 + 1) / Real.log 2) * (M : ℝ) * Real.log M * Real.log (1 / (1 / 2)) ≤
      K := by
    have h12 : Real.log (1 / (1 / 2 : ℝ)) = Real.log 2 := by norm_num
    have heq : ((2 : ℝ) ^ (2 + 1) / Real.log 2) * (M : ℝ) * Real.log M * Real.log (1 / (1 / 2)) =
        (8 / Real.log 2) * (M : ℝ) * Real.log M * Real.log 2 := by
      rw [h12]; norm_num
    rw [heq]
    exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hpac := @algorithm1_rollout_sample_complexity_hypercube 2 _ ℝ _ witness2dDynamics
    witness2dCost (1 / 2) 1 (by norm_num) zero_lt_one witness2dU (1 / 2) (1 / 4) (1 / 4) (8 / 7)
    1 1 2 2 2 J_ε J_0 (by norm_num) hc_nn w2_lip (by norm_num) (by norm_num) w2_value_lip
    zero_le_one hc_lip (by norm_num) (by norm_num) (by norm_num) hpert (by norm_num) (by norm_num)
    (by norm_num) hJ_nn (fun _ ↦ 0) htraj_opt 2 hclose
    (1 / 2) (by norm_num) le_rfl hM2 K hNeK hK_le
  have hpac_half : ENNReal.ofReal (1 / 2) ≤ μK {ω : Fin K → (Fin 2 → ℝ) |
      (∀ i : Fin K, ω i ∈ witness2dX) ∧
      Metric.IsCover (Real.toNNReal (2 * r)) witness2dX (Set.range ω) ∧
      IsRecursivelyFeasible witness2dDynamics witness2dX witness2dU
        (alg1RolloutPolicy witness2dDynamics (fun _ ↦ (0 : ℝ)) J_ε 2 2 ω) ∧
      sSup ((fun x ↦
        (policyCost witness2dDynamics witness2dCost (1 / 2)
          (alg1RolloutPolicy witness2dDynamics (fun _ ↦ (0 : ℝ)) J_ε 2 2 ω) x - J_0 x) /
          (J_0 x + 2)) '' witness2dX) ≤ 2} := by
    dsimp only [μK, μ, r, witness2dX] at hpac ⊢
    simpa only [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] using hpac
  refine ⟨hM2, hpac_half, fun x hx ↦ ?_, hopt_alg2.2.2.1.imp fun c hc ↦ hc.2.2⟩
  obtain ⟨l, _, hxl, hfx⟩ := hfeas_alg2.2.2.2 x (hc₀_eq.symm ▸ hx)
  exact ⟨l, hxl, hfx⟩

end JointNonVacuityWitness

end Papers.arxiv_2511_13588
