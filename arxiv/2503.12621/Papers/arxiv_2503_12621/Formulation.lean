module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob Harzer, Jochem De Schutter, Moritz
   Diehl, "Integration Error Regularization in Direct Optimal Control using Embedded Runge Kutta
   Methods", arXiv:2503.12621, https://arxiv.org/abs/2503.12621v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.EmbeddedRungeKutta
public import PaperLib.Optimization.NonlinearProgramming.NormRegularization
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Direct Optimal Control and Embedded Residual Minimization

Under standard Lean axioms, this module formalizes Sections 1–3 of Harzer, De Schutter, and
Diehl (`arXiv:2503.12621`), covering continuous-time nonlinear optimal control problems, direct
multiple shooting transcription via implicit and explicit Runge–Kutta schemes, embedded
Runge–Kutta local integration error estimation (including first-same-as-last zero-node stage
reuse), generalized $\ell_p^q$ error norm regularization, optimality-vs-accuracy trade-offs, and
asymptotic convergence to hard box constraints as $(p, q) \to (\infty, \infty)$.

## Main declarations

- `ContinuousOCP`, `ContinuousOCP.IsFeasible`, `ContinuousOCP.objective`,
  `minimalExampleOCP`, `minimalExampleOCP_optimal_const_control`: continuous-time optimal control
  problem formulation and minimal stiffness-induced local-minimum benchmark.
- `shootingStepSize`, `shootingTime`, `shootingTime_zero`, `shootingTime_last`,
  `shootingTime_succ_sub`, `shootingTime_mem_Icc`, `piecewiseConstControl`,
  `piecewiseConstControl_eq_of_mem`: equidistant multiple-shooting grid and piecewise-constant
  control parametrization.
- `irkStageResidual`, `irkStepResidual`, `irkResidual_eq_zero_iff`, `DirectShootingNLP`,
  `DirectShootingNLP.IsFeasible`, `DirectShootingNLP.isFeasible_iff_irkResidual`,
  `quadratureNLPCost`: implicit Runge–Kutta shooting residuals and direct multiple-shooting NLP.
- `intervalErrorEstimate`, `intervalErrorEstimate_eq_embedded_sub_primary`,
  `intervalErrorEstimate_eq_h_smul_sum`, `errata_eq7b_missing_step_size_h`,
  `heunEuler_pair_order_properties`, `zeroNodeExtension_shooting_stage_zero_eq`,
  `zeroNodeExtension_shooting_fsal_reuse`: embedded Runge–Kutta interval error estimator,
  repaired step-size-scaled difference formula, counterexample to the unscaled formula in the
  source preprint, Heun–Euler 2(1) order properties, and zero-node FSAL stage reuse.
- `stackedErrorVector`, `singleTuningErrorBound`, `errorRegularizationCost`,
  `DirectShootingNLP.regularizedObjective`, `errorRegularizationCost_singleTuning_scale`,
  `errorRegularizationCost_singleTuning_strictAnti`, `regularizedNLP_optimality_tradeoff`,
  `regularizedNLP_exact_zero_error_preserved`, `tendsto_errorRegularizationCost_strict_box`,
  `tendsto_errorRegularizationCost_outside_box`,
  `bddAbove_errorRegularizationCost_diag_iff_box`: generalized norm error regularization,
  single-tuning scaling, optimality-vs-accuracy trade-offs, and asymptotic box constraints.
- `exists_zero_errorEstimate_nonzero_primary_defect`,
  `exists_nondegenerate_regularized_shooting_witness`: alignment counterexample where the
  embedded error estimator vanishes despite nonzero primary truncation defect, and a concrete
  2-state, 1-control, 2-interval joint non-vacuity witness.

## Source correspondence

- `sections/0_introduction.tex` (Section 1):
  - Continuous OCP (Eqs. (1a)–(1d)): `ContinuousOCP`, `ContinuousOCP.IsFeasible`,
    `ContinuousOCP.objective`.
  - Minimal Example OCP (Section 1): `minimalExampleOCP`, `minimalExampleOCP_optimal_const_control`.
- `sections/1_background.tex` (Section 2):
  - Section 2 preamble: `shootingStepSize`, `shootingTime`, `piecewiseConstControl`.
  - Section 2.1, IRK stage and step equations: `irkStageResidual`, `irkStepResidual`,
    `irkResidual_eq_zero_iff`.
  - Section 2.2, Direct multiple-shooting NLP: `DirectShootingNLP`,
    `DirectShootingNLP.IsFeasible`, `quadratureNLPCost`.
  - Section 2.3, Embedded error estimate and Figure 3 (Embedded Butcher tableaus):
    `intervalErrorEstimate`,
    `intervalErrorEstimate_eq_embedded_sub_primary`, `intervalErrorEstimate_eq_h_smul_sum`,
    `errata_eq7b_missing_step_size_h`, `heunEuler_pair_order_properties`,
    `zeroNodeExtension_shooting_fsal_reuse`.
- `sections/2_minimalExample.tex` (Section 3):
  - Eqs. (8)–(11): `stackedErrorVector`,
    `singleTuningErrorBound`, `errorRegularizationCost`,
    `DirectShootingNLP.regularizedObjective`, `errorRegularizationCost_singleTuning_scale`,
    `errorRegularizationCost_singleTuning_strictAnti`, `regularizedNLP_optimality_tradeoff`,
    `regularizedNLP_exact_zero_error_preserved`, `tendsto_errorRegularizationCost_strict_box`,
    `tendsto_errorRegularizationCost_outside_box`,
    `bddAbove_errorRegularizationCost_diag_iff_box`.
  - Section 3.1 (Discussion): `exists_zero_errorEstimate_nonzero_primary_defect`,
    `exists_nondegenerate_regularized_shooting_witness`.

## Formalization Notes

- In `sections/1_background.tex` (Section 2.3, second line, Eq. (7b)), the difference between
  the embedded endpoint
  $\hat{x}_{k+1} = x_k + h \sum_{i=1}^d \hat{b}_i k_i$ and primary endpoint
  $x_{k+1} = x_k + h \sum_{i=1}^d b_i k_i$ is written as $\sum_{i=1}^d (\hat{b}_i - b_i) k_i$,
  omitting the step-size factor $h$. Theorem `errata_eq7b_missing_step_size_h` constructs an
  explicit stage solution of `heunEulerTableau` at $h = 1/2$ where the two expressions differ,
  and `intervalErrorEstimate_eq_h_smul_sum` establishes the corrected identity
  $h \sum_{i=1}^d (\hat{b}_i - b_i) f(z_{k,i}, u_k)$.
-/

public section

namespace Papers.arxiv_2503_12621

open scoped BigOperators

/-! ### 1. Continuous-Time Optimal Control Problem -/

section ContinuousTimeOCP

/-- Continuous-time Bolza optimal control problem with autonomous dynamics `f(x, u)`, stage cost
`l(x, u)`, terminal cost `E(x(t_f))`, inequality path constraints `h(x, u) ≥ 0`, fixed horizon
`t_f`, and fixed initial state `x̄₀`. -/
@[ext]
structure ContinuousOCP (nx nu nc : ℕ) where
  /-- Fixed terminal horizon time `t_f`. -/
  tf : ℝ
  /-- Fixed initial state `x̄₀ ∈ ℝ^{n_x}`. -/
  x0 : EuclideanSpace ℝ (Fin nx)
  /-- Lagrange stage cost `l(x, u)`. -/
  stageCost : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ
  /-- Mayer terminal cost `E(x(t_f))`. -/
  terminalCost : EuclideanSpace ℝ (Fin nx) → ℝ
  /-- State dynamics vector field `f(x, u)`. -/
  dynamics : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx)
  /-- Inequality path constraint function `h(x, u) ≥ 0`. -/
  pathConstr : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nc)

/-- Feasibility of `(x, u)` for `ocp : ContinuousOCP nx nu nc` on `[0, ocp.tf]`: initial value
`x(0) = x̄₀`, dynamics `x'(t) = f(x(t), u(t))`, and path constraints `0 ≤ h_j(x(t), u(t))`. -/
@[expose] def ContinuousOCP.IsFeasible {nx nu nc : ℕ} (ocp : ContinuousOCP nx nu nc)
    (x : ℝ → EuclideanSpace ℝ (Fin nx)) (u : ℝ → EuclideanSpace ℝ (Fin nu)) : Prop :=
  x 0 = ocp.x0 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) ocp.tf, HasDerivAt x (ocp.dynamics (x t) (u t)) t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) ocp.tf, ∀ j : Fin nc, 0 ≤ ocp.pathConstr (x t) (u t) j)

/-- Definitional unfolding of `ContinuousOCP.IsFeasible`. -/
lemma ContinuousOCP.isFeasible_def {nx nu nc : ℕ} (ocp : ContinuousOCP nx nu nc) :
    ocp.IsFeasible = fun x u ↦ x 0 = ocp.x0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) ocp.tf, HasDerivAt x (ocp.dynamics (x t) (u t)) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) ocp.tf, ∀ j : Fin nc, 0 ≤ ocp.pathConstr (x t) (u t) j) := rfl

/-- Characterization of `ContinuousOCP.IsFeasible`. -/
@[simp, grind =]
lemma ContinuousOCP.isFeasible_iff {nx nu nc : ℕ} (ocp : ContinuousOCP nx nu nc)
    (x : ℝ → EuclideanSpace ℝ (Fin nx)) (u : ℝ → EuclideanSpace ℝ (Fin nu)) :
    ocp.IsFeasible x u ↔ x 0 = ocp.x0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) ocp.tf, HasDerivAt x (ocp.dynamics (x t) (u t)) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) ocp.tf, ∀ j : Fin nc,
        0 ≤ ocp.pathConstr (x t) (u t) j) := by
  rw [ocp.isFeasible_def]

/-- Bolza objective functional `(∫ t in 0..ocp.tf, l(x(t), u(t))) + E(x(ocp.tf))` of a
continuous-time optimal control problem. -/
@[expose] noncomputable def ContinuousOCP.objective {nx nu nc : ℕ} (ocp : ContinuousOCP nx nu nc)
    (x : ℝ → EuclideanSpace ℝ (Fin nx)) (u : ℝ → EuclideanSpace ℝ (Fin nu)) : ℝ :=
  (∫ t in (0 : ℝ)..ocp.tf, ocp.stageCost (x t) (u t)) + ocp.terminalCost (x ocp.tf)

/-- Definitional unfolding of `ContinuousOCP.objective`. -/
lemma ContinuousOCP.objective_def {nx nu nc : ℕ} (ocp : ContinuousOCP nx nu nc) :
    ocp.objective = fun x u ↦
      (∫ t in (0 : ℝ)..ocp.tf, ocp.stageCost (x t) (u t)) + ocp.terminalCost (x ocp.tf) := rfl

/-- Evaluation formula for `ContinuousOCP.objective`. -/
@[simp, grind =]
lemma ContinuousOCP.objective_apply {nx nu nc : ℕ} (ocp : ContinuousOCP nx nu nc)
    (x : ℝ → EuclideanSpace ℝ (Fin nx)) (u : ℝ → EuclideanSpace ℝ (Fin nu)) :
    ocp.objective x u =
      (∫ t in (0 : ℝ)..ocp.tf, ocp.stageCost (x t) (u t)) + ocp.terminalCost (x ocp.tf) := rfl

/-- Scalar stiffness-induced minimal optimal control problem: minimize `1 - x(1)` subject to
`x(0) = 1`, `x'(t) = -u x(t)` on `[0, 1]`, and control bounds `0 ≤ u ≤ 30`. -/
@[expose] noncomputable def minimalExampleOCP : ContinuousOCP 1 1 2 where
  tf := 1
  x0 := !₂[1]
  stageCost := fun _ _ ↦ 0
  terminalCost := fun x ↦ 1 - x 0
  dynamics := fun x u ↦ -(u 0) • x
  pathConstr := fun _ u ↦ !₂[u 0, 30 - u 0]

/-- Definitional unfolding of `minimalExampleOCP`. -/
lemma minimalExampleOCP_def :
    minimalExampleOCP =
      ⟨1, !₂[1], fun _ _ ↦ 0, fun x ↦ 1 - x 0, fun x u ↦ -(u 0) • x,
        fun _ u ↦ !₂[u 0, 30 - u 0]⟩ := rfl

/-- For `minimalExampleOCP`, the stationary trajectory `x(t) ≡ 1` with constant control `u(t) ≡ 0`
is feasible with objective `0`, which lower-bounds the objective of every feasible constant-control
trajectory. -/
theorem minimalExampleOCP_optimal_const_control :
    let xStar : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ !₂[1]
    let uStar : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    minimalExampleOCP.IsFeasible xStar uStar ∧
      minimalExampleOCP.objective xStar uStar = 0 ∧
      ∀ (x : ℝ → EuclideanSpace ℝ (Fin 1)) (u₀ : EuclideanSpace ℝ (Fin 1)),
        minimalExampleOCP.IsFeasible x (fun _ ↦ u₀) →
        0 ≤ minimalExampleOCP.objective x (fun _ ↦ u₀) := by
  refine ⟨⟨rfl, fun t _ ↦ ?_, fun t _ j ↦ ?_⟩, ?_, fun x u₀ hfeas ↦ ?_⟩
  · simpa [minimalExampleOCP] using hasDerivAt_const t (!₂[1] : EuclideanSpace ℝ (Fin 1))
  · fin_cases j <;> simp [minimalExampleOCP]
  · simp [minimalExampleOCP]
  · have hu0 : 0 ≤ u₀ 0 := by
      have hc0 := hfeas.2.2 0 ⟨le_rfl, zero_le_one⟩ 0
      simpa [minimalExampleOCP] using hc0
    let c : ℝ := u₀ 0
    let g : ℝ → ℝ := fun t ↦ Real.exp (c * t) * (x t 0)
    have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g 0 t := by
      intro t ht
      have hxt : HasDerivAt (fun s ↦ x s 0) (-c * x t 0) t :=
        ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
          (hfeas.2.1 t ht)).congr_deriv (by simp [minimalExampleOCP, c, smul_eq_mul])
      have hexp : HasDerivAt (fun s ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t := by
        simpa [mul_comm] using (hasDerivAt_id t |>.const_mul c).exp
      exact (hexp.mul hxt).congr_deriv (by ring)
    have hg_const : g 1 = g 0 :=
      constant_of_has_deriv_right_zero
        (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hg_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
        1 ⟨zero_le_one, le_rfl⟩
    have hx0 : x 0 0 = 1 := by rw [hfeas.1]; simp [minimalExampleOCP]
    have hx1 : Real.exp c * x 1 0 = 1 := by simpa [g, hx0] using hg_const
    have hx1_le : x 1 0 ≤ 1 := by
      rw [show x 1 0 = Real.exp (-c) by rw [Real.exp_neg]; exact eq_inv_of_mul_eq_one_right hx1]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu0)
    simp only [ContinuousOCP.objective_apply, minimalExampleOCP, intervalIntegral.integral_zero,
      zero_add]
    linarith

end ContinuousTimeOCP

/-! ### 2. Direct Multiple Shooting Discretization & Implicit Runge–Kutta Residual -/

section MultipleShootingNLP

/-- Equidistant multiple-shooting integration step size `h = t_f / N`. -/
@[expose] noncomputable def shootingStepSize (tf : ℝ) (N : ℕ) : ℝ := tf / (N : ℝ)

/-- Definitional unfolding of `shootingStepSize`. -/
lemma shootingStepSize_def (tf : ℝ) (N : ℕ) : shootingStepSize tf N = tf / (N : ℝ) := rfl

/-- Evaluation formula for `shootingStepSize`. -/
@[simp, grind =]
lemma shootingStepSize_apply (tf : ℝ) (N : ℕ) : shootingStepSize tf N = tf / (N : ℝ) := rfl

/-- Nonnegativity of `shootingStepSize tf N` when `0 ≤ tf`. -/
lemma shootingStepSize_nonneg {tf : ℝ} (htf : 0 ≤ tf) (N : ℕ) : 0 ≤ shootingStepSize tf N :=
  div_nonneg htf (Nat.cast_nonneg N)

/-- Strict positivity of `shootingStepSize tf N` when `0 < tf` and `0 < N`. -/
lemma shootingStepSize_pos {tf : ℝ} (htf : 0 < tf) {N : ℕ} (hN : 0 < N) :
    0 < shootingStepSize tf N :=
  div_pos htf (Nat.cast_pos.mpr hN)

/-- Shooting grid time node `t_k = k * (t_f / N)` on an `N`-interval equidistant mesh. -/
@[expose] noncomputable def shootingTime (tf : ℝ) (N k : ℕ) : ℝ := (k : ℝ) * shootingStepSize tf N

/-- Definitional unfolding of `shootingTime`. -/
lemma shootingTime_def (tf : ℝ) (N : ℕ) :
    shootingTime tf N = fun k : ℕ ↦ (k : ℝ) * shootingStepSize tf N := rfl

/-- Evaluation formula for `shootingTime`. -/
@[simp, grind =]
lemma shootingTime_apply (tf : ℝ) (N k : ℕ) :
    shootingTime tf N k = (k : ℝ) * shootingStepSize tf N := rfl

/-- Initial shooting time node `t_0 = 0`. -/
lemma shootingTime_zero (tf : ℝ) (N : ℕ) : shootingTime tf N 0 = 0 := by simp

/-- Final shooting time node `t_N = t_f` whenever `N ≠ 0`. -/
lemma shootingTime_last (tf : ℝ) {N : ℕ} (hN : N ≠ 0) : shootingTime tf N N = tf := by
  rw [shootingTime_apply, shootingStepSize_apply, mul_div_cancel₀ tf (Nat.cast_ne_zero.mpr hN)]

/-- Adjacent shooting time spacing `t_{k+1} - t_k = h`. -/
lemma shootingTime_succ_sub (tf : ℝ) (N k : ℕ) :
    shootingTime tf N (k + 1) - shootingTime tf N k = shootingStepSize tf N := by
  rw [shootingTime_apply, shootingTime_apply]; push_cast; ring

/-- Monotonicity of shooting grid points `k ↦ t_k` when `0 ≤ tf`. -/
lemma shootingTime_mono {tf : ℝ} (htf : 0 ≤ tf) (N : ℕ) : Monotone (shootingTime tf N) :=
  fun _ _ hkl ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkl) (shootingStepSize_nonneg htf N)

/-- Every shooting grid point `t_k` with `k ≤ N` lies in `[0, t_f]` when `0 ≤ t_f`. -/
theorem shootingTime_mem_Icc {tf : ℝ} (htf : 0 ≤ tf) {N k : ℕ} (hk : k ≤ N) :
    shootingTime tf N k ∈ Set.Icc (0 : ℝ) tf := by
  refine ⟨mul_nonneg (Nat.cast_nonneg k) (shootingStepSize_nonneg htf N), ?_⟩
  rcases eq_or_ne N 0 with rfl | hN
  · obtain rfl : k = 0 := Nat.le_zero.mp hk
    simpa using htf
  · exact (shootingTime_mono htf N hk).trans_eq (shootingTime_last tf hN)

/-- Piecewise-constant control parametrization `u(t) = u_k` on `[t_k, t_{k+1})` for
`k ∈ {0, ..., N - 1}` (and `0` outside `[0, t_f)`). -/
@[expose] noncomputable def piecewiseConstControl {U : Type*} [AddCommMonoid U] {N : ℕ}
    (tf : ℝ) (u : Fin N → U) (t : ℝ) : U :=
  ∑ k : Fin N,
    if t ∈ Set.Ico (shootingTime tf N k) (shootingTime tf N (k + 1)) then u k else 0

/-- Definitional unfolding of `piecewiseConstControl`. -/
lemma piecewiseConstControl_def {U : Type*} [AddCommMonoid U] {N : ℕ} (tf : ℝ) (u : Fin N → U) :
    piecewiseConstControl tf u = fun t ↦
      ∑ k : Fin N,
        if t ∈ Set.Ico (shootingTime tf N k) (shootingTime tf N (k + 1)) then u k else 0 := rfl

/-- Evaluation formula for `piecewiseConstControl`. -/
@[simp, grind =]
lemma piecewiseConstControl_apply {U : Type*} [AddCommMonoid U] {N : ℕ}
    (tf : ℝ) (u : Fin N → U) (t : ℝ) :
    piecewiseConstControl tf u t =
      ∑ k : Fin N,
        if t ∈ Set.Ico (shootingTime tf N k) (shootingTime tf N (k + 1)) then u k else 0 := rfl

/-- On each half-open shooting subinterval `[t_k, t_{k+1})` (with `0 < tf`),
`piecewiseConstControl tf u t` evaluates to `u k`. -/
theorem piecewiseConstControl_eq_of_mem {U : Type*} [AddCommMonoid U] {N : ℕ}
    {tf : ℝ} (htf : 0 < tf) (u : Fin N → U) (k : Fin N)
    {t : ℝ} (ht : t ∈ Set.Ico (shootingTime tf N k) (shootingTime tf N (k + 1))) :
    piecewiseConstControl tf u t = u k := by
  rw [piecewiseConstControl_apply, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · split_ifs; rfl
  · intro j _ hjk
    have hnot : t ∉ Set.Ico (shootingTime tf N j) (shootingTime tf N (j + 1)) := by
      intro hj
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
      · have hle : shootingTime tf N (j + 1) ≤ shootingTime tf N k :=
          shootingTime_mono htf.le N hlt
        linarith [ht.1, hj.2]
      · have hle : shootingTime tf N (k + 1) ≤ shootingTime tf N j :=
          shootingTime_mono htf.le N hgt
        linarith [ht.2, hj.1]
    split_ifs; rfl

/-- Internal stage residual `x_k + h ∑_j a_{ij} f(z_{k,j}, u_k) - z_{k,i}` of a `d`-stage
Runge–Kutta step on interval `k`. -/
@[expose] def irkStageResidual {X U : Type*} [AddCommGroup X] [Module ℝ X] {d : ℕ}
    (T : ButcherTableau d) (f : X → U → X) (h : ℝ)
    (xk : X) (uk : U) (zk : Fin d → X) : Fin d → X :=
  fun i ↦ xk + h • ∑ j : Fin d, T.matrix i j • f (zk j) uk - zk i

/-- Definitional unfolding of `irkStageResidual`. -/
lemma irkStageResidual_def {X U : Type*} [AddCommGroup X] [Module ℝ X] {d : ℕ}
    (T : ButcherTableau d) (f : X → U → X) (h : ℝ) :
    irkStageResidual T f h =
      fun xk uk zk i ↦ xk + h • ∑ j : Fin d, T.matrix i j • f (zk j) uk - zk i := rfl

/-- Componentwise evaluation of `irkStageResidual`. -/
@[simp, grind =]
lemma irkStageResidual_apply {X U : Type*} [AddCommGroup X] [Module ℝ X] {d : ℕ}
    (T : ButcherTableau d) (f : X → U → X) (h : ℝ)
    (xk : X) (uk : U) (zk : Fin d → X) (i : Fin d) :
    irkStageResidual T f h xk uk zk i =
      xk + h • ∑ j : Fin d, T.matrix i j • f (zk j) uk - zk i := rfl

/-- Continuity step residual `x_k + h ∑_i b_i f(z_{k,i}, u_k) - x_{k+1}` of a `d`-stage
Runge–Kutta step on interval `k`. -/
@[expose] def irkStepResidual {X U : Type*} [AddCommGroup X] [Module ℝ X] {d : ℕ}
    (T : ButcherTableau d) (f : X → U → X) (h : ℝ)
    (xk xnext : X) (uk : U) (zk : Fin d → X) : X :=
  xk + h • ∑ i : Fin d, T.weights i • f (zk i) uk - xnext

/-- Definitional unfolding of `irkStepResidual`. -/
lemma irkStepResidual_def {X U : Type*} [AddCommGroup X] [Module ℝ X] {d : ℕ}
    (T : ButcherTableau d) (f : X → U → X) (h : ℝ) :
    irkStepResidual T f h =
      fun xk xnext uk zk ↦ xk + h • ∑ i : Fin d, T.weights i • f (zk i) uk - xnext := rfl

/-- Evaluation formula for `irkStepResidual`. -/
@[simp, grind =]
lemma irkStepResidual_apply {X U : Type*} [AddCommGroup X] [Module ℝ X] {d : ℕ}
    (T : ButcherTableau d) (f : X → U → X) (h : ℝ)
    (xk xnext : X) (uk : U) (zk : Fin d → X) :
    irkStepResidual T f h xk xnext uk zk =
      xk + h • ∑ i : Fin d, T.weights i • f (zk i) uk - xnext := rfl

/-- Equivalence between vanishing internal stage residual and `ButcherTableau.IsStageSolution`. -/
theorem irkStageResidual_eq_zero_iff {X U : Type*} [AddCommGroup X] [Module ℝ X] {d : ℕ}
    (T : ButcherTableau d) (f : X → U → X) (h : ℝ) (xk : X) (uk : U) (zk : Fin d → X) :
    irkStageResidual T f h xk uk zk = 0 ↔ T.IsStageSolution (fun x ↦ f x uk) h xk zk := by
  rw [funext_iff, T.isStageSolution_iff_forall]
  exact forall_congr' fun i ↦ by rw [irkStageResidual_apply, Pi.zero_apply, sub_eq_zero]

/-- Equivalence between vanishing continuity step residual and `ButcherTableau.stageOut`. -/
theorem irkStepResidual_eq_zero_iff {X U : Type*} [AddCommGroup X] [Module ℝ X] {d : ℕ}
    (T : ButcherTableau d) (f : X → U → X) (h : ℝ) (xk xnext : X) (uk : U) (zk : Fin d → X) :
    irkStepResidual T f h xk xnext uk zk = 0 ↔
      xnext = T.stageOut (fun x ↦ f x uk) h xk zk := by
  rw [irkStepResidual_apply, sub_eq_zero, eq_comm, T.stageOut_apply]

/-- Combined implicit Runge–Kutta residual equivalence: both `irkStageResidual` and
`irkStepResidual` vanish if and only if `zk` is a stage solution and `xnext` equals
`T.stageOut (fun x ↦ f x uk) h xk zk`. -/
theorem irkResidual_eq_zero_iff {X U : Type*} [AddCommGroup X] [Module ℝ X] {d : ℕ}
    (T : ButcherTableau d) (f : X → U → X) (h : ℝ) (xk xnext : X) (uk : U) (zk : Fin d → X) :
    irkStageResidual T f h xk uk zk = 0 ∧ irkStepResidual T f h xk xnext uk zk = 0 ↔
      T.IsStageSolution (fun x ↦ f x uk) h xk zk ∧
        xnext = T.stageOut (fun x ↦ f x uk) h xk zk :=
  and_congr (irkStageResidual_eq_zero_iff T f h xk uk zk)
    (irkStepResidual_eq_zero_iff T f h xk xnext uk zk)

/-- Direct multiple-shooting nonlinear program discretizing `ocp : ContinuousOCP nx nu nc` over
`N` shooting intervals using a `d`-stage embedded Runge–Kutta pair `tableau` and NLP objective
`nlpCost`. -/
@[ext]
structure DirectShootingNLP (nx nu nc d N : ℕ) where
  /-- Underlying continuous-time optimal control problem. -/
  ocp : ContinuousOCP nx nu nc
  /-- Embedded Runge–Kutta Butcher tableau used for integration and error estimation. -/
  tableau : EmbeddedButcherTableau d
  /-- Discretized NLP objective function `J(w)` over shooting nodes, stages, and controls. -/
  nlpCost : (Fin (N + 1) → EuclideanSpace ℝ (Fin nx)) →
    (Fin N → Fin d → EuclideanSpace ℝ (Fin nx)) →
    (Fin N → EuclideanSpace ℝ (Fin nu)) → ℝ

/-- Feasibility of shooting nodes `x`, stage variables `z`, and piecewise-constant controls `u`
for `nlp : DirectShootingNLP nx nu nc d N`: positive interval count `0 < N`, initial value
`x_0 = x̄₀`, Runge–Kutta stage equations, shooting continuity `x_{k+1} = Φ^{out}(x_k, u_k, z_k)`,
and path constraints `0 ≤ h_j(x_k, u_k)` and `0 ≤ h_j(z_{k,i}, u_k)` across nodes and stages. -/
@[expose] def DirectShootingNLP.IsFeasible {nx nu nc d N : ℕ} (nlp : DirectShootingNLP nx nu nc d N)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (z : Fin N → Fin d → EuclideanSpace ℝ (Fin nx))
    (u : Fin N → EuclideanSpace ℝ (Fin nu)) : Prop :=
  0 < N ∧ x 0 = nlp.ocp.x0 ∧
    (∀ k : Fin N, nlp.tableau.toButcherTableau.IsStageSolution
      (fun s ↦ nlp.ocp.dynamics s (u k)) (shootingStepSize nlp.ocp.tf N) (x k.castSucc) (z k)) ∧
    (∀ k : Fin N, x k.succ = nlp.tableau.toButcherTableau.stageOut
      (fun s ↦ nlp.ocp.dynamics s (u k)) (shootingStepSize nlp.ocp.tf N) (x k.castSucc) (z k)) ∧
    (∀ k : Fin N, ∀ j : Fin nc, 0 ≤ nlp.ocp.pathConstr (x k.castSucc) (u k) j) ∧
    (∀ k : Fin N, ∀ i : Fin d, ∀ j : Fin nc, 0 ≤ nlp.ocp.pathConstr (z k i) (u k) j)

/-- Definitional unfolding of `DirectShootingNLP.IsFeasible`. -/
lemma DirectShootingNLP.isFeasible_def {nx nu nc d N : ℕ} (nlp : DirectShootingNLP nx nu nc d N) :
    nlp.IsFeasible = fun x z u ↦ 0 < N ∧ x 0 = nlp.ocp.x0 ∧
      (∀ k : Fin N, nlp.tableau.toButcherTableau.IsStageSolution
        (fun s ↦ nlp.ocp.dynamics s (u k))
        (shootingStepSize nlp.ocp.tf N) (x k.castSucc) (z k)) ∧
      (∀ k : Fin N, x k.succ = nlp.tableau.toButcherTableau.stageOut
        (fun s ↦ nlp.ocp.dynamics s (u k))
        (shootingStepSize nlp.ocp.tf N) (x k.castSucc) (z k)) ∧
      (∀ k : Fin N, ∀ j : Fin nc, 0 ≤ nlp.ocp.pathConstr (x k.castSucc) (u k) j) ∧
      (∀ k : Fin N, ∀ i : Fin d, ∀ j : Fin nc,
        0 ≤ nlp.ocp.pathConstr (z k i) (u k) j) := rfl

/-- Characterization of `DirectShootingNLP.IsFeasible`. -/
@[simp, grind =]
lemma DirectShootingNLP.isFeasible_iff {nx nu nc d N : ℕ} (nlp : DirectShootingNLP nx nu nc d N)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (z : Fin N → Fin d → EuclideanSpace ℝ (Fin nx))
    (u : Fin N → EuclideanSpace ℝ (Fin nu)) :
    nlp.IsFeasible x z u ↔ 0 < N ∧ x 0 = nlp.ocp.x0 ∧
      (∀ k : Fin N, nlp.tableau.toButcherTableau.IsStageSolution
        (fun s ↦ nlp.ocp.dynamics s (u k))
        (shootingStepSize nlp.ocp.tf N) (x k.castSucc) (z k)) ∧
      (∀ k : Fin N, x k.succ = nlp.tableau.toButcherTableau.stageOut
        (fun s ↦ nlp.ocp.dynamics s (u k))
        (shootingStepSize nlp.ocp.tf N) (x k.castSucc) (z k)) ∧
      (∀ k : Fin N, ∀ j : Fin nc, 0 ≤ nlp.ocp.pathConstr (x k.castSucc) (u k) j) ∧
      (∀ k : Fin N, ∀ i : Fin d, ∀ j : Fin nc,
        0 ≤ nlp.ocp.pathConstr (z k i) (u k) j) := by
  rw [nlp.isFeasible_def]

/-- Equivalence between `DirectShootingNLP.IsFeasible` and the implicit Runge–Kutta residual
formulation `G_IRK(x_k, x_{k+1}, u_k, z_k) = 0`. -/
theorem DirectShootingNLP.isFeasible_iff_irkResidual {nx nu nc d N : ℕ}
    (nlp : DirectShootingNLP nx nu nc d N)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (z : Fin N → Fin d → EuclideanSpace ℝ (Fin nx))
    (u : Fin N → EuclideanSpace ℝ (Fin nu)) :
    nlp.IsFeasible x z u ↔ 0 < N ∧ x 0 = nlp.ocp.x0 ∧
      (∀ k : Fin N,
        irkStageResidual nlp.tableau.toButcherTableau nlp.ocp.dynamics
            (shootingStepSize nlp.ocp.tf N) (x k.castSucc) (u k) (z k) = 0 ∧
          irkStepResidual nlp.tableau.toButcherTableau nlp.ocp.dynamics
            (shootingStepSize nlp.ocp.tf N) (x k.castSucc) (x k.succ) (u k) (z k) = 0) ∧
      (∀ k : Fin N, ∀ j : Fin nc, 0 ≤ nlp.ocp.pathConstr (x k.castSucc) (u k) j) ∧
      (∀ k : Fin N, ∀ i : Fin d, ∀ j : Fin nc,
        0 ≤ nlp.ocp.pathConstr (z k i) (u k) j) := by
  rw [nlp.isFeasible_iff]
  simp_rw [irkResidual_eq_zero_iff, forall_and]
  tauto

/-- Runge–Kutta quadrature discretization of the continuous Bolza objective functional over `N`
multiple-shooting intervals with step size `h = t_f / N` and quadrature weights `T.weights`. -/
@[expose] noncomputable def quadratureNLPCost {nx nu nc d : ℕ}
    (ocp : ContinuousOCP nx nu nc) (T : ButcherTableau d) (N : ℕ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (z : Fin N → Fin d → EuclideanSpace ℝ (Fin nx))
    (u : Fin N → EuclideanSpace ℝ (Fin nu)) : ℝ :=
  (∑ k : Fin N, shootingStepSize ocp.tf N *
      ∑ i : Fin d, T.weights i * ocp.stageCost (z k i) (u k)) +
    ocp.terminalCost (x (Fin.last N))

/-- Definitional unfolding of `quadratureNLPCost`. -/
lemma quadratureNLPCost_def {nx nu nc d : ℕ}
    (ocp : ContinuousOCP nx nu nc) (T : ButcherTableau d) (N : ℕ) :
    quadratureNLPCost ocp T N = fun x z u ↦
      (∑ k : Fin N, shootingStepSize ocp.tf N *
          ∑ i : Fin d, T.weights i * ocp.stageCost (z k i) (u k)) +
        ocp.terminalCost (x (Fin.last N)) := rfl

/-- Evaluation formula for `quadratureNLPCost`. -/
@[simp, grind =]
lemma quadratureNLPCost_apply {nx nu nc d : ℕ}
    (ocp : ContinuousOCP nx nu nc) (T : ButcherTableau d) (N : ℕ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (z : Fin N → Fin d → EuclideanSpace ℝ (Fin nx))
    (u : Fin N → EuclideanSpace ℝ (Fin nu)) :
    quadratureNLPCost ocp T N x z u =
      (∑ k : Fin N, shootingStepSize ocp.tf N *
          ∑ i : Fin d, T.weights i * ocp.stageCost (z k i) (u k)) +
        ocp.terminalCost (x (Fin.last N)) := rfl

end MultipleShootingNLP

/-! ### 3. Embedded Runge–Kutta Error Estimator, FSAL Extension & Step-Size Erratum -/

section EmbeddedErrorEstimator

/-- Local integration error estimate `ê_k(x_k, u_k, z_k) = x̂_{k+1} - x_{k+1}` on a single
multiple-shooting interval for an embedded Runge–Kutta tableau `E`. -/
@[expose] def intervalErrorEstimate {X U : Type*} [AddCommGroup X] [Module ℝ X] {d : ℕ}
    (E : EmbeddedButcherTableau d) (f : X → U → X) (h : ℝ) (xk : X) (uk : U) (zk : Fin d → X) :
    X :=
  E.errorEstimate (fun s ↦ f s uk) h xk zk

/-- Definitional unfolding of `intervalErrorEstimate`. -/
lemma intervalErrorEstimate_def {X U : Type*} [AddCommGroup X] [Module ℝ X] {d : ℕ}
    (E : EmbeddedButcherTableau d) (f : X → U → X) (h : ℝ) :
    intervalErrorEstimate E f h = fun xk uk zk ↦ E.errorEstimate (fun s ↦ f s uk) h xk zk := rfl

/-- Evaluation formula for `intervalErrorEstimate`. -/
@[simp, grind =]
lemma intervalErrorEstimate_apply {X U : Type*} [AddCommGroup X] [Module ℝ X] {d : ℕ}
    (E : EmbeddedButcherTableau d) (f : X → U → X) (h : ℝ) (xk : X) (uk : U) (zk : Fin d → X) :
    intervalErrorEstimate E f h xk uk zk = E.errorEstimate (fun s ↦ f s uk) h xk zk := rfl

/-- Endpoint difference formula `ê_k(x_k, u_k, z_k) = x̂_{k+1} - x_{k+1}` for
`intervalErrorEstimate`. -/
theorem intervalErrorEstimate_eq_embedded_sub_primary
    {X U : Type*} [AddCommGroup X] [Module ℝ X] {d : ℕ}
    (E : EmbeddedButcherTableau d) (f : X → U → X) (h : ℝ) (xk : X) (uk : U) (zk : Fin d → X) :
    intervalErrorEstimate E f h xk uk zk =
      E.embeddedStageOut (fun s ↦ f s uk) h xk zk -
        E.toButcherTableau.stageOut (fun s ↦ f s uk) h xk zk :=
  E.errorEstimate_apply (fun s ↦ f s uk) h xk zk

/-- Repaired stage-sum expansion `ê_k(x_k, u_k, z_k) = h • ∑_i (b̂_i - b_i) • f(z_{k,i}, u_k)`,
restoring the step-size factor `h` omitted in the unscaled formula of the source preprint. -/
theorem intervalErrorEstimate_eq_h_smul_sum
    {X U : Type*} [AddCommGroup X] [Module ℝ X] {d : ℕ}
    (E : EmbeddedButcherTableau d) (f : X → U → X) (h : ℝ) (xk : X) (uk : U) (zk : Fin d → X) :
    intervalErrorEstimate E f h xk uk zk =
      h • ∑ i : Fin d, (E.embeddedWeights i - E.weights i) • f (zk i) uk :=
  E.errorEstimate_eq_smul_sum (fun s ↦ f s uk) h xk zk

/-- Vanishing of `intervalErrorEstimate` at zero step size `h = 0`. -/
lemma intervalErrorEstimate_zero_step {X U : Type*} [AddCommGroup X] [Module ℝ X] {d : ℕ}
    (E : EmbeddedButcherTableau d) (f : X → U → X) (xk : X) (uk : U) (zk : Fin d → X) :
    intervalErrorEstimate E f 0 xk uk zk = 0 :=
  E.errorEstimate_zero_step (fun s ↦ f s uk) xk zk

/-- **Erratum counterexample**: in `arXiv:2503.12621`, the second line of the embedded error
formula drops the step size `h`. On `heunEulerTableau` at step size `h = 1 / 2`, initial state
`x₀ = e₀`, constant control `u₀ = e₀`, linear dynamics `f(x, u) = -u₀ x`, and exact explicit
stages `z₀`, `z₀` solves the stage equations while `intervalErrorEstimate` at
`heunEulerTableau f h x₀ u₀ z₀` differs from `∑ i, (b̂_i - b_i) • f(z_{0,i}, u₀)`. -/
theorem errata_eq7b_missing_step_size_h :
    ∃ (h : ℝ) (x₀ u₀ : EuclideanSpace ℝ (Fin 1))
      (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (z₀ : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      h = 1 / 2 ∧ x₀ = EuclideanSpace.single 0 (1 : ℝ) ∧ u₀ = EuclideanSpace.single 0 (1 : ℝ) ∧
        f = (fun x u ↦ -(u 0) • x) ∧
        z₀ = heunEulerTableau.toButcherTableau.explicitStages (fun s ↦ f s u₀) h x₀ ∧
        heunEulerTableau.toButcherTableau.IsStageSolution (fun s ↦ f s u₀) h x₀ z₀ ∧
        intervalErrorEstimate heunEulerTableau f h x₀ u₀ z₀ ≠
          ∑ i : Fin 2,
            (heunEulerTableau.embeddedWeights i - heunEulerTableau.weights i) • f (z₀ i) u₀ := by
  let h : ℝ := 1 / 2
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let u₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x u ↦ -(u 0) • x
  let z₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    heunEulerTableau.toButcherTableau.explicitStages (fun s ↦ f s u₀) h x₀
  refine ⟨h, x₀, u₀, f, z₀, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [heunEulerTableau_toButcherTableau]
    exact heunTableau.isStageSolution_explicitStages heunTableau_isExplicit (fun s ↦ f s u₀) h x₀
  · intro heq
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    dsimp only [z₀] at hcoord
    rw [intervalErrorEstimate_apply, heunEulerTableau_errorEstimate_explicitStages,
      Fin.sum_univ_two] at hcoord
    simp only [Fin.isValue, heunEulerTableau_embeddedWeights_zero,
      heunEulerTableau_embeddedWeights_one, heunEulerTableau_toButcherTableau,
      heunTableau_weights_apply, heunTableau_explicitStages_zero,
      heunTableau_explicitStages_one, f, h, x₀, u₀, PiLp.smul_apply, PiLp.sub_apply,
      PiLp.add_apply, EuclideanSpace.single, PiLp.single_eq_same, smul_eq_mul] at hcoord
    norm_num at hcoord

/-- Classical Butcher properties of the Heun–Euler 2(1) embedded pair: explicitness, node
consistency, order 2 for the primary Heun tableau, order 1 for the embedded Euler tableau, and
failure of order 2 for the embedded Euler tableau. -/
theorem heunEuler_pair_order_properties :
    heunEulerTableau.toButcherTableau.IsExplicit ∧
      heunEulerTableau.toButcherTableau.IsNodeConsistent ∧
      heunEulerTableau.toButcherTableau.IsOrderTwo ∧
      heunEulerTableau.embeddedTableau.IsOrderOne ∧
      ¬ heunEulerTableau.embeddedTableau.IsOrderTwo :=
  ⟨heunTableau_isExplicit, heunTableau_isNodeConsistent, heunEulerTableau_isOrderTwo,
    heunEulerTableau_embedded_isOrderOne, not_heunEulerTableau_embedded_isOrderTwo⟩

/-- For any shooting NLP built from a zero-node embedded extension `T.extendWithZeroNode γ₀ bHat`,
the initial stage `z_{k,0}` on every shooting interval coincides with the shooting node `x_k`. -/
theorem zeroNodeExtension_shooting_stage_zero_eq {nx nu nc s N : ℕ}
    (T : ButcherTableau s) (γ₀ : ℝ) (bHat : Fin s → ℝ)
    (nlp : DirectShootingNLP nx nu nc (s + 1) N)
    (htab : nlp.tableau = T.extendWithZeroNode γ₀ bHat)
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)}
    {z : Fin N → Fin (s + 1) → EuclideanSpace ℝ (Fin nx)}
    {u : Fin N → EuclideanSpace ℝ (Fin nu)}
    (hfeas : nlp.IsFeasible x z u) (k : Fin N) : z k 0 = x k.castSucc := by
  have hk := (nlp.isFeasible_iff x z u).mp hfeas |>.2.2.1 k
  rw [htab] at hk
  exact ButcherTableau.extendWithZeroNode_stage_zero_eq hk

/-- **First-Same-As-Last (FSAL) shooting stage reuse**: if `T` is a stiffly accurate `(s + 1)`-stage
tableau and `nlp` uses `T.extendWithZeroNode γ₀ bHat` along a feasible shooting trajectory with
continuous control across the interface (`u_{k+1} = u_k`), then the first stage `z_{k+1,0}` and its
dynamics evaluation `f(z_{k+1,0}, u_{k+1})` coincide with the final stage `z_{k,s+1}` and dynamics
evaluation `f(z_{k,s+1}, u_k)` of the preceding interval. -/
theorem zeroNodeExtension_shooting_fsal_reuse {nx nu nc s N : ℕ}
    {T : ButcherTableau (s + 1)} (hSA : T.IsStifflyAccurate)
    (γ₀ : ℝ) (bHat : Fin (s + 1) → ℝ) (nlp : DirectShootingNLP nx nu nc (s + 2) (N + 1))
    (htab : nlp.tableau = T.extendWithZeroNode γ₀ bHat)
    {x : Fin (N + 2) → EuclideanSpace ℝ (Fin nx)}
    {z : Fin (N + 1) → Fin (s + 2) → EuclideanSpace ℝ (Fin nx)}
    {u : Fin (N + 1) → EuclideanSpace ℝ (Fin nu)}
    (hfeas : nlp.IsFeasible x z u) (k : Fin N) (hu : u k.succ = u k.castSucc) :
    z k.succ 0 = z k.castSucc (Fin.last (s + 1)) ∧
      nlp.ocp.dynamics (z k.succ 0) (u k.succ) =
        nlp.ocp.dynamics (z k.castSucc (Fin.last (s + 1))) (u k.castSucc) := by
  obtain ⟨_, _, hstages, hcont, _⟩ := (nlp.isFeasible_iff x z u).mp hfeas
  have hprev := hstages k.castSucc
  have hcurr := hstages k.succ
  have hxnext := hcont k.castSucc
  rw [htab] at hprev hcurr hxnext
  have hprev_base :
      T.IsStageSolution (fun y ↦ nlp.ocp.dynamics y (u k.castSucc))
        (shootingStepSize nlp.ocp.tf (N + 1))
        (x k.castSucc.castSucc) (fun i ↦ z k.castSucc i.succ) :=
    ((ButcherTableau.extendWithZeroNode_isStageSolution_iff T γ₀ bHat
      (fun y ↦ nlp.ocp.dynamics y (u k.castSucc))
      (shootingStepSize nlp.ocp.tf (N + 1)) (x k.castSucc.castSucc) (z k.castSucc)).mp hprev).2
  have hxcurr :
      x k.succ.castSucc =
        T.stageOut (fun y ↦ nlp.ocp.dynamics y (u k.castSucc))
          (shootingStepSize nlp.ocp.tf (N + 1))
          (x k.castSucc.castSucc) (fun i ↦ z k.castSucc i.succ) := by
    rw [Fin.castSucc_succ, hxnext]
    exact ButcherTableau.extendWithZeroNode_stageOut_eq T γ₀ bHat
      (fun y ↦ nlp.ocp.dynamics y (u k.castSucc))
      (shootingStepSize nlp.ocp.tf (N + 1)) (x k.castSucc.castSucc) (z k.castSucc)
  simpa [Fin.succ_last] using
    ButcherTableau.extendWithZeroNode_fsal_stage_reuse hSA hprev_base hxcurr hcurr hu

end EmbeddedErrorEstimator

/-! ### 4. Generalized Norm Error Regularization, Asymptotic Box Constraints & Discussion -/

section GeneralizedNormRegularization

/-- Stacked embedded error vector `Ê(w) = [ê_0, ..., ê_{N-1}]^T` indexed over
`(k, i) : Fin N × Fin nx`. -/
@[expose] def stackedErrorVector {nx nu d N : ℕ} (E : EmbeddedButcherTableau d)
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (h : ℝ) (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (z : Fin N → Fin d → EuclideanSpace ℝ (Fin nx))
    (u : Fin N → EuclideanSpace ℝ (Fin nu)) : Fin N × Fin nx → ℝ :=
  fun ki ↦ intervalErrorEstimate E f h (x ki.1.castSucc) (u ki.1) (z ki.1) ki.2

/-- Definitional unfolding of `stackedErrorVector`. -/
lemma stackedErrorVector_def {nx nu d N : ℕ} (E : EmbeddedButcherTableau d)
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (h : ℝ) :
    stackedErrorVector (N := N) E f h =
      fun x z u ki ↦ intervalErrorEstimate E f h (x ki.1.castSucc) (u ki.1) (z ki.1) ki.2 := rfl

/-- Componentwise evaluation formula for `stackedErrorVector`. -/
@[simp, grind =]
lemma stackedErrorVector_apply {nx nu d N : ℕ} (E : EmbeddedButcherTableau d)
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (h : ℝ) (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (z : Fin N → Fin d → EuclideanSpace ℝ (Fin nx))
    (u : Fin N → EuclideanSpace ℝ (Fin nu)) (ki : Fin N × Fin nx) :
    stackedErrorVector E f h x z u ki =
      intervalErrorEstimate E f h (x ki.1.castSucc) (u ki.1) (z ki.1) ki.2 := rfl

/-- Characterization of `stackedErrorVector = 0` as vanishing of every interval error estimate. -/
theorem stackedErrorVector_eq_zero_iff {nx nu d N : ℕ} (E : EmbeddedButcherTableau d)
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (h : ℝ) (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (z : Fin N → Fin d → EuclideanSpace ℝ (Fin nx))
    (u : Fin N → EuclideanSpace ℝ (Fin nu)) :
    stackedErrorVector E f h x z u = 0 ↔
      ∀ k : Fin N, intervalErrorEstimate E f h (x k.castSucc) (u k) (z k) = 0 := by
  rw [funext_iff]
  refine ⟨fun h0 k ↦ PiLp.ext fun i ↦ h0 (k, i), fun hk ki ↦ ?_⟩
  rw [stackedErrorVector_apply, hk]
  rfl

/-- Single-tuning normalized error bound `E_max(e_max) = e_max · [ω, ..., ω]^T` determined by a
scalar relative error tolerance `e_max` and a state scaling vector `ω ∈ ℝ^{n_x}`. -/
@[expose] def singleTuningErrorBound {nx : ℕ} (N : ℕ) (emax : ℝ) (ω : EuclideanSpace ℝ (Fin nx)) :
    Fin N × Fin nx → ℝ :=
  fun ki ↦ emax * ω ki.2

/-- Definitional unfolding of `singleTuningErrorBound`. -/
lemma singleTuningErrorBound_def {nx : ℕ} (N : ℕ) (emax : ℝ) (ω : EuclideanSpace ℝ (Fin nx)) :
    singleTuningErrorBound N emax ω = fun ki ↦ emax * ω ki.2 := rfl

/-- Componentwise evaluation of `singleTuningErrorBound`. -/
@[simp, grind =]
lemma singleTuningErrorBound_apply {nx : ℕ} (N : ℕ)
    (emax : ℝ) (ω : EuclideanSpace ℝ (Fin nx)) (ki : Fin N × Fin nx) :
    singleTuningErrorBound N emax ω ki = emax * ω ki.2 := rfl

/-- Strict positivity of `singleTuningErrorBound N emax ω` for `0 < emax` and strictly positive
weights `0 < ω i`. -/
lemma singleTuningErrorBound_pos {nx : ℕ} (N : ℕ) {emax : ℝ} (hemax : 0 < emax)
    {ω : EuclideanSpace ℝ (Fin nx)} (hω : ∀ i : Fin nx, 0 < ω i) (ki : Fin N × Fin nx) :
    0 < singleTuningErrorBound N emax ω ki :=
  mul_pos hemax (hω ki.2)

/-- Generalized `(p, q)`-norm integration error regularization penalty
`φ(w; E_max, p, q) = ‖diag(E_max)⁻¹ Ê(w)‖_p^q`. -/
@[expose] noncomputable def errorRegularizationCost {nx nu d N : ℕ} (E : EmbeddedButcherTableau d)
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (h : ℝ) (Emax : Fin N × Fin nx → ℝ) (p q : ℝ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (z : Fin N → Fin d → EuclideanSpace ℝ (Fin nx))
    (u : Fin N → EuclideanSpace ℝ (Fin nu)) : ℝ :=
  Optimization.weightedLpPenalty Emax (stackedErrorVector E f h x z u) p q

/-- Definitional unfolding of `errorRegularizationCost`. -/
lemma errorRegularizationCost_def {nx nu d N : ℕ} (E : EmbeddedButcherTableau d)
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (h : ℝ) (Emax : Fin N × Fin nx → ℝ) (p q : ℝ) :
    errorRegularizationCost (N := N) E f h Emax p q =
      fun x z u ↦ Optimization.weightedLpPenalty Emax (stackedErrorVector E f h x z u) p q := rfl

/-- Evaluation formula for `errorRegularizationCost`. -/
@[simp, grind =]
lemma errorRegularizationCost_apply {nx nu d N : ℕ} (E : EmbeddedButcherTableau d)
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (h : ℝ) (Emax : Fin N × Fin nx → ℝ) (p q : ℝ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (z : Fin N → Fin d → EuclideanSpace ℝ (Fin nx))
    (u : Fin N → EuclideanSpace ℝ (Fin nu)) :
    errorRegularizationCost E f h Emax p q x z u =
      Optimization.weightedLpPenalty Emax (stackedErrorVector E f h x z u) p q := rfl

/-- Nonnegativity of `errorRegularizationCost`. -/
theorem errorRegularizationCost_nonneg {nx nu d N : ℕ} (E : EmbeddedButcherTableau d)
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (h : ℝ) (Emax : Fin N × Fin nx → ℝ) (p q : ℝ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (z : Fin N → Fin d → EuclideanSpace ℝ (Fin nx))
    (u : Fin N → EuclideanSpace ℝ (Fin nu)) :
    0 ≤ errorRegularizationCost E f h Emax p q x z u :=
  Optimization.weightedLpPenalty_nonneg Emax (stackedErrorVector E f h x z u) p q

/-- For `0 < p`, `0 < q`, and nonvanishing tolerances `Emax ki ≠ 0`, `errorRegularizationCost`
vanishes if and only if `stackedErrorVector E f h x z u = 0`. -/
theorem errorRegularizationCost_eq_zero_iff {nx nu d N : ℕ} (E : EmbeddedButcherTableau d)
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (h : ℝ) {Emax : Fin N × Fin nx → ℝ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hEmax : ∀ ki : Fin N × Fin nx, Emax ki ≠ 0)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (z : Fin N → Fin d → EuclideanSpace ℝ (Fin nx))
    (u : Fin N → EuclideanSpace ℝ (Fin nu)) :
    errorRegularizationCost E f h Emax p q x z u = 0 ↔
      stackedErrorVector E f h x z u = 0 :=
  Optimization.weightedLpPenalty_eq_zero_iff hp hq hEmax

/-- Regularized NLP objective `J(w) + φ(w; E_max, p, q)` for a direct multiple-shooting NLP
`nlp : DirectShootingNLP nx nu nc d N`. -/
@[expose] noncomputable def DirectShootingNLP.regularizedObjective {nx nu nc d N : ℕ}
    (nlp : DirectShootingNLP nx nu nc d N) (Emax : Fin N × Fin nx → ℝ) (p q : ℝ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (z : Fin N → Fin d → EuclideanSpace ℝ (Fin nx))
    (u : Fin N → EuclideanSpace ℝ (Fin nu)) : ℝ :=
  nlp.nlpCost x z u + errorRegularizationCost nlp.tableau nlp.ocp.dynamics
    (shootingStepSize nlp.ocp.tf N) Emax p q x z u

/-- Definitional unfolding of `DirectShootingNLP.regularizedObjective`. -/
lemma DirectShootingNLP.regularizedObjective_def {nx nu nc d N : ℕ}
    (nlp : DirectShootingNLP nx nu nc d N) (Emax : Fin N × Fin nx → ℝ) (p q : ℝ) :
    nlp.regularizedObjective Emax p q = fun x z u ↦ nlp.nlpCost x z u +
      errorRegularizationCost nlp.tableau nlp.ocp.dynamics
        (shootingStepSize nlp.ocp.tf N) Emax p q x z u := rfl

/-- Evaluation formula for `DirectShootingNLP.regularizedObjective`. -/
@[simp, grind =]
lemma DirectShootingNLP.regularizedObjective_apply {nx nu nc d N : ℕ}
    (nlp : DirectShootingNLP nx nu nc d N) (Emax : Fin N × Fin nx → ℝ) (p q : ℝ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (z : Fin N → Fin d → EuclideanSpace ℝ (Fin nx))
    (u : Fin N → EuclideanSpace ℝ (Fin nu)) :
    nlp.regularizedObjective Emax p q x z u = nlp.nlpCost x z u +
      errorRegularizationCost nlp.tableau nlp.ocp.dynamics
        (shootingStepSize nlp.ocp.tf N) Emax p q x z u := rfl

/-- The regularized NLP objective always dominates the unregularized NLP objective. -/
theorem DirectShootingNLP.nlpCost_le_regularizedObjective {nx nu nc d N : ℕ}
    (nlp : DirectShootingNLP nx nu nc d N) (Emax : Fin N × Fin nx → ℝ) (p q : ℝ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (z : Fin N → Fin d → EuclideanSpace ℝ (Fin nx))
    (u : Fin N → EuclideanSpace ℝ (Fin nu)) :
    nlp.nlpCost x z u ≤ nlp.regularizedObjective Emax p q x z u :=
  le_add_of_nonneg_right
    (errorRegularizationCost_nonneg nlp.tableau nlp.ocp.dynamics
      (shootingStepSize nlp.ocp.tf N) Emax p q x z u)

/-- Exact scaling law with respect to the single tuning parameter `emax > 0` for `0 < p`:
`errorRegularizationCost E f h (singleTuningErrorBound N emax ω) p q x z u = emax ^ (-q) * ...`. -/
theorem errorRegularizationCost_singleTuning_scale {nx nu d N : ℕ} (E : EmbeddedButcherTableau d)
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (h : ℝ) {emax : ℝ} (hemax : 0 < emax) (ω : EuclideanSpace ℝ (Fin nx))
    {p : ℝ} (hp : 0 < p) (q : ℝ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (z : Fin N → Fin d → EuclideanSpace ℝ (Fin nx))
    (u : Fin N → EuclideanSpace ℝ (Fin nu)) :
    errorRegularizationCost E f h (singleTuningErrorBound N emax ω) p q x z u =
      emax ^ (-q) * errorRegularizationCost E f h (fun ki ↦ ω ki.2) p q x z u := by
  let e := stackedErrorVector E f h x z u
  have hinv_nonneg : 0 ≤ emax⁻¹ := (inv_pos.mpr hemax).le
  rw [errorRegularizationCost_apply, errorRegularizationCost_apply,
    Optimization.weightedLpPenalty_apply, Optimization.weightedLpPenalty_apply]
  change (∑ ki : Fin N × Fin nx, |e ki / singleTuningErrorBound N emax ω ki| ^ p) ^ (q / p) =
    emax ^ (-q) * (∑ ki : Fin N × Fin nx, |e ki / ω ki.2| ^ p) ^ (q / p)
  have hterm : ∀ ki : Fin N × Fin nx,
      |e ki / singleTuningErrorBound N emax ω ki| ^ p = emax⁻¹ ^ p * |e ki / ω ki.2| ^ p :=
    fun ki ↦ by
      have hdiv : e ki / singleTuningErrorBound N emax ω ki = emax⁻¹ * (e ki / ω ki.2) := by
        rw [singleTuningErrorBound_apply]; ring
      rw [hdiv, abs_mul, abs_of_pos (inv_pos.mpr hemax), Real.mul_rpow hinv_nonneg (abs_nonneg _)]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg hinv_nonneg p)
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
    ← Real.rpow_mul hinv_nonneg, mul_div_cancel₀ q hp.ne', ← Real.rpow_neg_eq_inv_rpow]

/-- Strict antitonicity of `errorRegularizationCost` in the single tuning parameter `emax > 0`
whenever `0 < p`, `0 < q`, every state weight `ω i` is nonzero, and the stacked error vector
does not vanish identically. -/
theorem errorRegularizationCost_singleTuning_strictAnti {nx nu d N : ℕ}
    (E : EmbeddedButcherTableau d)
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (h : ℝ) (ω : EuclideanSpace ℝ (Fin nx)) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hω : ∀ i : Fin nx, ω i ≠ 0) (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (z : Fin N → Fin d → EuclideanSpace ℝ (Fin nx)) (u : Fin N → EuclideanSpace ℝ (Fin nu))
    (herr : stackedErrorVector E f h x z u ≠ 0) :
    StrictAntiOn
      (fun emax ↦ errorRegularizationCost E f h (singleTuningErrorBound N emax ω) p q x z u)
      (Set.Ioi 0) := by
  intro a ha b hb hab
  dsimp only
  have ha_pos : 0 < a := ha
  have hbase_pos : 0 < errorRegularizationCost E f h (fun ki ↦ ω ki.2) p q x z u :=
    lt_of_le_of_ne (errorRegularizationCost_nonneg E f h (fun ki ↦ ω ki.2) p q x z u)
      (Ne.symm fun hzero ↦ herr
        ((errorRegularizationCost_eq_zero_iff E f h hp hq (fun ki ↦ hω ki.2) x z u).mp hzero))
  rw [errorRegularizationCost_singleTuning_scale E f h ha_pos ω hp q x z u,
    errorRegularizationCost_singleTuning_scale E f h hb ω hp q x z u]
  exact mul_lt_mul_of_pos_right
    (Real.rpow_lt_rpow_of_neg ha_pos hab (neg_lt_zero.mpr hq)) hbase_pos

private abbrev ShootingTuple (nx nu d N : ℕ) :=
  (Fin (N + 1) → EuclideanSpace ℝ (Fin nx)) ×
    (Fin N → Fin d → EuclideanSpace ℝ (Fin nx)) ×
    (Fin N → EuclideanSpace ℝ (Fin nu))

private def shootingFeasibleSet {nx nu nc d N : ℕ} (nlp : DirectShootingNLP nx nu nc d N) :
    Set (ShootingTuple nx nu d N) :=
  {w | nlp.IsFeasible w.1 w.2.1 w.2.2}

/-- **Optimality-vs-accuracy trade-off**: if `(x₀, z₀, u₀)` minimizes the unregularized NLP cost `J`
over the feasible set and `(x₁, z₁, u₁)` minimizes the regularized objective `J + φ` over the
feasible set, then `(x₁, z₁, u₁)` incurs no lower unregularized cost (`J(w₀) ≤ J(w₁)`) while
attaining no larger regularization penalty (`φ(w₁) ≤ φ(w₀)`). -/
theorem regularizedNLP_optimality_tradeoff {nx nu nc d N : ℕ}
    (nlp : DirectShootingNLP nx nu nc d N) (Emax : Fin N × Fin nx → ℝ) (p q : ℝ)
    {x₀ x₁ : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)}
    {z₀ z₁ : Fin N → Fin d → EuclideanSpace ℝ (Fin nx)}
    {u₀ u₁ : Fin N → EuclideanSpace ℝ (Fin nu)}
    (hfeas₀ : nlp.IsFeasible x₀ z₀ u₀)
    (hmin₀ : ∀ x z u, nlp.IsFeasible x z u → nlp.nlpCost x₀ z₀ u₀ ≤ nlp.nlpCost x z u)
    (hfeas₁ : nlp.IsFeasible x₁ z₁ u₁)
    (hmin₁ : ∀ x z u, nlp.IsFeasible x z u →
      nlp.regularizedObjective Emax p q x₁ z₁ u₁ ≤
        nlp.regularizedObjective Emax p q x z u) :
    nlp.nlpCost x₀ z₀ u₀ ≤ nlp.nlpCost x₁ z₁ u₁ ∧
      nlp.regularizedObjective Emax p q x₁ z₁ u₁ ≤
        nlp.regularizedObjective Emax p q x₀ z₀ u₀ ∧
      errorRegularizationCost nlp.tableau nlp.ocp.dynamics
          (shootingStepSize nlp.ocp.tf N) Emax p q x₁ z₁ u₁ ≤
        errorRegularizationCost nlp.tableau nlp.ocp.dynamics
          (shootingStepSize nlp.ocp.tf N) Emax p q x₀ z₀ u₀ := by
  let J : ShootingTuple nx nu d N → ℝ := fun w ↦ nlp.nlpCost w.1 w.2.1 w.2.2
  let E : ShootingTuple nx nu d N → Fin N × Fin nx → ℝ := fun w ↦
    stackedErrorVector nlp.tableau nlp.ocp.dynamics (shootingStepSize nlp.ocp.tf N) w.1 w.2.1 w.2.2
  have htrade := Optimization.optimality_tradeoff_add_weightedLpPenalty
    (J := J) (w := Emax) (E := E) (p := p) (q := q) (S := shootingFeasibleSet nlp)
    (x₀ := (x₀, z₀, u₀)) hfeas₀ (fun w hw ↦ hmin₀ w.1 w.2.1 w.2.2 hw)
    (x₁ := (x₁, z₁, u₁)) hfeas₁ (fun w hw ↦ hmin₁ w.1 w.2.1 w.2.2 hw)
  have hpen := Optimization.weightedLpPenalty_le_of_isMinOn
    (J := J) (w := Emax) (E := E) (p := p) (q := q) (S := shootingFeasibleSet nlp)
    (x₀ := (x₀, z₀, u₀)) hfeas₀ (fun w hw ↦ hmin₀ w.1 w.2.1 w.2.2 hw)
    (x₁ := (x₁, z₁, u₁)) hfeas₁ (fun w hw ↦ hmin₁ w.1 w.2.1 w.2.2 hw)
  exact ⟨htrade.1, htrade.2, hpen⟩

/-- **Exact zero-error preservation**: if `(x₀, z₀, u₀)` minimizes the unregularized NLP cost `J`
over all feasible iterates and its embedded error estimate vanishes on every shooting interval, then
for any `p, q > 0`, `(x₀, z₀, u₀)` remains a global minimizer of the regularized objective
`J + φ` over the feasible set. -/
theorem regularizedNLP_exact_zero_error_preserved {nx nu nc d N : ℕ}
    (nlp : DirectShootingNLP nx nu nc d N)
    (Emax : Fin N × Fin nx → ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {x₀ : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)}
    {z₀ : Fin N → Fin d → EuclideanSpace ℝ (Fin nx)}
    {u₀ : Fin N → EuclideanSpace ℝ (Fin nu)}
    (hmin₀ : ∀ x z u, nlp.IsFeasible x z u → nlp.nlpCost x₀ z₀ u₀ ≤ nlp.nlpCost x z u)
    (herr₀ : ∀ k : Fin N,
      intervalErrorEstimate nlp.tableau nlp.ocp.dynamics
        (shootingStepSize nlp.ocp.tf N) (x₀ k.castSucc) (u₀ k) (z₀ k) = 0) :
    ∀ x z u, nlp.IsFeasible x z u →
      nlp.regularizedObjective Emax p q x₀ z₀ u₀ ≤
        nlp.regularizedObjective Emax p q x z u := by
  let J : ShootingTuple nx nu d N → ℝ := fun w ↦ nlp.nlpCost w.1 w.2.1 w.2.2
  let E : ShootingTuple nx nu d N → Fin N × Fin nx → ℝ := fun w ↦
    stackedErrorVector nlp.tableau nlp.ocp.dynamics (shootingStepSize nlp.ocp.tf N) w.1 w.2.1 w.2.2
  have hE0 : E (x₀, z₀, u₀) = 0 :=
    (stackedErrorVector_eq_zero_iff nlp.tableau nlp.ocp.dynamics
      (shootingStepSize nlp.ocp.tf N) x₀ z₀ u₀).mpr herr₀
  have hmin := Optimization.isMinOn_add_weightedLpPenalty_of_eq_zero
    (J := J) (w := Emax) (E := E) (S := shootingFeasibleSet nlp) (x₀ := (x₀, z₀, u₀)) hp hq
    (fun w hw ↦ hmin₀ w.1 w.2.1 w.2.2 hw) hE0
  exact fun x z u hfeas ↦ @hmin (x, z, u) hfeas

/-- **Asymptotic box constraint (strict interior)**: whenever every interval error component lies
strictly inside `-E_max(k, i) < ê_{k,i} < E_max(k, i)` with `0 < E_max(k, i)`, the regularization
penalty converges to `0` as `(p, q) → (∞, ∞)`. -/
theorem tendsto_errorRegularizationCost_strict_box {nx nu d N : ℕ} (E : EmbeddedButcherTableau d)
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (h : ℝ) {Emax : Fin N × Fin nx → ℝ} (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (z : Fin N → Fin d → EuclideanSpace ℝ (Fin nx)) (u : Fin N → EuclideanSpace ℝ (Fin nu))
    (hEmax : ∀ ki : Fin N × Fin nx, 0 < Emax ki)
    (hbox : ∀ (k : Fin N) (i : Fin nx),
      -Emax (k, i) < intervalErrorEstimate E f h (x k.castSucc) (u k) (z k) i ∧
        intervalErrorEstimate E f h (x k.castSucc) (u k) (z k) i < Emax (k, i)) :
    Filter.Tendsto
      (fun pq : ℝ × ℝ ↦ errorRegularizationCost E f h Emax pq.1 pq.2 x z u)
      (Filter.atTop ×ˢ Filter.atTop) (nhds 0) :=
  Optimization.tendsto_weightedLpPenalty_interior hEmax fun ki ↦ hbox ki.1 ki.2

/-- **Asymptotic box constraint (exterior penalty blow-up)**: whenever some interval error component
violates `-E_max(k, i) ≤ ê_{k,i} ≤ E_max(k, i)` (with `0 < E_max(k, i)`), the regularization
penalty diverges to `Filter.atTop` as `(p, q) → (∞, ∞)`. -/
theorem tendsto_errorRegularizationCost_outside_box {nx nu d N : ℕ} (E : EmbeddedButcherTableau d)
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (h : ℝ) {Emax : Fin N × Fin nx → ℝ} (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (z : Fin N → Fin d → EuclideanSpace ℝ (Fin nx)) (u : Fin N → EuclideanSpace ℝ (Fin nu))
    (hEmax : ∀ ki : Fin N × Fin nx, 0 < Emax ki)
    (hex : ¬ (∀ (k : Fin N) (i : Fin nx),
      -Emax (k, i) ≤ intervalErrorEstimate E f h (x k.castSucc) (u k) (z k) i ∧
        intervalErrorEstimate E f h (x k.castSucc) (u k) (z k) i ≤ Emax (k, i))) :
    Filter.Tendsto
      (fun pq : ℝ × ℝ ↦ errorRegularizationCost E f h Emax pq.1 pq.2 x z u)
      (Filter.atTop ×ˢ Filter.atTop) Filter.atTop :=
  Optimization.tendsto_weightedLpPenalty_exterior hEmax fun hbox ↦ hex fun k i ↦ hbox (k, i)

/-- **Asymptotic box constraint characterization**: along the diagonal `p = q = n + 1`, boundedness
of the regularization penalty sequence characterizes satisfaction of the hard componentwise box
constraints `-E_max(k, i) ≤ ê_{k,i} ≤ E_max(k, i)`. -/
theorem bddAbove_errorRegularizationCost_diag_iff_box {nx nu d N : ℕ}
    (E : EmbeddedButcherTableau d)
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (h : ℝ) {Emax : Fin N × Fin nx → ℝ} (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (z : Fin N → Fin d → EuclideanSpace ℝ (Fin nx)) (u : Fin N → EuclideanSpace ℝ (Fin nu))
    (hEmax : ∀ ki : Fin N × Fin nx, 0 < Emax ki) :
    BddAbove (Set.range fun n : ℕ ↦
      errorRegularizationCost E f h Emax (n + 1) (n + 1) x z u) ↔
      ∀ (k : Fin N) (i : Fin nx),
        -Emax (k, i) ≤ intervalErrorEstimate E f h (x k.castSucc) (u k) (z k) i ∧
          intervalErrorEstimate E f h (x k.castSucc) (u k) (z k) i ≤ Emax (k, i) :=
  (Optimization.bddAbove_weightedLpPenalty_diag_iff_box hEmax).trans
    ⟨fun hbox k i ↦ hbox (k, i), fun hbox ki ↦ hbox ki.1 ki.2⟩

/-- **Discussion counterexample (error alignment)**: even for the classical 2(1) embedded
Heun–Euler pair `heunEulerTableau`, a genuine exact initial-value trajectory `φ` solving
`y'(t) = f(y(t))` can exhibit exact agreement between the primary and embedded endpoints
(`heunEulerTableau.errorEstimate f h y₀ Y = 0`) while the primary method's `localTruncationDefect`
is strictly nonzero. -/
theorem exists_zero_errorEstimate_nonzero_primary_defect :
    ∃ (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (h y₀ : ℝ) (Y : Fin 2 → ℝ),
      0 < h ∧ φ 0 y₀ = y₀ ∧
      (∀ t ∈ Set.Icc 0 h, HasDerivAt (fun τ ↦ φ τ y₀) (f (φ t y₀)) t) ∧
      heunEulerTableau.toButcherTableau.IsStageSolution f h y₀ Y ∧
      heunEulerTableau.errorEstimate f h y₀ Y = 0 ∧
      localTruncationDefect (fun τ y ↦ heunEulerTableau.toButcherTableau.stageOut f τ y
        (heunEulerTableau.toButcherTableau.explicitStages f τ y)) φ h y₀ ≠ 0 := by
  let f : ℝ → ℝ := fun y ↦ y ^ 2
  let φ : ℝ → ℝ → ℝ := fun t y ↦ y / (1 - t * y)
  let h : ℝ := 2
  let y₀ : ℝ := -1
  let Y : Fin 2 → ℝ := heunEulerTableau.toButcherTableau.explicitStages f h y₀
  refine ⟨f, φ, h, y₀, Y, by norm_num, by simp [φ, y₀], ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hdenom : 1 - t * y₀ ≠ 0 := by have ht0 : 0 ≤ t := ht.1; dsimp only [y₀]; linarith
    have hnum : HasDerivAt (fun _ : ℝ ↦ y₀) 0 t := hasDerivAt_const t y₀
    have hden : HasDerivAt (fun τ : ℝ ↦ 1 - τ * y₀) (-y₀) t := by
      simpa using ((hasDerivAt_id t).mul_const y₀).const_sub 1
    convert hnum.div hden hdenom using 1
    dsimp only [f, φ, y₀]; field_simp [hdenom]; ring
  · rw [heunEulerTableau_toButcherTableau]
    exact heunTableau.isStageSolution_explicitStages heunTableau_isExplicit f h y₀
  · rw [heunEulerTableau_errorEstimate_explicitStages]; norm_num [f, h, y₀]
  · rw [localTruncationDefect_apply, heunEulerTableau_toButcherTableau,
      ← ButcherTableau.explicitStep_apply, heunTableau_explicitStep_eq_heunStep, heunStep_apply]
    norm_num [f, φ, h, y₀]

/-- **Joint non-vacuity witness**: explicit instantiation of `ContinuousOCP` and `DirectShootingNLP`
on a coupled 2-state, 1-control, 2-interval system (`x₀' = -u₀ x₀`, `x₁' = x₀`, `t_f = 1`)
discretized with `heunEulerTableau`, witnessing `DirectShootingNLP.IsFeasible`, strictly nonzero
`intervalErrorEstimate` on both shooting intervals, and strictly positive
`errorRegularizationCost`. -/
theorem exists_nondegenerate_regularized_shooting_witness :
    ∃ (ocp : ContinuousOCP 2 1 2) (nlp : DirectShootingNLP 2 1 2 2 2)
      (Emax : Fin 2 × Fin 2 → ℝ) (x : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (z : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2)) (u : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      nlp.ocp = ocp ∧ nlp.tableau = heunEulerTableau ∧ 0 < ocp.tf ∧
        (∀ ki : Fin 2 × Fin 2, 0 < Emax ki) ∧ nlp.IsFeasible x z u ∧
        (∀ k : Fin 2, intervalErrorEstimate nlp.tableau nlp.ocp.dynamics
          (shootingStepSize nlp.ocp.tf 2) (x k.castSucc) (u k) (z k) ≠ 0) ∧
        0 < errorRegularizationCost nlp.tableau nlp.ocp.dynamics
          (shootingStepSize nlp.ocp.tf 2) Emax 2 2 x z u := by
  let ocp : ContinuousOCP 2 1 2 :=
    { tf := 1
      x0 := !₂[1, 0]
      stageCost := fun x u ↦ (x 0) ^ 2 + (x 1) ^ 2 + (u 0) ^ 2
      terminalCost := fun x ↦ (x 0) ^ 2 + (x 1) ^ 2
      dynamics := fun x u ↦ !₂[-(u 0) * x 0, x 0]
      pathConstr := fun _ u ↦ !₂[u 0, 10 - u 0] }
  let nlp : DirectShootingNLP 2 1 2 2 2 :=
    { ocp := ocp
      tableau := heunEulerTableau
      nlpCost := quadratureNLPCost ocp heunEulerTableau.toButcherTableau 2 }
  let ω : EuclideanSpace ℝ (Fin 2) := !₂[1, 2]
  let Emax : Fin 2 × Fin 2 → ℝ := singleTuningErrorBound 2 (1 / 2) ω
  let x : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![!₂[1, 0], !₂[5 / 8, 3 / 8], !₂[5 / 16, 17 / 32]]
  let u : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![!₂[1], !₂[2]]
  let z : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ heunEulerTableau.toButcherTableau.explicitStages
      (fun s ↦ ocp.dynamics s (u k)) (shootingStepSize ocp.tf 2) (x k.castSucc)
  have hEmax : ∀ ki : Fin 2 × Fin 2, 0 < Emax ki :=
    singleTuningErrorBound_pos 2 (by norm_num) fun i ↦ by fin_cases i <;> simp [ω]
  have hfeas : nlp.IsFeasible x z u := by
    rw [nlp.isFeasible_iff]
    refine ⟨by norm_num, rfl, fun k ↦ ?_, fun k ↦ ?_, fun k j ↦ ?_, fun k i j ↦ ?_⟩
    · rw [heunEulerTableau_toButcherTableau]
      exact heunTableau.isStageSolution_explicitStages heunTableau_isExplicit
        (fun s ↦ ocp.dynamics s (u k)) (shootingStepSize ocp.tf 2) (x k.castSucc)
    · dsimp only [z]
      rw [heunEulerTableau_toButcherTableau, ← ButcherTableau.explicitStep_apply,
        heunTableau_explicitStep_eq_heunStep, heunStep_apply]
      fin_cases k <;> ext i <;> fin_cases i <;>
        simp [nlp, ocp, x, u, shootingStepSize_apply] <;> norm_num
    · fin_cases k <;> fin_cases j <;> simp [nlp, ocp, u]; norm_num
    · fin_cases k <;> fin_cases j <;> simp [nlp, ocp, u]; norm_num
  have herr_k : ∀ k : Fin 2, intervalErrorEstimate nlp.tableau nlp.ocp.dynamics
      (shootingStepSize nlp.ocp.tf 2) (x k.castSucc) (u k) (z k) ≠ 0 := by
    intro k hzero
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzero
    dsimp only [z] at hcoord
    rw [intervalErrorEstimate_apply, heunEulerTableau_errorEstimate_explicitStages] at hcoord
    fin_cases k <;> simp [nlp, ocp, x, u, shootingStepSize_apply] at hcoord
  have hreg_pos : 0 < errorRegularizationCost nlp.tableau nlp.ocp.dynamics
      (shootingStepSize nlp.ocp.tf 2) Emax 2 2 x z u := by
    refine lt_of_le_of_ne (errorRegularizationCost_nonneg _ _ _ _ _ _ _ _ _) (Ne.symm ?_)
    intro hzero
    have hstack := (errorRegularizationCost_eq_zero_iff nlp.tableau nlp.ocp.dynamics
      (shootingStepSize nlp.ocp.tf 2) (by norm_num) (by norm_num)
      (fun ki ↦ (hEmax ki).ne') x z u).mp hzero
    exact herr_k 0 ((stackedErrorVector_eq_zero_iff _ _ _ _ _ _).mp hstack 0)
  exact ⟨ocp, nlp, Emax, x, z, u, rfl, rfl, by norm_num, hEmax, hfeas, herr_k, hreg_pos⟩

end GeneralizedNormRegularization

end Papers.arxiv_2503_12621
