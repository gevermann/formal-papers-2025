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
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimal Example: Spurious Stiffness Minimum under GL8 and Regularized Recovery

Under standard Lean axioms, this module formalizes the minimal optimal control example from
Section 1 and Section 3 of Harzer, De Schutter, and Diehl (`arXiv:2503.12621`), demonstrating how
discretizing stiffness-dependent dynamics with a single step of 4-stage Gauss–Legendre collocation
(GL8) introduces a spurious local minimum at the upper control bound, and how adding a generalized
norm penalty on an embedded Runge–Kutta error estimate eliminates that spurious minimum.

## Main declarations

- **Continuous optimal control problem**: `minimalExampleExactTraj`,
  `minimalExampleExactTraj_initial`, `minimalExampleExactTraj_hasDerivAt`,
  `minimalExampleExactTraj_unique`, `minimalExampleContinuousCost`,
  `minimalExampleContinuousCost_strictMono`, `minimalExampleContinuousCost_unique_min`.
- **Single-step 4-stage Gauss–Legendre (GL8) discretization and spurious local minimum**:
  `minimalExampleGL8Endpoint`, `minimalExampleGL8Cost`, `minimalExampleGL8Cost_eq_rational`,
  `minimalExample_gl8_stageOut_eq`, `minimalExampleGL8Cost_zero`,
  `minimalExampleGL8Cost_pos_of_pos`, `minimalExampleGL8Cost_unique_min`,
  `minimalExampleGL8Endpoint_thirty_eq`, `minimalExampleGL8Cost_thirty`,
  `minimalExampleGL8Cost_strictMonoOn_zero_six`, `minimalExampleGL8Cost_spurious_local_min`,
  `minimalExampleGL8Cost_thirty_lt_ten`, `minimalExampleGL8Cost_isLocalMinOn_thirty`.
- **Embedded GL8 error estimation and norm regularization**: `minimalExampleErrorEstimate`,
  `minimalExample_extended_gl8_errorEstimate_eq`, `minimalExampleRegCost`,
  `minimalExampleRegCost_eq`, `minimalExampleRegCost_zero`, `minimalExampleRegCost_pos_of_pos`,
  `minimalExampleRegCost_unique_min`, `minimalExampleRegCost_hasDerivAt`,
  `minimalExampleRegCost_hasDerivAt_of_pos`, `minimalExampleRegCost_deriv_pos`,
  `minimalExampleRegCost_strictMonoOn`, `minimalExampleRegCost_no_spurious_local_min`,
  `minimalExampleRegCost_benchmark_no_spurious_local_min`,
  `minimalExampleRegCost_spurious_local_min_of_small_gamma`,
  `minimalExampleRegCost_spurious_local_min_of_small_q`.

## Source correspondence

- Section 1 (Introduction, Minimal Example): continuous optimal control problem minimizing
  `1 - x(1)` subject to `x(0) = 1`, `x'(t) = -u * x(t)` on `[0, 1]`, and `u ∈ [0, 30]`; single-step
  4-stage Gauss–Legendre (GL8) discretization yielding the diagonal Padé `(4, 4)` endpoint
  rational map; global optimality of `u = 0`; and existence of the spurious strict local minimum at
  `u = 30` whose basin contains `[5, 30)` and the initialization `u = 10`.
- Section 3 (Embedded Residual Minimization, Minimal Example, cont.): zero-node embedded extension
  of GL8 producing the `O(u^5)` local error estimator, generalized weighted `ℓ_p` penalty
  regularization with `p = 2`, `ω = 1`, `e_max = 1 / 5`, and `1 / 2 ≤ q` (under `1 ≤ |γ₀|`), strict
  monotonicity on `[0, 30]`, elimination of all nonzero local minimizers on `[0, 30]`, and
  counterexamples showing that spurious local minima persist when `|γ₀|` or `q` is too small.

## Formalization Notes

- In `sections/1_background.tex` (line 136), the initial embedded weight `γ₀` is left as an
  arbitrary nonzero constant, and `sections/2_minimalExample.tex` (line 63) plots the regularized
  cost for `p = 2`, `ω = 1`, `e_max = 0.2`, and multiple values of `q` without stating explicit
  lower bounds on `|γ₀|` or `q`. Theorems `minimalExampleRegCost_spurious_local_min_of_small_gamma`
  (`γ₀ = 1 / 1000`, `q = 2`) and `minimalExampleRegCost_spurious_local_min_of_small_q` (`γ₀ = 1`,
  `q = 1 / 100`) prove that the spurious local minimum at `u = 30` persists when `|γ₀|` or `q` is
  too small, while `minimalExampleRegCost_strictMonoOn` and
  `minimalExampleRegCost_no_spurious_local_min` establish strict monotonicity and elimination of
  nonzero local minimizers on `[0, 30]` for all `1 ≤ |γ₀|` and `1 / 2 ≤ q`.
-/

public section

namespace Papers.arxiv_2503_12621

/-! ### 1. Continuous Minimal Example Optimal Control Problem -/

/-- Exact state trajectory `x(t) = exp (-u * t)` of the minimal example linear ODE
`x'(t) = -u * x(t)` with initial state `x(0) = 1`. -/
@[expose] noncomputable def minimalExampleExactTraj (u t : ℝ) : ℝ :=
  Real.exp (-u * t)

/-- Definitional unfolding of `minimalExampleExactTraj`. -/
lemma minimalExampleExactTraj_def (u : ℝ) :
    minimalExampleExactTraj u = fun t : ℝ ↦ Real.exp (-u * t) := rfl

/-- Evaluation formula for `minimalExampleExactTraj`. -/
@[simp, grind =] lemma minimalExampleExactTraj_apply (u t : ℝ) :
    minimalExampleExactTraj u t = Real.exp (-u * t) := rfl

/-- Initial condition `x(0) = 1` for `minimalExampleExactTraj`. -/
@[grind =] theorem minimalExampleExactTraj_initial (u : ℝ) :
    minimalExampleExactTraj u 0 = 1 := by
  simp

/-- Differential equation `x'(t) = -u * x(t)` satisfied everywhere by
`minimalExampleExactTraj u`. -/
theorem minimalExampleExactTraj_hasDerivAt (u t : ℝ) :
    HasDerivAt (minimalExampleExactTraj u) (-u * minimalExampleExactTraj u t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -u * s) (-u) t := by
    simpa using (hasDerivAt_id t).const_mul (-u)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-u * s)) (Real.exp (-u * t) * (-u)) t :=
    hlin.exp
  have hfun : (fun s : ℝ ↦ Real.exp (-u * s)) = minimalExampleExactTraj u :=
    (minimalExampleExactTraj_def u).symm
  rw [hfun] at hexp
  exact hexp.congr_deriv (by rw [minimalExampleExactTraj_apply, mul_comm])

/-- Uniqueness of the state trajectory on `[0, 1]`: any trajectory `x` satisfying `x 0 = 1` and
`HasDerivAt x (-u * x t) t` on `[0, 1]` coincides with `minimalExampleExactTraj u` on `[0, 1]`. -/
theorem minimalExampleExactTraj_unique {u : ℝ} {x : ℝ → ℝ} (hx0 : x 0 = 1)
    (hode : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt x (-u * x t) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, x t = minimalExampleExactTraj u t := by
  let g : ℝ → ℝ := fun t ↦ x t * Real.exp (u * t)
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g 0 t := by
    intro t ht
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (u * s)) (Real.exp (u * t) * u) t := by
      simpa using ((hasDerivAt_id t).const_mul u).exp
    have hprod :
        HasDerivAt g ((-u * x t) * Real.exp (u * t) + x t * (Real.exp (u * t) * u)) t :=
      (hode t ht).mul hexp
    exact hprod.congr_deriv (by ring)
  intro t ht
  have hconst : g t = g 0 := by
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · rfl
    · have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_right ht.2
      have hcont : ContinuousOn g (Set.Icc 0 t) := fun s hs ↦
        (hg_deriv s (hsub hs)).continuousAt.continuousWithinAt
      have hd : ∀ s ∈ Set.Ioo (0 : ℝ) t, HasDerivAt g ((fun _ : ℝ ↦ (0 : ℝ)) s) s :=
        fun s hs ↦ hg_deriv s (hsub ⟨hs.1.le, hs.2.le⟩)
      obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) ht_pos hcont hd
      have hne : t - 0 ≠ 0 := sub_ne_zero.mpr ht_pos.ne'
      have hmul0 := congrArg (· * (t - 0)) hc.symm
      rw [div_mul_cancel₀ _ hne, zero_mul] at hmul0
      exact sub_eq_zero.mp hmul0
  have hg0 : g 0 = 1 := by simp [g, hx0]
  have hmul : x t * Real.exp (u * t) = 1 := hconst.trans hg0
  calc
    x t = (x t * Real.exp (u * t)) * Real.exp (-u * t) := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
      simp
    _ = minimalExampleExactTraj u t := by
      rw [hmul, one_mul, minimalExampleExactTraj_apply]

/-- Continuous objective `1 - x(1) = 1 - exp (-u)` of the minimal example optimal control
problem as a function of the constant control `u`. -/
@[expose] noncomputable def minimalExampleContinuousCost (u : ℝ) : ℝ :=
  1 - Real.exp (-u)

/-- Definitional unfolding of `minimalExampleContinuousCost`. -/
lemma minimalExampleContinuousCost_def :
    minimalExampleContinuousCost = fun u : ℝ ↦ 1 - Real.exp (-u) := rfl

/-- Evaluation formula for `minimalExampleContinuousCost`. -/
@[simp, grind =] lemma minimalExampleContinuousCost_apply (u : ℝ) :
    minimalExampleContinuousCost u = 1 - Real.exp (-u) := rfl

/-- Expression of `minimalExampleContinuousCost u` in terms of the terminal exact state
`minimalExampleExactTraj u 1`. -/
theorem minimalExampleContinuousCost_eq_one_sub_traj (u : ℝ) :
    minimalExampleContinuousCost u = 1 - minimalExampleExactTraj u 1 := by
  simp

/-- Continuous objective value at zero control: `minimalExampleContinuousCost 0 = 0`. -/
@[grind =] theorem minimalExampleContinuousCost_zero :
    minimalExampleContinuousCost 0 = 0 := by
  simp

/-- Strict monotonicity of the continuous objective `minimalExampleContinuousCost` on `ℝ`. -/
theorem minimalExampleContinuousCost_strictMono :
    StrictMono minimalExampleContinuousCost := by
  intro u₁ u₂ hu
  rw [minimalExampleContinuousCost_apply, minimalExampleContinuousCost_apply]
  linarith [Real.exp_strictMono (neg_lt_neg hu)]

/-- Unique global optimality of `u = 0` for `minimalExampleContinuousCost` on `[0, 30]`. -/
theorem minimalExampleContinuousCost_unique_min :
    IsMinOn minimalExampleContinuousCost (Set.Icc 0 30) 0 ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 30, IsMinOn minimalExampleContinuousCost (Set.Icc 0 30) u → u = 0 := by
  refine ⟨fun u hu ↦ minimalExampleContinuousCost_strictMono.monotone hu.1, fun u hu hmin ↦ ?_⟩
  by_contra hne
  have hpos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hne)
  have hlt : minimalExampleContinuousCost 0 < minimalExampleContinuousCost u :=
    minimalExampleContinuousCost_strictMono hpos
  have hle : minimalExampleContinuousCost u ≤ minimalExampleContinuousCost 0 :=
    hmin ⟨le_rfl, by norm_num⟩
  linarith

/-! ### 2. Single-Step 4-Stage Gauss–Legendre (GL8) Discretization and Spurious Minimum -/

/-- Single-step 4-stage Gauss–Legendre (GL8) endpoint map `pade44Numer (-u) / pade44Numer u`
for the initial value problem `x'(t) = -u * x(t)`, `x(0) = 1` on `[0, 1]`. -/
@[expose] noncomputable def minimalExampleGL8Endpoint (u : ℝ) : ℝ :=
  pade44Numer (-u) / pade44Numer u

/-- Definitional unfolding of `minimalExampleGL8Endpoint`. -/
lemma minimalExampleGL8Endpoint_def :
    minimalExampleGL8Endpoint = fun u : ℝ ↦ pade44Numer (-u) / pade44Numer u := rfl

/-- Evaluation formula for `minimalExampleGL8Endpoint`. -/
@[simp, grind =] lemma minimalExampleGL8Endpoint_apply (u : ℝ) :
    minimalExampleGL8Endpoint u = pade44Numer (-u) / pade44Numer u := rfl

/-- Discretized NLP objective `1 - x₁(u)` produced by a single step of 4-stage Gauss–Legendre
collocation (GL8). -/
@[expose] noncomputable def minimalExampleGL8Cost (u : ℝ) : ℝ :=
  1 - minimalExampleGL8Endpoint u

/-- Definitional unfolding of `minimalExampleGL8Cost`. -/
lemma minimalExampleGL8Cost_def :
    minimalExampleGL8Cost = fun u : ℝ ↦ 1 - minimalExampleGL8Endpoint u := rfl

/-- Evaluation formula for `minimalExampleGL8Cost`. -/
@[simp, grind =] lemma minimalExampleGL8Cost_apply (u : ℝ) :
    minimalExampleGL8Cost u = 1 - minimalExampleGL8Endpoint u := rfl

/-- Rational representation `(u + u^3 / 42) / pade44Numer u` of `minimalExampleGL8Cost u` for
every nonnegative control `0 ≤ u`. -/
theorem minimalExampleGL8Cost_eq_rational {u : ℝ} (hu : 0 ≤ u) :
    minimalExampleGL8Cost u = (u + u ^ 3 / 42) / pade44Numer u := by
  have hpos : 0 < pade44Numer u := pade44Numer_pos_of_nonneg hu
  rw [minimalExampleGL8Cost_apply, minimalExampleGL8Endpoint_apply, pade44Numer_apply,
    pade44Numer_apply]
  rw [pade44Numer_apply] at hpos
  field_simp [hpos.ne']
  ring

/-- Direct connection to `ButcherTableau.gaussCollocation 3`: for every `0 ≤ u`, the 4-stage
Gauss–Legendre collocation stage equations for `y' = -u * y` with `y₀ = 1` and step `h = 1` have
a unique stage solution `Y : Fin 4 → ℝ`, and its step readout equals
`minimalExampleGL8Endpoint u`. -/
theorem minimalExample_gl8_stageOut_eq {u : ℝ} (hu : 0 ≤ u) :
    (∃! Y : Fin 4 → ℝ,
      (ButcherTableau.gaussCollocation 3).IsStageSolution (fun y ↦ -u * y) 1 1 Y) ∧
      ∀ Y : Fin 4 → ℝ,
        (ButcherTableau.gaussCollocation 3).IsStageSolution (fun y ↦ -u * y) 1 1 Y →
        (ButcherTableau.gaussCollocation 3).stageOut (fun y ↦ -u * y) 1 1 Y =
          minimalExampleGL8Endpoint u := by
  refine ⟨existsUnique_gaussCollocation_three_linear_nonpos hu 1, fun Y hY ↦ ?_⟩
  rw [gaussCollocation_three_stageOut_linear_nonpos hu hY, mul_one,
    minimalExampleGL8Endpoint_apply]

/-- Discretized GL8 objective value at zero control: `minimalExampleGL8Cost 0 = 0`. -/
@[grind =] theorem minimalExampleGL8Cost_zero :
    minimalExampleGL8Cost 0 = 0 := by
  norm_num [minimalExampleGL8Cost_apply, minimalExampleGL8Endpoint_apply, pade44Numer_apply]

/-- Strict positivity `0 < minimalExampleGL8Cost u` for every positive control `0 < u`. -/
theorem minimalExampleGL8Cost_pos_of_pos {u : ℝ} (hu : 0 < u) :
    0 < minimalExampleGL8Cost u := by
  rw [minimalExampleGL8Cost_eq_rational hu.le]
  exact div_pos (by positivity) (pade44Numer_pos_of_nonneg hu.le)

/-- Unique global optimality of `u = 0` for `minimalExampleGL8Cost` on `[0, 30]`. -/
theorem minimalExampleGL8Cost_unique_min :
    IsMinOn minimalExampleGL8Cost (Set.Icc 0 30) 0 ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 30, IsMinOn minimalExampleGL8Cost (Set.Icc 0 30) u → u = 0 := by
  refine ⟨fun u hu ↦ ?_, fun u hu hmin ↦ ?_⟩
  · change minimalExampleGL8Cost 0 ≤ minimalExampleGL8Cost u
    rw [minimalExampleGL8Cost_zero]
    rcases hu.1.eq_or_lt with rfl | hpos
    · rw [minimalExampleGL8Cost_zero]
    · exact (minimalExampleGL8Cost_pos_of_pos hpos).le
  · by_contra hne
    have hpos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hne)
    have hlt : minimalExampleGL8Cost 0 < minimalExampleGL8Cost u := by
      rw [minimalExampleGL8Cost_zero]
      exact minimalExampleGL8Cost_pos_of_pos hpos
    have hle : minimalExampleGL8Cost u ≤ minimalExampleGL8Cost 0 :=
      hmin ⟨le_rfl, by norm_num⟩
    linarith

/-- Exact rational endpoint `minimalExampleGL8Endpoint 30 = 851 / 3206` at the upper control
bound `u = 30` (exhibiting large numerical error relative to `exp (-30)`). -/
theorem minimalExampleGL8Endpoint_thirty_eq :
    minimalExampleGL8Endpoint 30 = 851 / 3206 := by
  norm_num [minimalExampleGL8Endpoint_apply, pade44Numer_apply]

/-- Exact rational GL8 cost `minimalExampleGL8Cost 30 = 2355 / 3206` at `u = 30`. -/
theorem minimalExampleGL8Cost_thirty :
    minimalExampleGL8Cost 30 = 2355 / 3206 := by
  norm_num [minimalExampleGL8Cost_apply, minimalExampleGL8Endpoint_thirty_eq]

/-- Spurious local minimum of the single-step GL8 objective at `u = 30`: for every
`u ∈ Set.Ico 5 30` (including the initialization `u = 10`), `minimalExampleGL8Cost 30` is
strictly smaller than `minimalExampleGL8Cost u`. -/
theorem minimalExampleGL8Cost_spurious_local_min {u : ℝ} (hu : u ∈ Set.Ico (5 : ℝ) 30) :
    minimalExampleGL8Cost 30 < minimalExampleGL8Cost u := by
  have hu0 : 0 ≤ u := by linarith [hu.1]
  have h30 : (0 : ℝ) ≤ 30 := by norm_num
  rw [minimalExampleGL8Cost_eq_rational h30, minimalExampleGL8Cost_eq_rational hu0,
    div_lt_div_iff₀ (pade44Numer_pos_of_nonneg h30) (pade44Numer_pos_of_nonneg hu0)]
  have hid :
      (u + u ^ 3 / 42) * pade44Numer 30 - (30 + 30 ^ 3 / 42) * pade44Numer u =
        ((30 - u) *
          (10 * (u ^ 2 * (471 * u - 2098) + (21840 * u - 26376)))) / 11760 := by
    rw [pade44Numer_apply, pade44Numer_apply]
    ring
  have h1 : 0 < 30 - u := sub_pos.mpr hu.2
  have h2 : 0 < 471 * u - 2098 := by linarith [hu.1]
  have h3 : 0 < 21840 * u - 26376 := by linarith [hu.1]
  have hpos :
      0 < ((30 - u) *
        (10 * (u ^ 2 * (471 * u - 2098) + (21840 * u - 26376)))) / 11760 := by
    positivity
  linarith

/-- Concrete comparison at the initialization `u = 10`: the GL8 cost at `u = 30` is strictly
below the GL8 cost at `u = 10`. -/
theorem minimalExampleGL8Cost_thirty_lt_ten :
    minimalExampleGL8Cost 30 < minimalExampleGL8Cost 10 :=
  minimalExampleGL8Cost_spurious_local_min ⟨by norm_num, by norm_num⟩

/-- Local minimality of `u = 30` for `minimalExampleGL8Cost` on the feasible set `[0, 30]`. -/
theorem minimalExampleGL8Cost_isLocalMinOn_thirty :
    IsLocalMinOn minimalExampleGL8Cost (Set.Icc 0 30) 30 := by
  refine eventually_nhdsWithin_iff.mpr
    (Filter.Eventually.mono (Ioi_mem_nhds (by norm_num : (5 : ℝ) < 30)) fun u hu5 hu_mem ↦ ?_)
  rcases hu_mem.2.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (minimalExampleGL8Cost_spurious_local_min ⟨hu5.le, hlt⟩).le

/-- Derivative of `pade44Numer` with respect to its scalar argument. -/
@[expose] noncomputable def pade44NumerDeriv (z : ℝ) : ℝ :=
  1 / 2 + 3 / 14 * z + 1 / 28 * z ^ 2 + 1 / 420 * z ^ 3

/-- Definitional unfolding of `pade44NumerDeriv`. -/
lemma pade44NumerDeriv_def :
    pade44NumerDeriv = fun z : ℝ ↦ 1 / 2 + 3 / 14 * z + 1 / 28 * z ^ 2 + 1 / 420 * z ^ 3 := rfl

/-- Evaluation formula for `pade44NumerDeriv`. -/
@[simp, grind =] lemma pade44NumerDeriv_apply (z : ℝ) :
    pade44NumerDeriv z = 1 / 2 + 3 / 14 * z + 1 / 28 * z ^ 2 + 1 / 420 * z ^ 3 := rfl

/-- Everywhere differentiability of `pade44Numer` with derivative `pade44NumerDeriv`. -/
theorem pade44Numer_hasDerivAt (z : ℝ) :
    HasDerivAt pade44Numer (pade44NumerDeriv z) z := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x / 2) (1 / 2) z := by
    simpa using ((hasDerivAt_id z).div_const 2).const_add 1
  have h2 : HasDerivAt (fun x : ℝ ↦ 3 / 28 * x ^ 2) (3 / 28 * (2 * z ^ 1)) z :=
    (hasDerivAt_pow 2 z).const_mul (3 / 28)
  have h3 : HasDerivAt (fun x : ℝ ↦ 1 / 84 * x ^ 3) (1 / 84 * (3 * z ^ 2)) z :=
    (hasDerivAt_pow 3 z).const_mul (1 / 84)
  have h4 : HasDerivAt (fun x : ℝ ↦ 1 / 1680 * x ^ 4) (1 / 1680 * (4 * z ^ 3)) z :=
    (hasDerivAt_pow 4 z).const_mul (1 / 1680)
  have hsum := ((h1.add h2).add h3).add h4
  have hfun :
      (((fun x : ℝ ↦ 1 + x / 2) + (fun x : ℝ ↦ 3 / 28 * x ^ 2)) +
        (fun x : ℝ ↦ 1 / 84 * x ^ 3)) + (fun x : ℝ ↦ 1 / 1680 * x ^ 4) = pade44Numer :=
    funext fun x ↦ (pade44Numer_apply x).symm
  rw [hfun] at hsum
  refine hsum.congr_deriv ?_
  rw [pade44NumerDeriv_apply]
  ring

/-- Derivative of `minimalExampleGL8Cost` at every nonnegative control `0 ≤ u`. -/
theorem minimalExampleGL8Cost_hasDerivAt {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt minimalExampleGL8Cost
      ((70560 - 2520 * u ^ 2 + 54 * u ^ 4 - u ^ 6) / (70560 * pade44Numer u ^ 2)) u := by
  have hD_pos : 0 < pade44Numer u := pade44Numer_pos_of_nonneg hu
  have hN : HasDerivAt (fun x : ℝ ↦ pade44Numer (-x)) (-pade44NumerDeriv (-u)) u := by
    have hcomp := (pade44Numer_hasDerivAt (-u)).comp u (hasDerivAt_neg u)
    simpa [Function.comp_def] using hcomp
  have hdiv := (hN.div (pade44Numer_hasDerivAt u) hD_pos.ne').const_sub 1
  have hfun :
      (fun x : ℝ ↦ 1 - ((fun y : ℝ ↦ pade44Numer (-y)) / pade44Numer) x) =
        minimalExampleGL8Cost :=
    funext fun x ↦ by simp [minimalExampleGL8Cost_apply, minimalExampleGL8Endpoint_apply]
  rw [hfun] at hdiv
  refine hdiv.congr_deriv ?_
  rw [pade44Numer_apply, pade44Numer_apply, pade44NumerDeriv_apply, pade44NumerDeriv_apply]
  rw [pade44Numer_apply] at hD_pos
  field_simp [hD_pos.ne']
  ring

/-- Strict monotonicity of the unregularized GL8 objective `minimalExampleGL8Cost` on `[0, 6]`. -/
theorem minimalExampleGL8Cost_strictMonoOn_zero_six :
    StrictMonoOn minimalExampleGL8Cost (Set.Icc 0 6) := by
  have hcont : ContinuousOn minimalExampleGL8Cost (Set.Icc 0 6) := fun u hu ↦
    (minimalExampleGL8Cost_hasDerivAt hu.1).continuousAt.continuousWithinAt
  have hderiv_pos : ∀ u ∈ interior (Set.Icc (0 : ℝ) 6), 0 < deriv minimalExampleGL8Cost u := by
    intro u hu
    rw [interior_Icc] at hu
    have hu0 : 0 ≤ u := hu.1.le
    rw [(minimalExampleGL8Cost_hasDerivAt hu0).deriv]
    have hD_pos : 0 < pade44Numer u := pade44Numer_pos_of_nonneg hu0
    have hu2 : u ^ 2 ≤ 36 := by nlinarith [hu.1, hu.2]
    have hpoly :
        70560 - 2520 * u ^ 2 + 54 * u ^ 4 - u ^ 6 =
          3168 + (36 - u ^ 2) * ((u ^ 2 - 9) ^ 2 + 1791) := by
      ring
    have hnum_pos : 0 < 70560 - 2520 * u ^ 2 + 54 * u ^ 4 - u ^ 6 := by
      rw [hpoly]
      positivity
    positivity
  exact strictMonoOn_of_deriv_pos (convex_Icc 0 6) hcont hderiv_pos

/-! ### 3. Regularized Minimal Example via Extended GL8 Pair -/

/-- Embedded local integration error estimate `-(γ₀ * u^5 / (1680 * pade44Numer u))` obtained
from the zero-node extension of 4-stage Gauss–Legendre (GL8) on `x'(t) = -u * x(t)`, `x(0) = 1`. -/
@[expose] noncomputable def minimalExampleErrorEstimate (γ₀ u : ℝ) : ℝ :=
  -(γ₀ * u ^ 5 / (1680 * pade44Numer u))

/-- Definitional unfolding of `minimalExampleErrorEstimate`. -/
lemma minimalExampleErrorEstimate_def (γ₀ : ℝ) :
    minimalExampleErrorEstimate γ₀ = fun u : ℝ ↦ -(γ₀ * u ^ 5 / (1680 * pade44Numer u)) := rfl

/-- Evaluation formula for `minimalExampleErrorEstimate`. -/
@[simp, grind =] lemma minimalExampleErrorEstimate_apply (γ₀ u : ℝ) :
    minimalExampleErrorEstimate γ₀ u = -(γ₀ * u ^ 5 / (1680 * pade44Numer u)) := rfl

/-- Direct connection to `(ButcherTableau.gaussCollocation 3).extendWithZeroNode`: for every
`0 ≤ u` and `γ₀ : ℝ`, there exist order-4 embedded weights `bHat : Fin 4 → ℝ` and extended stages
`Y : Fin 5 → ℝ` solving the extended stage equations whose `errorEstimate` equals
`minimalExampleErrorEstimate γ₀ u`. -/
theorem minimalExample_extended_gl8_errorEstimate_eq {u : ℝ} (hu : 0 ≤ u) (γ₀ : ℝ) :
    ∃ (bHat : Fin 4 → ℝ) (Y : Fin 5 → ℝ),
      ((ButcherTableau.gaussCollocation 3).extendWithZeroNode
        γ₀ bHat).embeddedTableau.HasQuadratureOrderUpTo 4 ∧
        ((ButcherTableau.gaussCollocation 3).extendWithZeroNode
          γ₀ bHat).IsStageSolution (fun y ↦ -u * y) 1 1 Y ∧
        ((ButcherTableau.gaussCollocation 3).extendWithZeroNode
          γ₀ bHat).errorEstimate (fun y ↦ -u * y) 1 1 Y =
          minimalExampleErrorEstimate γ₀ u := by
  obtain ⟨bHat, Y, hb, hY, herr⟩ :=
    exists_gaussCollocation_three_extended_errorEstimate_witness hu γ₀ 1
  exact ⟨bHat, Y, hb, hY, herr.trans (mul_one _)⟩

/-- Regularized NLP objective
`minimalExampleGL8Cost u + Φ_{2, q}(emax, minimalExampleErrorEstimate)` formed with
`Optimization.weightedLpPenalty` on the single shooting interval (`Fin 1`). -/
@[expose] noncomputable def minimalExampleRegCost (γ₀ emax q u : ℝ) : ℝ :=
  minimalExampleGL8Cost u +
    Optimization.weightedLpPenalty
      (fun _ : Fin 1 ↦ emax) (fun _ : Fin 1 ↦ minimalExampleErrorEstimate γ₀ u) 2 q

/-- Definitional unfolding of `minimalExampleRegCost`. -/
lemma minimalExampleRegCost_def (γ₀ emax q : ℝ) :
    minimalExampleRegCost γ₀ emax q = fun u : ℝ ↦
      minimalExampleGL8Cost u +
        Optimization.weightedLpPenalty
          (fun _ : Fin 1 ↦ emax) (fun _ : Fin 1 ↦ minimalExampleErrorEstimate γ₀ u) 2 q := rfl

/-- Evaluation formula for `minimalExampleRegCost`. -/
@[simp, grind =] lemma minimalExampleRegCost_apply (γ₀ emax q u : ℝ) :
    minimalExampleRegCost γ₀ emax q u =
      minimalExampleGL8Cost u +
        Optimization.weightedLpPenalty
          (fun _ : Fin 1 ↦ emax) (fun _ : Fin 1 ↦ minimalExampleErrorEstimate γ₀ u) 2 q := rfl

/-- Closed-form scalar evaluation of `minimalExampleRegCost` as
`minimalExampleGL8Cost u + |minimalExampleErrorEstimate γ₀ u / emax| ^ q`. -/
theorem minimalExampleRegCost_eq (γ₀ emax q u : ℝ) :
    minimalExampleRegCost γ₀ emax q u =
      minimalExampleGL8Cost u + |minimalExampleErrorEstimate γ₀ u / emax| ^ q := by
  rw [minimalExampleRegCost_apply, Optimization.weightedLpPenalty_apply, Fin.sum_univ_one]
  congr 1
  have hexp : (2 : ℝ) * (q / 2) = q := by ring
  rw [← Real.rpow_mul (abs_nonneg _), hexp]

/-- Regularized objective value at zero control: `minimalExampleRegCost γ₀ emax q 0 = 0` for
every positive outer exponent `0 < q`. -/
@[grind =] theorem minimalExampleRegCost_zero (γ₀ emax : ℝ) {q : ℝ} (hq : 0 < q) :
    minimalExampleRegCost γ₀ emax q 0 = 0 := by
  rw [minimalExampleRegCost_eq, minimalExampleGL8Cost_zero, minimalExampleErrorEstimate_apply]
  simp [Real.zero_rpow hq.ne']

/-- Strict positivity `0 < minimalExampleRegCost γ₀ emax q u` for every positive control `0 < u`. -/
theorem minimalExampleRegCost_pos_of_pos (γ₀ emax q : ℝ) {u : ℝ} (hu : 0 < u) :
    0 < minimalExampleRegCost γ₀ emax q u := by
  rw [minimalExampleRegCost_apply]
  exact add_pos_of_pos_of_nonneg (minimalExampleGL8Cost_pos_of_pos hu)
    (Optimization.weightedLpPenalty_nonneg _ _ _ _)

/-- Unique global optimality of `u = 0` for `minimalExampleRegCost γ₀ emax q` on `[0, 30]` for
arbitrary `γ₀ ≠ 0`, `0 < emax`, and `0 < q`. -/
theorem minimalExampleRegCost_unique_min {γ₀ emax q : ℝ} (hγ : γ₀ ≠ 0) (hemax : 0 < emax)
    (hq : 0 < q) :
    IsMinOn (minimalExampleRegCost γ₀ emax q) (Set.Icc 0 30) 0 ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 30,
        IsMinOn (minimalExampleRegCost γ₀ emax q) (Set.Icc 0 30) u → u = 0 := by
  have hpos_of_pos : ∀ {u : ℝ}, 0 < u → 0 < minimalExampleRegCost γ₀ emax q u := by
    intro u hu
    rw [minimalExampleRegCost_eq]
    have hD_pos : 0 < pade44Numer u := pade44Numer_pos_of_nonneg hu.le
    have herr_ne : minimalExampleErrorEstimate γ₀ u ≠ 0 := by
      rw [minimalExampleErrorEstimate_apply]
      exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hγ (pow_ne_zero 5 hu.ne')) (by positivity))
    have hpen_pos : 0 < |minimalExampleErrorEstimate γ₀ u / emax| ^ q :=
      Real.rpow_pos_of_pos (abs_pos.mpr (div_ne_zero herr_ne hemax.ne')) q
    exact add_pos (minimalExampleGL8Cost_pos_of_pos hu) hpen_pos
  refine ⟨fun u hu ↦ ?_, fun u hu hmin ↦ ?_⟩
  · change minimalExampleRegCost γ₀ emax q 0 ≤ minimalExampleRegCost γ₀ emax q u
    rw [minimalExampleRegCost_zero γ₀ emax hq]
    rcases hu.1.eq_or_lt with rfl | hpos
    · rw [minimalExampleRegCost_zero γ₀ emax hq]
    · exact (hpos_of_pos hpos).le
  · by_contra hne
    have hpos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hne)
    have hlt : minimalExampleRegCost γ₀ emax q 0 < minimalExampleRegCost γ₀ emax q u := by
      rw [minimalExampleRegCost_zero γ₀ emax hq]
      exact hpos_of_pos hpos
    have hle : minimalExampleRegCost γ₀ emax q u ≤ minimalExampleRegCost γ₀ emax q 0 :=
      hmin ⟨le_rfl, by norm_num⟩
    linarith

/-- Explicit derivative of the benchmark regularized objective `minimalExampleRegCost γ₀ (1 / 5) 2`
(`p = 2`, `ω = 1`, `e_max = 1 / 5`, `q = 2`) at every nonnegative control `0 ≤ u`. -/
theorem minimalExampleRegCost_hasDerivAt (γ₀ : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (minimalExampleRegCost γ₀ (1 / 5) 2)
      ((70560 - 2520 * u ^ 2 + 54 * u ^ 4 - u ^ 6) / (70560 * pade44Numer u ^ 2) +
        2 * γ₀ ^ 2 * u ^ 9 * (5 * pade44Numer u - u * pade44NumerDeriv u) /
          (336 ^ 2 * pade44Numer u ^ 3)) u := by
  have hD_pos : 0 < pade44Numer u := pade44Numer_pos_of_nonneg hu
  have hcost : HasDerivAt minimalExampleGL8Cost
      ((70560 - 2520 * u ^ 2 + 54 * u ^ 4 - u ^ 6) / (70560 * pade44Numer u ^ 2)) u :=
    minimalExampleGL8Cost_hasDerivAt hu
  let g : ℝ → ℝ := fun x ↦ -(γ₀ * x ^ 5 / (336 * pade44Numer x))
  have hnum : HasDerivAt (fun x : ℝ ↦ γ₀ * x ^ 5) (γ₀ * (5 * u ^ 4)) u :=
    (hasDerivAt_pow 5 u).const_mul γ₀
  have hden : HasDerivAt (fun x : ℝ ↦ 336 * pade44Numer x) (336 * pade44NumerDeriv u) u :=
    (pade44Numer_hasDerivAt u).const_mul 336
  have hden_ne : (336 : ℝ) * pade44Numer u ≠ 0 := by positivity
  have hg : HasDerivAt g
      (-((γ₀ * (5 * u ^ 4) * (336 * pade44Numer u) -
        (γ₀ * u ^ 5) * (336 * pade44NumerDeriv u)) / (336 * pade44Numer u) ^ 2)) u :=
    (hnum.div hden hden_ne).neg
  have hgsq : HasDerivAt (fun x : ℝ ↦ g x ^ 2)
      (2 * g u ^ (2 - 1) *
        (-((γ₀ * (5 * u ^ 4) * (336 * pade44Numer u) -
          (γ₀ * u ^ 5) * (336 * pade44NumerDeriv u)) / (336 * pade44Numer u) ^ 2))) u :=
    hg.pow 2
  have hfun : (fun x : ℝ ↦ minimalExampleGL8Cost x + g x ^ 2) =
      minimalExampleRegCost γ₀ (1 / 5) 2 := by
    ext x
    rw [minimalExampleRegCost_eq, Real.rpow_two, sq_abs, minimalExampleErrorEstimate_apply]
    congr 1
    dsimp only [g]
    ring
  rw [← hfun]
  refine (hcost.add hgsq).congr_deriv ?_
  dsimp only [g]
  simp only [Nat.add_one_sub_one, pow_one]
  field_simp [hD_pos.ne']

/-- Strict positivity of the benchmark regularized objective derivative on `[0, ∞)` whenever
`1 ≤ |γ₀|`. -/
theorem minimalExampleRegCost_deriv_pos {γ₀ u : ℝ} (hγ : 1 ≤ |γ₀|) (hu : 0 ≤ u) :
    0 < (70560 - 2520 * u ^ 2 + 54 * u ^ 4 - u ^ 6) / (70560 * pade44Numer u ^ 2) +
      2 * γ₀ ^ 2 * u ^ 9 * (5 * pade44Numer u - u * pade44NumerDeriv u) /
        (336 ^ 2 * pade44Numer u ^ 3) := by
  have hD_pos : 0 < pade44Numer u := pade44Numer_pos_of_nonneg hu
  have hM_eq :
      5 * pade44Numer u - u * pade44NumerDeriv u =
        5 + 2 * u + 9 / 28 * u ^ 2 + 1 / 42 * u ^ 3 + 1 / 1680 * u ^ 4 := by
    rw [pade44Numer_apply, pade44NumerDeriv_apply]
    ring
  have hM_pos : 0 < 5 * pade44Numer u - u * pade44NumerDeriv u := by
    rw [hM_eq]
    positivity
  rcases le_total u 6 with hu6 | h6u
  · have hu2 : u ^ 2 ≤ 36 := by nlinarith
    have hpoly :
        70560 - 2520 * u ^ 2 + 54 * u ^ 4 - u ^ 6 =
          3168 + (36 - u ^ 2) * ((u ^ 2 - 9) ^ 2 + 1791) := by
      ring
    have hnum_pos : 0 < 70560 - 2520 * u ^ 2 + 54 * u ^ 4 - u ^ 6 := by
      rw [hpoly]
      positivity
    have hterm1 :
        0 < (70560 - 2520 * u ^ 2 + 54 * u ^ 4 - u ^ 6) / (70560 * pade44Numer u ^ 2) := by
      positivity
    have hterm2 :
        0 ≤ 2 * γ₀ ^ 2 * u ^ 9 * (5 * pade44Numer u - u * pade44NumerDeriv u) /
          (336 ^ 2 * pade44Numer u ^ 3) := by
      positivity
    linarith
  · have hu_pos : 0 < u := by linarith
    have hpoly1 :
        70560 - 2520 * u ^ 2 + 54 * u ^ 4 = 41160 + 6 * (3 * u ^ 2 - 70) ^ 2 := by
      ring
    have hnum1_pos : 0 < 70560 - 2520 * u ^ 2 + 54 * u ^ 4 := by
      rw [hpoly1]
      positivity
    have hγ2 : 1 ≤ γ₀ ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg γ₀]
    have hu2 : 36 ≤ u ^ 2 := by nlinarith
    have hu3 : 216 ≤ u ^ 3 := by nlinarith
    have hu3_lin : 36 * u ≤ u ^ 3 := by nlinarith
    have hu4 : 36 * u ^ 2 ≤ u ^ 4 := by nlinarith
    have hdom_cube :
        pade44Numer u < 5 / 4 * u ^ 3 * (5 * pade44Numer u - u * pade44NumerDeriv u) := by
      rw [hM_eq, pade44Numer_apply]
      have hexp :
          5 / 4 * u ^ 3 * (5 + 2 * u + 9 / 28 * u ^ 2 + 1 / 42 * u ^ 3 + 1 / 1680 * u ^ 4) =
            25 / 4 * u ^ 3 + 5 / 2 * u ^ 4 + 45 / 112 * u ^ 5 + 5 / 168 * u ^ 6 +
              1 / 1344 * u ^ 7 := by
        ring
      rw [hexp]
      have hu5_nonneg : 0 ≤ u ^ 5 := by positivity
      have hu6_nonneg : 0 ≤ u ^ 6 := by positivity
      have hu7_nonneg : 0 ≤ u ^ 7 := by positivity
      linarith
    have hdom_unit :
        u ^ 6 * pade44Numer u <
          5 / 4 * u ^ 9 * (5 * pade44Numer u - u * pade44NumerDeriv u) := by
      have hmul := mul_lt_mul_of_pos_left hdom_cube (by positivity : 0 < u ^ 6)
      have hrhs :
          u ^ 6 * (5 / 4 * u ^ 3 * (5 * pade44Numer u - u * pade44NumerDeriv u)) =
            5 / 4 * u ^ 9 * (5 * pade44Numer u - u * pade44NumerDeriv u) := by
        ring
      linarith
    have hdom_gamma :
        5 / 4 * u ^ 9 * (5 * pade44Numer u - u * pade44NumerDeriv u) ≤
          5 / 4 * γ₀ ^ 2 * u ^ 9 * (5 * pade44Numer u - u * pade44NumerDeriv u) := by
      have hbase : 0 ≤ 5 / 4 * u ^ 9 * (5 * pade44Numer u - u * pade44NumerDeriv u) := by
        positivity
      calc
        5 / 4 * u ^ 9 * (5 * pade44Numer u - u * pade44NumerDeriv u)
            = 1 * (5 / 4 * u ^ 9 * (5 * pade44Numer u - u * pade44NumerDeriv u)) :=
              (one_mul _).symm
        _ ≤ γ₀ ^ 2 * (5 / 4 * u ^ 9 * (5 * pade44Numer u - u * pade44NumerDeriv u)) :=
            mul_le_mul_of_nonneg_right hγ2 hbase
        _ = 5 / 4 * γ₀ ^ 2 * u ^ 9 * (5 * pade44Numer u - u * pade44NumerDeriv u) := by ring
    have hnum2_pos :
        0 < 5 / 4 * γ₀ ^ 2 * u ^ 9 * (5 * pade44Numer u - u * pade44NumerDeriv u) -
          u ^ 6 * pade44Numer u := by
      linarith
    have hsplit :
        (70560 - 2520 * u ^ 2 + 54 * u ^ 4 - u ^ 6) / (70560 * pade44Numer u ^ 2) +
          2 * γ₀ ^ 2 * u ^ 9 * (5 * pade44Numer u - u * pade44NumerDeriv u) /
            (336 ^ 2 * pade44Numer u ^ 3) =
          (70560 - 2520 * u ^ 2 + 54 * u ^ 4) / (70560 * pade44Numer u ^ 2) +
            (5 / 4 * γ₀ ^ 2 * u ^ 9 * (5 * pade44Numer u - u * pade44NumerDeriv u) -
              u ^ 6 * pade44Numer u) / (70560 * pade44Numer u ^ 3) := by
      field_simp [hD_pos.ne']
      ring
    rw [hsplit]
    positivity

private noncomputable def minimalExampleScaledErr (γ₀ u : ℝ) : ℝ :=
  |γ₀| * (u ^ 5 / (336 * pade44Numer u))

private lemma minimalExampleScaledErr_eq_abs_div {γ₀ u : ℝ} (hu : 0 ≤ u) :
    minimalExampleScaledErr γ₀ u = |minimalExampleErrorEstimate γ₀ u / (1 / 5)| := by
  have hD_pos : 0 < pade44Numer u := pade44Numer_pos_of_nonneg hu
  rw [minimalExampleScaledErr, minimalExampleErrorEstimate_apply]
  have hrew : -(γ₀ * u ^ 5 / (1680 * pade44Numer u)) / (1 / 5) =
      -(γ₀ * (u ^ 5 / (336 * pade44Numer u))) := by
    ring
  rw [hrew, abs_neg, abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg hu 5) (by positivity))]

private lemma minimalExampleScaledErr_pos {γ₀ u : ℝ} (hγ : γ₀ ≠ 0) (hu : 0 < u) :
    0 < minimalExampleScaledErr γ₀ u := by
  have hD_pos : 0 < pade44Numer u := pade44Numer_pos_of_nonneg hu.le
  rw [minimalExampleScaledErr]
  exact mul_pos (abs_pos.mpr hγ) (by positivity)

private lemma minimalExampleScaledErr_hasDerivAt (γ₀ : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (minimalExampleScaledErr γ₀)
      (|γ₀| * (u ^ 4 * (5 * pade44Numer u - u * pade44NumerDeriv u) /
        (336 * pade44Numer u ^ 2))) u := by
  have hD_pos : 0 < pade44Numer u := pade44Numer_pos_of_nonneg hu
  have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 5) (5 * u ^ 4) u := hasDerivAt_pow 5 u
  have hden : HasDerivAt (fun x : ℝ ↦ 336 * pade44Numer x) (336 * pade44NumerDeriv u) u :=
    (pade44Numer_hasDerivAt u).const_mul 336
  have hdiv :
      HasDerivAt (fun x : ℝ ↦ x ^ 5 / (336 * pade44Numer x))
        ((5 * u ^ 4 * (336 * pade44Numer u) - u ^ 5 * (336 * pade44NumerDeriv u)) /
          (336 * pade44Numer u) ^ 2) u :=
    hnum.div hden (by positivity)
  refine (hdiv.const_mul |γ₀|).congr_deriv ?_
  field_simp [hD_pos.ne']

private lemma minimalExampleRegCost_continuousOn (γ₀ : ℝ) {q : ℝ} (hq : 0 < q) :
    ContinuousOn (minimalExampleRegCost γ₀ (1 / 5) q) (Set.Icc 0 30) := by
  have hcost : ContinuousOn minimalExampleGL8Cost (Set.Icc 0 30) := fun u hu ↦
    (minimalExampleGL8Cost_hasDerivAt hu.1).continuousAt.continuousWithinAt
  have herr : ContinuousOn (fun u : ℝ ↦ |minimalExampleErrorEstimate γ₀ u / (1 / 5)| ^ q)
      (Set.Icc 0 30) := by
    intro u hu
    have hD_pos : 0 < pade44Numer u := pade44Numer_pos_of_nonneg hu.1
    have hbase : ContinuousAt (fun x : ℝ ↦ |minimalExampleErrorEstimate γ₀ x / (1 / 5)|) u := by
      have hnum :
          ContinuousAt (fun x : ℝ ↦ -(γ₀ * x ^ 5 / (1680 * pade44Numer x)) / (1 / 5)) u := by
        have hD_cont : ContinuousAt pade44Numer u := (pade44Numer_hasDerivAt u).continuousAt
        fun_prop (disch := positivity)
      exact hnum.abs
    exact (hbase.rpow_const (Or.inr hq.le)).continuousWithinAt
  refine ContinuousOn.congr (hcost.add herr) fun u _ ↦ ?_
  simpa [Pi.add_apply] using minimalExampleRegCost_eq γ₀ (1 / 5) q u

/-- Explicit derivative of the regularized minimal-example objective
`minimalExampleRegCost γ₀ (1 / 5) q` (`p = 2`, `ω = 1`, `e_max = 1 / 5`) for arbitrary exponent
`q : ℝ` at every strictly positive control `0 < u` whenever `γ₀ ≠ 0`. -/
theorem minimalExampleRegCost_hasDerivAt_of_pos {γ₀ : ℝ} (hγ : γ₀ ≠ 0) (q : ℝ) {u : ℝ}
    (hu : 0 < u) :
    HasDerivAt (minimalExampleRegCost γ₀ (1 / 5) q)
      ((70560 - 2520 * u ^ 2 + 54 * u ^ 4 - u ^ 6) / (70560 * pade44Numer u ^ 2) +
        q * (|γ₀| * (u ^ 5 / (336 * pade44Numer u))) ^ (q - 1) *
          (|γ₀| * (u ^ 4 * (5 * pade44Numer u - u * pade44NumerDeriv u) /
            (336 * pade44Numer u ^ 2)))) u := by
  have hcost := minimalExampleGL8Cost_hasDerivAt hu.le
  have herr := minimalExampleScaledErr_hasDerivAt γ₀ hu.le
  have herr_pos := minimalExampleScaledErr_pos hγ hu
  have hpow : HasDerivAt (fun x : ℝ ↦ minimalExampleScaledErr γ₀ x ^ q)
      (q * minimalExampleScaledErr γ₀ u ^ (q - 1) *
        (|γ₀| * (u ^ 4 * (5 * pade44Numer u - u * pade44NumerDeriv u) /
          (336 * pade44Numer u ^ 2)))) u := by
    have hcomp := (Real.hasDerivAt_rpow_const (p := q) (Or.inl herr_pos.ne')).comp u herr
    simpa [Function.comp_def, mul_assoc] using hcomp
  have hsum := hcost.add hpow
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.mono (Ioi_mem_nhds hu) fun x hx ↦ ?_)
  rw [minimalExampleRegCost_eq]
  simp [Pi.add_apply, minimalExampleScaledErr_eq_abs_div hx.le]

private lemma minimalExampleRegCost_deriv_pos_of_pos {γ₀ q u : ℝ} (hγ : 1 ≤ |γ₀|)
    (hq : 1 / 2 ≤ q) (hu0 : 0 < u) (hu30 : u ≤ 30) :
    0 < (70560 - 2520 * u ^ 2 + 54 * u ^ 4 - u ^ 6) / (70560 * pade44Numer u ^ 2) +
      q * (|γ₀| * (u ^ 5 / (336 * pade44Numer u))) ^ (q - 1) *
        (|γ₀| * (u ^ 4 * (5 * pade44Numer u - u * pade44NumerDeriv u) /
          (336 * pade44Numer u ^ 2))) := by
  have hD_pos : 0 < pade44Numer u := pade44Numer_pos_of_nonneg hu0.le
  have hM_eq :
      5 * pade44Numer u - u * pade44NumerDeriv u =
        5 + 2 * u + 9 / 28 * u ^ 2 + 1 / 42 * u ^ 3 + 1 / 1680 * u ^ 4 := by
    rw [pade44Numer_apply, pade44NumerDeriv_apply]
    ring
  have hM_pos : 0 < 5 * pade44Numer u - u * pade44NumerDeriv u := by
    rw [hM_eq]
    positivity
  have hγ_ne : γ₀ ≠ 0 := abs_pos.mp (by linarith)
  have herr_pos : 0 < minimalExampleScaledErr γ₀ u := minimalExampleScaledErr_pos hγ_ne hu0
  have hq_pos : 0 < q := by linarith
  rcases le_total u 6 with hu6 | h6u
  · have hu2 : u ^ 2 ≤ 36 := by nlinarith
    have hpoly :
        70560 - 2520 * u ^ 2 + 54 * u ^ 4 - u ^ 6 =
          3168 + (36 - u ^ 2) * ((u ^ 2 - 9) ^ 2 + 1791) := by
      ring
    have hnum_pos : 0 < 70560 - 2520 * u ^ 2 + 54 * u ^ 4 - u ^ 6 := by
      rw [hpoly]
      positivity
    have hterm1 :
        0 < (70560 - 2520 * u ^ 2 + 54 * u ^ 4 - u ^ 6) / (70560 * pade44Numer u ^ 2) := by
      positivity
    have hterm2 :
        0 ≤ q * (|γ₀| * (u ^ 5 / (336 * pade44Numer u))) ^ (q - 1) *
          (|γ₀| * (u ^ 4 * (5 * pade44Numer u - u * pade44NumerDeriv u) /
            (336 * pade44Numer u ^ 2))) := by
      positivity
    linarith
  · have hpoly1 :
        70560 - 2520 * u ^ 2 + 54 * u ^ 4 = 41160 + 6 * (3 * u ^ 2 - 70) ^ 2 := by
      ring
    have hnum1_pos : 0 < 70560 - 2520 * u ^ 2 + 54 * u ^ 4 := by
      rw [hpoly1]
      positivity
    let r : ℝ := u ^ 5 / (336 * pade44Numer u)
    have hr_pos : 0 < r := by positivity
    have hr_ge_one : 1 ≤ r := by
      rw [le_div_iff₀ (by positivity), one_mul]
      have h336D : 336 * pade44Numer u =
          336 + 168 * u + 36 * u ^ 2 + 4 * u ^ 3 + u ^ 4 / 5 := by
        rw [pade44Numer_apply]
        ring
      have hu2 : 36 ≤ u ^ 2 := by nlinarith
      have hu3 : 216 ≤ u ^ 3 := by nlinarith
      have hu4 : 1296 ≤ u ^ 4 := by nlinarith
      have hu5 : 6 * u ^ 4 ≤ u ^ 5 := by nlinarith
      nlinarith
    have hr_le_150 : r ≤ 150 := by
      have hD_ge : u ^ 4 / 1680 ≤ pade44Numer u := by
        rw [pade44Numer_apply]
        have : 0 ≤ 1 + u / 2 + 3 / 28 * u ^ 2 + 1 / 84 * u ^ 3 := by positivity
        linarith
      have hden_ge : u ^ 4 / 5 ≤ 336 * pade44Numer u := by linarith
      have hr_le_5u : r ≤ 5 * u := by
        rw [div_le_iff₀ (by positivity)]
        have : 5 * u * (u ^ 4 / 5) = u ^ 5 := by ring
        nlinarith
      linarith
    have hpow_lb : 1 / 13 ≤ r ^ (q - 1) := by
      rcases le_total 1 q with h1q | hq1
      · exact le_trans (by norm_num) (Real.one_le_rpow hr_ge_one (sub_nonneg.mpr h1q))
      · have hexp : -(1 / 2 : ℝ) ≤ q - 1 := by linarith
        have h1 : (150 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ r ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hr_pos hr_le_150 (by norm_num)
        have h2 : r ^ (-(1 / 2 : ℝ)) ≤ r ^ (q - 1) :=
          Real.rpow_le_rpow_of_exponent_le hr_ge_one hexp
        have h13 : (1 / 13 : ℝ) ≤ (150 : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg (by norm_num), one_div, inv_le_inv₀ (by norm_num) (by positivity)]
          rw [← Real.sqrt_eq_rpow]
          exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num) |>.le
        linarith
    have hsplit_pow : (|γ₀| * r) ^ (q - 1) * |γ₀| =
        |γ₀| ^ q * r ^ (q - 1) := by
      have hmul : (|γ₀| * r) ^ (q - 1) = |γ₀| ^ (q - 1) * r ^ (q - 1) :=
        Real.mul_rpow (abs_nonneg γ₀) hr_pos.le
      rw [hmul]
      have hγ_pow : |γ₀| ^ (q - 1) * |γ₀| = |γ₀| ^ q := by
        conv_rhs => rw [show q = q - 1 + 1 by ring, Real.rpow_add (abs_pos.mpr hγ_ne),
          Real.rpow_one]
      calc
        |γ₀| ^ (q - 1) * r ^ (q - 1) * |γ₀|
            = (|γ₀| ^ (q - 1) * |γ₀|) * r ^ (q - 1) := by ring
        _ = |γ₀| ^ q * r ^ (q - 1) := by rw [hγ_pow]
    have hγq_ge : 1 ≤ |γ₀| ^ q := Real.one_le_rpow hγ hq_pos.le
    have hM_lb : 135 / 2 * u ^ 2 ≤ 210 * (5 * pade44Numer u - u * pade44NumerDeriv u) := by
      rw [hM_eq]
      have : 0 ≤ 1050 + 420 * u + 5 * u ^ 3 + 1 / 8 * u ^ 4 := by positivity
      linarith
    have hcoeff_ge : u ^ 2 ≤ 210 * q * |γ₀| ^ q * r ^ (q - 1) *
        (5 * pade44Numer u - u * pade44NumerDeriv u) := by
      have hq_r : 1 / 26 ≤ q * r ^ (q - 1) := by nlinarith
      have hq_γr : 1 / 26 ≤ q * |γ₀| ^ q * r ^ (q - 1) := by
        have : q * r ^ (q - 1) ≤ q * |γ₀| ^ q * r ^ (q - 1) := by
          have hnn : 0 ≤ q * r ^ (q - 1) := by positivity
          calc
            q * r ^ (q - 1) = 1 * (q * r ^ (q - 1)) := (one_mul _).symm
            _ ≤ |γ₀| ^ q * (q * r ^ (q - 1)) := mul_le_mul_of_nonneg_right hγq_ge hnn
            _ = q * |γ₀| ^ q * r ^ (q - 1) := by ring
        linarith
      nlinarith
    have hdom : u ^ 6 / (70560 * pade44Numer u ^ 2) ≤
        q * (|γ₀| * r) ^ (q - 1) *
          (|γ₀| * (u ^ 4 * (5 * pade44Numer u - u * pade44NumerDeriv u) /
            (336 * pade44Numer u ^ 2))) := by
      have hre :
          q * (|γ₀| * r) ^ (q - 1) *
            (|γ₀| * (u ^ 4 * (5 * pade44Numer u - u * pade44NumerDeriv u) /
              (336 * pade44Numer u ^ 2))) =
            (210 * q * |γ₀| ^ q * r ^ (q - 1) * (5 * pade44Numer u - u * pade44NumerDeriv u)) *
              u ^ 4 / (70560 * pade44Numer u ^ 2) := by
        calc
          q * (|γ₀| * r) ^ (q - 1) *
            (|γ₀| * (u ^ 4 * (5 * pade44Numer u - u * pade44NumerDeriv u) /
              (336 * pade44Numer u ^ 2)))
              = q * ((|γ₀| * r) ^ (q - 1) * |γ₀|) *
                  (u ^ 4 * (5 * pade44Numer u - u * pade44NumerDeriv u) /
                    (336 * pade44Numer u ^ 2)) := by ring
          _ = q * (|γ₀| ^ q * r ^ (q - 1)) *
                  (u ^ 4 * (5 * pade44Numer u - u * pade44NumerDeriv u) /
                    (336 * pade44Numer u ^ 2)) := by rw [hsplit_pow]
          _ = (210 * q * |γ₀| ^ q * r ^ (q - 1) *
                  (5 * pade44Numer u - u * pade44NumerDeriv u)) * u ^ 4 /
                  (70560 * pade44Numer u ^ 2) := by
                field_simp [hD_pos.ne']
                ring
      rw [hre, div_le_div_iff_of_pos_right (by positivity)]
      have : u ^ 6 = u ^ 2 * u ^ 4 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hcoeff_ge (by positivity)
    have hterm1 :
        0 < (70560 - 2520 * u ^ 2 + 54 * u ^ 4) / (70560 * pade44Numer u ^ 2) := by
      positivity
    have hsplit_main :
        (70560 - 2520 * u ^ 2 + 54 * u ^ 4 - u ^ 6) / (70560 * pade44Numer u ^ 2) +
          q * (|γ₀| * r) ^ (q - 1) *
            (|γ₀| * (u ^ 4 * (5 * pade44Numer u - u * pade44NumerDeriv u) /
              (336 * pade44Numer u ^ 2))) =
          (70560 - 2520 * u ^ 2 + 54 * u ^ 4) / (70560 * pade44Numer u ^ 2) +
            (q * (|γ₀| * r) ^ (q - 1) *
              (|γ₀| * (u ^ 4 * (5 * pade44Numer u - u * pade44NumerDeriv u) /
                (336 * pade44Numer u ^ 2))) -
              u ^ 6 / (70560 * pade44Numer u ^ 2)) := by
      ring
    change 0 < (70560 - 2520 * u ^ 2 + 54 * u ^ 4 - u ^ 6) / (70560 * pade44Numer u ^ 2) +
      q * (|γ₀| * r) ^ (q - 1) *
        (|γ₀| * (u ^ 4 * (5 * pade44Numer u - u * pade44NumerDeriv u) /
          (336 * pade44Numer u ^ 2)))
    rw [hsplit_main]
    linarith

/-- Strict monotonicity of the regularized objective `minimalExampleRegCost γ₀ (1 / 5) q` on the
feasible interval `[0, 30]` whenever `1 ≤ |γ₀|` and `1 / 2 ≤ q` (covering all `q ≥ 1 / 2`,
including the benchmark `q = 2` and `q = 1`). -/
theorem minimalExampleRegCost_strictMonoOn {γ₀ q : ℝ} (hγ : 1 ≤ |γ₀|) (hq : 1 / 2 ≤ q) :
    StrictMonoOn (minimalExampleRegCost γ₀ (1 / 5) q) (Set.Icc 0 30) := by
  have hγ_ne : γ₀ ≠ 0 := abs_pos.mp (by linarith)
  have hq_pos : 0 < q := by linarith
  have hcont : ContinuousOn (minimalExampleRegCost γ₀ (1 / 5) q) (Set.Icc 0 30) :=
    minimalExampleRegCost_continuousOn γ₀ hq_pos
  have hderiv_pos :
      ∀ u ∈ interior (Set.Icc (0 : ℝ) 30),
        0 < deriv (minimalExampleRegCost γ₀ (1 / 5) q) u := by
    intro u hu
    rw [interior_Icc] at hu
    rw [(minimalExampleRegCost_hasDerivAt_of_pos hγ_ne q hu.1).deriv]
    exact minimalExampleRegCost_deriv_pos_of_pos hγ hq hu.1 hu.2.le
  exact strictMonoOn_of_deriv_pos (convex_Icc 0 30) hcont hderiv_pos

/-- Elimination of spurious local minima for the regularized minimal-example problem: for
`1 ≤ |γ₀|` and `1 / 2 ≤ q`, every local minimizer of `minimalExampleRegCost γ₀ (1 / 5) q` on
`[0, 30]` equals `0`. -/
theorem minimalExampleRegCost_no_spurious_local_min {γ₀ q u : ℝ} (hγ : 1 ≤ |γ₀|) (hq : 1 / 2 ≤ q)
    (hu : u ∈ Set.Icc 0 30)
    (hmin : IsLocalMinOn (minimalExampleRegCost γ₀ (1 / 5) q) (Set.Icc 0 30) u) :
    u = 0 := by
  by_contra hne
  have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hne)
  obtain ⟨t, ht_open, hu_t, ht_sub⟩ := mem_nhdsWithin.mp hmin
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (ht_open.mem_nhds hu_t)
  let v : ℝ := max (u / 2) (u - δ / 2)
  have hv_mem : v ∈ Set.Icc (0 : ℝ) 30 :=
    ⟨le_trans (by positivity) (le_max_left _ _), max_le (by linarith [hu.2]) (by linarith [hu.2])⟩
  have hvu : v < u := max_lt (by linarith) (by linarith)
  have hv_ball : v ∈ Metric.ball u δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hvu)]
    have hv_ge : u - δ / 2 ≤ v := le_max_right _ _
    linarith
  have hle : minimalExampleRegCost γ₀ (1 / 5) q u ≤ minimalExampleRegCost γ₀ (1 / 5) q v :=
    ht_sub ⟨hball hv_ball, hv_mem⟩
  have hlt : minimalExampleRegCost γ₀ (1 / 5) q v < minimalExampleRegCost γ₀ (1 / 5) q u :=
    minimalExampleRegCost_strictMonoOn hγ hq hv_mem hu hvu
  linarith

/-- Benchmark specialization at `γ₀ = 1`, `q = 2`: `u = 0` is the unique local minimizer of
`minimalExampleRegCost 1 (1 / 5) 2` on `[0, 30]`. -/
theorem minimalExampleRegCost_benchmark_no_spurious_local_min {u : ℝ} (hu : u ∈ Set.Icc 0 30)
    (hmin : IsLocalMinOn (minimalExampleRegCost 1 (1 / 5) 2) (Set.Icc 0 30) u) :
    u = 0 :=
  minimalExampleRegCost_no_spurious_local_min (by norm_num) (by norm_num) hu hmin

private lemma pade44Numer_le_thirty {u : ℝ} (hu0 : 0 ≤ u) (hu30 : u ≤ 30) :
    pade44Numer u ≤ 916 := by
  have h30 : pade44Numer 30 = 916 := by
    rw [pade44Numer_apply]
    norm_num
  rw [← h30, pade44Numer_apply, pade44Numer_apply]
  have hp2 : u ^ 2 ≤ 30 ^ 2 := pow_le_pow_left₀ hu0 hu30 2
  have hp3 : u ^ 3 ≤ 30 ^ 3 := pow_le_pow_left₀ hu0 hu30 3
  have hp4 : u ^ 4 ≤ 30 ^ 4 := pow_le_pow_left₀ hu0 hu30 4
  linarith

private lemma pade44Numer_ge_28 {u : ℝ} (hu28 : 28 ≤ u) :
    700 ≤ pade44Numer u := by
  rw [pade44Numer_apply]
  have hp2 : 28 ^ 2 ≤ u ^ 2 := by nlinarith
  have hp3 : 28 ^ 3 ≤ u ^ 3 := by nlinarith
  have hp4 : 28 ^ 4 ≤ u ^ 4 := by nlinarith
  linarith

private lemma gl8_neg_num_on_28_30 {u : ℝ} (hu28 : 28 ≤ u) :
    70560 - 2520 * u ^ 2 + 54 * u ^ 4 - u ^ 6 ≤ -(730 * u ^ 4) := by
  have hu2 : 784 ≤ u ^ 2 := by nlinarith
  have h1 : 70560 ≤ 2520 * u ^ 2 := by nlinarith
  have h2 : 784 * u ^ 4 ≤ u ^ 6 := by
    have : u ^ 6 = u ^ 2 * u ^ 4 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hu2 (by positivity)
  linarith

private lemma five_pade_sub_u_deriv_le_thirty {u : ℝ} (hu0 : 0 ≤ u) (hu30 : u ≤ 30) :
    5 * pade44Numer u - u * pade44NumerDeriv u ≤ 10355 / 7 := by
  have hM : 5 * pade44Numer u - u * pade44NumerDeriv u =
      5 + 2 * u + 9 / 28 * u ^ 2 + 1 / 42 * u ^ 3 + 1 / 1680 * u ^ 4 := by
    rw [pade44Numer_apply, pade44NumerDeriv_apply]
    ring
  rw [hM]
  have hp2 : u ^ 2 ≤ 30 ^ 2 := pow_le_pow_left₀ hu0 hu30 2
  have hp3 : u ^ 3 ≤ 30 ^ 3 := pow_le_pow_left₀ hu0 hu30 3
  have hp4 : u ^ 4 ≤ 30 ^ 4 := pow_le_pow_left₀ hu0 hu30 4
  linarith

/-- **Counterexample for small `|γ₀|`**: without a lower bound on `|γ₀|`, the benchmark
regularization `p = 2, ω = 1, e_max = 1 / 5, q = 2` fails to eliminate the spurious local
minimum at `u = 30`. Specifically, for `γ₀ = 1 / 1000`, `u = 30` remains a local minimizer of
`minimalExampleRegCost (1 / 1000) (1 / 5) 2` on `[0, 30]` with cost strictly below `u = 10`. -/
theorem minimalExampleRegCost_spurious_local_min_of_small_gamma :
    IsLocalMinOn (minimalExampleRegCost (1 / 1000) (1 / 5) 2) (Set.Icc 0 30) 30 ∧
      minimalExampleRegCost (1 / 1000) (1 / 5) 2 30 <
        minimalExampleRegCost (1 / 1000) (1 / 5) 2 10 := by
  let f : ℝ → ℝ := minimalExampleRegCost (1 / 1000) (1 / 5) 2
  have hcont : ContinuousOn f (Set.Icc 28 30) :=
    (minimalExampleRegCost_continuousOn (1 / 1000) (by norm_num)).mono
      (fun u hu ↦ ⟨by linarith [hu.1], hu.2⟩)
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc (28 : ℝ) 30)) := by
    intro u hu
    rw [interior_Icc] at hu
    exact (minimalExampleRegCost_hasDerivAt (1 / 1000)
      (by linarith [hu.1])).differentiableAt.differentiableWithinAt
  have hderiv_nonpos : ∀ u ∈ interior (Set.Icc (28 : ℝ) 30), deriv f u ≤ 0 := by
    intro u hu
    rw [interior_Icc] at hu
    have hu0 : 0 ≤ u := by linarith [hu.1]
    rw [(minimalExampleRegCost_hasDerivAt (1 / 1000) hu0).deriv]
    have hD_pos : 0 < pade44Numer u := pade44Numer_pos_of_nonneg hu0
    have hD_ge : 700 ≤ pade44Numer u := pade44Numer_ge_28 hu.1.le
    have hnum_le : 70560 - 2520 * u ^ 2 + 54 * u ^ 4 - u ^ 6 ≤ -(730 * u ^ 4) :=
      gl8_neg_num_on_28_30 hu.1.le
    have hM_nonneg : 0 ≤ 5 * pade44Numer u - u * pade44NumerDeriv u := by
      rw [pade44Numer_apply, pade44NumerDeriv_apply]
      have : 5 * (1 + u / 2 + 3 / 28 * u ^ 2 + 1 / 84 * u ^ 3 + 1 / 1680 * u ^ 4) -
          u * (1 / 2 + 3 / 14 * u + 1 / 28 * u ^ 2 + 1 / 420 * u ^ 3) =
          5 + 2 * u + 9 / 28 * u ^ 2 + 1 / 42 * u ^ 3 + 1 / 1680 * u ^ 4 := by ring
      rw [this]
      positivity
    have hM_le : 5 * pade44Numer u - u * pade44NumerDeriv u ≤ 10355 / 7 :=
      five_pade_sub_u_deriv_le_thirty hu0 hu.2.le
    have hu5_le : u ^ 5 ≤ 30 ^ 5 := pow_le_pow_left₀ hu0 hu.2.le 5
    have hpen_num :
        5 / 4 * ((1 / 1000 : ℝ) ^ 2) * u ^ 5 * (5 * pade44Numer u - u * pade44NumerDeriv u) ≤
          730 * pade44Numer u := by
      have h1 : 5 / 4 * ((1 / 1000 : ℝ) ^ 2) * u ^ 5 *
          (5 * pade44Numer u - u * pade44NumerDeriv u) ≤
          5 / 4 * ((1 / 1000 : ℝ) ^ 2) * 30 ^ 5 * (10355 / 7) := by
        have hb : 5 / 4 * ((1 / 1000 : ℝ) ^ 2) * u ^ 5 ≤
            5 / 4 * ((1 / 1000 : ℝ) ^ 2) * 30 ^ 5 := by
          gcongr
        exact mul_le_mul hb hM_le hM_nonneg (by positivity)
      linarith
    have hcomb :
        (70560 - 2520 * u ^ 2 + 54 * u ^ 4 - u ^ 6) / (70560 * pade44Numer u ^ 2) +
          2 * (1 / 1000) ^ 2 * u ^ 9 * (5 * pade44Numer u - u * pade44NumerDeriv u) /
            (336 ^ 2 * pade44Numer u ^ 3) =
          ((70560 - 2520 * u ^ 2 + 54 * u ^ 4 - u ^ 6) * pade44Numer u +
            5 / 4 * (1 / 1000) ^ 2 * u ^ 9 * (5 * pade44Numer u - u * pade44NumerDeriv u)) /
            (70560 * pade44Numer u ^ 3) := by
      field_simp [hD_pos.ne']
      ring
    rw [hcomb]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    have h1 : (70560 - 2520 * u ^ 2 + 54 * u ^ 4 - u ^ 6) * pade44Numer u ≤
        -(730 * u ^ 4) * pade44Numer u :=
      mul_le_mul_of_nonneg_right hnum_le hD_pos.le
    have h2 : 5 / 4 * (1 / 1000 : ℝ) ^ 2 * u ^ 9 * (5 * pade44Numer u - u * pade44NumerDeriv u) ≤
        (730 * pade44Numer u) * u ^ 4 := by
      have : 5 / 4 * (1 / 1000 : ℝ) ^ 2 * u ^ 9 * (5 * pade44Numer u - u * pade44NumerDeriv u) =
          (5 / 4 * (1 / 1000 : ℝ) ^ 2 * u ^ 5 * (5 * pade44Numer u - u * pade44NumerDeriv u)) *
            u ^ 4 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hpen_num (by positivity)
    linarith
  have hanti : AntitoneOn f (Set.Icc 28 30) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 28 30) hcont hdiff hderiv_nonpos
  refine ⟨?_, ?_⟩
  · refine eventually_nhdsWithin_iff.mpr
      (Filter.Eventually.mono (Ioi_mem_nhds (by norm_num : (28 : ℝ) < 30)) fun u hu28 hu_mem ↦ ?_)
    exact hanti ⟨hu28.le, hu_mem.2⟩ ⟨by norm_num, le_rfl⟩ hu_mem.2
  · norm_num [minimalExampleRegCost_eq, minimalExampleGL8Cost_apply,
      minimalExampleGL8Endpoint_apply, minimalExampleErrorEstimate_apply, pade44Numer_apply]

/-- **Counterexample for small `q > 0`**: even at `γ₀ = 1`, eliminating the spurious local minimum
requires a lower bound on the outer exponent `q`. Specifically, for `q = 1 / 100`, `u = 30` remains
a local minimizer of `minimalExampleRegCost 1 (1 / 5) (1 / 100)` on `[0, 30]` with cost strictly
below `u = 10`. -/
theorem minimalExampleRegCost_spurious_local_min_of_small_q :
    IsLocalMinOn (minimalExampleRegCost 1 (1 / 5) (1 / 100)) (Set.Icc 0 30) 30 ∧
      minimalExampleRegCost 1 (1 / 5) (1 / 100) 30 <
        minimalExampleRegCost 1 (1 / 5) (1 / 100) 10 := by
  let f : ℝ → ℝ := minimalExampleRegCost 1 (1 / 5) (1 / 100)
  have hcont : ContinuousOn f (Set.Icc 28 30) :=
    (minimalExampleRegCost_continuousOn 1 (by norm_num)).mono
      (fun u hu ↦ ⟨by linarith [hu.1], hu.2⟩)
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc (28 : ℝ) 30)) := by
    intro u hu
    rw [interior_Icc] at hu
    exact (@minimalExampleRegCost_hasDerivAt_of_pos 1 (by norm_num) (1 / 100) u
      (by linarith [hu.1])).differentiableAt.differentiableWithinAt
  have hderiv_nonpos : ∀ u ∈ interior (Set.Icc (28 : ℝ) 30), deriv f u ≤ 0 := by
    intro u hu
    rw [interior_Icc] at hu
    have hu0 : 0 < u := by linarith [hu.1]
    rw [(@minimalExampleRegCost_hasDerivAt_of_pos 1 (by norm_num) (1 / 100) u hu0).deriv]
    have hD_pos : 0 < pade44Numer u := pade44Numer_pos_of_nonneg hu0.le
    have hD_le : pade44Numer u ≤ 916 := pade44Numer_le_thirty hu0.le hu.2.le
    have hnum_le : 70560 - 2520 * u ^ 2 + 54 * u ^ 4 - u ^ 6 ≤ -(730 * u ^ 4) :=
      gl8_neg_num_on_28_30 hu.1.le
    have hM_nonneg : 0 ≤ 5 * pade44Numer u - u * pade44NumerDeriv u := by
      rw [pade44Numer_apply, pade44NumerDeriv_apply]
      have : 5 * (1 + u / 2 + 3 / 28 * u ^ 2 + 1 / 84 * u ^ 3 + 1 / 1680 * u ^ 4) -
          u * (1 / 2 + 3 / 14 * u + 1 / 28 * u ^ 2 + 1 / 420 * u ^ 3) =
          5 + 2 * u + 9 / 28 * u ^ 2 + 1 / 42 * u ^ 3 + 1 / 1680 * u ^ 4 := by ring
      rw [this]
      positivity
    have hM_le : 5 * pade44Numer u - u * pade44NumerDeriv u ≤ 10355 / 7 :=
      five_pade_sub_u_deriv_le_thirty hu0.le hu.2.le
    have herr_ge_25 : (25 : ℝ) ≤ |(1 : ℝ)| * (u ^ 5 / (336 * pade44Numer u)) := by
      rw [abs_one, one_mul, le_div_iff₀ (by positivity)]
      have hu5 : (28 : ℝ) ^ 5 ≤ u ^ 5 := pow_le_pow_left₀ (by norm_num) hu.1.le 5
      linarith
    have herr_pow_le : (|(1 : ℝ)| * (u ^ 5 / (336 * pade44Numer u))) ^ ((1 / 100 : ℝ) - 1) ≤
        1 / 5 := by
      have h1 : (|(1 : ℝ)| * (u ^ 5 / (336 * pade44Numer u))) ^ ((1 / 100 : ℝ) - 1) ≤
          (|(1 : ℝ)| * (u ^ 5 / (336 * pade44Numer u))) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h2 : (|(1 : ℝ)| * (u ^ 5 / (336 * pade44Numer u))) ^ (-(1 / 2 : ℝ)) ≤
          (25 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) herr_ge_25 (by norm_num)
      have h25 : (25 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 5 := by
        have hsqrt : Real.sqrt 25 = 5 := by
          rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, hsqrt]
        norm_num
      linarith
    have hcoeff :
        210 * (1 / 100 : ℝ) *
          (|(1 : ℝ)| * (u ^ 5 / (336 * pade44Numer u))) ^ ((1 / 100 : ℝ) - 1) *
          (5 * pade44Numer u - u * pade44NumerDeriv u) ≤ 730 := by
      have h1 : (1 / 100 : ℝ) *
          (|(1 : ℝ)| * (u ^ 5 / (336 * pade44Numer u))) ^ ((1 / 100 : ℝ) - 1) ≤
          (1 / 100 : ℝ) * (1 / 5) := by
        gcongr
      have h2 : 210 * ((1 / 100 : ℝ) *
          (|(1 : ℝ)| * (u ^ 5 / (336 * pade44Numer u))) ^ ((1 / 100 : ℝ) - 1)) *
          (5 * pade44Numer u - u * pade44NumerDeriv u) ≤
          210 * ((1 / 100 : ℝ) * (1 / 5)) * (10355 / 7) := by
        exact mul_le_mul (by linarith) hM_le hM_nonneg (by positivity)
      linarith
    have hcomb :
        (70560 - 2520 * u ^ 2 + 54 * u ^ 4 - u ^ 6) / (70560 * pade44Numer u ^ 2) +
          (1 / 100 : ℝ) * (|(1 : ℝ)| * (u ^ 5 / (336 * pade44Numer u))) ^ ((1 / 100 : ℝ) - 1) *
            (|(1 : ℝ)| * (u ^ 4 * (5 * pade44Numer u - u * pade44NumerDeriv u) /
              (336 * pade44Numer u ^ 2))) =
          ((70560 - 2520 * u ^ 2 + 54 * u ^ 4 - u ^ 6) +
            (210 * (1 / 100) *
              (|(1 : ℝ)| * (u ^ 5 / (336 * pade44Numer u))) ^ ((1 / 100 : ℝ) - 1) *
              (5 * pade44Numer u - u * pade44NumerDeriv u)) * u ^ 4) /
            (70560 * pade44Numer u ^ 2) := by
      rw [abs_one, one_mul]
      field_simp [hD_pos.ne']
      ring
    rw [hcomb]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    have hmul :
        (210 * (1 / 100 : ℝ) *
          (|(1 : ℝ)| * (u ^ 5 / (336 * pade44Numer u))) ^ ((1 / 100 : ℝ) - 1) *
          (5 * pade44Numer u - u * pade44NumerDeriv u)) * u ^ 4 ≤ 730 * u ^ 4 :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    linarith
  have hanti : AntitoneOn f (Set.Icc 28 30) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 28 30) hcont hdiff hderiv_nonpos
  refine ⟨?_, ?_⟩
  · refine eventually_nhdsWithin_iff.mpr
      (Filter.Eventually.mono (Ioi_mem_nhds (by norm_num : (28 : ℝ) < 30)) fun u hu28 hu_mem ↦ ?_)
    exact hanti ⟨hu28.le, hu_mem.2⟩ ⟨by norm_num, le_rfl⟩ hu_mem.2
  · rw [minimalExampleRegCost_eq, minimalExampleRegCost_eq,
      ← minimalExampleScaledErr_eq_abs_div (by norm_num),
      ← minimalExampleScaledErr_eq_abs_div (by norm_num)]
    have hcost30 : minimalExampleGL8Cost 30 = 2355 / 3206 := minimalExampleGL8Cost_thirty
    have hcost10 : minimalExampleGL8Cost 10 = 355 / 363 := by
      norm_num [minimalExampleGL8Cost_apply, minimalExampleGL8Endpoint_apply, pade44Numer_apply]
    have herr10_ge : (1 : ℝ) ≤ minimalExampleScaledErr 1 10 := by
      rw [minimalExampleScaledErr, abs_one, one_mul]
      norm_num [pade44Numer_apply]
    have hpow10 : (1 : ℝ) ≤ minimalExampleScaledErr 1 10 ^ (1 / 100 : ℝ) :=
      Real.one_le_rpow herr10_ge (by norm_num)
    have herr30_le : minimalExampleScaledErr 1 30 ≤ 100 := by
      rw [minimalExampleScaledErr, abs_one, one_mul]
      norm_num [pade44Numer_apply]
    have hpow30 : minimalExampleScaledErr 1 30 ^ (1 / 100 : ℝ) ≤ 11 / 10 := by
      have h1 : minimalExampleScaledErr 1 30 ^ (1 / 100 : ℝ) ≤ (100 : ℝ) ^ (1 / 100 : ℝ) :=
        Real.rpow_le_rpow (minimalExampleScaledErr_pos (by norm_num) (by norm_num)).le
          herr30_le (by norm_num)
      have h2 : (100 : ℝ) ^ (1 / 100 : ℝ) ≤ 11 / 10 := by
        rw [← Real.rpow_le_rpow_iff (z := 100) (by positivity) (by positivity) (by norm_num)]
        rw [← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    linarith

end Papers.arxiv_2503_12621
