/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. M. D. Chan, D. T. Crommelin, M. R. H.
   Mandjes, "Asymptotic behavior for a general class of spreading models", arXiv:2511.02437
   (v1), https://arxiv.org/abs/2511.02437v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02437.IntegrabilityInterdependence

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Subexponential Decay from a Dependency 3-Cycle

This module formalizes Section 3.3.2 (`\label{example:3-cycle}`, Equation `\eqref{eq:three_cycle}`,
Figure 7 `\label{fig:graphs_3cycle_example}`) and Appendix C (`\label{app:other}`, Lemma 6
`\label{lem:quadr_ineq}`, Proposition 2 `\label{prop:three_cycle_lim0}`, and Proposition 3
`\label{prop:three_cycle_algebraic}`) of K. M. D. Chan, D. T. Crommelin, and M. R. H. Mandjes,
*"Asymptotic behavior for a general class of spreading models"* (`arXiv:2511.02437v1`).

## Main declarations

- `Papers.arxiv_2511_02437.elementary_symmetric_two_le_sq_div_three`,
  `Papers.arxiv_2511_02437.elementary_symmetric_two_le_sq_div_three'`
- `Papers.arxiv_2511_02437.threeCycleOffDiagRate`, `Papers.arxiv_2511_02437.threeCycleModel`,
  `Papers.arxiv_2511_02437.threeCycleModel_rate`,
  `Papers.arxiv_2511_02437.threeCycleModel_transitionGraph_adj`,
  `Papers.arxiv_2511_02437.isAcyclic_transitionGraph_threeCycleModel`,
  `Papers.arxiv_2511_02437.threeCycleModel_dependencyGraph_adj`,
  `Papers.arxiv_2511_02437.not_isAcyclic_dependencyGraph_threeCycleModel`,
  `Papers.arxiv_2511_02437.exists_threeCycleModel_isSolution_of_init`
- `Papers.arxiv_2511_02437.threeCycle_ode_pos`,
  `Papers.arxiv_2511_02437.threeCycle_ode_tendsto_zero`,
  `Papers.arxiv_2511_02437.threeCycleModel_tendsto_zero`,
  `Papers.arxiv_2511_02437.threeCycleModel_isVanishing`,
  `Papers.arxiv_2511_02437.threeCycleModel_tendsto_three_one`,
  `Papers.arxiv_2511_02437.not_isDagMinus_threeCycleModel`
- `Papers.arxiv_2511_02437.threeCycle_ode_max_ge`,
  `Papers.arxiv_2511_02437.threeCycleModel_max_ge`,
  `Papers.arxiv_2511_02437.threeCycleModel_exists_algebraic_lower_bound`,
  `Papers.arxiv_2511_02437.threeCycleModel_not_exists_exp_bound_max`,
  `Papers.arxiv_2511_02437.threeCycleModel_exists_not_integrableOn`,
  `Papers.arxiv_2511_02437.threeCycleModel_exists_not_hasExponentialDecay`,
  `Papers.arxiv_2511_02437.threeCycleSymmTrajectory`,
  `Papers.arxiv_2511_02437.isSolution_threeCycleSymmTrajectory`,
  `Papers.arxiv_2511_02437.threeCycleSymmTrajectory_max_eq`,
  `Papers.arxiv_2511_02437.diagonalThreeCycleModel`, and its inequality
  `diagonalThreeCycleModel_dependencyGraph_ne_threeCycleModel_dependencyGraph`

## Source correspondence

- `main.tex`:
  - Section 3.3.2 (`\label{example:3-cycle}`, `\eqref{eq:three_cycle}`, Figure 7
    `\label{fig:graphs_3cycle_example}`, lines 1152–1216): `threeCycleModel`,
    `threeCycleModel_transitionGraph_adj`, `threeCycleModel_dependencyGraph_adj`,
    `exists_threeCycleModel_isSolution_of_init`, `diagonalThreeCycleModel`,
    `diagonalThreeCycleModel_dependencyGraph_ne_threeCycleModel_dependencyGraph`.
  - Appendix C, Lemma 6 (`\label{lem:quadr_ineq}`, lines 1887–1900):
    `elementary_symmetric_two_le_sq_div_three`, `elementary_symmetric_two_le_sq_div_three'`.
  - Appendix C, Proposition 2 (`\label{prop:three_cycle_lim0}`, lines 1903–1940):
    `threeCycle_ode_pos`, `threeCycle_ode_tendsto_zero`, `threeCycleModel_tendsto_zero`,
    `threeCycleModel_isVanishing`, `threeCycleModel_tendsto_three_one`,
    `not_isDagMinus_threeCycleModel`.
  - Appendix C, Proposition 3 (`\label{prop:three_cycle_algebraic}`, lines 1942–1962):
    `threeCycle_ode_max_ge`, `threeCycleModel_max_ge`,
    `threeCycleModel_exists_algebraic_lower_bound`, `threeCycleModel_not_exists_exp_bound_max`,
    `threeCycleModel_exists_not_integrableOn`, `threeCycleModel_exists_not_hasExponentialDecay`,
    `threeCycleSymmTrajectory`, `isSolution_threeCycleSymmTrajectory`,
    `threeCycleSymmTrajectory_max_eq`.

## Formalization Notes

- In Section 3.3.2 (`main.tex` line 1154), the prose writes $\beta^1_{11}=\beta^4_{11}=\alpha_1$,
  $\beta^2_{22}=\beta^4_{22}=\alpha_2$, $\beta^3_{33}=\beta^4_{33}=\alpha_3$, whereas
  `\eqref{eq:three_cycle}`, Figure 7(b) ($1 \to 2 \to 3 \to 1$), and Propositions 2–3 in Appendix C
  use $\beta^1_{12}=\beta^4_{12}=\alpha_1$, $\beta^2_{23}=\beta^4_{23}=\alpha_2$,
  $\beta^3_{31}=\beta^4_{31}=\alpha_3$. `threeCycleModel` formalizes the cyclic rates, while
  `diagonalThreeCycleModel` and
  `diagonalThreeCycleModel_dependencyGraph_ne_threeCycleModel_dependencyGraph` formalize the
  literal diagonal-subscript specification and show its dependency graph has three self-loops.
-/

public section

namespace Papers.arxiv_2511_02437

open Digraph Filter Finset Function MeasureTheory Relation Topology

/-! ### Elementary symmetric quadratic inequality -/

/-- For all $x_1, x_2, x_3 \in \mathbb{R}$, $x_1 x_2 + x_1 x_3 + x_2 x_3 \le (x_1+x_2+x_3)^2/3$. -/
theorem elementary_symmetric_two_le_sq_div_three' (x₁ x₂ x₃ : ℝ) :
    x₁ * x₂ + x₁ * x₃ + x₂ * x₃ ≤ (x₁ + x₂ + x₃) ^ 2 / 3 := by
  nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (x₂ - x₃), sq_nonneg (x₃ - x₁)]

/-- For non-negative $x_1, x_2, x_3 \ge 0$, $x_1 x_2 + x_1 x_3 + x_2 x_3 \le (x_1+x_2+x_3)^2/3$. -/
theorem elementary_symmetric_two_le_sq_div_three {x₁ x₂ x₃ : ℝ}
    (h₁ : 0 ≤ x₁) (h₂ : 0 ≤ x₂) (h₃ : 0 ≤ x₃) :
    x₁ * x₂ + x₁ * x₃ + x₂ * x₃ ≤ (x₁ + x₂ + x₃) ^ 2 / 3 := by
  have hsum : 0 ≤ x₁ + x₂ + x₃ := add_nonneg (add_nonneg h₁ h₂) h₃
  nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (x₂ - x₃), sq_nonneg (x₃ - x₁), hsum]

/-! ### Four-state 3-cycle dispersion model, flow equations, and graph structure -/

/-- Off-diagonal transition rate tensor on `Fin 4` assigning `α₁` to `(3, 0, 1)`, `α₂` to
`(3, 1, 2)`, `α₃` to `(3, 2, 0)`, and `0` to all other triples. -/
def threeCycleOffDiagRate (α₁ α₂ α₃ : ℝ) (k i m : Fin 4) : ℝ :=
  if k = 3 ∧ i = 0 ∧ m = 1 then α₁ else if k = 3 ∧ i = 1 ∧ m = 2 then α₂
  else if k = 3 ∧ i = 2 ∧ m = 0 then α₃ else 0

lemma threeCycleOffDiagRate_def (α₁ α₂ α₃ : ℝ) (k i m : Fin 4) :
    threeCycleOffDiagRate α₁ α₂ α₃ k i m =
      if k = 3 ∧ i = 0 ∧ m = 1 then α₁ else if k = 3 ∧ i = 1 ∧ m = 2 then α₂
      else if k = 3 ∧ i = 2 ∧ m = 0 then α₃ else 0 := by rfl

/-- The four-state 3-cycle dispersion model on `Fin 4` with off-diagonal rates `rate 3 0 1 = α₁`,
`rate 3 1 2 = α₂`, and `rate 3 2 0 = α₃` ($\alpha_1, \alpha_2, \alpha_3 > 0$). -/
def threeCycleModel (α₁ α₂ α₃ : ℝ) (h₁ : 0 < α₁) (h₂ : 0 < α₂) (h₃ : 0 < α₃) :
    DispersionModel (Fin 4) :=
  DispersionModel.ofOffDiag (threeCycleOffDiagRate α₁ α₂ α₃) fun _ _ _ _ ↦ by
    rw [threeCycleOffDiagRate_def]; split_ifs <;> linarith

lemma threeCycleModel_def (α₁ α₂ α₃ : ℝ) (h₁ : 0 < α₁) (h₂ : 0 < α₂) (h₃ : 0 < α₃) :
    threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃ =
      DispersionModel.ofOffDiag (threeCycleOffDiagRate α₁ α₂ α₃) (fun _ _ _ _ ↦ by
        rw [threeCycleOffDiagRate_def]; split_ifs <;> linarith) := by rfl

section ThreeCycleRates
variable (α₁ α₂ α₃ : ℝ) (h₁ : 0 < α₁) (h₂ : 0 < α₂) (h₃ : 0 < α₃)

/-- Complete rate table of `threeCycleModel`: `rate k 0 1 = α₁` for `k ∈ {0, 3}`,
`rate k 1 2 = α₂` for `k ∈ {1, 3}`, `rate k 2 0 = α₃` for `k ∈ {2, 3}`, and `0` elsewhere. -/
@[simp, grind =] theorem threeCycleModel_rate (k i m : Fin 4) :
    (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).rate k i m =
      if (k = 0 ∨ k = 3) ∧ i = 0 ∧ m = 1 then α₁
      else if (k = 1 ∨ k = 3) ∧ i = 1 ∧ m = 2 then α₂
      else if (k = 2 ∨ k = 3) ∧ i = 2 ∧ m = 0 then α₃ else 0 := by
  fin_cases k <;> fin_cases i <;> fin_cases m <;>
    simp [threeCycleModel_def, threeCycleOffDiagRate_def]

/-- Outflow $O_0(y) = \alpha_1 y_0 y_1$ for state `0` in `threeCycleModel`. -/
theorem threeCycleModel_outflow_zero (y : Fin 4 → ℝ) :
    (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).outflow y 0 = α₁ * y 0 * y 1 := by
  have hu : (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).unitOutflowRate y 0 = α₁ * y 1 := by simp
  rw [DispersionModel.outflow_def, hu]; ring

/-- Outflow $O_1(y) = \alpha_2 y_1 y_2$ for state `1` in `threeCycleModel`. -/
theorem threeCycleModel_outflow_one (y : Fin 4 → ℝ) :
    (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).outflow y 1 = α₂ * y 1 * y 2 := by
  have hu : (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).unitOutflowRate y 1 = α₂ * y 2 := by simp
  rw [DispersionModel.outflow_def, hu]; ring

/-- Outflow $O_2(y) = \alpha_3 y_2 y_0$ for state `2` in `threeCycleModel`. -/
theorem threeCycleModel_outflow_two (y : Fin 4 → ℝ) :
    (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).outflow y 2 = α₃ * y 2 * y 0 := by
  have hu : (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).unitOutflowRate y 2 = α₃ * y 0 := by simp
  rw [DispersionModel.outflow_def, hu]; ring

/-- Outflow $O_3(y) = 0$ for state `3` in `threeCycleModel`. -/
theorem threeCycleModel_outflow_three (y : Fin 4 → ℝ) :
    (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).outflow y 3 = 0 := by
  have hu : (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).unitOutflowRate y 3 = 0 := by simp
  rw [DispersionModel.outflow_def, hu, mul_zero]

/-- Inflow $I_0(y) = 0$ for state `0` in `threeCycleModel`. -/
theorem threeCycleModel_inflow_zero (y : Fin 4 → ℝ) :
    (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).inflow y 0 = 0 := by
  rw [DispersionModel.inflow_apply]; refine sum_eq_zero fun n hn ↦ sum_eq_zero fun k _ ↦ ?_
  have hn0 := (mem_erase.mp hn).1
  fin_cases n <;> [exact (hn0 rfl).elim; skip; skip; skip] <;> simp [threeCycleModel_rate]

/-- Inflow $I_1(y) = 0$ for state `1` in `threeCycleModel`. -/
theorem threeCycleModel_inflow_one (y : Fin 4 → ℝ) :
    (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).inflow y 1 = 0 := by
  rw [DispersionModel.inflow_apply]; refine sum_eq_zero fun n hn ↦ sum_eq_zero fun k _ ↦ ?_
  have hn1 := (mem_erase.mp hn).1
  fin_cases n <;> [skip; exact (hn1 rfl).elim; skip; skip] <;> (fin_cases k <;> simp)

/-- Inflow $I_2(y) = 0$ for state `2` in `threeCycleModel`. -/
theorem threeCycleModel_inflow_two (y : Fin 4 → ℝ) :
    (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).inflow y 2 = 0 := by
  rw [DispersionModel.inflow_apply]; refine sum_eq_zero fun n hn ↦ sum_eq_zero fun k _ ↦ ?_
  have hn2 := (mem_erase.mp hn).1
  fin_cases n <;> [skip; skip; exact (hn2 rfl).elim; skip] <;> (fin_cases k <;> simp)

/-- Inflow $I_3(y) = \alpha_1 y_0 y_1 + \alpha_2 y_1 y_2 + \alpha_3 y_2 y_0$ for state `3`. -/
theorem threeCycleModel_inflow_three (y : Fin 4 → ℝ) :
    (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).inflow y 3 =
      α₁ * y 0 * y 1 + α₂ * y 1 * y 2 + α₃ * y 2 * y 0 := by
  have hbal := (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).sum_inflow_eq_sum_outflow y
  rw [Fin.sum_univ_four, Fin.sum_univ_four, threeCycleModel_inflow_zero,
    threeCycleModel_inflow_one, threeCycleModel_inflow_two, threeCycleModel_outflow_zero,
    threeCycleModel_outflow_one, threeCycleModel_outflow_two, threeCycleModel_outflow_three] at hbal
  linarith

/-- Net flow $\dot{y}_0 = -\alpha_1 y_0 y_1$ for state `0` in `threeCycleModel`. -/
@[grind =] theorem threeCycleModel_netFlow_zero (y : Fin 4 → ℝ) :
    (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).netFlow y 0 = -α₁ * y 0 * y 1 := by
  rw [DispersionModel.netFlow_apply, threeCycleModel_inflow_zero, threeCycleModel_outflow_zero]
  ring

/-- Net flow $\dot{y}_1 = -\alpha_2 y_1 y_2$ for state `1` in `threeCycleModel`. -/
@[grind =] theorem threeCycleModel_netFlow_one (y : Fin 4 → ℝ) :
    (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).netFlow y 1 = -α₂ * y 1 * y 2 := by
  rw [DispersionModel.netFlow_apply, threeCycleModel_inflow_one, threeCycleModel_outflow_one]; ring

/-- Net flow $\dot{y}_2 = -\alpha_3 y_2 y_0$ for state `2` in `threeCycleModel`. -/
@[grind =] theorem threeCycleModel_netFlow_two (y : Fin 4 → ℝ) :
    (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).netFlow y 2 = -α₃ * y 2 * y 0 := by
  rw [DispersionModel.netFlow_apply, threeCycleModel_inflow_two, threeCycleModel_outflow_two]; ring

/-- Net flow $\dot{y}_3 = \alpha_1 y_0 y_1 + \alpha_2 y_1 y_2 + \alpha_3 y_2 y_0$ for state `3`. -/
@[grind =] theorem threeCycleModel_netFlow_three (y : Fin 4 → ℝ) :
    (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).netFlow y 3 =
      α₁ * y 0 * y 1 + α₂ * y 1 * y 2 + α₃ * y 2 * y 0 := by
  rw [DispersionModel.netFlow_apply, threeCycleModel_inflow_three, threeCycleModel_outflow_three,
    sub_zero]

/-- The transition graph of `threeCycleModel` consists of the arcs `0 → 3`, `1 → 3`, and `2 → 3`. -/
@[grind =] theorem threeCycleModel_transitionGraph_adj (u v : Fin 4) :
    (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).transitionGraph.Adj u v ↔
      (u = 0 ∨ u = 1 ∨ u = 2) ∧ v = 3 := by
  fin_cases u <;> fin_cases v <;>
    simp [DispersionModel.transitionGraph_adj, Fin.exists_fin_succ, h₁, h₂, h₃]

/-- State `3` is a sink in the transition graph of `threeCycleModel`. -/
theorem isSink_transitionGraph_threeCycleModel_three :
    (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).transitionGraph.IsSink 3 := by
  rw [Digraph.isSink_iff]; intro w; rw [threeCycleModel_transitionGraph_adj]
  rintro ⟨h3, -⟩; rcases h3 with h3 | h3 | h3 <;> revert h3 <;> decide

/-- The transition graph of `threeCycleModel` is acyclic. -/
theorem isAcyclic_transitionGraph_threeCycleModel :
    (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).transitionGraph.IsAcyclic := by
  rw [Digraph.isAcyclic_iff]; intro v hv
  obtain ⟨u, hadj, hreach⟩ := TransGen.head'_iff.mp hv
  rw [threeCycleModel_transitionGraph_adj] at hadj; rcases hadj with ⟨hu, rfl⟩
  have hne : (3 : Fin 4) ≠ v := by rcases hu with rfl | rfl | rfl <;> decide
  rcases reflTransGen_iff_eq_or_transGen.mp hreach with h3v | h3v
  · exact hne h3v.symm
  · obtain ⟨w, hw, -⟩ := TransGen.head'_iff.mp h3v
    rw [threeCycleModel_transitionGraph_adj] at hw
    rcases hw.1 with h3 | h3 | h3 <;> revert h3 <;> decide

/-- The dependency graph of `threeCycleModel` consists of the directed 3-cycle `0 → 1 → 2 → 0`. -/
@[grind =] theorem threeCycleModel_dependencyGraph_adj (u v : Fin 4) :
    (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).dependencyGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by
  fin_cases u <;> fin_cases v <;> simp [DispersionModel.dependencyGraph_adj, h₁, h₂, h₃]

/-- The dependency graph of `threeCycleModel` is not acyclic because of `0 → 1 → 2 → 0`. -/
theorem not_isAcyclic_dependencyGraph_threeCycleModel :
    ¬ (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).dependencyGraph.IsAcyclic := by
  rw [Digraph.isAcyclic_iff]; intro hacyc
  have h01 : (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).dependencyGraph.Adj 0 1 := by simp [h₁]
  have h12 : (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).dependencyGraph.Adj 1 2 := by simp [h₂]
  have h20 : (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).dependencyGraph.Adj 2 0 := by simp [h₃]
  exact hacyc 0 (((TransGen.single h01).tail h12).tail h20)

/-- Global forward existence of solutions for `threeCycleModel` from any initial state in the
open 4-simplex. -/
theorem exists_threeCycleModel_isSolution_of_init {y₀ : Fin 4 → ℝ} (hpos : ∀ i : Fin 4, 0 < y₀ i)
    (hlt : ∀ i : Fin 4, y₀ i < 1) (hsum : ∑ i : Fin 4, y₀ i = 1) :
    ∃ y : ℝ → Fin 4 → ℝ, (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).IsSolution y ∧ y 0 = y₀ :=
  (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).exists_isSolution_of_init hpos hlt hsum

end ThreeCycleRates

/-! ### Unnormalized positive-orthant ODE dynamics, convergence to zero, and reciprocal bound -/

private lemma antitoneOn_Ici_of_hasDerivAt_nonpos {f f' : ℝ → ℝ}
    (hderiv : ∀ t ≥ 0, HasDerivAt f (f' t) t) (hnonpos : ∀ t ≥ 0, f' t ≤ 0) :
    AntitoneOn f (Set.Ici 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ hnonpos t (interior_subset ht))

private lemma monotoneOn_Ici_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hderiv : ∀ t ≥ 0, HasDerivAt f (f' t) t) (hnonneg : ∀ t ≥ 0, 0 ≤ f' t) :
    MonotoneOn f (Set.Ici 0) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ hnonneg t (interior_subset ht))

private lemma step_pos_at_endpoint {u v : ℝ → ℝ} {a t₀ : ℝ}
    (ha : 0 < a) (ht₀ : 0 ≤ t₀) (hu0 : 0 < u 0)
    (hu_deriv : ∀ τ ≥ 0, HasDerivAt u (-a * u τ * v τ) τ)
    (hv_cont : ContinuousOn v (Set.Icc 0 t₀)) (hu_pos_before : ∀ τ ∈ Set.Ico 0 t₀, 0 < u τ) :
    0 < u t₀ := by
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hv_cont
  let g : ℝ → ℝ := fun τ ↦ u τ * Real.exp (a * B * τ)
  let g' : ℝ → ℝ := fun τ ↦ a * (B - v τ) * u τ * Real.exp (a * B * τ)
  have hg_deriv : ∀ τ ≥ 0, HasDerivAt g (g' τ) τ := fun τ hτ ↦ by
    have hd2 : HasDerivAt (fun s ↦ Real.exp (a * B * s)) (Real.exp (a * B * τ) * (a * B)) τ := by
      simpa only [mul_one] using ((hasDerivAt_id' τ).const_mul (a * B)).exp
    convert (hu_deriv τ hτ).mul hd2 using 1; dsimp [g']; ring
  have hg_nonneg : ∀ τ ∈ Set.Ico 0 t₀, 0 ≤ g' τ := fun τ hτ ↦
    mul_nonneg (mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr (hB ⟨τ, ⟨hτ.1, hτ.2.le⟩, rfl⟩)))
      (hu_pos_before τ hτ).le) (Real.exp_pos _).le
  have hg_le : g 0 ≤ g t₀ :=
    image_le_of_deriv_right_le_deriv_boundary continuousOn_const
      (fun τ _ ↦ hasDerivWithinAt_const τ (Set.Ici τ) (g 0)) le_rfl
      (fun τ hτ ↦ (hg_deriv τ hτ.1).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hg_deriv τ hτ.1).hasDerivWithinAt) hg_nonneg ⟨ht₀, le_rfl⟩
  by_contra! hle
  exact not_lt_of_ge (hg_le.trans (mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos _).le))
    (by simpa [g] using hu0)

private lemma exp_mul_le_init_of_hasDerivAt {f g : ℝ → ℝ} {c m : ℝ} (hc : 0 < c)
    (hf_pos : ∀ t ≥ 0, 0 < f t) (hg_ge : ∀ t ≥ 0, m ≤ g t)
    (hf_deriv : ∀ t ≥ 0, HasDerivAt f (-c * f t * g t) t) {t : ℝ} (ht : 0 ≤ t) :
    f t * Real.exp (c * m * t) ≤ f 0 := by
  let F : ℝ → ℝ := fun s ↦ f s * Real.exp (c * m * s)
  let F' : ℝ → ℝ := fun s ↦ c * (m - g s) * f s * Real.exp (c * m * s)
  have hF_deriv : ∀ s ≥ 0, HasDerivAt F (F' s) s := fun s hs ↦ by
    have hd2 : HasDerivAt (fun τ ↦ Real.exp (c * m * τ)) (Real.exp (c * m * s) * (c * m)) s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (c * m)).exp
    convert (hf_deriv s hs).mul hd2 using 1; dsimp [F']; ring
  have hF_nonpos : ∀ s ≥ 0, F' s ≤ 0 := fun s hs ↦
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr (hg_ge s hs))) (hf_pos s hs).le)
      (Real.exp_pos _).le
  simpa [F] using antitoneOn_Ici_of_hasDerivAt_nonpos hF_deriv hF_nonpos
    (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht

private lemma cyclic_three_tendsto_zero {u v w : ℝ → ℝ} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu_pos : ∀ t ≥ 0, 0 < u t) (hv_pos : ∀ t ≥ 0, 0 < v t) (hw_pos : ∀ t ≥ 0, 0 < w t)
    (hu_deriv : ∀ t ≥ 0, HasDerivAt u (-a * u t * v t) t)
    (hv_deriv : ∀ t ≥ 0, HasDerivAt v (-b * v t * w t) t)
    (hw_deriv : ∀ t ≥ 0, HasDerivAt w (-c * w t * u t) t) :
    Tendsto u atTop (𝓝 0) := by
  have hu_anti : AntitoneOn u (Set.Ici 0) :=
    antitoneOn_Ici_of_hasDerivAt_nonpos hu_deriv fun t ht ↦ by
      linarith [mul_nonneg (mul_nonneg ha.le (hu_pos t ht).le) (hv_pos t ht).le]
  obtain ⟨L, hL_nonneg, hL_tendsto⟩ :=
    exists_tendsto_of_antitoneOn_Ici hu_anti fun t ht ↦ (hu_pos t ht).le
  have hL_le : ∀ t ≥ 0, L ≤ u t := fun t ht ↦
    le_of_tendsto hL_tendsto ((eventually_ge_atTop t).mono fun s hs ↦ hu_anti ht (ht.trans hs) hs)
  suffices hL_zero : L = 0 by rwa [hL_zero] at hL_tendsto
  by_contra hL_ne
  have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL_ne)
  have hw_bound : ∀ t ≥ 0, w t ≤ w 0 * Real.exp (-(c * L * t)) := fun t ht ↦ by
    have hmul := exp_mul_le_init_of_hasDerivAt hc hw_pos hL_le hw_deriv ht
    calc
      w t = (w t * Real.exp (c * L * t)) * Real.exp (-(c * L * t)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ w 0 * Real.exp (-(c * L * t)) := mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
  let K : ℝ := b * w 0 / (c * L)
  let φ : ℝ → ℝ := fun t ↦ K * (1 - Real.exp (-(c * L * t)))
  let H : ℝ → ℝ := fun t ↦ v t * Real.exp (φ t)
  let H' : ℝ → ℝ := fun t ↦ b * v t * (w 0 * Real.exp (-(c * L * t)) - w t) * Real.exp (φ t)
  have hH_deriv : ∀ t ≥ 0, HasDerivAt H (H' t) t := fun t ht ↦ by
    have hφ_deriv : HasDerivAt φ (b * w 0 * Real.exp (-(c * L * t))) t := by
      have hexp : HasDerivAt (fun s ↦ Real.exp (-(c * L * s)))
          (Real.exp (-(c * L * t)) * (-(c * L))) t :=
        (((hasDerivAt_id' t).const_mul (c * L)).fun_neg.congr_deriv (by simp)).exp
      convert (((hasDerivAt_const t (1 : ℝ)).fun_sub hexp).const_mul K) using 1
      dsimp [K]; have hcL : c * L ≠ 0 := (mul_pos hc hL_pos).ne'; field_simp [hcL]; ring
    convert (hv_deriv t ht).mul hφ_deriv.exp using 1; dsimp [H']; ring
  have hH_nonneg : ∀ t ≥ 0, 0 ≤ H' t := fun t ht ↦
    mul_nonneg (mul_nonneg (mul_nonneg hb.le (hv_pos t ht).le) (sub_nonneg.mpr (hw_bound t ht)))
      (Real.exp_pos _).le
  let m_v : ℝ := v 0 * Real.exp (-K)
  have hv_ge : ∀ t ≥ 0, m_v ≤ v t := fun t ht ↦ by
    have h0t : H 0 ≤ H t :=
      monotoneOn_Ici_of_hasDerivAt_nonneg hH_deriv hH_nonneg (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
    have hH0 : H 0 = v 0 := by simp [H, φ]
    have hK_pos : 0 < K := div_pos (mul_pos hb (hw_pos 0 le_rfl)) (mul_pos hc hL_pos)
    have hφ_le : φ t ≤ K := by dsimp [φ]; nlinarith [Real.exp_pos (-(c * L * t))]
    have hv0_le : v 0 ≤ v t * Real.exp K :=
      (hH0 ▸ h0t).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hφ_le) (hv_pos t ht).le)
    calc
      m_v = v 0 * Real.exp (-K) := rfl
      _ ≤ (v t * Real.exp K) * Real.exp (-K) :=
        mul_le_mul_of_nonneg_right hv0_le (Real.exp_pos _).le
      _ = v t := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  let r : ℝ := a * m_v
  have hr_pos : 0 < r := mul_pos ha (mul_pos (hv_pos 0 le_rfl) (Real.exp_pos _))
  let T : ℝ := (u 0 + 1) / (L * r)
  have hT_pos : 0 < T := div_pos (add_pos (hu_pos 0 le_rfl) zero_lt_one) (mul_pos hL_pos hr_pos)
  have hu_T := exp_mul_le_init_of_hasDerivAt ha hu_pos hv_ge hu_deriv hT_pos.le
  have hL_T := mul_le_mul_of_nonneg_right (hL_le T hT_pos.le) (Real.exp_pos (r * T)).le
  have hexp_T := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (r * T)) hL_pos.le
  have hLrT : L * (r * T + 1) = u 0 + 1 + L := by
    dsimp [T]; have hLr_ne : L * r ≠ 0 := (mul_pos hL_pos hr_pos).ne'; field_simp [hLr_ne]
  linarith

section UnnormalizedODE
variable {α₁ α₂ α₃ : ℝ} {y₁ y₂ y₃ : ℝ → ℝ}

/-- Positivity invariance of the unnormalized cyclic three-species ODE system: if $\alpha_i > 0$
and $y_i(0) > 0$ for $i \in \{1, 2, 3\}$, and $\dot{y}_1 = -\alpha_1 y_1 y_2$,
$\dot{y}_2 = -\alpha_2 y_2 y_3$, $\dot{y}_3 = -\alpha_3 y_3 y_1$ hold on $[0, \infty)$, then
$y_1(t) > 0$, $y_2(t) > 0$, and $y_3(t) > 0$ for every $t \ge 0$. -/
theorem threeCycle_ode_pos (h₁ : 0 < α₁) (h₂ : 0 < α₂) (h₃ : 0 < α₃)
    (hy₁₀ : 0 < y₁ 0) (hy₂₀ : 0 < y₂ 0) (hy₃₀ : 0 < y₃ 0)
    (hd₁ : ∀ t ≥ 0, HasDerivAt y₁ (-α₁ * y₁ t * y₂ t) t)
    (hd₂ : ∀ t ≥ 0, HasDerivAt y₂ (-α₂ * y₂ t * y₃ t) t)
    (hd₃ : ∀ t ≥ 0, HasDerivAt y₃ (-α₃ * y₃ t * y₁ t) t) {t : ℝ} (ht : 0 ≤ t) :
    0 < y₁ t ∧ 0 < y₂ t ∧ 0 < y₃ t := by
  by_contra hnot
  let S : Set ℝ := {s ∈ Set.Icc 0 t | y₁ s ≤ 0 ∨ y₂ s ≤ 0 ∨ y₃ s ≤ 0}
  have hS_nonempty : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, by
    by_contra! hall; exact hnot ⟨hall.1, hall.2.1, hall.2.2⟩⟩
  have hc₁ : ContinuousOn y₁ (Set.Icc 0 t) :=
    fun s hs ↦ (hd₁ s hs.1).continuousAt.continuousWithinAt
  have hc₂ : ContinuousOn y₂ (Set.Icc 0 t) :=
    fun s hs ↦ (hd₂ s hs.1).continuousAt.continuousWithinAt
  have hc₃ : ContinuousOn y₃ (Set.Icc 0 t) :=
    fun s hs ↦ (hd₃ s hs.1).continuousAt.continuousWithinAt
  have hS_closed : IsClosed S := by
    have hS_eq : S = {s ∈ Set.Icc 0 t | y₁ s ≤ 0} ∪
        ({s ∈ Set.Icc 0 t | y₂ s ≤ 0} ∪ {s ∈ Set.Icc 0 t | y₃ s ≤ 0}) := by
      ext s; simp [S, and_or_left]
    rw [hS_eq]
    exact (hc₁.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).union
      ((hc₂.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).union
        (hc₃.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic))
  have hS_compact : IsCompact S :=
    IsCompact.of_isClosed_subset isCompact_Icc hS_closed fun _ hs ↦ hs.1
  obtain ⟨⟨ht₀_nonneg, ht₀_le⟩, hle_t₀⟩ := hS_compact.sInf_mem hS_nonempty
  have hbefore : ∀ τ ∈ Set.Ico 0 (sInf S), 0 < y₁ τ ∧ 0 < y₂ τ ∧ 0 < y₃ τ := fun τ hτ ↦ by
    by_contra hnot_τ
    have hmem : τ ∈ S := ⟨⟨hτ.1, hτ.2.le.trans ht₀_le⟩, by
      by_contra! hall; exact hnot_τ ⟨hall.1, hall.2.1, hall.2.2⟩⟩
    exact not_lt_of_ge (csInf_le hS_compact.bddBelow hmem) hτ.2
  have hsub : Set.Icc 0 (sInf S) ⊆ Set.Icc 0 t := Set.Icc_subset_Icc_right ht₀_le
  have hy₁_pos := step_pos_at_endpoint h₁ ht₀_nonneg hy₁₀ hd₁ (hc₂.mono hsub)
    fun τ hτ ↦ (hbefore τ hτ).1
  have hy₂_pos := step_pos_at_endpoint h₂ ht₀_nonneg hy₂₀ hd₂ (hc₃.mono hsub)
    fun τ hτ ↦ (hbefore τ hτ).2.1
  have hy₃_pos := step_pos_at_endpoint h₃ ht₀_nonneg hy₃₀ hd₃ (hc₁.mono hsub)
    fun τ hτ ↦ (hbefore τ hτ).2.2
  rcases hle_t₀ with h1 | h2 | h3 <;> linarith

/-- For positive rates $\alpha_1, \alpha_2, \alpha_3 > 0$ and functions $y_1, y_2, y_3$ with
$y_i(0) > 0$ satisfying $\dot{y}_1 = -\alpha_1 y_1 y_2$, $\dot{y}_2 = -\alpha_2 y_2 y_3$, and
$\dot{y}_3 = -\alpha_3 y_3 y_1$ on $[0, \infty)$, all three converge to $0$ as $t \to \infty$. -/
theorem threeCycle_ode_tendsto_zero (h₁ : 0 < α₁) (h₂ : 0 < α₂) (h₃ : 0 < α₃)
    (hy₁₀ : 0 < y₁ 0) (hy₂₀ : 0 < y₂ 0) (hy₃₀ : 0 < y₃ 0)
    (hd₁ : ∀ t ≥ 0, HasDerivAt y₁ (-α₁ * y₁ t * y₂ t) t)
    (hd₂ : ∀ t ≥ 0, HasDerivAt y₂ (-α₂ * y₂ t * y₃ t) t)
    (hd₃ : ∀ t ≥ 0, HasDerivAt y₃ (-α₃ * y₃ t * y₁ t) t) :
    Tendsto y₁ atTop (𝓝 0) ∧ Tendsto y₂ atTop (𝓝 0) ∧ Tendsto y₃ atTop (𝓝 0) := by
  have hp : ∀ t ≥ 0, 0 < y₁ t ∧ 0 < y₂ t ∧ 0 < y₃ t :=
    fun _ ht ↦ threeCycle_ode_pos h₁ h₂ h₃ hy₁₀ hy₂₀ hy₃₀ hd₁ hd₂ hd₃ ht
  exact ⟨cyclic_three_tendsto_zero h₁ h₂ h₃ (fun t ht ↦ (hp t ht).1) (fun t ht ↦ (hp t ht).2.1)
      (fun t ht ↦ (hp t ht).2.2) hd₁ hd₂ hd₃,
    cyclic_three_tendsto_zero h₂ h₃ h₁ (fun t ht ↦ (hp t ht).2.1) (fun t ht ↦ (hp t ht).2.2)
      (fun t ht ↦ (hp t ht).1) hd₂ hd₃ hd₁,
    cyclic_three_tendsto_zero h₃ h₁ h₂ (fun t ht ↦ (hp t ht).2.2) (fun t ht ↦ (hp t ht).1)
      (fun t ht ↦ (hp t ht).2.1) hd₃ hd₁ hd₂⟩

/-- Explicit reciprocal lower bound for any positive-orthant solution of the unnormalized cyclic
three-species ODE system: for $\alpha_1, \alpha_2, \alpha_3 > 0$, $y_1(0), y_2(0), y_3(0) > 0$,
and $t \ge 0$, $\frac{1}{\alpha_{\max} t + 3 / S_0} \le \max(y_1(t), \max(y_2(t), y_3(t)))$. -/
theorem threeCycle_ode_max_ge (h₁ : 0 < α₁) (h₂ : 0 < α₂) (h₃ : 0 < α₃)
    (hy₁₀ : 0 < y₁ 0) (hy₂₀ : 0 < y₂ 0) (hy₃₀ : 0 < y₃ 0)
    (hd₁ : ∀ t ≥ 0, HasDerivAt y₁ (-α₁ * y₁ t * y₂ t) t)
    (hd₂ : ∀ t ≥ 0, HasDerivAt y₂ (-α₂ * y₂ t * y₃ t) t)
    (hd₃ : ∀ t ≥ 0, HasDerivAt y₃ (-α₃ * y₃ t * y₁ t) t) {t : ℝ} (ht : 0 ≤ t) :
    1 / (max α₁ (max α₂ α₃) * t + 3 / (y₁ 0 + y₂ 0 + y₃ 0)) ≤
      max (y₁ t) (max (y₂ t) (y₃ t)) := by
  have hp : ∀ s ≥ 0, 0 < y₁ s ∧ 0 < y₂ s ∧ 0 < y₃ s :=
    fun _ hs ↦ threeCycle_ode_pos h₁ h₂ h₃ hy₁₀ hy₂₀ hy₃₀ hd₁ hd₂ hd₃ hs
  let α_max : ℝ := max α₁ (max α₂ α₃)
  have hα_max_pos : 0 < α_max := lt_max_of_lt_left h₁
  let S : ℝ → ℝ := fun s ↦ y₁ s + y₂ s + y₃ s
  let S' : ℝ → ℝ := fun s ↦ -α₁ * y₁ s * y₂ s - α₂ * y₂ s * y₃ s - α₃ * y₃ s * y₁ s
  have hS_pos : ∀ s ≥ 0, 0 < S s := fun s hs ↦
    add_pos (add_pos (hp s hs).1 (hp s hs).2.1) (hp s hs).2.2
  have hS_deriv : ∀ s ≥ 0, HasDerivAt S (S' s) s := fun s hs ↦ by
    convert ((hd₁ s hs).add (hd₂ s hs)).add (hd₃ s hs) using 1; dsimp [S']; ring
  have hS'_ge : ∀ s ≥ 0, -(α_max / 3 * (S s) ^ 2) ≤ S' s := fun s hs ↦ by
    have hy0 : 0 ≤ y₁ s := (hp s hs).1.le
    have hy1 : 0 ≤ y₂ s := (hp s hs).2.1.le
    have hy2 : 0 ≤ y₃ s := (hp s hs).2.2.le
    have h12 := mul_le_mul_of_nonneg_right (le_max_left α₁ (max α₂ α₃)) (mul_nonneg hy0 hy1)
    have h23 := mul_le_mul_of_nonneg_right ((le_max_left α₂ α₃).trans (le_max_right α₁ _))
      (mul_nonneg hy1 hy2)
    have h31 := mul_le_mul_of_nonneg_right ((le_max_right α₂ α₃).trans (le_max_right α₁ _))
      (mul_nonneg hy2 hy0)
    have hmul_quad := mul_le_mul_of_nonneg_left
      (elementary_symmetric_two_le_sq_div_three hy0 hy1 hy2) hα_max_pos.le
    dsimp [S', S, α_max] at h12 h23 h31 hmul_quad ⊢; linarith
  let q : ℝ → ℝ := fun s ↦ (S s)⁻¹ - α_max / 3 * s
  let q' : ℝ → ℝ := fun s ↦ -S' s / (S s) ^ 2 - α_max / 3
  have hq_deriv : ∀ s ≥ 0, HasDerivAt q (q' s) s := fun s hs ↦ by
    have hlin : HasDerivAt (fun τ ↦ α_max / 3 * τ) (α_max / 3) s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul (α_max / 3)
    exact ((hS_deriv s hs).inv (hS_pos s hs).ne').fun_sub hlin
  have hq_nonpos : ∀ s ≥ 0, q' s ≤ 0 := fun s hs ↦ by
    dsimp [q']
    have hdiv : -(α_max / 3) ≤ S' s / (S s) ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos (hS_pos s hs))).mpr (by linarith [hS'_ge s hs])
    rw [neg_div]; linarith
  have hq_le :=
    antitoneOn_Ici_of_hasDerivAt_nonpos hq_deriv hq_nonpos (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  have hSt_inv : (S t)⁻¹ ≤ (α_max * t + 3 / S 0) / 3 := by
    dsimp [q] at hq_le; rw [div_eq_mul_inv (3 : ℝ) (S 0)]; linarith
  have hden_pos : 0 < α_max * t + 3 / S 0 :=
    add_pos_of_nonneg_of_pos (mul_nonneg hα_max_pos.le ht) (div_pos (by norm_num) (hS_pos 0 le_rfl))
  have hSt_pos : 0 < S t := hS_pos t ht
  have hbound : 1 / (α_max * t + 3 / S 0) ≤ S t / 3 := by
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 3)]
    have hmul := mul_le_mul_of_nonneg_right hSt_inv hSt_pos.le
    rw [inv_mul_cancel₀ hSt_pos.ne'] at hmul; linarith
  have hmax : S t / 3 ≤ max (y₁ t) (max (y₂ t) (y₃ t)) := by
    have hm1 : y₂ t ≤ max (y₁ t) (max (y₂ t) (y₃ t)) := (le_max_left _ _).trans (le_max_right _ _)
    have hm2 : y₃ t ≤ max (y₁ t) (max (y₂ t) (y₃ t)) := (le_max_right _ _).trans (le_max_right _ _)
    dsimp [S]; linarith [le_max_left (y₁ t) (max (y₂ t) (y₃ t))]
  exact hbound.trans hmax

/-- Existential reciprocal lower bound for any positive-orthant solution of the unnormalized cyclic
three-species ODE system: $\exists c > 0, \exists k > 0, \forall t \ge 0, 1/(ct+k) \le \max_i y_i$.
-/
theorem threeCycle_ode_exists_algebraic_lower_bound (h₁ : 0 < α₁) (h₂ : 0 < α₂) (h₃ : 0 < α₃)
    (hy₁₀ : 0 < y₁ 0) (hy₂₀ : 0 < y₂ 0) (hy₃₀ : 0 < y₃ 0)
    (hd₁ : ∀ t ≥ 0, HasDerivAt y₁ (-α₁ * y₁ t * y₂ t) t)
    (hd₂ : ∀ t ≥ 0, HasDerivAt y₂ (-α₂ * y₂ t * y₃ t) t)
    (hd₃ : ∀ t ≥ 0, HasDerivAt y₃ (-α₃ * y₃ t * y₁ t) t) :
    ∃ c > 0, ∃ k > 0, ∀ t ≥ 0, 1 / (c * t + k) ≤ max (y₁ t) (max (y₂ t) (y₃ t)) :=
  ⟨max α₁ (max α₂ α₃), lt_max_of_lt_left h₁, 3 / (y₁ 0 + y₂ 0 + y₃ 0),
    div_pos (by norm_num) (add_pos (add_pos hy₁₀ hy₂₀) hy₃₀),
    fun _ ht ↦ threeCycle_ode_max_ge h₁ h₂ h₃ hy₁₀ hy₂₀ hy₃₀ hd₁ hd₂ hd₃ ht⟩

end UnnormalizedODE

/-! ### Dispersion-model solutions: asymptotics, non-integrability, and non-exponential decay -/

section ThreeCycleSolutions
variable {α₁ α₂ α₃ : ℝ} {h₁ : 0 < α₁} {h₂ : 0 < α₂} {h₃ : 0 < α₃} {y : ℝ → Fin 4 → ℝ}

/-- Along any solution `y` of `threeCycleModel`, states `0`, `1`, and `2` converge to $0$. -/
theorem threeCycleModel_tendsto_zero (hy : (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).IsSolution y) :
    Tendsto (fun t ↦ y t 0) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ y t 1) atTop (𝓝 0) ∧ Tendsto (fun t ↦ y t 2) atTop (𝓝 0) := by
  refine threeCycle_ode_tendsto_zero h₁ h₂ h₃ (hy.init_pos 0) (hy.init_pos 1) (hy.init_pos 2)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · simpa only [threeCycleModel_netFlow_zero] using hy.hasDerivAt_apply t ht 0
  · simpa only [threeCycleModel_netFlow_one] using hy.hasDerivAt_apply t ht 1
  · simpa only [threeCycleModel_netFlow_two] using hy.hasDerivAt_apply t ht 2

/-- Along any solution `y` of `threeCycleModel`, states `0`, `1`, and `2` are vanishing states. -/
theorem threeCycleModel_isVanishing (hy : (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).IsSolution y) :
    IsVanishing y 0 ∧ IsVanishing y 1 ∧ IsVanishing y 2 := by
  obtain ⟨h0, h1, h2⟩ := threeCycleModel_tendsto_zero hy
  exact ⟨isVanishing_iff.mpr h0, isVanishing_iff.mpr h1, isVanishing_iff.mpr h2⟩

/-- Along any solution `y` of `threeCycleModel`, state `3` is persistent and converges to $1$. -/
theorem threeCycleModel_tendsto_three_one (hy : (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).IsSolution y) :
    IsPersistent y 3 ∧ Tendsto (fun t ↦ y t 3) atTop (𝓝 1) := by
  obtain ⟨ht0, ht1, ht2⟩ := threeCycleModel_tendsto_zero hy
  have hsub : Tendsto (fun t ↦ 1 - (y t 0 + y t 1 + y t 2)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ((ht0.add ht1).add ht2)
  have ht3 : Tendsto (fun t ↦ y t 3) atTop (𝓝 1) := hsub.congr' <| by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hsum := hy.sum_eq_one ht; rw [Fin.sum_univ_four] at hsum; linarith
  have hlim3 : asymptoticLimit y 3 = 1 := by rw [asymptoticLimit_def]; exact ht3.limUnder_eq
  exact ⟨isPersistent_iff.mpr ⟨by linarith, hlim3 ▸ ht3⟩, ht3⟩

/-- Explicit reciprocal lower bound along any solution `y` of `threeCycleModel` for $t \ge 0$. -/
theorem threeCycleModel_max_ge (hy : (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).IsSolution y)
    {t : ℝ} (ht : 0 ≤ t) :
    1 / (max α₁ (max α₂ α₃) * t + 3 / (y 0 0 + y 0 1 + y 0 2)) ≤
      max (y t 0) (max (y t 1) (y t 2)) := by
  refine threeCycle_ode_max_ge (y₁ := fun s ↦ y s 0) (y₂ := fun s ↦ y s 1) (y₃ := fun s ↦ y s 2)
    h₁ h₂ h₃ (hy.init_pos 0) (hy.init_pos 1) (hy.init_pos 2)
    (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs ↦ ?_) ht
  · simpa only [threeCycleModel_netFlow_zero] using hy.hasDerivAt_apply s hs 0
  · simpa only [threeCycleModel_netFlow_one] using hy.hasDerivAt_apply s hs 1
  · simpa only [threeCycleModel_netFlow_two] using hy.hasDerivAt_apply s hs 2

/-- Along any solution `y` of `threeCycleModel`, there exist $c > 0$ and $k > 0$ such that
$1 / (c t + k) \le \max(y_0(t), \max(y_1(t), y_2(t)))$ for all $t \ge 0$. -/
theorem threeCycleModel_exists_algebraic_lower_bound
    (hy : (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).IsSolution y) :
    ∃ c > 0, ∃ k > 0, ∀ t ≥ 0, 1 / (c * t + k) ≤ max (y t 0) (max (y t 1) (y t 2)) :=
  ⟨max α₁ (max α₂ α₃), lt_max_of_lt_left h₁, 3 / (y 0 0 + y 0 1 + y 0 2),
    div_pos (by norm_num) (add_pos (add_pos (hy.init_pos 0) (hy.init_pos 1)) (hy.init_pos 2)),
    fun _ ht ↦ threeCycleModel_max_ge hy ht⟩

/-- Along any solution `y` of `threeCycleModel`, `max (y t 0) (max (y t 1) (y t 2))` cannot decay
exponentially on $[0, \infty)$. -/
theorem threeCycleModel_not_exists_exp_bound_max
    (hy : (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).IsSolution y) :
    ¬ ∃ C > 0, ∃ r > 0, ∀ t ≥ 0, max (y t 0) (max (y t 1) (y t 2)) ≤ C * Real.exp (-r * t) := by
  rintro ⟨C, hC, r, hr, hexp⟩
  obtain ⟨c, hc, k, hk, halg⟩ := threeCycleModel_exists_algebraic_lower_bound hy
  let t : ℝ := 4 * (C * c + C * k + 1) / r ^ 2 + 1
  have ht1 : 1 ≤ t := by
    dsimp [t]; linarith [div_pos (by positivity : 0 < 4 * (C * c + C * k + 1)) (sq_pos_of_pos hr)]
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  have h1 : 1 ≤ C * Real.exp (-r * t) * (c * t + k) :=
    (div_le_iff₀ (by positivity)).mp ((halg t ht0).trans (hexp t ht0))
  have hsum : Real.exp (r * t) * Real.exp (-r * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hmul : Real.exp (r * t) ≤ C * (c * t + k) := by
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (r * t)).le
    rw [mul_one, show Real.exp (r * t) * (C * Real.exp (-r * t) * (c * t + k)) = C * (c * t + k) by
      linear_combination C * (c * t + k) * hsum] at h3
    exact h3
  have hsq : (1 + r * t / 2) ^ 2 ≤ Real.exp (r * t) := by
    have hh : 1 + r * t / 2 ≤ Real.exp (r * t / 2) := by linarith [Real.add_one_le_exp (r * t / 2)]
    simpa only [sq, ← Real.exp_add, add_halves] using mul_self_le_mul_self (by positivity) hh
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hcoef : 4 * (C * c + C * k + 1) ≤ r ^ 2 * t := by
    have hm := mul_le_mul_of_nonneg_left (show 4 * (C * c + C * k + 1) / r ^ 2 ≤ t by
      dsimp [t]; linarith) hr2.le
    rwa [mul_div_cancel₀ _ hr2.ne'] at hm
  have hmul_t := mul_le_mul_of_nonneg_right hcoef ht0
  have hCk : C * k ≤ C * k * t := le_mul_of_one_le_right (by positivity) ht1
  have hrt : 0 ≤ r * t := by positivity
  linarith [show (1 + r * t / 2) ^ 2 = 1 + r * t + r ^ 2 * t * t / 4 by ring]

/-- Along any solution `y` of `threeCycleModel`, none of the three vanishing states `0`, `1`, `2`
is integrable on $[0, \infty)$. -/
theorem threeCycleModel_not_integrableOn_castSucc
    (hy : (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).IsSolution y) (i : Fin 3) :
    ¬ IntegrableOn (fun t ↦ y t i.castSucc) (Set.Ici 0) := by
  obtain ⟨hv0, hv1, hv2⟩ := threeCycleModel_isVanishing hy
  fin_cases i
  · obtain ⟨k, hadj, hk⟩ := hy.exists_dependencyGraph_adj_not_integrableOn_of_isVanishing hv2
    rw [threeCycleModel_dependencyGraph_adj] at hadj
    rcases hadj with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ <;>
      [exact absurd h (by decide); exact absurd h (by decide); exact hk]
  · obtain ⟨k, hadj, hk⟩ := hy.exists_dependencyGraph_adj_not_integrableOn_of_isVanishing hv0
    rw [threeCycleModel_dependencyGraph_adj] at hadj
    rcases hadj with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
      [exact hk; exact absurd h (by decide); exact absurd h (by decide)]
  · obtain ⟨k, hadj, hk⟩ := hy.exists_dependencyGraph_adj_not_integrableOn_of_isVanishing hv1
    rw [threeCycleModel_dependencyGraph_adj] at hadj
    rcases hadj with ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ <;>
      [exact absurd h (by decide); exact hk; exact absurd h (by decide)]

/-- Along any solution `y` of `threeCycleModel`, at least one state among `{0, 1, 2}` is not
integrable on $[0, \infty)$. -/
theorem threeCycleModel_exists_not_integrableOn
    (hy : (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).IsSolution y) :
    ∃ i : Fin 3, ¬ IntegrableOn (fun t ↦ y t i.castSucc) (Set.Ici 0) :=
  ⟨0, threeCycleModel_not_integrableOn_castSucc hy 0⟩

/-- No solution `y` of `threeCycleModel` satisfies `DispersionModel.IsDagMinus`. -/
theorem not_isDagMinus_threeCycleModel (hy : (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).IsSolution y) :
    ¬ (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).IsDagMinus y :=
  fun hdagm ↦ threeCycleModel_not_integrableOn_castSucc hy 0 <|
    hy.integrableOn_of_isVanishing (isAcyclic_transitionGraph_threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃)
      hdagm (threeCycleModel_isVanishing hy).1

/-- Along any solution `y` of `threeCycleModel`, none of `{0, 1, 2}` decays exponentially. -/
theorem threeCycleModel_not_hasExponentialDecay_castSucc
    (hy : (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).IsSolution y) (i : Fin 3) :
    ¬ HasExponentialDecay y i.castSucc :=
  fun hexp ↦ threeCycleModel_not_integrableOn_castSucc hy i
    (hy.integrableOn_of_hasExponentialDecay hexp)

/-- Along any solution `y` of `threeCycleModel`, at least one state among `{0, 1, 2}` does not
decay exponentially. -/
theorem threeCycleModel_exists_not_hasExponentialDecay
    (hy : (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).IsSolution y) :
    ∃ i : Fin 3, ¬ HasExponentialDecay y i.castSucc :=
  ⟨0, threeCycleModel_not_hasExponentialDecay_castSucc hy 0⟩

end ThreeCycleSolutions

/-! ### Symmetric closed-form trajectory and sharpness of the reciprocal lower bound -/

/-- Symmetric closed-form trajectory on `Fin 4`: $y(t)_0 = y(t)_1 = y(t)_2 = c_0/(1+\alpha c_0 t)$
and $y(t)_3 = 1 - 3 c_0 / (1 + \alpha c_0 t)$. -/
noncomputable def threeCycleSymmTrajectory (α c₀ t : ℝ) : Fin 4 → ℝ
  | 0 => c₀ / (1 + α * c₀ * t)
  | 1 => c₀ / (1 + α * c₀ * t)
  | 2 => c₀ / (1 + α * c₀ * t)
  | 3 => 1 - 3 * c₀ / (1 + α * c₀ * t)

lemma threeCycleSymmTrajectory_def (α c₀ t : ℝ) :
    threeCycleSymmTrajectory α c₀ t =
      fun | 0 => c₀ / (1 + α * c₀ * t) | 1 => c₀ / (1 + α * c₀ * t)
          | 2 => c₀ / (1 + α * c₀ * t) | 3 => 1 - 3 * c₀ / (1 + α * c₀ * t) := by rfl

@[simp, grind =] theorem threeCycleSymmTrajectory_zero (α c₀ t : ℝ) :
    threeCycleSymmTrajectory α c₀ t 0 = c₀ / (1 + α * c₀ * t) := by rfl

@[simp, grind =] theorem threeCycleSymmTrajectory_one (α c₀ t : ℝ) :
    threeCycleSymmTrajectory α c₀ t 1 = c₀ / (1 + α * c₀ * t) := by rfl

@[simp, grind =] theorem threeCycleSymmTrajectory_two (α c₀ t : ℝ) :
    threeCycleSymmTrajectory α c₀ t 2 = c₀ / (1 + α * c₀ * t) := by rfl

@[simp, grind =] theorem threeCycleSymmTrajectory_three (α c₀ t : ℝ) :
    threeCycleSymmTrajectory α c₀ t 3 = 1 - 3 * c₀ / (1 + α * c₀ * t) := by rfl

private lemma hasDerivAt_symm_inv {α c₀ t : ℝ} (hα : 0 < α) (hc₀ : 0 < c₀) (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ c₀ / (1 + α * c₀ * s)) (-(α * (c₀ / (1 + α * c₀ * t)) ^ 2)) t := by
  have hden_pos : 0 < 1 + α * c₀ * t := by positivity
  have hden_deriv : HasDerivAt (fun s ↦ 1 + α * c₀ * s) (α * c₀) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (α * c₀)).const_add 1
  convert (hasDerivAt_const t c₀).fun_div hden_deriv hden_pos.ne' using 1
  field_simp [hden_pos.ne']; ring

/-- For $\alpha > 0$ and $c_0 \in (0, 1/3)$, `threeCycleSymmTrajectory α c₀` is a solution of
`threeCycleModel α α α hα hα hα`. -/
theorem isSolution_threeCycleSymmTrajectory {α c₀ : ℝ} (hα : 0 < α)
    (hc₀ : c₀ ∈ Set.Ioo 0 (1 / 3)) :
    (threeCycleModel α α α hα hα hα).IsSolution (threeCycleSymmTrajectory α c₀) where
  init_pos i := by rcases hc₀ with ⟨hc1, hc2⟩; fin_cases i <;> simp <;> linarith
  init_lt_one i := by rcases hc₀ with ⟨hc1, hc2⟩; fin_cases i <;> simp <;> linarith
  sum_init := by rw [Fin.sum_univ_four]; simp; ring
  hasDerivAt_apply t ht i := by
    have hd := hasDerivAt_symm_inv hα hc₀.1 ht
    fin_cases i
    · simpa only [Fin.zero_eta, threeCycleSymmTrajectory_zero, threeCycleModel_netFlow_zero,
        threeCycleSymmTrajectory_one] using hd.congr_deriv (by ring)
    · simpa only [Fin.mk_one, threeCycleSymmTrajectory_one, threeCycleModel_netFlow_one,
        threeCycleSymmTrajectory_two] using hd.congr_deriv (by ring)
    · simpa only [Fin.reduceFinMk, threeCycleSymmTrajectory_two, threeCycleModel_netFlow_two,
        threeCycleSymmTrajectory_zero] using hd.congr_deriv (by ring)
    · have hd3 : HasDerivAt (fun s ↦ 1 - 3 * c₀ / (1 + α * c₀ * s))
          (3 * (α * (c₀ / (1 + α * c₀ * t)) ^ 2)) t := by
        simpa only [zero_sub, mul_neg, neg_neg, mul_div_assoc] using
          (hasDerivAt_const t (1 : ℝ)).fun_sub (hd.const_mul 3)
      simpa only [Fin.reduceFinMk, threeCycleSymmTrajectory_three, threeCycleModel_netFlow_three,
        threeCycleSymmTrajectory_zero, threeCycleSymmTrajectory_one,
        threeCycleSymmTrajectory_two] using hd3.congr_deriv (by ring)

/-- Along `threeCycleSymmTrajectory α c₀` ($c_0 \ne 0$), `threeCycleModel_max_ge` holds with exact
equality at every $t \in \mathbb{R}$. -/
theorem threeCycleSymmTrajectory_max_eq {α c₀ t : ℝ} (hc₀ : c₀ ≠ 0) :
    max (threeCycleSymmTrajectory α c₀ t 0)
      (max (threeCycleSymmTrajectory α c₀ t 1) (threeCycleSymmTrajectory α c₀ t 2)) =
      1 / (max α (max α α) * t +
        3 / (threeCycleSymmTrajectory α c₀ 0 0 + threeCycleSymmTrajectory α c₀ 0 1 +
          threeCycleSymmTrajectory α c₀ 0 2)) := by
  simp only [threeCycleSymmTrajectory_zero, threeCycleSymmTrajectory_one,
    threeCycleSymmTrajectory_two, max_self, mul_zero, add_zero, div_one]
  rw [show c₀ + c₀ + c₀ = 3 * c₀ by ring]; field_simp [hc₀]; ring

/-! ### Literal diagonal-subscript four-state model and dependency-graph comparison -/

/-- Four-state dispersion model on `Fin 4` with off-diagonal rates `rate 3 0 0 = α₁`,
`rate 3 1 1 = α₂`, and `rate 3 2 2 = α₃` ($\alpha_1, \alpha_2, \alpha_3 > 0$). -/
def diagonalThreeCycleModel (α₁ α₂ α₃ : ℝ) (h₁ : 0 < α₁) (h₂ : 0 < α₂) (h₃ : 0 < α₃) :
    DispersionModel (Fin 4) :=
  DispersionModel.ofOffDiag
    (fun k i m ↦ if k = 3 ∧ i = 0 ∧ m = 0 then α₁ else if k = 3 ∧ i = 1 ∧ m = 1 then α₂
      else if k = 3 ∧ i = 2 ∧ m = 2 then α₃ else 0)
    (fun _ _ _ _ ↦ by split_ifs <;> linarith)

lemma diagonalThreeCycleModel_def (α₁ α₂ α₃ : ℝ) (h₁ : 0 < α₁) (h₂ : 0 < α₂) (h₃ : 0 < α₃) :
    diagonalThreeCycleModel α₁ α₂ α₃ h₁ h₂ h₃ =
      DispersionModel.ofOffDiag
        (fun k i m ↦ if k = 3 ∧ i = 0 ∧ m = 0 then α₁ else if k = 3 ∧ i = 1 ∧ m = 1 then α₂
          else if k = 3 ∧ i = 2 ∧ m = 2 then α₃ else 0)
        (fun _ _ _ _ ↦ by split_ifs <;> linarith) := by rfl

section DiagonalThreeCycle
variable (α₁ α₂ α₃ : ℝ) (h₁ : 0 < α₁) (h₂ : 0 < α₂) (h₃ : 0 < α₃)

/-- Complete rate table of `diagonalThreeCycleModel`. -/
@[simp, grind =] theorem diagonalThreeCycleModel_rate (k i m : Fin 4) :
    (diagonalThreeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).rate k i m =
      if (k = 0 ∨ k = 3) ∧ i = 0 ∧ m = 0 then α₁
      else if (k = 1 ∨ k = 3) ∧ i = 1 ∧ m = 1 then α₂
      else if (k = 2 ∨ k = 3) ∧ i = 2 ∧ m = 2 then α₃ else 0 := by
  fin_cases k <;> fin_cases i <;> fin_cases m <;> simp [diagonalThreeCycleModel_def]

/-- The dependency graph of `diagonalThreeCycleModel` has isolated self-loops at `0`, `1`, `2`. -/
@[grind =] theorem diagonalThreeCycleModel_dependencyGraph_adj (u v : Fin 4) :
    (diagonalThreeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).dependencyGraph.Adj u v ↔
      (u = 0 ∨ u = 1 ∨ u = 2) ∧ u = v := by
  fin_cases u <;> fin_cases v <;> simp [DispersionModel.dependencyGraph_adj, h₁, h₂, h₃]

/-- The dependency graph of `diagonalThreeCycleModel` differs from that of `threeCycleModel`. -/
theorem diagonalThreeCycleModel_dependencyGraph_ne_threeCycleModel_dependencyGraph :
    (diagonalThreeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).dependencyGraph ≠
      (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).dependencyGraph := by
  intro h
  have hadj : (diagonalThreeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).dependencyGraph.Adj 0 1 ↔
      (threeCycleModel α₁ α₂ α₃ h₁ h₂ h₃).dependencyGraph.Adj 0 1 := by rw [h]
  rw [diagonalThreeCycleModel_dependencyGraph_adj, threeCycleModel_dependencyGraph_adj] at hadj
  revert hadj; decide

end DiagonalThreeCycle

end Papers.arxiv_2511_02437
