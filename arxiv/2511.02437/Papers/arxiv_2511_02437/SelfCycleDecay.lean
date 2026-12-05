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
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Subexponential Decay from a Dependency Self-Cycle

This module formalizes Section 3.3.1 (`\label{ex:self_cycle}`, Figure 6
`\label{fig:graphs_selfloop_example}`) of K. M. D. Chan, D. T. Crommelin, and M. R. H. Mandjes,
*"Asymptotic behavior for a general class of spreading models"* (`arXiv:2511.02437v1`).

## Main declarations

- `Papers.arxiv_2511_02437.selfCycleModel`, `Papers.arxiv_2511_02437.selfCycleModel_rate`,
  `Papers.arxiv_2511_02437.selfCycleModel_netFlow_zero`,
  `Papers.arxiv_2511_02437.selfCycleModel_netFlow_one`
- `Papers.arxiv_2511_02437.selfCycleModel_transitionGraph_adj`,
  `Papers.arxiv_2511_02437.isAcyclic_transitionGraph_selfCycleModel`,
  `Papers.arxiv_2511_02437.selfCycleModel_dependencyGraph_adj`,
  `Papers.arxiv_2511_02437.isSelfLoop_dependencyGraph_selfCycleModel_zero`,
  `Papers.arxiv_2511_02437.isSink_dependencyGraph_selfCycleModel_one`,
  `Papers.arxiv_2511_02437.not_isAcyclic_dependencyGraph_selfCycleModel`
- `Papers.arxiv_2511_02437.selfCycleTrajectory`,
  `Papers.arxiv_2511_02437.isSolution_selfCycleTrajectory`,
  `Papers.arxiv_2511_02437.eqOn_selfCycleTrajectory_of_isSolution`
- `Papers.arxiv_2511_02437.isVanishing_selfCycleTrajectory_zero`,
  `Papers.arxiv_2511_02437.isPersistent_selfCycleTrajectory_one`,
  `Papers.arxiv_2511_02437.tendsto_selfCycleTrajectory_one`,
  `Papers.arxiv_2511_02437.tendsto_mul_selfCycleTrajectory_zero`
- `Papers.arxiv_2511_02437.integral_selfCycleTrajectory_zero`,
  `Papers.arxiv_2511_02437.tendsto_integral_selfCycleTrajectory_zero`,
  `Papers.arxiv_2511_02437.not_integrableOn_selfCycleTrajectory_zero`,
  `Papers.arxiv_2511_02437.not_hasExponentialDecay_selfCycleTrajectory_zero`,
  `Papers.arxiv_2511_02437.not_isDagMinus_selfCycleModel`,
  `Papers.arxiv_2511_02437.selfCycleModel_vanishing_with_all_successors_vanishing`

## Source correspondence

- `main.tex`:
  - Section 3.3.1 (`\label{ex:self_cycle}`, Figure 6 `\label{fig:graphs_selfloop_example}`,
    lines 1089–1150): `selfCycleModel`,
    `selfCycleModel_transitionGraph_adj`, `isAcyclic_transitionGraph_selfCycleModel`,
    `selfCycleModel_dependencyGraph_adj`, `isSelfLoop_dependencyGraph_selfCycleModel_zero`,
    `selfCycleTrajectory`, `isSolution_selfCycleTrajectory`,
    `eqOn_selfCycleTrajectory_of_isSolution`, `isVanishing_selfCycleTrajectory_zero`,
    `isPersistent_selfCycleTrajectory_one`, `tendsto_mul_selfCycleTrajectory_zero`,
    `integral_selfCycleTrajectory_zero`, `not_integrableOn_selfCycleTrajectory_zero`,
    `not_hasExponentialDecay_selfCycleTrajectory_zero`, `not_isDagMinus_selfCycleModel`,
    `selfCycleModel_vanishing_with_all_successors_vanishing`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_02437

open Digraph Filter Finset Function MeasureTheory Relation Topology

/-! ### Rate specification, flow equations, and graph structure -/

/-- The two-state self-cycle dispersion model on `Fin 2` with the single positive off-diagonal
transition rate `rate 1 0 0 = α` ($\alpha > 0$), so by conservation `rate 0 0 0 = α` and all other
entries vanish. -/
def selfCycleModel (α : ℝ) (hα : 0 < α) : DispersionModel (Fin 2) :=
  DispersionModel.ofOffDiag
    (fun k i m ↦ if k = 1 ∧ i = 0 ∧ m = 0 then α else 0)
    (fun _ _ _ _ ↦ by split_ifs <;> linarith)

lemma selfCycleModel_def (α : ℝ) (hα : 0 < α) :
    selfCycleModel α hα =
      DispersionModel.ofOffDiag
        (fun k i m ↦ if k = 1 ∧ i = 0 ∧ m = 0 then α else 0)
        (fun _ _ _ _ ↦ by split_ifs <;> linarith) := by rfl

section SelfCycleRates
variable (α : ℝ) (hα : 0 < α)

/-- Complete rate table of `selfCycleModel`: `rate k 0 0 = α` for both `k ∈ {0, 1}` and all other
entries vanish. -/
@[simp, grind =] theorem selfCycleModel_rate (k i m : Fin 2) :
    (selfCycleModel α hα).rate k i m = if i = 0 ∧ m = 0 then α else 0 := by
  fin_cases k <;> fin_cases i <;> fin_cases m <;> simp [selfCycleModel_def]

/-- Unit outflow rate $S_0(y) = \alpha y_0$ for state `0` in `selfCycleModel`. -/
theorem selfCycleModel_unitOutflowRate_zero (y : Fin 2 → ℝ) :
    (selfCycleModel α hα).unitOutflowRate y 0 = α * y 0 := by simp

/-- Unit outflow rate $S_1(y) = 0$ for state `1` in `selfCycleModel`. -/
theorem selfCycleModel_unitOutflowRate_one (y : Fin 2 → ℝ) :
    (selfCycleModel α hα).unitOutflowRate y 1 = 0 := by simp

/-- Outflow $O_0(y) = \alpha y_0^2$ for state `0` in `selfCycleModel`. -/
theorem selfCycleModel_outflow_zero (y : Fin 2 → ℝ) :
    (selfCycleModel α hα).outflow y 0 = α * y 0 ^ 2 := by
  rw [DispersionModel.outflow_def, selfCycleModel_unitOutflowRate_zero]; ring

/-- Outflow $O_1(y) = 0$ for state `1` in `selfCycleModel`. -/
theorem selfCycleModel_outflow_one (y : Fin 2 → ℝ) :
    (selfCycleModel α hα).outflow y 1 = 0 := by simp

/-- Inflow $I_0(y) = 0$ for state `0` in `selfCycleModel`. -/
theorem selfCycleModel_inflow_zero (y : Fin 2 → ℝ) :
    (selfCycleModel α hα).inflow y 0 = 0 := by
  rw [DispersionModel.inflow_apply]
  exact sum_eq_zero fun n hn ↦ by simp [(mem_erase.mp hn).1]

/-- Inflow $I_1(y) = \alpha y_0^2$ for state `1` in `selfCycleModel`. -/
theorem selfCycleModel_inflow_one (y : Fin 2 → ℝ) :
    (selfCycleModel α hα).inflow y 1 = α * y 0 ^ 2 := by
  have herase : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [DispersionModel.inflow_apply, herase, sum_singleton, Fin.sum_univ_two]
  simp only [selfCycleModel_rate, and_self, ↓reduceIte, h10, and_false, zero_mul, add_zero]
  ring

/-- Net flow $\dot{y}_0 = -\alpha y_0^2$ for state `0` in `selfCycleModel`. -/
@[grind =] theorem selfCycleModel_netFlow_zero (y : Fin 2 → ℝ) :
    (selfCycleModel α hα).netFlow y 0 = -(α * y 0 ^ 2) := by
  rw [DispersionModel.netFlow_apply, selfCycleModel_inflow_zero, selfCycleModel_outflow_zero,
    zero_sub]

/-- Net flow $\dot{y}_1 = \alpha y_0^2$ for state `1` in `selfCycleModel`. -/
@[grind =] theorem selfCycleModel_netFlow_one (y : Fin 2 → ℝ) :
    (selfCycleModel α hα).netFlow y 1 = α * y 0 ^ 2 := by
  rw [DispersionModel.netFlow_apply, selfCycleModel_inflow_one, selfCycleModel_outflow_one,
    sub_zero]

/-- The transition graph of `selfCycleModel` consists of the single directed edge `0 → 1`. -/
@[grind =] theorem selfCycleModel_transitionGraph_adj (u v : Fin 2) :
    (selfCycleModel α hα).transitionGraph.Adj u v ↔ u = 0 ∧ v = 1 := by
  fin_cases u <;> fin_cases v <;> simp [DispersionModel.transitionGraph_adj, hα]

/-- State `1` is a sink in the transition graph of `selfCycleModel`. -/
theorem isSink_transitionGraph_selfCycleModel_one :
    (selfCycleModel α hα).transitionGraph.IsSink 1 := by
  rw [Digraph.isSink_iff]; intro w; rw [selfCycleModel_transitionGraph_adj]
  rintro ⟨h10, -⟩; exact absurd h10 (by decide)

/-- The transition graph of `selfCycleModel` is acyclic. -/
theorem isAcyclic_transitionGraph_selfCycleModel :
    (selfCycleModel α hα).transitionGraph.IsAcyclic := by
  rw [Digraph.isAcyclic_iff]; intro v hv
  obtain ⟨u, hadj, hreach⟩ := TransGen.head'_iff.mp hv
  rw [selfCycleModel_transitionGraph_adj] at hadj
  rcases hadj with ⟨rfl, rfl⟩
  rcases reflTransGen_iff_eq_or_transGen.mp hreach with h10 | h10
  · exact absurd h10 (by decide)
  · obtain ⟨w, hw, -⟩ := TransGen.head'_iff.mp h10
    rw [selfCycleModel_transitionGraph_adj] at hw
    exact absurd hw.1 (by decide)

/-- The dependency graph of `selfCycleModel` has a single arc, namely the self-loop `0 → 0`. -/
@[grind =] theorem selfCycleModel_dependencyGraph_adj (u v : Fin 2) :
    (selfCycleModel α hα).dependencyGraph.Adj u v ↔ u = 0 ∧ v = 0 := by
  fin_cases u <;> fin_cases v <;> simp [DispersionModel.dependencyGraph_adj, hα]

/-- State `0` has a self-loop in the dependency graph of `selfCycleModel`. -/
theorem isSelfLoop_dependencyGraph_selfCycleModel_zero :
    IsSelfLoop (selfCycleModel α hα).dependencyGraph 0 := by
  rw [isSelfLoop_iff, selfCycleModel_dependencyGraph_adj]; exact ⟨rfl, rfl⟩

/-- State `1` is a sink in the dependency graph of `selfCycleModel`. -/
theorem isSink_dependencyGraph_selfCycleModel_one :
    (selfCycleModel α hα).dependencyGraph.IsSink 1 := by
  rw [Digraph.isSink_iff]; intro w; rw [selfCycleModel_dependencyGraph_adj]
  rintro ⟨h10, -⟩; exact absurd h10 (by decide)

/-- The dependency graph of `selfCycleModel` is not acyclic because of the self-loop at `0`. -/
theorem not_isAcyclic_dependencyGraph_selfCycleModel :
    ¬ (selfCycleModel α hα).dependencyGraph.IsAcyclic :=
  fun hacyc ↦ not_isSelfLoop_of_isAcyclic hacyc 0
    (isSelfLoop_dependencyGraph_selfCycleModel_zero α hα)

end SelfCycleRates

/-! ### Closed-form trajectory, global uniqueness, and reciprocal asymptotics -/

/-- Closed-form trajectory of `selfCycleModel` parameterized by rate $\alpha$ and initial fraction
$y_0$: $y(t)_0 = \frac{y_0}{1 + \alpha y_0 t}$ and $y(t)_1 = 1 - \frac{y_0}{1 + \alpha y_0 t}$. -/
noncomputable def selfCycleTrajectory (α y₀ t : ℝ) : Fin 2 → ℝ
  | 0 => y₀ / (1 + α * y₀ * t)
  | 1 => 1 - y₀ / (1 + α * y₀ * t)

lemma selfCycleTrajectory_def (α y₀ t : ℝ) :
    selfCycleTrajectory α y₀ t =
      fun | 0 => y₀ / (1 + α * y₀ * t) | 1 => 1 - y₀ / (1 + α * y₀ * t) := by rfl

@[simp, grind =] theorem selfCycleTrajectory_zero (α y₀ t : ℝ) :
    selfCycleTrajectory α y₀ t 0 = y₀ / (1 + α * y₀ * t) := by rfl

@[simp, grind =] theorem selfCycleTrajectory_one (α y₀ t : ℝ) :
    selfCycleTrajectory α y₀ t 1 = 1 - y₀ / (1 + α * y₀ * t) := by rfl

/-- Reciprocal-affine representation of state `0` along `selfCycleTrajectory` when $y_0 \ne 0$:
$y(t)_0 = \frac{1}{\alpha t + 1 / y_0}$. -/
theorem selfCycleTrajectory_zero_eq_inv {α y₀ t : ℝ} (hy₀ : y₀ ≠ 0) :
    selfCycleTrajectory α y₀ t 0 = 1 / (α * t + 1 / y₀) := by
  rw [selfCycleTrajectory_zero]; field_simp [hy₀]; ring

private lemma one_add_mul_mul_pos {α y₀ t : ℝ} (hα : 0 < α) (hy₀ : 0 < y₀) (ht : 0 ≤ t) :
    0 < 1 + α * y₀ * t := by positivity

private lemma hasDerivAt_inv_aff {α y₀ t : ℝ} (hα : 0 < α) (hy₀ : 0 < y₀) (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ y₀ / (1 + α * y₀ * s))
      (-(α * (y₀ / (1 + α * y₀ * t)) ^ 2)) t := by
  have hden_pos : 0 < 1 + α * y₀ * t := one_add_mul_mul_pos hα hy₀ ht
  have hden_deriv : HasDerivAt (fun s ↦ 1 + α * y₀ * s) (α * y₀) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (α * y₀)).const_add 1
  convert (hasDerivAt_const t y₀).fun_div hden_deriv hden_pos.ne' using 1
  field_simp [hden_pos.ne']; ring

/-- For $\alpha > 0$ and $y_0 \in (0, 1)$, `selfCycleTrajectory α y₀` is a solution of
`selfCycleModel α hα`. -/
theorem isSolution_selfCycleTrajectory {α y₀ : ℝ} (hα : 0 < α) (hy₀ : y₀ ∈ Set.Ioo 0 1) :
    (selfCycleModel α hα).IsSolution (selfCycleTrajectory α y₀) where
  init_pos i := by fin_cases i <;> simp [hy₀.1, hy₀.2]
  init_lt_one i := by fin_cases i <;> simp [hy₀.1, hy₀.2]
  sum_init := by simp [Fin.sum_univ_two]
  hasDerivAt_apply t ht i := by
    have hd0 := hasDerivAt_inv_aff hα hy₀.1 ht
    fin_cases i
    · simpa only [Fin.zero_eta, selfCycleModel_netFlow_zero, selfCycleTrajectory_zero] using hd0
    · have hd1 : HasDerivAt (fun s ↦ 1 - y₀ / (1 + α * y₀ * s))
          (α * (y₀ / (1 + α * y₀ * t)) ^ 2) t := by
        simpa only [zero_sub, neg_neg] using (hasDerivAt_const t (1 : ℝ)).fun_sub hd0
      simpa only [Fin.mk_one, selfCycleModel_netFlow_one, selfCycleTrajectory_zero,
        selfCycleTrajectory_one] using hd1

/-- Global forward uniqueness for `selfCycleModel`: every solution `y` of `selfCycleModel α hα`
coincides on $[0, \infty)$ with the closed-form trajectory `selfCycleTrajectory α (y 0 0)`. -/
theorem eqOn_selfCycleTrajectory_of_isSolution {α : ℝ} {hα : 0 < α} {y : ℝ → Fin 2 → ℝ}
    (hy : (selfCycleModel α hα).IsSolution y) :
    Set.EqOn y (selfCycleTrajectory α (y 0 0)) (Set.Ici 0) := by
  refine hy.eqOn_Ici (isSolution_selfCycleTrajectory hα (hy.mem_Ioo le_rfl 0)) ?_
  funext i
  have hsum := hy.sum_init
  rw [Fin.sum_univ_two] at hsum
  fin_cases i
  · simp
  · simp only [Fin.mk_one, selfCycleTrajectory_one, mul_zero, add_zero, div_one]; linarith

/-- Pointwise closed-form evaluation on $[0, \infty)$ for any solution `y` of
`selfCycleModel α hα`. -/
theorem selfCycleModel_isSolution_apply_eq {α : ℝ} {hα : 0 < α} {y : ℝ → Fin 2 → ℝ}
    (hy : (selfCycleModel α hα).IsSolution y) {t : ℝ} (ht : 0 ≤ t) :
    y t = selfCycleTrajectory α (y 0 0) t :=
  eqOn_selfCycleTrajectory_of_isSolution hy ht

section SelfCycleTrajectoryAsymptotics
variable {α y₀ : ℝ}

/-- For $\alpha > 0$ and $y_0 > 0$, state `0` of `selfCycleTrajectory α y₀` converges to $0$ as
$t \to \infty$. -/
theorem tendsto_selfCycleTrajectory_zero (hα : 0 < α) (hy₀ : 0 < y₀) :
    Tendsto (fun t ↦ selfCycleTrajectory α y₀ t 0) atTop (𝓝 0) := by
  have hden : Tendsto (fun t ↦ 1 + α * y₀ * t) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (Tendsto.const_mul_atTop (mul_pos hα hy₀) tendsto_id)
  simpa only [selfCycleTrajectory_zero] using tendsto_const_nhds.div_atTop hden

/-- For $\alpha > 0$ and $y_0 > 0$, state `0` of `selfCycleTrajectory α y₀` is vanishing. -/
theorem isVanishing_selfCycleTrajectory_zero (hα : 0 < α) (hy₀ : 0 < y₀) :
    IsVanishing (selfCycleTrajectory α y₀) 0 :=
  isVanishing_iff.mpr (tendsto_selfCycleTrajectory_zero hα hy₀)

/-- For $\alpha > 0$ and $y_0 > 0$, state `1` of `selfCycleTrajectory α y₀` converges to $1$ as
$t \to \infty$. -/
theorem tendsto_selfCycleTrajectory_one (hα : 0 < α) (hy₀ : 0 < y₀) :
    Tendsto (fun t ↦ selfCycleTrajectory α y₀ t 1) atTop (𝓝 1) := by
  simpa only [sub_zero, selfCycleTrajectory_zero, selfCycleTrajectory_one] using
    tendsto_const_nhds (x := (1 : ℝ)).sub (tendsto_selfCycleTrajectory_zero hα hy₀)

/-- For $\alpha > 0$ and $y_0 > 0$, the asymptotic limit of state `1` along
`selfCycleTrajectory α y₀` equals $1$. -/
theorem asymptoticLimit_selfCycleTrajectory_one (hα : 0 < α) (hy₀ : 0 < y₀) :
    asymptoticLimit (selfCycleTrajectory α y₀) 1 = 1 := by
  rw [asymptoticLimit_def]; exact (tendsto_selfCycleTrajectory_one hα hy₀).limUnder_eq

/-- For $\alpha > 0$ and $y_0 > 0$, state `1` of `selfCycleTrajectory α y₀` is persistent. -/
theorem isPersistent_selfCycleTrajectory_one (hα : 0 < α) (hy₀ : 0 < y₀) :
    IsPersistent (selfCycleTrajectory α y₀) 1 := by
  rw [isPersistent_iff, asymptoticLimit_selfCycleTrajectory_one hα hy₀]
  exact ⟨zero_lt_one, tendsto_selfCycleTrajectory_one hα hy₀⟩

/-- Exact reciprocal asymptotic decay of state `0` along `selfCycleTrajectory`: for $\alpha > 0$
and $y_0 > 0$, $\lim_{t \to \infty} \alpha t\, y(t)_0 = 1$. -/
theorem tendsto_mul_selfCycleTrajectory_zero (hα : 0 < α) (hy₀ : 0 < y₀) :
    Tendsto (fun t ↦ α * t * selfCycleTrajectory α y₀ t 0) atTop (𝓝 1) := by
  have hinv : Tendsto (fun t : ℝ ↦ 1 / (α * y₀ * t) + 1) atTop (𝓝 (0 + 1)) :=
    (tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop (mul_pos hα hy₀) tendsto_id)).add tendsto_const_nhds
  have hquot : Tendsto (fun t : ℝ ↦ (1 / (α * y₀ * t) + 1)⁻¹) atTop (𝓝 1) := by
    simpa using hinv.inv₀ (by norm_num)
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [selfCycleTrajectory_zero]
  have h1 : α * y₀ * t ≠ 0 := by positivity
  have h2 : 1 + α * y₀ * t ≠ 0 := by positivity
  field_simp [h1, h2]

/-! ### Non-integrability, non-exponential decay, and necessity of the $\mathrm{DAG}^-$ condition -/

/-- Explicit finite-horizon integral of state `0` along `selfCycleTrajectory`: for $\alpha > 0$,
$y_0 > 0$, and $T \ge 0$, $\int_0^T y(t)_0\,dt = \frac{\ln(1 + \alpha y_0 T)}{\alpha}$. -/
theorem integral_selfCycleTrajectory_zero (hα : 0 < α) (hy₀ : 0 < y₀) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, selfCycleTrajectory α y₀ t 0 = Real.log (1 + α * y₀ * T) / α := by
  let F : ℝ → ℝ := fun t ↦ Real.log (1 + α * y₀ * t) / α
  have hF_deriv : ∀ t ∈ Set.uIcc 0 T, HasDerivAt F (selfCycleTrajectory α y₀ t 0) t := by
    intro t ht; rw [Set.uIcc_of_le hT] at ht
    have hpos : 0 < 1 + α * y₀ * t := one_add_mul_mul_pos hα hy₀ ht.1
    have hinner : HasDerivAt (fun s ↦ 1 + α * y₀ * s) (α * y₀) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (α * y₀)).const_add 1
    convert (hinner.log hpos.ne').div_const α using 1
    rw [selfCycleTrajectory_zero]; field_simp [hα.ne', hpos.ne']
  have hcont : ContinuousOn (fun t ↦ selfCycleTrajectory α y₀ t 0) (Set.uIcc 0 T) := by
    rw [Set.uIcc_of_le hT]; intro t ht
    exact (continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      (one_add_mul_mul_pos hα hy₀ ht.1).ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hcont.intervalIntegrable]
  simp [F]

/-- For $\alpha > 0$ and $y_0 > 0$, the cumulative integral $\int_0^T y(t)_0\,dt$ along
`selfCycleTrajectory α y₀` diverges to $+\infty$ as $T \to \infty$. -/
theorem tendsto_integral_selfCycleTrajectory_zero (hα : 0 < α) (hy₀ : 0 < y₀) :
    Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, selfCycleTrajectory α y₀ t 0) atTop atTop := by
  have hlog : Tendsto (fun T ↦ Real.log (1 + α * y₀ * T) / α) atTop atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop 1
      (Tendsto.const_mul_atTop (mul_pos hα hy₀) tendsto_id))).atTop_div_const hα
  refine hlog.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact (integral_selfCycleTrajectory_zero hα hy₀ hT).symm

/-- For $\alpha > 0$ and $y_0 > 0$, the vanishing component `t ↦ selfCycleTrajectory α y₀ t 0` is
not integrable on $[0, \infty)$. -/
theorem not_integrableOn_selfCycleTrajectory_zero (hα : 0 < α) (hy₀ : 0 < y₀) :
    ¬ IntegrableOn (fun t ↦ selfCycleTrajectory α y₀ t 0) (Set.Ici 0) := by
  intro hint
  have hbdd : ∀ T ≥ (0 : ℝ),
      ∫ t in (0 : ℝ)..T, selfCycleTrajectory α y₀ t 0 ≤
        ∫ t in Set.Ici (0 : ℝ), selfCycleTrajectory α y₀ t 0 := fun T hT ↦ by
    rw [intervalIntegral.integral_of_le hT]
    refine setIntegral_mono_set hint ?_ (Eventually.of_forall fun _ hx ↦ hx.1.le)
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    exact div_nonneg hy₀.le (one_add_mul_mul_pos hα hy₀ ht).le
  have hgt := (tendsto_integral_selfCycleTrajectory_zero hα hy₀).eventually_gt_atTop
    (∫ t in Set.Ici (0 : ℝ), selfCycleTrajectory α y₀ t 0)
  obtain ⟨T, hT0, hTgt⟩ := ((eventually_ge_atTop (0 : ℝ)).and hgt).exists
  exact not_lt_of_ge (hbdd T hT0) hTgt

/-- For $\alpha > 0$ and $y_0 > 0$, state `0` of `selfCycleTrajectory α y₀` does not decay
exponentially. -/
theorem not_hasExponentialDecay_selfCycleTrajectory_zero (hα : 0 < α) (hy₀ : 0 < y₀) :
    ¬ HasExponentialDecay (selfCycleTrajectory α y₀) 0 := by
  intro hexp
  obtain ⟨C, _, r, hr, hbound⟩ := hasExponentialDecay_iff.mp hexp
  refine not_integrableOn_selfCycleTrajectory_zero hα hy₀ ?_
  have hcont : ContinuousOn (fun t ↦ selfCycleTrajectory α y₀ t 0) (Set.Ici 0) := fun t ht ↦
    (continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      (one_add_mul_mul_pos hα hy₀ ht).ne').continuousWithinAt
  refine ((integrableOn_Ici_iff_integrableOn_Ioi (f := fun t : ℝ ↦ C * Real.exp (-r * t))).mpr
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0).const_mul C)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ici) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have hnonneg : 0 ≤ selfCycleTrajectory α y₀ t 0 :=
    div_nonneg hy₀.le (one_add_mul_mul_pos hα hy₀ ht).le
  rw [Real.norm_of_nonneg hnonneg]
  exact hbound t ht

end SelfCycleTrajectoryAsymptotics

section SelfCycleSolutions
variable {α : ℝ} {hα : 0 < α} {y : ℝ → Fin 2 → ℝ}

/-- Along any solution `y` of `selfCycleModel α hα`, state `0` is vanishing and state `1` is
persistent with limit $1$ and exact reciprocal asymptotic $\lim_{t \to \infty} \alpha t\,y_0(t)=1$.
-/
theorem selfCycleModel_asymptotics (hy : (selfCycleModel α hα).IsSolution y) :
    IsVanishing y 0 ∧ IsPersistent y 1 ∧ Tendsto (fun t ↦ y t 1) atTop (𝓝 1) ∧
      Tendsto (fun t ↦ α * t * y t 0) atTop (𝓝 1) := by
  have hy0 : 0 < y 0 0 := hy.init_pos 0
  have heq0 : (fun t ↦ y t 0) =ᶠ[atTop] fun t ↦ selfCycleTrajectory α (y 0 0) t 0 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [selfCycleModel_isSolution_apply_eq hy ht]
  have heq1 : (fun t ↦ y t 1) =ᶠ[atTop] fun t ↦ selfCycleTrajectory α (y 0 0) t 1 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [selfCycleModel_isSolution_apply_eq hy ht]
  have ht0 := (tendsto_selfCycleTrajectory_zero hα hy0).congr' heq0.symm
  have ht1 := (tendsto_selfCycleTrajectory_one hα hy0).congr' heq1.symm
  have hlim1 : asymptoticLimit y 1 = 1 := by rw [asymptoticLimit_def]; exact ht1.limUnder_eq
  have hmul : Tendsto (fun t ↦ α * t * y t 0) atTop (𝓝 1) :=
    (tendsto_mul_selfCycleTrajectory_zero hα hy0).congr' <| by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [selfCycleModel_isSolution_apply_eq hy ht]
  exact ⟨isVanishing_iff.mpr ht0, isPersistent_iff.mpr ⟨by linarith, hlim1 ▸ ht1⟩, ht1, hmul⟩

/-- Along any solution `y` of `selfCycleModel α hα`, the vanishing state `0` is not integrable on
$[0, \infty)$. -/
theorem not_integrableOn_selfCycleModel_zero (hy : (selfCycleModel α hα).IsSolution y) :
    ¬ IntegrableOn (fun t ↦ y t 0) (Set.Ici 0) := by
  have hcongr : Set.EqOn (fun t ↦ y t 0) (fun t ↦ selfCycleTrajectory α (y 0 0) t 0)
      (Set.Ici 0) := fun t ht ↦ by dsimp only; rw [selfCycleModel_isSolution_apply_eq hy ht]
  rw [integrableOn_congr_fun hcongr measurableSet_Ici]
  exact not_integrableOn_selfCycleTrajectory_zero hα (hy.init_pos 0)

/-- Along any solution `y` of `selfCycleModel α hα`, the vanishing state `0` does not decay
exponentially. -/
theorem not_hasExponentialDecay_selfCycleModel_zero (hy : (selfCycleModel α hα).IsSolution y) :
    ¬ HasExponentialDecay y 0 :=
  fun hexp ↦ not_integrableOn_selfCycleModel_zero hy (hy.integrableOn_of_hasExponentialDecay hexp)

/-- No solution `y` of `selfCycleModel α hα` satisfies the $\mathrm{DAG}^-$ condition
`DispersionModel.IsDagMinus`. -/
theorem not_isDagMinus_selfCycleModel (hy : (selfCycleModel α hα).IsSolution y) :
    ¬ (selfCycleModel α hα).IsDagMinus y :=
  fun hdagm ↦ not_integrableOn_selfCycleModel_zero hy <|
    hy.integrableOn_of_isVanishing (isAcyclic_transitionGraph_selfCycleModel α hα) hdagm
      (selfCycleModel_asymptotics hy).1

/-- In `selfCycleModel α hα`, along any solution `y`, state `0` has an outgoing dependency arc and
every dependency successor of state `0` is vanishing, yet state `0` itself is vanishing rather than
persistent. -/
theorem selfCycleModel_vanishing_with_all_successors_vanishing
    (hy : (selfCycleModel α hα).IsSolution y) :
    (∃ v : Fin 2, (selfCycleModel α hα).dependencyGraph.Adj 0 v) ∧
      (∀ v : Fin 2, (selfCycleModel α hα).dependencyGraph.Adj 0 v → IsVanishing y v) ∧
      IsVanishing y 0 ∧ ¬ IsPersistent y 0 := by
  have hvan : IsVanishing y 0 := (selfCycleModel_asymptotics hy).1
  refine ⟨⟨0, (selfCycleModel_dependencyGraph_adj α hα 0 0).mpr ⟨rfl, rfl⟩⟩, ?_,
    hvan, hvan.not_isPersistent⟩
  intro v hv
  rw [selfCycleModel_dependencyGraph_adj] at hv
  rcases hv with ⟨_, rfl⟩
  exact hvan

end SelfCycleSolutions

end Papers.arxiv_2511_02437
