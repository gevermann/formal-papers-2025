module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Karl Henrik Johansson, Johan
   Karlsson, "Optimization of continuous-flow over traffic networks with fundamental diagram
   constraints", arXiv:2511.00500, https://arxiv.org/abs/2511.00500. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.DynamicNetworkTransport.ContinuousFlow
public import PaperLib.Optimization.DynamicNetworkTransport.ContinuousTraj
public import PaperLib.Optimization.DynamicNetworkTransport.ContinuousUniqueness
public import PaperLib.Optimization.DynamicNetworkTransport.KineticAction
public import PaperLib.Optimization.DynamicNetworkTransport.NetworkIncidence
public import Papers.arxiv_2511_00500.ContinuousNetworkFD

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Commodity, Time-Varying Fundamental Diagrams & Section 5.1 Line Network

Formalization of Section 3.4 (`\label{sec:graph-trans}`, lines 324–345) and the Section 5.1
single-lane line network benchmark (`\label{subsec:line}`, lines 476–484) of Anqi Dong, Karl
Henrik Johansson, and Johan Karlsson, *"Optimization of continuous-flow over traffic networks
with fundamental diagram constraints"* (`arXiv:2511.00500`), proved under standard Lean axioms:

1. **Multi-commodity continuous-flow extension (`main.tex:324-333`)**:
   `IsMultiCommodityProblem1Admissible`, `multiCommodityGraphAction`,
   `IsMultiCommodityProblem1Minimizer`, `IsMultiCommodityProblem1FiniteMinimizer`,
   `exists_multiCommodityGraphMinimizer`, and `unique_multiCommodityGraphMinimizer`.
2. **Time-varying fundamental diagram (`Remark 1`, `main.tex:335-345`)**:
   `timeVaryingGreenshieldsCap`, `IsTimeVaryingProblem1Admissible`,
   `IsTimeVaryingProblem1Minimizer`, `IsTimeVaryingProblem1FiniteMinimizer`,
   `exists_timeVaryingProblem1Minimizer`, and `unique_timeVaryingProblem1Minimizer`.
3. **Section 5.1 30-node line network instantiation (`main.tex:476-484`)**:
   `directedLineTail`, `directedLineHead`, `connected_directedLine`, `connected_directedLine30`,
   `section51_peak_capacity`, and `exists_section51_line_admissible_and_minimizer`.

## Main declarations

- `Papers.«arxiv-2511.00500».IsMultiCommodityProblem1Admissible`, `multiCommodityGraphAction`,
  `exists_multiCommodityGraphMinimizer`, `unique_multiCommodityGraphMinimizer`.
- `Papers.«arxiv-2511.00500».timeVaryingGreenshieldsCap`, `IsTimeVaryingProblem1Admissible`,
  `exists_timeVaryingProblem1Minimizer`, `unique_timeVaryingProblem1Minimizer`.
- `Papers.«arxiv-2511.00500».directedLineTail`, `directedLineHead`,
  `connected_directedLine30`, `exists_section51_line_admissible_and_minimizer`.

## Source correspondence

- `main.tex`, Section 3 (`\label{sec:graph-trans}`, lines 324–345)
  and Section 5.1 (`\label{subsec:line}`, lines 476–484).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Matrix

namespace Papers.arxiv_2511_00500

/-! ### Section 3.4: Multi-Commodity Extension & Time-Varying Fundamental Diagram -/

/-- Multi-commodity Problem 1 admissibility (`main.tex:324-333`): component-wise continuity
equations $\dot{\rho}^c = D^\top m^c$, nonnegativity, and shared edge capacity
$0 \le \sum_c m^c(t, e) \le \mathcal{Q}_e(\bar{\rho}^{\mathrm{tot}}_e(t))$. -/
def IsMultiCommodityProblem1Admissible {C V E : Type*} [Fintype C] [Fintype E]
    [DecidableEq V] (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρ₁ : C → V → ℝ)
    (ρ : C → ℝ → V → ℝ) (m : C → ℝ → E → ℝ) : Prop :=
  (∀ c : C, Optimization.IsContinuousNetworkTraj tail head (ρ₀ c) (ρ₁ c) (ρ c) (m c)) ∧
    (∀ c : C, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : V, 0 ≤ ρ c t v) ∧
    (∀ c : C, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, 0 ≤ m c t e) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E,
      ∑ c : C, m c t e ≤
        edgeGreenshieldsCap (v₀ e) (rhoHat e)
          ((∑ c : C, ρ c t (tail e) + ∑ c : C, ρ c t (head e)) / 2))

/-- Definitional unfolding of `IsMultiCommodityProblem1Admissible`. -/
theorem isMultiCommodityProblem1Admissible_def {C V E : Type*} [Fintype C]
    [Fintype E] [DecidableEq V] (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρ₁ : C → V → ℝ)
    (ρ : C → ℝ → V → ℝ) (m : C → ℝ → E → ℝ) :
    IsMultiCommodityProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ ρ m =
      ((∀ c : C, Optimization.IsContinuousNetworkTraj tail head (ρ₀ c) (ρ₁ c) (ρ c) (m c)) ∧
        (∀ c : C, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : V, 0 ≤ ρ c t v) ∧
        (∀ c : C, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, 0 ≤ m c t e) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E,
          ∑ c : C, m c t e ≤
            edgeGreenshieldsCap (v₀ e) (rhoHat e)
              ((∑ c : C, ρ c t (tail e) + ∑ c : C, ρ c t (head e)) / 2))) := rfl

/-- Characterization of `IsMultiCommodityProblem1Admissible`. -/
@[simp, grind =]
theorem isMultiCommodityProblem1Admissible_iff {C V E : Type*} [Fintype C]
    [Fintype E] [DecidableEq V] (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρ₁ : C → V → ℝ)
    (ρ : C → ℝ → V → ℝ) (m : C → ℝ → E → ℝ) :
    IsMultiCommodityProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ ρ m ↔
      (∀ c : C, Optimization.IsContinuousNetworkTraj tail head (ρ₀ c) (ρ₁ c) (ρ c) (m c)) ∧
        (∀ c : C, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : V, 0 ≤ ρ c t v) ∧
        (∀ c : C, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, 0 ≤ m c t e) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E,
          ∑ c : C, m c t e ≤
            edgeGreenshieldsCap (v₀ e) (rhoHat e)
              ((∑ c : C, ρ c t (tail e) + ∑ c : C, ρ c t (head e)) / 2)) :=
  Iff.rfl

/-- Per-commodity total mass conservation $\sum_{v} \rho^c(t, v) = \sum_v \rho_0^c(v)$ for all
$t \in [0, 1]$ along any admissible multi-commodity flow. -/
theorem IsMultiCommodityProblem1Admissible.sum_eq {C V E : Type*} [Fintype C] [Fintype V]
    [Fintype E] [DecidableEq V] {tail head : E → V} {v₀ rhoHat : E → ℝ} {ρ₀ ρ₁ : C → V → ℝ}
    {ρ : C → ℝ → V → ℝ} {m : C → ℝ → E → ℝ}
    (hadm : IsMultiCommodityProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ ρ m)
    (c : C) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∑ v : V, ρ c t v = ∑ v : V, ρ₀ c v :=
  (hadm.1 c).sum_eq ht

/-- Weighted multi-commodity kinetic action functional $\sum_{c \in \mathcal{C}} w_c
\int_0^1 \mathbf{L}(\rho^c(t), m^c(t))\,dt$. -/
def multiCommodityGraphAction {C V E : Type*} [Fintype C] [Fintype E]
    (tail head : E → V) (w : C → ℝ) (ρ : C → ℝ → V → ℝ) (m : C → ℝ → E → ℝ) : ℝ≥0∞ :=
  Optimization.multiCommodityNetworkAction tail head w ρ m

/-- Definitional unfolding of `multiCommodityGraphAction`. -/
theorem multiCommodityGraphAction_def {C V E : Type*} [Fintype C] [Fintype E]
    (tail head : E → V) (w : C → ℝ) (ρ : C → ℝ → V → ℝ) (m : C → ℝ → E → ℝ) :
    multiCommodityGraphAction tail head w ρ m =
      Optimization.multiCommodityNetworkAction tail head w ρ m := rfl

/-- Evaluation of `multiCommodityGraphAction` as a weighted sum over commodities. -/
@[simp, grind =]
theorem multiCommodityGraphAction_apply {C V E : Type*} [Fintype C] [Fintype E]
    (tail head : E → V) (w : C → ℝ) (ρ : C → ℝ → V → ℝ) (m : C → ℝ → E → ℝ) :
    multiCommodityGraphAction tail head w ρ m =
      ∑ c : C, ENNReal.ofReal (w c) * Optimization.continuousNetworkAction tail head (ρ c) (m c) :=
  Optimization.multiCommodityNetworkAction_def tail head w ρ m

/-- Global minimizer of the weighted multi-commodity graph kinetic action. -/
def IsMultiCommodityProblem1Minimizer {C V E : Type*} [Fintype C] [Fintype E]
    [DecidableEq V] (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρ₁ : C → V → ℝ)
    (w : C → ℝ) (ρ : C → ℝ → V → ℝ) (m : C → ℝ → E → ℝ) : Prop :=
  IsMultiCommodityProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ ρ m ∧
    ∀ ρ' m', IsMultiCommodityProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ ρ' m' →
      multiCommodityGraphAction tail head w ρ m ≤ multiCommodityGraphAction tail head w ρ' m'

/-- Definitional unfolding of `IsMultiCommodityProblem1Minimizer`. -/
theorem isMultiCommodityProblem1Minimizer_def {C V E : Type*} [Fintype C]
    [Fintype E] [DecidableEq V] (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρ₁ : C → V → ℝ)
    (w : C → ℝ) (ρ : C → ℝ → V → ℝ) (m : C → ℝ → E → ℝ) :
    IsMultiCommodityProblem1Minimizer tail head v₀ rhoHat ρ₀ ρ₁ w ρ m =
      (IsMultiCommodityProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ ρ m ∧
        ∀ ρ' m', IsMultiCommodityProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ ρ' m' →
          multiCommodityGraphAction tail head w ρ m ≤
            multiCommodityGraphAction tail head w ρ' m') := rfl

/-- Characterization of `IsMultiCommodityProblem1Minimizer`. -/
@[simp, grind =]
theorem isMultiCommodityProblem1Minimizer_iff {C V E : Type*} [Fintype C]
    [Fintype E] [DecidableEq V] (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρ₁ : C → V → ℝ)
    (w : C → ℝ) (ρ : C → ℝ → V → ℝ) (m : C → ℝ → E → ℝ) :
    IsMultiCommodityProblem1Minimizer tail head v₀ rhoHat ρ₀ ρ₁ w ρ m ↔
      IsMultiCommodityProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ ρ m ∧
        ∀ ρ' m', IsMultiCommodityProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ ρ' m' →
          multiCommodityGraphAction tail head w ρ m ≤
            multiCommodityGraphAction tail head w ρ' m' :=
  Iff.rfl

/-- Finite-action global minimizer of the weighted multi-commodity graph problem. -/
def IsMultiCommodityProblem1FiniteMinimizer {C V E : Type*} [Fintype C] [Fintype E]
    [DecidableEq V] (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρ₁ : C → V → ℝ)
    (w : C → ℝ) (ρ : C → ℝ → V → ℝ) (m : C → ℝ → E → ℝ) : Prop :=
  IsMultiCommodityProblem1Minimizer tail head v₀ rhoHat ρ₀ ρ₁ w ρ m ∧
    multiCommodityGraphAction tail head w ρ m < ⊤

/-- Definitional unfolding of `IsMultiCommodityProblem1FiniteMinimizer`. -/
theorem isMultiCommodityProblem1FiniteMinimizer_def {C V E : Type*} [Fintype C]
    [Fintype E] [DecidableEq V] (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρ₁ : C → V → ℝ)
    (w : C → ℝ) (ρ : C → ℝ → V → ℝ) (m : C → ℝ → E → ℝ) :
    IsMultiCommodityProblem1FiniteMinimizer tail head v₀ rhoHat ρ₀ ρ₁ w ρ m =
      (IsMultiCommodityProblem1Minimizer tail head v₀ rhoHat ρ₀ ρ₁ w ρ m ∧
        multiCommodityGraphAction tail head w ρ m < ⊤) := rfl

/-- Characterization of `IsMultiCommodityProblem1FiniteMinimizer`. -/
@[simp, grind =]
theorem isMultiCommodityProblem1FiniteMinimizer_iff {C V E : Type*} [Fintype C]
    [Fintype E] [DecidableEq V] (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρ₁ : C → V → ℝ)
    (w : C → ℝ) (ρ : C → ℝ → V → ℝ) (m : C → ℝ → E → ℝ) :
    IsMultiCommodityProblem1FiniteMinimizer tail head v₀ rhoHat ρ₀ ρ₁ w ρ m ↔
      IsMultiCommodityProblem1Minimizer tail head v₀ rhoHat ρ₀ ρ₁ w ρ m ∧
        multiCommodityGraphAction tail head w ρ m < ⊤ :=
  Iff.rfl

private theorem exists_multiCommodityGraphMinimizer_of_cap {C V E : Type*} [Fintype C] [Finite V]
    [Fintype E] [DecidableEq V] (tail head : E → V) (Q : ℝ → E → ℝ → ℝ)
    (hQ_meas : ∀ e : E, ∀ r ≥ 0,
      AEStronglyMeasurable (fun t ↦ Q t e r) (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hQ_cont : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, ContinuousOn (Q t e) (Set.Ici (0 : ℝ)))
    (hQ_bdd : ∃ M_Q : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, ∀ r ≥ 0, Q t e r ≤ M_Q)
    (hQ_conc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, ConcaveOn ℝ (Set.Ici (0 : ℝ)) (Q t e))
    (ρ₀ ρ₁ : C → V → ℝ) (w : C → ℝ)
    (hne : ∃ p₀ ∈ Optimization.AdmissibleContinuousMultiFlows tail head Q ρ₀ ρ₁,
      Optimization.multiCommodityNetworkAction tail head w p₀.1 p₀.2 < ⊤) :
    ∃ pStar ∈ Optimization.AdmissibleContinuousMultiFlows tail head Q ρ₀ ρ₁,
      (∀ ρ' m', (ρ', m') ∈ Optimization.AdmissibleContinuousMultiFlows tail head Q ρ₀ ρ₁ →
        multiCommodityGraphAction tail head w pStar.1 pStar.2 ≤
          multiCommodityGraphAction tail head w ρ' m') ∧
      multiCommodityGraphAction tail head w pStar.1 pStar.2 < ⊤ := by
  obtain ⟨pStar, hpStar_mem, hpStar_min, hpStar_lt⟩ :=
    Optimization.exists_isMinOn_multiCommodityNetworkAction tail head Q w
      hQ_meas hQ_cont hQ_bdd hQ_conc ρ₀ ρ₁ hne
  exact ⟨pStar, hpStar_mem, fun ρ' m' h' ↦ isMinOn_iff.mp hpStar_min (ρ', m') h', hpStar_lt⟩

/-- Existence of a finite-action minimizer for the weighted multi-commodity network problem
under Greenshields shared edge capacities. -/
theorem exists_multiCommodityGraphMinimizer {C V E : Type*} [Fintype C] [Finite V] [Fintype E]
    [DecidableEq V] (tail head : E → V) {v₀ rhoHat : E → ℝ} (hv₀ : ∀ e : E, 0 ≤ v₀ e)
    (hrhoHat : ∀ e : E, 0 < rhoHat e) (ρ₀ ρ₁ : C → V → ℝ) (w : C → ℝ)
    (hne : ∃ p₀ : (C → ℝ → V → ℝ) × (C → ℝ → E → ℝ),
      IsMultiCommodityProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ p₀.1 p₀.2 ∧
        multiCommodityGraphAction tail head w p₀.1 p₀.2 < ⊤) :
    ∃ pStar : (C → ℝ → V → ℝ) × (C → ℝ → E → ℝ),
      IsMultiCommodityProblem1FiniteMinimizer tail head v₀ rhoHat ρ₀ ρ₁ w pStar.1 pStar.2 := by
  obtain ⟨p₀, hp₀_adm, hp₀_lt⟩ := hne
  obtain ⟨pStar, hpStar_mem, hpStar_min, hpStar_lt⟩ :=
    exists_multiCommodityGraphMinimizer_of_cap tail head
      (fun _ e r ↦ edgeGreenshieldsCap (v₀ e) (rhoHat e) r)
      (fun e r _ ↦ aestronglyMeasurable_const (b := edgeGreenshieldsCap (v₀ e) (rhoHat e) r))
      (fun _ _ e ↦ continuousOn_edgeGreenshieldsCap (v₀ e) (rhoHat e))
      ⟨∑ e : E, v₀ e * rhoHat e / 4, fun _ _ e r _ ↦
        (edgeGreenshieldsCap_le_max (hv₀ e) (hrhoHat e) r).trans
          (Finset.single_le_sum (f := fun e' : E ↦ v₀ e' * rhoHat e' / 4)
            (fun e' _ ↦ by have := hv₀ e'; have := hrhoHat e'; positivity)
            (Finset.mem_univ e))⟩
      (fun _ _ e ↦ concaveOn_edgeGreenshieldsCap (hv₀ e) (hrhoHat e))
      ρ₀ ρ₁ w ⟨p₀, hp₀_adm, hp₀_lt⟩
  exact ⟨pStar, ⟨hpStar_mem, hpStar_min⟩, hpStar_lt⟩

/-- Uniqueness of finite-action minimizers for the weighted multi-commodity network problem when
all commodity weights are strictly positive (`0 < w c`) and initial densities are nonnegative
(`main.tex:332-333`). -/
theorem unique_multiCommodityGraphMinimizer {C V E : Type*} [Fintype C] [Finite V] [Fintype E]
    [DecidableEq V] (tail head : E → V) {v₀ rhoHat : E → ℝ} (hv₀ : ∀ e : E, 0 ≤ v₀ e)
    (hrhoHat : ∀ e : E, 0 < rhoHat e) {ρ₀ ρ₁ : C → V → ℝ}
    (hρ₀_nn : ∀ c : C, ∀ v : V, 0 ≤ ρ₀ c v) {w : C → ℝ} (hw_pos : ∀ c : C, 0 < w c)
    {ρA ρB : C → ℝ → V → ℝ} {mA mB : C → ℝ → E → ℝ}
    (hA : IsMultiCommodityProblem1FiniteMinimizer tail head v₀ rhoHat ρ₀ ρ₁ w ρA mA)
    (hB : IsMultiCommodityProblem1Minimizer tail head v₀ rhoHat ρ₀ ρ₁ w ρB mB) :
    (∀ c : C, ∀ t ∈ Set.Icc (0 : ℝ) 1, ρA c t = ρB c t) ∧
      (∀ c : C, mA c =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] mB c) := by
  let Q : ℝ → E → ℝ → ℝ := fun _ e r ↦ edgeGreenshieldsCap (v₀ e) (rhoHat e) r
  exact Optimization.unique_isMinOn_multiCommodityNetworkAction tail head Q w hw_pos
    (fun _ _ e ↦ concaveOn_edgeGreenshieldsCap (hv₀ e) (hrhoHat e))
    ρ₀ ρ₁ hρ₀_nn hA.1.1 hB.1
    (fun q hq ↦ hA.1.2 q.1 q.2 hq) (fun q hq ↦ hB.2 q.1 q.2 hq) hA.2

/-- Time-varying Greenshields edge capacity
$\mathcal{Q}_e(t, \rho) = v_0^e(t)\,\rho\,(1 - \rho / \hat{\rho}^e(t))$ (`Remark 1`,
`main.tex:335-345`). -/
def timeVaryingGreenshieldsCap {E : Type*} (v₀ rhoHat : ℝ → E → ℝ) (t : ℝ) (e : E) (r : ℝ) : ℝ :=
  v₀ t e * r * (1 - r / rhoHat t e)

/-- Definitional unfolding of `timeVaryingGreenshieldsCap`. -/
theorem timeVaryingGreenshieldsCap_def {E : Type*} (v₀ rhoHat : ℝ → E → ℝ) :
    timeVaryingGreenshieldsCap v₀ rhoHat =
      fun t e r ↦ v₀ t e * r * (1 - r / rhoHat t e) := rfl

/-- Pointwise evaluation of `timeVaryingGreenshieldsCap`. -/
@[simp, grind =]
theorem timeVaryingGreenshieldsCap_apply {E : Type*} (v₀ rhoHat : ℝ → E → ℝ)
    (t : ℝ) (e : E) (r : ℝ) :
    timeVaryingGreenshieldsCap v₀ rhoHat t e r = v₀ t e * r * (1 - r / rhoHat t e) := rfl

/-- Identification of `timeVaryingGreenshieldsCap` at frozen time `t` with `edgeGreenshieldsCap`. -/
theorem timeVaryingGreenshieldsCap_eq_edgeGreenshieldsCap {E : Type*} (v₀ rhoHat : ℝ → E → ℝ)
    (t : ℝ) (e : E) (r : ℝ) :
    timeVaryingGreenshieldsCap v₀ rhoHat t e r = edgeGreenshieldsCap (v₀ t e) (rhoHat t e) r := rfl

/-- Admissibility predicate for Problem 1 with time-varying fundamental diagram capacities
(`Remark 1`, `main.tex:341-343`). -/
def IsTimeVaryingProblem1Admissible {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (v₀ rhoHat : ℝ → E → ℝ) (ρ₀ ρ₁ : V → ℝ)
    (ρ : ℝ → V → ℝ) (m : ℝ → E → ℝ) : Prop :=
  Optimization.IsContinuousNetworkTraj tail head ρ₀ ρ₁ ρ m ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ρ t ∈ graphProbSpace V) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E,
      0 ≤ m t e ∧
        m t e ≤ timeVaryingGreenshieldsCap v₀ rhoHat t e (edgeMidpointDensity tail head ρ t e))

/-- Definitional unfolding of `IsTimeVaryingProblem1Admissible`. -/
theorem isTimeVaryingProblem1Admissible_def {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (v₀ rhoHat : ℝ → E → ℝ) (ρ₀ ρ₁ : V → ℝ)
    (ρ : ℝ → V → ℝ) (m : ℝ → E → ℝ) :
    IsTimeVaryingProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ ρ m =
      (Optimization.IsContinuousNetworkTraj tail head ρ₀ ρ₁ ρ m ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ρ t ∈ graphProbSpace V) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E,
          0 ≤ m t e ∧
            m t e ≤
              timeVaryingGreenshieldsCap v₀ rhoHat t e (edgeMidpointDensity tail head ρ t e))) :=
  rfl

/-- Characterization of `IsTimeVaryingProblem1Admissible`. -/
@[simp, grind =]
theorem isTimeVaryingProblem1Admissible_iff {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] (tail head : E → V) (v₀ rhoHat : ℝ → E → ℝ) (ρ₀ ρ₁ : V → ℝ)
    (ρ : ℝ → V → ℝ) (m : ℝ → E → ℝ) :
    IsTimeVaryingProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ ρ m ↔
      Optimization.IsContinuousNetworkTraj tail head ρ₀ ρ₁ ρ m ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ρ t ∈ graphProbSpace V) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E,
          0 ≤ m t e ∧
            m t e ≤
              timeVaryingGreenshieldsCap v₀ rhoHat t e (edgeMidpointDensity tail head ρ t e)) :=
  Iff.rfl

/-- Equivalence between `IsTimeVaryingProblem1Admissible` and
`Optimization.AdmissibleContinuousFlows` whenever $\rho_0 \in \mathcal{P}(\mathcal{G})$. -/
theorem isTimeVaryingProblem1Admissible_iff_admissibleContinuousFlows {V E : Type*} [Fintype V]
    [Fintype E] [DecidableEq V] (tail head : E → V) (v₀ rhoHat : ℝ → E → ℝ) {ρ₀ ρ₁ : V → ℝ}
    (hρ₀ : ρ₀ ∈ graphProbSpace V) (ρ : ℝ → V → ℝ) (m : ℝ → E → ℝ) :
    IsTimeVaryingProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ ρ m ↔
      (ρ, m) ∈ Optimization.AdmissibleContinuousFlows tail head
        (timeVaryingGreenshieldsCap v₀ rhoHat) ρ₀ ρ₁ := by
  rw [isTimeVaryingProblem1Admissible_iff, Optimization.mem_admissibleContinuousFlows_iff]
  constructor
  · rintro ⟨htraj, hprob, hfd⟩
    exact ⟨htraj, fun t ht v ↦ (hprob t ht).1 v, fun t ht e ↦ (hfd t ht e).1,
      fun t ht e ↦ (hfd t ht e).2⟩
  · rintro ⟨htraj, hρ_nn, hm_nn, hcap⟩
    refine ⟨htraj, fun t ht ↦ ?_, fun t ht e ↦ ⟨hm_nn t ht e, hcap t ht e⟩⟩
    rw [mem_graphProbSpace_iff]
    exact ⟨hρ_nn t ht, (htraj.sum_eq ht).trans hρ₀.2⟩

/-- Global minimizer of Problem 1 with time-varying fundamental diagram capacities. -/
def IsTimeVaryingProblem1Minimizer {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (v₀ rhoHat : ℝ → E → ℝ) (ρ₀ ρ₁ : V → ℝ)
    (ρ : ℝ → V → ℝ) (m : ℝ → E → ℝ) : Prop :=
  IsTimeVaryingProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ ρ m ∧
    ∀ ρ' m', IsTimeVaryingProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ ρ' m' →
      Optimization.continuousNetworkAction tail head ρ m ≤
        Optimization.continuousNetworkAction tail head ρ' m'

/-- Definitional unfolding of `IsTimeVaryingProblem1Minimizer`. -/
theorem isTimeVaryingProblem1Minimizer_def {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (v₀ rhoHat : ℝ → E → ℝ) (ρ₀ ρ₁ : V → ℝ)
    (ρ : ℝ → V → ℝ) (m : ℝ → E → ℝ) :
    IsTimeVaryingProblem1Minimizer tail head v₀ rhoHat ρ₀ ρ₁ ρ m =
      (IsTimeVaryingProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ ρ m ∧
        ∀ ρ' m', IsTimeVaryingProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ ρ' m' →
          Optimization.continuousNetworkAction tail head ρ m ≤
            Optimization.continuousNetworkAction tail head ρ' m') := rfl

/-- Characterization of `IsTimeVaryingProblem1Minimizer`. -/
@[simp, grind =]
theorem isTimeVaryingProblem1Minimizer_iff {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (v₀ rhoHat : ℝ → E → ℝ) (ρ₀ ρ₁ : V → ℝ)
    (ρ : ℝ → V → ℝ) (m : ℝ → E → ℝ) :
    IsTimeVaryingProblem1Minimizer tail head v₀ rhoHat ρ₀ ρ₁ ρ m ↔
      IsTimeVaryingProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ ρ m ∧
        ∀ ρ' m', IsTimeVaryingProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ ρ' m' →
          Optimization.continuousNetworkAction tail head ρ m ≤
            Optimization.continuousNetworkAction tail head ρ' m' :=
  Iff.rfl

/-- Finite-action global minimizer of Problem 1 with time-varying fundamental diagram capacities. -/
def IsTimeVaryingProblem1FiniteMinimizer {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (v₀ rhoHat : ℝ → E → ℝ) (ρ₀ ρ₁ : V → ℝ)
    (ρ : ℝ → V → ℝ) (m : ℝ → E → ℝ) : Prop :=
  IsTimeVaryingProblem1Minimizer tail head v₀ rhoHat ρ₀ ρ₁ ρ m ∧
    Optimization.continuousNetworkAction tail head ρ m < ⊤

/-- Definitional unfolding of `IsTimeVaryingProblem1FiniteMinimizer`. -/
theorem isTimeVaryingProblem1FiniteMinimizer_def {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] (tail head : E → V) (v₀ rhoHat : ℝ → E → ℝ) (ρ₀ ρ₁ : V → ℝ)
    (ρ : ℝ → V → ℝ) (m : ℝ → E → ℝ) :
    IsTimeVaryingProblem1FiniteMinimizer tail head v₀ rhoHat ρ₀ ρ₁ ρ m =
      (IsTimeVaryingProblem1Minimizer tail head v₀ rhoHat ρ₀ ρ₁ ρ m ∧
        Optimization.continuousNetworkAction tail head ρ m < ⊤) := rfl

/-- Characterization of `IsTimeVaryingProblem1FiniteMinimizer`. -/
@[simp, grind =]
theorem isTimeVaryingProblem1FiniteMinimizer_iff {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] (tail head : E → V) (v₀ rhoHat : ℝ → E → ℝ) (ρ₀ ρ₁ : V → ℝ)
    (ρ : ℝ → V → ℝ) (m : ℝ → E → ℝ) :
    IsTimeVaryingProblem1FiniteMinimizer tail head v₀ rhoHat ρ₀ ρ₁ ρ m ↔
      IsTimeVaryingProblem1Minimizer tail head v₀ rhoHat ρ₀ ρ₁ ρ m ∧
        Optimization.continuousNetworkAction tail head ρ m < ⊤ :=
  Iff.rfl

/-- Existence of a finite-action minimizer for Problem 1 with bounded measurable time-varying
free-flow speeds $v_0^e(t) \ge 0$ and jam densities $\hat{\rho}^e(t) > 0$ (`Remark 1`,
`main.tex:335-345`). -/
theorem exists_timeVaryingProblem1Minimizer {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) {v₀ rhoHat : ℝ → E → ℝ}
    (hv₀_meas :
      ∀ e : E, AEStronglyMeasurable (fun t ↦ v₀ t e) (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hrhoHat_meas : ∀ e : E,
      AEStronglyMeasurable (fun t ↦ rhoHat t e) (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hv₀_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, 0 ≤ v₀ t e)
    (hrhoHat_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, 0 < rhoHat t e)
    (hv₀_bdd : ∃ M_v : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, v₀ t e ≤ M_v)
    (hrhoHat_bdd : ∃ M_r : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, rhoHat t e ≤ M_r)
    {ρ₀ ρ₁ : V → ℝ} (hρ₀ : ρ₀ ∈ graphProbSpace V)
    (hne : ∃ p₀ : (ℝ → V → ℝ) × (ℝ → E → ℝ),
      IsTimeVaryingProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ p₀.1 p₀.2 ∧
        Optimization.continuousNetworkAction tail head p₀.1 p₀.2 < ⊤) :
    ∃ pStar : (ℝ → V → ℝ) × (ℝ → E → ℝ),
      IsTimeVaryingProblem1FiniteMinimizer tail head v₀ rhoHat ρ₀ ρ₁ pStar.1 pStar.2 := by
  let Q := timeVaryingGreenshieldsCap v₀ rhoHat
  have hQ_meas : ∀ e : E, ∀ r ≥ 0,
      AEStronglyMeasurable (fun t ↦ Q t e r) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := fun e r _ ↦
    ((hv₀_meas e).mul_const r).mul
      ((aestronglyMeasurable_const (b := (1 : ℝ))).sub
        ((hrhoHat_meas e).aemeasurable.inv.aestronglyMeasurable.const_mul r))
  have hQ_bdd : ∃ M_Q : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, ∀ r ≥ 0, Q t e r ≤ M_Q := by
    obtain ⟨M_v, hM_v⟩ := hv₀_bdd
    obtain ⟨M_r, hM_r⟩ := hrhoHat_bdd
    refine ⟨max M_v 0 * max M_r 0 / 4, fun t ht e r _ ↦ ?_⟩
    exact (edgeGreenshieldsCap_le_max (hv₀_nn t ht e) (hrhoHat_pos t ht e) r).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul ((hM_v t ht e).trans (le_max_left _ _))
          ((hM_r t ht e).trans (le_max_left _ _))
          (hrhoHat_pos t ht e).le (le_max_right _ _)) (by norm_num))
  obtain ⟨p₀, hp₀_adm, hp₀_lt⟩ := hne
  have hiff := @isTimeVaryingProblem1Admissible_iff_admissibleContinuousFlows
    _ _ _ _ _ tail head v₀ rhoHat ρ₀ ρ₁ hρ₀
  obtain ⟨pStar, hpStar_mem, hpStar_min, hpStar_lt⟩ :=
    Optimization.exists_isMinOn_continuousNetworkAction tail head Q hQ_meas
      (fun t _ e ↦ continuousOn_edgeGreenshieldsCap (v₀ t e) (rhoHat t e))
      hQ_bdd (fun t ht e ↦ concaveOn_edgeGreenshieldsCap (hv₀_nn t ht e) (hrhoHat_pos t ht e))
      ρ₀ ρ₁ ⟨p₀, (hiff p₀.1 p₀.2).mp hp₀_adm, hp₀_lt⟩
  exact ⟨pStar, ⟨(hiff pStar.1 pStar.2).mpr hpStar_mem,
    fun ρ' m' hadm' ↦ hpStar_min ((hiff ρ' m').mp hadm')⟩, hpStar_lt⟩

/-- **Remark 1 (`main.tex:344-345`)**: Uniqueness of finite-action minimizers for Problem 1 with
time-varying Greenshields capacities. -/
theorem unique_timeVaryingProblem1Minimizer {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] (tail head : E → V) (v₀ rhoHat : ℝ → E → ℝ)
    (hv₀_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, 0 ≤ v₀ t e)
    (hrhoHat_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, 0 < rhoHat t e)
    {ρ₀ ρ₁ : V → ℝ} (hρ₀ : ρ₀ ∈ graphProbSpace V)
    {ρA ρB : ℝ → V → ℝ} {mA mB : ℝ → E → ℝ}
    (hA : IsTimeVaryingProblem1FiniteMinimizer tail head v₀ rhoHat ρ₀ ρ₁ ρA mA)
    (hB : IsTimeVaryingProblem1Minimizer tail head v₀ rhoHat ρ₀ ρ₁ ρB mB) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ρA t = ρB t) ∧
      mA =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] mB := by
  let Q := timeVaryingGreenshieldsCap v₀ rhoHat
  have hiff := @isTimeVaryingProblem1Admissible_iff_admissibleContinuousFlows
    _ _ _ _ _ tail head v₀ rhoHat ρ₀ ρ₁ hρ₀
  exact Optimization.unique_isMinOn_continuousNetworkAction tail head Q
    (fun t ht e ↦ concaveOn_edgeGreenshieldsCap (hv₀_nn t ht e) (hrhoHat_pos t ht e))
    ρ₀ ρ₁ hρ₀.1 ((hiff ρA mA).mp hA.1.1) ((hiff ρB mB).mp hB.1)
    (fun q hq ↦ hA.1.2 q.1 q.2 ((hiff q.1 q.2).mpr hq))
    (fun q hq ↦ hB.2 q.1 q.2 ((hiff q.1 q.2).mpr hq)) hA.2

/-! ### Section 3.5: Section 5.1 Line Network Benchmark Instantiation -/

/-- Tail incidence map of the bidirectional line network on `n` vertices (`Fin n`) with
`2 * (n - 1)` directed edges: even indices `2 * i` orient `i → i + 1` and odd indices `2 * i + 1`
orient `i + 1 → i` (`main.tex:476-484`). -/
def directedLineTail (n : ℕ) (e : Fin (2 * (n - 1))) : Fin n :=
  if e.1 % 2 = 0 then ⟨e.1 / 2, by omega⟩ else ⟨e.1 / 2 + 1, by omega⟩

/-- Definitional unfolding of `directedLineTail`. -/
theorem directedLineTail_def (n : ℕ) (e : Fin (2 * (n - 1))) :
    directedLineTail n e =
      if e.1 % 2 = 0 then ⟨e.1 / 2, by omega⟩ else ⟨e.1 / 2 + 1, by omega⟩ := rfl

/-- Pointwise evaluation of `directedLineTail`. -/
@[simp, grind =]
theorem directedLineTail_apply (n : ℕ) (e : Fin (2 * (n - 1))) :
    directedLineTail n e =
      if e.1 % 2 = 0 then ⟨e.1 / 2, by omega⟩ else ⟨e.1 / 2 + 1, by omega⟩ := rfl

/-- Head incidence map of the bidirectional line network on `n` vertices (`Fin n`) with
`2 * (n - 1)` directed edges (`main.tex:476-484`). -/
def directedLineHead (n : ℕ) (e : Fin (2 * (n - 1))) : Fin n :=
  if e.1 % 2 = 0 then ⟨e.1 / 2 + 1, by omega⟩ else ⟨e.1 / 2, by omega⟩

/-- Definitional unfolding of `directedLineHead`. -/
theorem directedLineHead_def (n : ℕ) (e : Fin (2 * (n - 1))) :
    directedLineHead n e =
      if e.1 % 2 = 0 then ⟨e.1 / 2 + 1, by omega⟩ else ⟨e.1 / 2, by omega⟩ := rfl

/-- Pointwise evaluation of `directedLineHead`. -/
@[simp, grind =]
theorem directedLineHead_apply (n : ℕ) (e : Fin (2 * (n - 1))) :
    directedLineHead n e =
      if e.1 % 2 = 0 then ⟨e.1 / 2 + 1, by omega⟩ else ⟨e.1 / 2, by omega⟩ := rfl

/-- Adjacent vertices `i` and `i + 1` in the `n`-node bidirectional line network are adjacent in
`Optimization.underlyingSimpleGraph`. -/
theorem directedLine_adj (n i : ℕ) (hi : i + 1 < n) :
    (Optimization.underlyingSimpleGraph (directedLineTail n) (directedLineHead n)).Adj
      ⟨i, by omega⟩ ⟨i + 1, hi⟩ := by
  refine ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
    ⟨2 * i, by omega⟩, Or.inl ⟨?_, ?_⟩⟩
  · ext; simp [directedLineTail_apply]
  · ext; simp [directedLineHead_apply]

/-- Connectivity of the `n`-node bidirectional line network for every `n ≥ 1`. -/
theorem connected_directedLine (n : ℕ) (hn : 1 ≤ n) :
    (Optimization.underlyingSimpleGraph (directedLineTail n) (directedLineHead n)).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨0, by omega⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  induction k with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ m ih => exact (ih (by omega)).trans (directedLine_adj n m hk).reachable

/-- Connectivity of the 30-node directed line network used in Section 5.1 (`main.tex:477`). -/
theorem connected_directedLine30 :
    (Optimization.underlyingSimpleGraph (directedLineTail 30) (directedLineHead 30)).Connected :=
  connected_directedLine 30 (by norm_num)

/-- Section 5.1 Greenshields peak capacity `0.1125` attained at $v_0 = 3$, $\hat{\rho} = 0.15$,
and midpoint density $\hat{\rho} / 2 = 0.075$ (`main.tex:477, 482`). -/
theorem section51_peak_capacity :
    edgeGreenshieldsCap 3 0.15 (0.15 / 2) = 0.1125 := by
  rw [edgeGreenshieldsCap_def]
  norm_num

private def section51Rho0 (i : Fin 30) : ℝ :=
  if i.1 = 0 then (3 : ℝ) / 60 else if i.1 = 1 then (1 : ℝ) / 60 else (2 : ℝ) / 60

private def section51Rho1 (i : Fin 30) : ℝ :=
  if i.1 = 0 then (1 : ℝ) / 60 else if i.1 = 1 then (3 : ℝ) / 60 else (2 : ℝ) / 60

/-- Joint non-vacuity of Problem 1 on the Section 5.1 30-node bidirectional line network with
$v_0 = 3$ and $\hat{\rho} = 0.15$: transferring mass from node `0` to node `1` along edge `0`
yields an explicit finite-action admissible flow and guarantees the existence of a unique
finite-action global minimizer. -/
theorem exists_section51_line_admissible_and_minimizer :
    let v₀ : Fin (2 * (30 - 1)) → ℝ := fun _ ↦ 3
    let rhoHat : Fin (2 * (30 - 1)) → ℝ := fun _ ↦ 0.15
    let ρ₀ : Fin 30 → ℝ := fun i ↦
      if i.1 = 0 then (3 : ℝ) / 60 else if i.1 = 1 then (1 : ℝ) / 60 else (2 : ℝ) / 60
    let ρ₁ : Fin 30 → ℝ := fun i ↦
      if i.1 = 0 then (1 : ℝ) / 60 else if i.1 = 1 then (3 : ℝ) / 60 else (2 : ℝ) / 60
    ρ₀ ∈ graphProbSpace (Fin 30) ∧
      ρ₁ ∈ graphProbSpace (Fin 30) ∧
      (∃ ρ m, IsProblem1Admissible (directedLineTail 30) (directedLineHead 30)
        v₀ rhoHat ρ₀ ρ₁ ρ m) ∧
      ∃ pStar : (ℝ → Fin 30 → ℝ) × (ℝ → Fin (2 * (30 - 1)) → ℝ),
        IsProblem1FiniteMinimizer (directedLineTail 30) (directedLineHead 30)
          v₀ rhoHat ρ₀ ρ₁ pStar.1 pStar.2 := by
  change section51Rho0 ∈ graphProbSpace (Fin 30) ∧
    section51Rho1 ∈ graphProbSpace (Fin 30) ∧
    (∃ ρ m, IsProblem1Admissible (directedLineTail 30) (directedLineHead 30)
      (fun _ ↦ 3) (fun _ ↦ 0.15) section51Rho0 section51Rho1 ρ m) ∧
    ∃ pStar : (ℝ → Fin 30 → ℝ) × (ℝ → Fin (2 * (30 - 1)) → ℝ),
      IsProblem1FiniteMinimizer (directedLineTail 30) (directedLineHead 30)
        (fun _ ↦ 3) (fun _ ↦ 0.15) section51Rho0 section51Rho1 pStar.1 pStar.2
  have hρ₀_mem : section51Rho0 ∈ graphProbSpace (Fin 30) :=
    ⟨fun i ↦ by dsimp only [section51Rho0]; split_ifs <;> norm_num,
     by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, section51Rho0]; norm_num⟩
  have hρ₁_mem : section51Rho1 ∈ graphProbSpace (Fin 30) :=
    ⟨fun i ↦ by dsimp only [section51Rho1]; split_ifs <;> norm_num,
     by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, section51Rho1]; norm_num⟩
  let ρ : ℝ → Fin 30 → ℝ := fun t ↦ (1 - t) • section51Rho0 + t • section51Rho1
  let m : ℝ → Fin (2 * (30 - 1)) → ℝ := fun _ e ↦ if e.1 = 0 then (2 : ℝ) / 60 else 0
  have htraj : Optimization.IsContinuousNetworkTraj
      (directedLineTail 30) (directedLineHead 30) section51Rho0 section51Rho1 ρ m := by
    refine Optimization.IsContinuousNetworkTraj.of_continuousOn_hasDerivAt
      (by ext i; simp [ρ]) (by ext i; simp [ρ]) continuousOn_const fun i t _ ↦ ?_
    have hdiv :
        Optimization.networkDivergence (directedLineTail 30) (directedLineHead 30) (m t) i =
          section51Rho1 i - section51Rho0 i := by
      simp only [Optimization.networkDivergence_apply, Finset.sum_filter]
      have hsum_head :
          (∑ e : Fin (2 * (30 - 1)), if directedLineHead 30 e = i then m t e else 0) =
            if i.1 = 1 then (2 : ℝ) / 60 else 0 := by
        rw [← Finset.add_sum_erase Finset.univ _
          (Finset.mem_univ (⟨0, by decide⟩ : Fin (2 * (30 - 1))))]
        have hrest :
            (∑ e ∈ Finset.univ.erase (⟨0, by decide⟩ : Fin (2 * (30 - 1))),
              if directedLineHead 30 e = i then m t e else 0) = 0 :=
          Finset.sum_eq_zero fun e he ↦ by
            have he0 : e.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp he).1 (Fin.ext h)
            have hm0 : m t e = 0 := by dsimp only [m]; split_ifs <;> first | contradiction | rfl
            simp [hm0]
        rw [hrest, add_zero]
        by_cases hi1 : i.1 = 1
        · have hi_eq : i = ⟨1, by decide⟩ := Fin.ext hi1
          subst hi_eq
          simp [directedLineHead_apply, m]
        · have hi_ne : ¬((1 : Fin 30) = i) := fun h ↦ hi1 (congrArg Fin.val h).symm
          simp [directedLineHead_apply, m, hi1, hi_ne]
      have hsum_tail :
          (∑ e : Fin (2 * (30 - 1)), if directedLineTail 30 e = i then m t e else 0) =
            if i.1 = 0 then (2 : ℝ) / 60 else 0 := by
        rw [← Finset.add_sum_erase Finset.univ _
          (Finset.mem_univ (⟨0, by decide⟩ : Fin (2 * (30 - 1))))]
        have hrest :
            (∑ e ∈ Finset.univ.erase (⟨0, by decide⟩ : Fin (2 * (30 - 1))),
              if directedLineTail 30 e = i then m t e else 0) = 0 :=
          Finset.sum_eq_zero fun e he ↦ by
            have he0 : e.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp he).1 (Fin.ext h)
            have hm0 : m t e = 0 := by dsimp only [m]; split_ifs <;> first | contradiction | rfl
            simp [hm0]
        rw [hrest, add_zero]
        by_cases hi0 : i.1 = 0
        · have hi_eq : i = ⟨0, by decide⟩ := Fin.ext hi0
          subst hi_eq
          simp [directedLineTail_apply, m]
        · have hi_ne : ¬((0 : Fin 30) = i) := fun h ↦ hi0 (congrArg Fin.val h).symm
          simp [directedLineTail_apply, m, hi0, hi_ne]
      rw [hsum_head, hsum_tail]
      dsimp only [section51Rho0, section51Rho1]
      split_ifs <;> first | omega | norm_num
    rw [hdiv]
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by simp)
    exact ((h1.mul_const (section51Rho0 i)).add
      ((hasDerivAt_id t).mul_const (section51Rho1 i))).congr_deriv (by ring)
  have hρ_prob : ∀ t ∈ Set.Icc (0 : ℝ) 1, ρ t ∈ graphProbSpace (Fin 30) := fun t ht ↦
    (convex_graphProbSpace (Fin 30)) hρ₀_mem hρ₁_mem (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hρ_bounds : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin 30,
      (1 : ℝ) / 60 ≤ ρ t i ∧ ρ t i ≤ (3 : ℝ) / 60 := fun t ht i ↦ by
    have h0_lo : (1 : ℝ) / 60 ≤ section51Rho0 i := by
      dsimp only [section51Rho0]; split_ifs <;> norm_num
    have h0_hi : section51Rho0 i ≤ (3 : ℝ) / 60 := by
      dsimp only [section51Rho0]; split_ifs <;> norm_num
    have h1_lo : (1 : ℝ) / 60 ≤ section51Rho1 i := by
      dsimp only [section51Rho1]; split_ifs <;> norm_num
    have h1_hi : section51Rho1 i ≤ (3 : ℝ) / 60 := by
      dsimp only [section51Rho1]; split_ifs <;> norm_num
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have ht0 : 0 ≤ t := ht.1
    simp only [ρ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> nlinarith
  have hfd : IsEdgeFDFeasible (directedLineTail 30) (directedLineHead 30)
      (fun _ ↦ 3) (fun _ ↦ 0.15) ρ m := by
    intro t ht e
    refine ⟨by dsimp only [m]; split_ifs <;> norm_num, ?_⟩
    by_cases he0 : e.1 = 0
    · have htail_e : directedLineTail 30 e = ⟨0, by decide⟩ := by
        ext; simp [directedLineTail_apply, he0]
      have hhead_e : directedLineHead 30 e = ⟨1, by decide⟩ := by
        ext; simp [directedLineHead_apply, he0]
      have hmid : edgeMidpointDensity (directedLineTail 30) (directedLineHead 30) ρ t e =
          (2 : ℝ) / 60 := by
        rw [edgeMidpointDensity_apply, htail_e, hhead_e]
        simp only [ρ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, section51Rho0, section51Rho1]
        norm_num; ring
      have hm_val : m t e = (2 : ℝ) / 60 := by
        dsimp only [m]; split_ifs; rfl
      rw [hmid, edgeGreenshieldsCap_def, hm_val]
      norm_num
    · have hm0 : m t e = 0 := by dsimp only [m]; split_ifs; rfl
      rw [hm0, edgeGreenshieldsCap_nonneg_iff (by norm_num) (by norm_num)]
      have ht_b := hρ_bounds t ht (directedLineTail 30 e)
      have hh_b := hρ_bounds t ht (directedLineHead 30 e)
      rw [edgeMidpointDensity_apply]
      constructor <;> linarith
  have hadm : IsProblem1Admissible (directedLineTail 30) (directedLineHead 30)
      (fun _ ↦ 3) (fun _ ↦ 0.15) section51Rho0 section51Rho1 ρ m := ⟨htraj, hρ_prob, hfd⟩
  have hfin : Optimization.continuousNetworkAction
      (directedLineTail 30) (directedLineHead 30) ρ m < ⊤ := by
    rw [Optimization.continuousNetworkAction_def]
    let C : ℝ := realContinuousGraphKineticEnergy (directedLineTail 30) (directedLineHead 30)
      (fun _ ↦ (1 : ℝ) / 60) (m 0)
    have hle : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        Optimization.networkKineticEnergy (directedLineTail 30) (directedLineHead 30) (ρ t) (m t) ≤
          ENNReal.ofReal C := fun t ht ↦ by
      have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      rw [← continuousGraphKineticEnergy_def,
        continuousGraphKineticEnergy_of_pos (directedLineTail 30) (directedLineHead 30)
          (fun i ↦ lt_of_lt_of_le (by norm_num) (hρ_bounds t ht_cc i).1)]
      refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun e _ ↦ ?_)
      have ht_pos : (0 : ℝ) < (1 : ℝ) / 60 := by norm_num
      exact mul_le_mul_of_nonneg_left
        (add_le_add (one_div_le_one_div_of_le ht_pos (hρ_bounds t ht_cc (directedLineTail 30 e)).1)
          (one_div_le_one_div_of_le ht_pos (hρ_bounds t ht_cc (directedLineHead 30 e)).1))
        (by positivity)
    calc
      ∫⁻ t in Set.Ioc (0 : ℝ) 1,
          Optimization.networkKineticEnergy (directedLineTail 30) (directedLineHead 30) (ρ t) (m t)
          ≤ ∫⁻ _t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal C :=
            setLIntegral_mono' measurableSet_Ioc hle
      _ = ENNReal.ofReal C * volume (Set.Ioc (0 : ℝ) 1) := setLIntegral_const _ _
      _ = ENNReal.ofReal C := by simp [Real.volume_Ioc]
      _ < ⊤ := ENNReal.ofReal_lt_top
  exact ⟨hρ₀_mem, hρ₁_mem, ⟨ρ, m, hadm⟩,
    exists_problem1FiniteMinimizer (directedLineTail 30) (directedLineHead 30)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hρ₀_mem ⟨(ρ, m), hadm, hfin⟩⟩

end Papers.arxiv_2511_00500
