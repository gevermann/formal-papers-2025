module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parth Brahmbhatt, David L. Cole, Victor M.
   Zavala, Styliani Avraamidou, "Benders Decomposition using Graph Modeling and Multi-Parametric
   Programming", arXiv:2508.01100, https://arxiv.org/abs/2508.01100. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_01100.CutEquivalence
public import PaperLib.Optimization.StochasticProgramming.Basic
public import PaperLib.Optimization.StochasticProgramming.Recourse

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stochastic Capacity-Expansion Model and OptiGraph Equivalence (`arXiv:2508.01100`, Section 3)

Formalization of the two-stage stochastic capacity-expansion MILP (`eq:orig`, `eq:V_def`),
multi-cut and single-cut Benders master formulations (`eq:master`), single-period scenario
recourse subproblems (`eq:subproblem_kt`), temporal separability, relatively complete recourse via
`PaperLib.Optimization.StochasticProgramming.Recourse`, mp-LP subproblem embedding, and the
OptiGraph equivalence theorem (`toCaseStudyOptiGraph_optVal_eq`, Fig. `\ref{fig:graph_case_study}`).

## Main declarations

- `CapacityExpansionModel`, `prevCumCap`, `CapacityExpansionModel.IsMasterFeasible`,
  `CapacityExpansionModel.firstStageCost`, `CapacityExpansionModel.twoStageObj`,
  `CapacityExpansionModel.twoStageObj_eq_twoStageObjective`: two-stage stochastic MILP (`eq:orig`).
- `CapacityExpansionModel.IsFullRecourseFeasible`, `CapacityExpansionModel.fullRecourseVal`,
  `CapacityExpansionModel.IsPeriodRecourseFeasible`, `CapacityExpansionModel.periodRecourseVal`,
  `CapacityExpansionModel.fullRecourseVal_eq_sum_periodRecourseVal`: consistent recourse model,
  lower boundedness, and temporal separability.
- `CapacityExpansionModel.periodRecourseW`, `CapacityExpansionModel.periodRecourseT`,
  `CapacityExpansionModel.periodRecourseVal_eq_recourseValue`,
  `CapacityExpansionModel.hasRelativelyCompleteRecourse_period`: canonical bridges to
  `Optimization.recourseValue` and `Optimization.HasRelativelyCompleteRecourse`.
- `CapacityExpansionModel.caseStudy_singleCut_le_multiCut_le_trueObj`,
  `CapacityExpansionModel.toPeriodScenarioSubproblem`,
  `CapacityExpansionModel.toPeriodScenarioSubproblem_valueFun_eq`,
  `CapacityExpansionModel.caseStudy_mpCut_equivalence`: multi-cut dominance on
  `IsMasterFeasible`/`periodRecourseVal`/`fullRecourseVal`/`twoStageObj` and mp-LP cut
  equivalence.
- `CapacityExpansionModel.toCaseStudyOptiGraph`,
  `CapacityExpansionModel.toCaseStudyOptiGraph_dependsOnlyOnEdgeNodes`,
  `CapacityExpansionModel.toCaseStudyOptiGraph_isFeasible_iff`,
  `CapacityExpansionModel.toCaseStudyOptiGraph_obj_eq`,
  `CapacityExpansionModel.toCaseStudyOptiGraph_optVal_eq`: OptiGraph representation and exact
  objective/optimal-value equivalence (Figure `\ref{fig:graph_case_study}`).

## Source correspondence

- `main.tex` (`arXiv:2508.01100`), Section 3.1 (`\eqref{eq:orig}`,
  `\eqref{eq:V_def}`), Section 3.2 (`\eqref{eq:master}`, `\eqref{eq:subproblem_kt}`), and
  Section 3.4 (Figure `\ref{fig:graph_case_study}`). See `CapacityExpansionCaseStudy.lean` for the
  Tables 1–3 parameterization, Erratum 3 counterexample, and concrete non-vacuity witness.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2508_01100

/-! ### 1. Capacity-Expansion Model and First-Stage Master Problem (`eq:orig`) -/

section CapacityExpansionSection

/-- Two-stage stochastic capacity-expansion model (`eq:orig`, `eq:V_def`, `eq:subproblem_kt`)
over processes `P`, chemicals `J`, scenarios `K`, and discrete planning periods `Fin T`. -/
structure CapacityExpansionModel (P J K : Type*) (T : ℕ) where
  /-- Capital variable expansion cost `α_{pt}`. -/
  alpha : P → Fin T → ℝ
  /-- Fixed binary expansion cost `β_{pt}`. -/
  beta : P → Fin T → ℝ
  /-- Lower per-period expansion bound `E_{pt}^L`. -/
  E_L : P → Fin T → ℝ
  /-- Upper per-period expansion bound `E_{pt}^U`. -/
  E_U : P → Fin T → ℝ
  /-- Upper cumulative capacity bound `Q_{pt}^U`. -/
  Q_U : P → Fin T → ℝ
  /-- Initial pre-horizon cumulative capacity `q_{p,0}`. -/
  q0 : P → ℝ
  /-- Variable operating cost `σ_{pt}`. -/
  sigma : P → Fin T → ℝ
  /-- Stoichiometric yield coefficient `μ_{jp}`. -/
  mu : J → P → ℝ
  /-- Stoichiometric consumption coefficient `η_{jp}`. -/
  eta : J → P → ℝ
  /-- Scenario probability weights `π_k`. -/
  pi : K → ℝ
  /-- Chemical availability `A_{jt}^k`. -/
  A : K → J → Fin T → ℝ
  /-- Chemical demand `D_{jt}^k`. -/
  D : K → J → Fin T → ℝ
  /-- Chemical selling price `γ_{jt}^k`. -/
  gamma : K → J → Fin T → ℝ
  /-- Chemical purchase price `φ_{jt}^k`. -/
  phi : K → J → Fin T → ℝ

/-- Previous-period cumulative capacity `q_{p,t-1}`, guarded at `t = 0` by initial `q0 p`. -/
def prevCumCap {P : Type*} {T : ℕ} (q0 : P → ℝ) (q : P → Fin T → ℝ) (p : P) (t : Fin T) : ℝ :=
  if _h : 0 < t.1 then q p ⟨t.1 - 1, by omega⟩ else q0 p

@[simp]
theorem prevCumCap_zero {P : Type*} {T : ℕ} (q0 : P → ℝ) (q : P → Fin (T + 1) → ℝ) (p : P) :
    prevCumCap q0 q p 0 = q0 p := by
  simp [prevCumCap]

@[simp]
theorem prevCumCap_succ {P : Type*} {T : ℕ} (q0 : P → ℝ) (q : P → Fin (T + 1) → ℝ)
    (p : P) (t : Fin T) :
    prevCumCap q0 q p t.succ = q p t.castSucc := by
  simp [prevCumCap]
  rfl

/-- Componentwise expansion of `prevCumCap`. -/
theorem prevCumCap_apply {P : Type*} {T : ℕ} (q0 : P → ℝ) (q : P → Fin T → ℝ)
    (p : P) (t : Fin T) :
    prevCumCap q0 q p t = if 0 < t.1 then q p ⟨t.1 - 1, by omega⟩ else q0 p := rfl

namespace CapacityExpansionModel

variable {P J K : Type*} {T : ℕ}

/-- First-stage MILP feasibility of `(x, y, q)` (`eq:orig_cap`–`eq: orig_Binary_vars`). -/
def IsMasterFeasible (M : CapacityExpansionModel P J K T)
    (x y q : P → Fin T → ℝ) : Prop :=
  ∀ p : P, ∀ t : Fin T,
    (y p t = 0 ∨ y p t = 1) ∧
    M.E_L p t * y p t ≤ x p t ∧ x p t ≤ M.E_U p t * y p t ∧
    0 ≤ q p t ∧ q p t ≤ M.Q_U p t ∧
    q p t - prevCumCap M.q0 q p t - x p t = 0 ∧
    0 ≤ x p t

lemma isMasterFeasible_def (M : CapacityExpansionModel P J K T)
    (x y q : P → Fin T → ℝ) :
    M.IsMasterFeasible x y q =
      (∀ p : P, ∀ t : Fin T,
        (y p t = 0 ∨ y p t = 1) ∧
        M.E_L p t * y p t ≤ x p t ∧ x p t ≤ M.E_U p t * y p t ∧
        0 ≤ q p t ∧ q p t ≤ M.Q_U p t ∧
        q p t - prevCumCap M.q0 q p t - x p t = 0 ∧
        0 ≤ x p t) := rfl

@[simp, grind =]
theorem isMasterFeasible_iff {M : CapacityExpansionModel P J K T}
    {x y q : P → Fin T → ℝ} :
    M.IsMasterFeasible x y q ↔
      ∀ p : P, ∀ t : Fin T,
        (y p t = 0 ∨ y p t = 1) ∧
        M.E_L p t * y p t ≤ x p t ∧ x p t ≤ M.E_U p t * y p t ∧
        0 ≤ q p t ∧ q p t ≤ M.Q_U p t ∧
        q p t - prevCumCap M.q0 q p t - x p t = 0 ∧
        0 ≤ x p t := Iff.rfl

/-- First-stage expansion investment cost `∑_{p,t} (α_{pt} x_{pt} + β_{pt} y_{pt})`. -/
def firstStageCost [Fintype P] (M : CapacityExpansionModel P J K T)
    (x y : P → Fin T → ℝ) : ℝ :=
  ∑ p : P, ∑ t : Fin T, (M.alpha p t * x p t + M.beta p t * y p t)

lemma firstStageCost_def [Fintype P] (M : CapacityExpansionModel P J K T)
    (x y : P → Fin T → ℝ) :
    M.firstStageCost x y =
      ∑ p : P, ∑ t : Fin T, (M.alpha p t * x p t + M.beta p t * y p t) := rfl

@[simp, grind =]
theorem firstStageCost_apply [Fintype P] (M : CapacityExpansionModel P J K T)
    (x y : P → Fin T → ℝ) :
    M.firstStageCost x y =
      ∑ p : P, ∑ t : Fin T, (M.alpha p t * x p t + M.beta p t * y p t) := rfl

/-- Two-stage stochastic objective `M.firstStageCost x y + ∑ k, M.pi k * V k q`. -/
def twoStageObj [Fintype P] [Fintype K] (M : CapacityExpansionModel P J K T)
    (x y q : P → Fin T → ℝ) (V : K → (P → Fin T → ℝ) → ℝ) : ℝ :=
  M.firstStageCost x y + ∑ k : K, M.pi k * V k q

@[simp, grind =]
theorem twoStageObj_apply [Fintype P] [Fintype K] (M : CapacityExpansionModel P J K T)
    (x y q : P → Fin T → ℝ) (V : K → (P → Fin T → ℝ) → ℝ) :
    M.twoStageObj x y q V = M.firstStageCost x y + ∑ k : K, M.pi k * V k q := rfl

/-- Bridge from `M.twoStageObj` to canonical `Optimization.twoStageObjective`
(`PaperLib.Optimization.StochasticProgramming.Basic`). -/
theorem twoStageObj_eq_twoStageObjective [Fintype P] [Fintype K]
    (M : CapacityExpansionModel P J K T)
    (x y q : P → Fin T → ℝ) (V : K → (P → Fin T → ℝ) → ℝ) :
    M.twoStageObj x y q V =
      Optimization.twoStageObjective
        (fun d : (P → Fin T → ℝ) × (P → Fin T → ℝ) × (P → Fin T → ℝ) ↦
          M.firstStageCost d.1 d.2.1)
        M.pi (fun k d ↦ V k d.2.2) (x, y, q) := by
  rw [twoStageObj_apply, Optimization.twoStageObjective_apply]

/-! ### 2. Full-Horizon and Single-Period Recourse, Completeness & Temporal Separability -/

/-- Consistent full-horizon second-stage recourse feasibility (`eq:V_def` with corrected purchase
and sale bounds `b_{jt} ≤ A_{jt}^k`, `s_{jt} ≤ D_{jt}^k`). -/
def IsFullRecourseFeasible [Fintype P] (M : CapacityExpansionModel P J K T)
    (q : P → Fin T → ℝ) (k : K)
    (pVar : P → Fin T → ℝ) (b s : J → Fin T → ℝ) : Prop :=
  (∀ p t, 0 ≤ pVar p t ∧ pVar p t ≤ q p t) ∧
  (∀ j t, 0 ≤ b j t ∧ b j t ≤ M.A k j t) ∧
  (∀ j t, 0 ≤ s j t ∧ s j t ≤ M.D k j t) ∧
  (∀ j t, ∑ p : P, (M.mu j p - M.eta j p) * pVar p t + b j t - s j t = 0)

@[simp, grind =]
theorem isFullRecourseFeasible_iff [Fintype P] {M : CapacityExpansionModel P J K T}
    {q : P → Fin T → ℝ} {k : K} {pVar : P → Fin T → ℝ} {b s : J → Fin T → ℝ} :
    M.IsFullRecourseFeasible q k pVar b s ↔
      (∀ p t, 0 ≤ pVar p t ∧ pVar p t ≤ q p t) ∧
      (∀ j t, 0 ≤ b j t ∧ b j t ≤ M.A k j t) ∧
      (∀ j t, 0 ≤ s j t ∧ s j t ≤ M.D k j t) ∧
      (∀ j t, ∑ p : P, (M.mu j p - M.eta j p) * pVar p t + b j t - s j t = 0) := Iff.rfl

/-- Consistent full-horizon negative-profit recourse objective
`∑_t (∑_p σ_{pt} p_{pt} + ∑_j φ_{jt}^k b_{jt} - ∑_j γ_{jt}^k s_{jt})`. -/
def fullRecourseObj [Fintype P] [Fintype J] (M : CapacityExpansionModel P J K T)
    (k : K) (pVar : P → Fin T → ℝ) (b s : J → Fin T → ℝ) : ℝ :=
  ∑ t : Fin T,
    (∑ p : P, M.sigma p t * pVar p t +
      ∑ j : J, M.phi k j t * b j t -
      ∑ j : J, M.gamma k j t * s j t)

@[simp, grind =]
theorem fullRecourseObj_apply [Fintype P] [Fintype J] (M : CapacityExpansionModel P J K T)
    (k : K) (pVar : P → Fin T → ℝ) (b s : J → Fin T → ℝ) :
    M.fullRecourseObj k pVar b s =
      ∑ t : Fin T,
        (∑ p : P, M.sigma p t * pVar p t +
          ∑ j : J, M.phi k j t * b j t -
          ∑ j : J, M.gamma k j t * s j t) := rfl

/-- Full-horizon recourse value function `V(q, k)`. -/
noncomputable def fullRecourseVal [Fintype P] [Fintype J] (M : CapacityExpansionModel P J K T)
    (q : P → Fin T → ℝ) (k : K) : ℝ :=
  sInf ((fun v : (P → Fin T → ℝ) × (J → Fin T → ℝ) × (J → Fin T → ℝ) ↦
    M.fullRecourseObj k v.1 v.2.1 v.2.2) ''
      {v | M.IsFullRecourseFeasible q k v.1 v.2.1 v.2.2})

lemma fullRecourseVal_def [Fintype P] [Fintype J] (M : CapacityExpansionModel P J K T)
    (q : P → Fin T → ℝ) (k : K) :
    M.fullRecourseVal q k =
      sInf ((fun v : (P → Fin T → ℝ) × (J → Fin T → ℝ) × (J → Fin T → ℝ) ↦
        M.fullRecourseObj k v.1 v.2.1 v.2.2) ''
          {v | M.IsFullRecourseFeasible q k v.1 v.2.1 v.2.2}) := rfl

/-- Single-period `(k, t)` recourse feasibility (`eq:subproblem_kt` with consistent purchase/sale
bounds). -/
def IsPeriodRecourseFeasible [Fintype P] (M : CapacityExpansionModel P J K T)
    (qt : P → ℝ) (k : K) (t : Fin T)
    (pVar : P → ℝ) (b s : J → ℝ) : Prop :=
  (∀ p, 0 ≤ pVar p ∧ pVar p ≤ qt p) ∧
  (∀ j, 0 ≤ b j ∧ b j ≤ M.A k j t) ∧
  (∀ j, 0 ≤ s j ∧ s j ≤ M.D k j t) ∧
  (∀ j, ∑ p : P, (M.mu j p - M.eta j p) * pVar p + b j - s j = 0)

@[simp, grind =]
theorem isPeriodRecourseFeasible_iff [Fintype P] {M : CapacityExpansionModel P J K T}
    {qt : P → ℝ} {k : K} {t : Fin T} {pVar : P → ℝ} {b s : J → ℝ} :
    M.IsPeriodRecourseFeasible qt k t pVar b s ↔
      (∀ p, 0 ≤ pVar p ∧ pVar p ≤ qt p) ∧
      (∀ j, 0 ≤ b j ∧ b j ≤ M.A k j t) ∧
      (∀ j, 0 ≤ s j ∧ s j ≤ M.D k j t) ∧
      (∀ j, ∑ p : P, (M.mu j p - M.eta j p) * pVar p + b j - s j = 0) := Iff.rfl

/-- Single-period `(k, t)` negative-profit recourse objective. -/
def periodRecourseObj [Fintype P] [Fintype J] (M : CapacityExpansionModel P J K T)
    (k : K) (t : Fin T) (pVar : P → ℝ) (b s : J → ℝ) : ℝ :=
  ∑ p : P, M.sigma p t * pVar p + ∑ j : J, M.phi k j t * b j - ∑ j : J, M.gamma k j t * s j

@[simp, grind =]
theorem periodRecourseObj_apply [Fintype P] [Fintype J] (M : CapacityExpansionModel P J K T)
    (k : K) (t : Fin T) (pVar : P → ℝ) (b s : J → ℝ) :
    M.periodRecourseObj k t pVar b s =
      ∑ p : P, M.sigma p t * pVar p + ∑ j : J, M.phi k j t * b j -
        ∑ j : J, M.gamma k j t * s j := rfl

/-- Single-period `(k, t)` recourse value function `v_{kt}(q_t)`. -/
noncomputable def periodRecourseVal [Fintype P] [Fintype J]
    (M : CapacityExpansionModel P J K T) (qt : P → ℝ) (k : K) (t : Fin T) : ℝ :=
  sInf ((fun v : (P → ℝ) × (J → ℝ) × (J → ℝ) ↦ M.periodRecourseObj k t v.1 v.2.1 v.2.2) ''
    {v | M.IsPeriodRecourseFeasible qt k t v.1 v.2.1 v.2.2})

lemma periodRecourseVal_def [Fintype P] [Fintype J]
    (M : CapacityExpansionModel P J K T) (qt : P → ℝ) (k : K) (t : Fin T) :
    M.periodRecourseVal qt k t =
      sInf ((fun v : (P → ℝ) × (J → ℝ) × (J → ℝ) ↦ M.periodRecourseObj k t v.1 v.2.1 v.2.2) ''
        {v | M.IsPeriodRecourseFeasible qt k t v.1 v.2.1 v.2.2}) := rfl

/-- Zero production, purchase, and sale is always period-feasible whenever capacities,
availabilities, and demands are nonnegative (**relatively complete recourse**). -/
theorem zero_isPeriodRecourseFeasible [Fintype P] (M : CapacityExpansionModel P J K T)
    {qt : P → ℝ} {k : K} {t : Fin T}
    (hq : ∀ p, 0 ≤ qt p) (hA : ∀ j, 0 ≤ M.A k j t) (hD : ∀ j, 0 ≤ M.D k j t) :
    M.IsPeriodRecourseFeasible qt k t 0 0 0 := by
  refine ⟨fun p ↦ ⟨le_rfl, hq p⟩, fun j ↦ ⟨le_rfl, hA j⟩, fun j ↦ ⟨le_rfl, hD j⟩, fun j ↦ ?_⟩
  simp

private lemma abs_neg_mul_le_of_nonneg {a u b : ℝ} (hu0 : 0 ≤ u) (hub : u ≤ b) :
    -(|a| * b) ≤ a * u := by
  have h1 : -|a| ≤ a := neg_abs_le a
  have h2 : -|a| * u ≤ a * u := mul_le_mul_of_nonneg_right h1 hu0
  have h3 : -(|a| * b) ≤ -(|a| * u) := by
    rw [neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hub (abs_nonneg a)
  linarith

/-- Box bounds on `(p, b, s)` guarantee every single-period recourse LP is bounded below. -/
theorem bddBelow_periodRecourse [Fintype P] [Fintype J] (M : CapacityExpansionModel P J K T)
    {qt : P → ℝ} {k : K} {t : Fin T} :
    BddBelow ((fun v : (P → ℝ) × (J → ℝ) × (J → ℝ) ↦
      M.periodRecourseObj k t v.1 v.2.1 v.2.2) ''
        {v | M.IsPeriodRecourseFeasible qt k t v.1 v.2.1 v.2.2}) := by
  refine ⟨-(∑ p : P, |M.sigma p t| * qt p + ∑ j : J, |M.phi k j t| * M.A k j t +
    ∑ j : J, |M.gamma k j t| * M.D k j t), ?_⟩
  rintro _ ⟨⟨pVar, b, s⟩, ⟨hp, hb, hs, _⟩, rfl⟩
  dsimp only
  rw [periodRecourseObj_apply]
  have hpSum : -(∑ p : P, |M.sigma p t| * qt p) ≤ ∑ p : P, M.sigma p t * pVar p := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun p _ ↦ abs_neg_mul_le_of_nonneg (hp p).1 (hp p).2
  have hbSum : -(∑ j : J, |M.phi k j t| * M.A k j t) ≤ ∑ j : J, M.phi k j t * b j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ ↦ abs_neg_mul_le_of_nonneg (hb j).1 (hb j).2
  have hsSum : -(∑ j : J, |M.gamma k j t| * M.D k j t) ≤ ∑ j : J, -(M.gamma k j t * s j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h := abs_neg_mul_le_of_nonneg (a := -M.gamma k j t) (hs j).1 (hs j).2
    simpa [abs_neg, neg_mul] using h
  rw [Finset.sum_neg_distrib] at hsSum
  linarith

/-- Box bounds also guarantee the full-horizon recourse LP is bounded below. -/
theorem bddBelow_fullRecourse [Fintype P] [Fintype J] (M : CapacityExpansionModel P J K T)
    {q : P → Fin T → ℝ} {k : K} :
    BddBelow ((fun v : (P → Fin T → ℝ) × (J → Fin T → ℝ) × (J → Fin T → ℝ) ↦
      M.fullRecourseObj k v.1 v.2.1 v.2.2) ''
        {v | M.IsFullRecourseFeasible q k v.1 v.2.1 v.2.2}) := by
  refine ⟨-(∑ t : Fin T, (∑ p : P, |M.sigma p t| * q p t +
    ∑ j : J, |M.phi k j t| * M.A k j t + ∑ j : J, |M.gamma k j t| * M.D k j t)), ?_⟩
  rintro _ ⟨⟨pVar, b, s⟩, ⟨hp, hb, hs, _⟩, rfl⟩
  dsimp only
  rw [fullRecourseObj_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hpSum : -(∑ p : P, |M.sigma p t| * q p t) ≤ ∑ p : P, M.sigma p t * pVar p t := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun p _ ↦ abs_neg_mul_le_of_nonneg (hp p t).1 (hp p t).2
  have hbSum : -(∑ j : J, |M.phi k j t| * M.A k j t) ≤ ∑ j : J, M.phi k j t * b j t := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ ↦ abs_neg_mul_le_of_nonneg (hb j t).1 (hb j t).2
  have hsSum : -(∑ j : J, |M.gamma k j t| * M.D k j t) ≤ ∑ j : J, -(M.gamma k j t * s j t) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h := abs_neg_mul_le_of_nonneg (a := -M.gamma k j t) (hs j t).1 (hs j t).2
    simpa [abs_neg, neg_mul] using h
  rw [Finset.sum_neg_distrib] at hsSum
  linarith

/-- **Temporal separability of recourse (`eq:V_def` ↔ `eq:subproblem_kt`)**:
under nonnegativity of capacities, availabilities, and demands, the full-horizon scenario
recourse value equals the sum of single-period recourse values `∑ t, M.periodRecourseVal`. -/
theorem fullRecourseVal_eq_sum_periodRecourseVal [Fintype P] [Fintype J]
    (M : CapacityExpansionModel P J K T) (q : P → Fin T → ℝ) (k : K)
    (hq : ∀ p t, 0 ≤ q p t) (hA : ∀ j t, 0 ≤ M.A k j t) (hD : ∀ j t, 0 ≤ M.D k j t) :
    M.fullRecourseVal q k = ∑ t : Fin T, M.periodRecourseVal (fun p ↦ q p t) k t := by
  classical
  rw [fullRecourseVal_def]
  have hPeriodNe : ∀ t : Fin T,
      {v : (P → ℝ) × (J → ℝ) × (J → ℝ) |
        M.IsPeriodRecourseFeasible (fun p ↦ q p t) k t v.1 v.2.1 v.2.2}.Nonempty :=
    fun t ↦ ⟨(0, 0, 0), M.zero_isPeriodRecourseFeasible (fun p ↦ hq p t) (fun j ↦ hA j t)
      (fun j ↦ hD j t)⟩
  have hFullNe :
      {v : (P → Fin T → ℝ) × (J → Fin T → ℝ) × (J → Fin T → ℝ) |
        M.IsFullRecourseFeasible q k v.1 v.2.1 v.2.2}.Nonempty :=
    ⟨(0, 0, 0), fun p t ↦ ⟨le_rfl, hq p t⟩, fun j t ↦ ⟨le_rfl, hA j t⟩,
      fun j t ↦ ⟨le_rfl, hD j t⟩, fun j t ↦ by simp⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := ε / ((T : ℝ) + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hPick : ∀ t : Fin T, ∃ v : (P → ℝ) × (J → ℝ) × (J → ℝ),
        M.IsPeriodRecourseFeasible (fun p ↦ q p t) k t v.1 v.2.1 v.2.2 ∧
        M.periodRecourseObj k t v.1 v.2.1 v.2.2 <
          M.periodRecourseVal (fun p ↦ q p t) k t + δ := by
      intro t
      obtain ⟨_, ⟨v, hv, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt ((hPeriodNe t).image _)
        (lt_add_of_pos_right _ hδ)
      rw [← M.periodRecourseVal_def (fun p ↦ q p t) k t] at hlt
      exact ⟨v, hv, hlt⟩
    choose vt hvt_feas hvt_lt using hPick
    let pFull : P → Fin T → ℝ := fun p t ↦ (vt t).1 p
    let bFull : J → Fin T → ℝ := fun j t ↦ (vt t).2.1 j
    let sFull : J → Fin T → ℝ := fun j t ↦ (vt t).2.2 j
    have hFullFeas : M.IsFullRecourseFeasible q k pFull bFull sFull :=
      ⟨fun p t ↦ (hvt_feas t).1 p, fun j t ↦ (hvt_feas t).2.1 j,
        fun j t ↦ (hvt_feas t).2.2.1 j, fun j t ↦ (hvt_feas t).2.2.2 j⟩
    have hsInfLe : sInf ((fun v : (P → Fin T → ℝ) × (J → Fin T → ℝ) × (J → Fin T → ℝ) ↦
        M.fullRecourseObj k v.1 v.2.1 v.2.2) ''
          {v | M.IsFullRecourseFeasible q k v.1 v.2.1 v.2.2}) ≤
        M.fullRecourseObj k pFull bFull sFull :=
      csInf_le M.bddBelow_fullRecourse ⟨(pFull, bFull, sFull), hFullFeas, rfl⟩
    have hSumLe : M.fullRecourseObj k pFull bFull sFull ≤
        ∑ t : Fin T, (M.periodRecourseVal (fun p ↦ q p t) k t + δ) :=
      Finset.sum_le_sum fun t _ ↦ (hvt_lt t).le
    have hCard : (T : ℝ) * δ ≤ ε := by
      dsimp [δ]
      have hpos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
      rw [mul_div_assoc', div_le_iff₀ hpos]
      nlinarith
    have hSumSplit : ∑ t : Fin T, (M.periodRecourseVal (fun p ↦ q p t) k t + δ) =
        (∑ t : Fin T, M.periodRecourseVal (fun p ↦ q p t) k t) + (T : ℝ) * δ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    linarith
  · refine le_csInf (hFullNe.image _) ?_
    rintro _ ⟨⟨pVar, b, s⟩, ⟨hp, hb, hs, hbal⟩, rfl⟩
    dsimp only
    rw [fullRecourseObj_apply]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    exact csInf_le M.bddBelow_periodRecourse
      ⟨(fun p ↦ pVar p t, fun j ↦ b j t, fun j ↦ s j t),
        ⟨fun p ↦ hp p t, fun j ↦ hb j t, fun j ↦ hs j t, fun j ↦ hbal j t⟩, rfl⟩

/-- Constraint matrix `W` in `IsIneqPrimalFeasible W (r - T *ᵥ q_t) v` (`W *ᵥ v ≥ r - T *ᵥ q_t`)
for period `(k, t)` recourse (`PaperLib.Optimization.StochasticProgramming.Recourse`). -/
def periodRecourseW [DecidableEq P] [DecidableEq J] (M : CapacityExpansionModel P J K T) :
    Matrix (P ⊕ J ⊕ J ⊕ J ⊕ J) (P ⊕ J ⊕ J) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | .inl p, .inl p' => if p = p' then -1 else 0
    | .inr (.inl j), .inr (.inl j') => if j = j' then -1 else 0
    | .inr (.inr (.inl j)), .inr (.inr j') => if j = j' then -1 else 0
    | .inr (.inr (.inr (.inl j))), .inl p => M.mu j p - M.eta j p
    | .inr (.inr (.inr (.inl j))), .inr (.inl j') => if j = j' then 1 else 0
    | .inr (.inr (.inr (.inl j))), .inr (.inr j') => if j = j' then -1 else 0
    | .inr (.inr (.inr (.inr j))), .inl p => -(M.mu j p - M.eta j p)
    | .inr (.inr (.inr (.inr j))), .inr (.inl j') => if j = j' then -1 else 0
    | .inr (.inr (.inr (.inr j))), .inr (.inr j') => if j = j' then 1 else 0
    | _, _ => 0

/-- Technology matrix `T` mapping capacities `q_t` into `-p ≥ -q_t` (`-q_t = 0 - T *ᵥ q_t`). -/
def periodRecourseT (P J : Type*) [DecidableEq P] :
    Matrix (P ⊕ J ⊕ J ⊕ J ⊕ J) P ℝ :=
  Matrix.fromRows (1 : Matrix P P ℝ) (0 : Matrix (J ⊕ J ⊕ J ⊕ J) P ℝ)

/-- Uncertainty RHS vector `r(k, t)` encoding `(0, -A_{jt}^k, -D_{jt}^k, 0, 0)` for
`W *ᵥ v ≥ r - T *ᵥ q_t`. -/
def periodRecourseRhs (M : CapacityExpansionModel P J K T) (k : K) (t : Fin T) :
    P ⊕ J ⊕ J ⊕ J ⊕ J → ℝ :=
  Sum.elim 0 (Sum.elim (fun j ↦ -M.A k j t) (Sum.elim (fun j ↦ -M.D k j t) 0))

/-- Exact equivalence between `M.IsPeriodRecourseFeasible qt k t` and canonical
`LinearProgramming.IsIneqPrimalFeasible`. -/
theorem isPeriodRecourseFeasible_iff_isIneqPrimalFeasible [Fintype P] [Fintype J]
    [DecidableEq P] [DecidableEq J]
    (M : CapacityExpansionModel P J K T) (qt : P → ℝ) (k : K) (t : Fin T)
    (pVar : P → ℝ) (b s : J → ℝ) :
    M.IsPeriodRecourseFeasible qt k t pVar b s ↔
      LinearProgramming.IsIneqPrimalFeasible M.periodRecourseW
        (M.periodRecourseRhs k t - periodRecourseT P J *ᵥ qt)
        (Sum.elim pVar (Sum.elim b s)) := by
  rw [isPeriodRecourseFeasible_iff, LinearProgramming.isIneqPrimalFeasible_iff]
  have hrhs : ∀ row, (M.periodRecourseRhs k t - periodRecourseT P J *ᵥ qt) row =
      match row with
      | .inl p => -qt p
      | .inr (.inl j) => -M.A k j t
      | .inr (.inr (.inl j)) => -M.D k j t
      | .inr (.inr (.inr _)) => 0 := by
    intro row
    rcases row with p | j | j | j | j <;>
      simp [periodRecourseRhs, periodRecourseT, Matrix.fromRows_mulVec, Matrix.one_mulVec]
  have hmul : ∀ row, (M.periodRecourseW *ᵥ Sum.elim pVar (Sum.elim b s)) row =
      match row with
      | .inl p => -pVar p
      | .inr (.inl j) => -b j
      | .inr (.inr (.inl j)) => -s j
      | .inr (.inr (.inr (.inl j))) => ∑ p : P, (M.mu j p - M.eta j p) * pVar p + b j - s j
      | .inr (.inr (.inr (.inr j))) =>
          -(∑ p : P, (M.mu j p - M.eta j p) * pVar p + b j - s j) := by
    intro row
    rcases row with p | j | j | j | j
    · simp [periodRecourseW, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · simp [periodRecourseW, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · simp [periodRecourseW, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · simp [periodRecourseW, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      ring
    · simp only [periodRecourseW, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, one_mul, neg_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_neg_distrib]
      ring
  simp only [Sum.forall, hrhs, hmul, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨hp, hb, hs, hbal⟩
    refine ⟨⟨fun p ↦ by linarith [(hp p).2], fun j ↦ by linarith [(hb j).2],
      fun j ↦ by linarith [(hs j).2], fun j ↦ by linarith [hbal j],
      fun j ↦ by linarith [hbal j]⟩, fun p ↦ (hp p).1, fun j ↦ (hb j).1, fun j ↦ (hs j).1⟩
  · rintro ⟨⟨hp_le, hb_le, hs_le, hbal_ge, hbal_le⟩, hp0, hb0, hs0⟩
    refine ⟨fun p ↦ ⟨hp0 p, by linarith [hp_le p]⟩,
      fun j ↦ ⟨hb0 j, by linarith [hb_le j]⟩,
      fun j ↦ ⟨hs0 j, by linarith [hs_le j]⟩,
      fun j ↦ le_antisymm (by linarith [hbal_le j]) (hbal_ge j)⟩

/-- Canonical `Optimization.recourseValue` equality for period `(k, t)`. -/
theorem periodRecourseVal_eq_recourseValue [Fintype P] [Fintype J]
    [DecidableEq P] [DecidableEq J]
    (M : CapacityExpansionModel P J K T) (qt : P → ℝ) (k : K) (t : Fin T) :
    M.periodRecourseVal qt k t =
      Optimization.recourseValue M.periodRecourseW (periodRecourseT P J)
        (Sum.elim (fun p ↦ M.sigma p t) (Sum.elim (M.phi k · t) (fun j ↦ -M.gamma k j t)))
        qt (M.periodRecourseRhs k t) := by
  rw [periodRecourseVal_def, Optimization.recourseValue_def]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨pVar, b, s⟩, hfeas, rfl⟩
    refine ⟨Sum.elim pVar (Sum.elim b s),
      (M.isPeriodRecourseFeasible_iff_isIneqPrimalFeasible qt k t pVar b s).mp hfeas, ?_⟩
    simp [periodRecourseObj_apply, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg, add_assoc]
  · rintro ⟨v, hfeas, rfl⟩
    let pVar : P → ℝ := fun p ↦ v (.inl p)
    let b : J → ℝ := fun j ↦ v (.inr (.inl j))
    let s : J → ℝ := fun j ↦ v (.inr (.inr j))
    have hv : v = Sum.elim pVar (Sum.elim b s) := by ext (p | j | j) <;> rfl
    rw [hv] at hfeas ⊢
    refine ⟨(pVar, b, s),
      (M.isPeriodRecourseFeasible_iff_isIneqPrimalFeasible qt k t pVar b s).mpr hfeas, ?_⟩
    simp [periodRecourseObj_apply, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg, add_assoc]

/-- Canonical `Optimization.HasRelativelyCompleteRecourse` for the capacity-expansion recourse
matrices over nonnegative capacity plans and nonpositive RHS vectors `r ≤ 0` (matching
`r = (0, -A, -D, 0, 0)` with `A ≥ 0, D ≥ 0`). -/
theorem hasRelativelyCompleteRecourse_period [Fintype P] [Fintype J]
    [DecidableEq P] [DecidableEq J] (M : CapacityExpansionModel P J K T) :
    Optimization.HasRelativelyCompleteRecourse
      {qt : P → ℝ | ∀ p, 0 ≤ qt p}
      {r : P ⊕ J ⊕ J ⊕ J ⊕ J → ℝ | ∀ row, r row ≤ 0}
      M.periodRecourseW (periodRecourseT P J) := by
  intro qt hqt r hr
  refine ⟨0, ?_⟩
  rw [LinearProgramming.isIneqPrimalFeasible_iff]
  refine ⟨?_, fun _ ↦ le_rfl⟩
  intro row
  rw [Matrix.mulVec_zero, Pi.sub_apply]
  rcases row with p | row
  · have hrow : (periodRecourseT P J *ᵥ qt) (.inl p) = qt p := by
      simp [periodRecourseT, Matrix.fromRows_mulVec, Matrix.one_mulVec]
    rw [hrow]
    change r (.inl p) - qt p ≤ 0
    linarith [hqt p, hr (.inl p)]
  · simpa [periodRecourseT, Matrix.fromRows_mulVec] using hr (.inr row)

/-! ### 3. Multi-Cut vs. Single-Cut Dominance (`eq:master`) & Period mp-LP Embedding -/

/-- **Case-study multi-cut vs. single-cut dominance (`main.tex:615-654, 928`)**:
for valid period-scenario cut families indexed by `(k, t) ∈ K × Fin T` over
`MasterFeas = {d | M.IsMasterFeasible d.1 d.2.1 d.2.2}` with nonnegative weights `π_k ≥ 0`,
availabilities `A ≥ 0`, and demands `D ≥ 0`, the multi-cut master lower bound dominates the
aggregated single-cut master lower bound and bounds `sInf (M.twoStageObj ... M.fullRecourseVal)`
from below. -/
theorem caseStudy_singleCut_le_multiCut_le_trueObj [Fintype P] [Fintype J] [Fintype K]
    (M : CapacityExpansionModel P J K T)
    (hPi : ∀ k : K, 0 ≤ M.pi k)
    (hA : ∀ k : K, ∀ j : J, ∀ t : Fin T, 0 ≤ M.A k j t)
    (hD : ∀ k : K, ∀ j : J, ∀ t : Fin T, 0 ≤ M.D k j t)
    {ι : Type*}
    (cuts : K → Fin T → ι → (P → Fin T → ℝ) → ℝ)
    (hCuts : ∀ k t, Optimization.IsBendersCutFamily
      {d : (P → Fin T → ℝ) × (P → Fin T → ℝ) × (P → Fin T → ℝ) |
        M.IsMasterFeasible d.1 d.2.1 d.2.2}
      (fun d ↦ M.periodRecourseVal (fun p ↦ d.2.2 p t) k t)
      (fun ℓ d ↦ cuts k t ℓ d.2.2))
    (hMasterNe : {d : (P → Fin T → ℝ) × (P → Fin T → ℝ) × (P → Fin T → ℝ) |
      M.IsMasterFeasible d.1 d.2.1 d.2.2}.Nonempty)
    (hBddSC : BddBelow {z : ℝ | ∃ d α, Optimization.BendersMasterFeasible
      {d : (P → Fin T → ℝ) × (P → Fin T → ℝ) × (P → Fin T → ℝ) |
        M.IsMasterFeasible d.1 d.2.1 d.2.2}
      (aggregatedCutFamily (W := K × Fin T) (fun kt ℓ d ↦ M.pi kt.1 * cuts kt.1 kt.2 ℓ d.2.2))
      d α ∧ z = Optimization.bendersMasterObj (fun d ↦ M.firstStageCost d.1 d.2.1) d α})
    (hBddMC : BddBelow {z : ℝ | ∃ d α, MultiCutMasterFeasible
      {d : (P → Fin T → ℝ) × (P → Fin T → ℝ) × (P → Fin T → ℝ) |
        M.IsMasterFeasible d.1 d.2.1 d.2.2}
      (fun kt : K × Fin T ↦ fun ℓ d ↦ M.pi kt.1 * cuts kt.1 kt.2 ℓ d.2.2) d α ∧
      z = multiCutMasterObj (W := K × Fin T) (fun d ↦ M.firstStageCost d.1 d.2.1) d α}) :
    let MasterFeas : Set ((P → Fin T → ℝ) × (P → Fin T → ℝ) × (P → Fin T → ℝ)) :=
      {d | M.IsMasterFeasible d.1 d.2.1 d.2.2}
    let wCuts : K × Fin T → ι → ((P → Fin T → ℝ) × (P → Fin T → ℝ) × (P → Fin T → ℝ)) → ℝ :=
      fun kt ℓ d ↦ M.pi kt.1 * cuts kt.1 kt.2 ℓ d.2.2
    Optimization.bendersMasterLowerBound MasterFeas
        (fun d ↦ M.firstStageCost d.1 d.2.1) (aggregatedCutFamily wCuts) ≤
      multiCutMasterLowerBound MasterFeas (fun d ↦ M.firstStageCost d.1 d.2.1) wCuts ∧
    multiCutMasterLowerBound MasterFeas (fun d ↦ M.firstStageCost d.1 d.2.1) wCuts ≤
      sInf ((fun d ↦ M.twoStageObj d.1 d.2.1 d.2.2
        (fun k q ↦ M.fullRecourseVal q k)) '' MasterFeas) := by
  intro MasterFeas wCuts
  obtain ⟨d0, hd0⟩ := hMasterNe
  have hNeMC : ∃ d α, MultiCutMasterFeasible MasterFeas wCuts d α := by
    refine ⟨d0, fun kt ↦ M.pi kt.1 * M.periodRecourseVal (fun p ↦ d0.2.2 p kt.2) kt.1 kt.2,
      hd0, fun kt ℓ ↦ ?_⟩
    exact mul_le_mul_of_nonneg_left (hCuts kt.1 kt.2 ℓ d0 hd0) (hPi kt.1)
  refine ⟨singleCutMasterLowerBound_le_multiCutMasterLowerBound hNeMC hBddSC, ?_⟩
  have hBound := multiCutMasterLowerBound_le_sInf_true_obj
    (P := MasterFeas)
    (c := fun d ↦ M.firstStageCost d.1 d.2.1)
    (v := fun kt d ↦ M.pi kt.1 * M.periodRecourseVal (fun p ↦ d.2.2 p kt.2) kt.1 kt.2)
    (fun ⟨k, t⟩ ℓ d hd ↦ mul_le_mul_of_nonneg_left (hCuts k t ℓ d hd) (hPi k))
    ⟨d0, hd0⟩ hBddMC
  have hImg : ((fun d ↦ M.firstStageCost d.1 d.2.1 +
        ∑ kt : K × Fin T, M.pi kt.1 * M.periodRecourseVal (fun p ↦ d.2.2 p kt.2) kt.1 kt.2) ''
        MasterFeas) =
      ((fun d ↦ M.twoStageObj d.1 d.2.1 d.2.2
        (fun k q ↦ M.fullRecourseVal q k)) '' MasterFeas) := by
    refine Set.image_congr fun d hd ↦ ?_
    have hq : ∀ p t, 0 ≤ d.2.2 p t := fun p t ↦ (hd p t).2.2.2.1
    rw [M.twoStageObj_apply]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only
    rw [← Finset.mul_sum, ← M.fullRecourseVal_eq_sum_periodRecourseVal d.2.2 k hq (hA k) (hD k)]
  simpa only [hImg] using hBound

/-- Local inequality row index for the single-period capacity-expansion subproblem
(`eq:subproblem_kt`): nonnegativity of `p`, `b`, `s` and both directions of chemical material
balance. -/
inductive PeriodAwRow (P J : Type*) where
  | prodNonneg : P → PeriodAwRow P J
  | buyNonneg : J → PeriodAwRow P J
  | sellNonneg : J → PeriodAwRow P J
  | balLe : J → PeriodAwRow P J
  | balGe : J → PeriodAwRow P J
  deriving DecidableEq

/-- Equivalence `PeriodAwRow P J ≃ P ⊕ J ⊕ J ⊕ J ⊕ J` inducing `Fintype`. -/
def periodAwRowEquiv (P J : Type*) : PeriodAwRow P J ≃ P ⊕ J ⊕ J ⊕ J ⊕ J where
  toFun
    | .prodNonneg p => .inl p
    | .buyNonneg j => .inr (.inl j)
    | .sellNonneg j => .inr (.inr (.inl j))
    | .balLe j => .inr (.inr (.inr (.inl j)))
    | .balGe j => .inr (.inr (.inr (.inr j)))
  invFun
    | .inl p => .prodNonneg p
    | .inr (.inl j) => .buyNonneg j
    | .inr (.inr (.inl j)) => .sellNonneg j
    | .inr (.inr (.inr (.inl j))) => .balLe j
    | .inr (.inr (.inr (.inr j))) => .balGe j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with p | j | j | j | j <;> rfl

instance instFintypePeriodAwRow [Fintype P] [Fintype J] : Fintype (PeriodAwRow P J) :=
  Fintype.ofEquiv _ (periodAwRowEquiv P J).symm

/-- Linking/box inequality row index for the single-period capacity-expansion subproblem:
capacity coupling `p_p - z_p ≤ 0`, purchase availability `b_j ≤ A_{jt}^k`, and sales demand
`s_j ≤ D_{jt}^k`. -/
inductive PeriodLinkRow (P J : Type*) where
  | cap : P → PeriodLinkRow P J
  | buyUb : J → PeriodLinkRow P J
  | sellUb : J → PeriodLinkRow P J
  deriving DecidableEq

/-- Equivalence `PeriodLinkRow P J ≃ P ⊕ J ⊕ J` inducing `Fintype`. -/
def periodLinkRowEquiv (P J : Type*) : PeriodLinkRow P J ≃ P ⊕ J ⊕ J where
  toFun
    | .cap p => .inl p
    | .buyUb j => .inr (.inl j)
    | .sellUb j => .inr (.inr j)
  invFun
    | .inl p => .cap p
    | .inr (.inl j) => .buyUb j
    | .inr (.inr j) => .sellUb j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with p | j | j <;> rfl

instance instFintypePeriodLinkRow [Fintype P] [Fintype J] : Fintype (PeriodLinkRow P J) :=
  Fintype.ofEquiv _ (periodLinkRowEquiv P J).symm

/-- Embed the period recourse LP (`eq:subproblem_kt`) as a shared `ScenarioSubproblem` template
(`main.tex:686-712, 840`) with master variable `q_t : P → ℝ`, scenario cost
`c_{w,k} = (σ_{·t}, φ_{·t}^k, -γ_{·t}^k)`, and scenario linking RHS `q_{w,k} = (0, A_{·t}^k,
D_{·t}^k)`. -/
def toPeriodScenarioSubproblem [DecidableEq P] [DecidableEq J]
    (M : CapacityExpansionModel P J K T) :
    ScenarioSubproblem P Empty (P ⊕ J ⊕ J) (PeriodAwRow P J) Empty (PeriodLinkRow P J) Empty where
  cwf := Empty.elim
  Aw := Matrix.of fun row col ↦ match row, col with
    | .prodNonneg p, .inr (.inl p') => if p = p' then -1 else 0
    | .buyNonneg j, .inr (.inr (.inl j')) => if j = j' then -1 else 0
    | .sellNonneg j, .inr (.inr (.inr j')) => if j = j' then -1 else 0
    | .balLe j, .inr (.inl p) => M.mu j p - M.eta j p
    | .balLe j, .inr (.inr (.inl j')) => if j = j' then 1 else 0
    | .balLe j, .inr (.inr (.inr j')) => if j = j' then -1 else 0
    | .balGe j, .inr (.inl p) => -(M.mu j p - M.eta j p)
    | .balGe j, .inr (.inr (.inl j')) => if j = j' then -1 else 0
    | .balGe j, .inr (.inr (.inr j')) => if j = j' then 1 else 0
    | _, _ => 0
  bw := 0
  Cw := Matrix.of fun row col ↦ match row with
    | .inr (.cap p) => if p = col then -1 else 0
    | _ => 0
  Dw := Matrix.of fun row col ↦ match row, col with
    | .inr (.cap p), .inr (.inl p') => if p = p' then 1 else 0
    | .inr (.buyUb j), .inr (.inr (.inl j')) => if j = j' then 1 else 0
    | .inr (.sellUb j), .inr (.inr (.inr j')) => if j = j' then 1 else 0
    | _, _ => 0
  qwf := Empty.elim
  Aθ := 0
  bθ := 0

@[simp]
theorem toPeriodScenarioSubproblem_cwf [DecidableEq P] [DecidableEq J]
    (M : CapacityExpansionModel P J K T) :
    M.toPeriodScenarioSubproblem.cwf = Empty.elim := rfl

@[simp]
theorem toPeriodScenarioSubproblem_bw [DecidableEq P] [DecidableEq J]
    (M : CapacityExpansionModel P J K T) :
    M.toPeriodScenarioSubproblem.bw = 0 := rfl

@[simp]
theorem toPeriodScenarioSubproblem_qwf [DecidableEq P] [DecidableEq J]
    (M : CapacityExpansionModel P J K T) :
    M.toPeriodScenarioSubproblem.qwf = Empty.elim := rfl

@[simp]
theorem toPeriodScenarioSubproblem_Aw_apply [DecidableEq P] [DecidableEq J]
    (M : CapacityExpansionModel P J K T) (row : PeriodAwRow P J) (col : Empty ⊕ P ⊕ J ⊕ J) :
    M.toPeriodScenarioSubproblem.Aw row col = match row, col with
      | .prodNonneg p, .inr (.inl p') => if p = p' then -1 else 0
      | .buyNonneg j, .inr (.inr (.inl j')) => if j = j' then -1 else 0
      | .sellNonneg j, .inr (.inr (.inr j')) => if j = j' then -1 else 0
      | .balLe j, .inr (.inl p) => M.mu j p - M.eta j p
      | .balLe j, .inr (.inr (.inl j')) => if j = j' then 1 else 0
      | .balLe j, .inr (.inr (.inr j')) => if j = j' then -1 else 0
      | .balGe j, .inr (.inl p) => -(M.mu j p - M.eta j p)
      | .balGe j, .inr (.inr (.inl j')) => if j = j' then -1 else 0
      | .balGe j, .inr (.inr (.inr j')) => if j = j' then 1 else 0
      | _, _ => 0 := rfl

@[simp]
theorem toPeriodScenarioSubproblem_Cw_apply [DecidableEq P] [DecidableEq J]
    (M : CapacityExpansionModel P J K T) (row : Empty ⊕ PeriodLinkRow P J) (col : P) :
    M.toPeriodScenarioSubproblem.Cw row col = match row with
      | .inr (.cap p) => if p = col then -1 else 0
      | _ => 0 := rfl

@[simp]
theorem toPeriodScenarioSubproblem_Dw_apply [DecidableEq P] [DecidableEq J]
    (M : CapacityExpansionModel P J K T) (row : Empty ⊕ PeriodLinkRow P J)
    (col : Empty ⊕ P ⊕ J ⊕ J) :
    M.toPeriodScenarioSubproblem.Dw row col = match row, col with
      | .inr (.cap p), .inr (.inl p') => if p = p' then 1 else 0
      | .inr (.buyUb j), .inr (.inr (.inl j')) => if j = j' then 1 else 0
      | .inr (.sellUb j), .inr (.inr (.inr j')) => if j = j' then 1 else 0
      | _, _ => 0 := rfl

/-- Period `(k, t)` cost parameter vector `(σ_{·t}, φ_{·t}^k, -γ_{·t}^k)`. -/
def periodCostParam (M : CapacityExpansionModel P J K T) (k : K) (t : Fin T) :
    P ⊕ J ⊕ J → ℝ :=
  Sum.elim (fun p ↦ M.sigma p t) (Sum.elim (fun j ↦ M.phi k j t) (fun j ↦ -M.gamma k j t))

@[simp]
theorem periodCostParam_apply (M : CapacityExpansionModel P J K T) (k : K) (t : Fin T) :
    M.periodCostParam k t =
      Sum.elim (fun p ↦ M.sigma p t)
        (Sum.elim (fun j ↦ M.phi k j t) (fun j ↦ -M.gamma k j t)) := rfl

/-- Period `(k, t)` RHS parameter vector `(0, A_{·t}^k, D_{·t}^k)` (`p ≤ z_w`, `b ≤ A`, `s ≤ D`).
-/
def periodRhsParam (M : CapacityExpansionModel P J K T) (k : K) (t : Fin T) :
    PeriodLinkRow P J → ℝ
  | .cap _ => 0
  | .buyUb j => M.A k j t
  | .sellUb j => M.D k j t

@[simp]
theorem periodRhsParam_cap (M : CapacityExpansionModel P J K T) (k : K) (t : Fin T) (p : P) :
    M.periodRhsParam k t (.cap p) = 0 := rfl

@[simp]
theorem periodRhsParam_buyUb (M : CapacityExpansionModel P J K T) (k : K) (t : Fin T) (j : J) :
    M.periodRhsParam k t (.buyUb j) = M.A k j t := rfl

@[simp]
theorem periodRhsParam_sellUb (M : CapacityExpansionModel P J K T) (k : K) (t : Fin T) (j : J) :
    M.periodRhsParam k t (.sellUb j) = M.D k j t := rfl

/-- Exact feasibility equivalence between `M.toPeriodScenarioSubproblem.toPolyhedralSubproblem`
and `M.IsPeriodRecourseFeasible`. -/
theorem toPeriodScenarioSubproblem_isPrimalFeasible_iff [Fintype P] [Fintype J]
    [DecidableEq P] [DecidableEq J]
    (M : CapacityExpansionModel P J K T) (qt : P → ℝ) (k : K) (t : Fin T)
    (pVar : P → ℝ) (b s : J → ℝ) (zw : P → ℝ) :
    (M.toPeriodScenarioSubproblem.toPolyhedralSubproblem
        (M.periodCostParam k t) (M.periodRhsParam k t)).IsPrimalFeasible
        qt (Sum.elim (Empty.elim : Empty → ℝ) (Sum.elim pVar (Sum.elim b s))) zw ↔
      M.IsPeriodRecourseFeasible qt k t pVar b s ∧ zw = qt := by
  let xw := Sum.elim (Empty.elim : Empty → ℝ) (Sum.elim pVar (Sum.elim b s))
  have hAw : ∀ row, (M.toPeriodScenarioSubproblem.Aw *ᵥ xw) row =
      match row with
      | .prodNonneg p => -pVar p
      | .buyNonneg j => -b j
      | .sellNonneg j => -s j
      | .balLe j => ∑ p : P, (M.mu j p - M.eta j p) * pVar p + b j - s j
      | .balGe j => -(∑ p : P, (M.mu j p - M.eta j p) * pVar p + b j - s j) := by
    intro row
    rcases row with p | j | j | j | j
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, xw]
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, xw]
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, xw]
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, xw]
      ring
    · simp only [toPeriodScenarioSubproblem_Aw_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, one_mul, neg_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, zero_add, xw]
      rw [Finset.sum_neg_distrib]
      ring
  have hCw : ∀ row, (M.toPeriodScenarioSubproblem.Cw *ᵥ zw) row =
      match row with
      | .inl e => Empty.elim e
      | .inr (.cap p) => -zw p
      | .inr (.buyUb _) => 0
      | .inr (.sellUb _) => 0 := by
    intro row
    rcases row with e | (p | j | j)
    · exact Empty.elim e
    all_goals simp [Matrix.mulVec, dotProduct]
  have hDw : ∀ row, (M.toPeriodScenarioSubproblem.Dw *ᵥ xw) row =
      match row with
      | .inl e => Empty.elim e
      | .inr (.cap p) => pVar p
      | .inr (.buyUb j) => b j
      | .inr (.sellUb j) => s j := by
    intro row
    rcases row with e | (p | j | j)
    · exact Empty.elim e
    all_goals simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, xw]
  rw [PolyhedralSubproblem.isPrimalFeasible_iff, isPeriodRecourseFeasible_iff]
  change ((∀ i, (M.toPeriodScenarioSubproblem.Aw *ᵥ xw) i ≤
        M.toPeriodScenarioSubproblem.bw i) ∧
      (∀ i, (M.toPeriodScenarioSubproblem.Dw *ᵥ xw +
        M.toPeriodScenarioSubproblem.Cw *ᵥ zw) i ≤
        Sum.elim M.toPeriodScenarioSubproblem.qwf (M.periodRhsParam k t) i) ∧ zw = qt) ↔ _
  have hAwAll : (∀ i, (M.toPeriodScenarioSubproblem.Aw *ᵥ xw) i ≤
      M.toPeriodScenarioSubproblem.bw i) ↔
      (∀ p, -pVar p ≤ 0) ∧ (∀ j, -b j ≤ 0) ∧ (∀ j, -s j ≤ 0) ∧
      (∀ j, ∑ p : P, (M.mu j p - M.eta j p) * pVar p + b j - s j ≤ 0) ∧
      (∀ j, -(∑ p : P, (M.mu j p - M.eta j p) * pVar p + b j - s j) ≤ 0) := by
    constructor
    · intro h
      refine ⟨fun p ↦ by have hp := h (.prodNonneg p); rw [hAw] at hp; exact hp,
        fun j ↦ by have hb := h (.buyNonneg j); rw [hAw] at hb; exact hb,
        fun j ↦ by have hs := h (.sellNonneg j); rw [hAw] at hs; exact hs,
        fun j ↦ by have hl := h (.balLe j); rw [hAw] at hl; exact hl,
        fun j ↦ by have hg := h (.balGe j); rw [hAw] at hg; exact hg⟩
    · rintro ⟨hp, hb, hs, hle, hge⟩ i
      rw [hAw i]
      have hbw : M.toPeriodScenarioSubproblem.bw i = 0 := rfl
      rw [hbw]
      rcases i with p | j | j | j | j <;> dsimp only
      · exact hp p
      · exact hb j
      · exact hs j
      · exact hle j
      · exact hge j
  have hLinkAll : (∀ i, (M.toPeriodScenarioSubproblem.Dw *ᵥ xw +
      M.toPeriodScenarioSubproblem.Cw *ᵥ zw) i ≤
      Sum.elim M.toPeriodScenarioSubproblem.qwf (M.periodRhsParam k t) i) ↔
      (∀ p, pVar p - zw p ≤ 0) ∧ (∀ j, b j ≤ M.A k j t) ∧ (∀ j, s j ≤ M.D k j t) := by
    constructor
    · intro h
      refine ⟨fun p ↦ by simpa [hCw, hDw] using h (.inr (.cap p)),
        fun j ↦ by simpa [hCw, hDw] using h (.inr (.buyUb j)),
        fun j ↦ by simpa [hCw, hDw] using h (.inr (.sellUb j))⟩
    · rintro ⟨hp, hb, hs⟩ i
      rcases i with e | (p | j | j)
      · exact Empty.elim e
      · simpa [hCw, hDw] using hp p
      · simpa [hCw, hDw] using hb j
      · simpa [hCw, hDw] using hs j
  rw [hAwAll, hLinkAll]
  constructor
  · rintro ⟨⟨hp0, hb0, hs0, hbal_le, hbal_ge⟩, ⟨hp_le, hb_le, hs_le⟩, rfl⟩
    refine ⟨⟨fun p ↦ ⟨by linarith [hp0 p], by linarith [hp_le p]⟩,
      fun j ↦ ⟨by linarith [hb0 j], hb_le j⟩,
      fun j ↦ ⟨by linarith [hs0 j], hs_le j⟩,
      fun j ↦ le_antisymm (hbal_le j) (by linarith [hbal_ge j])⟩, rfl⟩
  · rintro ⟨⟨hp, hb, hs, hbal⟩, rfl⟩
    refine ⟨⟨fun p ↦ by linarith [(hp p).1], fun j ↦ by linarith [(hb j).1],
      fun j ↦ by linarith [(hs j).1], fun j ↦ (hbal j).le, fun j ↦ by linarith [hbal j]⟩,
      ⟨fun p ↦ by linarith [(hp p).2], fun j ↦ (hb j).2, fun j ↦ (hs j).2⟩, rfl⟩

/-- Exact value-function equality between the `ScenarioSubproblem` embedding and
`M.periodRecourseVal`. -/
theorem toPeriodScenarioSubproblem_valueFun_eq [Fintype P] [Fintype J]
    [DecidableEq P] [DecidableEq J]
    (M : CapacityExpansionModel P J K T) (qt : P → ℝ) (k : K) (t : Fin T) :
    (M.toPeriodScenarioSubproblem.toPolyhedralSubproblem
        (M.periodCostParam k t) (M.periodRhsParam k t)).valueFun qt =
      M.periodRecourseVal qt k t := by
  rw [PolyhedralSubproblem.valueFun_def, periodRecourseVal_def]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨xw, zw⟩, hfeas, rfl⟩
    let pVar : P → ℝ := fun p ↦ xw (.inr (.inl p))
    let b : J → ℝ := fun j ↦ xw (.inr (.inr (.inl j)))
    let s : J → ℝ := fun j ↦ xw (.inr (.inr (.inr j)))
    have hxw : xw = Sum.elim (Empty.elim : Empty → ℝ) (Sum.elim pVar (Sum.elim b s)) := by
      ext (e | p | j | j)
      · exact Empty.elim e
      all_goals rfl
    rw [hxw] at hfeas ⊢
    obtain ⟨hpr, rfl⟩ :=
      (M.toPeriodScenarioSubproblem_isPrimalFeasible_iff qt k t pVar b s zw).mp hfeas
    refine ⟨(pVar, b, s), hpr, ?_⟩
    simp [periodRecourseObj_apply,
      dotProduct, Fintype.sum_sum_type, sub_eq_add_neg, add_assoc]
  · rintro ⟨⟨pVar, b, s⟩, hfeas, rfl⟩
    refine ⟨(Sum.elim (Empty.elim : Empty → ℝ) (Sum.elim pVar (Sum.elim b s)), qt),
      (M.toPeriodScenarioSubproblem_isPrimalFeasible_iff qt k t pVar b s qt).mpr ⟨hfeas, rfl⟩, ?_⟩
    simp [periodRecourseObj_apply,
      dotProduct, Fintype.sum_sum_type, sub_eq_add_neg, add_assoc]

/-- **Case-study mp-Benders cut equivalence (`main.tex:686-722`)**: for any period `t`, scenario
`k`, and primal-dual optimal active-set basis `K` with two-sided inverse `A_AS_inv` at capacity
`qt`, the mp-surrogate cut equals the classical Benders cut for `M.periodRecourseVal · k t`, attains
`phiBar = M.periodRecourseVal qt k t`, and defines a globally valid Benders cut over all
nonnegative capacity vectors `{q : P → ℝ | ∀ p, 0 ≤ q p}`. -/
theorem caseStudy_mpCut_equivalence [Fintype P] [Fintype J]
    [DecidableEq P] [DecidableEq J]
    (M : CapacityExpansionModel P J K T) (k : K) (t : Fin T)
    (hA : ∀ j, 0 ≤ M.A k j t) (hD : ∀ j, 0 ≤ M.D k j t)
    (Kset : Finset (PeriodAwRow P J ⊕ (Empty ⊕ PeriodLinkRow P J)))
    (A_AS_inv : Matrix ((Empty ⊕ (P ⊕ J ⊕ J)) ⊕ P)
      ({i : PeriodAwRow P J ⊕ (Empty ⊕ PeriodLinkRow P J) // i ∈ Kset} ⊕ P) ℝ)
    (hL : A_AS_inv * activeSetMatrix M.toPeriodScenarioSubproblem.toMPLPProblem Kset = 1)
    (hR : activeSetMatrix M.toPeriodScenarioSubproblem.toMPLPProblem Kset * A_AS_inv = 1)
    (qt : P → ℝ)
    (hInactive : ∀ i, i ∉ Kset →
      (M.toPeriodScenarioSubproblem.toMPLPProblem.A *ᵥ
        (activeSetAffineMatrix M.toPeriodScenarioSubproblem.toMPLPProblem Kset A_AS_inv *ᵥ
            Sum.elim qt (Sum.elim (M.periodCostParam k t) (M.periodRhsParam k t)) +
          activeSetAffineConst M.toPeriodScenarioSubproblem.toMPLPProblem Kset A_AS_inv)) i ≤
        M.toPeriodScenarioSubproblem.toMPLPProblem.b i +
          (M.toPeriodScenarioSubproblem.toMPLPProblem.F *ᵥ
            Sum.elim qt (Sum.elim (M.periodCostParam k t) (M.periodRhsParam k t))) i)
    (hDualPos : ∀ i : {i // i ∈ Kset},
      0 ≤ activeSetMultiplier M.toPeriodScenarioSubproblem.toMPLPProblem Kset A_AS_inv
        (Sum.elim qt (Sum.elim (M.periodCostParam k t) (M.periodRhsParam k t))) (.inl i)) :
    let S := M.toPeriodScenarioSubproblem
    let cwk := M.periodCostParam k t
    let qwk := M.periodRhsParam k t
    let θBar := Sum.elim qt (Sum.elim cwk qwk)
    let xStar := activeSetAffineMatrix S.toMPLPProblem Kset A_AS_inv *ᵥ θBar +
      activeSetAffineConst S.toMPLPProblem Kset A_AS_inv
    let lamAS := activeSetMultiplier S.toMPLPProblem Kset A_AS_inv θBar
    let lamBenders := -(fun j ↦ lamAS (.inr j))
    let phiBar := S.toMPLPProblem.obj θBar xStar
    phiBar = M.periodRecourseVal qt k t ∧
      lamBenders = mpSurrogateSlope S Kset A_AS_inv θBar ∧
      (∀ q : P → ℝ,
        phiBar + lamBenders ⬝ᵥ (q - qt) = mpSurrogateCut S Kset A_AS_inv θBar phiBar qt q) ∧
      Optimization.IsBendersCut {q : P → ℝ | ∀ p, 0 ≤ q p} (fun q ↦ M.periodRecourseVal q k t)
        (mpSurrogateCut S Kset A_AS_inv θBar phiBar qt) := by
  intro S cwk qwk θBar xStar lamAS lamBenders phiBar
  have hθ : θBar ∈ S.toMPLPProblem.paramSet := fun e ↦ Empty.elim e
  obtain ⟨_, hVal, _, _, hSlope, hCutEq⟩ :=
    cutEquivalence_classical_eq_mpSurrogate S Kset A_AS_inv hL hR qt cwk qwk
      hθ hInactive hDualPos
  have hCut : Optimization.IsBendersCut {q : P → ℝ | ∀ p, 0 ≤ q p}
      (S.toPolyhedralSubproblem cwk qwk).valueFun
      (mpSurrogateCut S Kset A_AS_inv θBar phiBar qt) := by
    refine isBendersCut_mpSurrogate S Kset A_AS_inv hL hR qt cwk qwk hθ hInactive hDualPos ?_
    intro q hq
    exact ⟨Sum.elim (Empty.elim : Empty → ℝ) (Sum.elim 0 (Sum.elim 0 0)), q,
      (M.toPeriodScenarioSubproblem_isPrimalFeasible_iff q k t 0 0 0 q).mpr
        ⟨M.zero_isPeriodRecourseFeasible hq hA hD, rfl⟩⟩
  refine ⟨hVal.trans (M.toPeriodScenarioSubproblem_valueFun_eq qt k t), hSlope, hCutEq, ?_⟩
  intro q hq
  dsimp only
  rw [← M.toPeriodScenarioSubproblem_valueFun_eq q k t]
  exact hCut q hq

end CapacityExpansionModel

section CaseStudyOptiGraphSection

universe u

/-- Node variable dimension map for the capacity-expansion OptiGraph
(Figure `\ref{fig:graph_case_study}`): master period nodes `.inl t` hold `(x_{·t}, y_{·t}, q_{·t})`
and scenario-period nodes `.inr (k, t)` hold `(p_{·t}^k, b_{·t}^k, s_{·t}^k)`. -/
def caseStudyNodeVar (P J : Type u) (K : Type*) (T : ℕ) : Fin T ⊕ (K × Fin T) → Type u
  | .inl _ => P ⊕ P ⊕ P
  | .inr _ => P ⊕ J ⊕ J

/-- Hyperedge index type for the capacity-expansion OptiGraph: sequential temporal balance
equalities `(t, p, sgn)` in `𝒢_{master}` and capacity linking edges `(k, t, p)` to subgraphs. -/
abbrev CaseStudyEdge (P K : Type*) (T : ℕ) :=
  ({t : Fin T // 0 < t.1} × P × Bool) ⊕ (K × Fin T × P)

/-- OptiGraph representation of the two-stage capacity-expansion model
(Figure `\ref{fig:graph_case_study}`, `main.tex:829-838`). -/
noncomputable def CapacityExpansionModel.toCaseStudyOptiGraph {P J : Type u} {K : Type*} {T : ℕ}
    [Fintype P] [Fintype J] [Fintype K] [DecidableEq K]
    (M : CapacityExpansionModel P J K T) :
    OptiGraph (Fin T ⊕ (K × Fin T)) (CaseStudyEdge P K T) (caseStudyNodeVar P J K T) where
  nodeSet
    | .inl t => {v | ∀ p,
        (v (.inr (.inl p)) = 0 ∨ v (.inr (.inl p)) = 1) ∧
        M.E_L p t * v (.inr (.inl p)) ≤ v (.inl p) ∧
        v (.inl p) ≤ M.E_U p t * v (.inr (.inl p)) ∧
        0 ≤ v (.inr (.inr p)) ∧ v (.inr (.inr p)) ≤ M.Q_U p t ∧
        0 ≤ v (.inl p) ∧
        (t.1 = 0 → v (.inr (.inr p)) - M.q0 p - v (.inl p) = 0)}
    | .inr (k, t) => {v |
        (∀ p, 0 ≤ v (.inl p)) ∧
        (∀ j, 0 ≤ v (.inr (.inl j)) ∧ v (.inr (.inl j)) ≤ M.A k j t) ∧
        (∀ j, 0 ≤ v (.inr (.inr j)) ∧ v (.inr (.inr j)) ≤ M.D k j t) ∧
        (∀ j, ∑ p : P, (M.mu j p - M.eta j p) * v (.inl p) +
          v (.inr (.inl j)) - v (.inr (.inr j)) = 0)}
  edgeNodes
    | .inl (t, _, _) => {.inl t.1, .inl ⟨t.1.1 - 1, by omega⟩}
    | .inr (k, t, _) => {.inl t, .inr (k, t)}
  obj a :=
    (∑ t : Fin T, ∑ p : P,
      (M.alpha p t * a (.inl t) (.inl p) + M.beta p t * a (.inl t) (.inr (.inl p)))) +
    ∑ k : K, M.pi k * ∑ t : Fin T,
      (∑ p : P, M.sigma p t * a (.inr (k, t)) (.inl p) +
        ∑ j : J, M.phi k j t * a (.inr (k, t)) (.inr (.inl j)) -
        ∑ j : J, M.gamma k j t * a (.inr (k, t)) (.inr (.inr j)))
  edgeCon e a := match e with
    | .inl (t, p, true) =>
        a (.inl t.1) (.inr (.inr p)) - a (.inl ⟨t.1.1 - 1, by omega⟩) (.inr (.inr p)) -
          a (.inl t.1) (.inl p)
    | .inl (t, p, false) =>
        -(a (.inl t.1) (.inr (.inr p)) - a (.inl ⟨t.1.1 - 1, by omega⟩) (.inr (.inr p)) -
          a (.inl t.1) (.inl p))
    | .inr (k, t, p) =>
        a (.inl t) (.inr (.inr p)) - a (.inr (k, t)) (.inl p)

/-- Every hyperedge constraint in `M.toCaseStudyOptiGraph` depends solely on its two incident
graph nodes (`OptiGraph.DependsOnlyOnEdgeNodes`). -/
theorem CapacityExpansionModel.toCaseStudyOptiGraph_dependsOnlyOnEdgeNodes
    {P J : Type u} {K : Type*} {T : ℕ}
    [Fintype P] [Fintype J] [Fintype K] [DecidableEq K]
    (M : CapacityExpansionModel P J K T) :
    M.toCaseStudyOptiGraph.DependsOnlyOnEdgeNodes := by
  rintro (⟨⟨t, ht⟩, p, b⟩ | ⟨k, t, p⟩) a₁ a₂ hEq
  · have h1 := hEq (.inl t) (by simp [CapacityExpansionModel.toCaseStudyOptiGraph])
    have h2 := hEq (.inl ⟨t.1 - 1, by omega⟩)
      (by simp [CapacityExpansionModel.toCaseStudyOptiGraph])
    cases b <;> dsimp [CapacityExpansionModel.toCaseStudyOptiGraph] <;> rw [h1, h2]
  · have h1 := hEq (.inl t) (by simp [CapacityExpansionModel.toCaseStudyOptiGraph])
    have h2 := hEq (.inr (k, t)) (by simp [CapacityExpansionModel.toCaseStudyOptiGraph])
    dsimp [CapacityExpansionModel.toCaseStudyOptiGraph]
    rw [h1, h2]

/-- Exact feasibility equivalence between `M.toCaseStudyOptiGraph` (Figure
`\ref{fig:graph_case_study}`) and the master plus full-horizon recourse feasibility conditions. -/
theorem CapacityExpansionModel.toCaseStudyOptiGraph_isFeasible_iff
    {P J : Type u} {K : Type*} {T : ℕ}
    [Fintype P] [Fintype J] [Fintype K] [DecidableEq K]
    (M : CapacityExpansionModel P J K T)
    (x y q : P → Fin T → ℝ) (pVar : K → P → Fin T → ℝ) (b s : K → J → Fin T → ℝ) :
    let a : ∀ n : Fin T ⊕ (K × Fin T), caseStudyNodeVar P J K T n → ℝ := fun n ↦ match n with
      | .inl t => Sum.elim (fun p ↦ x p t) (Sum.elim (fun p ↦ y p t) (fun p ↦ q p t))
      | .inr (k, t) => Sum.elim (fun p ↦ pVar k p t)
          (Sum.elim (fun j ↦ b k j t) (fun j ↦ s k j t))
    M.toCaseStudyOptiGraph.IsFeasible a ↔
      M.IsMasterFeasible x y q ∧ ∀ k, M.IsFullRecourseFeasible q k (pVar k) (b k) (s k) := by
  intro a
  rw [OptiGraph.isFeasible_iff, CapacityExpansionModel.isMasterFeasible_iff]
  simp only [CapacityExpansionModel.toCaseStudyOptiGraph, Sum.forall, Prod.forall,
    Bool.forall_bool, CapacityExpansionModel.isFullRecourseFeasible_iff]
  constructor
  · rintro ⟨⟨hM, hR⟩, hSeq, hLink⟩
    refine ⟨fun p t ↦ ?_, fun k ↦ ?_⟩
    · have hm := hM t p
      refine ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, ?_, hm.2.2.2.2.2.1⟩
      by_cases ht : 0 < t.1
      · have hpos := hSeq ⟨t, ht⟩ p
        simp only [sub_nonneg, a, Sum.elim_inl, Sum.elim_inr] at hpos
        have heq : q p t - q p ⟨t.1 - 1, by omega⟩ - x p t = 0 :=
          le_antisymm (by linarith [hpos.1]) (by linarith [hpos.2])
        simpa [prevCumCap, ht] using heq
      · have ht0 : t.1 = 0 := Nat.eq_zero_of_not_pos ht
        simpa [a, prevCumCap, ht] using hm.2.2.2.2.2.2 ht0
    · refine ⟨fun p t ↦ ⟨(hR k t).1 p, ?_⟩, fun j t ↦ (hR k t).2.1 j,
        fun j t ↦ (hR k t).2.2.1 j, fun j t ↦ (hR k t).2.2.2 j⟩
      simpa [sub_nonneg, a] using hLink k t p
  · rintro ⟨hM, hR⟩
    refine ⟨⟨fun t p ↦ ?_, fun k t ↦ ?_⟩, ?_, ?_⟩
    · have hm := hM p t
      refine ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.2, fun ht0 ↦ ?_⟩
      simpa [a, prevCumCap, ht0] using hm.2.2.2.2.2.1
    · exact ⟨fun p ↦ ((hR k).1 p t).1, fun j ↦ (hR k).2.1 j t,
        fun j ↦ (hR k).2.2.1 j t, fun j ↦ (hR k).2.2.2 j t⟩
    · rintro ⟨t, ht⟩ p
      have hcum := (hM p t).2.2.2.2.2.1
      simp only [prevCumCap, ht, ↓reduceDIte] at hcum
      simp [a, hcum]
    · intro k t p
      simpa [sub_nonneg, a] using ((hR k).1 p t).2

/-- Exact objective identity between `M.toCaseStudyOptiGraph` (Figure
`\ref{fig:graph_case_study}`) and `M.firstStageCost + ∑ k, M.pi k * M.fullRecourseObj`. -/
theorem CapacityExpansionModel.toCaseStudyOptiGraph_obj_eq
    {P J : Type u} {K : Type*} {T : ℕ}
    [Fintype P] [Fintype J] [Fintype K] [DecidableEq K]
    (M : CapacityExpansionModel P J K T)
    (x y q : P → Fin T → ℝ) (pVar : K → P → Fin T → ℝ) (b s : K → J → Fin T → ℝ) :
    let a : ∀ n : Fin T ⊕ (K × Fin T), caseStudyNodeVar P J K T n → ℝ := fun n ↦ match n with
      | .inl t => Sum.elim (fun p ↦ x p t) (Sum.elim (fun p ↦ y p t) (fun p ↦ q p t))
      | .inr (k, t) => Sum.elim (fun p ↦ pVar k p t)
          (Sum.elim (fun j ↦ b k j t) (fun j ↦ s k j t))
    M.toCaseStudyOptiGraph.obj a =
      M.firstStageCost x y + ∑ k : K, M.pi k * M.fullRecourseObj k (pVar k) (b k) (s k) := by
  intro a
  simp only [CapacityExpansionModel.toCaseStudyOptiGraph,
    CapacityExpansionModel.firstStageCost_apply, CapacityExpansionModel.fullRecourseObj_apply, a,
    Sum.elim_inl, Sum.elim_inr]
  congr 1
  exact Finset.sum_comm

/-- **OptiGraph optimal-value equivalence (`main.tex:829-838`, Fig. `\ref{fig:graph_case_study}`)**:
under nonnegative scenario weights `π_k ≥ 0`, availabilities `A ≥ 0`, and demands `D ≥ 0`, the
optimal value of `M.toCaseStudyOptiGraph` equals the optimal two-stage stochastic objective
`sInf ((fun d ↦ M.twoStageObj d.1 d.2.1 d.2.2 (fun k q ↦ M.fullRecourseVal q k)) '' MasterFeas)`. -/
theorem CapacityExpansionModel.toCaseStudyOptiGraph_optVal_eq
    {P J : Type u} {K : Type*} {T : ℕ}
    [Fintype P] [Fintype J] [Fintype K] [DecidableEq K]
    (M : CapacityExpansionModel P J K T)
    (hPi : ∀ k : K, 0 ≤ M.pi k)
    (hA : ∀ k : K, ∀ j : J, ∀ t : Fin T, 0 ≤ M.A k j t)
    (hD : ∀ k : K, ∀ j : J, ∀ t : Fin T, 0 ≤ M.D k j t) :
    M.toCaseStudyOptiGraph.optVal =
      sInf ((fun d : (P → Fin T → ℝ) × (P → Fin T → ℝ) × (P → Fin T → ℝ) ↦
          M.twoStageObj d.1 d.2.1 d.2.2 (fun k q ↦ M.fullRecourseVal q k)) ''
        {d | M.IsMasterFeasible d.1 d.2.1 d.2.2}) := by
  classical
  let MasterFeas : Set ((P → Fin T → ℝ) × (P → Fin T → ℝ) × (P → Fin T → ℝ)) :=
    {d | M.IsMasterFeasible d.1 d.2.1 d.2.2}
  let L_first : ℝ := -(∑ p : P, ∑ t : Fin T, (|M.alpha p t| * max 0 (M.E_U p t) + |M.beta p t|))
  let L_rec : K → ℝ := fun k ↦ -(∑ t : Fin T, (∑ p : P, |M.sigma p t| * M.Q_U p t +
    ∑ j : J, |M.phi k j t| * M.A k j t + ∑ j : J, |M.gamma k j t| * M.D k j t))
  let L_tot : ℝ := L_first + ∑ k : K, M.pi k * L_rec k
  have hFirstLb : ∀ {x y q}, M.IsMasterFeasible x y q → L_first ≤ M.firstStageCost x y := by
    intro x y q hM
    rw [CapacityExpansionModel.firstStageCost_apply]
    dsimp [L_first]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hm := hM p t
    have hxMax : x p t ≤ max 0 (M.E_U p t) := by
      rcases hm.1 with hy | hy
      · have hx0 : x p t ≤ 0 := by simpa [hy] using hm.2.2.1
        exact hx0.trans (le_max_left _ _)
      · have hxU : x p t ≤ M.E_U p t := by simpa [hy] using hm.2.2.1
        exact hxU.trans (le_max_right _ _)
    have ha := abs_neg_mul_le_of_nonneg (a := M.alpha p t) hm.2.2.2.2.2.2 hxMax
    have hb : -|M.beta p t| ≤ M.beta p t * y p t := by
      rcases hm.1 with hy | hy
      · simp [hy]
      · simpa [hy] using neg_abs_le (M.beta p t)
    linarith
  have hRecObjLb : ∀ {q k pVar b s}, (∀ p t, q p t ≤ M.Q_U p t) →
      M.IsFullRecourseFeasible q k pVar b s → L_rec k ≤ M.fullRecourseObj k pVar b s := by
    intro q k pVar b s hqU ⟨hp, hb, hs, _⟩
    rw [CapacityExpansionModel.fullRecourseObj_apply]
    dsimp [L_rec]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hpSum : -(∑ p : P, |M.sigma p t| * M.Q_U p t) ≤ ∑ p : P, M.sigma p t * pVar p t := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun p _ ↦
        abs_neg_mul_le_of_nonneg (hp p t).1 ((hp p t).2.trans (hqU p t))
    have hbSum : -(∑ j : J, |M.phi k j t| * M.A k j t) ≤ ∑ j : J, M.phi k j t * b j t := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ ↦ abs_neg_mul_le_of_nonneg (hb j t).1 (hb j t).2
    have hsSum : -(∑ j : J, |M.gamma k j t| * M.D k j t) ≤
        ∑ j : J, -(M.gamma k j t * s j t) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h := abs_neg_mul_le_of_nonneg (a := -M.gamma k j t) (hs j t).1 (hs j t).2
      simpa [abs_neg, neg_mul] using h
    rw [Finset.sum_neg_distrib] at hsSum
    linarith
  have hZeroRec : ∀ {q} (_ : ∀ p t, 0 ≤ q p t) (k : K),
      M.IsFullRecourseFeasible q k 0 0 0 := fun hq k ↦
    ⟨fun p t ↦ ⟨le_rfl, hq p t⟩, fun j t ↦ ⟨le_rfl, hA k j t⟩,
      fun j t ↦ ⟨le_rfl, hD k j t⟩, fun j t ↦ by simp⟩
  have hMasterLb : ∀ {x y q}, M.IsMasterFeasible x y q →
      L_tot ≤ M.twoStageObj x y q (fun k q' ↦ M.fullRecourseVal q' k) := by
    intro x y q hM
    rw [CapacityExpansionModel.twoStageObj_apply]
    have hq0 : ∀ p t, 0 ≤ q p t := fun p t ↦ (hM p t).2.2.2.1
    have hqU : ∀ p t, q p t ≤ M.Q_U p t := fun p t ↦ (hM p t).2.2.2.2.1
    have hRecVal : ∀ k, L_rec k ≤ M.fullRecourseVal q k := fun k ↦ by
      rw [CapacityExpansionModel.fullRecourseVal_def]
      refine le_csInf ⟨0, (0, 0, 0), hZeroRec hq0 k, by simp⟩ ?_
      rintro _ ⟨⟨pVar, b, s⟩, hfeas, rfl⟩
      exact hRecObjLb hqU hfeas
    exact add_le_add (hFirstLb hM)
      (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hRecVal k) (hPi k))
  have hBddTwoStage : BddBelow ((fun d : (P → Fin T → ℝ) × (P → Fin T → ℝ) × (P → Fin T → ℝ) ↦
      M.twoStageObj d.1 d.2.1 d.2.2 (fun k q' ↦ M.fullRecourseVal q' k)) '' MasterFeas) := by
    refine ⟨L_tot, ?_⟩
    rintro _ ⟨⟨x, y, q⟩, hM, rfl⟩
    exact hMasterLb hM
  have hDecomp : ∀ a : ∀ n : Fin T ⊕ (K × Fin T), caseStudyNodeVar P J K T n → ℝ,
      ∃ (x y q : P → Fin T → ℝ) (pVar : K → P → Fin T → ℝ) (b s : K → J → Fin T → ℝ),
        a = fun n ↦ match n with
          | .inl t => Sum.elim (fun p ↦ x p t) (Sum.elim (fun p ↦ y p t) (fun p ↦ q p t))
          | .inr (k, t) => Sum.elim (fun p ↦ pVar k p t)
              (Sum.elim (fun j ↦ b k j t) (fun j ↦ s k j t)) := by
    intro a
    refine ⟨fun p t ↦ a (.inl t) (.inl p), fun p t ↦ a (.inl t) (.inr (.inl p)),
      fun p t ↦ a (.inl t) (.inr (.inr p)), fun k p t ↦ a (.inr (k, t)) (.inl p),
      fun k j t ↦ a (.inr (k, t)) (.inr (.inl j)), fun k j t ↦ a (.inr (k, t)) (.inr (.inr j)), ?_⟩
    funext n
    rcases n with t | ⟨k, t⟩
    · ext (p | p | p) <;> rfl
    · ext (p | j | j) <;> rfl
  have hGraphLb : ∀ a, M.toCaseStudyOptiGraph.IsFeasible a →
      L_tot ≤ M.toCaseStudyOptiGraph.obj a := by
    intro a ha
    obtain ⟨x, y, q, pVar, b, s, haEq⟩ := hDecomp a
    rw [haEq] at ha ⊢
    obtain ⟨hM, hR⟩ := (M.toCaseStudyOptiGraph_isFeasible_iff x y q pVar b s).mp ha
    rw [M.toCaseStudyOptiGraph_obj_eq x y q pVar b s]
    have hLe : M.twoStageObj x y q (fun k q' ↦ M.fullRecourseVal q' k) ≤
        M.firstStageCost x y + ∑ k : K, M.pi k * M.fullRecourseObj k (pVar k) (b k) (s k) := by
      rw [CapacityExpansionModel.twoStageObj_apply]
      refine add_le_add_right (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hPi k)) _
      rw [CapacityExpansionModel.fullRecourseVal_def]
      exact csInf_le M.bddBelow_fullRecourse ⟨(pVar k, b k, s k), hR k, rfl⟩
    exact (hMasterLb hM).trans hLe
  have hBddGraph : BddBelow (M.toCaseStudyOptiGraph.obj '' M.toCaseStudyOptiGraph.feasibleSet) := by
    refine ⟨L_tot, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact hGraphLb a ha
  by_cases hNe : MasterFeas.Nonempty
  · have hGraphNe : M.toCaseStudyOptiGraph.feasibleSet.Nonempty := by
      obtain ⟨⟨x, y, q⟩, hM⟩ := hNe
      let a : ∀ n : Fin T ⊕ (K × Fin T), caseStudyNodeVar P J K T n → ℝ := fun n ↦ match n with
        | .inl t => Sum.elim (fun p ↦ x p t) (Sum.elim (fun p ↦ y p t) (fun p ↦ q p t))
        | .inr (k, t) => Sum.elim (fun p ↦ (0 : K → P → Fin T → ℝ) k p t)
            (Sum.elim (fun j ↦ (0 : K → J → Fin T → ℝ) k j t)
              (fun j ↦ (0 : K → J → Fin T → ℝ) k j t))
      refine ⟨a, (M.toCaseStudyOptiGraph_isFeasible_iff x y q 0 0 0).mpr ⟨hM, fun k ↦ ?_⟩⟩
      exact hZeroRec (fun p t ↦ (hM p t).2.2.2.1) k
    rw [OptiGraph.optVal_def]
    refine le_antisymm ?_ ?_
    · refine le_csInf (hNe.image _) ?_
      rintro _ ⟨⟨x, y, q⟩, hM, rfl⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hPiSum : 0 ≤ ∑ k : K, M.pi k := Finset.sum_nonneg fun k _ ↦ hPi k
      let δ : ℝ := ε / ((∑ k : K, M.pi k) + 1)
      have hδ : 0 < δ := div_pos hε (by positivity)
      have hPick : ∀ k : K, ∃ v : (P → Fin T → ℝ) × (J → Fin T → ℝ) × (J → Fin T → ℝ),
          M.IsFullRecourseFeasible q k v.1 v.2.1 v.2.2 ∧
          M.fullRecourseObj k v.1 v.2.1 v.2.2 < M.fullRecourseVal q k + δ := by
        intro k
        have hNeK : {v : (P → Fin T → ℝ) × (J → Fin T → ℝ) × (J → Fin T → ℝ) |
            M.IsFullRecourseFeasible q k v.1 v.2.1 v.2.2}.Nonempty :=
          ⟨(0, 0, 0), hZeroRec (fun p t ↦ (hM p t).2.2.2.1) k⟩
        obtain ⟨_, ⟨v, hv, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hNeK.image _)
          (lt_add_of_pos_right _ hδ)
        rw [← M.fullRecourseVal_def q k] at hlt
        exact ⟨v, hv, hlt⟩
      choose vk hvk_feas hvk_lt using hPick
      let pVar : K → P → Fin T → ℝ := fun k ↦ (vk k).1
      let b : K → J → Fin T → ℝ := fun k ↦ (vk k).2.1
      let s : K → J → Fin T → ℝ := fun k ↦ (vk k).2.2
      let a : ∀ n : Fin T ⊕ (K × Fin T), caseStudyNodeVar P J K T n → ℝ := fun n ↦ match n with
        | .inl t => Sum.elim (fun p ↦ x p t) (Sum.elim (fun p ↦ y p t) (fun p ↦ q p t))
        | .inr (k, t) => Sum.elim (fun p ↦ pVar k p t)
            (Sum.elim (fun j ↦ b k j t) (fun j ↦ s k j t))
      have haFeas : M.toCaseStudyOptiGraph.IsFeasible a :=
        (M.toCaseStudyOptiGraph_isFeasible_iff x y q pVar b s).mpr ⟨hM, hvk_feas⟩
      have hOptLe : M.toCaseStudyOptiGraph.optVal ≤ M.toCaseStudyOptiGraph.obj a :=
        OptiGraph.optVal_le hBddGraph haFeas
      rw [M.toCaseStudyOptiGraph_obj_eq x y q pVar b s] at hOptLe
      have hSumLe : ∑ k : K, M.pi k * M.fullRecourseObj k (pVar k) (b k) (s k) ≤
          ∑ k : K, M.pi k * (M.fullRecourseVal q k + δ) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hvk_lt k).le (hPi k)
      have hSumSplit : ∑ k : K, M.pi k * (M.fullRecourseVal q k + δ) =
          (∑ k : K, M.pi k * M.fullRecourseVal q k) + (∑ k : K, M.pi k) * δ := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hMulLe : (∑ k : K, M.pi k) * δ ≤ ε := by
        dsimp [δ]
        have hpos : (0 : ℝ) < (∑ k : K, M.pi k) + 1 := by positivity
        rw [mul_div_assoc', div_le_iff₀ hpos]
        nlinarith
      dsimp only
      rw [CapacityExpansionModel.twoStageObj_apply]
      rw [OptiGraph.optVal_def] at hOptLe
      linarith
    · refine le_csInf (hGraphNe.image _) ?_
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨x, y, q, pVar, b, s, haEq⟩ := hDecomp a
      rw [haEq] at ha ⊢
      obtain ⟨hM, hR⟩ := (M.toCaseStudyOptiGraph_isFeasible_iff x y q pVar b s).mp ha
      rw [M.toCaseStudyOptiGraph_obj_eq x y q pVar b s]
      have hBase : sInf ((fun d : (P → Fin T → ℝ) × (P → Fin T → ℝ) × (P → Fin T → ℝ) ↦
          M.twoStageObj d.1 d.2.1 d.2.2 (fun k q' ↦ M.fullRecourseVal q' k)) '' MasterFeas) ≤
          M.twoStageObj x y q (fun k q' ↦ M.fullRecourseVal q' k) :=
        csInf_le hBddTwoStage ⟨(x, y, q), hM, rfl⟩
      have hRec : M.twoStageObj x y q (fun k q' ↦ M.fullRecourseVal q' k) ≤
          M.firstStageCost x y + ∑ k : K, M.pi k * M.fullRecourseObj k (pVar k) (b k) (s k) := by
        rw [CapacityExpansionModel.twoStageObj_apply]
        refine add_le_add_right (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hPi k)) _
        rw [CapacityExpansionModel.fullRecourseVal_def]
        exact csInf_le M.bddBelow_fullRecourse ⟨(pVar k, b k, s k), hR k, rfl⟩
      exact hBase.trans hRec
  · have hMasterEmpty : MasterFeas = ∅ := Set.not_nonempty_iff_eq_empty.mp hNe
    dsimp [MasterFeas] at hMasterEmpty
    have hGraphEmpty : M.toCaseStudyOptiGraph.feasibleSet = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro a ha
      obtain ⟨x, y, q, pVar, b, s, haEq⟩ := hDecomp a
      rw [haEq] at ha
      obtain ⟨hM, _⟩ := (M.toCaseStudyOptiGraph_isFeasible_iff x y q pVar b s).mp ha
      exact hNe ⟨(x, y, q), hM⟩
    rw [OptiGraph.optVal_def, hGraphEmpty, hMasterEmpty]
    simp

end CaseStudyOptiGraphSection

end CapacityExpansionSection

end Papers.arxiv_2508_01100
