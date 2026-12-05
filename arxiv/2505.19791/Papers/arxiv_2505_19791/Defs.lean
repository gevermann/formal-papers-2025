/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ioannis Markou, "Opinion dynamics for an increasing population of agents. A symmetric continuous
agent model.", arXiv:2505.19791v1 (2025-05-26), https://arxiv.org/abs/2505.19791v1. Original paper
copyright (c) 2025 Ioannis Markou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2505_19791/README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

/-!
# Definitions for Continuous Consensus Models with Population Growth

This module defines the canonical mathematical objects, operators, solution notions, moments,
dissipation functionals, and asymptotic conditions for the microscopic and kinetic symmetric
continuous-agent consensus models with population growth studied in `arXiv:2505.19791v1`.

## Main declarations

* `Papers.arxiv_2505_19791.HasPopulationGrowth`,
  `Papers.arxiv_2505_19791.populationGrowthInv`: the population growth equation
  `\dot{N}_t = b(t, N_t) N_t` and generalized inverse `N⁻¹(s)`.
* `Papers.arxiv_2505_19791.consensusDomain`, `Papers.arxiv_2505_19791.consensusDomain₁`,
  `Papers.arxiv_2505_19791.consensusDomain₂`: the expanding domain `D_T = D_{T₁} ∪ D_{T₂}`.
* `Papers.arxiv_2505_19791.IsLipschitzCommWeight`, `Papers.arxiv_2505_19791.IsTypeICommWeight`,
  `Papers.arxiv_2505_19791.IsTypeIICommWeight`,
  `Papers.arxiv_2505_19791.IsStrictlyUnitSupportedCommWeight`: Lipschitz, everywhere-positive
  bounded (Type I), and compactly supported (Type II) communication weights.
* `Papers.arxiv_2505_19791.consensusKernelField`,
  `Papers.arxiv_2505_19791.consensusIntegralOp`,
  `Papers.arxiv_2505_19791.IsMildConsensusSolution`,
  `Papers.arxiv_2505_19791.IsClassicalConsensusSolution`: microscopic interaction field,
  forward-integration operator, mild solutions, and classical solutions on
  `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2505_19791.microMomentZero`, `Papers.arxiv_2505_19791.microMomentOne`,
  `Papers.arxiv_2505_19791.microMomentTwo`, `Papers.arxiv_2505_19791.microDissipation`,
  `Papers.arxiv_2505_19791.microVariance`, `Papers.arxiv_2505_19791.microVarianceCenter`,
  `Papers.arxiv_2505_19791.microBoundaryVariance`,
  `Papers.arxiv_2505_19791.microAvgBoundaryDistSq`,
  `Papers.arxiv_2505_19791.HasC1Asymptotic`,
  `Papers.arxiv_2505_19791.HasC1PrimeAsymptotic`: microscopic moments, variance functionals,
  and incoming-opinion conditions `(C1)` and `(C1')`.
* `Papers.arxiv_2505_19791.microEmpiricalMeasure`,
  `Papers.arxiv_2505_19791.kineticVelocity`,
  `Papers.arxiv_2505_19791.IsKineticConsensusWeakSolution`,
  `Papers.arxiv_2505_19791.kineticMomentZero`,
  `Papers.arxiv_2505_19791.kineticMomentOne`, `Papers.arxiv_2505_19791.kineticMomentTwo`,
  `Papers.arxiv_2505_19791.kineticDissipation`, `Papers.arxiv_2505_19791.kineticVariance`:
  empirical measure, kinetic interaction kernel, distributional weak solution in
  `TauCeti.WassersteinSpace 1`, and kinetic moments/dissipation/variance.

## Source correspondence

* Section 1 (Equation (1)): `HasPopulationGrowth`.
* Section 2 (Equations (3)–(7), Definition 1):
  `IsLipschitzCommWeight`, `IsTypeICommWeight`, `IsTypeIICommWeight`, `populationGrowthInv`,
  `consensusDomain`, `consensusDomain₁`, `consensusDomain₂`, `consensusKernelField`,
  `consensusIntegralOp`, `IsMildConsensusSolution`, `IsClassicalConsensusSolution`,
  `HasC1Asymptotic`, `HasC1PrimeAsymptotic`.
* Sections 4–5 (microscopic moments and variance functionals):
  `microMomentZero`, `microMomentOne`, `microMomentTwo`, `microDissipation`, `microVariance`,
  `microVarianceCenter`, `microBoundaryVariance`, `microAvgBoundaryDistSq`.
* Section 6 (kinetic equation, empirical measure, weak formulation, Definition 2):
  `microEmpiricalMeasure`, `kineticVelocity`, `IsKineticConsensusWeakSolution`,
  `kineticMomentZero`, `kineticMomentOne`, `kineticMomentTwo`, `kineticDissipation`,
  `kineticVariance`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2505_19791

section PopulationGrowth

/-- A function `N : ℝ → ℝ` satisfies the **population growth equation** `\dot{N}_t = b(t, N_t) N_t`
on `[0, ∞)` with positive initial population `N 0 > 0` and continuous nonnegative growth rate
`b : ℝ → ℝ → ℝ` on `[0, ∞) × ℝ`. -/
def HasPopulationGrowth (b : ℝ → ℝ → ℝ) (N : ℝ → ℝ) : Prop :=
  0 < N 0 ∧
  ContinuousOn (Function.uncurry b) (Ici 0 ×ˢ univ) ∧
  (∀ t ≥ (0 : ℝ), ∀ n ≥ (0 : ℝ), 0 ≤ b t n) ∧
  ∀ t ≥ (0 : ℝ), HasDerivWithinAt N (b t (N t) * N t) (Ici 0) t

/-- Definitional unfolding of `Papers.arxiv_2505_19791.HasPopulationGrowth`. -/
theorem hasPopulationGrowth_def (b : ℝ → ℝ → ℝ) (N : ℝ → ℝ) :
    HasPopulationGrowth b N =
      (0 < N 0 ∧
        ContinuousOn (Function.uncurry b) (Ici 0 ×ˢ univ) ∧
        (∀ t ≥ (0 : ℝ), ∀ n ≥ (0 : ℝ), 0 ≤ b t n) ∧
        ∀ t ≥ (0 : ℝ), HasDerivWithinAt N (b t (N t) * N t) (Ici 0) t) :=
  by rfl

/-- Characterization of `Papers.arxiv_2505_19791.HasPopulationGrowth`. -/
@[simp, grind =]
theorem hasPopulationGrowth_iff (b : ℝ → ℝ → ℝ) (N : ℝ → ℝ) :
    HasPopulationGrowth b N ↔
      0 < N 0 ∧
      ContinuousOn (Function.uncurry b) (Ici 0 ×ˢ univ) ∧
      (∀ t ≥ (0 : ℝ), ∀ n ≥ (0 : ℝ), 0 ≤ b t n) ∧
      ∀ t ≥ (0 : ℝ), HasDerivWithinAt N (b t (N t) * N t) (Ici 0) t :=
  Iff.rfl

theorem HasPopulationGrowth.zero_pos {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ} (hN : HasPopulationGrowth b N) :
    0 < N 0 :=
  hN.1

theorem HasPopulationGrowth.continuousOn_b {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
    (hN : HasPopulationGrowth b N) : ContinuousOn (Function.uncurry b) (Ici 0 ×ˢ univ) :=
  hN.2.1

theorem HasPopulationGrowth.b_nonneg {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ} (hN : HasPopulationGrowth b N) :
    ∀ t ≥ (0 : ℝ), ∀ n ≥ (0 : ℝ), 0 ≤ b t n :=
  hN.2.2.1

theorem HasPopulationGrowth.hasDerivWithinAt {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
    (hN : HasPopulationGrowth b N) :
    ∀ t ≥ (0 : ℝ), HasDerivWithinAt N (b t (N t) * N t) (Ici 0) t :=
  hN.2.2.2

/-- The generalized inverse `N⁻¹(s) := inf {t ≥ 0 : N t > s}` of a nondecreasing population
profile `N`. -/
def populationGrowthInv (N : ℝ → ℝ) (s : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ s < N t}

/-- Definitional unfolding of `Papers.arxiv_2505_19791.populationGrowthInv`. -/
theorem populationGrowthInv_def (N : ℝ → ℝ) (s : ℝ) :
    populationGrowthInv N s = sInf {t : ℝ | 0 ≤ t ∧ s < N t} :=
  by rfl

/-- The time-expanding microscopic domain `D_T := {(s, t) : 0 ≤ t ≤ T, 0 ≤ s ≤ N_t}`. -/
def consensusDomain (N : ℝ → ℝ) (T : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ T ∧ 0 ≤ p.1 ∧ p.1 ≤ N p.2}

/-- Definitional unfolding of `Papers.arxiv_2505_19791.consensusDomain`. -/
theorem consensusDomain_def (N : ℝ → ℝ) (T : ℝ) :
    consensusDomain N T = {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ T ∧ 0 ≤ p.1 ∧ p.1 ≤ N p.2} :=
  by rfl

@[simp, grind =]
theorem mem_consensusDomain_iff {N : ℝ → ℝ} {T : ℝ} {p : ℝ × ℝ} :
    p ∈ consensusDomain N T ↔ 0 ≤ p.2 ∧ p.2 ≤ T ∧ 0 ≤ p.1 ∧ p.1 ≤ N p.2 :=
  Iff.rfl

/-- The initial-agent subdomain `D_{T₁} := {(s, t) : 0 ≤ s ≤ N₀, 0 ≤ t ≤ T}`. -/
def consensusDomain₁ (N : ℝ → ℝ) (T : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ N 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ T}

/-- Definitional unfolding of `Papers.arxiv_2505_19791.consensusDomain₁`. -/
theorem consensusDomain₁_def (N : ℝ → ℝ) (T : ℝ) :
    consensusDomain₁ N T = {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ N 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ T} :=
  by rfl

@[simp, grind =]
theorem mem_consensusDomain₁_iff {N : ℝ → ℝ} {T : ℝ} {p : ℝ × ℝ} :
    p ∈ consensusDomain₁ N T ↔ 0 ≤ p.1 ∧ p.1 ≤ N 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ T :=
  Iff.rfl

/-- The incoming-agent subdomain `D_{T₂} := {(s, t) : N₀ < s ≤ N_T, N⁻¹(s) ≤ t ≤ T}`. -/
def consensusDomain₂ (N : ℝ → ℝ) (T : ℝ) : Set (ℝ × ℝ) :=
  {p | N 0 < p.1 ∧ p.1 ≤ N T ∧ populationGrowthInv N p.1 ≤ p.2 ∧ p.2 ≤ T}

/-- Definitional unfolding of `Papers.arxiv_2505_19791.consensusDomain₂`. -/
theorem consensusDomain₂_def (N : ℝ → ℝ) (T : ℝ) :
    consensusDomain₂ N T =
      {p : ℝ × ℝ | N 0 < p.1 ∧ p.1 ≤ N T ∧ populationGrowthInv N p.1 ≤ p.2 ∧ p.2 ≤ T} :=
  by rfl

@[simp, grind =]
theorem mem_consensusDomain₂_iff {N : ℝ → ℝ} {T : ℝ} {p : ℝ × ℝ} :
    p ∈ consensusDomain₂ N T ↔
      N 0 < p.1 ∧ p.1 ≤ N T ∧ populationGrowthInv N p.1 ≤ p.2 ∧ p.2 ≤ T :=
  Iff.rfl

end PopulationGrowth

section CommWeight

/-- A communication weight `ψ : ℝ → ℝ` is nonnegative and Lipschitz on `[0, ∞)` with constant
`Lψ ≥ 0`. -/
def IsLipschitzCommWeight (ψ : ℝ → ℝ) (Lψ : ℝ) : Prop :=
  0 ≤ Lψ ∧
  (∀ r ≥ (0 : ℝ), 0 ≤ ψ r) ∧
  ∀ r₁ ≥ (0 : ℝ), ∀ r₂ ≥ (0 : ℝ), |ψ r₁ - ψ r₂| ≤ Lψ * |r₁ - r₂|

/-- Definitional unfolding of `Papers.arxiv_2505_19791.IsLipschitzCommWeight`. -/
theorem isLipschitzCommWeight_def (ψ : ℝ → ℝ) (Lψ : ℝ) :
    IsLipschitzCommWeight ψ Lψ =
      (0 ≤ Lψ ∧
        (∀ r ≥ (0 : ℝ), 0 ≤ ψ r) ∧
        ∀ r₁ ≥ (0 : ℝ), ∀ r₂ ≥ (0 : ℝ), |ψ r₁ - ψ r₂| ≤ Lψ * |r₁ - r₂|) :=
  by rfl

@[simp, grind =]
theorem isLipschitzCommWeight_iff (ψ : ℝ → ℝ) (Lψ : ℝ) :
    IsLipschitzCommWeight ψ Lψ ↔
      0 ≤ Lψ ∧
      (∀ r ≥ (0 : ℝ), 0 ≤ ψ r) ∧
      ∀ r₁ ≥ (0 : ℝ), ∀ r₂ ≥ (0 : ℝ), |ψ r₁ - ψ r₂| ≤ Lψ * |r₁ - r₂| :=
  Iff.rfl

theorem IsLipschitzCommWeight.lipConst_nonneg {ψ : ℝ → ℝ} {Lψ : ℝ}
    (hψ : IsLipschitzCommWeight ψ Lψ) : 0 ≤ Lψ :=
  hψ.1

theorem IsLipschitzCommWeight.nonneg {ψ : ℝ → ℝ} {Lψ : ℝ} (hψ : IsLipschitzCommWeight ψ Lψ) :
    ∀ r ≥ (0 : ℝ), 0 ≤ ψ r :=
  hψ.2.1

theorem IsLipschitzCommWeight.lip {ψ : ℝ → ℝ} {Lψ : ℝ} (hψ : IsLipschitzCommWeight ψ Lψ) :
    ∀ r₁ ≥ (0 : ℝ), ∀ r₂ ≥ (0 : ℝ), |ψ r₁ - ψ r₂| ≤ Lψ * |r₁ - r₂| :=
  hψ.2.2

/-- A **Type I** communication weight: Lipschitz on `[0, ∞)`, everywhere strictly positive
(`ψ r > 0` for `r ≥ 0`), and uniformly bounded above by `ψM`. -/
def IsTypeICommWeight (ψ : ℝ → ℝ) (Lψ ψM : ℝ) : Prop :=
  IsLipschitzCommWeight ψ Lψ ∧
  (∀ r ≥ (0 : ℝ), 0 < ψ r) ∧
  (∀ r ≥ (0 : ℝ), ψ r ≤ ψM)

/-- Definitional unfolding of `Papers.arxiv_2505_19791.IsTypeICommWeight`. -/
theorem isTypeICommWeight_def (ψ : ℝ → ℝ) (Lψ ψM : ℝ) :
    IsTypeICommWeight ψ Lψ ψM =
      (IsLipschitzCommWeight ψ Lψ ∧
        (∀ r ≥ (0 : ℝ), 0 < ψ r) ∧
        (∀ r ≥ (0 : ℝ), ψ r ≤ ψM)) :=
  by rfl

@[simp, grind =]
theorem isTypeICommWeight_iff (ψ : ℝ → ℝ) (Lψ ψM : ℝ) :
    IsTypeICommWeight ψ Lψ ψM ↔
      IsLipschitzCommWeight ψ Lψ ∧
      (∀ r ≥ (0 : ℝ), 0 < ψ r) ∧
      (∀ r ≥ (0 : ℝ), ψ r ≤ ψM) :=
  Iff.rfl

theorem IsTypeICommWeight.isLipschitz {ψ : ℝ → ℝ} {Lψ ψM : ℝ}
    (hψ : IsTypeICommWeight ψ Lψ ψM) : IsLipschitzCommWeight ψ Lψ :=
  hψ.1

theorem IsTypeICommWeight.pos {ψ : ℝ → ℝ} {Lψ ψM : ℝ} (hψ : IsTypeICommWeight ψ Lψ ψM) :
    ∀ r ≥ (0 : ℝ), 0 < ψ r :=
  hψ.2.1

theorem IsTypeICommWeight.le {ψ : ℝ → ℝ} {Lψ ψM : ℝ} (hψ : IsTypeICommWeight ψ Lψ ψM) :
    ∀ r ≥ (0 : ℝ), ψ r ≤ ψM :=
  hψ.2.2

/-- A **Type II** communication weight: Lipschitz on `[0, ∞)`, nonnegative, and supported in
`[0, 1]` (vanishing for `r ≥ 1`). -/
def IsTypeIICommWeight (ψ : ℝ → ℝ) (Lψ : ℝ) : Prop :=
  IsLipschitzCommWeight ψ Lψ ∧ ∀ r : ℝ, 1 ≤ r → ψ r = 0

/-- Definitional unfolding of `Papers.arxiv_2505_19791.IsTypeIICommWeight`. -/
theorem isTypeIICommWeight_def (ψ : ℝ → ℝ) (Lψ : ℝ) :
    IsTypeIICommWeight ψ Lψ =
      (IsLipschitzCommWeight ψ Lψ ∧ ∀ r : ℝ, 1 ≤ r → ψ r = 0) :=
  by rfl

@[simp, grind =]
theorem isTypeIICommWeight_iff (ψ : ℝ → ℝ) (Lψ : ℝ) :
    IsTypeIICommWeight ψ Lψ ↔
      IsLipschitzCommWeight ψ Lψ ∧ ∀ r : ℝ, 1 ≤ r → ψ r = 0 :=
  Iff.rfl

theorem IsTypeIICommWeight.isLipschitz {ψ : ℝ → ℝ} {Lψ : ℝ}
    (hψ : IsTypeIICommWeight ψ Lψ) : IsLipschitzCommWeight ψ Lψ :=
  hψ.1

theorem IsTypeIICommWeight.eq_zero_of_one_le {ψ : ℝ → ℝ} {Lψ : ℝ}
    (hψ : IsTypeIICommWeight ψ Lψ) {r : ℝ} (hr : 1 ≤ r) : ψ r = 0 :=
  hψ.2 r hr

/-- A **strictly unit-supported Type II** communication weight: Lipschitz, vanishing for `r ≥ 1`,
and strictly positive on `[0, 1)`. -/
def IsStrictlyUnitSupportedCommWeight (ψ : ℝ → ℝ) (Lψ : ℝ) : Prop :=
  IsTypeIICommWeight ψ Lψ ∧ ∀ r ∈ Ico (0 : ℝ) 1, 0 < ψ r

/-- Definitional unfolding of `Papers.arxiv_2505_19791.IsStrictlyUnitSupportedCommWeight`. -/
theorem isStrictlyUnitSupportedCommWeight_def (ψ : ℝ → ℝ) (Lψ : ℝ) :
    IsStrictlyUnitSupportedCommWeight ψ Lψ =
      (IsTypeIICommWeight ψ Lψ ∧ ∀ r ∈ Ico (0 : ℝ) 1, 0 < ψ r) :=
  by rfl

@[simp, grind =]
theorem isStrictlyUnitSupportedCommWeight_iff (ψ : ℝ → ℝ) (Lψ : ℝ) :
    IsStrictlyUnitSupportedCommWeight ψ Lψ ↔
      IsTypeIICommWeight ψ Lψ ∧ ∀ r ∈ Ico (0 : ℝ) 1, 0 < ψ r :=
  Iff.rfl

theorem IsStrictlyUnitSupportedCommWeight.isTypeII {ψ : ℝ → ℝ} {Lψ : ℝ}
    (hψ : IsStrictlyUnitSupportedCommWeight ψ Lψ) : IsTypeIICommWeight ψ Lψ :=
  hψ.1

theorem IsStrictlyUnitSupportedCommWeight.pos_on {ψ : ℝ → ℝ} {Lψ : ℝ}
    (hψ : IsStrictlyUnitSupportedCommWeight ψ Lψ) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) : 0 < ψ r :=
  hψ.2 r hr

end CommWeight

section Microscopic

variable {d : ℕ}

/-- The symmetric microscopic interaction field
`(N t)⁻¹ • ∫ s' in 0..N t, ψ ‖x t s' - x t s‖ • (x t s' - x t s)`. -/
def consensusKernelField (ψ : ℝ → ℝ) (N : ℝ → ℝ)
    (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (t s : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (N t)⁻¹ • ∫ s' in (0 : ℝ)..N t, ψ ‖x t s' - x t s‖ • (x t s' - x t s)

/-- Definitional unfolding of `Papers.arxiv_2505_19791.consensusKernelField`. -/
theorem consensusKernelField_def (ψ : ℝ → ℝ) (N : ℝ → ℝ)
    (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (t s : ℝ) :
    consensusKernelField ψ N x t s =
      (N t)⁻¹ • ∫ s' in (0 : ℝ)..N t, ψ ‖x t s' - x t s‖ • (x t s' - x t s) :=
  by rfl

/-- The forward-time Picard/Duhamel integration operator `K` on `D_T` defined by
`\eqref{eq: Proper}`: integrating from `0` on `D_{T₁}` (`s ≤ N₀`) and from `N⁻¹(s)` on `D_{T₂}`
(`s > N₀`). -/
def consensusIntegralOp (ψ : ℝ → ℝ) (N : ℝ → ℝ)
    (x₀ : ℝ → EuclideanSpace ℝ (Fin d))
    (X : ℝ → ℝ → EuclideanSpace ℝ (Fin d))
    (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (t s : ℝ) : EuclideanSpace ℝ (Fin d) :=
  if s ≤ N 0 then
    x₀ s + ∫ t' in (0 : ℝ)..t, consensusKernelField ψ N x t' s
  else
    X (populationGrowthInv N s) s +
      ∫ t' in (populationGrowthInv N s)..t, consensusKernelField ψ N x t' s

/-- Definitional unfolding of `Papers.arxiv_2505_19791.consensusIntegralOp`. -/
theorem consensusIntegralOp_def (ψ : ℝ → ℝ) (N : ℝ → ℝ)
    (x₀ : ℝ → EuclideanSpace ℝ (Fin d))
    (X : ℝ → ℝ → EuclideanSpace ℝ (Fin d))
    (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (t s : ℝ) :
    consensusIntegralOp ψ N x₀ X x t s =
      if s ≤ N 0 then
        x₀ s + ∫ t' in (0 : ℝ)..t, consensusKernelField ψ N x t' s
      else
        X (populationGrowthInv N s) s +
          ∫ t' in (populationGrowthInv N s)..t, consensusKernelField ψ N x t' s :=
  by rfl

@[simp, grind =]
theorem consensusIntegralOp_of_le (ψ : ℝ → ℝ) (N : ℝ → ℝ)
    (x₀ : ℝ → EuclideanSpace ℝ (Fin d)) (X : ℝ → ℝ → EuclideanSpace ℝ (Fin d))
    (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) {t s : ℝ} (hs : s ≤ N 0) :
    consensusIntegralOp ψ N x₀ X x t s =
      x₀ s + ∫ t' in (0 : ℝ)..t, consensusKernelField ψ N x t' s := by
  simp [consensusIntegralOp, hs]

@[simp, grind =]
theorem consensusIntegralOp_of_gt (ψ : ℝ → ℝ) (N : ℝ → ℝ)
    (x₀ : ℝ → EuclideanSpace ℝ (Fin d)) (X : ℝ → ℝ → EuclideanSpace ℝ (Fin d))
    (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) {t s : ℝ} (hs : N 0 < s) :
    consensusIntegralOp ψ N x₀ X x t s =
      X (populationGrowthInv N s) s +
        ∫ t' in (populationGrowthInv N s)..t, consensusKernelField ψ N x t' s := by
  simp [consensusIntegralOp, not_le_of_gt hs]

/-- A **mild solution** on `[0, T]` is a bounded jointly measurable profile `x : ℝ → ℝ → ℝ^d` on
`D_T` satisfying the forward-integration identity `\eqref{eq: Proper}` for every `(s, t) ∈ D_T`. -/
def IsMildConsensusSolution (ψ : ℝ → ℝ) (N : ℝ → ℝ)
    (x₀ : ℝ → EuclideanSpace ℝ (Fin d))
    (X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  Measurable (Function.uncurry x) ∧
  (∃ M : ℝ, ∀ p ∈ consensusDomain N T, ‖x p.2 p.1‖ ≤ M) ∧
  ∀ p ∈ consensusDomain N T, x p.2 p.1 = consensusIntegralOp ψ N x₀ X x p.2 p.1

/-- Definitional unfolding of `Papers.arxiv_2505_19791.IsMildConsensusSolution`. -/
theorem isMildConsensusSolution_def (ψ : ℝ → ℝ) (N : ℝ → ℝ)
    (x₀ : ℝ → EuclideanSpace ℝ (Fin d)) (X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsMildConsensusSolution ψ N x₀ X T x =
      (Measurable (Function.uncurry x) ∧
        (∃ M : ℝ, ∀ p ∈ consensusDomain N T, ‖x p.2 p.1‖ ≤ M) ∧
        ∀ p ∈ consensusDomain N T, x p.2 p.1 = consensusIntegralOp ψ N x₀ X x p.2 p.1) :=
  by rfl

@[simp, grind =]
theorem isMildConsensusSolution_iff (ψ : ℝ → ℝ) (N : ℝ → ℝ)
    (x₀ : ℝ → EuclideanSpace ℝ (Fin d)) (X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsMildConsensusSolution ψ N x₀ X T x ↔
      Measurable (Function.uncurry x) ∧
      (∃ M : ℝ, ∀ p ∈ consensusDomain N T, ‖x p.2 p.1‖ ≤ M) ∧
      ∀ p ∈ consensusDomain N T, x p.2 p.1 = consensusIntegralOp ψ N x₀ X x p.2 p.1 :=
  Iff.rfl

/-- A **classical solution** on `[0, T]` is a bounded jointly measurable profile `x` on `D_T`
that is differentiable in time along every agent trajectory inside `D_T`, solves
`\eqref{eq: conses_symm}`, matches `x₀` on `[0, N₀]` at `t = 0`, and satisfies the moving boundary
condition `x t (N t) = X t (N t)` for `0 ≤ t ≤ T`. -/
def IsClassicalConsensusSolution (ψ : ℝ → ℝ) (N : ℝ → ℝ)
    (x₀ : ℝ → EuclideanSpace ℝ (Fin d))
    (X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  Measurable (Function.uncurry x) ∧
  (∃ M : ℝ, ∀ p ∈ consensusDomain N T, ‖x p.2 p.1‖ ≤ M) ∧
  (∀ s ∈ Icc (0 : ℝ) (N 0), x 0 s = x₀ s) ∧
  (∀ t ∈ Icc (0 : ℝ) T, x t (N t) = X t (N t)) ∧
  (∀ p ∈ consensusDomain₁ N T,
    HasDerivWithinAt (fun t ↦ x t p.1) (consensusKernelField ψ N x p.2 p.1) (Icc 0 T) p.2) ∧
  (∀ p ∈ consensusDomain₂ N T,
    HasDerivWithinAt (fun t ↦ x t p.1) (consensusKernelField ψ N x p.2 p.1)
      (Icc (populationGrowthInv N p.1) T) p.2)

/-- Definitional unfolding of `Papers.arxiv_2505_19791.IsClassicalConsensusSolution`. -/
theorem isClassicalConsensusSolution_def (ψ : ℝ → ℝ) (N : ℝ → ℝ)
    (x₀ : ℝ → EuclideanSpace ℝ (Fin d)) (X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsClassicalConsensusSolution ψ N x₀ X T x =
      (Measurable (Function.uncurry x) ∧
        (∃ M : ℝ, ∀ p ∈ consensusDomain N T, ‖x p.2 p.1‖ ≤ M) ∧
        (∀ s ∈ Icc (0 : ℝ) (N 0), x 0 s = x₀ s) ∧
        (∀ t ∈ Icc (0 : ℝ) T, x t (N t) = X t (N t)) ∧
        (∀ p ∈ consensusDomain₁ N T,
          HasDerivWithinAt (fun t ↦ x t p.1) (consensusKernelField ψ N x p.2 p.1) (Icc 0 T) p.2) ∧
        (∀ p ∈ consensusDomain₂ N T,
          HasDerivWithinAt (fun t ↦ x t p.1) (consensusKernelField ψ N x p.2 p.1)
            (Icc (populationGrowthInv N p.1) T) p.2)) :=
  by rfl

@[simp, grind =]
theorem isClassicalConsensusSolution_iff (ψ : ℝ → ℝ) (N : ℝ → ℝ)
    (x₀ : ℝ → EuclideanSpace ℝ (Fin d)) (X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsClassicalConsensusSolution ψ N x₀ X T x ↔
      Measurable (Function.uncurry x) ∧
      (∃ M : ℝ, ∀ p ∈ consensusDomain N T, ‖x p.2 p.1‖ ≤ M) ∧
      (∀ s ∈ Icc (0 : ℝ) (N 0), x 0 s = x₀ s) ∧
      (∀ t ∈ Icc (0 : ℝ) T, x t (N t) = X t (N t)) ∧
      (∀ p ∈ consensusDomain₁ N T,
        HasDerivWithinAt (fun t ↦ x t p.1) (consensusKernelField ψ N x p.2 p.1) (Icc 0 T) p.2) ∧
      (∀ p ∈ consensusDomain₂ N T,
        HasDerivWithinAt (fun t ↦ x t p.1) (consensusKernelField ψ N x p.2 p.1)
          (Icc (populationGrowthInv N p.1) T) p.2) :=
  Iff.rfl

/-- Zeroth normalized microscopic moment `m₀(t) = (N t)⁻¹ ∫₀^{N t} 1 ds`. -/
def microMomentZero (N : ℝ → ℝ) (t : ℝ) : ℝ :=
  (N t)⁻¹ * ∫ _ in (0 : ℝ)..N t, (1 : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2505_19791.microMomentZero`. -/
theorem microMomentZero_def (N : ℝ → ℝ) (t : ℝ) :
    microMomentZero N t = (N t)⁻¹ * ∫ _ in (0 : ℝ)..N t, (1 : ℝ) :=
  by rfl

/-- First normalized microscopic moment (average opinion) `m₁(t) = (N t)⁻¹ ∫₀^{N t} x_t(s) ds`. -/
def microMomentOne (N : ℝ → ℝ) (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  (N t)⁻¹ • ∫ s in (0 : ℝ)..N t, x t s

/-- Definitional unfolding of `Papers.arxiv_2505_19791.microMomentOne`. -/
theorem microMomentOne_def (N : ℝ → ℝ) (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    microMomentOne N x t = (N t)⁻¹ • ∫ s in (0 : ℝ)..N t, x t s :=
  by rfl

/-- Second normalized microscopic moment `m₂(t) = (N t)⁻¹ ∫₀^{N t} ‖x_t(s)‖² ds`. -/
def microMomentTwo (N : ℝ → ℝ) (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  (N t)⁻¹ * ∫ s in (0 : ℝ)..N t, ‖x t s‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2505_19791.microMomentTwo`. -/
theorem microMomentTwo_def (N : ℝ → ℝ) (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    microMomentTwo N x t = (N t)⁻¹ * ∫ s in (0 : ℝ)..N t, ‖x t s‖ ^ 2 :=
  by rfl

/-- Microscopic energy dissipation functional
`D(x_t) = (N t)⁻² ∫₀^{N t} ∫₀^{N t} ψ ‖x_t(s) - x_t(s')‖ * ‖x_t(s) - x_t(s')‖² ds' ds`. -/
def microDissipation (ψ : ℝ → ℝ) (N : ℝ → ℝ)
    (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  (N t ^ 2)⁻¹ * ∫ s in (0 : ℝ)..N t, ∫ s' in (0 : ℝ)..N t,
    ψ ‖x t s - x t s'‖ * ‖x t s - x t s'‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2505_19791.microDissipation`. -/
theorem microDissipation_def (ψ : ℝ → ℝ) (N : ℝ → ℝ)
    (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    microDissipation ψ N x t =
      (N t ^ 2)⁻¹ * ∫ s in (0 : ℝ)..N t, ∫ s' in (0 : ℝ)..N t,
        ψ ‖x t s - x t s'‖ * ‖x t s - x t s'‖ ^ 2 :=
  by rfl

/-- Microscopic total variance
`\pazocal{V}(x_t) = (2 N_t²)⁻¹ ∫₀^{N_t} ∫₀^{N_t} ‖x_t(s') - x_t(s)‖² ds' ds`. -/
def microVariance (N : ℝ → ℝ) (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  (2 * N t ^ 2)⁻¹ * ∫ s in (0 : ℝ)..N t, ∫ s' in (0 : ℝ)..N t, ‖x t s' - x t s‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2505_19791.microVariance`. -/
theorem microVariance_def (N : ℝ → ℝ) (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    microVariance N x t =
      (2 * N t ^ 2)⁻¹ * ∫ s in (0 : ℝ)..N t, ∫ s' in (0 : ℝ)..N t, ‖x t s' - x t s‖ ^ 2 :=
  by rfl

/-- Centered form of the microscopic variance `(N_t)⁻¹ ∫₀^{N_t} ‖x_t(s) - m₁(t)‖² ds`. -/
def microVarianceCenter (N : ℝ → ℝ) (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  (N t)⁻¹ * ∫ s in (0 : ℝ)..N t, ‖x t s - microMomentOne N x t‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2505_19791.microVarianceCenter`. -/
theorem microVarianceCenter_def (N : ℝ → ℝ) (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    microVarianceCenter N x t =
      (N t)⁻¹ * ∫ s in (0 : ℝ)..N t, ‖x t s - microMomentOne N x t‖ ^ 2 :=
  by rfl

/-- Boundary-anchored variance functional
`\pazocal{V}_X(x_t) = (N_t)⁻¹ ∫₀^{N_t} ‖x_t(s) - X(t, N_t)‖² ds`. -/
def microBoundaryVariance (N : ℝ → ℝ) (X : ℝ → ℝ → EuclideanSpace ℝ (Fin d))
    (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  (N t)⁻¹ * ∫ s in (0 : ℝ)..N t, ‖x t s - X t (N t)‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2505_19791.microBoundaryVariance`. -/
theorem microBoundaryVariance_def (N : ℝ → ℝ) (X : ℝ → ℝ → EuclideanSpace ℝ (Fin d))
    (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    microBoundaryVariance N X x t = (N t)⁻¹ * ∫ s in (0 : ℝ)..N t, ‖x t s - X t (N t)‖ ^ 2 :=
  by rfl

/-- Squared distance `\pazocal{M}_1(t) = ‖m₁(t) - X(t, N_t)‖²` between the microscopic average and
incoming boundary state. -/
def microAvgBoundaryDistSq (N : ℝ → ℝ) (X : ℝ → ℝ → EuclideanSpace ℝ (Fin d))
    (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ‖microMomentOne N x t - X t (N t)‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2505_19791.microAvgBoundaryDistSq`. -/
theorem microAvgBoundaryDistSq_def (N : ℝ → ℝ) (X : ℝ → ℝ → EuclideanSpace ℝ (Fin d))
    (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    microAvgBoundaryDistSq N X x t = ‖microMomentOne N x t - X t (N t)‖ ^ 2 :=
  by rfl

/-- Condition `(C1)`: `(N_t)⁻¹ ∫₀ᵗ X(s, N_s) \dot{N}_s ds - X(t, N_t) → 0` as `t → ∞`. -/
def HasC1Asymptotic (N : ℝ → ℝ) (X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  Tendsto (fun t ↦ (N t)⁻¹ • (∫ s in (0 : ℝ)..t, deriv N s • X s (N s)) - X t (N t))
    atTop (𝓝 0)

/-- Definitional unfolding of `Papers.arxiv_2505_19791.HasC1Asymptotic`. -/
theorem hasC1Asymptotic_def (N : ℝ → ℝ) (X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) :
    HasC1Asymptotic N X =
      Tendsto (fun t ↦ (N t)⁻¹ • (∫ s in (0 : ℝ)..t, deriv N s • X s (N s)) - X t (N t))
        atTop (𝓝 0) :=
  by rfl

@[simp, grind =]
theorem hasC1Asymptotic_iff (N : ℝ → ℝ) (X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) :
    HasC1Asymptotic N X ↔
      Tendsto (fun t ↦ (N t)⁻¹ • (∫ s in (0 : ℝ)..t, deriv N s • X s (N s)) - X t (N t))
        atTop (𝓝 0) :=
  Iff.rfl

/-- Condition `(C1')`: `(N_t)⁻¹ ∫₀ᵗ (d/ds X(s, N_s)) N_s ds → 0` as `t → ∞`. -/
def HasC1PrimeAsymptotic (N : ℝ → ℝ) (X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  Tendsto (fun t ↦ (N t)⁻¹ • ∫ s in (0 : ℝ)..t, N s • deriv (fun τ ↦ X τ (N τ)) s)
    atTop (𝓝 0)

/-- Definitional unfolding of `Papers.arxiv_2505_19791.HasC1PrimeAsymptotic`. -/
theorem hasC1PrimeAsymptotic_def (N : ℝ → ℝ) (X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) :
    HasC1PrimeAsymptotic N X =
      Tendsto (fun t ↦ (N t)⁻¹ • ∫ s in (0 : ℝ)..t, N s • deriv (fun τ ↦ X τ (N τ)) s)
        atTop (𝓝 0) :=
  by rfl

@[simp, grind =]
theorem hasC1PrimeAsymptotic_iff (N : ℝ → ℝ) (X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) :
    HasC1PrimeAsymptotic N X ↔
      Tendsto (fun t ↦ (N t)⁻¹ • ∫ s in (0 : ℝ)..t, N s • deriv (fun τ ↦ X τ (N τ)) s)
        atTop (𝓝 0) :=
  Iff.rfl

end Microscopic

section Kinetic

variable {d : ℕ}

/-- The empirical probability measure associated with a microscopic state profile `x_t` on
`[0, N_t)`: `(N_t)⁻¹ • ((volume.restrict (Ioo 0 (N t))).map (x t))`. -/
def microEmpiricalMeasure (N : ℝ → ℝ) (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (ENNReal.ofReal (N t))⁻¹ • ((volume.restrict (Ioo (0 : ℝ) (N t))).map (x t))

/-- Definitional unfolding of `Papers.arxiv_2505_19791.microEmpiricalMeasure`. -/
theorem microEmpiricalMeasure_def (N : ℝ → ℝ) (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    microEmpiricalMeasure N x t =
      (ENNReal.ofReal (N t))⁻¹ • ((volume.restrict (Ioo (0 : ℝ) (N t))).map (x t)) :=
  by rfl

/-- The kinetic transport velocity field `V[μ](x) = ∫ ψ ‖y - x‖ • (y - x) ∂μ(y)`. -/
def kineticVelocity (ψ : ℝ → ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ y, ψ ‖y - x‖ • (y - x) ∂μ

/-- Definitional unfolding of `Papers.arxiv_2505_19791.kineticVelocity`. -/
theorem kineticVelocity_def (ψ : ℝ → ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    kineticVelocity ψ μ x = ∫ y, ψ ‖y - x‖ • (y - x) ∂μ :=
  by rfl

/-- Weak distributional formulation `\eqref{eq: Weak_form}` for a curve
`f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))` on `[0, T)`. Here
`tsupport φ ⊆ Iio T ×ˢ univ` captures compactly supported smooth test functions on `[0, T) × ℝ^d`
that vanish near `t = T` while retaining nontrivial initial values `φ (0, ·)`. -/
def IsKineticConsensusWeakSolution (ψ : ℝ → ℝ) (b : ℝ → ℝ → ℝ) (N : ℝ → ℝ)
    (X : ℝ → ℝ → EuclideanSpace ℝ (Fin d))
    (f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))) : Prop :=
  0 < T ∧
  ContinuousOn f (Ico 0 T) ∧
  f 0 = f₀ ∧
  ∀ ⦃φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ⦄,
    ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ →
    tsupport φ ⊆ Iio T ×ˢ univ →
    (∫ t in Ioo (0 : ℝ) T,
      ∫ x, fderiv ℝ φ (t, x) (1, kineticVelocity ψ
        ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) x) -
        b t (N t) * φ (t, x) ∂((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d)))) =
      -(∫ t in Ioo (0 : ℝ) T, b t (N t) * φ (t, X t (N t))) -
        ∫ x, φ (0, x) ∂((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d)))

/-- Definitional unfolding of `Papers.arxiv_2505_19791.IsKineticConsensusWeakSolution`. -/
theorem isKineticConsensusWeakSolution_def (ψ : ℝ → ℝ) (b : ℝ → ℝ → ℝ) (N : ℝ → ℝ)
    (X : ℝ → ℝ → EuclideanSpace ℝ (Fin d))
    (f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))) :
    IsKineticConsensusWeakSolution ψ b N X f₀ T f =
      (0 < T ∧
        ContinuousOn f (Ico 0 T) ∧
        f 0 = f₀ ∧
        ∀ ⦃φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ⦄,
          ContDiff ℝ (⊤ : ℕ∞) φ →
          HasCompactSupport φ →
          tsupport φ ⊆ Iio T ×ˢ univ →
          (∫ t in Ioo (0 : ℝ) T,
            ∫ x, fderiv ℝ φ (t, x) (1, kineticVelocity ψ
              ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
                Measure (EuclideanSpace ℝ (Fin d))) x) -
              b t (N t) * φ (t, x) ∂((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
                Measure (EuclideanSpace ℝ (Fin d)))) =
            -(∫ t in Ioo (0 : ℝ) T, b t (N t) * φ (t, X t (N t))) -
              ∫ x, φ (0, x) ∂((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
                Measure (EuclideanSpace ℝ (Fin d)))) :=
  by rfl

@[simp, grind =]
theorem isKineticConsensusWeakSolution_iff (ψ : ℝ → ℝ) (b : ℝ → ℝ → ℝ) (N : ℝ → ℝ)
    (X : ℝ → ℝ → EuclideanSpace ℝ (Fin d))
    (f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))) :
    IsKineticConsensusWeakSolution ψ b N X f₀ T f ↔
      0 < T ∧
      ContinuousOn f (Ico 0 T) ∧
      f 0 = f₀ ∧
      ∀ ⦃φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ⦄,
        ContDiff ℝ (⊤ : ℕ∞) φ →
        HasCompactSupport φ →
        tsupport φ ⊆ Iio T ×ˢ univ →
        (∫ t in Ioo (0 : ℝ) T,
          ∫ x, fderiv ℝ φ (t, x) (1, kineticVelocity ψ
            ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
              Measure (EuclideanSpace ℝ (Fin d))) x) -
            b t (N t) * φ (t, x) ∂((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
              Measure (EuclideanSpace ℝ (Fin d)))) =
          -(∫ t in Ioo (0 : ℝ) T, b t (N t) * φ (t, X t (N t))) -
            ∫ x, φ (0, x) ∂((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
              Measure (EuclideanSpace ℝ (Fin d))) :=
  Iff.rfl

/-- Zeroth kinetic moment `M₀ = μ(ℝ^d)` as a real mass. -/
def kineticMomentZero (μ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  μ.real Set.univ

/-- Definitional unfolding of `Papers.arxiv_2505_19791.kineticMomentZero`. -/
theorem kineticMomentZero_def (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    kineticMomentZero μ = μ.real Set.univ :=
  by rfl

/-- First kinetic moment `M₁ = ∫ x dμ(x)`. -/
def kineticMomentOne (μ : Measure (EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) :=
  ∫ x, x ∂μ

/-- Definitional unfolding of `Papers.arxiv_2505_19791.kineticMomentOne`. -/
theorem kineticMomentOne_def (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    kineticMomentOne μ = ∫ x, x ∂μ :=
  by rfl

/-- Second kinetic moment `M₂ = ∫ ‖x‖² dμ(x)`. -/
def kineticMomentTwo (μ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ x, ‖x‖ ^ 2 ∂μ

/-- Definitional unfolding of `Papers.arxiv_2505_19791.kineticMomentTwo`. -/
theorem kineticMomentTwo_def (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    kineticMomentTwo μ = ∫ x, ‖x‖ ^ 2 ∂μ :=
  by rfl

/-- Kinetic energy dissipation functional
`D(μ) = ∬ ψ ‖x - y‖ * ‖x - y‖² dμ(x) dμ(y)`. -/
def kineticDissipation (ψ : ℝ → ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ x, ∫ y, ψ ‖x - y‖ * ‖x - y‖ ^ 2 ∂μ ∂μ

/-- Definitional unfolding of `Papers.arxiv_2505_19791.kineticDissipation`. -/
theorem kineticDissipation_def (ψ : ℝ → ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    kineticDissipation ψ μ = ∫ x, ∫ y, ψ ‖x - y‖ * ‖x - y‖ ^ 2 ∂μ ∂μ :=
  by rfl

/-- Macroscopic (kinetic) variance functional
`\pazocal{V}(μ) = ∫ ‖x - M₁(μ)‖² dμ(x)`. -/
def kineticVariance (μ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ x, ‖x - kineticMomentOne μ‖ ^ 2 ∂μ

/-- Definitional unfolding of `Papers.arxiv_2505_19791.kineticVariance`. -/
theorem kineticVariance_def (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    kineticVariance μ = ∫ x, ‖x - kineticMomentOne μ‖ ^ 2 ∂μ :=
  by rfl

end Kinetic

end Papers.arxiv_2505_19791
