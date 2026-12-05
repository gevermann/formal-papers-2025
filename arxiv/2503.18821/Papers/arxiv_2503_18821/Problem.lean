module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chenyi Li, Shengyang Xu, Chumin Sun, Li Zhou,
and Zaiwen Wen, "Formalization of Optimality Conditions for Smooth Constrained Optimization
Problems", arXiv:2503.18821 (v1), https://arxiv.org/abs/2503.18821. Original paper copyright (c)
2025 Chenyi Li, Shengyang Xu, Chumin Sun, Li Zhou, and Zaiwen Wen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv-2503.18821/README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker

import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Smooth Constrained Optimization Problems, Tangent Cones, and Geometric Optimality

This module formalizes Sections 2 and 3 (together with the KKT point predicate from Section 6) of
Chenyi Li, Shengyang Xu, Chumin Sun, Li Zhou, and Zaiwen Wen, *"Formalization of Optimality
Conditions for Smooth Constrained Optimization Problems"* (`arXiv:2503.18821v1`):

1. **Sequential characterizations of the positive tangent cone**: equivalence of Mathlib's
   `posTangentConeAt` with both the vanishing-step feasible-sequence characterization
   ($z_k \in \Omega$, $z_k \to x$, $t_k > 0$, $t_k \to 0$, $(z_k - x) / t_k \to d$) and the
   diverging-scalar characterization ($c_n \to +\infty$, $x + d_n \in s$ eventually,
   $c_n d_n \to y$).
2. **Constrained optimization problem carrier, Lagrangian, and KKT point**: the structure
   `ConstrainedOptimizationProblem E τ σ` with ambient domain, objective, finitely indexed equality
   and inequality constraints on disjoint `Finset ℕ` index sets, feasibility (`feasPoint`,
   `feasSet`), local and global extrema (`localMinima`, `globalMinimum`, `globalMaximum`), the
   Lagrangian `lagrangeFunction` with Fréchet derivative and gradient formulas, a bridge
   `toNonlinearProgram` to `Optimization.NonlinearProgram`, and `kktPoint`.
3. **First-order geometric optimality conditions**: nonnegativity of directional inner products
   $\langle \nabla f(x^\ast), v \rangle \ge 0$ along `posTangentConeAt p.feasSet loc` at a local
   minimizer on a complete real inner product space, and emptiness of the intersection of the
   positive tangent cone with open descent directions.

## Main declarations

- `Papers.arxiv_2503_18821.mem_posTangentConeAt_iff_seq_tendsto_zero`,
  `Papers.arxiv_2503_18821.mem_posTangentConeAt_iff_seq_atTop`.
- `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.feasPoint`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.feasSet`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.localMinima`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.globalMinimum`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.globalMaximum`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.lagrangeFunction`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.toNonlinearProgram`,
  `ConstrainedOptimizationProblem.differentiableAt_lagrangeFunction_of_support`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.fderiv_lagrangeFunction_of_support`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.gradient_lagrangeFunction_of_support`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.fderiv_lagrangeFunction`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.gradient_lagrangeFunction`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.kktPoint`,
  `ConstrainedOptimizationProblem.kktPoint_iff_toNonlinearProgram_isKKTPoint`.
- `Papers.arxiv_2503_18821.posTangentCone_localmin_inner_nonneg`,
  `Papers.arxiv_2503_18821.forall_mem_posTangentCone_inner_nonneg_iff`,
  `Papers.arxiv_2503_18821.local_minima_tangentCone_inter_empty`.

## Source correspondence

Anchored to `KKT-formalization.tex` (`arXiv:2503.18821v1`):

- Section 2 (`\label{sec: lean-pre}`), Definition 1 (`\label{def: tangent cone}`) and positive
  tangent cone sequential characterization: `mem_posTangentConeAt_iff_seq_tendsto_zero`,
  `mem_posTangentConeAt_iff_seq_atTop`.
- Section 3 (`\label{sec: problem}`), constrained problem (`\eqref{eq: constrained problem}`),
  feasibility, extrema, and Lagrangian (`\eqref{eq: lagrangian function}`):
  `ConstrainedOptimizationProblem`, `ConstrainedOptimizationProblem.disjoint_eq_ineq`,
  `ConstrainedOptimizationProblem.notMem_ineq_of_mem_eq`,
  `ConstrainedOptimizationProblem.notMem_eq_of_mem_ineq`,
  `ConstrainedOptimizationProblem.feasPoint`, `ConstrainedOptimizationProblem.feasSet`,
  `ConstrainedOptimizationProblem.localMinima`, `ConstrainedOptimizationProblem.globalMinimum`,
  `ConstrainedOptimizationProblem.globalMinimum.localMinima`,
  `ConstrainedOptimizationProblem.globalMaximum`,
  `ConstrainedOptimizationProblem.lagrangeFunction`,
  `ConstrainedOptimizationProblem.toNonlinearProgram`,
  `ConstrainedOptimizationProblem.feasPoint_iff_mem_domain_and_isFeasible`,
  `ConstrainedOptimizationProblem.feasSet_eq_domain_inter_feasibleSet`,
  `ConstrainedOptimizationProblem.feasSet_eq_feasibleSet_of_domain_eq_univ`,
  `ConstrainedOptimizationProblem.lagrangeFunction_eq_lagrangian`,
  `ConstrainedOptimizationProblem.hasFDerivAt_lagrangeFunction_of_support`,
  `ConstrainedOptimizationProblem.differentiableAt_lagrangeFunction_of_support`,
  `ConstrainedOptimizationProblem.fderiv_lagrangeFunction_of_support`,
  `ConstrainedOptimizationProblem.differentiableAt_lagrangeFunction`,
  `ConstrainedOptimizationProblem.fderiv_lagrangeFunction`,
  `ConstrainedOptimizationProblem.gradient_lagrangeFunction_of_support`,
  `ConstrainedOptimizationProblem.gradient_lagrangeFunction`.
- Section 6 (`\label{sec: KKT}`), KKT point predicate:
  `ConstrainedOptimizationProblem.kktPoint`,
  `ConstrainedOptimizationProblem.kktPoint_iff_toNonlinearProgram_isKKTPoint`.
- Section 3 (`\label{sec: problem}`), Theorem 2 (`\label{thm: geometric optimality}`,
  `\eqref{eq: geometric 1}`, `\eqref{eq: geometric 2}`):
  `posTangentCone_localmin_inner_nonneg`,
  `forall_mem_posTangentCone_inner_nonneg_iff`,
  `local_minima_tangentCone_inter_empty`.

-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators InnerProductSpace NNReal

namespace Papers.arxiv_2503_18821

open Optimization

/-! ### 1. Sequential Characterizations of the Positive Tangent Cone -/

section TangentCone

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sequential vanishing-step characterization of `posTangentConeAt Ω x`: a vector `d` belongs to
the positive tangent cone to `Ω` at `x` if and only if there exist a sequence `z : ℕ → E` in `Ω`
converging to `x` and positive scalars `t : ℕ → ℝ` converging to `0` such that
`(t k)⁻¹ • (z k - x)` converges to `d`. -/
theorem mem_posTangentConeAt_iff_seq_tendsto_zero {Ω : Set E} {x d : E} :
    d ∈ posTangentConeAt Ω x ↔
      ∃ (z : ℕ → E) (t : ℕ → ℝ), (∀ k, z k ∈ Ω) ∧ Tendsto z atTop (𝓝 x) ∧
        (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧
        Tendsto (fun k ↦ (t k)⁻¹ • (z k - x)) atTop (𝓝 d) := by
  rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos]
  constructor
  · rintro ⟨h, w, hh_pos, hh0, hw, hmem⟩
    refine ⟨fun k ↦ x + h k • w k, h, hmem, ?_, hh_pos, hh0, ?_⟩
    · have hhw0 : Tendsto (fun k ↦ h k • w k) atTop (𝓝 (0 : E)) := by
        simpa only [zero_smul] using hh0.smul hw
      simpa only [add_zero] using tendsto_const_nhds.add hhw0
    · refine hw.congr fun k ↦ ?_
      rw [add_sub_cancel_left, inv_smul_smul₀ (hh_pos k).ne']
  · rintro ⟨z, t, hz, -, ht_pos, ht0, hsec⟩
    refine ⟨t, fun k ↦ (t k)⁻¹ • (z k - x), ht_pos, ht0, hsec, fun k ↦ ?_⟩
    rw [smul_inv_smul₀ (ht_pos k).ne', add_sub_cancel]
    exact hz k

/-- Diverging-scalar sequential characterization of `posTangentConeAt s x`: a vector `y` belongs to
`posTangentConeAt s x` if and only if there exist `c : ℕ → ℝ` and `d : ℕ → E` such that
`x + d n ∈ s` eventually, `c n → +∞`, and `c n • d n → y`. -/
theorem mem_posTangentConeAt_iff_seq_atTop {s : Set E} {x y : E} :
    y ∈ posTangentConeAt s x ↔
      ∃ (c : ℕ → ℝ) (d : ℕ → E), (∀ᶠ n in atTop, x + d n ∈ s) ∧
        Tendsto c atTop atTop ∧ Tendsto (fun n ↦ c n • d n) atTop (𝓝 y) := by
  constructor
  · intro hy
    rcases VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp hy with
      ⟨h, w, hh_pos, hh0, hw, hmem⟩
    have hh_gt : Tendsto h atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hh0, Eventually.of_forall hh_pos⟩
    refine ⟨fun n ↦ (h n)⁻¹, fun n ↦ h n • w n, Eventually.of_forall hmem,
      hh_gt.inv_tendsto_nhdsGT_zero, hw.congr fun n ↦ ?_⟩
    rw [inv_smul_smul₀ (hh_pos n).ne']
  · rintro ⟨c, d, hds, hc, hcd⟩
    have hc_pos : ∀ᶠ n in atTop, 0 < c n := hc.eventually_gt_atTop 0
    have hinv0 : Tendsto (fun n ↦ (c n)⁻¹) atTop (𝓝 (0 : ℝ)) := hc.inv_tendsto_atTop
    have hd0 : Tendsto d atTop (𝓝 (0 : E)) := by
      have hmul : Tendsto (fun n ↦ (c n)⁻¹ • (c n • d n)) atTop (𝓝 (0 : E)) := by
        simpa only [zero_smul] using hinv0.smul hcd
      refine hmul.congr' ?_
      filter_upwards [hc_pos] with n hcn
      exact inv_smul_smul₀ hcn.ne' (d n)
    refine mem_tangentConeAt_of_seq atTop (fun n ↦ Real.toNNReal (c n)) d hd0 hds ?_
    refine hcd.congr' ?_
    filter_upwards [hc_pos] with n hcn
    rw [NNReal.smul_def, Real.coe_toNNReal (c n) hcn.le]

end TangentCone

/-! ### 2. Constrained Optimization Problems, Feasibility, Lagrangian, and KKT Points -/

/-- A constrained optimization problem over an ambient space `E` with domain subset `domain`,
real-valued `objective`, equality constraints indexed by `τ : Finset ℕ`, and inequality constraints
indexed by `σ : Finset ℕ`, where `τ` and `σ` are disjoint. -/
@[ext]
structure ConstrainedOptimizationProblem (E : Type*) (τ σ : Finset ℕ) where
  /-- Ambient domain subset $\mathcal{X} \subseteq E$ for the decision variable. -/
  domain : Set E
  /-- Objective function $f : E \to \mathbb{R}$ to be minimized. -/
  objective : E → ℝ
  /-- Equality constraint functions $c_i : E \to \mathbb{R}$ ($c_i(x) = 0$ for $i \in \tau$). -/
  eqConstraints : ℕ → E → ℝ
  /-- Inequality constraint functions $c_j : E \to \mathbb{R}$ ($c_j(x) \ge 0$ for
  $j \in \sigma$). -/
  ineqConstraints : ℕ → E → ℝ
  /-- Disjointness $\tau \cap \sigma = \emptyset$ of equality and inequality constraint indices. -/
  eq_ineq_disjoint : τ ∩ σ = ∅

namespace ConstrainedOptimizationProblem

section Basic

variable {E : Type*} {τ σ : Finset ℕ}

/-- The equality index set `τ` and inequality index set `σ` of `p` are disjoint. -/
theorem disjoint_eq_ineq (p : ConstrainedOptimizationProblem E τ σ) : Disjoint τ σ :=
  Finset.disjoint_iff_inter_eq_empty.mpr p.eq_ineq_disjoint

/-- An index `i ∈ τ` of an equality constraint does not belong to `σ`. -/
theorem notMem_ineq_of_mem_eq {i : ℕ} (p : ConstrainedOptimizationProblem E τ σ) (hi : i ∈ τ) :
    i ∉ σ :=
  Finset.disjoint_left.mp p.disjoint_eq_ineq hi

/-- An index `j ∈ σ` of an inequality constraint does not belong to `τ`. -/
theorem notMem_eq_of_mem_ineq {j : ℕ} (p : ConstrainedOptimizationProblem E τ σ) (hj : j ∈ σ) :
    j ∉ τ :=
  Finset.disjoint_right.mp p.disjoint_eq_ineq hj

/-- Feasibility predicate at `x : E`: `x ∈ p.domain`, `p.eqConstraints i x = 0` for all `i ∈ τ`,
and `0 ≤ p.ineqConstraints j x` for all `j ∈ σ`. -/
def feasPoint (p : ConstrainedOptimizationProblem E τ σ) (x : E) : Prop :=
  x ∈ p.domain ∧ (∀ i ∈ τ, p.eqConstraints i x = 0) ∧ (∀ j ∈ σ, 0 ≤ p.ineqConstraints j x)

/-- Definitional unfolding of `ConstrainedOptimizationProblem.feasPoint`. -/
theorem feasPoint_def (p : ConstrainedOptimizationProblem E τ σ) (x : E) :
    p.feasPoint x = (x ∈ p.domain ∧ (∀ i ∈ τ, p.eqConstraints i x = 0) ∧
      (∀ j ∈ σ, 0 ≤ p.ineqConstraints j x)) := rfl

@[simp, grind =]
theorem feasPoint_iff (p : ConstrainedOptimizationProblem E τ σ) (x : E) :
    p.feasPoint x ↔ x ∈ p.domain ∧ (∀ i ∈ τ, p.eqConstraints i x = 0) ∧
      (∀ j ∈ σ, 0 ≤ p.ineqConstraints j x) := Iff.rfl

/-- The feasible set `{x | p.feasPoint x}` of `p`. -/
def feasSet (p : ConstrainedOptimizationProblem E τ σ) : Set E := {x | p.feasPoint x}

/-- Definitional unfolding of `ConstrainedOptimizationProblem.feasSet`. -/
theorem feasSet_def (p : ConstrainedOptimizationProblem E τ σ) :
    p.feasSet = {x | p.feasPoint x} := rfl

@[simp, grind =]
theorem mem_feasSet_iff (p : ConstrainedOptimizationProblem E τ σ) {x : E} :
    x ∈ p.feasSet ↔ p.feasPoint x := Iff.rfl

/-- Global minimum predicate: `x` is feasible for `p` and minimizes `p.objective` over `p.feasSet`.
-/
def globalMinimum (p : ConstrainedOptimizationProblem E τ σ) (x : E) : Prop :=
  p.feasPoint x ∧ IsMinOn p.objective p.feasSet x

/-- Definitional unfolding of `ConstrainedOptimizationProblem.globalMinimum`. -/
theorem globalMinimum_def (p : ConstrainedOptimizationProblem E τ σ) (x : E) :
    p.globalMinimum x = (p.feasPoint x ∧ IsMinOn p.objective p.feasSet x) := rfl

@[simp, grind =]
theorem globalMinimum_iff (p : ConstrainedOptimizationProblem E τ σ) (x : E) :
    p.globalMinimum x ↔ p.feasPoint x ∧ IsMinOn p.objective p.feasSet x := Iff.rfl

/-- Global maximum predicate: `x` is feasible for `p` and maximizes `p.objective` over `p.feasSet`.
-/
def globalMaximum (p : ConstrainedOptimizationProblem E τ σ) (x : E) : Prop :=
  p.feasPoint x ∧ IsMaxOn p.objective p.feasSet x

/-- Definitional unfolding of `ConstrainedOptimizationProblem.globalMaximum`. -/
theorem globalMaximum_def (p : ConstrainedOptimizationProblem E τ σ) (x : E) :
    p.globalMaximum x = (p.feasPoint x ∧ IsMaxOn p.objective p.feasSet x) := rfl

@[simp, grind =]
theorem globalMaximum_iff (p : ConstrainedOptimizationProblem E τ σ) (x : E) :
    p.globalMaximum x ↔ p.feasPoint x ∧ IsMaxOn p.objective p.feasSet x := Iff.rfl

/-- The Lagrangian function
$\mathcal{L}(x, \lambda, \mu) = f(x) - \sum_{i \in \tau} \lambda_i c_i(x)
- \sum_{j \in \sigma} \mu_j c_j(x)$ of `p`. -/
def lagrangeFunction (p : ConstrainedOptimizationProblem E τ σ) (x : E) (lam : τ → ℝ)
    (mu : σ → ℝ) : ℝ :=
  p.objective x - (∑ i : τ, lam i * p.eqConstraints i.1 x) -
    (∑ j : σ, mu j * p.ineqConstraints j.1 x)

/-- Definitional unfolding of `ConstrainedOptimizationProblem.lagrangeFunction`. -/
theorem lagrangeFunction_def (p : ConstrainedOptimizationProblem E τ σ) :
    p.lagrangeFunction = fun x lam mu ↦
      p.objective x - (∑ i : τ, lam i * p.eqConstraints i.1 x) -
        (∑ j : σ, mu j * p.ineqConstraints j.1 x) := rfl

@[simp, grind =]
theorem lagrangeFunction_apply (p : ConstrainedOptimizationProblem E τ σ) (x : E) (lam : τ → ℝ)
    (mu : σ → ℝ) :
    p.lagrangeFunction x lam mu =
      p.objective x - (∑ i : τ, lam i * p.eqConstraints i.1 x) -
        (∑ j : σ, mu j * p.ineqConstraints j.1 x) := rfl

/-- Associated `NonlinearProgram E τ σ` forgetting the ambient domain restriction `p.domain`. -/
def toNonlinearProgram (p : ConstrainedOptimizationProblem E τ σ) : NonlinearProgram E τ σ where
  obj := p.objective
  eqCon := fun i ↦ p.eqConstraints i.1
  ineqCon := fun j ↦ p.ineqConstraints j.1

/-- Definitional unfolding of `ConstrainedOptimizationProblem.toNonlinearProgram`. -/
theorem toNonlinearProgram_def (p : ConstrainedOptimizationProblem E τ σ) :
    p.toNonlinearProgram =
      { obj := p.objective
        eqCon := fun i ↦ p.eqConstraints i.1
        ineqCon := fun j ↦ p.ineqConstraints j.1 } := rfl

@[simp, grind =]
theorem toNonlinearProgram_obj (p : ConstrainedOptimizationProblem E τ σ) :
    p.toNonlinearProgram.obj = p.objective := rfl

@[simp, grind =]
theorem toNonlinearProgram_eqCon (p : ConstrainedOptimizationProblem E τ σ) (i : τ) :
    p.toNonlinearProgram.eqCon i = p.eqConstraints i.1 := rfl

@[simp, grind =]
theorem toNonlinearProgram_ineqCon (p : ConstrainedOptimizationProblem E τ σ) (j : σ) :
    p.toNonlinearProgram.ineqCon j = p.ineqConstraints j.1 := rfl

/-- A point `x` satisfies `p.feasPoint x` if and only if `x ∈ p.domain` and `x` is feasible for
`p.toNonlinearProgram`. -/
theorem feasPoint_iff_mem_domain_and_isFeasible (p : ConstrainedOptimizationProblem E τ σ)
    {x : E} : p.feasPoint x ↔ x ∈ p.domain ∧ p.toNonlinearProgram.IsFeasible x := by
  simp [Subtype.forall]

/-- The feasible set `p.feasSet` decomposes as `p.domain ∩ p.toNonlinearProgram.feasibleSet`. -/
theorem feasSet_eq_domain_inter_feasibleSet (p : ConstrainedOptimizationProblem E τ σ) :
    p.feasSet = p.domain ∩ p.toNonlinearProgram.feasibleSet := by
  ext x
  rw [mem_inter_iff, p.mem_feasSet_iff, NonlinearProgram.mem_feasibleSet_iff,
    p.feasPoint_iff_mem_domain_and_isFeasible]

/-- When `p.domain = Set.univ`, `p.feasSet` equals `p.toNonlinearProgram.feasibleSet`. -/
theorem feasSet_eq_feasibleSet_of_domain_eq_univ (p : ConstrainedOptimizationProblem E τ σ)
    (hdom : p.domain = univ) : p.feasSet = p.toNonlinearProgram.feasibleSet := by
  rw [p.feasSet_eq_domain_inter_feasibleSet, hdom, univ_inter]

/-- The Lagrangian `p.lagrangeFunction` agrees pointwise with `p.toNonlinearProgram.lagrangian`. -/
theorem lagrangeFunction_eq_lagrangian (p : ConstrainedOptimizationProblem E τ σ) (x : E)
    (lam : τ → ℝ) (mu : σ → ℝ) :
    p.lagrangeFunction x lam mu = p.toNonlinearProgram.lagrangian x lam mu := by
  simp

end Basic

section LocalMinima

variable {E : Type*} [TopologicalSpace E] {τ σ : Finset ℕ}

/-- Local minimum predicate: `x` is feasible for `p` and is a local minimizer of `p.objective`
within `p.feasSet`. -/
def localMinima (p : ConstrainedOptimizationProblem E τ σ) (x : E) : Prop :=
  p.feasPoint x ∧ IsLocalMinOn p.objective p.feasSet x

/-- Definitional unfolding of `ConstrainedOptimizationProblem.localMinima`. -/
theorem localMinima_def (p : ConstrainedOptimizationProblem E τ σ) (x : E) :
    p.localMinima x = (p.feasPoint x ∧ IsLocalMinOn p.objective p.feasSet x) := rfl

@[simp, grind =]
theorem localMinima_iff (p : ConstrainedOptimizationProblem E τ σ) (x : E) :
    p.localMinima x ↔ p.feasPoint x ∧ IsLocalMinOn p.objective p.feasSet x := Iff.rfl

/-- Every global minimizer of `p` is a local minimizer of `p`. -/
theorem globalMinimum.localMinima {p : ConstrainedOptimizationProblem E τ σ} {x : E}
    (h : p.globalMinimum x) : p.localMinima x :=
  ⟨h.1, h.2.isLocalMinOn⟩

end LocalMinima

section LagrangeCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {τ σ : Finset ℕ}

/-- Fréchet derivative rule for `m ↦ p.lagrangeFunction m lam mu` at `x` assuming differentiability
of `p.objective`, all equality constraints on `τ`, and all inequality constraints on `σ` where
`mu j ≠ 0`. -/
theorem hasFDerivAt_lagrangeFunction_of_support (p : ConstrainedOptimizationProblem E τ σ)
    {x : E} (lam : τ → ℝ) (mu : σ → ℝ) (hf : DifferentiableAt ℝ p.objective x)
    (hEq : ∀ i ∈ τ, DifferentiableAt ℝ (p.eqConstraints i) x)
    (hIneq : ∀ j : σ, mu j = 0 ∨ DifferentiableAt ℝ (p.ineqConstraints j.1) x) :
    HasFDerivAt (fun m ↦ p.lagrangeFunction m lam mu)
      (fderiv ℝ p.objective x - (∑ i : τ, lam i • fderiv ℝ (p.eqConstraints i.1) x) -
        (∑ j : σ, mu j • fderiv ℝ (p.ineqConstraints j.1) x)) x := by
  have hterm : ∀ j : σ, HasFDerivAt (fun m ↦ mu j * p.ineqConstraints j.1 m)
      (mu j • fderiv ℝ (p.ineqConstraints j.1) x) x := fun j ↦ by
    rcases hIneq j with hj0 | hjDiff
    · have hfun : (fun m ↦ mu j * p.ineqConstraints j.1 m) = fun _ ↦ (0 : ℝ) := by
        funext m; simp [hj0]
      rw [hfun, hj0, zero_smul]
      exact hasFDerivAt_const (0 : ℝ) x
    · exact hjDiff.hasFDerivAt.const_mul (mu j)
  exact (hf.hasFDerivAt.fun_sub
    (HasFDerivAt.fun_sum fun i _ ↦ (hEq i.1 i.2).hasFDerivAt.const_mul (lam i))).fun_sub
      (HasFDerivAt.fun_sum fun j _ ↦ hterm j)

/-- Differentiability of `m ↦ p.lagrangeFunction m lam mu` at `x` when `p.objective`, all equality
constraints on `τ`, and all inequality constraints in the support of `mu` are differentiable at
`x`. -/
theorem differentiableAt_lagrangeFunction_of_support (p : ConstrainedOptimizationProblem E τ σ)
    {x : E} (lam : τ → ℝ) (mu : σ → ℝ) (hf : DifferentiableAt ℝ p.objective x)
    (hEq : ∀ i ∈ τ, DifferentiableAt ℝ (p.eqConstraints i) x)
    (hIneq : ∀ j : σ, mu j = 0 ∨ DifferentiableAt ℝ (p.ineqConstraints j.1) x) :
    DifferentiableAt ℝ (fun m ↦ p.lagrangeFunction m lam mu) x :=
  (p.hasFDerivAt_lagrangeFunction_of_support lam mu hf hEq hIneq).differentiableAt

/-- Formula for `fderiv ℝ (fun m ↦ p.lagrangeFunction m lam mu) x` when `p.objective`, all equality
constraints on `τ`, and all inequality constraints in the support of `mu` are differentiable at
`x`. -/
theorem fderiv_lagrangeFunction_of_support (p : ConstrainedOptimizationProblem E τ σ)
    {x : E} (lam : τ → ℝ) (mu : σ → ℝ) (hf : DifferentiableAt ℝ p.objective x)
    (hEq : ∀ i ∈ τ, DifferentiableAt ℝ (p.eqConstraints i) x)
    (hIneq : ∀ j : σ, mu j = 0 ∨ DifferentiableAt ℝ (p.ineqConstraints j.1) x) :
    fderiv ℝ (fun m ↦ p.lagrangeFunction m lam mu) x =
      fderiv ℝ p.objective x - (∑ i : τ, lam i • fderiv ℝ (p.eqConstraints i.1) x) -
        (∑ j : σ, mu j • fderiv ℝ (p.ineqConstraints j.1) x) :=
  (p.hasFDerivAt_lagrangeFunction_of_support lam mu hf hEq hIneq).fderiv

/-- Differentiability of `m ↦ p.lagrangeFunction m lam mu` at `x` when `p.objective` and all
constraints on `τ` and `σ` are differentiable at `x`. -/
theorem differentiableAt_lagrangeFunction (p : ConstrainedOptimizationProblem E τ σ)
    {x : E} (lam : τ → ℝ) (mu : σ → ℝ) (hf : DifferentiableAt ℝ p.objective x)
    (hEq : ∀ i ∈ τ, DifferentiableAt ℝ (p.eqConstraints i) x)
    (hIneq : ∀ j ∈ σ, DifferentiableAt ℝ (p.ineqConstraints j) x) :
    DifferentiableAt ℝ (fun m ↦ p.lagrangeFunction m lam mu) x :=
  p.differentiableAt_lagrangeFunction_of_support lam mu hf hEq fun j ↦ Or.inr (hIneq j.1 j.2)

/-- Formula for `fderiv ℝ (fun m ↦ p.lagrangeFunction m lam mu) x` when `p.objective` and all
constraints on `τ` and `σ` are differentiable at `x`. -/
theorem fderiv_lagrangeFunction (p : ConstrainedOptimizationProblem E τ σ)
    {x : E} (lam : τ → ℝ) (mu : σ → ℝ) (hf : DifferentiableAt ℝ p.objective x)
    (hEq : ∀ i ∈ τ, DifferentiableAt ℝ (p.eqConstraints i) x)
    (hIneq : ∀ j ∈ σ, DifferentiableAt ℝ (p.ineqConstraints j) x) :
    fderiv ℝ (fun m ↦ p.lagrangeFunction m lam mu) x =
      fderiv ℝ p.objective x - (∑ i : τ, lam i • fderiv ℝ (p.eqConstraints i.1) x) -
        (∑ j : σ, mu j • fderiv ℝ (p.ineqConstraints j.1) x) :=
  p.fderiv_lagrangeFunction_of_support lam mu hf hEq fun j ↦ Or.inr (hIneq j.1 j.2)

end LagrangeCalculus

section LagrangeGradientAndKKT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {τ σ : Finset ℕ}

/-- Formula for `gradient (fun m ↦ p.lagrangeFunction m lam mu) x` when `p.objective`, all equality
constraints on `τ`, and all inequality constraints in the support of `mu` are differentiable at
`x`. -/
theorem gradient_lagrangeFunction_of_support (p : ConstrainedOptimizationProblem E τ σ)
    {x : E} (lam : τ → ℝ) (mu : σ → ℝ) (hf : DifferentiableAt ℝ p.objective x)
    (hEq : ∀ i ∈ τ, DifferentiableAt ℝ (p.eqConstraints i) x)
    (hIneq : ∀ j : σ, mu j = 0 ∨ DifferentiableAt ℝ (p.ineqConstraints j.1) x) :
    gradient (fun m ↦ p.lagrangeFunction m lam mu) x =
      gradient p.objective x - (∑ i : τ, lam i • gradient (p.eqConstraints i.1) x) -
        (∑ j : σ, mu j • gradient (p.ineqConstraints j.1) x) :=
  (InnerProductSpace.toDual ℝ E).injective <| by
    rw [toDual_gradient, p.fderiv_lagrangeFunction_of_support lam mu hf hEq hIneq]
    simp [map_sub, map_sum, map_smul]

/-- Formula for `gradient (fun m ↦ p.lagrangeFunction m lam mu) x` when `p.objective` and all
constraints on `τ` and `σ` are differentiable at `x`. -/
theorem gradient_lagrangeFunction (p : ConstrainedOptimizationProblem E τ σ)
    {x : E} (lam : τ → ℝ) (mu : σ → ℝ) (hf : DifferentiableAt ℝ p.objective x)
    (hEq : ∀ i ∈ τ, DifferentiableAt ℝ (p.eqConstraints i) x)
    (hIneq : ∀ j ∈ σ, DifferentiableAt ℝ (p.ineqConstraints j) x) :
    gradient (fun m ↦ p.lagrangeFunction m lam mu) x =
      gradient p.objective x - (∑ i : τ, lam i • gradient (p.eqConstraints i.1) x) -
        (∑ j : σ, mu j • gradient (p.ineqConstraints j.1) x) :=
  p.gradient_lagrangeFunction_of_support lam mu hf hEq fun j ↦ Or.inr (hIneq j.1 j.2)

/-- Karush–Kuhn–Tucker point predicate at `(x, lam, mu)` for `p` on a complete real inner product
space: vanishing Lagrangian gradient at `x`, primal feasibility `x ∈ p.feasSet`, dual
nonnegativity `0 ≤ mu j`, and complementary slackness `mu j * p.ineqConstraints j.1 x = 0`. -/
def kktPoint (p : ConstrainedOptimizationProblem E τ σ) (x : E) (lam : τ → ℝ) (mu : σ → ℝ) :
    Prop :=
  gradient (fun m ↦ p.lagrangeFunction m lam mu) x = 0 ∧ x ∈ p.feasSet ∧
    (∀ j : σ, 0 ≤ mu j) ∧ (∀ j : σ, mu j * p.ineqConstraints j.1 x = 0)

/-- Definitional unfolding of `ConstrainedOptimizationProblem.kktPoint`. -/
theorem kktPoint_def (p : ConstrainedOptimizationProblem E τ σ) (x : E) (lam : τ → ℝ)
    (mu : σ → ℝ) :
    p.kktPoint x lam mu = (gradient (fun m ↦ p.lagrangeFunction m lam mu) x = 0 ∧
      x ∈ p.feasSet ∧ (∀ j : σ, 0 ≤ mu j) ∧ (∀ j : σ, mu j * p.ineqConstraints j.1 x = 0)) := rfl

@[simp, grind =]
theorem kktPoint_iff (p : ConstrainedOptimizationProblem E τ σ) (x : E) (lam : τ → ℝ)
    (mu : σ → ℝ) :
    p.kktPoint x lam mu ↔ gradient (fun m ↦ p.lagrangeFunction m lam mu) x = 0 ∧
      x ∈ p.feasSet ∧ (∀ j : σ, 0 ≤ mu j) ∧ (∀ j : σ, mu j * p.ineqConstraints j.1 x = 0) :=
  Iff.rfl

/-- Under `x ∈ p.domain` and differentiability of `p.objective` and all constraints on `τ` and `σ`
at `x`, `p.kktPoint x lam mu` is equivalent to `p.toNonlinearProgram.IsKKTPoint x lam mu`. -/
theorem kktPoint_iff_toNonlinearProgram_isKKTPoint (p : ConstrainedOptimizationProblem E τ σ)
    {x : E} (lam : τ → ℝ) (mu : σ → ℝ) (hdom : x ∈ p.domain)
    (hf : DifferentiableAt ℝ p.objective x)
    (hEq : ∀ i ∈ τ, DifferentiableAt ℝ (p.eqConstraints i) x)
    (hIneq : ∀ j ∈ σ, DifferentiableAt ℝ (p.ineqConstraints j) x) :
    p.kktPoint x lam mu ↔ p.toNonlinearProgram.IsKKTPoint x lam mu := by
  have hlag : (fun m ↦ p.lagrangeFunction m lam mu) =
      (fun m ↦ p.toNonlinearProgram.lagrangian m lam mu) :=
    funext fun m ↦ p.lagrangeFunction_eq_lagrangian m lam mu
  rw [p.kktPoint_iff, hlag,
    p.toNonlinearProgram.isKKTPoint_iff_gradient_lagrangian lam mu hf
      (fun i ↦ hEq i.1 i.2) (fun j ↦ hIneq j.1 j.2),
    p.mem_feasSet_iff, p.feasPoint_iff_mem_domain_and_isFeasible]
  exact ⟨fun ⟨hgrad, ⟨_, hfeas⟩, hmu, hcs⟩ ↦ ⟨hfeas, hmu, hcs, hgrad⟩,
    fun ⟨hfeas, hmu, hcs, hgrad⟩ ↦ ⟨hgrad, ⟨hdom, hfeas⟩, hmu, hcs⟩⟩

end LagrangeGradientAndKKT

end ConstrainedOptimizationProblem

/-! ### 3. First-Order Geometric Optimality Conditions -/

section GeometricOptimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {τ σ : Finset ℕ}

/-- First-order geometric optimality inequality: if `f` has a local minimum on `p.feasSet` at `loc`
and is differentiable at `loc`, then `0 ≤ ⟪gradient f loc, v⟫_ℝ` for every tangent vector
`v ∈ posTangentConeAt p.feasSet loc`. -/
theorem posTangentCone_localmin_inner_nonneg {f : E → ℝ} {loc : E}
    (p : ConstrainedOptimizationProblem E τ σ) (hl : IsLocalMinOn f p.feasSet loc)
    (hf : DifferentiableAt ℝ f loc) :
    ∀ v ∈ posTangentConeAt p.feasSet loc, 0 ≤ ⟪gradient f loc, v⟫_ℝ := by
  intro v hv
  have hfd : HasFDerivWithinAt f (InnerProductSpace.toDual ℝ E (gradient f loc)) p.feasSet loc :=
    (hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt).hasFDerivWithinAt
  simpa using hl.hasFDerivWithinAt_nonneg hfd hv

/-- Nonnegativity of `⟪gradient p.objective loc, d⟫_ℝ` for all `d ∈ posTangentConeAt p.feasSet loc`
is equivalent to `posTangentConeAt p.feasSet loc` having empty intersection with the open halfspace
of strict descent directions `{d | ⟪gradient p.objective loc, d⟫_ℝ < 0}`. -/
theorem forall_mem_posTangentCone_inner_nonneg_iff {p : ConstrainedOptimizationProblem E τ σ}
    {loc : E} :
    (∀ d ∈ posTangentConeAt p.feasSet loc, 0 ≤ ⟪gradient p.objective loc, d⟫_ℝ) ↔
      posTangentConeAt p.feasSet loc ∩ {d | ⟪gradient p.objective loc, d⟫_ℝ < 0} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h d hd ↦ not_lt_of_ge (h d hd.1) hd.2, fun h d hd ↦ ?_⟩
  by_contra hlt
  exact h d ⟨hd, lt_of_not_ge hlt⟩

/-- First-order geometric optimality condition at a local minimizer `loc` of `p`: if `p.objective`
is differentiable at `loc`, then `posTangentConeAt p.feasSet loc` contains no strict descent
direction `{d | ⟪gradient p.objective loc, d⟫_ℝ < 0}`. -/
theorem local_minima_tangentCone_inter_empty (p : ConstrainedOptimizationProblem E τ σ)
    {loc : E} (hl : p.localMinima loc) (hf : DifferentiableAt ℝ p.objective loc) :
    posTangentConeAt p.feasSet loc ∩ {d | ⟪gradient p.objective loc, d⟫_ℝ < 0} = ∅ :=
  forall_mem_posTangentCone_inner_nonneg_iff.mp
    (posTangentCone_localmin_inner_nonneg p hl.2 hf)

end GeometricOptimality

end Papers.arxiv_2503_18821
