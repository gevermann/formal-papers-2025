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

public import Papers.arxiv_2503_18821.Problem

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Deriv

/-!
# Lagrangian Dual Problem, Weak Duality, and Convex KKT Dual Optimality

This module formalizes Section 7 of Chenyi Li, Shengyang Xu, Chumin Sun, Li Zhou, and Zaiwen Wen,
*"Formalization of Optimality Conditions for Smooth Constrained Optimization Problems"*
(`arXiv:2503.18821v1`):

1. **Lagrangian dual objective and dual problem**: the extended-real dual objective
   $q(\lambda, \mu) = \inf_{x \in \mathcal{X}} \mathcal{L}(x, \lambda, \mu)$ (`dualObjective`), the
   upper bound $q(\lambda, \mu) < \top$ on nonempty domains (`dualObjective_lt_top`), and the
   packaged real-valued dual problem `dualProblem` on $\{(\lambda, \mu) \mid q(\lambda, \mu) \neq
   \bot\}$ subject to $\mu \ge 0$.
2. **Primal infimum, dual supremum, and weak duality**: extended-real optimal value functions
   `infValue` and `supValue`, attainment at global extrema (`infValue_eq_of_globalMinimum`,
   `supValue_eq_of_globalMaximum`), the pointwise lower bound $q(\lambda, \mu) \le f(x)$ for
   feasible $x$ and $\mu \ge 0$ (`dualObjective_le_objective_of_feasPoint`), and weak duality both
   for individual nonnegative multipliers (`weak_duality`) and for the dual supremum versus primal
   infimum (`weak_duality_sup_le_inf`).
3. **Convexity of the Lagrangian and KKT dual optimality**: convexity of $x \mapsto
   \mathcal{L}(x, \lambda, \mu)$ when the objective is convex, $\tau = \emptyset$, the inequality
   constraints are concave, and $\mu \ge 0$ (`convexOn_lagrangeFunction`), first-order global
   optimality of convex functions with vanishing Fréchet derivative
   (`le_of_convexOn_hasFDerivAt_zero`), zero duality gap $q(\lambda, \mu) = f(x)$, primal global
   optimality (`globalMinimum_of_kkt_convex`), dual global optimality of KKT multipliers
   (`kkt_multipliers_solution_dual_problem`), and strong duality (`strong_duality_of_kkt_convex`).

## Main declarations

- `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.dualObjective`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.dualObjective_def`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.dualObjective_apply`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.dualProblem`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.dualProblem_def`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.dualProblem_domain`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.dualProblem_objective`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.dualProblem_eqConstraints`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.dualProblem_ineqConstraints`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.dualProblem_feasPoint_iff`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.dualObjective_lt_top`.
- `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.infValue`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.infValue_def`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.supValue`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.supValue_def`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.infValue_eq_of_globalMinimum`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.supValue_eq_of_globalMaximum`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.dualObjective_le_objective_of_feasPoint`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.weak_duality`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.weak_duality_sup_le_inf`.
- `Papers.arxiv_2503_18821.le_of_convexOn_hasFDerivAt_zero`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.convexOn_lagrangeFunction`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.dualObjective_eq_objective_of_kkt_convex`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.globalMinimum_of_kkt_convex`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.kkt_multipliers_solution_dual_problem`,
  `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.strong_duality_of_kkt_convex`.

## Source correspondence

Anchored to `KKT-formalization.tex` (`arXiv:2503.18821v1`),
Section 7 (`\label{sec: weak duality}`):

- Dual objective and dual problem (`\eqref{eq: dual problem}`, `dual_objective`, `dual_problem`,
  `dual_objective_le_top`):
  `ConstrainedOptimizationProblem.dualObjective`,
  `ConstrainedOptimizationProblem.dualObjective_def`,
  `ConstrainedOptimizationProblem.dualObjective_apply`,
  `ConstrainedOptimizationProblem.dualProblem`,
  `ConstrainedOptimizationProblem.dualProblem_def`,
  `ConstrainedOptimizationProblem.dualProblem_domain`,
  `ConstrainedOptimizationProblem.dualProblem_objective`,
  `ConstrainedOptimizationProblem.dualProblem_eqConstraints`,
  `ConstrainedOptimizationProblem.dualProblem_ineqConstraints`,
  `ConstrainedOptimizationProblem.dualProblem_feasPoint_iff`,
  `ConstrainedOptimizationProblem.dualObjective_lt_top`.
- Optimal values and weak duality (`\label{thm: weak duality}`, `\eqref{eq: weak duality proof}`,
  `inf_value`, `sup_value`, `weak_duality`, `weak_duality'`):
  `ConstrainedOptimizationProblem.infValue`,
  `ConstrainedOptimizationProblem.infValue_def`,
  `ConstrainedOptimizationProblem.supValue`,
  `ConstrainedOptimizationProblem.supValue_def`,
  `ConstrainedOptimizationProblem.infValue_eq_of_globalMinimum`,
  `ConstrainedOptimizationProblem.supValue_eq_of_globalMaximum`,
  `ConstrainedOptimizationProblem.dualObjective_le_objective_of_feasPoint`,
  `ConstrainedOptimizationProblem.weak_duality`,
  `ConstrainedOptimizationProblem.weak_duality_sup_le_inf`.
- Convex inequality-constrained problems and KKT multipliers solving the dual problem
  (`\eqref{eq: weak duality problem}`, `\eqref{eq: KKT weak duality}`,
  `\label{assump: weak duality}`, `\label{thm: KKT dual}`, `convex_problem_convex_Lagrange`,
  `KKT_multipliers_solution_dual_problem`):
  `le_of_convexOn_hasFDerivAt_zero`,
  `ConstrainedOptimizationProblem.convexOn_lagrangeFunction`,
  `ConstrainedOptimizationProblem.dualObjective_eq_objective_of_kkt_convex`,
  `ConstrainedOptimizationProblem.globalMinimum_of_kkt_convex`,
  `ConstrainedOptimizationProblem.kkt_multipliers_solution_dual_problem`,
  `ConstrainedOptimizationProblem.strong_duality_of_kkt_convex`.

-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2503_18821

open Optimization

/-! ### 1. First-Order Convex Global Optimality Helper -/

private lemma concaveOn_finset_sum {E ι : Type*} [AddCommMonoid E] [SMul ℝ E]
    {s : Set E} (hs : Convex ℝ s) {t : Finset ι} {g : ι → E → ℝ}
    (hg : ∀ i ∈ t, ConcaveOn ℝ s (g i)) :
    ConcaveOn ℝ s (fun x ↦ ∑ i ∈ t, g i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using concaveOn_const (0 : ℝ) hs
  | @insert a u ha ih =>
      have ha_conc : ConcaveOn ℝ s (g a) := hg a (Finset.mem_insert_self a u)
      have hu_conc : ConcaveOn ℝ s (fun x ↦ ∑ i ∈ u, g i x) :=
        ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
      have hadd := ha_conc.add hu_conc
      have hfun : g a + (fun x ↦ ∑ i ∈ u, g i x) = fun x ↦ ∑ i ∈ insert a u, g i x := by
        ext x; simp [Finset.sum_insert ha]
      rwa [hfun] at hadd

/-- First-order global optimality condition for convex functions on a real normed space: if
`φ : E → ℝ` is convex on `Set.univ` and has zero Fréchet derivative at `x`, then `x` is a global
minimizer of `φ`. -/
theorem le_of_convexOn_hasFDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hconv : ConvexOn ℝ univ φ) {x : E} (hfd : HasFDerivAt φ (0 : E →L[ℝ] ℝ) x)
    (y : E) : φ x ≤ φ y := by
  let line : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
  have hconv1 : ConvexOn ℝ (Icc (0 : ℝ) 1) (φ ∘ line) :=
    (hconv.comp_affineMap line).subset (subset_univ _) (convex_Icc 0 1)
  have hderiv : HasDerivAt (φ ∘ line) ((0 : E →L[ℝ] ℝ) (y - x)) 0 := by
    have hfd' : HasFDerivAt φ (0 : E →L[ℝ] ℝ) (line (0 : ℝ)) := by
      simpa [line] using hfd
    exact hfd'.comp_hasDerivAt (0 : ℝ) AffineMap.hasDerivAt_lineMap
  have hslope := hconv1.le_slope_of_hasDerivAt (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) zero_lt_one hderiv
  simp only [zero_apply, slope_def_field, Function.comp_apply, line,
    AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, sub_zero, div_one, sub_nonneg]
    at hslope
  exact hslope

namespace ConstrainedOptimizationProblem

/-! ### 2. Dual Objective, Dual Problem, and Weak Duality -/

section DualAndWeakDuality

variable {E : Type*} {τ σ : Finset ℕ}

/-- The extended-real Lagrangian dual objective function
$q(\lambda, \mu) = \inf_{x \in \mathcal{X}} \mathcal{L}(x, \lambda, \mu)$ of a constrained
optimization problem `p`. -/
noncomputable def dualObjective (p : ConstrainedOptimizationProblem E τ σ) :
    (τ → ℝ) → (σ → ℝ) → EReal :=
  fun lam mu ↦ ⨅ x ∈ p.domain, (p.lagrangeFunction x lam mu : EReal)

/-- Definitional unfolding of `ConstrainedOptimizationProblem.dualObjective`. -/
theorem dualObjective_def (p : ConstrainedOptimizationProblem E τ σ) :
    p.dualObjective = fun lam mu ↦ ⨅ x ∈ p.domain, (p.lagrangeFunction x lam mu : EReal) := rfl

@[simp, grind =]
theorem dualObjective_apply (p : ConstrainedOptimizationProblem E τ σ) (lam : τ → ℝ)
    (mu : σ → ℝ) :
    p.dualObjective lam mu = ⨅ x ∈ p.domain, (p.lagrangeFunction x lam mu : EReal) := rfl

/-- The Lagrangian dual problem associated with `p`, formulated over `(τ → ℝ) × (σ → ℝ)` on the
effective domain `{x | p.dualObjective x.1 x.2 ≠ ⊥}` with real-valued objective
`(p.dualObjective x.1 x.2).toReal`, no equality constraints, and nonnegativity constraints
`0 ≤ x.2 ⟨i, h⟩` for `i ∈ σ`. -/
noncomputable def dualProblem (p : ConstrainedOptimizationProblem E τ σ) :
    ConstrainedOptimizationProblem ((τ → ℝ) × (σ → ℝ)) ∅ σ where
  domain := {x | p.dualObjective x.1 x.2 ≠ ⊥}
  objective := fun x ↦ (p.dualObjective x.1 x.2).toReal
  eqConstraints := fun _ _ ↦ 0
  ineqConstraints := fun i x ↦ if h : i ∈ σ then x.2 ⟨i, h⟩ else 0
  eq_ineq_disjoint := Finset.empty_inter σ

/-- Definitional unfolding of `ConstrainedOptimizationProblem.dualProblem`. -/
theorem dualProblem_def (p : ConstrainedOptimizationProblem E τ σ) :
    p.dualProblem =
      { domain := {x | p.dualObjective x.1 x.2 ≠ ⊥}
        objective := fun x ↦ (p.dualObjective x.1 x.2).toReal
        eqConstraints := fun _ _ ↦ 0
        ineqConstraints := fun i x ↦ if h : i ∈ σ then x.2 ⟨i, h⟩ else 0
        eq_ineq_disjoint := Finset.empty_inter σ } := rfl

@[simp, grind =]
theorem dualProblem_domain (p : ConstrainedOptimizationProblem E τ σ) :
    p.dualProblem.domain = {x | p.dualObjective x.1 x.2 ≠ ⊥} := rfl

@[simp, grind =]
theorem dualProblem_objective (p : ConstrainedOptimizationProblem E τ σ) :
    p.dualProblem.objective = fun x ↦ (p.dualObjective x.1 x.2).toReal := rfl

@[simp, grind =]
theorem dualProblem_eqConstraints (p : ConstrainedOptimizationProblem E τ σ) (i : ℕ)
    (x : (τ → ℝ) × (σ → ℝ)) :
    p.dualProblem.eqConstraints i x = 0 := rfl

@[simp, grind =]
theorem dualProblem_ineqConstraints (p : ConstrainedOptimizationProblem E τ σ) (i : ℕ)
    (x : (τ → ℝ) × (σ → ℝ)) :
    p.dualProblem.ineqConstraints i x = if h : i ∈ σ then x.2 ⟨i, h⟩ else 0 := rfl

@[simp high, grind =]
theorem dualProblem_feasPoint_iff (p : ConstrainedOptimizationProblem E τ σ)
    (x : (τ → ℝ) × (σ → ℝ)) :
    p.dualProblem.feasPoint x ↔ p.dualObjective x.1 x.2 ≠ ⊥ ∧ ∀ j : σ, 0 ≤ x.2 j := by
  rw [p.dualProblem.feasPoint_iff, p.dualProblem_domain]
  refine ⟨fun ⟨hdom, _, hineq⟩ ↦ ⟨hdom, fun j ↦ ?_⟩, fun ⟨hdom, hmu⟩ ↦ ⟨hdom, ?_, fun j hj ↦ ?_⟩⟩
  · simpa [j.2] using hineq j.1 j.2
  · intro i hi
    exact absurd hi (Finset.notMem_empty i)
  · simpa [hj] using hmu ⟨j, hj⟩

/-- Whenever the primal domain `p.domain` is nonempty, the dual objective never attains `⊤`. -/
theorem dualObjective_lt_top (p : ConstrainedOptimizationProblem E τ σ) (hp : p.domain.Nonempty) :
    ∀ (lam : τ → ℝ) (mu : σ → ℝ), p.dualObjective lam mu < ⊤ := by
  rcases hp with ⟨x₀, hx₀⟩
  intro lam mu
  rw [p.dualObjective_apply]
  exact lt_of_le_of_lt (iInf₂_le x₀ hx₀) (EReal.coe_lt_top _)

/-- Extended-real infimum optimal value $\inf \{f(x) \mid x \in \Omega\}$ of `p` over `p.feasSet`.
-/
noncomputable def infValue (p : ConstrainedOptimizationProblem E τ σ) : EReal :=
  sInf (Real.toEReal '' (p.objective '' p.feasSet))

/-- Definitional unfolding of `ConstrainedOptimizationProblem.infValue`. -/
theorem infValue_def (p : ConstrainedOptimizationProblem E τ σ) :
    p.infValue = sInf (Real.toEReal '' (p.objective '' p.feasSet)) := rfl

/-- Extended-real supremum optimal value $\sup \{f(x) \mid x \in \Omega\}$ of `p` over `p.feasSet`.
-/
noncomputable def supValue (p : ConstrainedOptimizationProblem E τ σ) : EReal :=
  sSup (Real.toEReal '' (p.objective '' p.feasSet))

/-- Definitional unfolding of `ConstrainedOptimizationProblem.supValue`. -/
theorem supValue_def (p : ConstrainedOptimizationProblem E τ σ) :
    p.supValue = sSup (Real.toEReal '' (p.objective '' p.feasSet)) := rfl

/-- At a global minimizer `x` of `p`, the primal infimum value `p.infValue` equals `p.objective x`.
-/
theorem infValue_eq_of_globalMinimum (p : ConstrainedOptimizationProblem E τ σ) {x : E}
    (hx : p.globalMinimum x) : p.infValue = (p.objective x : EReal) := by
  rw [p.globalMinimum_iff] at hx
  rw [p.infValue_def]
  refine le_antisymm ?_ ?_
  · exact sInf_le ⟨p.objective x, ⟨x, p.mem_feasSet_iff.mpr hx.1, rfl⟩, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hx.2 hy)

/-- At a global maximizer `x` of `p`, the supremum value `p.supValue` equals `p.objective x`. -/
theorem supValue_eq_of_globalMaximum (p : ConstrainedOptimizationProblem E τ σ) {x : E}
    (hx : p.globalMaximum x) : p.supValue = (p.objective x : EReal) := by
  rw [p.globalMaximum_iff] at hx
  rw [p.supValue_def]
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hx.2 hy)
  · exact le_sSup ⟨p.objective x, ⟨x, p.mem_feasSet_iff.mpr hx.1, rfl⟩, rfl⟩

/-- Pointwise weak duality inequality: for any feasible point `x` of `p`, any equality multiplier
`lam : τ → ℝ`, and any nonnegative inequality multiplier `mu : σ → ℝ`,
`p.dualObjective lam mu ≤ p.objective x`. -/
theorem dualObjective_le_objective_of_feasPoint (p : ConstrainedOptimizationProblem E τ σ)
    {x : E} (hx : p.feasPoint x) (lam : τ → ℝ) {mu : σ → ℝ} (hmu : 0 ≤ mu) :
    p.dualObjective lam mu ≤ (p.objective x : EReal) := by
  rw [p.feasPoint_iff] at hx
  rcases hx with ⟨hdom, heq, hineq⟩
  rw [p.dualObjective_apply]
  refine (iInf₂_le x hdom).trans (EReal.coe_le_coe_iff.mpr ?_)
  rw [p.lagrangeFunction_apply]
  have hsum_eq : (∑ i : τ, lam i * p.eqConstraints i.1 x) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [heq i.1 i.2, mul_zero]
  have hsum_ineq : 0 ≤ ∑ j : σ, mu j * p.ineqConstraints j.1 x :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hmu j) (hineq j.1 j.2)
  linarith

/-- **Weak duality (multiplier form)**: for any equality multiplier `lam : τ → ℝ` and any
nonnegative inequality multiplier `mu : σ → ℝ`, `p.dualObjective lam mu ≤ p.infValue`. -/
theorem weak_duality (p : ConstrainedOptimizationProblem E τ σ) (lam : τ → ℝ) {mu : σ → ℝ}
    (hmu : 0 ≤ mu) : p.dualObjective lam mu ≤ p.infValue := by
  rw [p.infValue_def]
  refine le_sInf ?_
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact p.dualObjective_le_objective_of_feasPoint (p.mem_feasSet_iff.mp hx) lam hmu

/-- **Weak duality (optimal-value form)**: the supremum optimal value of `p.dualProblem` is bounded
above by the infimum optimal value of `p`. -/
theorem weak_duality_sup_le_inf (p : ConstrainedOptimizationProblem E τ σ) :
    p.dualProblem.supValue ≤ p.infValue := by
  rcases p.feasSet.eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · rw [p.infValue_def, hemp]
    simp
  · rw [p.dualProblem.supValue_def]
    refine sSup_le ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hdom_ne : p.domain.Nonempty :=
      ⟨x₀, ((p.feasPoint_iff x₀).mp (p.mem_feasSet_iff.mp hx₀)).1⟩
    have hy_feas : p.dualObjective y.1 y.2 ≠ ⊥ ∧ ∀ j : σ, 0 ≤ y.2 j :=
      (p.dualProblem_feasPoint_iff y).mp (p.dualProblem.mem_feasSet_iff.mp hy)
    have htop : p.dualObjective y.1 y.2 ≠ ⊤ := (p.dualObjective_lt_top hdom_ne y.1 y.2).ne
    rw [p.dualProblem_objective, EReal.coe_toReal htop hy_feas.1]
    exact p.weak_duality y.1 hy_feas.2

end DualAndWeakDuality

/-! ### 3. Convexity of the Lagrangian and KKT Dual Optimality -/

section ConvexLagrange

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {τ σ : Finset ℕ}

/-- When `p.objective` is convex on `Set.univ`, there are no equality constraints (`τ = ∅`), every
inequality constraint `p.ineqConstraints j` (`j ∈ σ`) is concave on `Set.univ`, and `0 ≤ mu`, the
Lagrangian `x ↦ p.lagrangeFunction x lam mu` is convex on `Set.univ`. -/
theorem convexOn_lagrangeFunction (p : ConstrainedOptimizationProblem E τ σ)
    (hconv : ConvexOn ℝ univ p.objective) (hτ : τ = ∅)
    (hconc : ∀ j ∈ σ, ConcaveOn ℝ univ (p.ineqConstraints j))
    (lam : τ → ℝ) {mu : σ → ℝ} (hmu : 0 ≤ mu) :
    ConvexOn ℝ univ (fun x ↦ p.lagrangeFunction x lam mu) := by
  subst hτ
  have hsum_conc : ConcaveOn ℝ univ (fun x ↦ ∑ j : σ, mu j * p.ineqConstraints j.1 x) :=
    concaveOn_finset_sum convex_univ fun j _ ↦ by
      simpa only [smul_eq_mul] using (hconc j.1 j.2).smul (hmu j)
  have hsub := hconv.sub hsum_conc
  have hfun : p.objective - (fun x ↦ ∑ j : σ, mu j * p.ineqConstraints j.1 x) =
      fun x ↦ p.lagrangeFunction x lam mu := by
    ext x
    simp
  rwa [hfun] at hsub

end ConvexLagrange

section KKTDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {τ σ : Finset ℕ}

/-- Zero duality gap at a KKT point of a convex inequality-constrained problem: if `p.objective` is
convex on `Set.univ` and differentiable at `x`, `τ = ∅`, all inequality constraints on `σ` are
concave on `Set.univ` and differentiable at `x`, and `(x, lam, mu)` is a KKT point of `p`, then
`p.dualObjective lam mu = p.objective x`. -/
theorem dualObjective_eq_objective_of_kkt_convex (p : ConstrainedOptimizationProblem E τ σ)
    (hconv : ConvexOn ℝ univ p.objective) (hτ : τ = ∅) {x : E}
    (hf : DifferentiableAt ℝ p.objective x)
    (hconc : ∀ i ∈ σ, ConcaveOn ℝ univ (p.ineqConstraints i))
    (hdiff_ineq : ∀ i ∈ σ, DifferentiableAt ℝ (p.ineqConstraints i) x)
    {lam : τ → ℝ} {mu : σ → ℝ} (hkkt : p.kktPoint x lam mu) :
    p.dualObjective lam mu = (p.objective x : EReal) := by
  rcases (p.kktPoint_iff x lam mu).mp hkkt with ⟨hgrad, hx_mem, hmu, hcs⟩
  have hx_feas : p.feasPoint x := p.mem_feasSet_iff.mp hx_mem
  have hdiff_eq : ∀ i ∈ τ, DifferentiableAt ℝ (p.eqConstraints i) x := by
    subst hτ; intro i hi; exact absurd hi (Finset.notMem_empty i)
  have hdiff_lag : DifferentiableAt ℝ (fun m ↦ p.lagrangeFunction m lam mu) x :=
    p.differentiableAt_lagrangeFunction lam mu hf hdiff_eq hdiff_ineq
  have hfd0 : HasFDerivAt (fun m ↦ p.lagrangeFunction m lam mu) (0 : E →L[ℝ] ℝ) x := by
    have hg : HasGradientAt (fun m ↦ p.lagrangeFunction m lam mu) 0 x := by
      rw [← hgrad]
      exact hdiff_lag.hasGradientAt
    simpa only [map_zero] using hasGradientAt_iff_hasFDerivAt.mp hg
  have hconv_lag : ConvexOn ℝ univ (fun m ↦ p.lagrangeFunction m lam mu) :=
    p.convexOn_lagrangeFunction hconv hτ hconc lam hmu
  have hlag_min : ∀ y : E, p.lagrangeFunction x lam mu ≤ p.lagrangeFunction y lam mu :=
    le_of_convexOn_hasFDerivAt_zero hconv_lag hfd0
  have hlag_x : p.lagrangeFunction x lam mu = p.objective x := by
    subst hτ
    rw [p.lagrangeFunction_apply]
    have hsum_ineq : (∑ j : σ, mu j * p.ineqConstraints j.1 x) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ hcs j
    have hsum_eq : (∑ i : (∅ : Finset ℕ), lam i * p.eqConstraints i.1 x) = 0 := by simp
    rw [hsum_eq, hsum_ineq, sub_zero, sub_zero]
  refine le_antisymm (p.dualObjective_le_objective_of_feasPoint hx_feas lam hmu) ?_
  rw [p.dualObjective_apply, ← hlag_x]
  exact le_iInf₂ fun y _ ↦ EReal.coe_le_coe_iff.mpr (hlag_min y)

/-- Sufficiency of KKT conditions for primal global optimality in a convex inequality-constrained
problem: if `p.objective` is convex on `Set.univ` and differentiable at `x`, `τ = ∅`, all
inequality constraints on `σ` are concave on `Set.univ` and differentiable at `x`, and
`(x, lam, mu)` is a KKT point of `p`, then `x` is a global minimizer of `p`. -/
theorem globalMinimum_of_kkt_convex (p : ConstrainedOptimizationProblem E τ σ)
    (hconv : ConvexOn ℝ univ p.objective) (hτ : τ = ∅) {x : E}
    (hf : DifferentiableAt ℝ p.objective x)
    (hconc : ∀ i ∈ σ, ConcaveOn ℝ univ (p.ineqConstraints i))
    (hdiff_ineq : ∀ i ∈ σ, DifferentiableAt ℝ (p.ineqConstraints i) x)
    {lam : τ → ℝ} {mu : σ → ℝ} (hkkt : p.kktPoint x lam mu) :
    p.globalMinimum x := by
  have hdual_eq := p.dualObjective_eq_objective_of_kkt_convex hconv hτ hf hconc hdiff_ineq hkkt
  rcases (p.kktPoint_iff x lam mu).mp hkkt with ⟨_, hx_mem, hmu, _⟩
  rw [p.globalMinimum_iff]
  refine ⟨p.mem_feasSet_iff.mp hx_mem, fun y hy ↦ ?_⟩
  have hle : (p.objective x : EReal) ≤ (p.objective y : EReal) := by
    rw [← hdual_eq]
    exact p.dualObjective_le_objective_of_feasPoint (p.mem_feasSet_iff.mp hy) lam hmu
  exact EReal.coe_le_coe_iff.mp hle

/-- **KKT multipliers solve the dual problem**: if `p.objective` is convex on `Set.univ` and
differentiable at `x`, `τ = ∅`, all inequality constraints on `σ` are concave on `Set.univ` and
differentiable at `x`, and `(x, lam, mu)` is a KKT point of `p`, then `(lam, mu)` is a global
maximizer of `p.dualProblem`. -/
theorem kkt_multipliers_solution_dual_problem (p : ConstrainedOptimizationProblem E τ σ)
    (hconv : ConvexOn ℝ univ p.objective) (hτ : τ = ∅) {x : E}
    (hf : DifferentiableAt ℝ p.objective x)
    (hconc : ∀ i ∈ σ, ConcaveOn ℝ univ (p.ineqConstraints i))
    (hdiff_ineq : ∀ i ∈ σ, DifferentiableAt ℝ (p.ineqConstraints i) x)
    {lam : τ → ℝ} {mu : σ → ℝ} (hkkt : p.kktPoint x lam mu) :
    p.dualProblem.globalMaximum (lam, mu) := by
  have hdual_eq := p.dualObjective_eq_objective_of_kkt_convex hconv hτ hf hconc hdiff_ineq hkkt
  rcases (p.kktPoint_iff x lam mu).mp hkkt with ⟨_, hx_mem, hmu, _⟩
  have hx_feas : p.feasPoint x := p.mem_feasSet_iff.mp hx_mem
  have hdom_ne : p.domain.Nonempty := ⟨x, (p.feasPoint_iff x).mp hx_feas |>.1⟩
  have hdual_feas : p.dualProblem.feasPoint (lam, mu) := by
    rw [p.dualProblem_feasPoint_iff]
    exact ⟨by rw [hdual_eq]; exact EReal.coe_ne_bot _, hmu⟩
  rw [p.dualProblem.globalMaximum_iff]
  refine ⟨hdual_feas, fun y hy ↦ ?_⟩
  have hy_feas : p.dualObjective y.1 y.2 ≠ ⊥ ∧ ∀ j : σ, 0 ≤ y.2 j :=
    (p.dualProblem_feasPoint_iff y).mp (p.dualProblem.mem_feasSet_iff.mp hy)
  have hle : p.dualObjective y.1 y.2 ≤ (p.objective x : EReal) :=
    p.dualObjective_le_objective_of_feasPoint hx_feas y.1 hy_feas.2
  have htop : p.dualObjective y.1 y.2 ≠ ⊤ := (p.dualObjective_lt_top hdom_ne y.1 y.2).ne
  have hle_coe : ((p.dualObjective y.1 y.2).toReal : EReal) ≤ (p.objective x : EReal) := by
    rwa [EReal.coe_toReal htop hy_feas.1]
  change p.dualProblem.objective y ≤ p.dualProblem.objective (lam, mu)
  rw [p.dualProblem_objective]
  dsimp only
  rw [hdual_eq, EReal.toReal_coe]
  exact EReal.coe_le_coe_iff.mp hle_coe

/-- **Strong duality at a KKT point of a convex inequality-constrained problem**: under convexity of
`p.objective`, `τ = ∅`, concavity of `p.ineqConstraints` on `σ`, differentiability at `x`, and
`p.kktPoint x lam mu`, the dual supremum value equals the primal infimum value. -/
theorem strong_duality_of_kkt_convex (p : ConstrainedOptimizationProblem E τ σ)
    (hconv : ConvexOn ℝ univ p.objective) (hτ : τ = ∅) {x : E}
    (hf : DifferentiableAt ℝ p.objective x)
    (hconc : ∀ i ∈ σ, ConcaveOn ℝ univ (p.ineqConstraints i))
    (hdiff_ineq : ∀ i ∈ σ, DifferentiableAt ℝ (p.ineqConstraints i) x)
    {lam : τ → ℝ} {mu : σ → ℝ} (hkkt : p.kktPoint x lam mu) :
    p.dualProblem.supValue = p.infValue := by
  have hmin := p.globalMinimum_of_kkt_convex hconv hτ hf hconc hdiff_ineq hkkt
  have hmax := p.kkt_multipliers_solution_dual_problem hconv hτ hf hconc hdiff_ineq hkkt
  have hdual_eq := p.dualObjective_eq_objective_of_kkt_convex hconv hτ hf hconc hdiff_ineq hkkt
  rw [p.dualProblem.supValue_eq_of_globalMaximum hmax, p.infValue_eq_of_globalMinimum hmin,
    p.dualProblem_objective]
  dsimp only
  rw [hdual_eq, EReal.toReal_coe]

end KKTDuality

end ConstrainedOptimizationProblem

end Papers.arxiv_2503_18821
