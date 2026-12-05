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

public import Papers.arxiv_2503_18821.ConstraintQualifications
public import Papers.arxiv_2503_18821.Duality

import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2503_18821.Farkas

/-!
# Karush–Kuhn–Tucker First-Order Necessary Optimality Conditions

This module formalizes Section 6 of Chenyi Li, Shengyang Xu, Chumin Sun, Li Zhou, and Zaiwen Wen,
*"Formalization of Optimality Conditions for Smooth Constrained Optimization Problems"*
(`arXiv:2503.18821v1`), together with concrete intended-domain non-vacuity witnesses on
`EuclideanSpace ℝ (Fin 2)`:

1. **Inactive multiplier vanishing and Farkas characterizations**: vanishing of complementary-slack
   multipliers on inactive inequality constraints (`multiplier_eq_zero_of_notMem_activeSet`),
   equivalence between absence of linearized descent directions and existence of nonnegative active
   inequality multipliers (`no_linearized_descent_iff_exists_active_multipliers`), extension by zero
   to full inequality multipliers satisfying complementary slackness
   (`no_linearized_descent_iff_exists_multipliers`,
   `exists_multipliers_of_no_linearized_descent`), and the direct `EuclideanSpace ℝ (Fin n)`
   proof path via `farkas_euclidean` (`no_linearized_descent_iff_exists_multipliers_euclidean`).
2. **First-order necessary KKT conditions**: KKT necessity at local minimizers on complete real
   inner product spaces under LICQ (`first_order_necessary_licq_of_mem_nhds`,
   `first_order_necessary_licq`, `exists_kktPoint_of_licq`) together with multiplier uniqueness
   (`kktPoint_multipliers_unique_of_licq`, `existsUnique_kktPoint_of_licq`), KKT necessity under
   Linear Constraint Qualification requiring smoothness or continuity only on inactive inequality
   constraints (`first_order_necessary_linearCQ_of_continuousAt`,
   `first_order_necessary_linearCQ`, `exists_kktPoint_of_linearCQ`), and the combined disjunctive
   KKT necessity theorem (`first_order_necessary_kkt`).
3. **Intended-domain witnesses on `EuclideanSpace ℝ (Fin 2)`**: concrete nonlinear programs
   separating `licq` from `linearCQ` with unique multipliers and both active and inactive inequality
   constraints (`exists_licq_kkt_witness_fin2`), satisfying `linearCQ` while violating `licq` in the
   presence of a nonlinear inactive inequality constraint
   (`exists_linearCQ_not_licq_kkt_witness_fin2`), and exhibiting convex primal-dual optimality and
   strong duality with a nonlinear concave inequality constraint
   (`exists_convex_kkt_dual_optimal_witness_fin2`).

## Main declarations

- `Papers.arxiv_2503_18821.ConstrainedOptimizationProblem.multiplier_eq_zero_of_notMem_activeSet`,
  `Papers.arxiv_2503_18821.no_linearized_descent_iff_exists_active_multipliers`,
  `Papers.arxiv_2503_18821.no_linearized_descent_iff_exists_multipliers`,
  `Papers.arxiv_2503_18821.exists_multipliers_of_no_linearized_descent`,
  `Papers.arxiv_2503_18821.no_linearized_descent_iff_exists_multipliers_euclidean`.
- `Papers.arxiv_2503_18821.first_order_necessary_licq_of_mem_nhds`,
  `Papers.arxiv_2503_18821.first_order_necessary_licq`,
  `Papers.arxiv_2503_18821.exists_kktPoint_of_licq`,
  `Papers.arxiv_2503_18821.kktPoint_multipliers_unique_of_licq`,
  `Papers.arxiv_2503_18821.existsUnique_kktPoint_of_licq`.
- `Papers.arxiv_2503_18821.first_order_necessary_linearCQ_of_continuousAt`,
  `Papers.arxiv_2503_18821.first_order_necessary_linearCQ`,
  `Papers.arxiv_2503_18821.exists_kktPoint_of_linearCQ`,
  `Papers.arxiv_2503_18821.first_order_necessary_kkt`.
- `Papers.arxiv_2503_18821.exists_licq_kkt_witness_fin2`,
  `Papers.arxiv_2503_18821.exists_linearCQ_not_licq_kkt_witness_fin2`,
  `Papers.arxiv_2503_18821.exists_convex_kkt_dual_optimal_witness_fin2`.

## Source correspondence

Anchored to `KKT-formalization.tex` (`arXiv:2503.18821v1`),
Section 6 (`\label{sec: KKT}`):

- Inactive multiplier vanishing and Farkas multiplier equations (`\eqref{eq: kkt grad1}`,
  `\eqref{eq: kkt grad2}`):
  `ConstrainedOptimizationProblem.multiplier_eq_zero_of_notMem_activeSet`,
  `no_linearized_descent_iff_exists_active_multipliers`,
  `no_linearized_descent_iff_exists_multipliers`,
  `exists_multipliers_of_no_linearized_descent`,
  `no_linearized_descent_iff_exists_multipliers_euclidean`.
- Theorem 13 (`\label{thm: KKT}`) under LICQ (`first_order_neccessary_LICQ`):
  `first_order_necessary_licq_of_mem_nhds`,
  `first_order_necessary_licq`,
  `exists_kktPoint_of_licq`,
  `kktPoint_multipliers_unique_of_licq`,
  `existsUnique_kktPoint_of_licq`.
- Theorem 13 (`\label{thm: KKT}`) under Linear CQ (`first_order_neccessary_LinearCQ`) and combined
  disjunctive form:
  `first_order_necessary_linearCQ_of_continuousAt`,
  `first_order_necessary_linearCQ`,
  `exists_kktPoint_of_linearCQ`,
  `first_order_necessary_kkt`.

-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators InnerProductSpace ContDiff

namespace Papers.arxiv_2503_18821

open Optimization

/-! ### 1. Inactive Multiplier Vanishing and Farkas Multiplier Characterizations -/

namespace ConstrainedOptimizationProblem

section InactiveMultiplier

variable {E : Type*} {τ σ : Finset ℕ}

/-- Complementary slackness forces any multiplier associated with an inactive inequality constraint
to vanish: if `mu j * p.ineqConstraints j.1 x = 0` and `j.1 ∉ p.activeSet x`, then `mu j = 0`. -/
theorem multiplier_eq_zero_of_notMem_activeSet (p : ConstrainedOptimizationProblem E τ σ)
    {x : E} {mu : σ → ℝ} {j : σ} (hcs : mu j * p.ineqConstraints j.1 x = 0)
    (hinact : j.1 ∉ p.activeSet x) : mu j = 0 := by
  have hjne : p.ineqConstraints j.1 x ≠ 0 :=
    fun hj0 ↦ hinact (p.mem_activeSet_iff.mpr (Or.inr ⟨j.2, hj0⟩))
  exact (mul_eq_zero.mp hcs).resolve_right hjne

end InactiveMultiplier

end ConstrainedOptimizationProblem

section FarkasMultipliers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {τ σ : Finset ℕ}

private lemma exists_active_multipliers_iff_exists_multipliers
    (p : ConstrainedOptimizationProblem E τ σ) (loc : E) :
    (∃ (lam : τ → ℝ) (muAct : ↑(σ ∩ p.activeSet loc) → ℝ),
      (∀ j, 0 ≤ muAct j) ∧
      gradient p.objective loc =
        (∑ i : τ, lam i • gradient (p.eqConstraints i.1) loc) +
          (∑ j, muAct j • gradient (p.ineqConstraints j.1) loc)) ↔
      ∃ (lam : τ → ℝ) (mu : σ → ℝ),
        (∀ j : σ, 0 ≤ mu j) ∧
        (∀ j : σ, mu j * p.ineqConstraints j.1 loc = 0) ∧
        gradient p.objective loc =
          (∑ i : τ, lam i • gradient (p.eqConstraints i.1) loc) +
            (∑ j : σ, mu j • gradient (p.ineqConstraints j.1) loc) := by
  classical
  let G : ℕ → E := fun k ↦ gradient (p.ineqConstraints k) loc
  refine ⟨?_, ?_⟩
  · rintro ⟨lam, muAct, hmuAct, hgrad⟩
    let muNat : ℕ → ℝ := fun k ↦ if hk : k ∈ σ ∩ p.activeSet loc then muAct ⟨k, hk⟩ else 0
    refine ⟨lam, fun j ↦ muNat j.1, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
    · dsimp only [muNat]
      split_ifs with hj
      · exact hmuAct ⟨j.1, hj⟩
      · exact le_rfl
    · dsimp only [muNat]
      split_ifs with hj
      · rw [(p.mem_inter_activeSet_ineq_iff.mp hj).2, mul_zero]
      · rw [zero_mul]
    · have hsum_act : (∑ j : ↑(σ ∩ p.activeSet loc), muAct j • G j.1) =
          ∑ k ∈ σ ∩ p.activeSet loc, muNat k • G k := by
        rw [← Finset.sum_coe_sort (σ ∩ p.activeSet loc) (fun k ↦ muNat k • G k)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [muNat, j.2, ↓reduceDIte]
      have hsum_full : (∑ j : σ, muNat j.1 • G j.1) = ∑ k ∈ σ, muNat k • G k := by
        rw [← Finset.sum_coe_sort σ (fun k ↦ muNat k • G k)]
      have hsub : ∑ k ∈ σ ∩ p.activeSet loc, muNat k • G k = ∑ k ∈ σ, muNat k • G k := by
        refine Finset.sum_subset Finset.inter_subset_left fun k _ hk ↦ ?_
        simp only [muNat, hk, ↓reduceDIte, zero_smul]
      change gradient p.objective loc =
        (∑ i : τ, lam i • gradient (p.eqConstraints i.1) loc) + ∑ j : σ, muNat j.1 • G j.1
      rw [hsum_full, ← hsub, ← hsum_act, ← hgrad]
  · rintro ⟨lam, mu, hmu, hcs, hgrad⟩
    let muNat : ℕ → ℝ := fun k ↦ if hk : k ∈ σ then mu ⟨k, hk⟩ else 0
    refine ⟨lam, fun j ↦ mu ⟨j.1, (Finset.mem_inter.mp j.2).1⟩,
      fun j ↦ hmu ⟨j.1, (Finset.mem_inter.mp j.2).1⟩, ?_⟩
    have hsum_full : (∑ j : σ, mu j • G j.1) = ∑ k ∈ σ, muNat k • G k := by
      rw [← Finset.sum_coe_sort σ (fun k ↦ muNat k • G k)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [muNat, j.2, ↓reduceDIte]
    have hsum_act :
        (∑ j : ↑(σ ∩ p.activeSet loc), mu ⟨j.1, (Finset.mem_inter.mp j.2).1⟩ • G j.1) =
          ∑ k ∈ σ ∩ p.activeSet loc, muNat k • G k := by
      rw [← Finset.sum_coe_sort (σ ∩ p.activeSet loc) (fun k ↦ muNat k • G k)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [muNat, (Finset.mem_inter.mp j.2).1, ↓reduceDIte]
    have hsub : ∑ k ∈ σ ∩ p.activeSet loc, muNat k • G k = ∑ k ∈ σ, muNat k • G k := by
      refine Finset.sum_subset Finset.inter_subset_left fun k hkσ hknot ↦ ?_
      have hknot_act : k ∉ p.activeSet loc := fun hkact ↦ hknot (Finset.mem_inter.mpr ⟨hkσ, hkact⟩)
      have hmu0 : mu ⟨k, hkσ⟩ = 0 :=
        p.multiplier_eq_zero_of_notMem_activeSet (hcs ⟨k, hkσ⟩) hknot_act
      simp only [muNat, hkσ, ↓reduceDIte, hmu0, zero_smul]
    change gradient p.objective loc =
      (∑ i : τ, lam i • gradient (p.eqConstraints i.1) loc) +
        ∑ j : ↑(σ ∩ p.activeSet loc), mu ⟨j.1, (Finset.mem_inter.mp j.2).1⟩ • G j.1
    rw [hsum_act, hsub, ← hsum_full, ← hgrad]

/-- On a complete real inner product space, no linearized feasible direction is a strict descent
direction of `p.objective` at `loc` if and only if `gradient p.objective loc` is a linear
combination of equality constraint gradients on `τ` plus a nonnegative linear combination of active
inequality constraint gradients on `σ ∩ p.activeSet loc`. -/
theorem no_linearized_descent_iff_exists_active_multipliers
    {p : ConstrainedOptimizationProblem E τ σ} {loc : E} :
    (¬ ∃ d : E, (∀ i ∈ τ, ⟪gradient (p.eqConstraints i) loc, d⟫_ℝ = 0) ∧
      (∀ j ∈ σ ∩ p.activeSet loc, 0 ≤ ⟪gradient (p.ineqConstraints j) loc, d⟫_ℝ) ∧
      ⟪gradient p.objective loc, d⟫_ℝ < 0) ↔
      ∃ (lam : τ → ℝ) (muAct : ↑(σ ∩ p.activeSet loc) → ℝ),
        (∀ j, 0 ≤ muAct j) ∧
        gradient p.objective loc =
          (∑ i : τ, lam i • gradient (p.eqConstraints i.1) loc) +
            (∑ j, muAct j • gradient (p.ineqConstraints j.1) loc) := by
  have hfarkas := (farkas_hilbert
    (fun i : τ ↦ gradient (p.eqConstraints i.1) loc)
    (fun j : ↑(σ ∩ p.activeSet loc) ↦ gradient (p.ineqConstraints j.1) loc)
    (gradient p.objective loc)).symm
  refine Iff.trans (not_congr (exists_congr fun d ↦ ?_)) hfarkas
  simp only [Subtype.forall]

/-- On a complete real inner product space, no linearized feasible direction is a strict descent
direction of `p.objective` at `loc` if and only if there exist multipliers `lam : τ → ℝ` and
`mu : σ → ℝ` satisfying dual nonnegativity, complementary slackness at `loc`, and the KKT gradient
balance equation. -/
theorem no_linearized_descent_iff_exists_multipliers
    {p : ConstrainedOptimizationProblem E τ σ} {loc : E} :
    (¬ ∃ d : E, (∀ i ∈ τ, ⟪gradient (p.eqConstraints i) loc, d⟫_ℝ = 0) ∧
      (∀ j ∈ σ ∩ p.activeSet loc, 0 ≤ ⟪gradient (p.ineqConstraints j) loc, d⟫_ℝ) ∧
      ⟪gradient p.objective loc, d⟫_ℝ < 0) ↔
      ∃ (lam : τ → ℝ) (mu : σ → ℝ),
        (∀ j : σ, 0 ≤ mu j) ∧
        (∀ j : σ, mu j * p.ineqConstraints j.1 loc = 0) ∧
        gradient p.objective loc =
          (∑ i : τ, lam i • gradient (p.eqConstraints i.1) loc) +
            (∑ j : σ, mu j • gradient (p.ineqConstraints j.1) loc) :=
  no_linearized_descent_iff_exists_active_multipliers.trans
    (exists_active_multipliers_iff_exists_multipliers p loc)

/-- Existence of KKT-compatible multipliers `(lam, mu)` on `τ` and `σ` whenever no linearized
feasible direction is a strict descent direction of `p.objective` at `loc`. -/
theorem exists_multipliers_of_no_linearized_descent
    {p : ConstrainedOptimizationProblem E τ σ} {loc : E}
    (h : ¬ ∃ d : E, (∀ i ∈ τ, ⟪gradient (p.eqConstraints i) loc, d⟫_ℝ = 0) ∧
      (∀ j ∈ σ ∩ p.activeSet loc, 0 ≤ ⟪gradient (p.ineqConstraints j) loc, d⟫_ℝ) ∧
      ⟪gradient p.objective loc, d⟫_ℝ < 0) :
    ∃ (lam : τ → ℝ) (mu : σ → ℝ),
      (∀ j : σ, 0 ≤ mu j) ∧
      (∀ j : σ, mu j * p.ineqConstraints j.1 loc = 0) ∧
      gradient p.objective loc =
        (∑ i : τ, lam i • gradient (p.eqConstraints i.1) loc) +
          (∑ j : σ, mu j • gradient (p.ineqConstraints j.1) loc) :=
  no_linearized_descent_iff_exists_multipliers.mp h

end FarkasMultipliers

section FarkasMultipliersEuclidean

variable {n : ℕ} {τ σ : Finset ℕ}

/-- Euclidean specialization of `no_linearized_descent_iff_exists_multipliers` on
`EuclideanSpace ℝ (Fin n)`, proved directly from `farkas_euclidean` via the conic Carathéodory and
geometric Hahn–Banach separation proof path. -/
theorem no_linearized_descent_iff_exists_multipliers_euclidean
    {p : ConstrainedOptimizationProblem (EuclideanSpace ℝ (Fin n)) τ σ}
    {loc : EuclideanSpace ℝ (Fin n)} :
    (¬ ∃ d : EuclideanSpace ℝ (Fin n),
      (∀ i ∈ τ, ⟪gradient (p.eqConstraints i) loc, d⟫_ℝ = 0) ∧
      (∀ j ∈ σ ∩ p.activeSet loc, 0 ≤ ⟪gradient (p.ineqConstraints j) loc, d⟫_ℝ) ∧
      ⟪gradient p.objective loc, d⟫_ℝ < 0) ↔
      ∃ (lam : τ → ℝ) (mu : σ → ℝ),
        (∀ j : σ, 0 ≤ mu j) ∧
        (∀ j : σ, mu j * p.ineqConstraints j.1 loc = 0) ∧
        gradient p.objective loc =
          (∑ i : τ, lam i • gradient (p.eqConstraints i.1) loc) +
            (∑ j : σ, mu j • gradient (p.ineqConstraints j.1) loc) :=
  (farkas_euclidean (τ := τ) (σ := σ ∩ p.activeSet loc)
    (a := fun i ↦ gradient (p.eqConstraints i) loc)
    (b := fun j ↦ gradient (p.ineqConstraints j) loc)
    (c := gradient p.objective loc)).symm.trans
    (exists_active_multipliers_iff_exists_multipliers p loc)

end FarkasMultipliersEuclidean

/-! ### 2. First-Order Necessary KKT Conditions -/

section KKTNecessary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {τ σ : Finset ℕ}

/-- **First-order necessary KKT conditions under LICQ (`p.domain ∈ 𝓝 loc`)**: at a local minimizer
`loc` of `p` on a complete real inner product space with differentiable objective, $C^1$ equality
and inequality constraints at `loc`, `p.licq loc`, and `p.domain ∈ 𝓝 loc`, `loc` is feasible and
admits multipliers `(lam, mu)` with vanishing Lagrangian gradient, nonnegative inequality
multipliers, and complementary slackness. -/
theorem first_order_necessary_licq_of_mem_nhds
    {p : ConstrainedOptimizationProblem E τ σ} {loc : E} (hl : p.localMinima loc)
    (hf : DifferentiableAt ℝ p.objective loc)
    (conte : ∀ i ∈ τ, ContDiffAt ℝ (1 : ℕ) (p.eqConstraints i) loc)
    (conti : ∀ j ∈ σ, ContDiffAt ℝ (1 : ℕ) (p.ineqConstraints j) loc)
    (hlicq : p.licq loc) (hdomain : p.domain ∈ 𝓝 loc) :
    p.feasPoint loc ∧
      ∃ (lam : τ → ℝ) (mu : σ → ℝ),
        gradient (fun m ↦ p.lagrangeFunction m lam mu) loc = 0 ∧
        (∀ j : σ, 0 ≤ mu j) ∧
        (∀ j : σ, mu j * p.ineqConstraints j.1 loc = 0) := by
  have hfeas : p.feasPoint loc := (p.localMinima_iff loc).mp hl |>.1
  have hempty :
      p.linearizedFeasibleDirections loc ∩ {d | ⟪gradient p.objective loc, d⟫_ℝ < 0} = ∅ := by
    rw [licq_linearizedFeasibleDirections_eq_posTangentCone_of_mem_nhds
      (p.mem_feasSet_iff.mpr hfeas) conte conti hlicq hdomain]
    exact local_minima_tangentCone_inter_empty p hl hf
  have hnodesc : ¬ ∃ d : E, (∀ i ∈ τ, ⟪gradient (p.eqConstraints i) loc, d⟫_ℝ = 0) ∧
      (∀ j ∈ σ ∩ p.activeSet loc, 0 ≤ ⟪gradient (p.ineqConstraints j) loc, d⟫_ℝ) ∧
      ⟪gradient p.objective loc, d⟫_ℝ < 0 := by
    rw [Set.eq_empty_iff_forall_notMem] at hempty
    rintro ⟨d, hdEq, hdIneq, hdObj⟩
    exact hempty d ⟨p.mem_linearizedFeasibleDirections_iff.mpr ⟨hdEq, hdIneq⟩, hdObj⟩
  obtain ⟨lam, mu, hmu, hcs, hgrad_eq⟩ := exists_multipliers_of_no_linearized_descent hnodesc
  have hlag_grad : gradient (fun m ↦ p.lagrangeFunction m lam mu) loc = 0 := by
    rw [p.gradient_lagrangeFunction lam mu hf
      (fun i hi ↦ (conte i hi).differentiableAt one_ne_zero)
      (fun j hj ↦ (conti j hj).differentiableAt one_ne_zero),
      sub_sub, hgrad_eq, sub_self]
  exact ⟨hfeas, lam, mu, hlag_grad, hmu, hcs⟩

/-- **First-order necessary KKT conditions under LICQ (`p.domain = Set.univ`)**: at a local
minimizer `loc` of `p` with `p.domain = Set.univ`, differentiable objective, $C^1$ constraints at
`loc`, and `p.licq loc`, `loc` is feasible and admits multipliers `(lam, mu)` satisfying
stationarity, dual nonnegativity, and complementary slackness. -/
theorem first_order_necessary_licq
    {p : ConstrainedOptimizationProblem E τ σ} {loc : E} (hl : p.localMinima loc)
    (hf : DifferentiableAt ℝ p.objective loc)
    (conte : ∀ i ∈ τ, ContDiffAt ℝ (1 : ℕ) (p.eqConstraints i) loc)
    (conti : ∀ j ∈ σ, ContDiffAt ℝ (1 : ℕ) (p.ineqConstraints j) loc)
    (hlicq : p.licq loc) (hdomain : p.domain = univ) :
    p.feasPoint loc ∧
      ∃ (lam : τ → ℝ) (mu : σ → ℝ),
        gradient (fun m ↦ p.lagrangeFunction m lam mu) loc = 0 ∧
        (∀ j : σ, 0 ≤ mu j) ∧
        (∀ j : σ, mu j * p.ineqConstraints j.1 loc = 0) :=
  first_order_necessary_licq_of_mem_nhds hl hf conte conti hlicq (hdomain.symm ▸ univ_mem)

/-- Packaged `kktPoint` form of first-order KKT necessity under LICQ when `p.domain = Set.univ`. -/
theorem exists_kktPoint_of_licq
    {p : ConstrainedOptimizationProblem E τ σ} {loc : E} (hl : p.localMinima loc)
    (hf : DifferentiableAt ℝ p.objective loc)
    (conte : ∀ i ∈ τ, ContDiffAt ℝ (1 : ℕ) (p.eqConstraints i) loc)
    (conti : ∀ j ∈ σ, ContDiffAt ℝ (1 : ℕ) (p.ineqConstraints j) loc)
    (hlicq : p.licq loc) (hdomain : p.domain = univ) :
    ∃ (lam : τ → ℝ) (mu : σ → ℝ), p.kktPoint loc lam mu := by
  obtain ⟨hfeas, lam, mu, hgrad, hmu, hcs⟩ :=
    first_order_necessary_licq hl hf conte conti hlicq hdomain
  exact ⟨lam, mu, (p.kktPoint_iff loc lam mu).mpr ⟨hgrad, p.mem_feasSet_iff.mpr hfeas, hmu, hcs⟩⟩

/-- Under `p.licq loc` and differentiability of `p.objective` and all constraints on `τ` and `σ` at
`loc`, KKT multipliers `(lam, mu)` satisfying `p.kktPoint loc lam mu` are uniquely determined. -/
theorem kktPoint_multipliers_unique_of_licq
    {p : ConstrainedOptimizationProblem E τ σ} {loc : E}
    {lam₁ lam₂ : τ → ℝ} {mu₁ mu₂ : σ → ℝ}
    (hlicq : p.licq loc) (hf : DifferentiableAt ℝ p.objective loc)
    (hEq : ∀ i ∈ τ, DifferentiableAt ℝ (p.eqConstraints i) loc)
    (hIneq : ∀ j ∈ σ, DifferentiableAt ℝ (p.ineqConstraints j) loc)
    (hkkt₁ : p.kktPoint loc lam₁ mu₁) (hkkt₂ : p.kktPoint loc lam₂ mu₂) :
    lam₁ = lam₂ ∧ mu₁ = mu₂ := by
  have hdom : loc ∈ p.domain :=
    ((p.feasPoint_iff loc).mp (p.mem_feasSet_iff.mp ((p.kktPoint_iff loc lam₁ mu₁).mp hkkt₁).2.1)).1
  have h₁ : p.toNonlinearProgram.IsKKTPoint loc lam₁ mu₁ :=
    (p.kktPoint_iff_toNonlinearProgram_isKKTPoint lam₁ mu₁ hdom hf hEq hIneq).mp hkkt₁
  have h₂ : p.toNonlinearProgram.IsKKTPoint loc lam₂ mu₂ :=
    (p.kktPoint_iff_toNonlinearProgram_isKKTPoint lam₂ mu₂ hdom hf hEq hIneq).mp hkkt₂
  exact h₁.unique_multipliers_of_hasLICQ ((p.licq_iff_toNonlinearProgram_hasLICQ loc).mp hlicq) h₂

/-- Existence and uniqueness of KKT multipliers `q : (τ → ℝ) × (σ → ℝ)` at a local minimizer `loc`
under LICQ, differentiable objective, $C^1$ constraints, and `p.domain = Set.univ`. -/
theorem existsUnique_kktPoint_of_licq
    {p : ConstrainedOptimizationProblem E τ σ} {loc : E} (hl : p.localMinima loc)
    (hf : DifferentiableAt ℝ p.objective loc)
    (conte : ∀ i ∈ τ, ContDiffAt ℝ (1 : ℕ) (p.eqConstraints i) loc)
    (conti : ∀ j ∈ σ, ContDiffAt ℝ (1 : ℕ) (p.ineqConstraints j) loc)
    (hlicq : p.licq loc) (hdomain : p.domain = univ) :
    ∃! q : (τ → ℝ) × (σ → ℝ), p.kktPoint loc q.1 q.2 := by
  obtain ⟨lam, mu, hkkt⟩ := exists_kktPoint_of_licq hl hf conte conti hlicq hdomain
  refine ⟨(lam, mu), hkkt, fun q hq ↦ ?_⟩
  obtain ⟨hlam, hmu⟩ := kktPoint_multipliers_unique_of_licq hlicq hf
    (fun i hi ↦ (conte i hi).differentiableAt one_ne_zero)
    (fun j hj ↦ (conti j hj).differentiableAt one_ne_zero) hq hkkt
  exact Prod.ext hlam hmu

/-- **First-order necessary KKT conditions under Linear CQ (`p.domain ∈ 𝓝 loc`)**: at a local
minimizer `loc` of `p` with differentiable objective, continuous inactive inequality constraints on
`σ \ p.activeSet loc`, `p.linearCQ loc`, and `p.domain ∈ 𝓝 loc`, `loc` is feasible and admits KKT
multipliers `(lam, mu)` without requiring differentiability of inactive inequality constraints. -/
theorem first_order_necessary_linearCQ_of_continuousAt
    {p : ConstrainedOptimizationProblem E τ σ} {loc : E} (hl : p.localMinima loc)
    (hf : DifferentiableAt ℝ p.objective loc)
    (hcont : ∀ i ∈ σ \ p.activeSet loc, ContinuousAt (p.ineqConstraints i) loc)
    (hlin : p.linearCQ loc) (hdomain : p.domain ∈ 𝓝 loc) :
    p.feasPoint loc ∧
      ∃ (lam : τ → ℝ) (mu : σ → ℝ),
        gradient (fun m ↦ p.lagrangeFunction m lam mu) loc = 0 ∧
        (∀ j : σ, 0 ≤ mu j) ∧
        (∀ j : σ, mu j * p.ineqConstraints j.1 loc = 0) := by
  have hfeas : p.feasPoint loc := (p.localMinima_iff loc).mp hl |>.1
  have hempty :
      p.linearizedFeasibleDirections loc ∩ {d | ⟪gradient p.objective loc, d⟫_ℝ < 0} = ∅ := by
    rw [linearCQ_linearizedFeasibleDirections_eq_posTangentCone_of_continuousAt
      (p.mem_feasSet_iff.mpr hfeas) hcont hlin hdomain]
    exact local_minima_tangentCone_inter_empty p hl hf
  have hnodesc : ¬ ∃ d : E, (∀ i ∈ τ, ⟪gradient (p.eqConstraints i) loc, d⟫_ℝ = 0) ∧
      (∀ j ∈ σ ∩ p.activeSet loc, 0 ≤ ⟪gradient (p.ineqConstraints j) loc, d⟫_ℝ) ∧
      ⟪gradient p.objective loc, d⟫_ℝ < 0 := by
    rw [Set.eq_empty_iff_forall_notMem] at hempty
    rintro ⟨d, hdEq, hdIneq, hdObj⟩
    exact hempty d ⟨p.mem_linearizedFeasibleDirections_iff.mpr ⟨hdEq, hdIneq⟩, hdObj⟩
  obtain ⟨lam, mu, hmu, hcs, hgrad_eq⟩ := exists_multipliers_of_no_linearized_descent hnodesc
  rcases (p.linearCQ_iff_active loc).mp hlin with ⟨hlinEq, hlinIneq⟩
  have hIneqSupp : ∀ j : σ, mu j = 0 ∨ DifferentiableAt ℝ (p.ineqConstraints j.1) loc := fun j ↦ by
    by_cases hj : j.1 ∈ p.activeSet loc
    · have hj0 : p.ineqConstraints j.1 loc = 0 :=
        (p.mem_inter_activeSet_ineq_iff.mp (Finset.mem_inter.mpr ⟨j.2, hj⟩)).2
      exact Or.inr ((hlinIneq j.1 j.2 hj0).differentiable loc)
    · exact Or.inl (p.multiplier_eq_zero_of_notMem_activeSet (hcs j) hj)
  have hlag_grad : gradient (fun m ↦ p.lagrangeFunction m lam mu) loc = 0 := by
    rw [p.gradient_lagrangeFunction_of_support lam mu hf
      (fun i hi ↦ (hlinEq i hi).differentiable loc) hIneqSupp,
      sub_sub, hgrad_eq, sub_self]
  exact ⟨hfeas, lam, mu, hlag_grad, hmu, hcs⟩

/-- **First-order necessary KKT conditions under Linear CQ (`p.domain = Set.univ`)**: at a local
minimizer `loc` of `p` with `p.domain = Set.univ`, differentiable objective, $C^1$ inactive
inequality constraints on `σ \ p.activeSet loc`, and `p.linearCQ loc`, `loc` is feasible and admits
multipliers `(lam, mu)` satisfying stationarity, dual nonnegativity, and complementary slackness. -/
theorem first_order_necessary_linearCQ
    {p : ConstrainedOptimizationProblem E τ σ} {loc : E} (hl : p.localMinima loc)
    (hf : DifferentiableAt ℝ p.objective loc)
    (conti : ∀ i ∈ σ \ p.activeSet loc, ContDiffAt ℝ (1 : ℕ) (p.ineqConstraints i) loc)
    (hlin : p.linearCQ loc) (hdomain : p.domain = univ) :
    p.feasPoint loc ∧
      ∃ (lam : τ → ℝ) (mu : σ → ℝ),
        gradient (fun m ↦ p.lagrangeFunction m lam mu) loc = 0 ∧
        (∀ j : σ, 0 ≤ mu j) ∧
        (∀ j : σ, mu j * p.ineqConstraints j.1 loc = 0) :=
  first_order_necessary_linearCQ_of_continuousAt hl hf
    (fun i hi ↦ (conti i hi).continuousAt) hlin (hdomain.symm ▸ univ_mem)

/-- Packaged `kktPoint` form of first-order KKT necessity under Linear CQ when
`p.domain = Set.univ`. -/
theorem exists_kktPoint_of_linearCQ
    {p : ConstrainedOptimizationProblem E τ σ} {loc : E} (hl : p.localMinima loc)
    (hf : DifferentiableAt ℝ p.objective loc)
    (conti : ∀ i ∈ σ \ p.activeSet loc, ContDiffAt ℝ (1 : ℕ) (p.ineqConstraints i) loc)
    (hlin : p.linearCQ loc) (hdomain : p.domain = univ) :
    ∃ (lam : τ → ℝ) (mu : σ → ℝ), p.kktPoint loc lam mu := by
  obtain ⟨hfeas, lam, mu, hgrad, hmu, hcs⟩ :=
    first_order_necessary_linearCQ hl hf conti hlin hdomain
  exact ⟨lam, mu, (p.kktPoint_iff loc lam mu).mpr ⟨hgrad, p.mem_feasSet_iff.mpr hfeas, hmu, hcs⟩⟩

/-- **Karush–Kuhn–Tucker first-order necessary optimality conditions**: if `loc` is a local
minimizer of `p` with `p.domain = Set.univ`, `p.objective` is differentiable at `loc`, all equality
constraints on `τ` and inequality constraints on `σ` are $C^1$ at `loc`, and either `p.licq loc` or
`p.linearCQ loc` holds, then there exist Lagrange multipliers `(lam, mu)` such that
`p.kktPoint loc lam mu`. -/
theorem first_order_necessary_kkt
    {p : ConstrainedOptimizationProblem E τ σ} {loc : E} (hl : p.localMinima loc)
    (hf : DifferentiableAt ℝ p.objective loc)
    (conte : ∀ i ∈ τ, ContDiffAt ℝ (1 : ℕ) (p.eqConstraints i) loc)
    (conti : ∀ j ∈ σ, ContDiffAt ℝ (1 : ℕ) (p.ineqConstraints j) loc)
    (hcq : p.licq loc ∨ p.linearCQ loc) (hdomain : p.domain = univ) :
    ∃ (lam : τ → ℝ) (mu : σ → ℝ), p.kktPoint loc lam mu := by
  rcases hcq with hlicq | hlin
  · exact exists_kktPoint_of_licq hl hf conte conti hlicq hdomain
  · exact exists_kktPoint_of_linearCQ hl hf
      (fun i hi ↦ conti i (Finset.mem_sdiff.mp hi).1) hlin hdomain

end KKTNecessary

/-! ### 3. Concrete Intended-Domain Non-Vacuity Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def e2_0 : E2 := EuclideanSpace.single 0 (1 : ℝ)
private noncomputable def e2_1 : E2 := EuclideanSpace.single 1 (1 : ℝ)

private lemma inner_e2_0_self : ⟪e2_0, e2_0⟫_ℝ = 1 := by simp [e2_0]
private lemma inner_e2_0_e2_1 : ⟪e2_0, e2_1⟫_ℝ = 0 := by
  simp [e2_0, e2_1, EuclideanSpace.inner_single_right]
private lemma inner_e2_1_e2_0 : ⟪e2_1, e2_0⟫_ℝ = 0 := by rw [real_inner_comm, inner_e2_0_e2_1]
private lemma inner_e2_1_self : ⟪e2_1, e2_1⟫_ℝ = 1 := by simp [e2_1]

private lemma contDiff_half_inner_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : WithTop ℕ∞} : ContDiff ℝ n (fun x : E ↦ (1 / 2 : ℝ) * ⟪x, x⟫_ℝ) :=
  contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)

private lemma hasGradientAt_half_inner_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x : E) :
    HasGradientAt (fun y : E ↦ (1 / 2 : ℝ) * ⟪y, y⟫_ℝ) x x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfun : (fun y : E ↦ (1 / 2 : ℝ) * ⟪y, y⟫_ℝ) = fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 :=
    funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
  rw [hfun]
  refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  ring

private lemma hasGradientAt_inner_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (a : E) (b : ℝ) (x : E) :
    HasGradientAt (fun y : E ↦ ⟪y, a⟫_ℝ + b) a x := by
  have h := ((isLinearFun_iff.mpr ⟨a, b, rfl⟩).differentiable x).hasGradientAt
  rwa [gradient_inner_add_const] at h

private lemma hasGradientAt_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact (hasGradientAt_iff_hasFDerivAt.mp hf).fun_add (hasGradientAt_iff_hasFDerivAt.mp hg)

private lemma convexOn_half_inner_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ConvexOn ℝ univ (fun x : E ↦ (1 / 2 : ℝ) * ⟪x, x⟫_ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff : (a * ((1 / 2 : ℝ) * ⟪x, x⟫_ℝ) + b * ((1 / 2 : ℝ) * ⟪y, y⟫_ℝ)) -
      (1 / 2 : ℝ) * ⟪a • x + b • y, a • x + b • y⟫_ℝ =
      (1 / 2 : ℝ) * (a * b * ⟪x - y, x - y⟫_ℝ) := by
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm y x]
    linear_combination -((1 / 2 : ℝ) * (a * ⟪x, x⟫_ℝ + b * ⟪y, y⟫_ℝ)) * hab
  have hnn : 0 ≤ (1 / 2 : ℝ) * (a * b * ⟪x - y, x - y⟫_ℝ) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg ha hb) real_inner_self_nonneg)
  linarith

private lemma convexOn_inner_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) : ConvexOn ℝ univ (fun x : E ↦ ⟪x, a⟫_ℝ + 0) := by
  have hfun : (fun x : E ↦ ⟪x, a⟫_ℝ + 0) = fun x : E ↦ ((innerSL ℝ).flip a).toLinearMap x := by
    ext x; rw [add_zero]; rfl
  rw [hfun]
  exact ((innerSL ℝ).flip a).toLinearMap.convexOn convex_univ

private lemma concaveOn_inner_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) : ConcaveOn ℝ univ (fun x : E ↦ ⟪x, a⟫_ℝ + 0) := by
  have hfun : (fun x : E ↦ ⟪x, a⟫_ℝ + 0) = fun x : E ↦ ((innerSL ℝ).flip a).toLinearMap x := by
    ext x; rw [add_zero]; rfl
  rw [hfun]
  exact ((innerSL ℝ).flip a).toLinearMap.concaveOn convex_univ

private lemma not_isLinearFun_of_midpoint_ne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} (v : E) (hne : f v + f (-v) ≠ 2 * f 0) :
    ¬ isLinearFun f := by
  rintro hlin
  rcases isLinearFun_iff.mp hlin with ⟨a, b, rfl⟩
  apply hne
  simp only [inner_neg_left, inner_zero_left]
  ring

private lemma linearIndependent_active_two {τ σ : Finset ℕ}
    {p : ConstrainedOptimizationProblem E2 τ σ} {loc : E2}
    (hact : p.activeSet loc = {0, 1})
    (hg : ∀ i : p.activeSet loc,
      (if i.1 ∈ τ then gradient (p.eqConstraints i.1) loc
        else gradient (p.ineqConstraints i.1) loc) =
      if i.1 = 0 then e2_1 else e2_0) :
    p.licq loc := by
  rw [p.licq_iff, Fintype.linearIndependent_iff]
  intro g hsum
  have h0_mem : (0 : ℕ) ∈ p.activeSet loc := by rw [hact]; decide
  have h1_mem : (1 : ℕ) ∈ p.activeSet loc := by rw [hact]; decide
  let i0 : p.activeSet loc := ⟨0, h0_mem⟩
  let i1 : p.activeSet loc := ⟨1, h1_mem⟩
  have huniv : (Finset.univ : Finset (p.activeSet loc)) = {i0, i1} := by
    ext ⟨k, hk⟩
    have hk' : k = 0 ∨ k = 1 := by
      have hk1 : k ∈ ({0, 1} : Finset ℕ) := (Finset.ext_iff.mp hact k).mp hk
      simpa using hk1
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff, i0, i1]
    exact hk'
  have hne : i0 ≠ i1 := fun h ↦ by
    have hv := congr_arg Subtype.val h
    norm_num [i0, i1] at hv
  rw [huniv, Finset.sum_pair hne, hg i0, hg i1] at hsum
  simp only [i0, i1, ↓reduceIte, Nat.one_ne_zero] at hsum
  have hg1 : g i1 = 0 := by
    have h : ⟪g i0 • e2_1 + g i1 • e2_0, e2_0⟫_ℝ = ⟪(0 : E2), e2_0⟫_ℝ :=
      congr_arg (fun u : E2 ↦ ⟪u, e2_0⟫_ℝ) hsum
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_e2_1_e2_0,
      inner_e2_0_self, inner_zero_left] at h
    linarith
  have hg0 : g i0 = 0 := by
    have h : ⟪g i0 • e2_1 + g i1 • e2_0, e2_1⟫_ℝ = ⟪(0 : E2), e2_1⟫_ℝ :=
      congr_arg (fun u : E2 ↦ ⟪u, e2_1⟫_ℝ) hsum
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_e2_1_self,
      inner_e2_0_e2_1, inner_zero_left] at h
    linarith
  intro i
  have hi : i = i0 ∨ i = i1 := by
    have := Finset.mem_univ i
    rw [huniv, Finset.mem_insert, Finset.mem_singleton] at this
    exact this
  rcases hi with rfl | rfl
  · exact hg0
  · exact hg1

/-- Intended-domain witness on `EuclideanSpace ℝ (Fin 2)` for LICQ KKT necessity and multiplier
uniqueness: a smooth nonlinear equality-and-inequality-constrained problem with `τ = {0}` and
`σ = {1, 2}` attaining its global and local minimum at `loc = 0`, with active inequality `1`,
inactive inequality `2`, `p.licq loc`, `¬ p.linearCQ loc` (due to a nonlinear equality constraint),
and unique KKT multipliers satisfying `0 < mu 1` and `mu 2 = 0`. -/
theorem exists_licq_kkt_witness_fin2 :
    ∃ (p : ConstrainedOptimizationProblem (EuclideanSpace ℝ (Fin 2)) {0} {1, 2})
      (loc : EuclideanSpace ℝ (Fin 2)),
      p.domain = univ ∧
      p.globalMinimum loc ∧
      p.localMinima loc ∧
      Differentiable ℝ p.objective ∧
      (∀ i ∈ ({0} : Finset ℕ), ContDiffAt ℝ (1 : ℕ) (p.eqConstraints i) loc) ∧
      (∀ j ∈ ({1, 2} : Finset ℕ), ContDiffAt ℝ (1 : ℕ) (p.ineqConstraints j) loc) ∧
      1 ∈ ({1, 2} : Finset ℕ) ∩ p.activeSet loc ∧
      2 ∈ ({1, 2} : Finset ℕ) \ p.activeSet loc ∧
      p.licq loc ∧
      ¬ p.linearCQ loc ∧
      (∃! q : (({0} : Finset ℕ) → ℝ) × (({1, 2} : Finset ℕ) → ℝ), p.kktPoint loc q.1 q.2) ∧
      (∃ lam mu, p.kktPoint loc lam mu ∧ 0 < mu ⟨1, by decide⟩ ∧ mu ⟨2, by decide⟩ = 0) := by
  let p : ConstrainedOptimizationProblem E2 {0} {1, 2} :=
    { domain := univ
      objective := fun x ↦ ⟪x, e2_0 - e2_1⟫_ℝ + 0
      eqConstraints := fun _ x ↦ (⟪x, e2_1⟫_ℝ + 0) + (1 / 2 : ℝ) * ⟪x, x⟫_ℝ
      ineqConstraints := fun j x ↦ if j = 1 then ⟪x, e2_0⟫_ℝ + 0 else ⟪x, e2_0⟫_ℝ + 1
      eq_ineq_disjoint := by decide }
  have hfeas0 : p.feasPoint 0 := by
    rw [p.feasPoint_iff]
    refine ⟨mem_univ 0, fun i _ ↦ ?_, fun j _ ↦ ?_⟩
    · simp [p]
    · dsimp only [p]
      split_ifs <;> simp
  have hglob : p.globalMinimum 0 := by
    rw [p.globalMinimum_iff]
    refine ⟨hfeas0, fun y hy ↦ ?_⟩
    rcases (p.feasPoint_iff y).mp (p.mem_feasSet_iff.mp hy) with ⟨_, hyEq, hyIneq⟩
    have hc0 : (⟪y, e2_1⟫_ℝ + 0) + (1 / 2 : ℝ) * ⟪y, y⟫_ℝ = 0 := hyEq 0 (by decide)
    have hc1 : 0 ≤ ⟪y, e2_0⟫_ℝ + 0 := by simpa [p] using hyIneq 1 (by decide)
    have hquad : 0 ≤ (1 / 2 : ℝ) * ⟪y, y⟫_ℝ := mul_nonneg (by norm_num) real_inner_self_nonneg
    change ⟪(0 : E2), e2_0 - e2_1⟫_ℝ + 0 ≤ ⟪y, e2_0 - e2_1⟫_ℝ + 0
    rw [inner_zero_left, inner_sub_right]
    linarith
  have hloc : p.localMinima 0 := hglob.localMinima
  have hobj_lin : isLinearFun p.objective := isLinearFun_iff.mpr ⟨e2_0 - e2_1, 0, rfl⟩
  have hdiff_obj : Differentiable ℝ p.objective := hobj_lin.differentiable
  have hconte : ∀ i ∈ ({0} : Finset ℕ), ContDiffAt ℝ (1 : ℕ) (p.eqConstraints i) 0 := fun _ _ ↦ by
    have hlin1 : isLinearFun (fun x : E2 ↦ ⟪x, e2_1⟫_ℝ + 0) := isLinearFun_iff.mpr ⟨e2_1, 0, rfl⟩
    exact (hlin1.contDiff.add contDiff_half_inner_self).contDiffAt
  have hconti : ∀ j ∈ ({1, 2} : Finset ℕ), ContDiffAt ℝ (1 : ℕ) (p.ineqConstraints j) 0 :=
    fun j _ ↦ by
      by_cases hj : j = 1
      · have hl : isLinearFun (p.ineqConstraints j) := by
          rw [isLinearFun_iff]; refine ⟨e2_0, 0, ?_⟩; ext x; simp [p, hj]
        exact hl.contDiff.contDiffAt
      · have hl : isLinearFun (p.ineqConstraints j) := by
          rw [isLinearFun_iff]; refine ⟨e2_0, 1, ?_⟩; ext x; simp [p, hj]
        exact hl.contDiff.contDiffAt
  have hact1 : 1 ∈ ({1, 2} : Finset ℕ) ∩ p.activeSet 0 :=
    p.mem_inter_activeSet_ineq_iff.mpr ⟨by decide, by simp [p]⟩
  have hinact2 : 2 ∈ ({1, 2} : Finset ℕ) \ p.activeSet 0 :=
    p.mem_sdiff_activeSet_iff.mpr ⟨by decide, by simp [p]⟩
  have hact_eq : p.activeSet 0 = {0, 1} := by
    ext k
    rw [p.mem_activeSet_iff]
    constructor
    · rintro (hk0 | ⟨hkσ, hk0⟩)
      · have hk : k = 0 := Finset.mem_singleton.mp hk0
        subst hk; decide
      · rcases (by simpa using hkσ : k = 1 ∨ k = 2) with rfl | rfl
        · decide
        · exfalso; norm_num [p] at hk0
    · intro hk
      rcases (by simpa using hk : k = 0 ∨ k = 1) with rfl | rfl
      · exact Or.inl (by decide)
      · exact Or.inr ⟨by decide, by simp [p]⟩
  have hgrad_c0 : gradient (p.eqConstraints 0) 0 = e2_1 := by
    have hg := hasGradientAt_add (hasGradientAt_inner_const e2_1 0 (0 : E2))
      (hasGradientAt_half_inner_self (0 : E2))
    simpa [p] using hg.gradient
  have hgrad_c1 : gradient (p.ineqConstraints 1) 0 = e2_0 := by
    change gradient (fun x : E2 ↦ if (1 : ℕ) = 1 then ⟪x, e2_0⟫_ℝ + 0 else ⟪x, e2_0⟫_ℝ + 1) 0 = e2_0
    simp only [↓reduceIte]
    exact gradient_inner_add_const e2_0 0 0
  have hlicq : p.licq 0 := by
    refine linearIndependent_active_two hact_eq fun i ↦ ?_
    have hi : i.1 = 0 ∨ i.1 = 1 := by
      have hmem : i.1 ∈ ({0, 1} : Finset ℕ) := (Finset.ext_iff.mp hact_eq i.1).mp i.2
      simpa using hmem
    rcases hi with hi0 | hi1
    · rw [hi0]; simp [hgrad_c0]
    · rw [hi1]; simp [hgrad_c1]
  have hnot_lin : ¬ p.linearCQ 0 := by
    intro hlin
    have hc0_lin : isLinearFun (p.eqConstraints 0) :=
      ((p.linearCQ_iff_active 0).mp hlin).1 0 (by decide)
    refine not_isLinearFun_of_midpoint_ne e2_0 ?_ hc0_lin
    dsimp only [p]
    rw [inner_neg_left, inner_neg_left, inner_neg_right, inner_zero_left, inner_e2_0_e2_1,
      inner_e2_0_self]
    norm_num
  have hexistsUnique :
      ∃! q : (({0} : Finset ℕ) → ℝ) × (({1, 2} : Finset ℕ) → ℝ), p.kktPoint 0 q.1 q.2 :=
    existsUnique_kktPoint_of_licq hloc (hdiff_obj 0) hconte hconti hlicq rfl
  let lam : ({0} : Finset ℕ) → ℝ := fun _ ↦ -1
  let mu : ({1, 2} : Finset ℕ) → ℝ := fun j ↦ if j.1 = 1 then 1 else 0
  have hkkt : p.kktPoint 0 lam mu := by
    rw [p.kktPoint_iff]
    refine ⟨?_, p.mem_feasSet_iff.mpr hfeas0, fun j ↦ ?_, fun j ↦ ?_⟩
    · rw [p.gradient_lagrangeFunction lam mu (hdiff_obj 0)
        (fun i hi ↦ (hconte i hi).differentiableAt one_ne_zero)
        (fun j hj ↦ (hconti j hj).differentiableAt one_ne_zero)]
      have hgrad_obj : gradient p.objective 0 = e2_0 - e2_1 :=
        gradient_inner_add_const (e2_0 - e2_1) 0 0
      have hsum_eq : (∑ i : ({0} : Finset ℕ), lam i • gradient (p.eqConstraints i.1) 0) =
          (-1 : ℝ) • e2_1 := by
        have huniv0 : (Finset.univ : Finset ({0} : Finset ℕ)) = {⟨0, by decide⟩} := by decide
        rw [huniv0, Finset.sum_singleton]
        simp [lam, hgrad_c0]
      have hsum_ineq : (∑ j : ({1, 2} : Finset ℕ), mu j • gradient (p.ineqConstraints j.1) 0) =
          e2_0 := by
        let j1 : ({1, 2} : Finset ℕ) := ⟨1, by decide⟩
        let j2 : ({1, 2} : Finset ℕ) := ⟨2, by decide⟩
        have huniv12 : (Finset.univ : Finset ({1, 2} : Finset ℕ)) = {j1, j2} := by decide
        rw [huniv12, Finset.sum_pair (by decide : j1 ≠ j2)]
        simp [mu, j1, j2, hgrad_c1]
      rw [hgrad_obj, hsum_eq, hsum_ineq]
      module
    · dsimp only [mu]
      split_ifs <;> norm_num
    · dsimp only [mu]
      split_ifs with hj
      · rw [hj]; simp [p]
      · simp
  exact ⟨p, 0, rfl, hglob, hloc, hdiff_obj, hconte, hconti, hact1, hinact2, hlicq, hnot_lin,
    hexistsUnique, ⟨lam, mu, hkkt, by simp [mu], by simp [mu]⟩⟩

/-- Intended-domain witness on `EuclideanSpace ℝ (Fin 2)` for KKT necessity under Linear CQ when
LICQ fails: a constrained problem with `τ = {0}` and `σ = {1, 2, 3}` attaining its global and local
minimum at `loc = 0`, with three active linear constraints (`0`, `1`, `2`) in dimension `2` forcing
`¬ p.licq loc`, a genuinely nonlinear $C^1$ inactive inequality constraint `3`, `p.linearCQ loc`,
and KKT multipliers at `loc`. -/
theorem exists_linearCQ_not_licq_kkt_witness_fin2 :
    ∃ (p : ConstrainedOptimizationProblem (EuclideanSpace ℝ (Fin 2)) {0} {1, 2, 3})
      (loc : EuclideanSpace ℝ (Fin 2)),
      p.domain = univ ∧
      p.globalMinimum loc ∧
      p.localMinima loc ∧
      Differentiable ℝ p.objective ∧
      (∀ i ∈ ({1, 2, 3} : Finset ℕ) \ p.activeSet loc,
        ContDiffAt ℝ (1 : ℕ) (p.ineqConstraints i) loc) ∧
      3 ∈ ({1, 2, 3} : Finset ℕ) \ p.activeSet loc ∧
      ¬ isLinearFun (p.ineqConstraints 3) ∧
      p.linearCQ loc ∧
      ¬ p.licq loc ∧
      (∃ lam mu, p.kktPoint loc lam mu) := by
  let p : ConstrainedOptimizationProblem E2 {0} {1, 2, 3} :=
    { domain := univ
      objective := fun x ↦ (1 / 2 : ℝ) * ⟪x, x⟫_ℝ + (⟪x, e2_0⟫_ℝ + 0)
      eqConstraints := fun _ x ↦ ⟪x, e2_1⟫_ℝ + 0
      ineqConstraints := fun j x ↦
        if j = 1 then ⟪x, e2_0⟫_ℝ + 0
        else if j = 2 then ⟪x, e2_0 + e2_1⟫_ℝ + 0
        else (1 : ℝ) + (1 / 2 : ℝ) * ⟪x, x⟫_ℝ
      eq_ineq_disjoint := by decide }
  have hfeas0 : p.feasPoint 0 := by
    rw [p.feasPoint_iff]
    refine ⟨mem_univ 0, fun _ _ ↦ by simp [p], fun j _ ↦ ?_⟩
    dsimp only [p]
    split_ifs <;> simp
  have hglob : p.globalMinimum 0 := by
    rw [p.globalMinimum_iff]
    refine ⟨hfeas0, fun y hy ↦ ?_⟩
    rcases (p.feasPoint_iff y).mp (p.mem_feasSet_iff.mp hy) with ⟨_, _, hyIneq⟩
    have hc1 : 0 ≤ ⟪y, e2_0⟫_ℝ + 0 := by simpa [p] using hyIneq 1 (by decide)
    have hquad : 0 ≤ (1 / 2 : ℝ) * ⟪y, y⟫_ℝ := mul_nonneg (by norm_num) real_inner_self_nonneg
    change (1 / 2 : ℝ) * ⟪(0 : E2), (0 : E2)⟫_ℝ + (⟪(0 : E2), e2_0⟫_ℝ + 0) ≤
      (1 / 2 : ℝ) * ⟪y, y⟫_ℝ + (⟪y, e2_0⟫_ℝ + 0)
    simp only [inner_zero_left]
    linarith
  have hloc : p.localMinima 0 := hglob.localMinima
  have hdiff_obj : Differentiable ℝ p.objective := by
    have hl : isLinearFun (fun x : E2 ↦ ⟪x, e2_0⟫_ℝ + 0) := isLinearFun_iff.mpr ⟨e2_0, 0, rfl⟩
    exact (contDiff_half_inner_self (n := (1 : ℕ)).differentiable one_ne_zero).add hl.differentiable
  have hinact3 : 3 ∈ ({1, 2, 3} : Finset ℕ) \ p.activeSet 0 :=
    p.mem_sdiff_activeSet_iff.mpr ⟨by decide, by simp [p]⟩
  have hsdiff_eq : ({1, 2, 3} : Finset ℕ) \ p.activeSet 0 = {3} := by
    ext k
    rw [p.mem_sdiff_activeSet_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hkσ, hkne⟩ ↦ ?_, fun hk3 ↦ ?_⟩
    · rcases (by simpa using hkσ : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
      · exfalso; exact hkne (by simp [p])
      · exfalso; exact hkne (by simp [p])
      · rfl
    · subst hk3
      exact ⟨by decide, by simp [p]⟩
  have hconti_inact : ∀ i ∈ ({1, 2, 3} : Finset ℕ) \ p.activeSet 0,
      ContDiffAt ℝ (1 : ℕ) (p.ineqConstraints i) 0 := by
    intro i hi
    rw [hsdiff_eq, Finset.mem_singleton] at hi
    subst hi
    have hfun : p.ineqConstraints 3 = fun x : E2 ↦ (1 : ℝ) + (1 / 2 : ℝ) * ⟪x, x⟫_ℝ := by
      ext x; simp [p]
    rw [hfun]
    exact (contDiff_const.add contDiff_half_inner_self).contDiffAt
  have hnot_lin3 : ¬ isLinearFun (p.ineqConstraints 3) := by
    refine not_isLinearFun_of_midpoint_ne e2_0 ?_
    dsimp only [p]
    simp only [↓reduceIte, Nat.reduceEqDiff, inner_neg_left, inner_neg_right, neg_neg,
      inner_zero_left, inner_e2_0_self]
    norm_num
  have hlinCQ : p.linearCQ 0 := by
    rw [p.linearCQ_iff_active]
    refine ⟨fun i _ ↦ isLinearFun_iff.mpr ⟨e2_1, 0, rfl⟩, fun j hjσ hj0 ↦ ?_⟩
    rcases (by simpa using hjσ : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl
    · exact isLinearFun_iff.mpr ⟨e2_0, 0, by ext x; simp [p]⟩
    · exact isLinearFun_iff.mpr ⟨e2_0 + e2_1, 0, by ext x; simp [p]⟩
    · exfalso; norm_num [p] at hj0
  have hnot_licq : ¬ p.licq 0 := by
    intro hlicq
    have hle : (p.activeSet 0).card ≤ 2 := licq_card_activeSet_le hlicq
    have hsub : ({0, 1, 2} : Finset ℕ) ⊆ p.activeSet 0 := by
      intro k hk
      rw [p.mem_activeSet_iff]
      rcases (by simpa using hk : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · exact Or.inl (by decide)
      · exact Or.inr ⟨by decide, by simp [p]⟩
      · exact Or.inr ⟨by decide, by simp [p]⟩
    have hcard : ({0, 1, 2} : Finset ℕ).card ≤ (p.activeSet 0).card := Finset.card_le_card hsub
    have hc3 : ({0, 1, 2} : Finset ℕ).card = 3 := by decide
    omega
  have hkkt : ∃ lam mu, p.kktPoint 0 lam mu :=
    exists_kktPoint_of_linearCQ hloc (hdiff_obj 0) hconti_inact hlinCQ rfl
  exact ⟨p, 0, rfl, hglob, hloc, hdiff_obj, hconti_inact, hinact3, hnot_lin3, hlinCQ, hnot_licq,
    hkkt⟩

/-- Intended-domain witness on `EuclideanSpace ℝ (Fin 2)` for convex KKT primal-dual optimality and
strong duality: an inequality-constrained convex program with `τ = ∅` and `σ = {0, 1, 2}`, strictly
convex quadratic objective, two active linear constraints and one genuinely nonlinear concave disk
constraint `1 - (1 / 2) * ⟪x, x⟫_ℝ ≥ 0`, satisfying `p.licq loc`, `p.globalMinimum loc`,
`p.kktPoint loc lam mu` with `0 < mu 0` and `0 < mu 1`, `p.dualProblem.globalMaximum (lam, mu)`, and
zero duality gap `p.dualProblem.supValue = p.infValue`. -/
theorem exists_convex_kkt_dual_optimal_witness_fin2 :
    ∃ (p : ConstrainedOptimizationProblem (EuclideanSpace ℝ (Fin 2)) ∅ {0, 1, 2})
      (loc : EuclideanSpace ℝ (Fin 2)),
      p.domain = univ ∧
      ConvexOn ℝ univ p.objective ∧
      (∀ j ∈ ({0, 1, 2} : Finset ℕ), ConcaveOn ℝ univ (p.ineqConstraints j)) ∧
      ¬ isLinearFun (p.ineqConstraints 2) ∧
      p.globalMinimum loc ∧
      p.licq loc ∧
      (∃ lam mu, p.kktPoint loc lam mu ∧
        0 < mu ⟨0, by decide⟩ ∧
        0 < mu ⟨1, by decide⟩ ∧
        p.dualProblem.globalMaximum (lam, mu) ∧
        p.dualProblem.supValue = p.infValue) := by
  let p : ConstrainedOptimizationProblem E2 ∅ {0, 1, 2} :=
    { domain := univ
      objective := fun x ↦ (1 / 2 : ℝ) * ⟪x, x⟫_ℝ + (⟪x, e2_0 + e2_1⟫_ℝ + 0)
      eqConstraints := fun _ _ ↦ 0
      ineqConstraints := fun j x ↦
        if j = 0 then ⟪x, e2_1⟫_ℝ + 0
        else if j = 1 then ⟪x, e2_0⟫_ℝ + 0
        else (1 : ℝ) - (1 / 2 : ℝ) * ⟪x, x⟫_ℝ
      eq_ineq_disjoint := by decide }
  have hconv_obj : ConvexOn ℝ univ p.objective :=
    convexOn_half_inner_self.add (convexOn_inner_zero (e2_0 + e2_1))
  have hconc_ineq : ∀ j ∈ ({0, 1, 2} : Finset ℕ), ConcaveOn ℝ univ (p.ineqConstraints j) := by
    intro j hj
    rcases (by simpa using hj : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · have hfun : p.ineqConstraints 0 = fun x : E2 ↦ ⟪x, e2_1⟫_ℝ + 0 := by ext x; simp [p]
      rw [hfun]
      exact concaveOn_inner_zero e2_1
    · have hfun : p.ineqConstraints 1 = fun x : E2 ↦ ⟪x, e2_0⟫_ℝ + 0 := by ext x; simp [p]
      rw [hfun]
      exact concaveOn_inner_zero e2_0
    · have hfun : p.ineqConstraints 2 = fun x : E2 ↦ (1 : ℝ) - (1 / 2 : ℝ) * ⟪x, x⟫_ℝ := by
        ext x; simp [p]
      rw [hfun]
      exact (concaveOn_const (1 : ℝ) convex_univ).sub convexOn_half_inner_self
  have hnot_lin2 : ¬ isLinearFun (p.ineqConstraints 2) := by
    refine not_isLinearFun_of_midpoint_ne e2_0 ?_
    dsimp only [p]
    simp only [↓reduceIte, Nat.reduceEqDiff, inner_neg_left, inner_neg_right, neg_neg,
      inner_zero_left, inner_e2_0_self]
    norm_num
  have hfeas0 : p.feasPoint 0 := by
    rw [p.feasPoint_iff]
    refine ⟨mem_univ 0, fun i hi ↦ absurd hi (Finset.notMem_empty i), fun j _ ↦ ?_⟩
    dsimp only [p]
    split_ifs <;> simp
  have hdiff_obj0 : DifferentiableAt ℝ p.objective 0 := by
    have hl : isLinearFun (fun x : E2 ↦ ⟪x, e2_0 + e2_1⟫_ℝ + 0) :=
      isLinearFun_iff.mpr ⟨e2_0 + e2_1, 0, rfl⟩
    exact (contDiff_half_inner_self (n := (1 : ℕ)).differentiable one_ne_zero 0).add
      (hl.differentiable 0)
  have hdiff_ineq0 : ∀ j ∈ ({0, 1, 2} : Finset ℕ), DifferentiableAt ℝ (p.ineqConstraints j) 0 := by
    intro j hj
    rcases (by simpa using hj : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · have hl : isLinearFun (p.ineqConstraints 0) :=
        isLinearFun_iff.mpr ⟨e2_1, 0, by ext x; simp [p]⟩
      exact hl.differentiable 0
    · have hl : isLinearFun (p.ineqConstraints 1) :=
        isLinearFun_iff.mpr ⟨e2_0, 0, by ext x; simp [p]⟩
      exact hl.differentiable 0
    · have hfun : p.ineqConstraints 2 = fun x : E2 ↦ (1 : ℝ) - (1 / 2 : ℝ) * ⟪x, x⟫_ℝ := by
        ext x; simp [p]
      rw [hfun]
      exact (contDiff_const.sub (contDiff_half_inner_self (n := (1 : ℕ)))).differentiable
        one_ne_zero 0
  have hgrad_c0 : gradient (p.ineqConstraints 0) 0 = e2_1 := by
    have hfun : p.ineqConstraints 0 = fun x : E2 ↦ ⟪x, e2_1⟫_ℝ + 0 := by ext x; simp [p]
    rw [hfun]
    exact gradient_inner_add_const e2_1 0 0
  have hgrad_c1 : gradient (p.ineqConstraints 1) 0 = e2_0 := by
    have hfun : p.ineqConstraints 1 = fun x : E2 ↦ ⟪x, e2_0⟫_ℝ + 0 := by ext x; simp [p]
    rw [hfun]
    exact gradient_inner_add_const e2_0 0 0
  have hact_eq : p.activeSet 0 = {0, 1} := by
    ext k
    rw [p.mem_activeSet_iff]
    constructor
    · rintro (hk0 | ⟨hkσ, hk0⟩)
      · exact absurd hk0 (Finset.notMem_empty k)
      · rcases (by simpa using hkσ : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
        · decide
        · decide
        · exfalso; norm_num [p] at hk0
    · intro hk
      rcases (by simpa using hk : k = 0 ∨ k = 1) with rfl | rfl
      · exact Or.inr ⟨by decide, by simp [p]⟩
      · exact Or.inr ⟨by decide, by simp [p]⟩
  have hlicq : p.licq 0 := by
    refine linearIndependent_active_two hact_eq fun i ↦ ?_
    have hi : i.1 = 0 ∨ i.1 = 1 := by
      have hmem : i.1 ∈ ({0, 1} : Finset ℕ) := (Finset.ext_iff.mp hact_eq i.1).mp i.2
      simpa using hmem
    rcases hi with hi0 | hi1
    · rw [hi0]; simp [hgrad_c0]
    · rw [hi1]; simp [hgrad_c1]
  let lam : (∅ : Finset ℕ) → ℝ := fun _ ↦ 0
  let mu : ({0, 1, 2} : Finset ℕ) → ℝ := fun j ↦ if j.1 = 2 then 0 else 1
  have hkkt : p.kktPoint 0 lam mu := by
    rw [p.kktPoint_iff]
    refine ⟨?_, p.mem_feasSet_iff.mpr hfeas0, fun j ↦ ?_, fun j ↦ ?_⟩
    · rw [p.gradient_lagrangeFunction lam mu hdiff_obj0
        (fun i hi ↦ absurd hi (Finset.notMem_empty i)) hdiff_ineq0]
      have hgrad_obj : gradient p.objective 0 = e2_0 + e2_1 := by
        have hg := hasGradientAt_add (hasGradientAt_half_inner_self (0 : E2))
          (hasGradientAt_inner_const (e2_0 + e2_1) 0 (0 : E2))
        simpa [p] using hg.gradient
      have hsum_eq : (∑ i : (∅ : Finset ℕ), lam i • gradient (p.eqConstraints i.1) 0) = 0 := by
        simp
      have hsum_ineq : (∑ j : ({0, 1, 2} : Finset ℕ), mu j • gradient (p.ineqConstraints j.1) 0) =
          e2_1 + e2_0 := by
        let j0 : ({0, 1, 2} : Finset ℕ) := ⟨0, by decide⟩
        let j1 : ({0, 1, 2} : Finset ℕ) := ⟨1, by decide⟩
        let j2 : ({0, 1, 2} : Finset ℕ) := ⟨2, by decide⟩
        have huniv : (Finset.univ : Finset ({0, 1, 2} : Finset ℕ)) = {j0, j1, j2} := by decide
        rw [huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide : j1 ≠ j2)]
        simp [mu, j0, j1, j2, hgrad_c0, hgrad_c1]
      rw [hgrad_obj, hsum_eq, hsum_ineq]
      module
    · dsimp only [mu]
      split_ifs <;> norm_num
    · have hj : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 := by
        have h := j.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        exact h
      rcases hj with hj0 | hj1 | hj2
      · simp [mu, p, hj0]
      · simp [mu, p, hj1]
      · simp [mu, hj2]
  have hglob : p.globalMinimum 0 :=
    p.globalMinimum_of_kkt_convex hconv_obj rfl hdiff_obj0 hconc_ineq hdiff_ineq0 hkkt
  have hdual_max : p.dualProblem.globalMaximum (lam, mu) :=
    p.kkt_multipliers_solution_dual_problem hconv_obj rfl hdiff_obj0 hconc_ineq hdiff_ineq0 hkkt
  have hstrong : p.dualProblem.supValue = p.infValue :=
    p.strong_duality_of_kkt_convex hconv_obj rfl hdiff_obj0 hconc_ineq hdiff_ineq0 hkkt
  exact ⟨p, 0, rfl, hconv_obj, hconc_ineq, hnot_lin2, hglob, hlicq,
    ⟨lam, mu, hkkt, by simp [mu], by simp [mu], hdual_max, hstrong⟩⟩

end Witnesses

end Papers.arxiv_2503_18821
