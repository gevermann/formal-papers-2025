module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Buehrle, Christoph Stiller,
   "Polynomial Optimization via Random Projection and Consensus", arXiv:2509.12859,
   https://arxiv.org/abs/2509.12859v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2509_12859.PolynomialOptimization
public import Papers.arxiv_2509_12859.ProjectedSDP

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Projected Gram-SOS Polynomial Optimization and Polynomial Optimal Control

This module formalizes under standard Lean axioms the projected Gram-matrix sum-of-squares
polynomial optimization synthesis, the polynomial optimal control Bellman subsolution semidefinite
program, continuous-time control trajectories and the Bellman lower bound, the dual
occupation-measure continuity-equation program, general weak duality, and non-degenerate exact
strong-duality and low-rank projection-threshold witnesses from Buehrle and Stiller
(`arXiv:2509.12859`):

1. **Projected Gram-SOS polynomial optimization synthesis**:
   projected lower-bound feasible set `projectedPopSOSFeasible` and extended-real optimal value
   `projectedPopSOSOptVal` over `projectedDualCone U`; outer-product lift characterization;
   inclusion into `popBoundedSOSFeasible`; pointwise lower bounds; weak duality against
   `popBoundedSOSOptVal`, `popSOSOptVal`, and `popMeasureOptVal`; subsample monotonicity; cone
   equality exactness; and the projection-rank threshold on `fourDoubleZerosPoly` where an
   orthonormal rank-$1$ subspace gives $-\infty$ (`⊥`) while an injective rank-$2$ subspace
   recovers the exact optimum $0$ (reducing cone dimension from $120$ to $3$).
2. **Polynomial optimal control Bellman subsolution SDP**:
   polynomial Lie derivative `polyLieDeriv` ($\nabla V^\top f$), endpoint objective `pocObj`
   ($V(x_0) - V(x_T)$), global SOS, bounded-degree SOS, projected Gram-SOS, and quadratic-module
   feasible sets and optimal values (`pocSOSOptVal`, `pocBoundedSOSOptVal`,
   `projectedPocSOSOptVal`, `pocQuadModOptVal`), the primal relaxation chain, and constant-shift
   invariance on box-bounded state domains (`pocQuadModOptVal_eq_unconstrainedV_of_box_bounds`).
3. **Continuous-time control trajectories and Bellman lower bound**:
   state-action evaluation `stateActionEval`, admissible trajectory predicate
   `IsControlTrajectory`, state continuity, polynomial chain rule along trajectories, Fundamental
   Theorem of Calculus identity $\int_0^T (\nabla V^\top f)(x(t), u(t))\,dt = V(x_T) - V(x_0)$,
   and Bellman trajectory cost lower bound `pocObj_le_trajectory_cost`.
4. **Dual occupation-measure program and weak POC–measure duality**:
   distributional continuity equation `IsContinuityMeasure` ($\nabla \cdot (f\mu) = \delta_{x_0} -
   \delta_{x_T}$), dual feasible set `pocMeasureFeasible` and optimal value `pocMeasureOptVal`,
   state-measure multiplier vanishing `eq_zero_of_poc_lagrangian_stationarity`, trajectory
   occupation measure `occupationMeasure`, dual feasibility and integral pairing, and weak duality
   between all four primal SOS relaxations and `pocMeasureOptVal`.
5. **Non-degenerate optimal control benchmark witness**:
   scalar control problem $\dot{x} = u$ on $[0, \log 2]$ with box constraints $x \in [0, 1]$,
   $u \in [1, 2]$, running cost $c(x, u) = (2 - x)^2 + u^2$, optimal trajectory
   $x(t) = 2 - 2 e^{-t}$, $u(t) = 2 e^{-t}$, and value function $V(x) = (2 - x)^2$, establishing
   zero-gap strong duality at value $3$ and a rank-$1$ projection threshold ($-\infty$ vs $3$).

## Main declarations

- `Papers.arxiv_2509_12859.projectedPopSOSFeasible`,
  `Papers.arxiv_2509_12859.projectedPopSOSOptVal`,
  `Papers.arxiv_2509_12859.mem_projectedPopSOSFeasible_iff_exists_lift`,
  `Papers.arxiv_2509_12859.projectedPopSOSOptVal_le_popBoundedSOSOptVal`,
  `Papers.arxiv_2509_12859.projectedPopSOSOptVal_le_popMeasureOptVal`,
  `Papers.arxiv_2509_12859.projectedPopSOSOptVal_comp_le`,
  `Papers.arxiv_2509_12859.projectedPopSOSOptVal_eq_popBoundedSOSOptVal_of_cone_eq`,
  `Papers.arxiv_2509_12859.fourDoubleZerosPoly_projectedPopSOS_threshold`.
- `Papers.arxiv_2509_12859.polyLieDeriv`, `Papers.arxiv_2509_12859.pocObj`,
  `Papers.arxiv_2509_12859.pocSOSFeasible`, `Papers.arxiv_2509_12859.pocSOSOptVal`,
  `Papers.arxiv_2509_12859.pocBoundedSOSFeasible`,
  `Papers.arxiv_2509_12859.pocBoundedSOSOptVal`,
  `Papers.arxiv_2509_12859.projectedPocSOSFeasible`,
  `Papers.arxiv_2509_12859.projectedPocSOSOptVal`,
  `Papers.arxiv_2509_12859.pocQuadModFeasible`, `Papers.arxiv_2509_12859.pocQuadModOptVal`,
  `Papers.arxiv_2509_12859.pocQuadModOptVal_eq_unconstrainedV_of_box_bounds`.
- `Papers.arxiv_2509_12859.stateActionEval`, `Papers.arxiv_2509_12859.IsControlTrajectory`,
  `Papers.arxiv_2509_12859.hasDerivWithinAt_eval_along_trajectory`,
  `Papers.arxiv_2509_12859.integral_polyLieDeriv_along_trajectory`,
  `Papers.arxiv_2509_12859.pocObj_le_trajectory_cost`.
- `Papers.arxiv_2509_12859.IsContinuityMeasure`, `Papers.arxiv_2509_12859.pocMeasureFeasible`,
  `Papers.arxiv_2509_12859.pocMeasureOptVal`,
  `Papers.arxiv_2509_12859.eq_zero_of_poc_lagrangian_stationarity`,
  `Papers.arxiv_2509_12859.occupationMeasure`,
  `Papers.arxiv_2509_12859.occupationMeasure_mem_pocMeasureFeasible`,
  `Papers.arxiv_2509_12859.measurePairing_occupationMeasure`,
  `Papers.arxiv_2509_12859.pocMeasureOptVal_le_trajectory_cost`,
  `Papers.arxiv_2509_12859.pocSOSOptVal_le_pocMeasureOptVal`,
  `Papers.arxiv_2509_12859.pocBoundedSOSOptVal_le_pocMeasureOptVal`,
  `Papers.arxiv_2509_12859.projectedPocSOSOptVal_le_pocMeasureOptVal`,
  `Papers.arxiv_2509_12859.pocQuadModOptVal_le_pocMeasureOptVal`.
- `Papers.arxiv_2509_12859.pocBenchmark_strongDuality_and_projection_threshold`.

## Source correspondence

Source paper: Etienne Buehrle and Christoph Stiller, *Polynomial Optimization via Random Projection
and Consensus*, `arXiv:2509.12859` (`main.tex`):
- Section 1.1, Section 3.1, and Section 4.1: `projectedPopSOSFeasible`, `projectedPopSOSOptVal`,
  `mem_projectedPopSOSFeasible_iff_exists_lift`,
  `projectedPopSOSFeasible_subset_popBoundedSOSFeasible`,
  `le_eval_of_mem_projectedPopSOSFeasible`, `projectedPopSOSOptVal_le_popBoundedSOSOptVal`,
  `projectedPopSOSOptVal_le_popSOSOptVal`, `projectedPopSOSOptVal_le_popMeasureOptVal`,
  `projectedDualCone_comp_le`, `projectedPopSOSFeasible_comp_subset`,
  `projectedPopSOSOptVal_comp_le`, `projectedPopSOSOptVal_eq_popBoundedSOSOptVal_of_cone_eq`,
  `projectedPopSOSOptVal_eq_popBoundedSOSOptVal_of_primalCone_eq`,
  `fourDoubleZerosPoly_projectedPopSOS_threshold`.
- Section 4.2: `polyLieDeriv`, `pocObj`, `pocSOSFeasible`,
  `pocSOSOptVal`, `pocBoundedSOSFeasible`, `pocBoundedSOSOptVal`, `projectedPocSOSFeasible`,
  `projectedPocSOSOptVal`, `pocQuadModFeasible`, `pocQuadModOptVal`,
  `projectedPocSOSOptVal_le_pocBoundedSOSOptVal`, `pocBoundedSOSOptVal_le_pocSOSOptVal`,
  `pocSOSOptVal_le_pocQuadModOptVal`, `pocQuadModOptVal_eq_unconstrainedV_of_box_bounds`,
  `stateActionEval`, `IsControlTrajectory`, `continuousOn_trajectory_state`,
  `hasDerivWithinAt_eval_along_trajectory`, `integral_polyLieDeriv_along_trajectory`,
  `pocObj_le_trajectory_cost`, `pocBenchmark_strongDuality_and_projection_threshold`.
- Appendix B: `IsContinuityMeasure`, `pocMeasureFeasible`,
  `pocMeasureOptVal`, `eq_zero_of_poc_lagrangian_stationarity`, `occupationMeasure`,
  `measurePairing_occupationMeasure`, `occupationMeasure_mem_pocMeasureFeasible`,
  `pocMeasureOptVal_le_trajectory_cost`, `pocSOSOptVal_le_pocMeasureOptVal`,
  `pocBoundedSOSOptVal_le_pocMeasureOptVal`, `projectedPocSOSOptVal_le_pocMeasureOptVal`,
  `pocQuadModOptVal_le_pocMeasureOptVal`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix ENNReal

namespace Papers.arxiv_2509_12859

/-! ### 1. Projected Gram-SOS polynomial optimization synthesis -/

section ProjectedPopSOS

private lemma sum_fin_one {M : Type*} [AddCommMonoid M] (g : Fin 1 → M) :
    (∑ i : Fin 1, g i) = g 0 :=
  Finset.sum_eq_single 0 (fun i _ hi ↦ False.elim (hi (Subsingleton.elim i 0)))
    (fun h ↦ False.elim (h (Finset.mem_univ 0)))

private lemma degree_single_le {ι : Type*} (i : ι) (k : ℕ) : (Finsupp.single i k).degree ≤ k := by
  classical
  change ∑ j ∈ (Finsupp.single i k).support, Finsupp.single i k j ≤ k
  calc ∑ j ∈ (Finsupp.single i k).support, Finsupp.single i k j
    _ ≤ ∑ j ∈ {i}, Finsupp.single i k j :=
        Finset.sum_le_sum_of_subset Finsupp.support_single_subset
    _ = k := by simp

/-- Subsample inclusion for `projectedDualCone`: pulling back `U` along `g : ι₁ → ι₂` yields
`projectedDualCone (U ∘ g) ≤ projectedDualCone U`. -/
theorem projectedDualCone_comp_le {ι₁ ι₂ n r : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype n] [Fintype r] (U : ι₂ → Matrix n r ℝ) (g : ι₁ → ι₂) :
    projectedDualCone (U ∘ g) ≤ projectedDualCone U := by
  classical
  intro Q hQ; rw [mem_projectedDualCone_iff] at hQ ⊢
  obtain ⟨S, hS_psd, rfl⟩ := hQ
  let S' : ι₂ → Matrix.SymmFrobenius r :=
    fun i ↦ ∑ j ∈ Finset.univ.filter (fun j : ι₁ ↦ g j = i), S j
  refine ⟨S', fun i ↦ ?_, ?_⟩
  · rw [← ProperCone.mem_psdCone_iff]
    exact Submodule.sum_mem (ProperCone.psdCone r).toSubmodule
      fun j _ ↦ ProperCone.mem_psdCone_iff.mpr (hS_psd j)
  · calc ∑ i : ι₂, subspaceLift (U i) (S' i)
      _ = ∑ i : ι₂, ∑ j ∈ Finset.univ.filter (fun j : ι₁ ↦ g j = i), subspaceLift (U i) (S j) :=
          Finset.sum_congr rfl fun i _ ↦ by simp only [S', map_sum]
      _ = ∑ i : ι₂, ∑ j ∈ Finset.univ.filter (fun j : ι₁ ↦ g j = i),
            subspaceLift (U (g j)) (S j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ by
            rw [(Finset.mem_filter.mp hj).2]
      _ = ∑ j : ι₁, subspaceLift ((U ∘ g) j) (S j) := by
          simpa only [Function.comp_apply] using
            (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)
              (fun j : ι₁ ↦ subspaceLift (U (g j)) (S j)))

/-- Feasible set of real lower bounds `lam : ℝ` for the projected Gram-SOS polynomial optimization
problem associated with `U : ι → Matrix (BoundedDegreeIndex σ d) r ℝ`. -/
def projectedPopSOSFeasible {ι σ r : Type*} [Fintype ι] [Fintype σ] [Fintype r] {d : ℕ}
    (U : ι → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ d) r ℝ)
    (p : MvPolynomial σ ℝ) : Set ℝ :=
  {lam : ℝ | ∃ Q ∈ projectedDualCone U,
    Optimization.SumOfSquares.gramPoly Q.toMatrix + MvPolynomial.C lam = p}

/-- Definitional formula for `projectedPopSOSFeasible`. -/
theorem projectedPopSOSFeasible_def {ι σ r : Type*} [Fintype ι] [Fintype σ] [Fintype r] {d : ℕ}
    (U : ι → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ d) r ℝ)
    (p : MvPolynomial σ ℝ) :
    projectedPopSOSFeasible U p = {lam : ℝ | ∃ Q ∈ projectedDualCone U,
      Optimization.SumOfSquares.gramPoly Q.toMatrix + MvPolynomial.C lam = p} := rfl

/-- Membership characterization for `projectedPopSOSFeasible`. -/
@[simp, grind =] theorem mem_projectedPopSOSFeasible_iff {ι σ r : Type*}
    [Fintype ι] [Fintype σ] [Fintype r] {d : ℕ}
    {U : ι → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ d) r ℝ}
    {p : MvPolynomial σ ℝ} {lam : ℝ} :
    lam ∈ projectedPopSOSFeasible U p ↔ ∃ Q ∈ projectedDualCone U,
      Optimization.SumOfSquares.gramPoly Q.toMatrix + MvPolynomial.C lam = p := Iff.rfl

/-- Explicit outer-product lift characterization of `projectedPopSOSFeasible`. -/
theorem mem_projectedPopSOSFeasible_iff_exists_lift {ι σ r : Type*}
    [Fintype ι] [Fintype σ] [Fintype r] {d : ℕ}
    {U : ι → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ d) r ℝ}
    {p : MvPolynomial σ ℝ} {lam : ℝ} :
    lam ∈ projectedPopSOSFeasible U p ↔
      ∃ S : ι → Matrix.SymmFrobenius r, (∀ i, S i ∈ ProperCone.psdCone r) ∧
        Optimization.SumOfSquares.gramPoly (∑ i, subspaceLift (U i) (S i)).toMatrix +
          MvPolynomial.C lam = p := by
  rw [mem_projectedPopSOSFeasible_iff]
  refine ⟨fun ⟨Q, hQ, hp⟩ ↦ ?_, fun ⟨S, hS, hp⟩ ↦ ⟨∑ i, subspaceLift (U i) (S i), ?_, hp⟩⟩
  · rw [mem_projectedDualCone_iff] at hQ; obtain ⟨S, hS, rfl⟩ := hQ
    exact ⟨S, fun i ↦ ProperCone.mem_psdCone_iff.mpr (hS i), hp⟩
  · rw [mem_projectedDualCone_iff]
    exact ⟨S, fun i ↦ ProperCone.mem_psdCone_iff.mp (hS i), rfl⟩

/-- Extended-real optimal value of the projected Gram-SOS polynomial optimization problem. -/
noncomputable def projectedPopSOSOptVal {ι σ r : Type*} [Fintype ι] [Fintype σ] [Fintype r]
    {d : ℕ} (U : ι → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ d) r ℝ)
    (p : MvPolynomial σ ℝ) : EReal :=
  sSup ((fun lam : ℝ ↦ (lam : EReal)) '' projectedPopSOSFeasible U p)

/-- Definitional `sSup` formula for `projectedPopSOSOptVal`. -/
theorem projectedPopSOSOptVal_def {ι σ r : Type*} [Fintype ι] [Fintype σ] [Fintype r] {d : ℕ}
    (U : ι → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ d) r ℝ)
    (p : MvPolynomial σ ℝ) :
    projectedPopSOSOptVal U p =
      sSup ((fun lam : ℝ ↦ (lam : EReal)) '' projectedPopSOSFeasible U p) := rfl

/-- `projectedPopSOSOptVal U p` equals `⊥` if and only if `projectedPopSOSFeasible U p = ∅`. -/
theorem projectedPopSOSOptVal_eq_bot_iff {ι σ r : Type*} [Fintype ι] [Fintype σ] [Fintype r]
    {d : ℕ} {U : ι → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ d) r ℝ}
    {p : MvPolynomial σ ℝ} :
    projectedPopSOSOptVal U p = ⊥ ↔ projectedPopSOSFeasible U p = ∅ := by
  rw [projectedPopSOSOptVal_def, sSup_eq_bot]
  exact ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun lam hlam ↦
    EReal.coe_ne_bot lam (h (lam : EReal) ⟨lam, hlam, rfl⟩), fun hempty ↦ by simp [hempty]⟩

/-- Every projected Gram-SOS feasible lower bound belongs to `popBoundedSOSFeasible d p`. -/
theorem projectedPopSOSFeasible_subset_popBoundedSOSFeasible {ι σ r : Type*}
    [Fintype ι] [Fintype σ] [Fintype r] {d : ℕ}
    (U : ι → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ d) r ℝ)
    (p : MvPolynomial σ ℝ) :
    projectedPopSOSFeasible U p ⊆ popBoundedSOSFeasible d p :=
  fun _ ⟨Q, hQ, hp⟩ ↦ mem_popBoundedSOSFeasible_iff_exists_gramPoly.mpr
    ⟨Q, projectedDualCone_le_psdCone U hQ, hp⟩

/-- Every `lam ∈ projectedPopSOSFeasible U p` bounds `eval x p` from below at every `x : σ → ℝ`. -/
theorem le_eval_of_mem_projectedPopSOSFeasible {ι σ r : Type*}
    [Fintype ι] [Fintype σ] [Fintype r] {d : ℕ}
    {U : ι → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ d) r ℝ}
    {p : MvPolynomial σ ℝ} {lam : ℝ} (hlam : lam ∈ projectedPopSOSFeasible U p) (x : σ → ℝ) :
    lam ≤ MvPolynomial.eval x p :=
  le_eval_of_mem_popBoundedSOSFeasible
    (projectedPopSOSFeasible_subset_popBoundedSOSFeasible U p hlam) x

/-- Inner-approximation bound `projectedPopSOSOptVal U p ≤ popBoundedSOSOptVal d p`. -/
theorem projectedPopSOSOptVal_le_popBoundedSOSOptVal {ι σ r : Type*}
    [Fintype ι] [Fintype σ] [Fintype r] {d : ℕ}
    (U : ι → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ d) r ℝ)
    (p : MvPolynomial σ ℝ) :
    projectedPopSOSOptVal U p ≤ popBoundedSOSOptVal d p := by
  rw [projectedPopSOSOptVal_def, popBoundedSOSOptVal_def]
  exact sSup_le_sSup (Set.image_mono (projectedPopSOSFeasible_subset_popBoundedSOSFeasible U p))

/-- The projected Gram-SOS optimal value never exceeds `popSOSOptVal p`. -/
theorem projectedPopSOSOptVal_le_popSOSOptVal {ι σ r : Type*}
    [Fintype ι] [Fintype σ] [Fintype r] {d : ℕ}
    (U : ι → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ d) r ℝ)
    (p : MvPolynomial σ ℝ) :
    projectedPopSOSOptVal U p ≤ popSOSOptVal p :=
  (projectedPopSOSOptVal_le_popBoundedSOSOptVal U p).trans (popBoundedSOSOptVal_le_popSOSOptVal d p)

/-- Weak duality between projected Gram-SOS optimization and the dual Borel measure program. -/
theorem projectedPopSOSOptVal_le_popMeasureOptVal {ι σ r : Type*}
    [Fintype ι] [Fintype σ] [Fintype r] {d : ℕ}
    (U : ι → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ d) r ℝ)
    (X : Set (σ → ℝ)) (p : MvPolynomial σ ℝ) :
    projectedPopSOSOptVal U p ≤ popMeasureOptVal X p :=
  (projectedPopSOSOptVal_le_popBoundedSOSOptVal U p).trans
    (popBoundedSOSOptVal_le_popMeasureOptVal d X p)

/-- Monotonicity of `projectedPopSOSFeasible` when augmenting subspaces along `g : ι₁ → ι₂`. -/
theorem projectedPopSOSFeasible_comp_subset {ι₁ ι₂ σ r : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype σ] [Fintype r] {d : ℕ}
    (U : ι₂ → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ d) r ℝ)
    (g : ι₁ → ι₂) (p : MvPolynomial σ ℝ) :
    projectedPopSOSFeasible (U ∘ g) p ⊆ projectedPopSOSFeasible U p :=
  fun _ ⟨Q, hQ, hp⟩ ↦ ⟨Q, projectedDualCone_comp_le U g hQ, hp⟩

/-- Monotonicity of `projectedPopSOSOptVal` when augmenting subspaces along `g : ι₁ → ι₂`. -/
theorem projectedPopSOSOptVal_comp_le {ι₁ ι₂ σ r : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype σ] [Fintype r] {d : ℕ}
    (U : ι₂ → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ d) r ℝ)
    (g : ι₁ → ι₂) (p : MvPolynomial σ ℝ) :
    projectedPopSOSOptVal (U ∘ g) p ≤ projectedPopSOSOptVal U p := by
  rw [projectedPopSOSOptVal_def, projectedPopSOSOptVal_def]
  exact sSup_le_sSup (Set.image_mono (projectedPopSOSFeasible_comp_subset U g p))

/-- Exactness of projected Gram-SOS optimization whenever `projectedDualCone U` equals
`ProperCone.psdCone (BoundedDegreeIndex σ d)`. -/
theorem projectedPopSOSOptVal_eq_popBoundedSOSOptVal_of_cone_eq {ι σ r : Type*}
    [Fintype ι] [Fintype σ] [Fintype r] {d : ℕ}
    {U : ι → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ d) r ℝ}
    (hcone : projectedDualCone U =
      ProperCone.psdCone (Optimization.SumOfSquares.BoundedDegreeIndex σ d))
    (p : MvPolynomial σ ℝ) :
    projectedPopSOSOptVal U p = popBoundedSOSOptVal d p := by
  rw [projectedPopSOSOptVal_def, popBoundedSOSOptVal_def]; congr 2; ext lam
  rw [mem_projectedPopSOSFeasible_iff, hcone, mem_popBoundedSOSFeasible_iff_exists_gramPoly]

/-- Exactness of projected Gram-SOS optimization whenever `projectedPrimalCone U` equals
`ProperCone.psdCone (BoundedDegreeIndex σ d)`. -/
theorem projectedPopSOSOptVal_eq_popBoundedSOSOptVal_of_primalCone_eq {ι σ r : Type*}
    [Fintype ι] [Fintype σ] [Fintype r] {d : ℕ}
    {U : ι → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ d) r ℝ}
    (hprimal : projectedPrimalCone U =
      ProperCone.psdCone (Optimization.SumOfSquares.BoundedDegreeIndex σ d))
    (p : MvPolynomial σ ℝ) :
    projectedPopSOSOptVal U p = popBoundedSOSOptVal d p := by
  refine projectedPopSOSOptVal_eq_popBoundedSOSOptVal_of_cone_eq ?_ p
  have hdual := congrArg
    (fun K : ProperCone ℝ
        (Matrix.SymmFrobenius (Optimization.SumOfSquares.BoundedDegreeIndex σ d)) ↦
      ProperCone.innerDual
        (K : Set (Matrix.SymmFrobenius (Optimization.SumOfSquares.BoundedDegreeIndex σ d))))
    hprimal
  simpa only [innerDual_projectedPrimalCone, ProperCone.innerDual_psdCone] using hdual

private lemma eq_sum_boundedDegreeIndex_of_totalDegree_le {σ : Type*} [Fintype σ] {d : ℕ}
    {h : MvPolynomial σ ℝ} (hh : h.totalDegree ≤ d) :
    (∑ α : Optimization.SumOfSquares.BoundedDegreeIndex σ d,
      MvPolynomial.C (h.coeff α.1) * MvPolynomial.monomial α.1 1) = h := by
  classical
  have hsub : h.support ⊆
      (Finset.univ : Finset (Optimization.SumOfSquares.BoundedDegreeIndex σ d)).map
        ⟨Subtype.val, Subtype.val_injective⟩ := fun s hs ↦
    Finset.mem_map.mpr ⟨⟨s, (MvPolynomial.le_totalDegree hs).trans hh⟩, Finset.mem_univ _, rfl⟩
  calc (∑ α : Optimization.SumOfSquares.BoundedDegreeIndex σ d,
          MvPolynomial.C (h.coeff α.1) * MvPolynomial.monomial α.1 1)
      _ = ∑ α : Optimization.SumOfSquares.BoundedDegreeIndex σ d,
            MvPolynomial.monomial α.1 (h.coeff α.1) :=
          Finset.sum_congr rfl fun α _ ↦ by rw [MvPolynomial.C_mul_monomial, mul_one]
      _ = ∑ s ∈ (Finset.univ : Finset (Optimization.SumOfSquares.BoundedDegreeIndex σ d)).map
            ⟨Subtype.val, Subtype.val_injective⟩, MvPolynomial.monomial s (h.coeff s) := by
          rw [Finset.sum_map]; rfl
      _ = ∑ s ∈ h.support, MvPolynomial.monomial s (h.coeff s) :=
          (Finset.sum_subset hsub fun s _ hs ↦ by
            rw [MvPolynomial.notMem_support_iff.mp hs, MvPolynomial.monomial_zero]).symm
      _ = h := h.as_sum.symm

private lemma totalDegree_sub_le_max {σ : Type*} (p q : MvPolynomial σ ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  have hneg : (-q).totalDegree ≤ q.totalDegree := by
    rw [show -q = MvPolynomial.C (-1 : ℝ) * q by simp]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add])
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add p (-q)).trans (max_le_max_left p.totalDegree hneg)

private lemma eval_gramPoly_eq_zero_of_transpose_mulVec_eq_zero {σ r : Type*}
    [Fintype σ] [Fintype r] {d : ℕ}
    (M : Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ d) r ℝ)
    (S : Matrix.SymmFrobenius r) {x : σ → ℝ}
    (hv : Mᵀ *ᵥ Optimization.SumOfSquares.monomialVec d x = 0) :
    MvPolynomial.eval x (Optimization.SumOfSquares.gramPoly (subspaceLift M S).toMatrix) = 0 := by
  rw [Optimization.SumOfSquares.eval_gramPoly, dotProduct_subspaceLift_mulVec, hv,
    Matrix.mulVec_zero, dotProduct_zero]

/-- **Sharp Rank-1 vs Rank-2 Projection Threshold on `fourDoubleZerosPoly`**:
on the bivariate degree-$8$ benchmark `fourDoubleZerosPoly` (where the full half-degree-$4$ Gram
matrix space has dimension $15 \cdot 16 / 2 = 120$), there exist an orthonormal rank-$1$ subspace
`U₁ : Fin 1 → Matrix (BoundedDegreeIndex (Fin 2) 4) (Fin 1) ℝ` and an injective rank-$2$ subspace
`U₂ : Fin 1 → Matrix (BoundedDegreeIndex (Fin 2) 4) (Fin 2) ℝ` such that:
1. `(U₁ 0)ᵀ * U₁ 0 = 1`, `projectedPopSOSFeasible U₁ fourDoubleZerosPoly = ∅`, and
   `projectedPopSOSOptVal U₁ fourDoubleZerosPoly = ⊥` ($-\infty$);
2. `(U₂ 0).mulVec` is injective, `Module.finrank ℝ (Matrix.SymmFrobenius (Fin 2)) = 3`,
   `Module.finrank ℝ (Matrix.SymmFrobenius (BoundedDegreeIndex (Fin 2) 4)) = 120`, and
   `projectedPopSOSOptVal U₂ fourDoubleZerosPoly = 0`, matching both
   `popBoundedSOSOptVal 4 fourDoubleZerosPoly = 0` and
   `popMeasureOptVal Set.univ fourDoubleZerosPoly = 0`. -/
theorem fourDoubleZerosPoly_projectedPopSOS_threshold :
    ∃ (U₁ : Fin 1 → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex (Fin 2) 4) (Fin 1) ℝ)
      (U₂ : Fin 1 → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex (Fin 2) 4) (Fin 2) ℝ),
      (U₁ 0)ᵀ * U₁ 0 = 1 ∧
        projectedPopSOSFeasible U₁ fourDoubleZerosPoly = ∅ ∧
        projectedPopSOSOptVal U₁ fourDoubleZerosPoly = ⊥ ∧
        Function.Injective (U₂ 0).mulVec ∧
        Module.finrank ℝ
          (Matrix.SymmFrobenius (Optimization.SumOfSquares.BoundedDegreeIndex (Fin 2) 4)) = 120 ∧
        Module.finrank ℝ (Matrix.SymmFrobenius (Fin 2)) = 3 ∧
        projectedPopSOSOptVal U₂ fourDoubleZerosPoly = 0 ∧
        popBoundedSOSOptVal 4 fourDoubleZerosPoly = 0 ∧
        popMeasureOptVal Set.univ fourDoubleZerosPoly = 0 := by
  classical
  let α₀ : Optimization.SumOfSquares.BoundedDegreeIndex (Fin 2) 4 :=
    ⟨Finsupp.single (0 : Fin 2) 4, degree_single_le 0 4⟩
  let U₁ : Fin 1 → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex (Fin 2) 4) (Fin 1) ℝ :=
    fun _ ↦ Matrix.of fun α _ ↦ if α = α₀ then 1 else 0
  have hU₁_orth : (U₁ 0)ᵀ * U₁ 0 = 1 := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.mul_apply, Matrix.one_apply_eq,
      Finset.sum_eq_single α₀]
    · simp [U₁]
    · intro α _ hα; simp [U₁, hα]
    · intro hα₀; exact False.elim (hα₀ (Finset.mem_univ α₀))
  have hU₁_empty : projectedPopSOSFeasible U₁ fourDoubleZerosPoly = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun lam hlam ↦ ?_
    obtain ⟨S, _, hp⟩ := mem_projectedPopSOSFeasible_iff_exists_lift.mp hlam
    rw [sum_fin_one] at hp
    have hzero_y : ∀ y : ℝ, MvPolynomial.eval ![0, y]
        (Optimization.SumOfSquares.gramPoly (subspaceLift (U₁ 0) (S 0)).toMatrix) = 0 := fun y ↦ by
      refine eval_gramPoly_eq_zero_of_transpose_mulVec_eq_zero (U₁ 0) (S 0) ?_
      ext k; rw [Subsingleton.elim k 0, Matrix.mulVec, dotProduct, Finset.sum_eq_single α₀]
      · simp [U₁, α₀, Optimization.SumOfSquares.monomialVec_apply, Fin.prod_univ_two]
      · intro α _ hα; simp [U₁, hα]
      · intro hα₀; exact False.elim (hα₀ (Finset.mem_univ α₀))
    have hev0 := congrArg (MvPolynomial.eval (![0, 0] : Fin 2 → ℝ)) hp
    have hev1 := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → ℝ)) hp
    rw [map_add, hzero_y 0, MvPolynomial.eval_C, zero_add, eval_fourDoubleZerosPoly] at hev0
    rw [map_add, hzero_y 1, MvPolynomial.eval_C, zero_add, eval_fourDoubleZerosPoly] at hev1
    norm_num at hev0 hev1; linarith
  have hU₁_bot : projectedPopSOSOptVal U₁ fourDoubleZerosPoly = ⊥ :=
    projectedPopSOSOptVal_eq_bot_iff.mpr hU₁_empty
  let H₁ : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.X 0 ^ 4 + MvPolynomial.C 2 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.X 1 ^ 4 - MvPolynomial.C 4
  let H₂ : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C 4 * MvPolynomial.X 1 ^ 2 - MvPolynomial.C 4 * MvPolynomial.X 0 ^ 2
  have hpow4 : ∀ i : Fin 2, (MvPolynomial.X i ^ 4 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 4 :=
    fun i ↦ (MvPolynomial.totalDegree_pow _ 4).trans (by simp)
  have hH₁_deg : H₁.totalDegree ≤ 4 := by
    refine (totalDegree_sub_le_max _ _).trans (max_le ?_ (by simp))
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (hpow4 1))
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (hpow4 0) ?_)
    have hleft : (MvPolynomial.C (2 : ℝ) * MvPolynomial.X (0 : Fin 2) ^ 2).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    have hright : (MvPolynomial.X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_pow _ 2).trans (by simp)
    exact (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add hleft hright).trans (by decide))
  have hH₂_deg : H₂.totalDegree ≤ 4 :=
    (totalDegree_sub_le_max _ _).trans (max_le ((MvPolynomial.totalDegree_mul _ _).trans (by simp))
      ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
  have hH_sq : H₁ ^ 2 + H₂ ^ 2 = fourDoubleZerosPoly := by
    dsimp [H₁, H₂]; rw [fourDoubleZerosPoly_def]; simp only [map_ofNat]; ring
  let c₁ : Optimization.SumOfSquares.BoundedDegreeIndex (Fin 2) 4 → ℝ := fun α ↦ H₁.coeff α.1
  let c₂ : Optimization.SumOfSquares.BoundedDegreeIndex (Fin 2) 4 → ℝ := fun α ↦ H₂.coeff α.1
  let U₂ : Fin 1 → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex (Fin 2) 4) (Fin 2) ℝ :=
    fun _ ↦ Matrix.of fun α k ↦ if k = 0 then c₁ α else c₂ α
  have hU₂_inj : Function.Injective (U₂ 0).mulVec := by
    intro v w hvw
    have hdiff : (U₂ 0) *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
    let d := v - w
    have hlin : MvPolynomial.C (d 0) * H₁ + MvPolynomial.C (d 1) * H₂ = 0 := by
      rw [← eq_sum_boundedDegreeIndex_of_totalDegree_le hH₁_deg,
        ← eq_sum_boundedDegreeIndex_of_totalDegree_le hH₂_deg,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      have hα := congrFun hdiff α
      simp only [U₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
        ↓reduceIte, one_ne_zero, Pi.zero_apply] at hα
      rw [← mul_assoc, ← mul_assoc, ← MvPolynomial.C_mul, ← MvPolynomial.C_mul, ← add_mul,
        ← MvPolynomial.C_add, mul_comm (d 0) (c₁ α), mul_comm (d 1) (c₂ α), hα, map_zero, zero_mul]
    have he0 := congrArg (MvPolynomial.eval (![0, 0] : Fin 2 → ℝ)) hlin
    have he1 := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → ℝ)) hlin
    simp [H₁, H₂] at he0 he1
    ext k; fin_cases k
    · exact sub_eq_zero.mp (by linarith : d 0 = 0)
    · exact sub_eq_zero.mp (by linarith : d 1 = 0)
  have hdim_full : Module.finrank ℝ
      (Matrix.SymmFrobenius (Optimization.SumOfSquares.BoundedDegreeIndex (Fin 2) 4)) = 120 := by
    rw [finrank_symmFrobenius, Optimization.SumOfSquares.card_boundedDegreeIndex]; decide
  have hdim_r2 : Module.finrank ℝ (Matrix.SymmFrobenius (Fin 2)) = 3 := finrank_symmFrobenius_fin 2
  have h0_mem : (0 : ℝ) ∈ projectedPopSOSFeasible U₂ fourDoubleZerosPoly := by
    rw [mem_projectedPopSOSFeasible_iff_exists_lift]
    let S₀ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one
    refine ⟨fun _ ↦ S₀, fun _ ↦ ProperCone.mem_psdCone_iff.mpr Matrix.PosDef.one.posSemidef, ?_⟩
    rw [sum_fin_one, map_zero, add_zero]
    have hmat : (subspaceLift (U₂ 0) S₀).toMatrix =
        Matrix.vecMulVec c₁ c₁ + Matrix.vecMulVec c₂ c₂ := by
      ext α β
      simp [S₀, U₂, Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMulVec_apply]
    rw [hmat, Optimization.SumOfSquares.gramPoly_add,
      Optimization.SumOfSquares.gramPoly_vecMulVec, Optimization.SumOfSquares.gramPoly_vecMulVec,
      eq_sum_boundedDegreeIndex_of_totalDegree_le hH₁_deg,
      eq_sum_boundedDegreeIndex_of_totalDegree_le hH₂_deg, hH_sq]
  have hU₂_opt : projectedPopSOSOptVal U₂ fourDoubleZerosPoly = 0 :=
    le_antisymm ((projectedPopSOSOptVal_le_popBoundedSOSOptVal U₂ fourDoubleZerosPoly).trans_eq
      popBoundedSOSOptVal_fourDoubleZerosPoly)
      (by rw [projectedPopSOSOptVal_def]; exact le_sSup ⟨0, h0_mem, rfl⟩)
  exact ⟨U₁, U₂, hU₁_orth, hU₁_empty, hU₁_bot, hU₂_inj, hdim_full, hdim_r2, hU₂_opt,
    popBoundedSOSOptVal_fourDoubleZerosPoly, popMeasureOptVal_fourDoubleZerosPoly⟩

end ProjectedPopSOS

/-! ### 2. Polynomial optimal control Bellman subsolution SDP -/

section PolynomialOptimalControlSDP

/-- Polynomial Lie derivative $\nabla V(x)^\top f(x, u) = \sum_{j \in \sigma} (\partial_j V)(x)\,
f_j(x, u)$ in `MvPolynomial (σ ⊕ υ) ℝ` of `V : MvPolynomial σ ℝ` along `f`. -/
noncomputable def polyLieDeriv {σ υ : Type*} [Fintype σ] (V : MvPolynomial σ ℝ)
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) : MvPolynomial (σ ⊕ υ) ℝ :=
  ∑ j : σ, MvPolynomial.rename Sum.inl (MvPolynomial.pderiv j V) * f j

/-- Definitional sum formula for `polyLieDeriv`. -/
theorem polyLieDeriv_def {σ υ : Type*} [Fintype σ] (V : MvPolynomial σ ℝ)
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) :
    polyLieDeriv V f = ∑ j : σ, MvPolynomial.rename Sum.inl (MvPolynomial.pderiv j V) * f j := rfl

/-- The polynomial Lie derivative of any constant polynomial `C a` vanishes. -/
@[simp] theorem polyLieDeriv_C {σ υ : Type*} [Fintype σ] (a : ℝ)
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) : polyLieDeriv (MvPolynomial.C a) f = 0 := by
  simp [polyLieDeriv_def]

/-- The polynomial Lie derivative of `0` vanishes. -/
@[simp] theorem polyLieDeriv_zero {σ υ : Type*} [Fintype σ]
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) : polyLieDeriv (0 : MvPolynomial σ ℝ) f = 0 := by
  simpa only [map_zero] using polyLieDeriv_C 0 f

/-- Additivity of `polyLieDeriv` in the value polynomial `V`. -/
theorem polyLieDeriv_add {σ υ : Type*} [Fintype σ] (V₁ V₂ : MvPolynomial σ ℝ)
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) :
    polyLieDeriv (V₁ + V₂) f = polyLieDeriv V₁ f + polyLieDeriv V₂ f := by
  simp only [polyLieDeriv_def, map_add, add_mul, Finset.sum_add_distrib]

/-- Adding a constant `C a` to `V` leaves `polyLieDeriv V f` unchanged. -/
theorem polyLieDeriv_add_C {σ υ : Type*} [Fintype σ] (V : MvPolynomial σ ℝ) (a : ℝ)
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) :
    polyLieDeriv (V + MvPolynomial.C a) f = polyLieDeriv V f := by
  rw [polyLieDeriv_add, polyLieDeriv_C, add_zero]

/-- Pointwise evaluation of `polyLieDeriv V f` at `(x, u)` equals
$\sum_{j \in \sigma} (\partial_j V)(x)\, f_j(x, u)$. -/
theorem eval_polyLieDeriv {σ υ : Type*} [Fintype σ] (V : MvPolynomial σ ℝ)
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (x : σ → ℝ) (u : υ → ℝ) :
    MvPolynomial.eval (Sum.elim x u) (polyLieDeriv V f) =
      ∑ j : σ, MvPolynomial.eval x (MvPolynomial.pderiv j V) *
        MvPolynomial.eval (Sum.elim x u) (f j) := by
  rw [polyLieDeriv_def, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, MvPolynomial.eval_rename]; rfl

/-- Endpoint objective $V(x_0) - V(x_T)$ of the Bellman subsolution optimal control program. -/
noncomputable def pocObj {σ : Type*} (x₀ xT : σ → ℝ) (V : MvPolynomial σ ℝ) : ℝ :=
  MvPolynomial.eval x₀ V - MvPolynomial.eval xT V

/-- Definitional formula for `pocObj`. -/
theorem pocObj_def {σ : Type*} (x₀ xT : σ → ℝ) (V : MvPolynomial σ ℝ) :
    pocObj x₀ xT V = MvPolynomial.eval x₀ V - MvPolynomial.eval xT V := rfl

/-- Evaluating `pocObj` on any constant polynomial `C a` gives `0`. -/
@[simp] theorem pocObj_C {σ : Type*} (x₀ xT : σ → ℝ) (a : ℝ) :
    pocObj x₀ xT (MvPolynomial.C a) = 0 := by simp [pocObj_def]

/-- Evaluating `pocObj` on `0` gives `0`. -/
@[simp] theorem pocObj_zero {σ : Type*} (x₀ xT : σ → ℝ) :
    pocObj x₀ xT (0 : MvPolynomial σ ℝ) = 0 := by simpa only [map_zero] using pocObj_C x₀ xT 0

/-- Additivity of `pocObj` in the value polynomial `V`. -/
theorem pocObj_add {σ : Type*} (x₀ xT : σ → ℝ) (V₁ V₂ : MvPolynomial σ ℝ) :
    pocObj x₀ xT (V₁ + V₂) = pocObj x₀ xT V₁ + pocObj x₀ xT V₂ := by
  simp only [pocObj_def, map_add]; ring

/-- Shifting `V` by any real constant `C a` leaves `pocObj x₀ xT V` invariant. -/
theorem pocObj_add_C {σ : Type*} (x₀ xT : σ → ℝ) (V : MvPolynomial σ ℝ) (a : ℝ) :
    pocObj x₀ xT (V + MvPolynomial.C a) = pocObj x₀ xT V := by
  rw [pocObj_add, pocObj_C, add_zero]

/-- Feasible set of global degree-free SOS Bellman subsolutions `V`. -/
def pocSOSFeasible {σ υ : Type*} [Fintype σ]
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ) : Set (MvPolynomial σ ℝ) :=
  {V | IsSumSq V ∧ IsSumSq (polyLieDeriv V f + c)}

/-- Definitional formula for `pocSOSFeasible`. -/
theorem pocSOSFeasible_def {σ υ : Type*} [Fintype σ]
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ) :
    pocSOSFeasible f c = {V | IsSumSq V ∧ IsSumSq (polyLieDeriv V f + c)} := rfl

/-- Membership characterization for `pocSOSFeasible`. -/
@[simp, grind =] theorem mem_pocSOSFeasible_iff {σ υ : Type*} [Fintype σ]
    {f : σ → MvPolynomial (σ ⊕ υ) ℝ} {c : MvPolynomial (σ ⊕ υ) ℝ} {V : MvPolynomial σ ℝ} :
    V ∈ pocSOSFeasible f c ↔ IsSumSq V ∧ IsSumSq (polyLieDeriv V f + c) := Iff.rfl

/-- Extended-real optimal value of the global degree-free SOS Bellman subsolution program. -/
noncomputable def pocSOSOptVal {σ υ : Type*} [Fintype σ] (x₀ xT : σ → ℝ)
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ) : EReal :=
  sSup ((fun V : MvPolynomial σ ℝ ↦ (pocObj x₀ xT V : EReal)) '' pocSOSFeasible f c)

/-- Definitional formula for `pocSOSOptVal`. -/
theorem pocSOSOptVal_def {σ υ : Type*} [Fintype σ] (x₀ xT : σ → ℝ)
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ) :
    pocSOSOptVal x₀ xT f c =
      sSup ((fun V : MvPolynomial σ ℝ ↦ (pocObj x₀ xT V : EReal)) '' pocSOSFeasible f c) := rfl

/-- Feasible set of bounded-degree SOS Bellman subsolutions `V` of half-degrees `dV` and `dL`. -/
def pocBoundedSOSFeasible {σ υ : Type*} [Fintype σ] (dV dL : ℕ)
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ) : Set (MvPolynomial σ ℝ) :=
  {V | Optimization.SumOfSquares.IsBoundedDegreeSOS dV V ∧
    Optimization.SumOfSquares.IsBoundedDegreeSOS dL (polyLieDeriv V f + c)}

/-- Definitional formula for `pocBoundedSOSFeasible`. -/
theorem pocBoundedSOSFeasible_def {σ υ : Type*} [Fintype σ] (dV dL : ℕ)
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ) :
    pocBoundedSOSFeasible dV dL f c = {V | Optimization.SumOfSquares.IsBoundedDegreeSOS dV V ∧
      Optimization.SumOfSquares.IsBoundedDegreeSOS dL (polyLieDeriv V f + c)} := rfl

/-- Membership characterization for `pocBoundedSOSFeasible`. -/
@[simp, grind =] theorem mem_pocBoundedSOSFeasible_iff {σ υ : Type*} [Fintype σ] {dV dL : ℕ}
    {f : σ → MvPolynomial (σ ⊕ υ) ℝ} {c : MvPolynomial (σ ⊕ υ) ℝ} {V : MvPolynomial σ ℝ} :
    V ∈ pocBoundedSOSFeasible dV dL f c ↔
      Optimization.SumOfSquares.IsBoundedDegreeSOS dV V ∧
        Optimization.SumOfSquares.IsBoundedDegreeSOS dL (polyLieDeriv V f + c) := Iff.rfl

/-- Extended-real optimal value of the bounded-degree SOS Bellman subsolution program. -/
noncomputable def pocBoundedSOSOptVal {σ υ : Type*} [Fintype σ] (dV dL : ℕ) (x₀ xT : σ → ℝ)
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ) : EReal :=
  sSup ((fun V : MvPolynomial σ ℝ ↦ (pocObj x₀ xT V : EReal)) '' pocBoundedSOSFeasible dV dL f c)

/-- Definitional formula for `pocBoundedSOSOptVal`. -/
theorem pocBoundedSOSOptVal_def {σ υ : Type*} [Fintype σ] (dV dL : ℕ) (x₀ xT : σ → ℝ)
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ) :
    pocBoundedSOSOptVal dV dL x₀ xT f c =
      sSup ((fun V : MvPolynomial σ ℝ ↦ (pocObj x₀ xT V : EReal)) ''
        pocBoundedSOSFeasible dV dL f c) := rfl

/-- Feasible set of projected Gram-SOS Bellman subsolutions `V` over `projectedDualCone UV` and
`projectedDualCone UL`. -/
def projectedPocSOSFeasible {ιV ιL σ υ rV rL : Type*}
    [Fintype ιV] [Fintype ιL] [Fintype σ] [Fintype υ] [Fintype rV] [Fintype rL] {dV dL : ℕ}
    (UV : ιV → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ dV) rV ℝ)
    (UL : ιL → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex (σ ⊕ υ) dL) rL ℝ)
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ) : Set (MvPolynomial σ ℝ) :=
  {V | (∃ QV ∈ projectedDualCone UV, Optimization.SumOfSquares.gramPoly QV.toMatrix = V) ∧
    ∃ QL ∈ projectedDualCone UL,
      Optimization.SumOfSquares.gramPoly QL.toMatrix = polyLieDeriv V f + c}

/-- Definitional formula for `projectedPocSOSFeasible`. -/
theorem projectedPocSOSFeasible_def {ιV ιL σ υ rV rL : Type*}
    [Fintype ιV] [Fintype ιL] [Fintype σ] [Fintype υ] [Fintype rV] [Fintype rL] {dV dL : ℕ}
    (UV : ιV → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ dV) rV ℝ)
    (UL : ιL → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex (σ ⊕ υ) dL) rL ℝ)
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ) :
    projectedPocSOSFeasible UV UL f c =
      {V | (∃ QV ∈ projectedDualCone UV, Optimization.SumOfSquares.gramPoly QV.toMatrix = V) ∧
        ∃ QL ∈ projectedDualCone UL,
          Optimization.SumOfSquares.gramPoly QL.toMatrix = polyLieDeriv V f + c} := rfl

/-- Membership characterization for `projectedPocSOSFeasible`. -/
@[simp, grind =] theorem mem_projectedPocSOSFeasible_iff {ιV ιL σ υ rV rL : Type*}
    [Fintype ιV] [Fintype ιL] [Fintype σ] [Fintype υ] [Fintype rV] [Fintype rL] {dV dL : ℕ}
    {UV : ιV → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ dV) rV ℝ}
    {UL : ιL → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex (σ ⊕ υ) dL) rL ℝ}
    {f : σ → MvPolynomial (σ ⊕ υ) ℝ} {c : MvPolynomial (σ ⊕ υ) ℝ} {V : MvPolynomial σ ℝ} :
    V ∈ projectedPocSOSFeasible UV UL f c ↔
      (∃ QV ∈ projectedDualCone UV, Optimization.SumOfSquares.gramPoly QV.toMatrix = V) ∧
        ∃ QL ∈ projectedDualCone UL,
          Optimization.SumOfSquares.gramPoly QL.toMatrix = polyLieDeriv V f + c := Iff.rfl

/-- Extended-real optimal value of the projected Gram-SOS Bellman subsolution program. -/
noncomputable def projectedPocSOSOptVal {ιV ιL σ υ rV rL : Type*}
    [Fintype ιV] [Fintype ιL] [Fintype σ] [Fintype υ] [Fintype rV] [Fintype rL] {dV dL : ℕ}
    (UV : ιV → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ dV) rV ℝ)
    (UL : ιL → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex (σ ⊕ υ) dL) rL ℝ)
    (x₀ xT : σ → ℝ) (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ) : EReal :=
  sSup ((fun V : MvPolynomial σ ℝ ↦ (pocObj x₀ xT V : EReal)) ''
    projectedPocSOSFeasible UV UL f c)

/-- Definitional formula for `projectedPocSOSOptVal`. -/
theorem projectedPocSOSOptVal_def {ιV ιL σ υ rV rL : Type*}
    [Fintype ιV] [Fintype ιL] [Fintype σ] [Fintype υ] [Fintype rV] [Fintype rL] {dV dL : ℕ}
    (UV : ιV → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ dV) rV ℝ)
    (UL : ιL → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex (σ ⊕ υ) dL) rL ℝ)
    (x₀ xT : σ → ℝ) (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ) :
    projectedPocSOSOptVal UV UL x₀ xT f c =
      sSup ((fun V : MvPolynomial σ ℝ ↦ (pocObj x₀ xT V : EReal)) ''
        projectedPocSOSFeasible UV UL f c) := rfl

/-- Feasible set of semialgebraic quadratic-module Bellman subsolutions `V`. -/
def pocQuadModFeasible {σ υ : Type*} [Fintype σ]
    (GX : Set (MvPolynomial σ ℝ)) (GXU : Set (MvPolynomial (σ ⊕ υ) ℝ))
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ) : Set (MvPolynomial σ ℝ) :=
  {V | V ∈ AddSubmonoid.quadraticModuleClosure GX ∧
    polyLieDeriv V f + c ∈ AddSubmonoid.quadraticModuleClosure GXU}

/-- Definitional formula for `pocQuadModFeasible`. -/
theorem pocQuadModFeasible_def {σ υ : Type*} [Fintype σ]
    (GX : Set (MvPolynomial σ ℝ)) (GXU : Set (MvPolynomial (σ ⊕ υ) ℝ))
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ) :
    pocQuadModFeasible GX GXU f c = {V | V ∈ AddSubmonoid.quadraticModuleClosure GX ∧
      polyLieDeriv V f + c ∈ AddSubmonoid.quadraticModuleClosure GXU} := rfl

/-- Membership characterization for `pocQuadModFeasible`. -/
@[simp, grind =] theorem mem_pocQuadModFeasible_iff {σ υ : Type*} [Fintype σ]
    {GX : Set (MvPolynomial σ ℝ)} {GXU : Set (MvPolynomial (σ ⊕ υ) ℝ)}
    {f : σ → MvPolynomial (σ ⊕ υ) ℝ} {c : MvPolynomial (σ ⊕ υ) ℝ} {V : MvPolynomial σ ℝ} :
    V ∈ pocQuadModFeasible GX GXU f c ↔ V ∈ AddSubmonoid.quadraticModuleClosure GX ∧
      polyLieDeriv V f + c ∈ AddSubmonoid.quadraticModuleClosure GXU := Iff.rfl

/-- Extended-real optimal value of the semialgebraic quadratic-module Bellman subsolution
program. -/
noncomputable def pocQuadModOptVal {σ υ : Type*} [Fintype σ]
    (GX : Set (MvPolynomial σ ℝ)) (GXU : Set (MvPolynomial (σ ⊕ υ) ℝ))
    (x₀ xT : σ → ℝ) (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ) : EReal :=
  sSup ((fun V : MvPolynomial σ ℝ ↦ (pocObj x₀ xT V : EReal)) '' pocQuadModFeasible GX GXU f c)

/-- Definitional formula for `pocQuadModOptVal`. -/
theorem pocQuadModOptVal_def {σ υ : Type*} [Fintype σ]
    (GX : Set (MvPolynomial σ ℝ)) (GXU : Set (MvPolynomial (σ ⊕ υ) ℝ))
    (x₀ xT : σ → ℝ) (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ) :
    pocQuadModOptVal GX GXU x₀ xT f c =
      sSup ((fun V : MvPolynomial σ ℝ ↦ (pocObj x₀ xT V : EReal)) ''
        pocQuadModFeasible GX GXU f c) := rfl

/-- Every projected Gram-SOS feasible Bellman subsolution is bounded-degree SOS feasible. -/
theorem projectedPocSOSFeasible_subset_pocBoundedSOSFeasible {ιV ιL σ υ rV rL : Type*}
    [Fintype ιV] [Fintype ιL] [Fintype σ] [Fintype υ] [Fintype rV] [Fintype rL] {dV dL : ℕ}
    (UV : ιV → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ dV) rV ℝ)
    (UL : ιL → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex (σ ⊕ υ) dL) rL ℝ)
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ) :
    projectedPocSOSFeasible UV UL f c ⊆ pocBoundedSOSFeasible dV dL f c :=
  fun _ ⟨⟨QV, hQV, hV⟩, ⟨QL, hQL, hL⟩⟩ ↦
    ⟨Optimization.SumOfSquares.isBoundedDegreeSOS_iff_exists_mem_psdCone.mpr
        ⟨QV, projectedDualCone_le_psdCone UV hQV, hV⟩,
     Optimization.SumOfSquares.isBoundedDegreeSOS_iff_exists_mem_psdCone.mpr
        ⟨QL, projectedDualCone_le_psdCone UL hQL, hL⟩⟩

/-- Every bounded-degree SOS feasible Bellman subsolution is global SOS feasible. -/
theorem pocBoundedSOSFeasible_subset_pocSOSFeasible {σ υ : Type*} [Fintype σ] (dV dL : ℕ)
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ) :
    pocBoundedSOSFeasible dV dL f c ⊆ pocSOSFeasible f c :=
  fun _ ⟨hV, hL⟩ ↦ ⟨hV.isSumSq, hL.isSumSq⟩

/-- Every global SOS feasible Bellman subsolution is quadratic-module feasible. -/
theorem pocSOSFeasible_subset_pocQuadModFeasible {σ υ : Type*} [Fintype σ]
    (GX : Set (MvPolynomial σ ℝ)) (GXU : Set (MvPolynomial (σ ⊕ υ) ℝ))
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ) :
    pocSOSFeasible f c ⊆ pocQuadModFeasible GX GXU f c :=
  fun _ ⟨hV, hL⟩ ↦
    ⟨(AddSubmonoid.isQuadraticModule_quadraticModuleClosure GX).mem_of_isSumSq hV,
     (AddSubmonoid.isQuadraticModule_quadraticModuleClosure GXU).mem_of_isSumSq hL⟩

/-- First link in the primal POC relaxation chain:
`projectedPocSOSOptVal UV UL x₀ xT f c ≤ pocBoundedSOSOptVal dV dL x₀ xT f c`. -/
theorem projectedPocSOSOptVal_le_pocBoundedSOSOptVal {ιV ιL σ υ rV rL : Type*}
    [Fintype ιV] [Fintype ιL] [Fintype σ] [Fintype υ] [Fintype rV] [Fintype rL] {dV dL : ℕ}
    (UV : ιV → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ dV) rV ℝ)
    (UL : ιL → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex (σ ⊕ υ) dL) rL ℝ)
    (x₀ xT : σ → ℝ) (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ) :
    projectedPocSOSOptVal UV UL x₀ xT f c ≤ pocBoundedSOSOptVal dV dL x₀ xT f c := by
  rw [projectedPocSOSOptVal_def, pocBoundedSOSOptVal_def]
  exact sSup_le_sSup
    (Set.image_mono (projectedPocSOSFeasible_subset_pocBoundedSOSFeasible UV UL f c))

/-- Second link in the primal POC relaxation chain:
`pocBoundedSOSOptVal dV dL x₀ xT f c ≤ pocSOSOptVal x₀ xT f c`. -/
theorem pocBoundedSOSOptVal_le_pocSOSOptVal {σ υ : Type*} [Fintype σ] (dV dL : ℕ)
    (x₀ xT : σ → ℝ) (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ) :
    pocBoundedSOSOptVal dV dL x₀ xT f c ≤ pocSOSOptVal x₀ xT f c := by
  rw [pocBoundedSOSOptVal_def, pocSOSOptVal_def]
  exact sSup_le_sSup (Set.image_mono (pocBoundedSOSFeasible_subset_pocSOSFeasible dV dL f c))

/-- Third link in the primal POC relaxation chain:
`pocSOSOptVal x₀ xT f c ≤ pocQuadModOptVal GX GXU x₀ xT f c`. -/
theorem pocSOSOptVal_le_pocQuadModOptVal {σ υ : Type*} [Fintype σ]
    (GX : Set (MvPolynomial σ ℝ)) (GXU : Set (MvPolynomial (σ ⊕ υ) ℝ))
    (x₀ xT : σ → ℝ) (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ) :
    pocSOSOptVal x₀ xT f c ≤ pocQuadModOptVal GX GXU x₀ xT f c := by
  rw [pocSOSOptVal_def, pocQuadModOptVal_def]
  exact sSup_le_sSup (Set.image_mono (pocSOSFeasible_subset_pocQuadModFeasible GX GXU f c))

/-- Subsample monotonicity of `projectedPocSOSOptVal` along `gV` and `gL`. -/
theorem projectedPocSOSOptVal_comp_le {ιV₁ ιV₂ ιL₁ ιL₂ σ υ rV rL : Type*}
    [Fintype ιV₁] [Fintype ιV₂] [Fintype ιL₁] [Fintype ιL₂]
    [Fintype σ] [Fintype υ] [Fintype rV] [Fintype rL] {dV dL : ℕ}
    (UV : ιV₂ → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ dV) rV ℝ)
    (UL : ιL₂ → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex (σ ⊕ υ) dL) rL ℝ)
    (gV : ιV₁ → ιV₂) (gL : ιL₁ → ιL₂)
    (x₀ xT : σ → ℝ) (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ) :
    projectedPocSOSOptVal (UV ∘ gV) (UL ∘ gL) x₀ xT f c ≤
      projectedPocSOSOptVal UV UL x₀ xT f c := by
  rw [projectedPocSOSOptVal_def, projectedPocSOSOptVal_def]
  refine sSup_le_sSup (Set.image_mono fun V ⟨⟨QV, hQV, hV⟩, ⟨QL, hQL, hL⟩⟩ ↦ ?_)
  exact ⟨⟨QV, projectedDualCone_comp_le UV gV hQV, hV⟩,
    ⟨QL, projectedDualCone_comp_le UL gL hQL, hL⟩⟩

/-- **Constant-Shift Invariance on Box-Bounded State Domains**: when `GX` contains coordinate box
constraints `X i - C (a i)` and `C (b i) - X i`, imposing `V ∈ quadraticModuleClosure GX` leaves
`pocQuadModOptVal` unchanged. -/
theorem pocQuadModOptVal_eq_unconstrainedV_of_box_bounds {σ υ : Type*} [Fintype σ]
    {GX : Set (MvPolynomial σ ℝ)} (GXU : Set (MvPolynomial (σ ⊕ υ) ℝ)) {a b : σ → ℝ}
    (ha : ∀ i, MvPolynomial.X i - MvPolynomial.C (a i) ∈ GX)
    (hb : ∀ i, MvPolynomial.C (b i) - MvPolynomial.X i ∈ GX)
    (x₀ xT : σ → ℝ) (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ) :
    pocQuadModOptVal GX GXU x₀ xT f c =
      sSup ((fun V : MvPolynomial σ ℝ ↦ (pocObj x₀ xT V : EReal)) ''
        {V : MvPolynomial σ ℝ |
          polyLieDeriv V f + c ∈ AddSubmonoid.quadraticModuleClosure GXU}) := by
  rw [pocQuadModOptVal_def]; congr 1; ext v; simp only [Set.mem_image]
  refine ⟨fun ⟨V, hV, hv⟩ ↦ ⟨V, hV.2, hv⟩, fun ⟨V, hL, hv⟩ ↦ ?_⟩
  have harch := Optimization.SumOfSquares.isArchimedeanQuadraticModule_of_box_bounds ha hb
  obtain ⟨k, hk⟩ := (AddSubmonoid.isArchimedeanQuadraticModule_iff.mp harch).2 (-V)
  rw [show (k : MvPolynomial σ ℝ) - -V = V + MvPolynomial.C (k : ℝ) by rw [map_natCast]; ring] at hk
  exact ⟨V + MvPolynomial.C (k : ℝ), ⟨hk, by rwa [polyLieDeriv_add_C]⟩, by rwa [pocObj_add_C]⟩

end PolynomialOptimalControlSDP

/-! ### 3. Continuous-time control trajectories and Bellman lower bound -/

section ControlTrajectoriesAndBellman

/-- State-action polynomial evaluation `p(x, u) = MvPolynomial.eval (Sum.elim z.1 z.2) p`. -/
noncomputable def stateActionEval {σ υ : Type*} (p : MvPolynomial (σ ⊕ υ) ℝ)
    (z : (σ → ℝ) × (υ → ℝ)) : ℝ :=
  MvPolynomial.eval (Sum.elim z.1 z.2) p

/-- Definitional formula for `stateActionEval`. -/
theorem stateActionEval_def {σ υ : Type*} (p : MvPolynomial (σ ⊕ υ) ℝ) (z : (σ → ℝ) × (υ → ℝ)) :
    stateActionEval p z = MvPolynomial.eval (Sum.elim z.1 z.2) p := rfl

/-- Evaluation of `stateActionEval` on a state-action pair `(x, u)`. -/
@[simp, grind =] theorem stateActionEval_mk {σ υ : Type*} (p : MvPolynomial (σ ⊕ υ) ℝ)
    (x : σ → ℝ) (u : υ → ℝ) :
    stateActionEval p (x, u) = MvPolynomial.eval (Sum.elim x u) p := rfl

/-- Continuity of `stateActionEval p` on `(σ → ℝ) × (υ → ℝ)`. -/
theorem continuous_stateActionEval {σ υ : Type*} (p : MvPolynomial (σ ⊕ υ) ℝ) :
    Continuous (stateActionEval p) := by
  refine (MvPolynomial.continuous_eval p).comp (continuous_pi fun i ↦ ?_)
  cases i with
  | inl j => exact (continuous_apply j).comp continuous_fst
  | inr k => exact (continuous_apply k).comp continuous_snd

/-- Product-Borel measurability of `stateActionEval p` on `(σ → ℝ) × (υ → ℝ)`. -/
theorem measurable_stateActionEval {σ υ : Type*} (p : MvPolynomial (σ ⊕ υ) ℝ) :
    Measurable (stateActionEval p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show stateActionEval (MvPolynomial.C a : MvPolynomial (σ ⊕ υ) ℝ) = fun _ ↦ a by
      ext z; simp [stateActionEval_def]]
    exact measurable_const
  | add p₁ p₂ h₁ h₂ =>
    rw [show stateActionEval (p₁ + p₂) = stateActionEval p₁ + stateActionEval p₂ by
      ext z; simp [stateActionEval_def]]
    exact h₁.add h₂
  | mul_X q i hq =>
    rw [show stateActionEval (q * MvPolynomial.X i) =
        stateActionEval q * (fun z : (σ → ℝ) × (υ → ℝ) ↦ Sum.elim z.1 z.2 i) by
      ext z; simp [stateActionEval_def]]
    refine hq.mul ?_
    cases i with
    | inl j => exact (measurable_pi_apply j).comp measurable_fst
    | inr k => exact (measurable_pi_apply k).comp measurable_snd

/-- Admissible continuous-time state-action trajectory `(x, u)` on `[0, T]` solving
$\dot{x}(t) = f(x(t), u(t))$ from `x₀` to `xT` with `x(t) ∈ X`, `u(t) ∈ U`, and
`ContinuousOn u (Set.Icc 0 T)`. -/
def IsControlTrajectory {σ υ : Type*} (X : Set (σ → ℝ)) (U : Set (υ → ℝ))
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (x₀ xT : σ → ℝ) (T : ℝ)
    (x : ℝ → σ → ℝ) (u : ℝ → υ → ℝ) : Prop :=
  0 ≤ T ∧ x 0 = x₀ ∧ x T = xT ∧ (∀ t ∈ Set.Icc 0 T, x t ∈ X ∧ u t ∈ U) ∧
    ContinuousOn u (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T, ∀ j : σ,
      HasDerivWithinAt (fun s ↦ x s j)
        (MvPolynomial.eval (Sum.elim (x t) (u t)) (f j)) (Set.Icc 0 T) t

/-- Definitional formula for `IsControlTrajectory`. -/
theorem isControlTrajectory_def {σ υ : Type*} (X : Set (σ → ℝ)) (U : Set (υ → ℝ))
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (x₀ xT : σ → ℝ) (T : ℝ)
    (x : ℝ → σ → ℝ) (u : ℝ → υ → ℝ) :
    IsControlTrajectory X U f x₀ xT T x u =
      (0 ≤ T ∧ x 0 = x₀ ∧ x T = xT ∧ (∀ t ∈ Set.Icc 0 T, x t ∈ X ∧ u t ∈ U) ∧
        ContinuousOn u (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T, ∀ j : σ,
          HasDerivWithinAt (fun s ↦ x s j)
            (MvPolynomial.eval (Sum.elim (x t) (u t)) (f j)) (Set.Icc 0 T) t) := rfl

/-- Characterization of `IsControlTrajectory`. -/
@[grind =] theorem isControlTrajectory_iff {σ υ : Type*} {X : Set (σ → ℝ)} {U : Set (υ → ℝ)}
    {f : σ → MvPolynomial (σ ⊕ υ) ℝ} {x₀ xT : σ → ℝ} {T : ℝ}
    {x : ℝ → σ → ℝ} {u : ℝ → υ → ℝ} :
    IsControlTrajectory X U f x₀ xT T x u ↔
      0 ≤ T ∧ x 0 = x₀ ∧ x T = xT ∧ (∀ t ∈ Set.Icc 0 T, x t ∈ X ∧ u t ∈ U) ∧
        ContinuousOn u (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T, ∀ j : σ,
          HasDerivWithinAt (fun s ↦ x s j)
            (MvPolynomial.eval (Sum.elim (x t) (u t)) (f j)) (Set.Icc 0 T) t := Iff.rfl

/-- Every admissible control trajectory has a continuous state curve `x` on `[0, T]`. -/
theorem continuousOn_trajectory_state {σ υ : Type*} {X : Set (σ → ℝ)} {U : Set (υ → ℝ)}
    {f : σ → MvPolynomial (σ ⊕ υ) ℝ} {x₀ xT : σ → ℝ} {T : ℝ}
    {x : ℝ → σ → ℝ} {u : ℝ → υ → ℝ} (htraj : IsControlTrajectory X U f x₀ xT T x u) :
    ContinuousOn x (Set.Icc 0 T) :=
  continuousOn_pi.mpr fun j t ht ↦ (htraj.2.2.2.2.2 t ht j).continuousWithinAt

private lemma hasDerivWithinAt_mvPolynomial_eval {σ : Type*} [Fintype σ]
    {x : ℝ → σ → ℝ} {dx : σ → ℝ} {s : Set ℝ} {t : ℝ}
    (hx : ∀ j : σ, HasDerivWithinAt (fun τ ↦ x τ j) (dx j) s t) (V : MvPolynomial σ ℝ) :
    HasDerivWithinAt (fun τ ↦ MvPolynomial.eval (x τ) V)
      (∑ j : σ, MvPolynomial.eval (x t) (MvPolynomial.pderiv j V) * dx j) s t := by
  classical
  induction V using MvPolynomial.induction_on with
  | C a =>
    rw [show (fun τ ↦ MvPolynomial.eval (x τ) (MvPolynomial.C a)) = fun _ ↦ a by ext; simp]
    simpa only [MvPolynomial.pderiv_C, map_zero, zero_mul, Finset.sum_const_zero] using
      hasDerivWithinAt_const t s a
  | add p q hp hq =>
    rw [show (fun τ ↦ MvPolynomial.eval (x τ) (p + q)) =
        (fun τ ↦ MvPolynomial.eval (x τ) p) + (fun τ ↦ MvPolynomial.eval (x τ) q) by ext; simp]
    simpa only [map_add, add_mul, Finset.sum_add_distrib] using hp.add hq
  | mul_X p i hp =>
    have hmul := hp.mul (hx i)
    rw [show (fun τ ↦ MvPolynomial.eval (x τ) (p * MvPolynomial.X i)) =
        (fun τ ↦ MvPolynomial.eval (x τ) p) * (fun τ ↦ x τ i) by ext; simp]
    have hrew :
        (∑ j : σ, MvPolynomial.eval (x t) (MvPolynomial.pderiv j (p * MvPolynomial.X i)) * dx j) =
          (∑ j : σ, MvPolynomial.eval (x t) (MvPolynomial.pderiv j p) * dx j) * x t i +
            MvPolynomial.eval (x t) p * dx i := by
      calc (∑ j : σ, MvPolynomial.eval (x t) (MvPolynomial.pderiv j (p * MvPolynomial.X i)) * dx j)
        _ = ∑ j : σ, (MvPolynomial.eval (x t) (MvPolynomial.pderiv j p) * dx j * x t i +
              if i = j then MvPolynomial.eval (x t) p * dx j else 0) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.eval_X,
              MvPolynomial.pderiv_X, Pi.single_apply]
            by_cases hij : i = j <;> simp [hij] <;> ring
        _ = (∑ j : σ, MvPolynomial.eval (x t) (MvPolynomial.pderiv j p) * dx j) * x t i +
              MvPolynomial.eval (x t) p * dx i := by simp [Finset.sum_add_distrib, ← Finset.sum_mul]
    rwa [hrew]

/-- **Polynomial Chain Rule Along Control Trajectories**: for any polynomial `V : MvPolynomial σ ℝ`
and admissible trajectory `(x, u)`, the derivative of $t \mapsto V(x(t))$ within `[0, T]` at
`t ∈ Set.Icc 0 T` equals $(\nabla V^\top f)(x(t), u(t))$. -/
theorem hasDerivWithinAt_eval_along_trajectory {σ υ : Type*} [Fintype σ]
    {X : Set (σ → ℝ)} {U : Set (υ → ℝ)} {f : σ → MvPolynomial (σ ⊕ υ) ℝ}
    {x₀ xT : σ → ℝ} {T : ℝ} {x : ℝ → σ → ℝ} {u : ℝ → υ → ℝ}
    (htraj : IsControlTrajectory X U f x₀ xT T x u)
    (V : MvPolynomial σ ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun s ↦ MvPolynomial.eval (x s) V)
      (MvPolynomial.eval (Sum.elim (x t) (u t)) (polyLieDeriv V f)) (Set.Icc 0 T) t := by
  rw [eval_polyLieDeriv]
  exact hasDerivWithinAt_mvPolynomial_eval (fun j ↦ htraj.2.2.2.2.2 t ht j) V

/-- **Fundamental Theorem of Calculus for the Polynomial Lie Derivative**: along any admissible
control trajectory `(x, u)` on `[0, T]`, integrating `polyLieDeriv V f` recovers
`eval xT V - eval x₀ V`. -/
theorem integral_polyLieDeriv_along_trajectory {σ υ : Type*} [Fintype σ]
    {X : Set (σ → ℝ)} {U : Set (υ → ℝ)} {f : σ → MvPolynomial (σ ⊕ υ) ℝ}
    {x₀ xT : σ → ℝ} {T : ℝ} {x : ℝ → σ → ℝ} {u : ℝ → υ → ℝ}
    (htraj : IsControlTrajectory X U f x₀ xT T x u) (V : MvPolynomial σ ℝ) :
    (∫ t in Set.Icc 0 T, MvPolynomial.eval (Sum.elim (x t) (u t)) (polyLieDeriv V f)) =
      MvPolynomial.eval xT V - MvPolynomial.eval x₀ V := by
  have hx_cont : ContinuousOn x (Set.Icc 0 T) := continuousOn_trajectory_state htraj
  have hg_cont : ContinuousOn (fun s ↦ MvPolynomial.eval (x s) V) (Set.Icc 0 T) :=
    (MvPolynomial.continuous_eval V).comp_continuousOn hx_cont
  have hg'_cont :
      ContinuousOn (fun s ↦ stateActionEval (polyLieDeriv V f) (x s, u s)) (Set.Icc 0 T) :=
    (continuous_stateActionEval (polyLieDeriv V f)).comp_continuousOn
      (hx_cont.prodMk htraj.2.2.2.2.1)
  have hderiv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun s ↦ MvPolynomial.eval (x s) V)
        (stateActionEval (polyLieDeriv V f) (x t, u t)) t :=
    fun t ht ↦ (hasDerivWithinAt_eval_along_trajectory htraj V
      (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hint : IntervalIntegrable (fun s ↦ stateActionEval (polyLieDeriv V f) (x s, u s))
      MeasureTheory.volume 0 T := hg'_cont.intervalIntegrable_of_Icc htraj.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htraj.1 hg_cont hderiv hint
  rw [intervalIntegral.integral_of_le htraj.1, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    htraj.2.2.1, htraj.2.1] at hftc
  exact hftc

/-- **Bellman Subsolution Trajectory Cost Lower Bound**: if $(\nabla V^\top f + c)(x', u') \ge 0$
for all $x' \in X$ and $u' \in U$, then for every admissible trajectory `(x, u)` on `[0, T]`,
`pocObj x₀ xT V ≤ ∫ t in Set.Icc 0 T, eval (Sum.elim (x t) (u t)) c`. -/
theorem pocObj_le_trajectory_cost {σ υ : Type*} [Fintype σ]
    {X : Set (σ → ℝ)} {U : Set (υ → ℝ)} {f : σ → MvPolynomial (σ ⊕ υ) ℝ}
    {c : MvPolynomial (σ ⊕ υ) ℝ} {x₀ xT : σ → ℝ} {T : ℝ}
    {x : ℝ → σ → ℝ} {u : ℝ → υ → ℝ}
    (htraj : IsControlTrajectory X U f x₀ xT T x u) {V : MvPolynomial σ ℝ}
    (hbell : ∀ x' ∈ X, ∀ u' ∈ U, 0 ≤ MvPolynomial.eval (Sum.elim x' u') (polyLieDeriv V f + c)) :
    pocObj x₀ xT V ≤ ∫ t in Set.Icc 0 T, MvPolynomial.eval (Sum.elim (x t) (u t)) c := by
  have hpair_cont : ContinuousOn (fun s ↦ (x s, u s)) (Set.Icc 0 T) :=
    (continuousOn_trajectory_state htraj).prodMk htraj.2.2.2.2.1
  have hL_int : MeasureTheory.IntegrableOn
      (fun s ↦ -MvPolynomial.eval (Sum.elim (x s) (u s)) (polyLieDeriv V f)) (Set.Icc 0 T) :=
    ((continuous_stateActionEval (polyLieDeriv V f)).comp_continuousOn
      hpair_cont).neg.integrableOn_Icc
  have hc_int : MeasureTheory.IntegrableOn
      (fun s ↦ MvPolynomial.eval (Sum.elim (x s) (u s)) c) (Set.Icc 0 T) :=
    ((continuous_stateActionEval c).comp_continuousOn hpair_cont).integrableOn_Icc
  have hmono := MeasureTheory.setIntegral_mono_on hL_int hc_int isClosed_Icc.measurableSet
    fun t ht ↦ by
      obtain ⟨hxt, hut⟩ := htraj.2.2.2.1 t ht
      have hnn := hbell (x t) hxt (u t) hut; rw [map_add] at hnn; linarith
  rwa [MeasureTheory.integral_neg, integral_polyLieDeriv_along_trajectory htraj V, neg_sub,
    ← pocObj_def] at hmono

/-- Every global SOS Bellman subsolution bounds the running cost of any admissible trajectory. -/
theorem pocObj_le_trajectory_cost_of_mem_pocSOSFeasible {σ υ : Type*} [Fintype σ]
    {X : Set (σ → ℝ)} {U : Set (υ → ℝ)} {f : σ → MvPolynomial (σ ⊕ υ) ℝ}
    {c : MvPolynomial (σ ⊕ υ) ℝ} {x₀ xT : σ → ℝ} {T : ℝ}
    {x : ℝ → σ → ℝ} {u : ℝ → υ → ℝ} (htraj : IsControlTrajectory X U f x₀ xT T x u)
    {V : MvPolynomial σ ℝ} (hV : V ∈ pocSOSFeasible f c) :
    pocObj x₀ xT V ≤ ∫ t in Set.Icc 0 T, MvPolynomial.eval (Sum.elim (x t) (u t)) c :=
  pocObj_le_trajectory_cost htraj fun x' _ u' _ ↦
    MvPolynomial.isSumSq_eval_nonneg hV.2 (Sum.elim x' u')

/-- Every quadratic-module Bellman subsolution bounds the running cost of any admissible trajectory
whenever `X × U` maps into `MvPolynomial.basicClosedSet GXU`. -/
theorem pocObj_le_trajectory_cost_of_mem_pocQuadModFeasible {σ υ : Type*} [Fintype σ]
    {GX : Set (MvPolynomial σ ℝ)} {GXU : Set (MvPolynomial (σ ⊕ υ) ℝ)}
    {X : Set (σ → ℝ)} {U : Set (υ → ℝ)} {f : σ → MvPolynomial (σ ⊕ υ) ℝ}
    {c : MvPolynomial (σ ⊕ υ) ℝ} {x₀ xT : σ → ℝ} {T : ℝ}
    {x : ℝ → σ → ℝ} {u : ℝ → υ → ℝ}
    (hXU : ∀ x' ∈ X, ∀ u' ∈ U, Sum.elim x' u' ∈ MvPolynomial.basicClosedSet GXU)
    (htraj : IsControlTrajectory X U f x₀ xT T x u)
    {V : MvPolynomial σ ℝ} (hV : V ∈ pocQuadModFeasible GX GXU f c) :
    pocObj x₀ xT V ≤ ∫ t in Set.Icc 0 T, MvPolynomial.eval (Sum.elim (x t) (u t)) c := by
  refine pocObj_le_trajectory_cost htraj fun x' hx' u' hu' ↦ ?_
  have hmem := hXU x' hx' u' hu'
  rw [← MvPolynomial.basicClosedSet_quadraticModuleClosure] at hmem
  exact MvPolynomial.mem_basicClosedSet_iff.mp hmem _ hV.2

end ControlTrajectoriesAndBellman

/-! ### 4. Dual occupation-measure program and weak POC–measure duality -/

section DualOccupationMeasureProgram

/-- Distributional continuity equation $\nabla \cdot (f \mu) = \delta_{x_0} - \delta_{x_T}$ tested
against all state polynomials `φ : MvPolynomial σ ℝ`. -/
def IsContinuityMeasure {σ υ : Type*} [Fintype σ]
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (x₀ xT : σ → ℝ)
    (μ : MeasureTheory.Measure ((σ → ℝ) × (υ → ℝ))) : Prop :=
  ∀ φ : MvPolynomial σ ℝ, MeasureTheory.Integrable (stateActionEval (polyLieDeriv φ f)) μ ∧
    -measurePairing (stateActionEval (polyLieDeriv φ f)) μ =
      MvPolynomial.eval x₀ φ - MvPolynomial.eval xT φ

/-- Definitional formula for `IsContinuityMeasure`. -/
theorem isContinuityMeasure_def {σ υ : Type*} [Fintype σ]
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (x₀ xT : σ → ℝ)
    (μ : MeasureTheory.Measure ((σ → ℝ) × (υ → ℝ))) :
    IsContinuityMeasure f x₀ xT μ = (∀ φ : MvPolynomial σ ℝ,
      MeasureTheory.Integrable (stateActionEval (polyLieDeriv φ f)) μ ∧
        -measurePairing (stateActionEval (polyLieDeriv φ f)) μ =
          MvPolynomial.eval x₀ φ - MvPolynomial.eval xT φ) := rfl

/-- Characterization of `IsContinuityMeasure`. -/
@[grind =] theorem isContinuityMeasure_iff {σ υ : Type*} [Fintype σ]
    {f : σ → MvPolynomial (σ ⊕ υ) ℝ} {x₀ xT : σ → ℝ}
    {μ : MeasureTheory.Measure ((σ → ℝ) × (υ → ℝ))} :
    IsContinuityMeasure f x₀ xT μ ↔ ∀ φ : MvPolynomial σ ℝ,
      MeasureTheory.Integrable (stateActionEval (polyLieDeriv φ f)) μ ∧
        -measurePairing (stateActionEval (polyLieDeriv φ f)) μ =
          MvPolynomial.eval x₀ φ - MvPolynomial.eval xT φ := Iff.rfl

/-- Feasible set of finite occupation measures `μ` on `(σ → ℝ) × (υ → ℝ)` supported on `X ×ˢ U`
for which `c` is integrable and `IsContinuityMeasure f x₀ xT μ` holds. -/
def pocMeasureFeasible {σ υ : Type*} [Fintype σ]
    (X : Set (σ → ℝ)) (U : Set (υ → ℝ))
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ)
    (x₀ xT : σ → ℝ) : Set (MeasureTheory.Measure ((σ → ℝ) × (υ → ℝ))) :=
  {μ | MeasureTheory.IsFiniteMeasure μ ∧ μ (X ×ˢ U)ᶜ = 0 ∧
    MeasureTheory.Integrable (stateActionEval c) μ ∧ IsContinuityMeasure f x₀ xT μ}

/-- Definitional formula for `pocMeasureFeasible`. -/
theorem pocMeasureFeasible_def {σ υ : Type*} [Fintype σ]
    (X : Set (σ → ℝ)) (U : Set (υ → ℝ))
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ) (x₀ xT : σ → ℝ) :
    pocMeasureFeasible X U f c x₀ xT = {μ | MeasureTheory.IsFiniteMeasure μ ∧ μ (X ×ˢ U)ᶜ = 0 ∧
      MeasureTheory.Integrable (stateActionEval c) μ ∧ IsContinuityMeasure f x₀ xT μ} := rfl

/-- Membership characterization for `pocMeasureFeasible`. -/
@[simp, grind =] theorem mem_pocMeasureFeasible_iff {σ υ : Type*} [Fintype σ]
    {X : Set (σ → ℝ)} {U : Set (υ → ℝ)}
    {f : σ → MvPolynomial (σ ⊕ υ) ℝ} {c : MvPolynomial (σ ⊕ υ) ℝ}
    {x₀ xT : σ → ℝ} {μ : MeasureTheory.Measure ((σ → ℝ) × (υ → ℝ))} :
    μ ∈ pocMeasureFeasible X U f c x₀ xT ↔
      MeasureTheory.IsFiniteMeasure μ ∧ μ (X ×ˢ U)ᶜ = 0 ∧
        MeasureTheory.Integrable (stateActionEval c) μ ∧ IsContinuityMeasure f x₀ xT μ := Iff.rfl

/-- Extended-real optimal value of the dual occupation-measure program (`⊤` when infeasible). -/
noncomputable def pocMeasureOptVal {σ υ : Type*} [Fintype σ]
    (X : Set (σ → ℝ)) (U : Set (υ → ℝ))
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ) (x₀ xT : σ → ℝ) : EReal :=
  sInf ((fun μ ↦ (measurePairing (stateActionEval c) μ : EReal)) ''
    pocMeasureFeasible X U f c x₀ xT)

/-- Definitional formula for `pocMeasureOptVal`. -/
theorem pocMeasureOptVal_def {σ υ : Type*} [Fintype σ]
    (X : Set (σ → ℝ)) (U : Set (υ → ℝ))
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ) (x₀ xT : σ → ℝ) :
    pocMeasureOptVal X U f c x₀ xT =
      sInf ((fun μ ↦ (measurePairing (stateActionEval c) μ : EReal)) ''
        pocMeasureFeasible X U f c x₀ xT) := rfl

/-- **Dual State-Measure Multiplier Vanishing**: any finite state measure `ν` satisfying Lagrangian
stationarity $-\langle \nabla \varphi^\top f, \mu \rangle - \langle \varphi, \nu \rangle =
\varphi(x_0) - \varphi(x_T)$ for all polynomials `φ` vanishes identically (`ν = 0`). -/
theorem eq_zero_of_poc_lagrangian_stationarity {σ υ : Type*} [Fintype σ]
    {f : σ → MvPolynomial (σ ⊕ υ) ℝ} {x₀ xT : σ → ℝ}
    {μ : MeasureTheory.Measure ((σ → ℝ) × (υ → ℝ))}
    {ν : MeasureTheory.Measure (σ → ℝ)} [MeasureTheory.IsFiniteMeasure ν]
    (hstat : ∀ φ : MvPolynomial σ ℝ,
      -measurePairing (stateActionEval (polyLieDeriv φ f)) μ -
        measurePairing (fun x ↦ MvPolynomial.eval x φ) ν =
        MvPolynomial.eval x₀ φ - MvPolynomial.eval xT φ) :
    ν = 0 := by
  have h1 := hstat 1
  have hlie1 : stateActionEval (polyLieDeriv (1 : MvPolynomial σ ℝ) f) = fun _ ↦ 0 := by
    ext ⟨x, u⟩
    have h0 : polyLieDeriv (1 : MvPolynomial σ ℝ) f = 0 := by
      simpa only [map_one] using polyLieDeriv_C (σ := σ) 1 f
    simp [h0]
  have heval1 : (fun x : σ → ℝ ↦ MvPolynomial.eval x (1 : MvPolynomial σ ℝ)) = fun _ ↦ 1 := by
    ext x; simp
  rw [hlie1, measurePairing_zero_left, neg_zero, zero_sub, heval1, measurePairing_one,
    map_one, map_one, sub_self, neg_eq_zero, MeasureTheory.measureReal_def,
    ENNReal.toReal_eq_zero_iff] at h1
  exact h1.elim MeasureTheory.Measure.measure_univ_eq_zero.mp
    (fun htop ↦ False.elim (MeasureTheory.measure_ne_top ν Set.univ htop))

/-- Occupation measure $\mu_{x, u} = (\mathrm{volume}|_{[0, T]})_* (t \mapsto (x(t), u(t)))$
along a state-action trajectory `(x, u)`. -/
noncomputable def occupationMeasure {σ υ : Type*} (T : ℝ)
    (x : ℝ → σ → ℝ) (u : ℝ → υ → ℝ) : MeasureTheory.Measure ((σ → ℝ) × (υ → ℝ)) :=
  (MeasureTheory.volume.restrict (Set.Icc 0 T)).map (fun t ↦ (x t, u t))

/-- Definitional formula for `occupationMeasure`. -/
theorem occupationMeasure_def {σ υ : Type*} (T : ℝ) (x : ℝ → σ → ℝ) (u : ℝ → υ → ℝ) :
    occupationMeasure T x u =
      (MeasureTheory.volume.restrict (Set.Icc 0 T)).map (fun t ↦ (x t, u t)) := rfl

private lemma measurable_piecewise_Icc_real {a b : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    Measurable (fun t : ℝ ↦ if t ∈ Set.Icc a b then g t else 0) := by
  classical
  intro U hU
  let f_sub : Set.Icc a b → ℝ := (Set.Icc a b).domRestrict g
  have hf_meas : Measurable f_sub := (continuousOn_iff_continuous_domRestrict.mp hg).measurable
  have h1 : MeasurableSet (Set.Icc a b ∩ g ⁻¹' U) := by
    have himg : Subtype.val '' (f_sub ⁻¹' U) = Set.Icc a b ∩ g ⁻¹' U := by
      ext t
      refine ⟨fun ⟨⟨s, hs⟩, hsU, hst⟩ ↦ hst ▸ ⟨hs, hsU⟩, fun ⟨ht, htU⟩ ↦ ⟨⟨t, ht⟩, htU, rfl⟩⟩
    rw [← himg]
    exact MeasurableSet.subtype_image isClosed_Icc.measurableSet (hf_meas hU)
  have h2 : MeasurableSet ((Set.Icc a b)ᶜ ∩ (fun _ : ℝ ↦ (0 : ℝ)) ⁻¹' U) :=
    isClosed_Icc.measurableSet.compl.inter (measurable_const hU)
  have hpre : (fun t : ℝ ↦ if t ∈ Set.Icc a b then g t else 0) ⁻¹' U =
      (Set.Icc a b ∩ g ⁻¹' U) ∪ ((Set.Icc a b)ᶜ ∩ (fun _ : ℝ ↦ (0 : ℝ)) ⁻¹' U) := by
    ext t
    by_cases ht : t ∈ Set.Icc a b
    · simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        ite_true, ht, not_true_eq_false, false_and, or_false, true_and]
    · simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        ite_false, ht, not_false_eq_true, false_and, false_or, true_and]
  rw [hpre]
  exact h1.union h2

private lemma aemeasurable_trajectory_pair {σ υ : Type*}
    {X : Set (σ → ℝ)} {U : Set (υ → ℝ)} {f : σ → MvPolynomial (σ ⊕ υ) ℝ}
    {x₀ xT : σ → ℝ} {T : ℝ} {x : ℝ → σ → ℝ} {u : ℝ → υ → ℝ}
    (htraj : IsControlTrajectory X U f x₀ xT T x u) :
    AEMeasurable (fun t ↦ (x t, u t)) (MeasureTheory.volume.restrict (Set.Icc 0 T)) := by
  classical
  have hx_cont : ContinuousOn x (Set.Icc 0 T) := continuousOn_trajectory_state htraj
  let g₀ : ℝ → (σ → ℝ) × (υ → ℝ) :=
    fun t ↦ (fun j ↦ if t ∈ Set.Icc 0 T then x t j else 0,
      fun k ↦ if t ∈ Set.Icc 0 T then u t k else 0)
  have hg₀_meas : Measurable g₀ :=
    Measurable.prodMk
      (measurable_pi_iff.mpr fun j ↦
        measurable_piecewise_Icc_real ((continuous_apply j).comp_continuousOn hx_cont))
      (measurable_pi_iff.mpr fun k ↦
        measurable_piecewise_Icc_real ((continuous_apply k).comp_continuousOn htraj.2.2.2.2.1))
  refine hg₀_meas.aemeasurable.congr ?_
  filter_upwards [MeasureTheory.ae_restrict_mem isClosed_Icc.measurableSet] with t ht
  ext <;> simp [g₀, ht]

/-- Pairing `stateActionEval p` against `occupationMeasure T x u` along any admissible trajectory
equals $\int_0^T p(x(t), u(t))\,dt$. -/
theorem measurePairing_occupationMeasure {σ υ : Type*}
    {X : Set (σ → ℝ)} {U : Set (υ → ℝ)} {f : σ → MvPolynomial (σ ⊕ υ) ℝ}
    {x₀ xT : σ → ℝ} {T : ℝ} {x : ℝ → σ → ℝ} {u : ℝ → υ → ℝ}
    (htraj : IsControlTrajectory X U f x₀ xT T x u) (p : MvPolynomial (σ ⊕ υ) ℝ) :
    measurePairing (stateActionEval p) (occupationMeasure T x u) =
      ∫ t in Set.Icc 0 T, MvPolynomial.eval (Sum.elim (x t) (u t)) p := by
  rw [measurePairing_def, occupationMeasure_def,
    MeasureTheory.integral_map (aemeasurable_trajectory_pair htraj)
      (measurable_stateActionEval p).aestronglyMeasurable]
  rfl

/-- **Dual Feasibility of Trajectory Occupation Measures**: for any admissible control trajectory
`(x, u)` (`[Fintype σ] [Countable υ]`), `occupationMeasure T x u` belongs to
`pocMeasureFeasible X U f c x₀ xT`. -/
theorem occupationMeasure_mem_pocMeasureFeasible {σ υ : Type*} [Fintype σ] [Countable υ]
    {X : Set (σ → ℝ)} {U : Set (υ → ℝ)} {f : σ → MvPolynomial (σ ⊕ υ) ℝ}
    (c : MvPolynomial (σ ⊕ υ) ℝ) {x₀ xT : σ → ℝ} {T : ℝ}
    {x : ℝ → σ → ℝ} {u : ℝ → υ → ℝ} (htraj : IsControlTrajectory X U f x₀ xT T x u) :
    occupationMeasure T x u ∈ pocMeasureFeasible X U f c x₀ xT := by
  have hpair_cont : ContinuousOn (fun t ↦ (x t, u t)) (Set.Icc 0 T) :=
    (continuousOn_trajectory_state htraj).prodMk htraj.2.2.2.2.1
  have hae := aemeasurable_trajectory_pair htraj
  have hfin_rest : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Icc 0 T)) :=
    ⟨by simp⟩
  have hint_poly : ∀ p : MvPolynomial (σ ⊕ υ) ℝ,
      MeasureTheory.Integrable (stateActionEval p) (occupationMeasure T x u) := fun p ↦ by
    rw [occupationMeasure_def,
      MeasureTheory.integrable_map_measure (measurable_stateActionEval p).aestronglyMeasurable hae]
    exact ((continuous_stateActionEval p).comp_continuousOn hpair_cont).integrableOn_Icc
  refine ⟨MeasureTheory.Measure.isFiniteMeasure_map _ _, ?_, hint_poly c, fun φ ↦ ⟨hint_poly _, ?_⟩⟩
  · let K : Set ((σ → ℝ) × (υ → ℝ)) := (fun t ↦ (x t, u t)) '' Set.Icc 0 T
    have hK_closed : IsClosed K := (isCompact_Icc.image_of_continuousOn hpair_cont).isClosed
    have hsub : (X ×ˢ U)ᶜ ⊆ Kᶜ := Set.compl_subset_compl.mpr <| by
      rintro _ ⟨t, ht, rfl⟩; exact htraj.2.2.2.1 t ht
    refine MeasureTheory.measure_mono_null hsub ?_
    rw [occupationMeasure_def,
      MeasureTheory.Measure.map_apply_of_aemeasurable hae hK_closed.isOpen_compl.measurableSet,
      MeasureTheory.Measure.restrict_apply' isClosed_Icc.measurableSet]
    exact MeasureTheory.measure_mono_null (fun t ht ↦ ht.1 ⟨t, ht.2, rfl⟩)
      MeasureTheory.measure_empty
  · rw [measurePairing_occupationMeasure htraj (polyLieDeriv φ f),
      integral_polyLieDeriv_along_trajectory htraj φ, neg_sub]

/-- The dual occupation-measure optimal value bounds the running cost of every admissible control
trajectory from below. -/
theorem pocMeasureOptVal_le_trajectory_cost {σ υ : Type*} [Fintype σ] [Countable υ]
    {X : Set (σ → ℝ)} {U : Set (υ → ℝ)} {f : σ → MvPolynomial (σ ⊕ υ) ℝ}
    (c : MvPolynomial (σ ⊕ υ) ℝ) {x₀ xT : σ → ℝ} {T : ℝ}
    {x : ℝ → σ → ℝ} {u : ℝ → υ → ℝ} (htraj : IsControlTrajectory X U f x₀ xT T x u) :
    pocMeasureOptVal X U f c x₀ xT ≤
      ((∫ t in Set.Icc 0 T, MvPolynomial.eval (Sum.elim (x t) (u t)) c : ℝ) : EReal) := by
  rw [pocMeasureOptVal_def, ← measurePairing_occupationMeasure htraj c]
  exact sInf_le ⟨occupationMeasure T x u, occupationMeasure_mem_pocMeasureFeasible c htraj, rfl⟩

/-- Pointwise weak duality between any Bellman subsolution `V` on `X × U` and any feasible
occupation measure `μ ∈ pocMeasureFeasible X U f c x₀ xT`. -/
theorem pocObj_le_measurePairing_of_mem_pocMeasureFeasible {σ υ : Type*} [Fintype σ]
    {X : Set (σ → ℝ)} {U : Set (υ → ℝ)} {f : σ → MvPolynomial (σ ⊕ υ) ℝ}
    {c : MvPolynomial (σ ⊕ υ) ℝ} {x₀ xT : σ → ℝ}
    {μ : MeasureTheory.Measure ((σ → ℝ) × (υ → ℝ))}
    (hμ : μ ∈ pocMeasureFeasible X U f c x₀ xT) {V : MvPolynomial σ ℝ}
    (hbell : ∀ x ∈ X, ∀ u ∈ U, 0 ≤ MvPolynomial.eval (Sum.elim x u) (polyLieDeriv V f + c)) :
    pocObj x₀ xT V ≤ measurePairing (stateActionEval c) μ := by
  obtain ⟨_, hnull, hc_int, hcont⟩ := mem_pocMeasureFeasible_iff.mp hμ
  obtain ⟨hL_int, hL_eq⟩ := hcont V
  have hae : (fun _ : (σ → ℝ) × (υ → ℝ) ↦ (0 : ℝ)) ≤ᵐ[μ]
      fun z ↦ stateActionEval (polyLieDeriv V f) z + stateActionEval c z := by
    rw [Filter.EventuallyLE, MeasureTheory.ae_iff]
    refine MeasureTheory.measure_mono_null (fun z hz ↦ ?_) hnull
    rintro ⟨hzX, hzU⟩
    apply hz
    have hnn := hbell z.1 hzX z.2 hzU; rwa [map_add] at hnn
  have hint_nn : 0 ≤ measurePairing
      (fun z ↦ stateActionEval (polyLieDeriv V f) z + stateActionEval c z) μ :=
    MeasureTheory.integral_nonneg_of_ae hae
  rw [measurePairing_add_left hL_int hc_int] at hint_nn
  rw [pocObj_def, ← hL_eq]; linarith

/-- **Weak POC–Measure Duality (Global SOS)**:
`pocSOSOptVal x₀ xT f c ≤ pocMeasureOptVal X U f c x₀ xT`. -/
theorem pocSOSOptVal_le_pocMeasureOptVal {σ υ : Type*} [Fintype σ]
    (X : Set (σ → ℝ)) (U : Set (υ → ℝ)) (x₀ xT : σ → ℝ)
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ) :
    pocSOSOptVal x₀ xT f c ≤ pocMeasureOptVal X U f c x₀ xT := by
  rw [pocSOSOptVal_def, pocMeasureOptVal_def]
  refine sSup_le ?_; rintro _ ⟨V, hV, rfl⟩; refine le_sInf ?_; rintro _ ⟨μ, hμ, rfl⟩
  exact EReal.coe_le_coe_iff.mpr
    (pocObj_le_measurePairing_of_mem_pocMeasureFeasible hμ fun x _ u _ ↦
      MvPolynomial.isSumSq_eval_nonneg hV.2 (Sum.elim x u))

/-- **Weak POC–Measure Duality (Bounded-Degree SOS)**:
`pocBoundedSOSOptVal dV dL x₀ xT f c ≤ pocMeasureOptVal X U f c x₀ xT`. -/
theorem pocBoundedSOSOptVal_le_pocMeasureOptVal {σ υ : Type*} [Fintype σ] (dV dL : ℕ)
    (X : Set (σ → ℝ)) (U : Set (υ → ℝ)) (x₀ xT : σ → ℝ)
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ) :
    pocBoundedSOSOptVal dV dL x₀ xT f c ≤ pocMeasureOptVal X U f c x₀ xT :=
  (pocBoundedSOSOptVal_le_pocSOSOptVal dV dL x₀ xT f c).trans
    (pocSOSOptVal_le_pocMeasureOptVal X U x₀ xT f c)

/-- **Weak POC–Measure Duality (Projected Gram-SOS)**:
`projectedPocSOSOptVal UV UL x₀ xT f c ≤ pocMeasureOptVal X U f c x₀ xT`. -/
theorem projectedPocSOSOptVal_le_pocMeasureOptVal {ιV ιL σ υ rV rL : Type*}
    [Fintype ιV] [Fintype ιL] [Fintype σ] [Fintype υ] [Fintype rV] [Fintype rL] {dV dL : ℕ}
    (UV : ιV → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ dV) rV ℝ)
    (UL : ιL → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex (σ ⊕ υ) dL) rL ℝ)
    (X : Set (σ → ℝ)) (U : Set (υ → ℝ)) (x₀ xT : σ → ℝ)
    (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ) :
    projectedPocSOSOptVal UV UL x₀ xT f c ≤ pocMeasureOptVal X U f c x₀ xT :=
  (projectedPocSOSOptVal_le_pocBoundedSOSOptVal UV UL x₀ xT f c).trans
    (pocBoundedSOSOptVal_le_pocMeasureOptVal dV dL X U x₀ xT f c)

/-- **Weak POC–Measure Duality (Semialgebraic Quadratic Module)**: whenever `Sum.elim x u` belongs
to `MvPolynomial.basicClosedSet GXU` for all `x ∈ X` and `u ∈ U`,
`pocQuadModOptVal GX GXU x₀ xT f c ≤ pocMeasureOptVal X U f c x₀ xT`. -/
theorem pocQuadModOptVal_le_pocMeasureOptVal {σ υ : Type*} [Fintype σ]
    (GX : Set (MvPolynomial σ ℝ)) {GXU : Set (MvPolynomial (σ ⊕ υ) ℝ)}
    {X : Set (σ → ℝ)} {U : Set (υ → ℝ)}
    (hXU : ∀ x ∈ X, ∀ u ∈ U, Sum.elim x u ∈ MvPolynomial.basicClosedSet GXU)
    (x₀ xT : σ → ℝ) (f : σ → MvPolynomial (σ ⊕ υ) ℝ) (c : MvPolynomial (σ ⊕ υ) ℝ) :
    pocQuadModOptVal GX GXU x₀ xT f c ≤ pocMeasureOptVal X U f c x₀ xT := by
  rw [pocQuadModOptVal_def, pocMeasureOptVal_def]
  refine sSup_le ?_
  rintro _ ⟨V, hV, rfl⟩
  refine le_sInf ?_
  rintro _ ⟨μ, hμ, rfl⟩
  refine EReal.coe_le_coe_iff.mpr
    (pocObj_le_measurePairing_of_mem_pocMeasureFeasible hμ fun x hx u hu ↦ ?_)
  have hmem := hXU x hx u hu
  rw [← MvPolynomial.basicClosedSet_quadraticModuleClosure] at hmem
  exact MvPolynomial.mem_basicClosedSet_iff.mp hmem _ hV.2

end DualOccupationMeasureProgram

/-! ### 5. Non-degenerate optimal control benchmark witness -/

section OptimalControlBenchmarkWitness

/-- **Non-Degenerate Polynomial Optimal Control Strong-Duality and Projection-Threshold Witness**:
for the scalar continuous-time system $\dot{x} = u$ on `[0, Real.log 2]` with state box
`X = {x | 0 ≤ x 0 ∧ x 0 ≤ 1}`, input box `U = {u | 1 ≤ u 0 ∧ u 0 ≤ 2}`, running cost
$c(x, u) = (2 - x)^2 + u^2$, endpoints `x₀ = 0`, `xT = 1`, exponential trajectory
$x(t) = 2 - 2 e^{-t}$, $u(t) = 2 e^{-t}$, and quadratic Bellman value function $V(x) = (2 - x)^2$:
1. `0 < Real.log 2` and `IsControlTrajectory X U f x₀ xT (Real.log 2) x u` holds;
2. Exact zero-gap strong duality holds at nonzero optimal value `3 : EReal` across bounded-degree
   SOS (`dV = dL = 1`), degree-free SOS, box quadratic-module SOS, occupation-measure dual, and
   trajectory running-cost integral;
3. There exist rank-$1$ subspaces `UV_opt`, `UL_opt`, and an orthonormal rank-$1$ subspace `UL_bad`
   (`(UL_bad 0)ᵀ * UL_bad 0 = 1`) such that `projectedPocSOSOptVal UV_opt UL_bad x₀ xT f c = ⊥`
   ($-\infty$) while `projectedPocSOSOptVal UV_opt UL_opt x₀ xT f c = 3`. -/
theorem pocBenchmark_strongDuality_and_projection_threshold :
    let f : Fin 1 → MvPolynomial (Fin 1 ⊕ Fin 1) ℝ := fun _ ↦ MvPolynomial.X (Sum.inr 0)
    let c : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ :=
      (MvPolynomial.C 2 - MvPolynomial.X (Sum.inl 0)) ^ 2 + MvPolynomial.X (Sum.inr 0) ^ 2
    let x₀ : Fin 1 → ℝ := fun _ ↦ 0
    let xT : Fin 1 → ℝ := fun _ ↦ 1
    let X : Set (Fin 1 → ℝ) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
    let U : Set (Fin 1 → ℝ) := {u | 1 ≤ u 0 ∧ u 0 ≤ 2}
    let GX : Set (MvPolynomial (Fin 1) ℝ) := boxGeneratorSet (fun _ ↦ 0) (fun _ ↦ 1)
    let GXU : Set (MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) :=
      boxGeneratorSet (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 2))
    let x : ℝ → Fin 1 → ℝ := fun t _ ↦ 2 - 2 * Real.exp (-t)
    let u : ℝ → Fin 1 → ℝ := fun t _ ↦ 2 * Real.exp (-t)
    0 < Real.log 2 ∧
      IsControlTrajectory X U f x₀ xT (Real.log 2) x u ∧
      pocBoundedSOSOptVal 1 1 x₀ xT f c = 3 ∧
      pocSOSOptVal x₀ xT f c = 3 ∧
      pocQuadModOptVal GX GXU x₀ xT f c = 3 ∧
      pocMeasureOptVal X U f c x₀ xT = 3 ∧
      ((∫ t in Set.Icc 0 (Real.log 2), MvPolynomial.eval (Sum.elim (x t) (u t)) c : ℝ) :
        EReal) = 3 ∧
      ∃ (UV_opt :
          Fin 1 → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex (Fin 1) 1) (Fin 1) ℝ)
        (UL_opt UL_bad :
          Fin 1 → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex (Fin 1 ⊕ Fin 1) 1)
            (Fin 1) ℝ),
        (UL_bad 0)ᵀ * UL_bad 0 = 1 ∧
          projectedPocSOSOptVal UV_opt UL_bad x₀ xT f c = ⊥ ∧
          projectedPocSOSOptVal UV_opt UL_opt x₀ xT f c = 3 := by
  classical
  intro f c x₀ xT X U GX GXU x u
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hexp_neg_log : Real.exp (-Real.log 2) = 2⁻¹ := by
    rw [Real.exp_neg, Real.exp_log zero_lt_two]
  have htraj : IsControlTrajectory X U f x₀ xT (Real.log 2) x u := by
    refine ⟨hlog_pos.le, by ext; simp [x, x₀], by ext; simp [x, xT, hexp_neg_log]; norm_num,
      fun t ht ↦ ?_, (continuous_pi fun _ ↦
        continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn,
      fun t _ j ↦ ?_⟩
    · have h1 : 2⁻¹ ≤ Real.exp (-t) := hexp_neg_log ▸ Real.exp_le_exp.mpr (neg_le_neg ht.2)
      have h2 : Real.exp (-t) ≤ 1 := by
        simpa only [neg_zero, Real.exp_zero] using Real.exp_le_exp.mpr (neg_le_neg ht.1)
      exact ⟨⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩,
        ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩⟩
    · rw [Subsingleton.elim j 0]
      have hd : HasDerivAt (fun s : ℝ ↦ 2 - 2 * Real.exp (-s)) (2 * Real.exp (-t)) t := by
        convert (((hasDerivAt_neg t).exp).const_mul (2 : ℝ)).const_sub (2 : ℝ) using 1; ring
      rw [show MvPolynomial.eval (Sum.elim (x t) (u t)) (f 0) = 2 * Real.exp (-t) by simp [f, u]]
      exact hd.hasDerivWithinAt
  let hV_poly : MvPolynomial (Fin 1) ℝ := MvPolynomial.C 2 - MvPolynomial.X 0
  let V : MvPolynomial (Fin 1) ℝ := hV_poly ^ 2
  let hL_poly : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ :=
    MvPolynomial.C 2 - MvPolynomial.X (Sum.inl 0) - MvPolynomial.X (Sum.inr 0)
  have hhV_deg : hV_poly.totalDegree ≤ 1 :=
    (totalDegree_sub_le_max _ _).trans (max_le (by simp) (by simp))
  have hhL_deg : hL_poly.totalDegree ≤ 1 := (totalDegree_sub_le_max _ _).trans
    (max_le ((totalDegree_sub_le_max _ _).trans (max_le (by simp) (by simp))) (by simp))
  have hBellman_id : polyLieDeriv V f + c = hL_poly ^ 2 := by
    dsimp [V, hV_poly, hL_poly, f, c]; rw [polyLieDeriv_def, sum_fin_one]
    simp; simp only [map_ofNat]; ring
  have hV_obj : pocObj x₀ xT V = 3 := by simp [pocObj_def, V, hV_poly, x₀, xT]; norm_num
  have hcost_eq :
      (∫ t in Set.Icc 0 (Real.log 2), MvPolynomial.eval (Sum.elim (x t) (u t)) c) = 3 := by
    have hpt : ∀ t : ℝ, MvPolynomial.eval (Sum.elim (x t) (u t)) c =
        -MvPolynomial.eval (Sum.elim (x t) (u t)) (polyLieDeriv V f) := fun t ↦ by
      have hid := congrArg (MvPolynomial.eval (Sum.elim (x t) (u t))) hBellman_id
      simp only [hL_poly, map_add, map_sub, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Sum.elim_inl, Sum.elim_inr, x, u] at hid; linarith
    simp_rw [hpt]
    rw [MeasureTheory.integral_neg, integral_polyLieDeriv_along_trajectory htraj V, neg_sub,
      ← pocObj_def, hV_obj]
  have hXU : ∀ x' ∈ X, ∀ u' ∈ U, Sum.elim x' u' ∈ MvPolynomial.basicClosedSet GXU := by
    rintro x' hx' u' hu'; rw [mem_basicClosedSet_boxGeneratorSet_iff]; rintro (i | k)
    · rw [Subsingleton.elim i 0]; exact hx'
    · rw [Subsingleton.elim k 0]; exact hu'
  let UV_opt :
      Fin 1 → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex (Fin 1) 1) (Fin 1) ℝ :=
    fun _ ↦ Matrix.of fun α _ ↦ hV_poly.coeff α.1
  let UL_opt :
      Fin 1 → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex (Fin 1 ⊕ Fin 1) 1) (Fin 1) ℝ :=
    fun _ ↦ Matrix.of fun α _ ↦ hL_poly.coeff α.1
  have hV_proj : V ∈ projectedPocSOSFeasible UV_opt UL_opt f c := by
    let S₁ : Matrix.SymmFrobenius (Fin 1) := Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one
    have hS₁ : S₁.toMatrix.PosSemidef := Matrix.PosDef.one.posSemidef
    refine ⟨⟨subspaceLift (UV_opt 0) S₁, mem_projectedDualCone_iff.mpr
      ⟨fun _ ↦ S₁, fun _ ↦ hS₁, sum_fin_one _⟩, ?_⟩,
      ⟨subspaceLift (UL_opt 0) S₁, mem_projectedDualCone_iff.mpr
        ⟨fun _ ↦ S₁, fun _ ↦ hS₁, sum_fin_one _⟩, ?_⟩⟩
    · have hmat : (subspaceLift (UV_opt 0) S₁).toMatrix =
          Matrix.vecMulVec (fun α ↦ hV_poly.coeff α.1) (fun α ↦ hV_poly.coeff α.1) := by
        ext α β; simp [S₁, UV_opt, Matrix.mul_one, Matrix.mul_apply, Matrix.vecMulVec_apply]
      rw [hmat, Optimization.SumOfSquares.gramPoly_vecMulVec,
        eq_sum_boundedDegreeIndex_of_totalDegree_le hhV_deg]
    · have hmat : (subspaceLift (UL_opt 0) S₁).toMatrix =
          Matrix.vecMulVec (fun α ↦ hL_poly.coeff α.1) (fun α ↦ hL_poly.coeff α.1) := by
        ext α β; simp [S₁, UL_opt, Matrix.mul_one, Matrix.mul_apply, Matrix.vecMulVec_apply]
      rw [hmat, Optimization.SumOfSquares.gramPoly_vecMulVec,
        eq_sum_boundedDegreeIndex_of_totalDegree_le hhL_deg, hBellman_id]
  have h3_le_proj : (3 : EReal) ≤ projectedPocSOSOptVal UV_opt UL_opt x₀ xT f c := by
    rw [projectedPocSOSOptVal_def, show (3 : EReal) = ((3 : ℝ) : EReal) from rfl, ← hV_obj]
    exact le_sSup ⟨V, hV_proj, rfl⟩
  have hle_b := projectedPocSOSOptVal_le_pocBoundedSOSOptVal UV_opt UL_opt x₀ xT f c
  have hle_sos := pocBoundedSOSOptVal_le_pocSOSOptVal 1 1 x₀ xT f c
  have hle_qm := pocSOSOptVal_le_pocQuadModOptVal GX GXU x₀ xT f c
  have hle_meas := pocQuadModOptVal_le_pocMeasureOptVal GX hXU x₀ xT f c
  have hle_traj : pocMeasureOptVal X U f c x₀ xT ≤ (3 : EReal) := by
    refine (pocMeasureOptVal_le_trajectory_cost c htraj).trans_eq ?_; rw [hcost_eq]; rfl
  have hproj_eq : projectedPocSOSOptVal UV_opt UL_opt x₀ xT f c = 3 :=
    le_antisymm (hle_b.trans (hle_sos.trans (hle_qm.trans (hle_meas.trans hle_traj)))) h3_le_proj
  have hb_eq : pocBoundedSOSOptVal 1 1 x₀ xT f c = 3 :=
    le_antisymm (hle_sos.trans (hle_qm.trans (hle_meas.trans hle_traj))) (h3_le_proj.trans hle_b)
  have hsos_eq : pocSOSOptVal x₀ xT f c = 3 :=
    le_antisymm (hle_qm.trans (hle_meas.trans hle_traj)) ((h3_le_proj.trans hle_b).trans hle_sos)
  have hqm_eq : pocQuadModOptVal GX GXU x₀ xT f c = 3 :=
    le_antisymm (hle_meas.trans hle_traj) (((h3_le_proj.trans hle_b).trans hle_sos).trans hle_qm)
  have hmeas_eq : pocMeasureOptVal X U f c x₀ xT = 3 :=
    le_antisymm hle_traj ((((h3_le_proj.trans hle_b).trans hle_sos).trans hle_qm).trans hle_meas)
  let α_x : Optimization.SumOfSquares.BoundedDegreeIndex (Fin 1 ⊕ Fin 1) 1 :=
    ⟨Finsupp.single (Sum.inl (0 : Fin 1)) 1, degree_single_le (Sum.inl 0) 1⟩
  let UL_bad :
      Fin 1 → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex (Fin 1 ⊕ Fin 1) 1) (Fin 1) ℝ :=
    fun _ ↦ Matrix.of fun α _ ↦ if α = α_x then 1 else 0
  have hUL_bad_orth : (UL_bad 0)ᵀ * UL_bad 0 = 1 := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.mul_apply, Matrix.one_apply_eq,
      Finset.sum_eq_single α_x]
    · simp [UL_bad]
    · intro α _ hα; simp [UL_bad, hα]
    · intro hα; exact False.elim (hα (Finset.mem_univ α_x))
  have hUL_bad_bot : projectedPocSOSOptVal UV_opt UL_bad x₀ xT f c = ⊥ := by
    rw [projectedPocSOSOptVal_def]
    have hempty : projectedPocSOSFeasible UV_opt UL_bad f c = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun W ⟨_, QL, hQL, hL_eq⟩ ↦ ?_
      rw [mem_projectedDualCone_iff] at hQL; obtain ⟨SL, _, rfl⟩ := hQL
      rw [sum_fin_one] at hL_eq
      have hzero_gram :
          MvPolynomial.eval (Sum.elim (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (0 : ℝ)))
            (Optimization.SumOfSquares.gramPoly (subspaceLift (UL_bad 0) (SL 0)).toMatrix) = 0 := by
        refine eval_gramPoly_eq_zero_of_transpose_mulVec_eq_zero (UL_bad 0) (SL 0) ?_
        ext k; rw [Subsingleton.elim k 0, Matrix.mulVec, dotProduct, Finset.sum_eq_single α_x]
        · simp only [UL_bad, Matrix.transpose_apply, Matrix.of_apply, ↓reduceIte, one_mul,
            Optimization.SumOfSquares.monomialVec_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ (Sum.inl (0 : Fin 1))) (by simp [α_x])
        · intro α _ hα; simp [UL_bad, hα]
        · intro hα; exact False.elim (hα (Finset.mem_univ α_x))
      have hev := congrArg
        (MvPolynomial.eval (Sum.elim (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (0 : ℝ)))) hL_eq
      rw [hzero_gram, map_add, eval_polyLieDeriv, sum_fin_one] at hev
      simp only [f, c, map_add, map_sub, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Sum.elim_inl, Sum.elim_inr, mul_zero, zero_add] at hev
      norm_num at hev
    simp [hempty]
  exact ⟨hlog_pos, htraj, hb_eq, hsos_eq, hqm_eq, hmeas_eq,
    by rw [hcost_eq]; rfl, UV_opt, UL_opt, UL_bad, hUL_bad_orth, hUL_bad_bot, hproj_eq⟩

end OptimalControlBenchmarkWitness

end Papers.arxiv_2509_12859
