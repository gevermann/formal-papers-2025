module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyou Li, Haijun Zou, Jiayuan Wu, Zaiwen
   Wen, "LMask: Learn to Solve Constrained Routing Problems with Lazy Masking",
   arXiv:2505.17938, https://arxiv.org/abs/2505.17938. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17938.Basic
public import Papers.arxiv_2505_17938.TSPTW

/-!
# Source Statement Discrepancy Witness for Equation (`eq:KLmin`)

In Section 2.2 (`eq:KLmin`) of Li, Zou, Wu, and Wen,
*LMask: Learn to Solve Constrained Routing Problems with Lazy Masking* (`arXiv:2505.17938`), the
expansion of the Kullback–Leibler divergence from the constrained Gibbs distribution `q_\lambda`
to a feasible policy `p_\theta` is written as

`KL(p_\theta || q_\lambda) = E_{p_\theta}[log p_\theta] + (1 / \lambda) E_{p_\theta}[f] +
  log Z_\lambda - f^*(P)`,

omitting the temperature factor `1 / \lambda` on the constant term `-f^*(P)`. The exact identity,
proved in `RoutingProblem.discreteKLDiv_gibbsDist`, has `-f^*(P) / \lambda` instead of `-f^*(P)`.

This module provides a compiling counterexample to the unscaled formula on the genuine 3-node
Euclidean TSPTW instance `tsptwDilemmaInstance` from `Papers/arxiv_2505_17938/TSPTW.lean` (with
optimal objective `f^*(P) = 4`, temperature `\lambda = 2`, and `p = q_2`), where the exact KL
divergence is `0` while the unscaled right-hand side evaluates to `-2`.

## Main declarations

- `Papers.arxiv_2505_17938.tsptwDilemmaInstance_optVal`
- `Papers.arxiv_2505_17938.tsptwDilemmaInstance_gibbsPartition`
- `Papers.arxiv_2505_17938.errata_eq_KLmin_counterexample`

## Source correspondence

- `camera_ready.tex`: Section 2.2 (`eq:KLmin`, lines 271 and 274).

## Formalization Notes

- Documents the missing `1 / \lambda` factor on `-f^*(\mathcal{P})` in `eq:KLmin`; the repaired
  identity is `RoutingProblem.discreteKLDiv_gibbsDist` in `Papers/arxiv_2505_17938/Basic.lean`.
-/

public section

open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_2505_17938

/-- The feasible set of `tsptwDilemmaInstance` is nonempty. -/
theorem tsptwDilemmaInstance_feasibleSet_nonempty :
    tsptwDilemmaInstance.toRoutingProblem.feasibleSet.Nonempty :=
  ⟨tsptwDilemmaTour, tsptwDilemmaTour_mem_feasibleSet⟩

/-- The optimal objective value of `tsptwDilemmaInstance` is `4`. -/
theorem tsptwDilemmaInstance_optVal :
    tsptwDilemmaInstance.toRoutingProblem.optVal
      tsptwDilemmaInstance_feasibleSet_nonempty = 4 := by
  rw [RoutingProblem.optVal_def]
  simp only [tsptwDilemmaInstance_feasibleSet_eq, Finset.inf'_singleton,
    TSPTWProblem.toRoutingProblem_obj]
  exact tsptwDilemmaTour_tourLength

/-- For any temperature `lam`, the Gibbs partition function of `tsptwDilemmaInstance` equals `1`. -/
theorem tsptwDilemmaInstance_gibbsPartition (lam : ℝ) :
    tsptwDilemmaInstance.toRoutingProblem.gibbsPartition
      tsptwDilemmaInstance_feasibleSet_nonempty lam = 1 := by
  rw [RoutingProblem.gibbsPartition_def]
  simp only [tsptwDilemmaInstance_feasibleSet_eq, Finset.sum_singleton,
    tsptwDilemmaInstance_optVal, TSPTWProblem.toRoutingProblem_obj, tsptwDilemmaTour_tourLength]
  norm_num

/-- On the genuine 3-node Euclidean TSPTW instance `tsptwDilemmaInstance` (`f* = 4`) at
temperature `lam = 2` with `p = q_2`, the unscaled KL expression omitting `1 / lam` on `-f*`
evaluates to `-2`, whereas `KL(p || q_2) = 0` (matching `discreteKLDiv_gibbsDist`). -/
theorem errata_eq_KLmin_counterexample :
    let P := tsptwDilemmaInstance.toRoutingProblem
    let hC := tsptwDilemmaInstance_feasibleSet_nonempty
    let lam : ℝ := 2
    let p := P.gibbsDist hC lam
    IsProbDist p ∧
      (∀ π, p π ≠ 0 → π ∈ P.feasibleSet) ∧
      0 < lam ∧
      discreteKLDiv p (P.gibbsDist hC lam) = 0 ∧
      (∑ π, p π * Real.log (p π)) + lam⁻¹ * (∑ π, p π * P.obj π) +
          Real.log (P.gibbsPartition hC lam) - P.optVal hC = -2 ∧
      discreteKLDiv p (P.gibbsDist hC lam) ≠
        (∑ π, p π * Real.log (p π)) + lam⁻¹ * (∑ π, p π * P.obj π) +
          Real.log (P.gibbsPartition hC lam) - P.optVal hC := by
  intro P hC lam p
  have hp : IsProbDist p := P.isProbDist_gibbsDist hC lam
  have hsupp : ∀ π, p π ≠ 0 → π ∈ P.feasibleSet := fun π hne ↦ by
    by_contra hnot
    exact hne (P.gibbsDist_of_not_mem hC lam hnot)
  have hlam : (0 : ℝ) < lam := by norm_num [lam]
  have hkl0 : discreteKLDiv p (P.gibbsDist hC lam) = 0 := discreteKLDiv_self p
  have hrepaired := P.discreteKLDiv_gibbsDist hC hlam hp hsupp
  rw [hkl0, tsptwDilemmaInstance_optVal] at hrepaired
  have hopt : P.optVal hC = 4 := tsptwDilemmaInstance_optVal
  have hZ : P.gibbsPartition hC lam = 1 := tsptwDilemmaInstance_gibbsPartition lam
  have hlogZ : Real.log (P.gibbsPartition hC lam) = 0 := by rw [hZ, Real.log_one]
  have hrhs : (∑ π, p π * Real.log (p π)) + lam⁻¹ * (∑ π, p π * P.obj π) +
      Real.log (P.gibbsPartition hC lam) - P.optVal hC = -2 := by
    rw [hopt]
    have hlam2 : lam = 2 := rfl
    linarith
  refine ⟨hp, hsupp, hlam, hkl0, hrhs, ?_⟩
  rw [hkl0, hrhs]
  norm_num

end Papers.arxiv_2505_17938

end
