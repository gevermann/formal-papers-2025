module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay V. Vazirani, "Arctic Auctions, Linear
   Fisher Markets, and Rational Convex Programs", arXiv:2511.21637,
   https://arxiv.org/abs/2511.21637. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_21637.MarginalCost
public import Papers.arxiv_2511_21637.RunningTime
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Intended-Domain Non-Vacuity Witnesses

Provides explicit non-degenerate `2`-buyer, `2`-good intended-domain witnesses confirming joint
satisfiability and non-vacuity of the main definitions and theorems across Sections 2–6 of
Vazirani (arXiv:2511.21637), exercising both active-spending (`α_i > 1`, `s_i = 0`) and
money-returning (`α_i ≤ 1`, `s_i > 0`) buyer regimes simultaneously:

* `nonvacuity_arctic_equilibrium`: `2 × 2` non-degenerate Arctic Auction with explicit KKT point,
  equilibrium `(x, s, p)`, and valid `AlgRun` terminating at equilibrium.
* `nonvacuity_marginal_cost`: `2 × 2` non-degenerate rational marginal-cost Fisher market with
  explicit greedy KKT solution, market solution, zero seller profit, and polynomial bit-size.
-/

public section

namespace Papers.arxiv_2511_21637

/-- Non-degenerate `2 × 2` rational Arctic Auction (`m = ![2, 3]`, `u₀ = ![4, 1]`, `u₁ = ![1, 1]`)
whose unique equilibrium `p = ![2, 1]` exercises both `α₀ = 2 > 1` (`s₀ = 0`) and `α₁ = 1`
(`s₁ = 2 > 0`) simultaneously. -/
def exampleRatAuction : RatArcticAuction (Fin 2) (Fin 2) where
  budget := ![2, 3]
  utility := fun i => match i with
    | 0 => ![4, 1]
    | 1 => ![1, 1]
  budget_nonneg := fun i => by fin_cases i <;> norm_num
  utility_nonneg := fun i j => by fin_cases i <;> fin_cases j <;> norm_num

theorem exampleRatAuction_isNonDegenerate :
    exampleRatAuction.toArcticAuction.IsNonDegenerate :=
  ⟨fun i => by fin_cases i <;> norm_num [exampleRatAuction],
   fun i => by fin_cases i <;> exact ⟨0, by norm_num [exampleRatAuction]⟩,
   fun j => by fin_cases j <;> exact ⟨0, by norm_num [exampleRatAuction]⟩⟩

/-- Joint non-vacuity witness for **Definitions 1–3**, **Lemmas 1–2**, **Theorems 1–4**:
on the `2 × 2` non-degenerate market `exampleRatAuction`, `(x = ![![1, 0], ![0, 1]], s = ![0, 2],
p = ![2, 1], λ = 1)` satisfies `IsArcticKKT`, `IsEquilibrium`, and `SatisfiesEquilibriumFacts`,
and Algorithm 1 admits a terminating `AlgRun` with explicit polynomial phase bound. -/
theorem nonvacuity_arctic_equilibrium :
    let M := exampleRatAuction.toArcticAuction
    let x : Fin 2 → Fin 2 → ℝ := fun i => match i with
      | 0 => ![1, 0]
      | 1 => ![0, 1]
    let s : Fin 2 → ℝ := ![0, 2]
    let p : Fin 2 → ℝ := ![2, 1]
    M.IsNonDegenerate ∧
    M.IsArcticKKT x s p 1 ∧
    M.IsEquilibrium x s p ∧
    M.SatisfiesEquilibriumFacts x s p ∧
    (∃ K, Nonempty (AlgRun exampleRatAuction_isNonDegenerate ⟨0⟩ ⟨0⟩ K)) := by
  intro M x s p
  have hnd := exampleRatAuction_isNonDegenerate
  have hU0 : M.totalUtility x s 0 = 4 := by
    rw [ArcticAuction.totalUtility_eq_sum, Fin.sum_univ_two]
    norm_num [M, exampleRatAuction, x, s]
  have hU1 : M.totalUtility x s 1 = 3 := by
    rw [ArcticAuction.totalUtility_eq_sum, Fin.sum_univ_two]
    norm_num [M, exampleRatAuction, x, s]
  have hkkt : M.IsArcticKKT x s p 1 := by
    refine ⟨⟨⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num [x],
      fun i => by fin_cases i <;> norm_num [s],
      fun j => by fin_cases j <;> rw [Fin.sum_univ_two] <;> norm_num [x]⟩,
      fun i => by match i with | 0 => linarith [hU0] | 1 => linarith [hU1]⟩,
      fun j => by fin_cases j <;> norm_num [p],
      fun j _ => by fin_cases j <;> rw [Fin.sum_univ_two] <;> norm_num [x],
      le_rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro i j
      match i, j with
      | 0, 0 => rw [hU0]; norm_num [M, exampleRatAuction, p]
      | 0, 1 => rw [hU0]; norm_num [M, exampleRatAuction, p]
      | 1, 0 => rw [hU1]; norm_num [M, exampleRatAuction, p]
      | 1, 1 => rw [hU1]; norm_num [M, exampleRatAuction, p]
    · intro i j hxij
      match i, j with
      | 0, 0 => rw [hU0]; norm_num [M, exampleRatAuction, p]
      | 0, 1 => norm_num [x] at hxij
      | 1, 0 => norm_num [x] at hxij
      | 1, 1 => rw [hU1]; norm_num [M, exampleRatAuction, p]
    · intro i
      match i with
      | 0 => rw [hU0]; norm_num [M, exampleRatAuction]
      | 1 => rw [hU1]; norm_num [M, exampleRatAuction]
    · intro i hsi
      match i with
      | 0 => norm_num [s] at hsi
      | 1 => rw [hU1]; norm_num [M, exampleRatAuction]
  have heq : M.IsEquilibrium x s p := hkkt.isEquilibrium hnd.budget_pos hnd.good_desired
  have hfacts : M.SatisfiesEquilibriumFacts x s p := heq.facts hnd.budget_pos
  obtain ⟨K, run, _, _⟩ := alg_running_time_rat exampleRatAuction hnd ⟨0⟩ ⟨0⟩
  exact ⟨hnd, hkkt, heq, hfacts, K, ⟨run⟩⟩

/-- Non-degenerate `2 × 2` rational marginal-cost Fisher market with `cost = ![2, 2]`: buyer `0`
has `α₀(d) = 2 > 1` (spends full budget `2` on good `0`), while buyer `1` has `α₁(d) = 1/2 < 1`
(receives full budget `3` returned). -/
def exampleRatCostMarket : RatMarginalCostMarket (Fin 2) (Fin 2) where
  auction := exampleRatAuction
  cost := ![2, 2]
  cost_pos := fun j => by fin_cases j <;> norm_num

/-- Joint non-vacuity witness for **Definition 6** and **Theorems 5–6**: `exampleRatCostMarket`
satisfies all hypotheses of `exists_optimal_solution` and `costConvexProgram_isRCP`, producing a
concrete rational KKT market solution with zero seller profit and polynomial bit-size. -/
theorem nonvacuity_marginal_cost :
    ∃ sol : CostRatSolution (Fin 2) (Fin 2),
      exampleRatCostMarket.toReal.IsCostKKT
        (fun i j => (sol.x i j : ℝ)) (fun i => (sol.s i : ℝ))
        (fun j => (sol.p j : ℝ)) (sol.lam : ℝ) ∧
      exampleRatCostMarket.toReal.IsMarginalCostSolution
        (fun i j => (sol.x i j : ℝ)) (fun i => (sol.s i : ℝ))
        (fun j => (sol.p j : ℝ)) ∧
      exampleRatCostMarket.toReal.sellerProfit
        (fun i j => (sol.x i j : ℝ)) (fun i => (sol.s i : ℝ)) = 0 ∧
      sol.bitSize ≤ 4 * (exampleRatCostMarket.inputBitSize + 1) ^ 2 := by
  obtain ⟨sol, hkkt, _, hsol, hprof, hsz⟩ :=
    costConvexProgram_isRCP exampleRatCostMarket
      (fun i => by fin_cases i <;> norm_num [exampleRatCostMarket, exampleRatAuction])
  exact ⟨sol, hkkt, hsol, hprof, hsz⟩

end Papers.arxiv_2511_21637
