module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Bohac, "Bias-Class Discrimination
   of Universal QRAM Boolean Memories", arXiv:2512.17503, https://arxiv.org/abs/2512.17503.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Papers.arxiv_2512_17503.Discrimination
public import Papers.arxiv_2512_17503.Ensemble
public import Papers.arxiv_2512_17503.Model
public import Papers.arxiv_2512_17503.MultiQuery

/-!
# Concrete Intended-Domain Non-Vacuity Witnesses

Non-degenerate concrete instantiations (`n = 2` address qubits, `N = 4` addresses, weights
`m₀ = 2` vs. `m₁ = 3` and Deutsch--Jozsa `m₀ = 0` vs. `m₁ = 2`, `t = 3` queries) exercising all
headline theorems of `arXiv:2512.17503` jointly on intended-domain QRAM registers.
-/

public section

namespace Papers.arxiv_2512_17503

open Matrix Cslib.Quantum

/-- Non-degenerate 2-qubit (`N = 4`) joint-hypothesis witness exercising single-query reduction,
two-eigenspace ensemble structure, optimal binary Helstrom discrimination (`m₀ = 2` balanced vs.
`m₁ = 3` biased with `p₁ = 3/4`, `μ₁² = 1/4`, `Δ = 1/4`, `P_succ = 5/8`), Hadamard circuit
equivalence, and `t = 3` separable multi-query error `P_err(3) = 27 / 128`. -/
theorem twoQubit_bias_discrimination_witness :
    let α := Fin 2 → Bool
    let f₀ : α → Bool := fun a ↦ a 0
    let f₁ : α → Bool := fun a ↦ a 0 || a 1
    f₀ ∈ exactWeightClass α 2 ∧
      f₁ ∈ exactWeightClass α 3 ∧
      uqramApply α (prodState (plusState α) (prodState minusState (truthTableState f₁))) =
        prodState (addressState f₁) (prodState minusState (truthTableState f₁)) ∧
      traceDistance (ensembleState α 2) (ensembleState α 3) = 1 / 4 ∧
      (1 / 2 : ℝ) * ((optimalBiasPOVM α 2 3).densityProb (ensembleState α 2) false +
        (optimalBiasPOVM α 2 3).densityProb (ensembleState α 3) true) = 5 / 8 ∧
      hadamardZeroTestPOVM 2 = plusPerpPOVM α ∧
      countDecisionError 3 (lambdaPlus 4 2) (lambdaPlus 4 3)
        (lrtDecide 3 (lambdaPlus 4 2) (lambdaPlus 4 3)) = 27 / 128 := by
  intro α f₀ f₁
  have hcard : Fintype.card α = 4 := by decide
  have hf₀ : f₀ ∈ exactWeightClass α 2 := by
    rw [mem_exactWeightClass]
    decide
  have hf₁ : f₁ ∈ exactWeightClass α 3 := by
    rw [mem_exactWeightClass]
    decide
  have hN : 2 ≤ Fintype.card α := by omega
  have hμ₀ : lambdaPlus 4 2 = 0 := by
    rw [lambdaPlus_eq_formula]
    norm_num
  have hμ₁ : lambdaPlus 4 3 = 1 / 4 := by
    rw [lambdaPlus_eq_formula]
    norm_num
  have hΔ : biasDelta 4 2 3 = 1 / 4 := by
    rw [biasDelta_eq_abs_sub, hμ₀, hμ₁]
    norm_num
  refine ⟨hf₀, hf₁, uqram_phase_oracle_reduction α f₁, ?_, ?_,
    hadamardZeroTestPOVM_eq_plusPerpPOVM 2, ?_⟩
  · rw [traceDistance_ensembleState hN (by omega) (by omega), hcard, hΔ]
  · rw [optimalBiasPOVM_success_prob hN (by omega) (by omega), hcard, hΔ]
    norm_num
  · have hq₁ : lambdaPlus 4 3 ∈ Set.Icc (0 : ℝ) 1 := by rw [hμ₁]; constructor <;> norm_num
    rw [hμ₀]
    have herr := (smallGap_lrt_and_error 3 hq₁).1
    rw [herr, hμ₁]
    norm_num

/-- Non-degenerate 2-qubit (`N = 4`) Deutsch--Jozsa witness (`m₀ = 0` constant vs. `m₁ = 2`
balanced): `D(ρ₀, ρ_{1/2}) = 1`, `P_succ = 1`, and `t = 1` multi-query error `P_err(1) = 0`. -/
theorem twoQubit_deutschJozsa_witness :
    let α := Fin 2 → Bool
    traceDistance (ensembleState α 0) (ensembleState α 2) = 1 ∧
      (1 / 2 : ℝ) * ((optimalBiasPOVM α 0 2).densityProb (ensembleState α 0) false +
        (optimalBiasPOVM α 0 2).densityProb (ensembleState α 2) true) = 1 ∧
      countDecisionError 1 (lambdaPlus 4 0) (lambdaPlus 4 2)
        (lrtDecide 1 (lambdaPlus 4 0) (lambdaPlus 4 2)) = 0 := by
  intro α
  have hcard : Fintype.card α = 4 := by decide
  have hdj := deutschJozsa_special_case (α := α) (by omega) ⟨2, by omega⟩
  have hdiv : Fintype.card α / 2 = 2 := by omega
  rw [hdiv] at hdj
  have hμ₀ : lambdaPlus 4 0 = 1 := lambdaPlus_zero 4
  have hμ₁ : lambdaPlus 4 2 = 0 := by rw [lambdaPlus_eq_formula]; norm_num
  refine ⟨hdj.2.1, hdj.2.2, ?_⟩
  rw [hμ₀, hμ₁]
  exact countDecisionError_lrtDecide_eq_zero_of_disjoint (by omega) (by norm_num) (by norm_num)
    (Or.inr ⟨rfl, rfl⟩)

end Papers.arxiv_2512_17503
