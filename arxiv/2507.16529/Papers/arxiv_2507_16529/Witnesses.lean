module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valentinian Lungu, Joni Shaska, Ioannis Kontoyiannis, and Urbashi Mitra, "Bayesian causal
discovery: Posterior concentration and optimal detection", arXiv:2507.16529,
https://arxiv.org/abs/2507.16529. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_16529/README.md. -/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2507_16529.BinaryCase
public import Papers.arxiv_2507_16529.EdgeDetection
public import Papers.arxiv_2507_16529.GeneralCase

import Mathlib.Probability.Independence.InfinitePi

/-!
# Unconditional Non-Degenerate Joint-Hypothesis Witnesses

Canonical i.i.d. Gaussian structural equation model (SEM) process measure on
`ℕ → EuclideanSpace ℝ (Fin d)` and unconditional non-degenerate joint-hypothesis witness
theorems on `Fin 3` (`exampleMaximalDAG3` and `exampleNonMaximalDAG3`) instantiating the main
posterior concentration and optimal edge detection results under standard Lean axioms.

## Main declarations

- **Canonical SEM process measure**: `semProcessMeasure`, `semProcessMeasure_def`,
  `isProbabilityMeasure_semProcessMeasure`, `iIndepFun_eval_semProcessMeasure`,
  `hasLaw_eval_semProcessMeasure`.
- **Three-node joint-hypothesis witnesses**: `witness_theorem1_binary_concentration`,
  `witness_theorem2_maximal_concentration`, `witness_theorem3_non_maximal_concentration`,
  `witness_proposition3_optimal_detector`.
-/

public section

namespace Papers.arxiv_2507_16529

noncomputable section

open Digraph Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators CausalDAG Matrix Topology

/-! ### 1. Canonical i.i.d. Gaussian SEM Process Measure -/

section ProcessMeasure

/-- The canonical i.i.d. product probability measure on `ℕ → EuclideanSpace ℝ (Fin d)` with
coordinate marginals `semLaw A σ`. -/
@[expose] def semProcessMeasure {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    Measure (ℕ → EuclideanSpace ℝ (Fin d)) :=
  Measure.infinitePi fun _ : ℕ ↦ semLaw A σ

/-- Definitional equality for `semProcessMeasure`. -/
lemma semProcessMeasure_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    semProcessMeasure A σ = Measure.infinitePi fun _ : ℕ ↦ semLaw A σ := rfl

private lemma isProbabilityMeasure_semLaw {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    IsProbabilityMeasure (semLaw A σ) := by
  rw [semLaw_def]
  infer_instance

/-- `semProcessMeasure A σ` is a probability measure for every matrix `A` and scale `σ`. -/
theorem isProbabilityMeasure_semProcessMeasure {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    IsProbabilityMeasure (semProcessMeasure A σ) := by
  have : ∀ _ : ℕ, IsProbabilityMeasure (semLaw A σ) := fun _ ↦ isProbabilityMeasure_semLaw A σ
  rw [semProcessMeasure_def]
  infer_instance

/-- The coordinate projections `ω ↦ ω i` are mutually independent under `semProcessMeasure A σ`.
-/
theorem iIndepFun_eval_semProcessMeasure {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    iIndepFun (fun (i : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin d)) ↦ ω i)
      (semProcessMeasure A σ) :=
  @ProbabilityTheory.iIndepFun_infinitePi ℕ (fun _ ↦ EuclideanSpace ℝ (Fin d)) _
    (fun _ ↦ EuclideanSpace ℝ (Fin d)) _ (fun _ ↦ semLaw A σ)
    (fun _ ↦ isProbabilityMeasure_semLaw A σ) (fun _ ↦ id) fun _ ↦ measurable_id

/-- Each coordinate projection `ω ↦ ω i` has law `semLaw A σ` under `semProcessMeasure A σ`. -/
theorem hasLaw_eval_semProcessMeasure {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) (i : ℕ) :
    HasLaw (fun ω : ℕ → EuclideanSpace ℝ (Fin d) ↦ ω i) (semLaw A σ)
      (semProcessMeasure A σ) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ semLaw A σ)
    (hμ := fun _ ↦ isProbabilityMeasure_semLaw A σ) i).hasLaw

end ProcessMeasure

/-! ### 2. Three-Node Unconditional Joint-Hypothesis Witnesses -/

section Witnesses

/-- Unconditional joint-hypothesis witness on `Fin 3` (`exampleMaximalDAG3`, `σ = 1`) for
binary-SEM posterior concentration (`binaryPosterior_concentrates_ae_of_hasLaw`). -/
theorem witness_theorem1_binary_concentration :
    ∃ C > 0, ∀ᵐ ω ∂semProcessMeasure exampleMaximalDAG3.adjMatrix 1, ∀ᶠ n : ℕ in atTop,
      1 - Real.exp (-(n : ℝ) / 2 + C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) ≤
        binaryPosterior exampleMaximalDAG3 1 (fun i : Fin n ↦ ω i) ∧
      binaryPosterior exampleMaximalDAG3 1 (fun i : Fin n ↦ ω i) ≤
        1 - Real.exp (-(n : ℝ) / 2 - C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
  binaryPosterior_concentrates_ae_of_hasLaw (by decide) exampleMaximalDAG3 zero_lt_one
    (X := fun (i : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin 3)) ↦ ω i)
    (iIndepFun_eval_semProcessMeasure exampleMaximalDAG3.adjMatrix 1)
    (hasLaw_eval_semProcessMeasure exampleMaximalDAG3.adjMatrix 1)

/-- Unconditional joint-hypothesis witness on `Fin 3` (`exampleMaximalDAG3`,
`exampleMaximalWeights3`, `σ = 1`, `σw = 1`) for maximal-model posterior concentration
(`maximal_posterior_concentrates_ae`). -/
theorem witness_theorem2_maximal_concentration :
    let A_star := exampleMaximalDAG3.semMatrix exampleMaximalWeights3
    let D_min : ℝ := sInf ((fun D : CausalDAG 3 ↦
      (InformationTheory.klDiv (semLaw A_star 1)
        (semLaw (limitSemMatrix D A_star 1) 1)).toReal) ''
      {D | D ≠ exampleMaximalDAG3})
    0 < D_min ∧ ∃ C > 0, ∀ᵐ ω ∂semProcessMeasure A_star 1, ∀ᶠ n : ℕ in atTop,
      1 - Real.exp (-(n : ℝ) * D_min +
          C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) ≤
        semPosterior exampleMaximalDAG3 1 1 (fun i : Fin n ↦ ω i) ∧
      semPosterior exampleMaximalDAG3 1 1 (fun i : Fin n ↦ ω i) ≤
        1 - Real.exp (-(n : ℝ) * D_min -
          C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
  maximal_posterior_concentrates_ae (by decide) exampleMaximalDAG3_isMaximal
    zero_lt_one zero_lt_one exampleMaximalDAG3_isCausallyMinimal
    (X := fun (i : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin 3)) ↦ ω i)
    (iIndepFun_eval_semProcessMeasure (exampleMaximalDAG3.semMatrix exampleMaximalWeights3) 1)
    (hasLaw_eval_semProcessMeasure (exampleMaximalDAG3.semMatrix exampleMaximalWeights3) 1)

/-- Unconditional joint-hypothesis witness on `Fin 3` (`exampleNonMaximalDAG3`,
`exampleNonMaximalWeights3`, `σ = 1`, `σw = 1`) for non-maximal-model posterior consistency and
`1 / √n` lower rate (`non_maximal_posterior_consistency_and_lower_rate_ae`). -/
theorem witness_theorem3_non_maximal_concentration :
    let A_star := exampleNonMaximalDAG3.semMatrix exampleNonMaximalWeights3
    (∀ᵐ ω ∂semProcessMeasure A_star 1, Tendsto (fun n : ℕ ↦
      semPosterior exampleNonMaximalDAG3 1 1 (fun i : Fin n ↦ ω i)) atTop (𝓝 1)) ∧
    (∃ κ > 0, (∀ ε > 0, ∀ᵐ ω ∂semProcessMeasure A_star 1, ∀ᶠ n : ℕ in atTop,
        (κ - ε) / Real.sqrt (n : ℝ) ≤
          1 - semPosterior exampleNonMaximalDAG3 1 1 (fun i : Fin n ↦ ω i)) ∧
      (1 ≤ κ → ∀ ε > 0, ∀ᵐ ω ∂semProcessMeasure A_star 1, ∀ᶠ n : ℕ in atTop,
        (1 - ε) / Real.sqrt (n : ℝ) ≤
          1 - semPosterior exampleNonMaximalDAG3 1 1 (fun i : Fin n ↦ ω i))) :=
  non_maximal_posterior_consistency_and_lower_rate_ae exampleNonMaximalDAG3_not_isMaximal
    zero_lt_one zero_lt_one exampleNonMaximalDAG3_isCausallyMinimal
    (X := fun (i : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin 3)) ↦ ω i)
    (iIndepFun_eval_semProcessMeasure
      (exampleNonMaximalDAG3.semMatrix exampleNonMaximalWeights3) 1)
    (hasLaw_eval_semProcessMeasure
      (exampleNonMaximalDAG3.semMatrix exampleNonMaximalWeights3) 1)

/-- Unconditional joint-hypothesis witness on `Fin 3` (`(i, j) = (1, 0)`, `n = 2`, `σ = 1`,
`σw = 1`, `γ = 1`, nonzero sample `xs`) for optimal edge detection
(`optimalDetector_iff_posteriorEdgeAbsentProb`). -/
theorem witness_proposition3_optimal_detector :
    let xs : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![1, 2, -1], WithLp.toLp 2 ![-1, 1, 3]]
    let γ' := (priorAltEdgeWeight 3 1 0 * priorEdgeAbsentProb 3 1 0) /
      (priorNullEdgeWeight 3 1 0 * priorEdgePresentProb 3 1 0) * 1
    nullEdgeMixtureDensity 1 1 (1 : Fin 3) (0 : Fin 3) xs /
        altEdgeMixtureDensity 1 1 (1 : Fin 3) (0 : Fin 3) xs ≥
      (priorAltEdgeWeight 3 1 0 / priorNullEdgeWeight 3 1 0) * 1 ↔
      posteriorEdgeAbsentProb 1 1 (1 : Fin 3) (0 : Fin 3) xs ≥ γ' / (1 + γ') :=
  optimalDetector_iff_posteriorEdgeAbsentProb (d := 3) (n := 2)
    (i := 1) (j := 0) (by decide) zero_lt_one zero_lt_one zero_le_one
    ![WithLp.toLp 2 ![1, 2, -1], WithLp.toLp 2 ![-1, 1, 3]]

end Witnesses

end

end Papers.arxiv_2507_16529
