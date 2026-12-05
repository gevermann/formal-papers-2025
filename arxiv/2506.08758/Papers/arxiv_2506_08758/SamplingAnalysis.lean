module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Boresta, Alberto De Santis, Stefano
   Lucidi, "On the Batch Size Selection in Stochastic Gradient Methods Using No-Replacement
   Sampling", arXiv:2506.08758, https://arxiv.org/abs/2506.08758. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08758.Problem
public import Mathlib.Probability.UniformOn

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Data.Sym.Card

/-!
# Statistical Analysis of Gradient Batch Estimators With and Without Replacement

This module formalizes the expectation, variance, batch-size selection, and variance-comparison
results of Sections 2.1 and 2.2 of Boresta, De Santis, and Lucidi, *On the Batch Size Selection in
Stochastic Gradient Methods Using No-Replacement Sampling* (`arXiv:2506.08758`), over a real Hilbert
space `E`:

1. **Discrete sampling probability spaces and batch gradient variances**:
   - `replTupleMeasure` (`uniformOn` over ordered tuples `Fin b → Fin N`), `replMultisetMeasure`
     (`uniformOn` over unordered multisets `Sym (Fin N) b`), and `noReplMeasure` (`uniformOn`
     over `b`-subsets `(Finset.univ : Finset (Fin N)).powersetCard b`), together with probability
     measure theorems `isProbabilityMeasure_replTupleMeasure`,
     `isProbabilityMeasure_replMultisetMeasure`, and `isProbabilityMeasure_noReplMeasure`.
   - Explicit batch gradient variances `replTupleBatchVariance`, `replMultisetBatchVariance`,
     and `noReplBatchVariance` with their Bochner integral equivalences
     `replTupleBatchVariance_eq_integral`, `replMultisetBatchVariance_eq_integral`, and
     `noReplBatchVariance_eq_integral`.
2. **Sampling with replacement (Section 2.1)**:
   - Sequential i.i.d. tuple sampling: unbiasedness (`prop1_expectation_tuple`,
     `prop1_integral_tuple`) and exact variance `componentGradVar N f x / N_S`
     (`prop1_variance_tuple`, `prop1_integral_variance_tuple`).
   - Uniform multiset (combination with repetition) sampling: unbiasedness
     (`prop1_expectation_multiset`, `prop1_integral_multiset`), exact variance
     `(componentGradVar N f x / N_S) * ((N + N_S) / (N + 1))` (`prop1_variance_multiset`,
     `prop1_integral_variance_multiset`), strict inflation over `componentGradVar N f x / N_S` for
     `2 ≤ N`, `2 ≤ N_S` (`prop1_multiset_variance_gt_claimed`), and concrete counterexample
     `prop1_multiset_counterexample` on `EuclideanSpace ℝ (Fin 1)` with `N = 2`, `N_S = 2`.
   - Batch-size selection: equivalence `repl_varianceBound_iff`, unbounded batch-size growth
     `repl_batchSize_tendsto_atTop` under summable variance tolerances, and the feasibility barrier
     `repl_multiset_varianceBound_infeasible` for unordered multiset sampling.
3. **Sampling without replacement (Section 2.2)**:
   - Double-sum incidence identity `noRepl_double_sum_eq`, average pairwise batch covariance
     `noReplAvgPairCov`, covariance decomposition `noReplBatchVariance_eq_add_cov`, exact
     covariance evaluation `noReplAvgPairCov_eq`, unbiasedness (`prop2_expectation`,
     `prop2_integral`), exact finite-population-corrected variance (`prop2_variance`,
     `prop2_integral_variance`), batch-size bound `noRepl_varianceBound_iff` and strict population
     cap `noRepl_batchSize_bound_lt`, and strict variance reduction over both with-replacement
     schemes (`prop2_variance_lt_repl_tuple`, `prop2_variance_lt_repl_multiset`).

## Main declarations

* `Papers.arxiv_2506_08758.instMeasurableSpaceSym`,
  `Papers.arxiv_2506_08758.replTupleMeasure`, `Papers.arxiv_2506_08758.replTupleMeasure_def`,
  `Papers.arxiv_2506_08758.replMultisetMeasure`,
  `Papers.arxiv_2506_08758.replMultisetMeasure_def`, `Papers.arxiv_2506_08758.noReplMeasure`,
  `Papers.arxiv_2506_08758.noReplMeasure_def`,
  `Papers.arxiv_2506_08758.isProbabilityMeasure_replTupleMeasure`,
  `Papers.arxiv_2506_08758.isProbabilityMeasure_replMultisetMeasure`,
  `Papers.arxiv_2506_08758.isProbabilityMeasure_noReplMeasure`.
* `Papers.arxiv_2506_08758.replTupleBatchVariance`,
  `Papers.arxiv_2506_08758.replTupleBatchVariance_def`,
  `Papers.arxiv_2506_08758.replTupleBatchVariance_nonneg`,
  `Papers.arxiv_2506_08758.replTupleBatchVariance_zero_batch`,
  `Papers.arxiv_2506_08758.replTupleBatchVariance_eq_integral`,
  `Papers.arxiv_2506_08758.replMultisetBatchVariance`,
  `Papers.arxiv_2506_08758.replMultisetBatchVariance_def`,
  `Papers.arxiv_2506_08758.replMultisetBatchVariance_nonneg`,
  `Papers.arxiv_2506_08758.replMultisetBatchVariance_zero_batch`,
  `Papers.arxiv_2506_08758.replMultisetBatchVariance_eq_integral`,
  `Papers.arxiv_2506_08758.noReplBatchVariance`,
  `Papers.arxiv_2506_08758.noReplBatchVariance_def`,
  `Papers.arxiv_2506_08758.noReplBatchVariance_nonneg`,
  `Papers.arxiv_2506_08758.noReplBatchVariance_zero_batch`,
  `Papers.arxiv_2506_08758.noReplBatchVariance_one`,
  `Papers.arxiv_2506_08758.noReplBatchVariance_self`,
  `Papers.arxiv_2506_08758.noReplBatchVariance_eq_integral`.
* `Papers.arxiv_2506_08758.prop1_expectation_tuple`,
  `Papers.arxiv_2506_08758.prop1_integral_tuple`,
  `Papers.arxiv_2506_08758.prop1_variance_tuple`,
  `Papers.arxiv_2506_08758.prop1_integral_variance_tuple`,
  `Papers.arxiv_2506_08758.prop1_expectation_multiset`,
  `Papers.arxiv_2506_08758.prop1_integral_multiset`,
  `Papers.arxiv_2506_08758.prop1_variance_multiset`,
  `Papers.arxiv_2506_08758.prop1_integral_variance_multiset`,
  `Papers.arxiv_2506_08758.prop1_multiset_variance_gt_claimed`,
  `Papers.arxiv_2506_08758.prop1_multiset_counterexample`,
  `Papers.arxiv_2506_08758.repl_varianceBound_iff`,
  `Papers.arxiv_2506_08758.repl_batchSize_tendsto_atTop`,
  `Papers.arxiv_2506_08758.repl_multiset_varianceBound_infeasible`.
* `Papers.arxiv_2506_08758.noRepl_double_sum_eq`,
  `Papers.arxiv_2506_08758.noReplAvgPairCov`, `Papers.arxiv_2506_08758.noReplAvgPairCov_def`,
  `Papers.arxiv_2506_08758.noReplAvgPairCov_zero_batch`,
  `Papers.arxiv_2506_08758.noReplAvgPairCov_one`,
  `Papers.arxiv_2506_08758.noReplBatchVariance_eq_add_cov`,
  `Papers.arxiv_2506_08758.noReplAvgPairCov_eq`,
  `Papers.arxiv_2506_08758.prop2_expectation`, `Papers.arxiv_2506_08758.prop2_integral`,
  `Papers.arxiv_2506_08758.prop2_variance`, `Papers.arxiv_2506_08758.prop2_integral_variance`,
  `Papers.arxiv_2506_08758.noRepl_varianceBound_iff`,
  `Papers.arxiv_2506_08758.noRepl_batchSize_bound_lt`,
  `Papers.arxiv_2506_08758.prop2_variance_lt_repl_tuple`,
  `Papers.arxiv_2506_08758.prop2_variance_lt_repl_multiset`.

## Source correspondence

* Section 2.1 of `arXiv:2506.08758` for tuple and multiset with-replacement sampling
  expectations, variances,
  and batch-size bounds.
* Section 2.2 of `arXiv:2506.08758` for without-replacement incidence identities,
  average batch covariance, expectation, finite-population-corrected variance, batch-size bounds,
  and variance comparisons.

## Formalization Notes

* In Equation of Proposition 1 of `arXiv:2506.08758`, the
  batch gradient variance for uniform sampling over the `Nat.choose (N + N_S - 1) N_S` unordered
  combinations with repetition (`Sym (Fin N) N_S`) is stated as `componentGradVar N f x / N_S`.
  While `componentGradVar N f x / N_S` holds for sequential i.i.d. ordered-tuple sampling over
  `Fin N_S → Fin N` (`prop1_variance_tuple`), uniform sampling over `Sym (Fin N) N_S` instead
  yields the exact multiplicity-weighted variance
  `(componentGradVar N f x / N_S) * ((N + N_S) / (N + 1))` (`prop1_variance_multiset`), which is
  strictly larger whenever `2 ≤ N`, `2 ≤ N_S`, and `0 < componentGradVar N f x`
  (`prop1_multiset_variance_gt_claimed`), as witnessed concretely on `EuclideanSpace ℝ (Fin 1)`
  with `N = 2` and `N_S = 2` (`prop1_multiset_counterexample`, giving `2 / 3` vs `1 / 2`).
-/

@[expose] public section

open Filter Finset InnerProductSpace MeasureTheory ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2506_08758

/-! ### Sampling probability measures and batch gradient variances -/

section SamplingMeasures

/-- Discrete measurable space on unordered `b`-multisets `Sym α b`. -/
instance instMeasurableSpaceSym {α : Type*} {b : ℕ} : MeasurableSpace (Sym α b) :=
  ⊤

/-- Uniform probability measure over ordered `b`-tuples `Fin b → Fin N` corresponding to
sequential sampling with replacement. -/
noncomputable def replTupleMeasure (N b : ℕ) : Measure (Fin b → Fin N) :=
  ProbabilityTheory.uniformOn (Set.univ : Set (Fin b → Fin N))

/-- Definitional expansion of `replTupleMeasure`. -/
theorem replTupleMeasure_def (N b : ℕ) :
    replTupleMeasure N b = ProbabilityTheory.uniformOn (Set.univ : Set (Fin b → Fin N)) :=
  rfl

/-- Uniform probability measure over unordered `b`-multisets `Sym (Fin N) b` corresponding to
sampling combinations with repetition. -/
noncomputable def replMultisetMeasure (N b : ℕ) : Measure (Sym (Fin N) b) :=
  ProbabilityTheory.uniformOn (Set.univ : Set (Sym (Fin N) b))

/-- Definitional expansion of `replMultisetMeasure`. -/
theorem replMultisetMeasure_def (N b : ℕ) :
    replMultisetMeasure N b = ProbabilityTheory.uniformOn (Set.univ : Set (Sym (Fin N) b)) :=
  rfl

/-- Uniform probability measure over `b`-element subsets of `Fin N` corresponding to sampling
without replacement. -/
noncomputable def noReplMeasure (N b : ℕ) : Measure (Finset (Fin N)) :=
  ProbabilityTheory.uniformOn
    ((Finset.univ : Finset (Fin N)).powersetCard b : Set (Finset (Fin N)))

/-- Definitional expansion of `noReplMeasure`. -/
theorem noReplMeasure_def (N b : ℕ) :
    noReplMeasure N b =
      ProbabilityTheory.uniformOn
        ((Finset.univ : Finset (Fin N)).powersetCard b : Set (Finset (Fin N))) :=
  rfl

private lemma replTupleMeasure_eq_piFinset (N b : ℕ) :
    replTupleMeasure N b =
      ProbabilityTheory.uniformOn
        (Fintype.piFinset (fun _ : Fin b ↦ (Finset.univ : Finset (Fin N))) :
          Set (Fin b → Fin N)) := by
  rw [replTupleMeasure_def, Fintype.piFinset_univ, Finset.coe_univ]

private lemma replMultisetMeasure_eq_sym (N b : ℕ) :
    replMultisetMeasure N b =
      ProbabilityTheory.uniformOn ((Finset.univ : Finset (Fin N)).sym b : Set (Sym (Fin N) b)) := by
  rw [replMultisetMeasure_def, Finset.sym_univ, Finset.coe_univ]

/-- For `1 ≤ N`, `replTupleMeasure N b` is a probability measure. -/
theorem isProbabilityMeasure_replTupleMeasure {N : ℕ} (hN : 1 ≤ N) (b : ℕ) :
    IsProbabilityMeasure (replTupleMeasure N b) := by
  rw [replTupleMeasure_eq_piFinset]
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn_piFinset
    (by simpa using hN) b

/-- For `1 ≤ N`, `replMultisetMeasure N b` is a probability measure. -/
theorem isProbabilityMeasure_replMultisetMeasure {N : ℕ} (hN : 1 ≤ N) (b : ℕ) :
    IsProbabilityMeasure (replMultisetMeasure N b) := by
  rw [replMultisetMeasure_eq_sym]
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn_sym
    (b := b) (by simpa using hN)

/-- For `b ≤ N`, `noReplMeasure N b` is a probability measure. -/
theorem isProbabilityMeasure_noReplMeasure {N b : ℕ} (hb : b ≤ N) :
    IsProbabilityMeasure (noReplMeasure N b) := by
  rw [noReplMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn_powersetCard
    (by simpa using hb)

end SamplingMeasures

section BatchVariances

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Batch gradient variance under uniform ordered-tuple sampling with replacement over
`Fin N_S → Fin N`. -/
noncomputable def replTupleBatchVariance (N : ℕ) (f : Fin N → E → ℝ) (N_S : ℕ) (x : E) : ℝ :=
  ((N : ℝ) ^ N_S)⁻¹ *
    ∑ τ : Fin N_S → Fin N, ‖replTupleBatchGrad f τ x - fullGrad N f x‖ ^ 2

/-- Definitional expansion of `replTupleBatchVariance`. -/
theorem replTupleBatchVariance_def (N : ℕ) (f : Fin N → E → ℝ) (N_S : ℕ) (x : E) :
    replTupleBatchVariance N f N_S x =
      ((N : ℝ) ^ N_S)⁻¹ *
        ∑ τ : Fin N_S → Fin N, ‖replTupleBatchGrad f τ x - fullGrad N f x‖ ^ 2 :=
  rfl

/-- Nonnegativity of `replTupleBatchVariance`. -/
theorem replTupleBatchVariance_nonneg (N : ℕ) (f : Fin N → E → ℝ) (N_S : ℕ) (x : E) :
    0 ≤ replTupleBatchVariance N f N_S x := by
  rw [replTupleBatchVariance_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For batch size `0`, `replTupleBatchVariance` equals `‖fullGrad N f x‖ ^ 2`. -/
@[simp]
theorem replTupleBatchVariance_zero_batch (N : ℕ) (f : Fin N → E → ℝ) (x : E) :
    replTupleBatchVariance N f 0 x = ‖fullGrad N f x‖ ^ 2 := by
  simp [replTupleBatchVariance_def]

/-- Equivalence between `replTupleBatchVariance` and the Bochner integral of the squared
gradient deviation under `replTupleMeasure N N_S`. -/
theorem replTupleBatchVariance_eq_integral {N : ℕ} (hN : 1 ≤ N) (f : Fin N → E → ℝ)
    (N_S : ℕ) (x : E) :
    replTupleBatchVariance N f N_S x =
      ∫ τ, ‖replTupleBatchGrad f τ x - fullGrad N f x‖ ^ 2 ∂replTupleMeasure N N_S := by
  have hne : (Finset.univ : Finset (Fin N_S → Fin N)).Nonempty :=
    ⟨fun _ ↦ ⟨0, hN⟩, Finset.mem_univ _⟩
  rw [replTupleMeasure_def, ← Finset.coe_univ, ProbabilityTheory.integral_uniformOn_finset hne,
    smul_eq_mul, replTupleBatchVariance_def]
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

/-- Batch gradient variance under uniform unordered-multiset sampling (combinations with
repetition) over `Sym (Fin N) N_S`. -/
noncomputable def replMultisetBatchVariance (N : ℕ) (f : Fin N → E → ℝ) (N_S : ℕ)
    (x : E) : ℝ :=
  (Nat.choose (N + N_S - 1) N_S : ℝ)⁻¹ *
    ∑ m : Sym (Fin N) N_S, ‖replMultisetBatchGrad f m x - fullGrad N f x‖ ^ 2

/-- Definitional expansion of `replMultisetBatchVariance`. -/
theorem replMultisetBatchVariance_def (N : ℕ) (f : Fin N → E → ℝ) (N_S : ℕ) (x : E) :
    replMultisetBatchVariance N f N_S x =
      (Nat.choose (N + N_S - 1) N_S : ℝ)⁻¹ *
        ∑ m : Sym (Fin N) N_S, ‖replMultisetBatchGrad f m x - fullGrad N f x‖ ^ 2 :=
  rfl

/-- Nonnegativity of `replMultisetBatchVariance`. -/
theorem replMultisetBatchVariance_nonneg (N : ℕ) (f : Fin N → E → ℝ) (N_S : ℕ) (x : E) :
    0 ≤ replMultisetBatchVariance N f N_S x := by
  rw [replMultisetBatchVariance_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For batch size `0`, `replMultisetBatchVariance` equals `‖fullGrad N f x‖ ^ 2`. -/
@[simp]
theorem replMultisetBatchVariance_zero_batch (N : ℕ) (f : Fin N → E → ℝ) (x : E) :
    replMultisetBatchVariance N f 0 x = ‖fullGrad N f x‖ ^ 2 := by
  simp [replMultisetBatchVariance_def]

/-- Equivalence between `replMultisetBatchVariance` and the Bochner integral of the squared
gradient deviation under `replMultisetMeasure N N_S`. -/
theorem replMultisetBatchVariance_eq_integral {N : ℕ} (hN : 1 ≤ N) (f : Fin N → E → ℝ)
    (N_S : ℕ) (x : E) :
    replMultisetBatchVariance N f N_S x =
      ∫ m, ‖replMultisetBatchGrad f m x - fullGrad N f x‖ ^ 2 ∂replMultisetMeasure N N_S := by
  have hne : (Finset.univ : Finset (Sym (Fin N) N_S)).Nonempty :=
    ⟨Sym.replicate N_S ⟨0, hN⟩, Finset.mem_univ _⟩
  rw [replMultisetMeasure_def, ← Finset.coe_univ, ProbabilityTheory.integral_uniformOn_finset hne,
    Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin, smul_eq_mul,
    replMultisetBatchVariance_def]

/-- Batch gradient variance under uniform without-replacement sampling over `N_S`-subsets of
`Fin N`. -/
noncomputable def noReplBatchVariance (N : ℕ) (f : Fin N → E → ℝ) (N_S : ℕ) (x : E) : ℝ :=
  (Nat.choose N N_S : ℝ)⁻¹ *
    ∑ B ∈ (Finset.univ : Finset (Fin N)).powersetCard N_S,
      ‖batchGrad f B x - fullGrad N f x‖ ^ 2

/-- Definitional expansion of `noReplBatchVariance`. -/
theorem noReplBatchVariance_def (N : ℕ) (f : Fin N → E → ℝ) (N_S : ℕ) (x : E) :
    noReplBatchVariance N f N_S x =
      (Nat.choose N N_S : ℝ)⁻¹ *
        ∑ B ∈ (Finset.univ : Finset (Fin N)).powersetCard N_S,
          ‖batchGrad f B x - fullGrad N f x‖ ^ 2 :=
  rfl

/-- Nonnegativity of `noReplBatchVariance`. -/
theorem noReplBatchVariance_nonneg (N : ℕ) (f : Fin N → E → ℝ) (N_S : ℕ) (x : E) :
    0 ≤ noReplBatchVariance N f N_S x := by
  rw [noReplBatchVariance_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For batch size `0`, `noReplBatchVariance` equals `‖fullGrad N f x‖ ^ 2`. -/
@[simp]
theorem noReplBatchVariance_zero_batch (N : ℕ) (f : Fin N → E → ℝ) (x : E) :
    noReplBatchVariance N f 0 x = ‖fullGrad N f x‖ ^ 2 := by
  simp [noReplBatchVariance_def]

/-- For batch size `1`, `noReplBatchVariance` equals `componentGradVar N f x`. -/
@[simp]
theorem noReplBatchVariance_one (N : ℕ) (f : Fin N → E → ℝ) (x : E) :
    noReplBatchVariance N f 1 x = componentGradVar N f x := by
  rw [noReplBatchVariance_def, componentGradVar_def, Nat.choose_one_right,
    Finset.powersetCard_one, Finset.sum_map]
  simp [batchGrad_singleton]

/-- Full-batch without-replacement sampling (`N_S = N`) has zero variance. -/
@[simp]
theorem noReplBatchVariance_self (N : ℕ) (f : Fin N → E → ℝ) (x : E) :
    noReplBatchVariance N f N x = 0 := by
  have hpow : (Finset.univ : Finset (Fin N)).powersetCard N = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin N))
  rw [noReplBatchVariance_def, hpow]
  simp [batchGrad_univ]

/-- Equivalence between `noReplBatchVariance` and the Bochner integral of the squared gradient
deviation under `noReplMeasure N N_S`. -/
theorem noReplBatchVariance_eq_integral {N N_S : ℕ} (hNS : N_S ≤ N) (f : Fin N → E → ℝ)
    (x : E) :
    noReplBatchVariance N f N_S x =
      ∫ B, ‖batchGrad f B x - fullGrad N f x‖ ^ 2 ∂noReplMeasure N N_S := by
  have hne : ((Finset.univ : Finset (Fin N)).powersetCard N_S).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hNS)
  rw [noReplMeasure_def, ProbabilityTheory.integral_uniformOn_finset hne,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    noReplBatchVariance_def]

end BatchVariances

/-! ### Section 2.1: Sampling With Replacement -/

section WithReplacement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Unbiasedness of ordered-tuple with-replacement mini-batch gradient estimation
(`Fin N_S → Fin N`) for `1 ≤ N` and `1 ≤ N_S`. -/
theorem prop1_expectation_tuple {N N_S : ℕ} (hN : 1 ≤ N) (hNS : 1 ≤ N_S)
    (f : Fin N → E → ℝ) (x : E) :
    ((N : ℝ) ^ N_S)⁻¹ • ∑ τ : Fin N_S → Fin N, replTupleBatchGrad f τ x = fullGrad N f x := by
  simp_rw [replTupleBatchGrad_eq_tupleMiniBatchAvg]
  rw [fullGrad_eq_miniBatchAvg, ← Fintype.piFinset_univ]
  simpa [Finset.card_univ, Fintype.card_fin] using
    ProbabilityTheory.tupleMiniBatchAvg_piFinset_eq
      (S := (Finset.univ : Finset (Fin N))) hNS (by simpa using hN)
      (fun i ↦ gradient (f i) x)

/-- Bochner expectation of ordered-tuple with-replacement mini-batch gradient estimation under
`replTupleMeasure N N_S` equals `fullGrad N f x` for `1 ≤ N` and `1 ≤ N_S`. -/
theorem prop1_integral_tuple {N N_S : ℕ} (hN : 1 ≤ N) (hNS : 1 ≤ N_S)
    (f : Fin N → E → ℝ) (x : E) :
    ∫ τ, replTupleBatchGrad f τ x ∂replTupleMeasure N N_S = fullGrad N f x := by
  simp_rw [replTupleBatchGrad_eq_tupleMiniBatchAvg]
  rw [replTupleMeasure_eq_piFinset, fullGrad_eq_miniBatchAvg]
  exact ProbabilityTheory.integral_uniformOn_piFinset_tupleMiniBatchAvg
    hNS (by simpa using hN) (fun i ↦ gradient (f i) x)

/-- Exact variance of ordered-tuple with-replacement mini-batch gradient estimation:
`replTupleBatchVariance N f N_S x = componentGradVar N f x / N_S`. -/
theorem prop1_variance_tuple {N N_S : ℕ} (hN : 1 ≤ N) (hNS : 1 ≤ N_S)
    (f : Fin N → E → ℝ) (x : E) :
    replTupleBatchVariance N f N_S x = componentGradVar N f x / (N_S : ℝ) := by
  rw [replTupleBatchVariance_def, componentGradVar_eq_popVar, div_eq_inv_mul]
  simp_rw [replTupleBatchGrad_eq_tupleMiniBatchAvg, fullGrad_eq_miniBatchAvg]
  rw [← Fintype.piFinset_univ]
  simpa [Finset.card_univ, Fintype.card_fin] using
    ProbabilityTheory.inv_pow_mul_sum_piFinset_norm_tupleMiniBatchAvg_sub_sq_eq
      (S := (Finset.univ : Finset (Fin N))) hNS (by simpa using hN)
      (fun i ↦ gradient (f i) x)

/-- Bochner variance of ordered-tuple with-replacement mini-batch gradient estimation under
`replTupleMeasure N N_S` equals `componentGradVar N f x / N_S`. -/
theorem prop1_integral_variance_tuple {N N_S : ℕ} (hN : 1 ≤ N) (hNS : 1 ≤ N_S)
    (f : Fin N → E → ℝ) (x : E) :
    ∫ τ, ‖replTupleBatchGrad f τ x - fullGrad N f x‖ ^ 2 ∂replTupleMeasure N N_S =
      componentGradVar N f x / (N_S : ℝ) := by
  rw [← replTupleBatchVariance_eq_integral hN, prop1_variance_tuple hN hNS]

/-- Unbiasedness of unordered multiset with-replacement mini-batch gradient estimation
(`Sym (Fin N) N_S`) for `1 ≤ N` and `1 ≤ N_S`. -/
theorem prop1_expectation_multiset {N N_S : ℕ} (hN : 1 ≤ N) (hNS : 1 ≤ N_S)
    (f : Fin N → E → ℝ) (x : E) :
    (Nat.choose (N + N_S - 1) N_S : ℝ)⁻¹ •
      ∑ m : Sym (Fin N) N_S, replMultisetBatchGrad f m x = fullGrad N f x := by
  simp_rw [replMultisetBatchGrad_eq_symMiniBatchAvg]
  rw [fullGrad_eq_miniBatchAvg, ← Finset.sym_univ]
  simpa [Finset.card_univ, Fintype.card_fin] using
    ProbabilityTheory.symMiniBatchAvg_sym_eq
      (S := (Finset.univ : Finset (Fin N))) hNS (by simpa using hN)
      (fun i ↦ gradient (f i) x)

/-- Bochner expectation of unordered multiset with-replacement mini-batch gradient estimation under
`replMultisetMeasure N N_S` equals `fullGrad N f x` for `1 ≤ N` and `1 ≤ N_S`. -/
theorem prop1_integral_multiset {N N_S : ℕ} (hN : 1 ≤ N) (hNS : 1 ≤ N_S)
    (f : Fin N → E → ℝ) (x : E) :
    ∫ m, replMultisetBatchGrad f m x ∂replMultisetMeasure N N_S = fullGrad N f x := by
  simp_rw [replMultisetBatchGrad_eq_symMiniBatchAvg]
  rw [replMultisetMeasure_eq_sym, fullGrad_eq_miniBatchAvg]
  exact ProbabilityTheory.integral_uniformOn_sym_symMiniBatchAvg
    hNS (by simpa using hN) (fun i ↦ gradient (f i) x)

/-- Exact variance of uniform unordered-multiset (combination with repetition) mini-batch gradient
estimation: `(componentGradVar N f x / N_S) * ((N + N_S) / (N + 1))`. -/
theorem prop1_variance_multiset {N N_S : ℕ} (hN : 1 ≤ N) (hNS : 1 ≤ N_S)
    (f : Fin N → E → ℝ) (x : E) :
    replMultisetBatchVariance N f N_S x =
      (componentGradVar N f x / (N_S : ℝ)) * (((N : ℝ) + N_S) / ((N : ℝ) + 1)) := by
  rw [replMultisetBatchVariance_def, componentGradVar_eq_popVar]
  simp_rw [replMultisetBatchGrad_eq_symMiniBatchAvg, fullGrad_eq_miniBatchAvg]
  rw [← Finset.sym_univ]
  have hid := ProbabilityTheory.inv_choose_mul_sum_sym_norm_symMiniBatchAvg_sub_sq_eq
    (S := (Finset.univ : Finset (Fin N))) hNS (by simpa using hN)
    (fun i ↦ gradient (f i) x)
  simp only [Finset.card_univ, Fintype.card_fin] at hid ⊢
  rw [hid]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNS_ne : (N_S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1_ne : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hN_ne, hNS_ne, hN1_ne]

/-- Bochner variance of uniform unordered-multiset mini-batch gradient estimation under
`replMultisetMeasure N N_S` equals `(componentGradVar N f x / N_S) * ((N + N_S) / (N + 1))`. -/
theorem prop1_integral_variance_multiset {N N_S : ℕ} (hN : 1 ≤ N) (hNS : 1 ≤ N_S)
    (f : Fin N → E → ℝ) (x : E) :
    ∫ m, ‖replMultisetBatchGrad f m x - fullGrad N f x‖ ^ 2 ∂replMultisetMeasure N N_S =
      (componentGradVar N f x / (N_S : ℝ)) * (((N : ℝ) + N_S) / ((N : ℝ) + 1)) := by
  rw [← replMultisetBatchVariance_eq_integral hN, prop1_variance_multiset hN hNS]

/-- Strict variance inflation of uniform unordered-multiset sampling over
`componentGradVar N f x / N_S` whenever `2 ≤ N`, `2 ≤ N_S`, and `0 < componentGradVar N f x`. -/
theorem prop1_multiset_variance_gt_claimed {N N_S : ℕ} (hN : 2 ≤ N) (hNS : 2 ≤ N_S)
    (f : Fin N → E → ℝ) (x : E) (hvar : 0 < componentGradVar N f x) :
    componentGradVar N f x / (N_S : ℝ) < replMultisetBatchVariance N f N_S x := by
  rw [prop1_variance_multiset (by omega) (by omega) f x]
  have hNS_pos : (0 : ℝ) < (N_S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hfrac_gt : 1 < ((N : ℝ) + N_S) / ((N : ℝ) + 1) := by
    rw [one_lt_div hN1_pos]
    have hNS2 : (2 : ℝ) ≤ (N_S : ℝ) := by exact_mod_cast hNS
    linarith
  have hbase_pos : 0 < componentGradVar N f x / (N_S : ℝ) := div_pos hvar hNS_pos
  simpa only [mul_one] using mul_lt_mul_of_pos_left hfrac_gt hbase_pos

/-- Concrete counterexample on `EuclideanSpace ℝ (Fin 1)` with `N = 2` components `f 0 x = 0` and
`f 1 x = 2 * x 0` at `x = 0` and batch size `N_S = 2`: both components are smooth, and
`replMultisetBatchVariance 2 f 2 0 = 2 / 3 > 1 / 2 = componentGradVar 2 f 0 / 2`. -/
theorem prop1_multiset_counterexample :
    ∃ f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ,
      (∀ i x, DifferentiableAt ℝ (f i) x) ∧
      replMultisetBatchVariance 2 f 2 0 = 2 / 3 ∧
      componentGradVar 2 f 0 / 2 = 1 / 2 ∧
      replMultisetBatchVariance 2 f 2 0 ≠ componentGradVar 2 f 0 / 2 ∧
      componentGradVar 2 f 0 / 2 < replMultisetBatchVariance 2 f 2 0 := by
  let v : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))) v
  let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i x ↦ if i = 0 then 0 else 2 * x 0
  have hv_inner : ∀ y : EuclideanSpace ℝ (Fin 1), L y = 2 * y 0 := fun y ↦ by
    simp [L, v, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.single, mul_comm]
  have hf_diff : ∀ i x, DifferentiableAt ℝ (f i) x := by
    intro i x
    fin_cases i
    · change DifferentiableAt ℝ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) x
      exact differentiableAt_const 0
    · change DifferentiableAt ℝ (f 1) x
      have hEq : f 1 = L := by ext y; exact (hv_inner y).symm
      rw [hEq]
      exact L.differentiableAt
  have hg0 : gradient (f 0) 0 = 0 := by
    change gradient (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) 0 = 0
    simp
  have hg1 : gradient (f 1) 0 = v := by
    have hEq : f 1 = L := by ext y; exact (hv_inner y).symm
    have hgrad : HasGradientAt L v 0 := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact L.hasFDerivAt
    rw [hEq]
    exact hgrad.gradient
  have hfull : fullGrad 2 f 0 = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    rw [fullGrad_def, Fin.sum_univ_two, hg0, hg1, zero_add]
    simp [v, smul_smul]
  have hvar : componentGradVar 2 f 0 = 1 := by
    rw [componentGradVar_def, Fin.sum_univ_two, hg0, hg1, hfull]
    simp only [v, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply,
      PiLp.zero_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply]
    norm_num
  have hhalf : componentGradVar 2 f 0 / 2 = 1 / 2 := by rw [hvar]
  have hmult : replMultisetBatchVariance 2 f 2 0 = 2 / 3 := by
    rw [prop1_variance_multiset (by omega) (by omega) f 0, hvar]
    norm_num
  refine ⟨f, hf_diff, hmult, hhalf, ?_, ?_⟩
  · rw [hmult, hhalf]; norm_num
  · rw [hmult, hhalf]; norm_num

/-- Equivalent batch-size lower bound for the ordered with-replacement variance requirement
`componentGradVar N f x / N_S ≤ eps`. -/
theorem repl_varianceBound_iff {N N_S : ℕ} (hNS : 1 ≤ N_S) (f : Fin N → E → ℝ) (x : E)
    {eps : ℝ} (heps : 0 < eps) :
    componentGradVar N f x / (N_S : ℝ) ≤ eps ↔
      (N_S : ℝ) ≥ componentGradVar N f x / eps := by
  have hNS_pos : (0 : ℝ) < (N_S : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [ge_iff_le, div_le_iff₀ hNS_pos, div_le_iff₀ heps, mul_comm]

/-- If the variance tolerances `eps k > 0` are summable and the component gradient variance stays
bounded below by `v₀ > 0`, then any batch-size schedule satisfying `(N_S k : ℝ) ≥
componentGradVar N f (x k) / eps k` diverges to `+∞`. -/
theorem repl_batchSize_tendsto_atTop {N : ℕ} (f : Fin N → E → ℝ) (x : ℕ → E)
    (eps : ℕ → ℝ) (N_S : ℕ → ℕ) (heps_pos : ∀ k, 0 < eps k) (heps_sum : Summable eps)
    {v₀ : ℝ} (hv₀ : 0 < v₀) (hvar : ∀ k, v₀ ≤ componentGradVar N f (x k))
    (hNS : ∀ k, (N_S k : ℝ) ≥ componentGradVar N f (x k) / eps k) :
    Tendsto N_S atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  have hδ : (0 : ℝ) < v₀ / ((M : ℝ) + 1) := by positivity
  obtain ⟨K, hK⟩ :=
    eventually_atTop.mp ((tendsto_order.mp heps_sum.tendsto_atTop_zero).2 (v₀ / ((M : ℝ) + 1)) hδ)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hlt1 : (M : ℝ) + 1 < v₀ / eps k := by
    have hdiv := div_lt_div_of_pos_left hv₀ (heps_pos k) (hK k hk)
    have hid : v₀ / (v₀ / ((M : ℝ) + 1)) = (M : ℝ) + 1 := by field_simp [hv₀.ne']
    rwa [hid] at hdiv
  have hle2 : v₀ / eps k ≤ (N_S k : ℝ) :=
    (div_le_div_of_nonneg_right (hvar k) (heps_pos k).le).trans (hNS k)
  have hltM : (M : ℝ) < (N_S k : ℝ) := by linarith
  exact (Nat.cast_lt.mp hltM).le

/-- Feasibility barrier for uniform unordered-multiset sampling: whenever
`(N + 1 : ℝ) * eps ≤ componentGradVar N f x`, every positive batch size `1 ≤ N_S` has strictly
larger multiset variance `eps < replMultisetBatchVariance N f N_S x`. -/
theorem repl_multiset_varianceBound_infeasible {N : ℕ} (hN : 1 ≤ N) (f : Fin N → E → ℝ)
    (x : E) {eps : ℝ} (heps : 0 < eps) (hvar : 0 < componentGradVar N f x)
    (hle : (N + 1 : ℝ) * eps ≤ componentGradVar N f x) :
    ∀ N_S ≥ 1, eps < replMultisetBatchVariance N f N_S x := by
  intro N_S hNS
  rw [prop1_variance_multiset hN hNS f x]
  have hNS_pos : (0 : ℝ) < (N_S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hfirst : eps ≤ componentGradVar N f x / ((N : ℝ) + 1) := by
    rw [le_div_iff₀ hN1_pos]; linarith
  have hsecond : 1 < ((N : ℝ) + N_S) / (N_S : ℝ) := by
    rw [one_lt_div hNS_pos]; linarith
  have hvar_pos : 0 < componentGradVar N f x / ((N : ℝ) + 1) := div_pos hvar hN1_pos
  calc eps < eps * (((N : ℝ) + N_S) / (N_S : ℝ)) := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left hsecond heps
    _ ≤ (componentGradVar N f x / ((N : ℝ) + 1)) * (((N : ℝ) + N_S) / (N_S : ℝ)) :=
        mul_le_mul_of_nonneg_right hfirst (one_pos.trans hsecond).le
    _ = (componentGradVar N f x / (N_S : ℝ)) * (((N : ℝ) + N_S) / ((N : ℝ) + 1)) := by ring

end WithReplacement

/-! ### Section 2.2: Sampling Without Replacement -/

section WithoutReplacement

private lemma sum_powersetCard_sum_fn {F : Type*} [AddCommMonoid F] [Module ℝ F]
    {N N_S : ℕ} (hNS : 1 ≤ N_S) (g : Fin N → F) :
    ∑ B ∈ (Finset.univ : Finset (Fin N)).powersetCard N_S, ∑ i ∈ B, g i =
      (Nat.choose (N - 1) (N_S - 1) : ℝ) • ∑ i : Fin N, g i := by
  classical
  have hsub : ∀ B ∈ (Finset.univ : Finset (Fin N)).powersetCard N_S,
      ∑ i ∈ B, g i = ∑ i : Fin N, if i ∈ B then g i else 0 := fun B _ ↦ by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_congr rfl hsub, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfilt : ((Finset.univ : Finset (Fin N)).powersetCard N_S).filter (i ∈ ·) =
      ((Finset.univ : Finset (Fin N)).powersetCard N_S).filter ({i} ⊆ ·) := by
    ext B; simp [Finset.singleton_subset_iff]
  rw [← Finset.sum_filter, Finset.sum_const, hfilt,
    Finset.card_filter_powersetCard_subset {i} Finset.univ N_S
      (Finset.singleton_subset_iff.mpr (Finset.mem_univ i)) (by simpa using hNS),
    Finset.card_univ, Fintype.card_fin, Finset.card_singleton, Nat.cast_smul_eq_nsmul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Incidence double-summation identity for without-replacement sampling (`1 ≤ N_S`): each
component gradient appears in `Nat.choose (N - 1) (N_S - 1)` subsets of size `N_S`. -/
theorem noRepl_double_sum_eq {N N_S : ℕ} (hNS1 : 1 ≤ N_S) (f : Fin N → E → ℝ) (x : E) :
    ∑ B ∈ (Finset.univ : Finset (Fin N)).powersetCard N_S, ∑ i ∈ B, gradient (f i) x =
      (Nat.choose (N - 1) (N_S - 1) : ℝ) • ∑ i : Fin N, gradient (f i) x :=
  sum_powersetCard_sum_fn hNS1 (fun i ↦ gradient (f i) x)

/-- Average pairwise within-batch covariance of component gradient deviations over all
without-replacement batches of size `N_S`. -/
noncomputable def noReplAvgPairCov (N : ℕ) (f : Fin N → E → ℝ) (N_S : ℕ) (x : E) : ℝ :=
  (Nat.choose N N_S : ℝ)⁻¹ *
    ∑ B ∈ (Finset.univ : Finset (Fin N)).powersetCard N_S,
      (2 * Nat.choose N_S 2 : ℝ)⁻¹ *
        ∑ i ∈ B, ∑ j ∈ B,
          if i ≠ j then ⟪gradient (f i) x - fullGrad N f x, gradient (f j) x - fullGrad N f x⟫_ℝ
          else 0

/-- Definitional expansion of `noReplAvgPairCov`. -/
theorem noReplAvgPairCov_def (N : ℕ) (f : Fin N → E → ℝ) (N_S : ℕ) (x : E) :
    noReplAvgPairCov N f N_S x =
      (Nat.choose N N_S : ℝ)⁻¹ *
        ∑ B ∈ (Finset.univ : Finset (Fin N)).powersetCard N_S,
          (2 * Nat.choose N_S 2 : ℝ)⁻¹ *
            ∑ i ∈ B, ∑ j ∈ B,
              if i ≠ j then
                ⟪gradient (f i) x - fullGrad N f x, gradient (f j) x - fullGrad N f x⟫_ℝ
              else 0 :=
  rfl

/-- For batch size `0`, `noReplAvgPairCov` equals `0`. -/
@[simp]
theorem noReplAvgPairCov_zero_batch (N : ℕ) (f : Fin N → E → ℝ) (x : E) :
    noReplAvgPairCov N f 0 x = 0 := by
  simp [noReplAvgPairCov_def]

/-- For batch size `1`, `noReplAvgPairCov` equals `0`. -/
@[simp]
theorem noReplAvgPairCov_one (N : ℕ) (f : Fin N → E → ℝ) (x : E) :
    noReplAvgPairCov N f 1 x = 0 := by
  simp [noReplAvgPairCov_def]

/-- Variance-covariance decomposition of `noReplBatchVariance` for `2 ≤ N_S ≤ N`:
`noReplBatchVariance N f N_S x = componentGradVar N f x / N_S + ((N_S - 1) / N_S) *
noReplAvgPairCov N f N_S x`. -/
theorem noReplBatchVariance_eq_add_cov {N N_S : ℕ} (hNS2 : 2 ≤ N_S) (hNS : N_S ≤ N)
    (f : Fin N → E → ℝ) (x : E) :
    noReplBatchVariance N f N_S x =
      componentGradVar N f x / (N_S : ℝ) +
        (((N_S : ℝ) - 1) / (N_S : ℝ)) * noReplAvgPairCov N f N_S x := by
  classical
  let u : Fin N → E := fun i ↦ gradient (f i) x - fullGrad N f x
  have hN1 : 1 ≤ N := by omega
  have hNS1 : 1 ≤ N_S := by omega
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNS_ne : (N_S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNS_sub_ne : ((N_S : ℝ) - 1) ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (N_S : ℝ) := by exact_mod_cast hNS2
    linarith
  have hch_ne : (Nat.choose N N_S : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hNS).ne'
  have hpair_nat : 2 * Nat.choose N_S 2 = N_S * (N_S - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self N_S).two_dvd]
  have hpairR : (2 * Nat.choose N_S 2 : ℝ) = (N_S : ℝ) * ((N_S : ℝ) - 1) := by
    have hcast : ((2 * Nat.choose N_S 2 : ℕ) : ℝ) = ((N_S * (N_S - 1) : ℕ) : ℝ) :=
      congrArg Nat.cast hpair_nat
    push_cast [Nat.cast_sub hNS1] at hcast
    exact hcast
  have hbatch_split : ∀ B ∈ (Finset.univ : Finset (Fin N)).powersetCard N_S,
      ‖batchGrad f B x - fullGrad N f x‖ ^ 2 =
        (N_S : ℝ)⁻¹ ^ 2 * ((∑ i ∈ B, ‖u i‖ ^ 2) +
          ∑ i ∈ B, ∑ j ∈ B, if i ≠ j then ⟪u i, u j⟫_ℝ else 0) := by
    intro B hB
    have hcard : #B = N_S := (Finset.mem_powersetCard.mp hB).2
    have hmean : (N_S : ℝ)⁻¹ • ∑ i ∈ B, (fun _ ↦ fullGrad N f x) i = fullGrad N f x := by
      rw [Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ hNS_ne, one_smul]
    have hdiff : batchGrad f B x - fullGrad N f x = (N_S : ℝ)⁻¹ • ∑ i ∈ B, u i := by
      rw [batchGrad_def, hcard]
      conv_lhs => rw [← hmean]
      rw [← smul_sub, ← Finset.sum_sub_distrib]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_sum, ← Finset.add_sum_erase _ _ hi, real_inner_self_eq_norm_sq]
    congr 1
    rw [← Finset.add_sum_erase _ _ hi]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1.symm]
  have hchooseR : (N : ℝ) * (Nat.choose (N - 1) (N_S - 1) : ℝ) =
      (N_S : ℝ) * (Nat.choose N N_S : ℝ) := by
    have hchN := Nat.add_one_mul_choose_eq (N - 1) (N_S - 1)
    rw [Nat.sub_add_cancel hN1, Nat.sub_add_cancel hNS1] at hchN
    have hcast : ((N * Nat.choose (N - 1) (N_S - 1) : ℕ) : ℝ) =
        ((Nat.choose N N_S * N_S : ℕ) : ℝ) := congrArg Nat.cast hchN
    push_cast at hcast
    rw [hcast, mul_comm]
  have hdiag : (Nat.choose N N_S : ℝ)⁻¹ * ((N_S : ℝ)⁻¹ ^ 2 *
      ∑ B ∈ (Finset.univ : Finset (Fin N)).powersetCard N_S, ∑ i ∈ B, ‖u i‖ ^ 2) =
      componentGradVar N f x / (N_S : ℝ) := by
    rw [sum_powersetCard_sum_fn hNS1 (fun i ↦ ‖u i‖ ^ 2), smul_eq_mul, componentGradVar_def]
    calc (Nat.choose N N_S : ℝ)⁻¹ *
          ((N_S : ℝ)⁻¹ ^ 2 * ((Nat.choose (N - 1) (N_S - 1) : ℝ) * ∑ i : Fin N, ‖u i‖ ^ 2))
        = (Nat.choose N N_S : ℝ)⁻¹ * (N_S : ℝ)⁻¹ ^ 2 *
            ((N : ℝ)⁻¹ * ((N : ℝ) * (Nat.choose (N - 1) (N_S - 1) : ℝ))) *
            ∑ i : Fin N, ‖u i‖ ^ 2 := by field_simp [hN_ne]
      _ = ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖u i‖ ^ 2) / (N_S : ℝ) := by
            rw [hchooseR]; field_simp [hN_ne, hNS_ne, hch_ne]
  have hoff : (Nat.choose N N_S : ℝ)⁻¹ * ((N_S : ℝ)⁻¹ ^ 2 *
      ∑ B ∈ (Finset.univ : Finset (Fin N)).powersetCard N_S,
        ∑ i ∈ B, ∑ j ∈ B, if i ≠ j then ⟪u i, u j⟫_ℝ else 0) =
      (((N_S : ℝ) - 1) / (N_S : ℝ)) * noReplAvgPairCov N f N_S x := by
    rw [noReplAvgPairCov_def, ← Finset.mul_sum]
    simp_rw [hpairR]
    dsimp only [u]
    field_simp [hNS_ne, hNS_sub_ne, hch_ne]
  have hsum_eq : ∑ B ∈ (Finset.univ : Finset (Fin N)).powersetCard N_S,
      ‖batchGrad f B x - fullGrad N f x‖ ^ 2 =
      ∑ B ∈ (Finset.univ : Finset (Fin N)).powersetCard N_S,
        (N_S : ℝ)⁻¹ ^ 2 * ((∑ i ∈ B, ‖u i‖ ^ 2) +
          ∑ i ∈ B, ∑ j ∈ B, if i ≠ j then ⟪u i, u j⟫_ℝ else 0) :=
    Finset.sum_congr rfl hbatch_split
  rw [noReplBatchVariance_def, hsum_eq, ← Finset.mul_sum, Finset.sum_add_distrib,
    mul_add, mul_add, hdiag, hoff]

/-- Unbiasedness of without-replacement mini-batch gradient estimation for `1 ≤ N_S ≤ N`. -/
theorem prop2_expectation {N N_S : ℕ} (hNS1 : 1 ≤ N_S) (hNS : N_S ≤ N)
    (f : Fin N → E → ℝ) (x : E) :
    (Nat.choose N N_S : ℝ)⁻¹ •
      ∑ B ∈ (Finset.univ : Finset (Fin N)).powersetCard N_S, batchGrad f B x =
        fullGrad N f x := by
  simp_rw [batchGrad_eq_miniBatchAvg]
  rw [fullGrad_eq_miniBatchAvg]
  simpa [Finset.card_univ, Fintype.card_fin] using
    ProbabilityTheory.miniBatchAvg_powersetCard_eq
      (S := (Finset.univ : Finset (Fin N))) hNS1 (by simpa using hNS)
      (fun i ↦ gradient (f i) x)

/-- Bochner expectation of without-replacement mini-batch gradient estimation under
`noReplMeasure N N_S` equals `fullGrad N f x` for `1 ≤ N_S ≤ N`. -/
theorem prop2_integral {N N_S : ℕ} (hNS1 : 1 ≤ N_S) (hNS : N_S ≤ N)
    (f : Fin N → E → ℝ) (x : E) :
    ∫ B, batchGrad f B x ∂noReplMeasure N N_S = fullGrad N f x := by
  simp_rw [batchGrad_eq_miniBatchAvg]
  rw [noReplMeasure_def, fullGrad_eq_miniBatchAvg]
  exact ProbabilityTheory.integral_uniformOn_powersetCard_miniBatchAvg
    hNS1 (by simpa using hNS) (fun i ↦ gradient (f i) x)

/-- Exact finite-population-corrected variance of without-replacement mini-batch gradient
estimation for `2 ≤ N` and `1 ≤ N_S ≤ N`:
`noReplBatchVariance N f N_S x = (componentGradVar N f x / N_S) * ((N - N_S) / (N - 1))`. -/
theorem prop2_variance {N N_S : ℕ} (hN : 2 ≤ N) (hNS1 : 1 ≤ N_S) (hNS : N_S ≤ N)
    (f : Fin N → E → ℝ) (x : E) :
    noReplBatchVariance N f N_S x =
      (componentGradVar N f x / (N_S : ℝ)) * (((N : ℝ) - N_S) / ((N : ℝ) - 1)) := by
  rw [noReplBatchVariance_def, componentGradVar_eq_popVar]
  simp_rw [batchGrad_eq_miniBatchAvg, fullGrad_eq_miniBatchAvg]
  have hid := ProbabilityTheory.inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_eq
    (S := (Finset.univ : Finset (Fin N))) hNS1 (by simpa using hNS) (by simpa using hN)
    (fun i ↦ gradient (f i) x)
  simp only [Finset.card_univ, Fintype.card_fin] at hid ⊢
  rw [hid]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNS_ne : (N_S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  field_simp [hN_ne, hNS_ne, hN1_ne]

/-- Exact evaluation of the average pairwise within-batch covariance for `2 ≤ N` and `2 ≤ N_S ≤ N`:
`noReplAvgPairCov N f N_S x = - componentGradVar N f x / (N - 1)`. -/
theorem noReplAvgPairCov_eq {N N_S : ℕ} (hN : 2 ≤ N) (hNS2 : 2 ≤ N_S) (hNS : N_S ≤ N)
    (f : Fin N → E → ℝ) (x : E) :
    noReplAvgPairCov N f N_S x = - componentGradVar N f x / ((N : ℝ) - 1) := by
  have hcov := noReplBatchVariance_eq_add_cov hNS2 hNS f x
  have hvar := prop2_variance hN (by omega) hNS f x
  have hN_sub_ne : ((N : ℝ) - 1) ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hNS_ne : (N_S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNS_sub_ne : ((N_S : ℝ) - 1) ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (N_S : ℝ) := by exact_mod_cast hNS2
    linarith
  have hdiff : (((N_S : ℝ) - 1) / (N_S : ℝ)) * noReplAvgPairCov N f N_S x =
      (((N_S : ℝ) - 1) / (N_S : ℝ)) * (- componentGradVar N f x / ((N : ℝ) - 1)) := by
    calc (((N_S : ℝ) - 1) / (N_S : ℝ)) * noReplAvgPairCov N f N_S x
        = noReplBatchVariance N f N_S x - componentGradVar N f x / (N_S : ℝ) := by linarith
      _ = (componentGradVar N f x / (N_S : ℝ)) * (((N : ℝ) - N_S) / ((N : ℝ) - 1)) -
            componentGradVar N f x / (N_S : ℝ) := by rw [hvar]
      _ = (((N_S : ℝ) - 1) / (N_S : ℝ)) * (- componentGradVar N f x / ((N : ℝ) - 1)) := by
            field_simp [hN_sub_ne, hNS_ne]; ring
  exact mul_left_cancel₀ (div_ne_zero hNS_sub_ne hNS_ne) hdiff

/-- Bochner variance of without-replacement mini-batch gradient estimation under
`noReplMeasure N N_S` equals `(componentGradVar N f x / N_S) * ((N - N_S) / (N - 1))`. -/
theorem prop2_integral_variance {N N_S : ℕ} (hN : 2 ≤ N) (hNS1 : 1 ≤ N_S) (hNS : N_S ≤ N)
    (f : Fin N → E → ℝ) (x : E) :
    ∫ B, ‖batchGrad f B x - fullGrad N f x‖ ^ 2 ∂noReplMeasure N N_S =
      (componentGradVar N f x / (N_S : ℝ)) * (((N : ℝ) - N_S) / ((N : ℝ) - 1)) := by
  rw [← noReplBatchVariance_eq_integral hNS, prop2_variance hN hNS1 hNS]

/-- Equivalent batch-size lower bound for the without-replacement variance condition
`noReplBatchVariance N f N_S x ≤ eps`. -/
theorem noRepl_varianceBound_iff {N N_S : ℕ} (hN : 2 ≤ N) (hNS1 : 1 ≤ N_S) (hNS : N_S ≤ N)
    (f : Fin N → E → ℝ) (x : E) {eps : ℝ} (heps : 0 < eps) :
    noReplBatchVariance N f N_S x ≤ eps ↔
      (N : ℝ) * componentGradVar N f x / (((N : ℝ) - 1) * eps + componentGradVar N f x) ≤
        (N_S : ℝ) := by
  rw [prop2_variance hN hNS1 hNS, div_mul_div_comm]
  have hNS_pos : (0 : ℝ) < (N_S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hden1_pos : (0 : ℝ) < (N_S : ℝ) * ((N : ℝ) - 1) := mul_pos hNS_pos hN1_pos
  have hvar_nn : 0 ≤ componentGradVar N f x := componentGradVar_nonneg N f x
  have hden2_pos : (0 : ℝ) < ((N : ℝ) - 1) * eps + componentGradVar N f x := by positivity
  rw [div_le_iff₀ hden1_pos, div_le_iff₀ hden2_pos]
  have hid : componentGradVar N f x * ((N : ℝ) - N_S) - eps * ((N_S : ℝ) * ((N : ℝ) - 1)) =
      (N : ℝ) * componentGradVar N f x -
        (N_S : ℝ) * (((N : ℝ) - 1) * eps + componentGradVar N f x) := by
    ring
  constructor <;> intro h <;> linarith

/-- The without-replacement target batch size threshold is strictly bounded above by `N` for any
positive tolerance `eps > 0` and `2 ≤ N`. -/
theorem noRepl_batchSize_bound_lt {N : ℕ} (hN : 2 ≤ N) (f : Fin N → E → ℝ) (x : E)
    {eps : ℝ} (heps : 0 < eps) :
    (N : ℝ) * componentGradVar N f x / (((N : ℝ) - 1) * eps + componentGradVar N f x) <
      (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hvar_nn : 0 ≤ componentGradVar N f x := componentGradVar_nonneg N f x
  have hden_pos : (0 : ℝ) < ((N : ℝ) - 1) * eps + componentGradVar N f x := by positivity
  rw [div_lt_iff₀ hden_pos]
  nlinarith [mul_pos hN_pos (mul_pos hN1_pos heps)]

/-- Strict variance reduction of without-replacement sampling compared to ordered with-replacement
tuple sampling for `2 ≤ N_S ≤ N` and `0 < componentGradVar N f x`. -/
theorem prop2_variance_lt_repl_tuple {N N_S : ℕ} (hNS2 : 2 ≤ N_S) (hNS : N_S ≤ N)
    (f : Fin N → E → ℝ) (x : E) (hvar : 0 < componentGradVar N f x) :
    noReplBatchVariance N f N_S x < replTupleBatchVariance N f N_S x := by
  rw [prop2_variance (by omega) (by omega) hNS f x,
    prop1_variance_tuple (by omega) (by omega) f x]
  have hNS_pos : (0 : ℝ) < (N_S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
    linarith
  have hfrac_lt : ((N : ℝ) - N_S) / ((N : ℝ) - 1) < 1 := by
    rw [div_lt_one hN1_pos]
    have hNS2R : (2 : ℝ) ≤ (N_S : ℝ) := by exact_mod_cast hNS2
    linarith
  have hbase_pos : 0 < componentGradVar N f x / (N_S : ℝ) := div_pos hvar hNS_pos
  simpa only [mul_one] using mul_lt_mul_of_pos_left hfrac_lt hbase_pos

/-- Strict variance reduction of without-replacement sampling compared to unordered with-replacement
multiset sampling for `2 ≤ N_S ≤ N` and `0 < componentGradVar N f x`. -/
theorem prop2_variance_lt_repl_multiset {N N_S : ℕ} (hNS2 : 2 ≤ N_S) (hNS : N_S ≤ N)
    (f : Fin N → E → ℝ) (x : E) (hvar : 0 < componentGradVar N f x) :
    noReplBatchVariance N f N_S x < replMultisetBatchVariance N f N_S x := by
  have h1 := prop2_variance_lt_repl_tuple hNS2 hNS f x hvar
  have h2 := prop1_multiset_variance_gt_claimed (by omega) hNS2 f x hvar
  rw [← prop1_variance_tuple (by omega) (by omega) f x] at h2
  exact h1.trans h2

/-- Without-replacement batch variance is antitone in the batch size `N_S` on `1 ≤ N_S ≤ N`. -/
theorem noReplBatchVariance_anti {N N_S₁ N_S₂ : ℕ} (hN : 2 ≤ N) (hNS1 : 1 ≤ N_S₁)
    (hle : N_S₁ ≤ N_S₂) (hNS2 : N_S₂ ≤ N) (f : Fin N → E → ℝ) (x : E) :
    noReplBatchVariance N f N_S₂ x ≤ noReplBatchVariance N f N_S₁ x := by
  rw [prop2_variance hN (by omega) hNS2 f x, prop2_variance hN hNS1 (by omega) f x,
    div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀]
  · have hN1_nn : (0 : ℝ) ≤ (N : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hvar_nn : 0 ≤ componentGradVar N f x := componentGradVar_nonneg N f x
    have hdiff : ((N : ℝ) - N_S₂) * (N_S₁ : ℝ) ≤ ((N : ℝ) - N_S₁) * (N_S₂ : ℝ) := by
      have hleR : (N_S₁ : ℝ) ≤ (N_S₂ : ℝ) := by exact_mod_cast hle
      nlinarith
    nlinarith [mul_nonneg hvar_nn hN1_nn]
  · have hNS2_pos : (0 : ℝ) < (N_S₂ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    exact mul_pos hNS2_pos hN1_pos
  · have hNS1_pos : (0 : ℝ) < (N_S₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    exact mul_pos hNS1_pos hN1_pos

/-- Without-replacement batch variance is strictly decreasing in `N_S` on `1 ≤ N_S ≤ N` whenever
`0 < componentGradVar N f x`. -/
theorem noReplBatchVariance_strictAnti {N N_S₁ N_S₂ : ℕ} (hN : 2 ≤ N) (hNS1 : 1 ≤ N_S₁)
    (hlt : N_S₁ < N_S₂) (hNS2 : N_S₂ ≤ N) (f : Fin N → E → ℝ) (x : E)
    (hvar : 0 < componentGradVar N f x) :
    noReplBatchVariance N f N_S₂ x < noReplBatchVariance N f N_S₁ x := by
  rw [prop2_variance hN (by omega) hNS2 f x, prop2_variance hN hNS1 (by omega) f x,
    div_mul_div_comm, div_mul_div_comm, div_lt_div_iff₀]
  · have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hltR : (N_S₁ : ℝ) < (N_S₂ : ℝ) := by exact_mod_cast hlt
    have hdiff : ((N : ℝ) - N_S₂) * (N_S₁ : ℝ) < ((N : ℝ) - N_S₁) * (N_S₂ : ℝ) := by
      nlinarith
    have hprod : ((N : ℝ) - N_S₂) * (N_S₁ : ℝ) * ((N : ℝ) - 1) <
        ((N : ℝ) - N_S₁) * (N_S₂ : ℝ) * ((N : ℝ) - 1) :=
      mul_lt_mul_of_pos_right hdiff hN1_pos
    nlinarith
  · have hNS2_pos : (0 : ℝ) < (N_S₂ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    exact mul_pos hNS2_pos hN1_pos
  · have hNS1_pos : (0 : ℝ) < (N_S₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    exact mul_pos hNS1_pos hN1_pos

end WithoutReplacement

end Papers.arxiv_2506_08758
