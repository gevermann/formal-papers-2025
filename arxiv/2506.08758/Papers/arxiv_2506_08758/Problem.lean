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

public import PaperLib.Probability.StochasticApproximation.BatchSampling
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Problem Setup, Batch Gradients, SGD Iterates, and Variance Control

This module formalizes the finite-sum optimization setting, mini-batch objective and gradient
estimators, stochastic gradient descent (SGD) iterates, and summable variance-control condition
from Section 2 of Boresta, De Santis, and Lucidi, *On the Batch Size Selection in Stochastic
Gradient Methods Using No-Replacement Sampling* (`arXiv:2506.08758`), over a real Hilbert space
`E`:

1. **Finite-sum objective and full gradient**: `finiteSumObj`, `fullGrad`, differentiability
   `differentiableAt_finiteSumObj`, and gradient identity `gradient_finiteSumObj_eq`.
2. **Without-replacement mini-batch objective and gradient** (`S : Finset (Fin N)`): `batchObj`,
   `batchGrad`, bridge `batchGrad_eq_miniBatchAvg` to `ProbabilityTheory.miniBatchAvg`,
   differentiability `differentiableAt_batchObj`, and gradient identity `gradient_batchObj_eq`.
3. **Ordered with-replacement mini-batch objective and gradient** (`τ : Fin b → Fin N`):
   `replTupleBatchObj`, `replTupleBatchGrad`, bridge `replTupleBatchGrad_eq_tupleMiniBatchAvg` to
   `ProbabilityTheory.tupleMiniBatchAvg`, differentiability `differentiableAt_replTupleBatchObj`,
   and gradient identity `gradient_replTupleBatchObj_eq`.
4. **Unordered combination-with-repetition mini-batch objective and gradient**
   (`m : Sym (Fin N) b`): `replMultisetBatchObj`, `replMultisetBatchGrad`, bridge
   `replMultisetBatchGrad_eq_symMiniBatchAvg` to `ProbabilityTheory.symMiniBatchAvg`,
   differentiability `differentiableAt_replMultisetBatchObj`, and gradient identity
   `gradient_replMultisetBatchObj_eq`.
5. **Component gradient variance, SGD iterates, and summable variance control**:
   `componentGradVar`, `sgdStep`, `sgdIter`, and `HasSummableVarianceControl`.

## Main declarations

* `Papers.arxiv_2506_08758.finiteSumObj`, `Papers.arxiv_2506_08758.finiteSumObj_def`,
  `Papers.arxiv_2506_08758.finiteSumObj_zero`, `Papers.arxiv_2506_08758.fullGrad`,
  `Papers.arxiv_2506_08758.fullGrad_def`, `Papers.arxiv_2506_08758.fullGrad_zero`,
  `Papers.arxiv_2506_08758.fullGrad_eq_miniBatchAvg`,
  `Papers.arxiv_2506_08758.differentiableAt_finiteSumObj`,
  `Papers.arxiv_2506_08758.gradient_finiteSumObj_eq`.
* `Papers.arxiv_2506_08758.batchObj`, `Papers.arxiv_2506_08758.batchObj_def`,
  `Papers.arxiv_2506_08758.batchObj_empty`, `Papers.arxiv_2506_08758.batchObj_singleton`,
  `Papers.arxiv_2506_08758.batchObj_univ`, `Papers.arxiv_2506_08758.batchGrad`,
  `Papers.arxiv_2506_08758.batchGrad_def`, `Papers.arxiv_2506_08758.batchGrad_empty`,
  `Papers.arxiv_2506_08758.batchGrad_singleton`, `Papers.arxiv_2506_08758.batchGrad_univ`,
  `Papers.arxiv_2506_08758.batchGrad_eq_miniBatchAvg`,
  `Papers.arxiv_2506_08758.differentiableAt_batchObj`,
  `Papers.arxiv_2506_08758.gradient_batchObj_eq`.
* `Papers.arxiv_2506_08758.replTupleBatchObj`,
  `Papers.arxiv_2506_08758.replTupleBatchObj_def`,
  `Papers.arxiv_2506_08758.replTupleBatchObj_zero`,
  `Papers.arxiv_2506_08758.replTupleBatchGrad`,
  `Papers.arxiv_2506_08758.replTupleBatchGrad_def`,
  `Papers.arxiv_2506_08758.replTupleBatchGrad_zero`,
  `Papers.arxiv_2506_08758.replTupleBatchGrad_eq_tupleMiniBatchAvg`,
  `Papers.arxiv_2506_08758.differentiableAt_replTupleBatchObj`,
  `Papers.arxiv_2506_08758.gradient_replTupleBatchObj_eq`.
* `Papers.arxiv_2506_08758.replMultisetBatchObj`,
  `Papers.arxiv_2506_08758.replMultisetBatchObj_def`,
  `Papers.arxiv_2506_08758.replMultisetBatchObj_zero`,
  `Papers.arxiv_2506_08758.replMultisetBatchObj_replicate`,
  `Papers.arxiv_2506_08758.replMultisetBatchGrad`,
  `Papers.arxiv_2506_08758.replMultisetBatchGrad_def`,
  `Papers.arxiv_2506_08758.replMultisetBatchGrad_zero`,
  `Papers.arxiv_2506_08758.replMultisetBatchGrad_replicate`,
  `Papers.arxiv_2506_08758.replMultisetBatchGrad_eq_symMiniBatchAvg`,
  `Papers.arxiv_2506_08758.differentiableAt_replMultisetBatchObj`,
  `Papers.arxiv_2506_08758.gradient_replMultisetBatchObj_eq`.
* `Papers.arxiv_2506_08758.componentGradVar`,
  `Papers.arxiv_2506_08758.componentGradVar_def`,
  `Papers.arxiv_2506_08758.componentGradVar_zero`,
  `Papers.arxiv_2506_08758.componentGradVar_nonneg`,
  `Papers.arxiv_2506_08758.componentGradVar_eq_zero_iff`,
  `Papers.arxiv_2506_08758.componentGradVar_eq_popVar`.
* `Papers.arxiv_2506_08758.sgdStep`, `Papers.arxiv_2506_08758.sgdStep_def`,
  `Papers.arxiv_2506_08758.sgdStep_zero_lr`, `Papers.arxiv_2506_08758.sgdStep_empty`,
  `Papers.arxiv_2506_08758.sgdIter`, `Papers.arxiv_2506_08758.sgdIter_zero`,
  `Papers.arxiv_2506_08758.sgdIter_succ`,
  `Papers.arxiv_2506_08758.sgdIter_succ_eq_sgdStep`.
* `Papers.arxiv_2506_08758.HasSummableVarianceControl`,
  `Papers.arxiv_2506_08758.hasSummableVarianceControl_def`,
  `Papers.arxiv_2506_08758.hasSummableVarianceControl_iff`,
  `Papers.arxiv_2506_08758.HasSummableVarianceControl.summable`,
  `Papers.arxiv_2506_08758.HasSummableVarianceControl.nonneg`,
  `Papers.arxiv_2506_08758.HasSummableVarianceControl.le`,
  `Papers.arxiv_2506_08758.HasSummableVarianceControl.tendsto_zero`,
  `Papers.arxiv_2506_08758.HasSummableVarianceControl.var_tendsto_zero`.

## Source correspondence

* Section 2 of `arXiv:2506.08758` (`\label{Problem}` for `finiteSumObj`, `fullGrad`, `batchObj`,
  `batchGrad`; `\label{sgd}` for `sgdStep`, `sgdIter`; `\label{varbound}` for
  `HasSummableVarianceControl`; Section 2.1 for `replTupleBatchObj`, `replTupleBatchGrad`,
  `replMultisetBatchObj`, `replMultisetBatchGrad`, and `componentGradVar`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset InnerProductSpace
open scoped Topology

namespace Papers.arxiv_2506_08758

/-! ### Calculus helpers for scaled finite sums -/

section CalculusHelpers

private lemma differentiableAt_const_mul_sum {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ) (s : Finset ι) (g : ι → E → ℝ) (x : E)
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) x) :
    DifferentiableAt ℝ (fun y ↦ c * ∑ i ∈ s, g i y) x :=
  (DifferentiableAt.fun_sum hg).const_mul c

private lemma gradient_const_mul_sum {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : ℝ) (s : Finset ι) (g : ι → E → ℝ) (x : E)
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) x) :
    gradient (fun y ↦ c * ∑ i ∈ s, g i y) x = c • ∑ i ∈ s, gradient (g i) x := by
  have hsum : HasFDerivAt (fun y ↦ ∑ i ∈ s, g i y)
      (toDual ℝ E (∑ i ∈ s, gradient (g i) x)) x := by
    rw [map_sum]
    exact HasFDerivAt.fun_sum fun i hi ↦ (hg i hi).hasGradientAt.hasFDerivAt
  have hgrad : HasGradientAt (fun y ↦ c * ∑ i ∈ s, g i y)
      (c • ∑ i ∈ s, gradient (g i) x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact hsum.const_mul c
  exact hgrad.gradient

private lemma differentiableAt_multiset_sum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N : ℕ} (s : Multiset (Fin N)) (f : Fin N → E → ℝ) (x : E)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y ↦ (s.map (fun i ↦ f i y)).sum) x := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (hf a (Multiset.mem_cons_self a t)).add
      (ih fun i hi ↦ hf i (Multiset.mem_cons_of_mem hi))

private lemma hasFDerivAt_multiset_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {N : ℕ} (s : Multiset (Fin N))
    (f : Fin N → E → ℝ) (x : E) (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    HasFDerivAt (fun y ↦ (s.map (fun i ↦ f i y)).sum)
      (toDual ℝ E (s.map (fun i ↦ gradient (f i) x)).sum) x := by
  induction s using Multiset.induction_on with
  | empty => simpa using hasFDerivAt_const (0 : ℝ) x
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, map_add]
    exact (hf a (Multiset.mem_cons_self a t)).hasGradientAt.hasFDerivAt.add
      (ih fun i hi ↦ hf i (Multiset.mem_cons_of_mem hi))

end CalculusHelpers

/-! ### Finite-sum objective and full gradient -/

section FiniteSumObjective

/-- The empirical finite-sum objective `(N : ℝ)⁻¹ * ∑ i : Fin N, f i x` of `N` component
functions `f : Fin N → E → ℝ` evaluated at `x : E` (evaluating to `0` when `N = 0`). -/
noncomputable def finiteSumObj {E : Type*} (N : ℕ) (f : Fin N → E → ℝ) (x : E) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, f i x

/-- Definitional expansion of `finiteSumObj`. -/
theorem finiteSumObj_def {E : Type*} (N : ℕ) (f : Fin N → E → ℝ) (x : E) :
    finiteSumObj N f x = (N : ℝ)⁻¹ * ∑ i : Fin N, f i x :=
  rfl

/-- For `N = 0` components, `finiteSumObj` equals `0`. -/
@[simp]
theorem finiteSumObj_zero {E : Type*} (f : Fin 0 → E → ℝ) (x : E) :
    finiteSumObj 0 f x = 0 := by
  simp [finiteSumObj_def]

/-- The full gradient `(N : ℝ)⁻¹ • ∑ i : Fin N, gradient (f i) x` of `N` component functions
`f : Fin N → E → ℝ` at `x : E` in a real Hilbert space `E` (evaluating to `0` when `N = 0`). -/
noncomputable def fullGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (N : ℕ) (f : Fin N → E → ℝ) (x : E) : E :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, gradient (f i) x

/-- Definitional expansion of `fullGrad`. -/
theorem fullGrad_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (N : ℕ) (f : Fin N → E → ℝ) (x : E) :
    fullGrad N f x = (N : ℝ)⁻¹ • ∑ i : Fin N, gradient (f i) x :=
  rfl

/-- For `N = 0` components, `fullGrad` equals `0`. -/
@[simp]
theorem fullGrad_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : Fin 0 → E → ℝ) (x : E) :
    fullGrad 0 f x = 0 := by
  simp [fullGrad_def]

/-- The full gradient `fullGrad N f x` equals the uniform finite-population average
`ProbabilityTheory.miniBatchAvg` of component gradients over `Finset.univ`. -/
theorem fullGrad_eq_miniBatchAvg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (N : ℕ) (f : Fin N → E → ℝ) (x : E) :
    fullGrad N f x = ProbabilityTheory.miniBatchAvg (fun i ↦ gradient (f i) x) Finset.univ := by
  rw [fullGrad_def, ProbabilityTheory.miniBatchAvg_def, Finset.card_univ, Fintype.card_fin]

/-- Differentiability of `finiteSumObj N f` at `x` when every component `f i` is differentiable
at `x`. -/
theorem differentiableAt_finiteSumObj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {f : Fin N → E → ℝ} {x : E} (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (finiteSumObj N f) x :=
  differentiableAt_const_mul_sum (N : ℝ)⁻¹ Finset.univ f x fun i _ ↦ hf i

/-- The gradient of `finiteSumObj N f` at `x` equals `fullGrad N f x` when every component `f i`
is differentiable at `x`. -/
theorem gradient_finiteSumObj_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} {f : Fin N → E → ℝ} {x : E}
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    gradient (finiteSumObj N f) x = fullGrad N f x :=
  gradient_const_mul_sum (N : ℝ)⁻¹ Finset.univ f x fun i _ ↦ hf i

end FiniteSumObjective

/-! ### Without-replacement mini-batch objective and gradient -/

section WithoutReplacementBatch

/-- The mini-batch objective `(#S : ℝ)⁻¹ * ∑ i ∈ S, f i x` over a subset `S : Finset (Fin N)`
sampled without replacement (evaluating to `0` when `S = ∅`). -/
noncomputable def batchObj {E : Type*} {N : ℕ} (f : Fin N → E → ℝ)
    (S : Finset (Fin N)) (x : E) : ℝ :=
  (#S : ℝ)⁻¹ * ∑ i ∈ S, f i x

/-- Definitional expansion of `batchObj`. -/
theorem batchObj_def {E : Type*} {N : ℕ} (f : Fin N → E → ℝ)
    (S : Finset (Fin N)) (x : E) :
    batchObj f S x = (#S : ℝ)⁻¹ * ∑ i ∈ S, f i x :=
  rfl

/-- Over the empty batch `∅`, `batchObj` equals `0`. -/
@[simp]
theorem batchObj_empty {E : Type*} {N : ℕ} (f : Fin N → E → ℝ) (x : E) :
    batchObj f (∅ : Finset (Fin N)) x = 0 := by
  simp [batchObj_def]

/-- Over a singleton batch `{i}`, `batchObj` equals `f i x`. -/
@[simp]
theorem batchObj_singleton {E : Type*} {N : ℕ} (f : Fin N → E → ℝ) (i : Fin N) (x : E) :
    batchObj f ({i} : Finset (Fin N)) x = f i x := by
  simp [batchObj_def]

/-- Over the full index set `Finset.univ`, `batchObj` recovers `finiteSumObj N f x`. -/
theorem batchObj_univ {E : Type*} {N : ℕ} (f : Fin N → E → ℝ) (x : E) :
    batchObj f (Finset.univ : Finset (Fin N)) x = finiteSumObj N f x := by
  rw [batchObj_def, finiteSumObj_def, Finset.card_univ, Fintype.card_fin]

/-- The mini-batch gradient estimator `(#S : ℝ)⁻¹ • ∑ i ∈ S, gradient (f i) x` over a subset
`S : Finset (Fin N)` sampled without replacement (evaluating to `0` when `S = ∅`). -/
noncomputable def batchGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} (f : Fin N → E → ℝ) (S : Finset (Fin N)) (x : E) : E :=
  (#S : ℝ)⁻¹ • ∑ i ∈ S, gradient (f i) x

/-- Definitional expansion of `batchGrad`. -/
theorem batchGrad_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} (f : Fin N → E → ℝ) (S : Finset (Fin N)) (x : E) :
    batchGrad f S x = (#S : ℝ)⁻¹ • ∑ i ∈ S, gradient (f i) x :=
  rfl

/-- Over the empty batch `∅`, `batchGrad` equals `0`. -/
@[simp]
theorem batchGrad_empty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} (f : Fin N → E → ℝ) (x : E) :
    batchGrad f (∅ : Finset (Fin N)) x = 0 := by
  simp [batchGrad_def]

/-- Over a singleton batch `{i}`, `batchGrad` equals `gradient (f i) x`. -/
@[simp]
theorem batchGrad_singleton {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} (f : Fin N → E → ℝ) (i : Fin N) (x : E) :
    batchGrad f ({i} : Finset (Fin N)) x = gradient (f i) x := by
  simp [batchGrad_def]

/-- Over the full index set `Finset.univ`, `batchGrad` recovers `fullGrad N f x`. -/
theorem batchGrad_univ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} (f : Fin N → E → ℝ) (x : E) :
    batchGrad f (Finset.univ : Finset (Fin N)) x = fullGrad N f x := by
  rw [batchGrad_def, fullGrad_def, Finset.card_univ, Fintype.card_fin]

/-- Without-replacement batch gradient `batchGrad f S x` equals
`ProbabilityTheory.miniBatchAvg (fun i ↦ gradient (f i) x) S`. -/
theorem batchGrad_eq_miniBatchAvg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} (f : Fin N → E → ℝ) (S : Finset (Fin N)) (x : E) :
    batchGrad f S x = ProbabilityTheory.miniBatchAvg (fun i ↦ gradient (f i) x) S := by
  rw [batchGrad_def, ProbabilityTheory.miniBatchAvg_def]

/-- Differentiability of `batchObj f S` at `x` when every component `f i` is differentiable at
`x`. -/
theorem differentiableAt_batchObj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {f : Fin N → E → ℝ} {S : Finset (Fin N)} {x : E}
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (batchObj f S) x :=
  differentiableAt_const_mul_sum (#S : ℝ)⁻¹ S f x fun i _ ↦ hf i

/-- The gradient of `batchObj f S` at `x` equals `batchGrad f S x` when every component `f i` is
differentiable at `x`. -/
theorem gradient_batchObj_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} {f : Fin N → E → ℝ} {S : Finset (Fin N)} {x : E}
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    gradient (batchObj f S) x = batchGrad f S x :=
  gradient_const_mul_sum (#S : ℝ)⁻¹ S f x fun i _ ↦ hf i

end WithoutReplacementBatch

/-! ### Ordered with-replacement mini-batch objective and gradient -/

section OrderedReplacementBatch

/-- The mini-batch objective `(b : ℝ)⁻¹ * ∑ j : Fin b, f (τ j) x` along an ordered `b`-tuple
`τ : Fin b → Fin N` sampled with replacement (evaluating to `0` when `b = 0`). -/
noncomputable def replTupleBatchObj {E : Type*} {N b : ℕ} (f : Fin N → E → ℝ)
    (τ : Fin b → Fin N) (x : E) : ℝ :=
  (b : ℝ)⁻¹ * ∑ j : Fin b, f (τ j) x

/-- Definitional expansion of `replTupleBatchObj`. -/
theorem replTupleBatchObj_def {E : Type*} {N b : ℕ} (f : Fin N → E → ℝ)
    (τ : Fin b → Fin N) (x : E) :
    replTupleBatchObj f τ x = (b : ℝ)⁻¹ * ∑ j : Fin b, f (τ j) x :=
  rfl

/-- For batch size `b = 0`, `replTupleBatchObj` equals `0`. -/
@[simp]
theorem replTupleBatchObj_zero {E : Type*} {N : ℕ} (f : Fin N → E → ℝ)
    (τ : Fin 0 → Fin N) (x : E) :
    replTupleBatchObj f τ x = 0 := by
  simp [replTupleBatchObj_def]

/-- The mini-batch gradient estimator `(b : ℝ)⁻¹ • ∑ j : Fin b, gradient (f (τ j)) x` along an
ordered `b`-tuple `τ : Fin b → Fin N` sampled with replacement (evaluating to `0` when `b = 0`).
-/
noncomputable def replTupleBatchGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {N b : ℕ} (f : Fin N → E → ℝ)
    (τ : Fin b → Fin N) (x : E) : E :=
  (b : ℝ)⁻¹ • ∑ j : Fin b, gradient (f (τ j)) x

/-- Definitional expansion of `replTupleBatchGrad`. -/
theorem replTupleBatchGrad_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {N b : ℕ} (f : Fin N → E → ℝ)
    (τ : Fin b → Fin N) (x : E) :
    replTupleBatchGrad f τ x = (b : ℝ)⁻¹ • ∑ j : Fin b, gradient (f (τ j)) x :=
  rfl

/-- For batch size `b = 0`, `replTupleBatchGrad` equals `0`. -/
@[simp]
theorem replTupleBatchGrad_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {N : ℕ} (f : Fin N → E → ℝ)
    (τ : Fin 0 → Fin N) (x : E) :
    replTupleBatchGrad f τ x = 0 := by
  simp [replTupleBatchGrad_def]

/-- Ordered with-replacement batch gradient `replTupleBatchGrad f τ x` equals
`ProbabilityTheory.tupleMiniBatchAvg (fun i ↦ gradient (f i) x) τ`. -/
theorem replTupleBatchGrad_eq_tupleMiniBatchAvg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {N b : ℕ} (f : Fin N → E → ℝ)
    (τ : Fin b → Fin N) (x : E) :
    replTupleBatchGrad f τ x =
      ProbabilityTheory.tupleMiniBatchAvg (fun i ↦ gradient (f i) x) τ := by
  rw [replTupleBatchGrad_def, ProbabilityTheory.tupleMiniBatchAvg_def]

/-- Differentiability of `replTupleBatchObj f τ` at `x` when every component `f i` is
differentiable at `x`. -/
theorem differentiableAt_replTupleBatchObj {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N b : ℕ} {f : Fin N → E → ℝ} {τ : Fin b → Fin N} {x : E}
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (replTupleBatchObj f τ) x :=
  differentiableAt_const_mul_sum (b : ℝ)⁻¹ Finset.univ (fun j y ↦ f (τ j) y) x
    fun j _ ↦ hf (τ j)

/-- The gradient of `replTupleBatchObj f τ` at `x` equals `replTupleBatchGrad f τ x` when every
component `f i` is differentiable at `x`. -/
theorem gradient_replTupleBatchObj_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {N b : ℕ} {f : Fin N → E → ℝ}
    {τ : Fin b → Fin N} {x : E} (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    gradient (replTupleBatchObj f τ) x = replTupleBatchGrad f τ x :=
  gradient_const_mul_sum (b : ℝ)⁻¹ Finset.univ (fun j y ↦ f (τ j) y) x
    fun j _ ↦ hf (τ j)

end OrderedReplacementBatch

/-! ### Unordered combination-with-repetition mini-batch objective and gradient -/

section MultisetReplacementBatch

/-- The mini-batch objective `(b : ℝ)⁻¹ * (m.1.map (fun i ↦ f i x)).sum` over an unordered
`b`-multiset `m : Sym (Fin N) b` (combination with repetition, evaluating to `0` when `b = 0`). -/
noncomputable def replMultisetBatchObj {E : Type*} {N b : ℕ} (f : Fin N → E → ℝ)
    (m : Sym (Fin N) b) (x : E) : ℝ :=
  (b : ℝ)⁻¹ * (m.1.map (fun i ↦ f i x)).sum

/-- Definitional expansion of `replMultisetBatchObj`. -/
theorem replMultisetBatchObj_def {E : Type*} {N b : ℕ} (f : Fin N → E → ℝ)
    (m : Sym (Fin N) b) (x : E) :
    replMultisetBatchObj f m x = (b : ℝ)⁻¹ * (m.1.map (fun i ↦ f i x)).sum :=
  rfl

/-- For batch size `b = 0`, `replMultisetBatchObj` equals `0`. -/
@[simp]
theorem replMultisetBatchObj_zero {E : Type*} {N : ℕ} (f : Fin N → E → ℝ)
    (m : Sym (Fin N) 0) (x : E) :
    replMultisetBatchObj f m x = 0 := by
  simp [replMultisetBatchObj_def]

/-- On a uniform replicated multiset `Sym.replicate b i` with `1 ≤ b`, `replMultisetBatchObj`
evaluates to `f i x`. -/
theorem replMultisetBatchObj_replicate {E : Type*} {N b : ℕ} (hb : 1 ≤ b)
    (f : Fin N → E → ℝ) (i : Fin N) (x : E) :
    replMultisetBatchObj f (Sym.replicate b i) x = f i x := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [replMultisetBatchObj_def, Sym.val_replicate, Multiset.map_replicate,
    Multiset.sum_replicate, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hb_ne, one_mul]

/-- The mini-batch gradient estimator `(b : ℝ)⁻¹ • (m.1.map (fun i ↦ gradient (f i) x)).sum` over
an unordered `b`-multiset `m : Sym (Fin N) b` (combination with repetition, evaluating to `0` when
`b = 0`). -/
noncomputable def replMultisetBatchGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {N b : ℕ} (f : Fin N → E → ℝ)
    (m : Sym (Fin N) b) (x : E) : E :=
  (b : ℝ)⁻¹ • (m.1.map (fun i ↦ gradient (f i) x)).sum

/-- Definitional expansion of `replMultisetBatchGrad`. -/
theorem replMultisetBatchGrad_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {N b : ℕ} (f : Fin N → E → ℝ)
    (m : Sym (Fin N) b) (x : E) :
    replMultisetBatchGrad f m x = (b : ℝ)⁻¹ • (m.1.map (fun i ↦ gradient (f i) x)).sum :=
  rfl

/-- For batch size `b = 0`, `replMultisetBatchGrad` equals `0`. -/
@[simp]
theorem replMultisetBatchGrad_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {N : ℕ} (f : Fin N → E → ℝ)
    (m : Sym (Fin N) 0) (x : E) :
    replMultisetBatchGrad f m x = 0 := by
  simp [replMultisetBatchGrad_def]

/-- Unordered combination-with-repetition batch gradient `replMultisetBatchGrad f m x` equals
`ProbabilityTheory.symMiniBatchAvg (fun i ↦ gradient (f i) x) m`. -/
theorem replMultisetBatchGrad_eq_symMiniBatchAvg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {N b : ℕ} (f : Fin N → E → ℝ)
    (m : Sym (Fin N) b) (x : E) :
    replMultisetBatchGrad f m x =
      ProbabilityTheory.symMiniBatchAvg (fun i ↦ gradient (f i) x) m := by
  rw [replMultisetBatchGrad_def, ProbabilityTheory.symMiniBatchAvg_def]

/-- On a uniform replicated multiset `Sym.replicate b i` with `1 ≤ b`, `replMultisetBatchGrad`
evaluates to `gradient (f i) x`. -/
theorem replMultisetBatchGrad_replicate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {N b : ℕ} (hb : 1 ≤ b)
    (f : Fin N → E → ℝ) (i : Fin N) (x : E) :
    replMultisetBatchGrad f (Sym.replicate b i) x = gradient (f i) x := by
  rw [replMultisetBatchGrad_eq_symMiniBatchAvg]
  exact ProbabilityTheory.symMiniBatchAvg_replicate hb (fun j ↦ gradient (f j) x) i

/-- Differentiability of `replMultisetBatchObj f m` at `x` when every component `f i` is
differentiable at `x`. -/
theorem differentiableAt_replMultisetBatchObj {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N b : ℕ} {f : Fin N → E → ℝ} {m : Sym (Fin N) b} {x : E}
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (replMultisetBatchObj f m) x :=
  (differentiableAt_multiset_sum m.1 f x fun i _ ↦ hf i).const_mul (b : ℝ)⁻¹

/-- The gradient of `replMultisetBatchObj f m` at `x` equals `replMultisetBatchGrad f m x` when
every component `f i` is differentiable at `x`. -/
theorem gradient_replMultisetBatchObj_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {N b : ℕ} {f : Fin N → E → ℝ}
    {m : Sym (Fin N) b} {x : E} (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    gradient (replMultisetBatchObj f m) x = replMultisetBatchGrad f m x := by
  have hgrad : HasGradientAt (replMultisetBatchObj f m) (replMultisetBatchGrad f m x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, replMultisetBatchGrad_def, map_smul]
    exact (hasFDerivAt_multiset_sum m.1 f x fun i _ ↦ hf i).const_mul (b : ℝ)⁻¹
  exact hgrad.gradient

end MultisetReplacementBatch

/-! ### Component gradient variance, SGD iterates, and summable variance control -/

section VarianceAndSGD

/-- The population variance `(N : ℝ)⁻¹ * ∑ i : Fin N, ‖gradient (f i) x - fullGrad N f x‖ ^ 2`
of the individual component gradients at `x : E` (evaluating to `0` when `N = 0`). -/
noncomputable def componentGradVar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (N : ℕ) (f : Fin N → E → ℝ) (x : E) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ‖gradient (f i) x - fullGrad N f x‖ ^ 2

/-- Definitional expansion of `componentGradVar`. -/
theorem componentGradVar_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (N : ℕ) (f : Fin N → E → ℝ) (x : E) :
    componentGradVar N f x =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖gradient (f i) x - fullGrad N f x‖ ^ 2 :=
  rfl

/-- For `N = 0` components, `componentGradVar` equals `0`. -/
@[simp]
theorem componentGradVar_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : Fin 0 → E → ℝ) (x : E) :
    componentGradVar 0 f x = 0 := by
  simp [componentGradVar_def]

/-- Nonnegativity of the component gradient variance `componentGradVar N f x`. -/
theorem componentGradVar_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (N : ℕ) (f : Fin N → E → ℝ) (x : E) :
    0 ≤ componentGradVar N f x := by
  rw [componentGradVar_def]
  positivity

/-- For `1 ≤ N`, `componentGradVar N f x = 0` if and only if every component gradient
`gradient (f i) x` equals the full gradient `fullGrad N f x`. -/
theorem componentGradVar_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} (hN : 1 ≤ N) (f : Fin N → E → ℝ) (x : E) :
    componentGradVar N f x = 0 ↔ ∀ i : Fin N, gradient (f i) x = fullGrad N f x := by
  have hN_ne : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  rw [componentGradVar_def, mul_eq_zero, or_iff_right hN_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

/-- Rewrites `componentGradVar N f x` into the finite-population variance form over
`(Finset.univ : Finset (Fin N))` with mean `ProbabilityTheory.miniBatchAvg`. -/
theorem componentGradVar_eq_popVar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (N : ℕ) (f : Fin N → E → ℝ) (x : E) :
    componentGradVar N f x =
      (#(Finset.univ : Finset (Fin N)) : ℝ)⁻¹ *
        ∑ i ∈ (Finset.univ : Finset (Fin N)),
          ‖gradient (f i) x -
            ProbabilityTheory.miniBatchAvg (fun j ↦ gradient (f j) x) Finset.univ‖ ^ 2 := by
  rw [componentGradVar_def, fullGrad_eq_miniBatchAvg, Finset.card_univ, Fintype.card_fin]

/-- One step `x - α • batchGrad f S x` of stochastic gradient descent with learning rate `α` and
without-replacement mini-batch `S : Finset (Fin N)`. -/
noncomputable def sgdStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} (f : Fin N → E → ℝ) (α : ℝ)
    (S : Finset (Fin N)) (x : E) : E :=
  x - α • batchGrad f S x

/-- Definitional expansion of `sgdStep`. -/
theorem sgdStep_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} (f : Fin N → E → ℝ) (α : ℝ)
    (S : Finset (Fin N)) (x : E) :
    sgdStep f α S x = x - α • batchGrad f S x :=
  rfl

/-- An SGD step with zero learning rate leaves the iterate unchanged. -/
@[simp]
theorem sgdStep_zero_lr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} (f : Fin N → E → ℝ) (S : Finset (Fin N)) (x : E) :
    sgdStep f 0 S x = x := by
  simp [sgdStep_def]

/-- An SGD step with the empty mini-batch `∅` leaves the iterate unchanged. -/
@[simp]
theorem sgdStep_empty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} (f : Fin N → E → ℝ) (α : ℝ) (x : E) :
    sgdStep f α (∅ : Finset (Fin N)) x = x := by
  simp [sgdStep_def]

/-- The sequence of stochastic gradient descent iterates `x^{(k)}` generated from initial point
`x₀ : E` by `x^{(k+1)} = x^{(k)} - α_k • batchGrad f (S k) (x^{(k)})`. -/
noncomputable def sgdIter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} (f : Fin N → E → ℝ) (α : ℕ → ℝ)
    (S : ℕ → Finset (Fin N)) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => sgdStep f (α k) (S k) (sgdIter f α S x₀ k)

/-- At iteration `0`, `sgdIter` equals the initial point `x₀`. -/
@[simp]
theorem sgdIter_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} (f : Fin N → E → ℝ) (α : ℕ → ℝ)
    (S : ℕ → Finset (Fin N)) (x₀ : E) :
    sgdIter f α S x₀ 0 = x₀ :=
  rfl

/-- At iteration `k + 1`, `sgdIter` advances by `sgdIter f α S x₀ k - α k • batchGrad f (S k)
(sgdIter f α S x₀ k)`. -/
@[simp]
theorem sgdIter_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} (f : Fin N → E → ℝ) (α : ℕ → ℝ)
    (S : ℕ → Finset (Fin N)) (x₀ : E) (k : ℕ) :
    sgdIter f α S x₀ (k + 1) =
      sgdIter f α S x₀ k - α k • batchGrad f (S k) (sgdIter f α S x₀ k) :=
  rfl

/-- Rewrites `sgdIter f α S x₀ (k + 1)` in terms of `sgdStep`. -/
theorem sgdIter_succ_eq_sgdStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} (f : Fin N → E → ℝ) (α : ℕ → ℝ)
    (S : ℕ → Finset (Fin N)) (x₀ : E) (k : ℕ) :
    sgdIter f α S x₀ (k + 1) = sgdStep f (α k) (S k) (sgdIter f α S x₀ k) :=
  rfl

/-- Summable variance-control condition for stochastic gradient estimates: there exists a
summable nonnegative sequence `ε : ℕ → ℝ` dominating the batch gradient variance `var : ℕ → ℝ`
at every iteration `k`. -/
def HasSummableVarianceControl (ε var : ℕ → ℝ) : Prop :=
  Summable ε ∧ ∀ k, 0 ≤ ε k ∧ var k ≤ ε k

/-- Definitional equivalence for `HasSummableVarianceControl`. -/
theorem hasSummableVarianceControl_def (ε var : ℕ → ℝ) :
    HasSummableVarianceControl ε var ↔ Summable ε ∧ ∀ k, 0 ≤ ε k ∧ var k ≤ ε k :=
  Iff.rfl

/-- Characterization of `HasSummableVarianceControl` splitting summability, nonnegativity of `ε`,
and pointwise domination `var k ≤ ε k`. -/
theorem hasSummableVarianceControl_iff (ε var : ℕ → ℝ) :
    HasSummableVarianceControl ε var ↔
      Summable ε ∧ (∀ k, 0 ≤ ε k) ∧ (∀ k, var k ≤ ε k) := by
  simp only [hasSummableVarianceControl_def, forall_and]

/-- Summability of the variance tolerance sequence `ε` under `HasSummableVarianceControl`. -/
theorem HasSummableVarianceControl.summable {ε var : ℕ → ℝ}
    (h : HasSummableVarianceControl ε var) : Summable ε :=
  h.1

/-- Pointwise nonnegativity `0 ≤ ε k` of the variance tolerance sequence under
`HasSummableVarianceControl`. -/
theorem HasSummableVarianceControl.nonneg {ε var : ℕ → ℝ}
    (h : HasSummableVarianceControl ε var) (k : ℕ) : 0 ≤ ε k :=
  (h.2 k).1

/-- Pointwise variance domination `var k ≤ ε k` under `HasSummableVarianceControl`. -/
theorem HasSummableVarianceControl.le {ε var : ℕ → ℝ}
    (h : HasSummableVarianceControl ε var) (k : ℕ) : var k ≤ ε k :=
  (h.2 k).2

/-- Under `HasSummableVarianceControl ε var`, the variance tolerance sequence `ε` converges to
`0` as `k → ∞`. -/
theorem HasSummableVarianceControl.tendsto_zero {ε var : ℕ → ℝ}
    (h : HasSummableVarianceControl ε var) : Tendsto ε atTop (𝓝 0) :=
  h.summable.tendsto_atTop_zero

/-- Under `HasSummableVarianceControl ε var`, if `0 ≤ var k` for all `k`, then `var` also
converges to `0` as `k → ∞`. -/
theorem HasSummableVarianceControl.var_tendsto_zero {ε var : ℕ → ℝ}
    (h : HasSummableVarianceControl ε var) (hvar : ∀ k, 0 ≤ var k) :
    Tendsto var atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.tendsto_zero hvar h.le

end VarianceAndSGD

end Papers.arxiv_2506_08758
