module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anh Duc Nguyen, Ilia Markov, Frank
   Zhengqing Wu, Ali Ramezani-Kebrya, Kimon Antonakopoulos, Dan Alistarh, Volkan Cevher,
   "Layer-wise Quantization for Quantized Optimistic Dual Averaging", arXiv:2505.14371 (v1),
   https://arxiv.org/abs/2505.14371v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2505_14371.QodaRecursion

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Multi-Node Batch and Multi-Step Product Probability Spaces for Stochastic QODA

Canonical product probability spaces for $K$-node parallel oracle queries (`NodeBatch`,
`nodeBatchMeasure`, `nodeSample`) and $T$-step sequential QODA executions (`RunHistory`,
`runHistoryMeasure`, `runPrefix`, `runStep`) for `arXiv:2505.14371v1` (*Layer-wise Quantization
for Quantized Optimistic Dual Averaging*):

1. **Product marginal and bilinear helpers**: marginal expectation preservation under
   `Measure.prod` on probability spaces (`integral_comp_fst_prob`, `integral_comp_snd_prob`).
2. **Independent $K$-node batch space**: iterated product sample space `NodeBatch Ω K` with
   `nodeBatchMeasure μ K`, node coordinate projection `nodeSample`, pairwise orthogonality of
   independent zero-mean node feedbacks (`integral_inner_nodeSample_eq_zero_of_ne`), and $1 / K$
   variance reduction (`integral_norm_avg_nodeSample_sq`, `integral_norm_avg_nodeSample_sq_le`).
3. **Sequential $T$-step history space**: iterated product filtration `RunHistory B T` with
   `runHistoryMeasure ν T`, prefix restriction `runPrefix`, step batch extraction `runStep`,
   conditional zero-mean vanishing (`integral_adapted_zero_of_cond_zero`,
   `integral_inner_adapted_eq_zero`), and adapted Pythagoras identity
   (`integral_weighted_norm_add_sq_adapted`).

## Main declarations

- **Independent $K$-node batch space**:
  `Papers.arxiv_2505_14371.NodeBatch`,
  `Papers.arxiv_2505_14371.nodeBatchMeasure`,
  `Papers.arxiv_2505_14371.nodeSample`,
  `Papers.arxiv_2505_14371.measurable_nodeSample`,
  `Papers.arxiv_2505_14371.integrable_comp_nodeSample`,
  `Papers.arxiv_2505_14371.integral_comp_nodeSample`,
  `Papers.arxiv_2505_14371.integral_inner_nodeSample_eq_zero_of_ne`,
  `Papers.arxiv_2505_14371.integral_norm_avg_nodeSample_sq`,
  `Papers.arxiv_2505_14371.integral_norm_avg_nodeSample_sq_le`.
- **Sequential $T$-step history space**:
  `Papers.arxiv_2505_14371.RunHistory`,
  `Papers.arxiv_2505_14371.runHistoryMeasure`,
  `Papers.arxiv_2505_14371.runPrefix`,
  `Papers.arxiv_2505_14371.runStep`,
  `Papers.arxiv_2505_14371.measurable_runPrefix`,
  `Papers.arxiv_2505_14371.measurable_runStep`,
  `Papers.arxiv_2505_14371.integrable_comp_runPrefix`,
  `Papers.arxiv_2505_14371.integral_comp_runPrefix`,
  `Papers.arxiv_2505_14371.integral_adapted_zero_of_cond_zero`,
  `Papers.arxiv_2505_14371.integral_inner_adapted_eq_zero`,
  `Papers.arxiv_2505_14371.integral_weighted_norm_add_sq_adapted`.

## Source correspondence

- `preliminaries.tex`: `\label{assumption:absolute}`, `\label{assumption:relative}`.
- `algorithm.tex`: `\label{alg:Q-OptDA+X}`, `\label{alg:Q-OptDA+}` ($K$-node parallel queries and
  $T$-step sequential feedback).
- `appendix.tex`: `\label{lem:sum_of_noise}`,
  `\label{lem:bound_on_sum_of_square_norms}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators RealInnerProductSpace Topology
open MeasureTheory

namespace Papers.arxiv_2505_14371

/-! ### 1. Product Marginal Helpers on Probability Spaces -/

section ProductMarginals

/-- Integrating `z ↦ f z.1` against `μ.prod ν` when `ν` is a probability measure equals
`∫ x, f x ∂μ`. -/
lemma integral_comp_fst_prob {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure α) [SFinite μ]
    (ν : Measure β) [IsProbabilityMeasure ν] {f : α → F} (hf : Integrable f μ) :
    (∫ z : α × β, f z.1 ∂μ.prod ν) = ∫ x, f x ∂μ := by
  by_cases hF : CompleteSpace F
  · rw [integral_prod (fun z : α × β ↦ f z.1) (hf.comp_fst ν)]
    simp [integral_const, probReal_univ]
  · simp [integral_of_not_completeSpace hF]

/-- Integrating `z ↦ g z.2` against `μ.prod ν` when `μ` is a probability measure equals
`∫ y, g y ∂ν`. -/
lemma integral_comp_snd_prob {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure α) [IsProbabilityMeasure μ]
    (ν : Measure β) [SFinite ν] {g : β → F} (hg : Integrable g ν) :
    (∫ z : α × β, g z.2 ∂μ.prod ν) = ∫ y, g y ∂ν := by
  by_cases hF : CompleteSpace F
  · rw [integral_prod (fun z : α × β ↦ g z.2) (hg.comp_snd μ)]
    simp [integral_const, probReal_univ]
  · simp [integral_of_not_completeSpace hF]

end ProductMarginals

/-! ### 2. Independent $K$-Node Batch Probability Space -/

section NodeBatchSpace

universe u

/-- Iterated $K$-node sample space $\Omega^K$ built from binary products so `Measure.prod` and
Fubini's theorem apply directly. -/
@[expose] def NodeBatch (Ω : Type u) : ℕ → Type u
  | 0 => PUnit
  | K + 1 => NodeBatch Ω K × Ω

/-- Product measurable space on `NodeBatch Ω K`. -/
scoped instance instMeasurableSpaceNodeBatch {Ω : Type u}
    [mΩ : MeasurableSpace Ω] : ∀ K : ℕ, MeasurableSpace (NodeBatch Ω K)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | K + 1 => @Prod.instMeasurableSpace (NodeBatch Ω K) Ω (instMeasurableSpaceNodeBatch K) mΩ

/-- Product measure $\mu^{\otimes K}$ on `NodeBatch Ω K`. -/
@[expose] def nodeBatchMeasure {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) :
    ∀ K : ℕ, Measure (NodeBatch Ω K)
  | 0 => Measure.dirac PUnit.unit
  | K + 1 => @Measure.prod (NodeBatch Ω K) Ω (instMeasurableSpaceNodeBatch K) mΩ
      (nodeBatchMeasure μ K) μ

/-- `nodeBatchMeasure μ K` is a probability measure whenever `μ` is a probability measure. -/
scoped instance instIsProbabilityMeasureNodeBatch {Ω : Type u}
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [hμ : IsProbabilityMeasure μ] :
    ∀ K : ℕ, IsProbabilityMeasure (nodeBatchMeasure μ K)
  | 0 => inferInstanceAs (IsProbabilityMeasure (Measure.dirac PUnit.unit))
  | K + 1 => @Measure.prod.instIsProbabilityMeasure (NodeBatch Ω K) Ω
      (instMeasurableSpaceNodeBatch K) mΩ (nodeBatchMeasure μ K) μ
      (instIsProbabilityMeasureNodeBatch μ K) hμ

open scoped Papers.arxiv_2505_14371

/-- Extraction of node $k \in \mathrm{Fin}\ K$'s sample from `NodeBatch Ω K`. -/
@[expose] def nodeSample {Ω : Type u} : ∀ {K : ℕ}, NodeBatch Ω K → Fin K → Ω
  | 0, _, k => k.elim0
  | _ + 1, ωs, k => Fin.lastCases ωs.2 (nodeSample ωs.1) k

@[simp]
private lemma nodeSample_last {Ω : Type u} {K : ℕ} (ωs : NodeBatch Ω (K + 1)) :
    nodeSample ωs (Fin.last K) = ωs.2 := by
  simp [nodeSample]

@[simp]
private lemma nodeSample_castSucc {Ω : Type u} {K : ℕ} (ωs : NodeBatch Ω (K + 1)) (j : Fin K) :
    nodeSample ωs j.castSucc = nodeSample ωs.1 j := by
  simp [nodeSample]

/-- Measurability of `nodeSample` at node $k \in \mathrm{Fin}\ K$. -/
lemma measurable_nodeSample {Ω : Type u} [MeasurableSpace Ω] :
    ∀ {K : ℕ} (k : Fin K), Measurable (fun ωs : NodeBatch Ω K ↦ nodeSample ωs k)
  | 0, k => k.elim0
  | K + 1, k => by
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp only [nodeSample_last]
        exact (measurable_snd : Measurable fun ωs : NodeBatch Ω K × Ω ↦ ωs.2)
      · simp only [nodeSample_castSucc]
        exact (measurable_nodeSample j).comp
          (measurable_fst : Measurable fun ωs : NodeBatch Ω K × Ω ↦ ωs.1)

/-- Integrability of `ωs ↦ f (nodeSample ωs k)` on `nodeBatchMeasure μ K` for integrable `f`. -/
lemma integrable_comp_nodeSample {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {F : Type*} [NormedAddCommGroup F] :
    ∀ {K : ℕ} (k : Fin K) {f : Ω → F}, Integrable f μ →
      Integrable (fun ωs : NodeBatch Ω K ↦ f (nodeSample ωs k)) (nodeBatchMeasure μ K)
  | 0, k, _, _ => k.elim0
  | K + 1, k, f, hf => by
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp only [nodeSample_last]
        exact hf.comp_snd (nodeBatchMeasure μ K)
      · simp only [nodeSample_castSucc]
        exact (integrable_comp_nodeSample μ j hf).comp_fst μ

/-- Marginal expectation identity `∫ ωs, f (nodeSample ωs k) ∂nodeBatchMeasure μ K = ∫ ω, f ω ∂μ`.
-/
theorem integral_comp_nodeSample {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ {K : ℕ} (k : Fin K) {f : Ω → F}, Integrable f μ →
      (∫ ωs : NodeBatch Ω K, f (nodeSample ωs k) ∂nodeBatchMeasure μ K) = ∫ ω, f ω ∂μ
  | 0, k, _, _ => k.elim0
  | K + 1, k, f, hf => by
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp only [nodeSample_last]
        exact integral_comp_snd_prob (nodeBatchMeasure μ K) μ hf
      · simp only [nodeSample_castSucc]
        exact (integral_comp_fst_prob (nodeBatchMeasure μ K) μ
          (integrable_comp_nodeSample μ j hf)).trans (integral_comp_nodeSample μ j hf)

/-- Integrability of `ωs ↦ ⟪f (nodeSample ωs k₁), g (nodeSample ωs k₂)⟫` for distinct nodes
$k_1 \ne k_2$. -/
lemma integrable_inner_nodeSample_of_ne {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∀ {K : ℕ} {k₁ k₂ : Fin K} (_hne : k₁ ≠ k₂) {f g : Ω → E},
      Integrable f μ → Integrable g μ →
      Integrable (fun ωs : NodeBatch Ω K ↦ ⟪f (nodeSample ωs k₁), g (nodeSample ωs k₂)⟫)
        (nodeBatchMeasure μ K)
  | 0, k₁, _, _, _, _, _, _ => k₁.elim0
  | K + 1, k₁, k₂, hne, f, g, hf, hg => by
      revert hne
      refine Fin.lastCases ?_ (fun j₁ ↦ ?_) k₁
      · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun j₂ _ ↦ ?_) k₂
        simp only [nodeSample_last, nodeSample_castSucc]
        have hcomm : (fun ωs : NodeBatch Ω K × Ω ↦ ⟪f ωs.2, g (nodeSample ωs.1 j₂)⟫) =
            fun ωs : NodeBatch Ω K × Ω ↦ ⟪g (nodeSample ωs.1 j₂), f ωs.2⟫ :=
          funext fun _ ↦ real_inner_comm _ _
        change Integrable (fun ωs : NodeBatch Ω K × Ω ↦ ⟪f ωs.2, g (nodeSample ωs.1 j₂)⟫)
          ((nodeBatchMeasure μ K).prod μ)
        rw [hcomm]
        exact (integrable_comp_nodeSample μ j₂ hg).op_fst_snd continuous_inner
          ⟨1, fun x y ↦ by simpa [one_mul] using abs_real_inner_le_norm x y⟩ hf
      · refine Fin.lastCases (fun _ ↦ ?_) (fun j₂ hne' ↦ ?_) k₂
        · simp only [nodeSample_castSucc, nodeSample_last]
          exact (integrable_comp_nodeSample μ j₁ hf).op_fst_snd continuous_inner
            ⟨1, fun x y ↦ by simpa [one_mul] using abs_real_inner_le_norm x y⟩ hg
        · have hj_ne : j₁ ≠ j₂ := fun h ↦ hne' (congrArg Fin.castSucc h)
          simp only [nodeSample_castSucc]
          exact (integrable_inner_nodeSample_of_ne μ hj_ne hf hg).comp_fst μ

/-- Pairwise orthogonality of independent zero-mean node feedbacks across $k_1 \ne k_2$. -/
theorem integral_inner_nodeSample_eq_zero_of_ne {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] :
    ∀ {K : ℕ} {k₁ k₂ : Fin K} (_hne : k₁ ≠ k₂) {f g : Ω → E},
      Integrable f μ → Integrable g μ → (∫ ω, f ω ∂μ) = 0 → (∫ ω, g ω ∂μ) = 0 →
      (∫ ωs : NodeBatch Ω K, ⟪f (nodeSample ωs k₁), g (nodeSample ωs k₂)⟫
        ∂nodeBatchMeasure μ K) = 0
  | 0, k₁, _, _, _, _, _, _, _, _ => k₁.elim0
  | K + 1, k₁, k₂, hne, f, g, hf, hg, hf0, hg0 => by
      revert hne
      refine Fin.lastCases ?_ (fun j₁ ↦ ?_) k₁
      · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun j₂ _ ↦ ?_) k₂
        simp only [nodeSample_last, nodeSample_castSucc]
        have hcomm : (fun ωs : NodeBatch Ω K × Ω ↦ ⟪f ωs.2, g (nodeSample ωs.1 j₂)⟫) =
            fun ωs : NodeBatch Ω K × Ω ↦ innerSL ℝ (g (nodeSample ωs.1 j₂)) (f ωs.2) := by
          ext ωs; exact real_inner_comm _ _
        change (∫ ωs : NodeBatch Ω K × Ω, ⟪f ωs.2, g (nodeSample ωs.1 j₂)⟫
          ∂(nodeBatchMeasure μ K).prod μ) = 0
        rw [hcomm, integral_prod_bilin (innerSL ℝ) (integrable_comp_nodeSample μ j₂ hg) hf, hf0,
          map_zero]
      · refine Fin.lastCases (fun _ ↦ ?_) (fun j₂ hne' ↦ ?_) k₂
        · simp only [nodeSample_castSucc, nodeSample_last]
          change (∫ ωs : NodeBatch Ω K × Ω, innerSL ℝ (f (nodeSample ωs.1 j₁)) (g ωs.2)
            ∂(nodeBatchMeasure μ K).prod μ) = 0
          rw [integral_prod_bilin (innerSL ℝ) (integrable_comp_nodeSample μ j₁ hf) hg, hg0,
            map_zero]
        · have hj_ne : j₁ ≠ j₂ := fun h ↦ hne' (congrArg Fin.castSucc h)
          simp only [nodeSample_castSucc]
          change (∫ ωs : NodeBatch Ω K × Ω, ⟪f (nodeSample ωs.1 j₁), g (nodeSample ωs.1 j₂)⟫
            ∂(nodeBatchMeasure μ K).prod μ) = 0
          rw [integral_comp_fst_prob (nodeBatchMeasure μ K) μ
            (integrable_inner_nodeSample_of_ne μ hj_ne hf hg)]
          exact integral_inner_nodeSample_eq_zero_of_ne μ hj_ne hf hg hf0 hg0

private lemma integrable_finset_sum_batch {ι α : Type*} [MeasurableSpace α] (ν : Measure α)
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_batch {ι α : Type*} [MeasurableSpace α] (ν : Measure α)
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    (∫ ω, (∑ i ∈ s, f i ω) ∂ν) = ∑ i ∈ s, ∫ ω, f i ω ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Integrable (f i) ν := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa (integrable_finset_sum_batch ν s hfs), ih hfs]

/-- Exact variance identity for the $K$-node average of independent zero-mean square-integrable
vectors on `nodeBatchMeasure μ K`. -/
theorem integral_norm_avg_nodeSample_sq {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {K : ℕ} (f : Fin K → Ω → E)
    (hf : ∀ k : Fin K, Integrable (f k) μ)
    (hf2 : ∀ k : Fin K, Integrable (fun ω ↦ ‖f k ω‖ ^ 2) μ)
    (hmean : ∀ k : Fin K, (∫ ω, f k ω ∂μ) = 0) :
    (∫ ωs : NodeBatch Ω K,
        ‖(1 / (K : ℝ)) • ∑ k : Fin K, f k (nodeSample ωs k)‖ ^ 2 ∂nodeBatchMeasure μ K) =
      (1 / (K : ℝ) ^ 2) * ∑ k : Fin K, ∫ ω, ‖f k ω‖ ^ 2 ∂μ := by
  have hint_inner : ∀ k₁ k₂ : Fin K, Integrable
      (fun ωs : NodeBatch Ω K ↦ ⟪f k₁ (nodeSample ωs k₁), f k₂ (nodeSample ωs k₂)⟫)
      (nodeBatchMeasure μ K) := by
    intro k₁ k₂
    by_cases h : k₁ = k₂
    · subst h
      have heq : (fun ωs : NodeBatch Ω K ↦ ⟪f k₁ (nodeSample ωs k₁), f k₁ (nodeSample ωs k₁)⟫) =
          fun ωs : NodeBatch Ω K ↦ ‖f k₁ (nodeSample ωs k₁)‖ ^ 2 := by
        ext ωs; exact real_inner_self_eq_norm_sq _
      rw [heq]
      exact integrable_comp_nodeSample μ k₁ (hf2 k₁)
    · exact integrable_inner_nodeSample_of_ne μ h (hf k₁) (hf k₂)
  have hexp : (fun ωs : NodeBatch Ω K ↦
        ‖(1 / (K : ℝ)) • ∑ k : Fin K, f k (nodeSample ωs k)‖ ^ 2) =
      fun ωs : NodeBatch Ω K ↦ (1 / (K : ℝ) ^ 2) *
        ∑ k₁ : Fin K, ∑ k₂ : Fin K, ⟪f k₁ (nodeSample ωs k₁), f k₂ (nodeSample ωs k₂)⟫ := by
    ext ωs
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, one_div_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1
    exact Finset.sum_congr rfl fun k₁ _ ↦ inner_sum _ _ _
  rw [hexp, integral_const_mul,
    integral_finset_sum_batch (nodeBatchMeasure μ K) Finset.univ
      (fun k₁ _ ↦ integrable_finset_sum_batch (nodeBatchMeasure μ K) Finset.univ
        (fun k₂ _ ↦ hint_inner k₁ k₂))]
  congr 1
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [integral_finset_sum_batch (nodeBatchMeasure μ K) Finset.univ (fun k₂ _ ↦ hint_inner k₁ k₂),
    Finset.sum_eq_single k₁]
  · have heq : (fun ωs : NodeBatch Ω K ↦ ⟪f k₁ (nodeSample ωs k₁), f k₁ (nodeSample ωs k₁)⟫) =
        fun ωs : NodeBatch Ω K ↦ ‖f k₁ (nodeSample ωs k₁)‖ ^ 2 := by
      ext ωs; exact real_inner_self_eq_norm_sq _
    rw [heq]
    exact integral_comp_nodeSample μ k₁ (hf2 k₁)
  · intro k₂ _ hk
    exact integral_inner_nodeSample_eq_zero_of_ne μ hk.symm (hf k₁) (hf k₂) (hmean k₁) (hmean k₂)
  · intro hnot; exact (hnot (Finset.mem_univ k₁)).elim

/-- $1 / K$ variance reduction bound for the $K$-node average of independent zero-mean vectors when
each node's second moment is bounded by $V$. -/
theorem integral_norm_avg_nodeSample_sq_le {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {K : ℕ} (f : Fin K → Ω → E) {V : ℝ}
    (hf : ∀ k : Fin K, Integrable (f k) μ)
    (hf2 : ∀ k : Fin K, Integrable (fun ω ↦ ‖f k ω‖ ^ 2) μ)
    (hmean : ∀ k : Fin K, (∫ ω, f k ω ∂μ) = 0)
    (hvar : ∀ k : Fin K, (∫ ω, ‖f k ω‖ ^ 2 ∂μ) ≤ V) :
    (∫ ωs : NodeBatch Ω K,
        ‖(1 / (K : ℝ)) • ∑ k : Fin K, f k (nodeSample ωs k)‖ ^ 2 ∂nodeBatchMeasure μ K) ≤
      V / (K : ℝ) := by
  rw [integral_norm_avg_nodeSample_sq μ f hf hf2 hmean]
  by_cases hK : K = 0
  · subst hK; simp
  · have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
    calc (1 / (K : ℝ) ^ 2) * ∑ k : Fin K, (∫ ω, ‖f k ω‖ ^ 2 ∂μ)
        ≤ (1 / (K : ℝ) ^ 2) * ∑ _ : Fin K, V :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hvar k) (by positivity)
      _ = V / (K : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hK_pos.ne']

end NodeBatchSpace

/-! ### 3. Sequential $T$-Step History Space and Adapted Orthogonality -/

section RunHistorySpace

universe u

/-- Sequential $T$-step history space $\prod_{s=0}^{T-1} B(s)$ built from binary products. -/
@[expose] def RunHistory (B : ℕ → Type u) : ℕ → Type u
  | 0 => PUnit
  | t + 1 => RunHistory B t × B t

/-- Product measurable space on `RunHistory B t`. -/
scoped instance instMeasurableSpaceRunHistory {B : ℕ → Type u}
    [mB : ∀ t, MeasurableSpace (B t)] : ∀ t : ℕ, MeasurableSpace (RunHistory B t)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | t + 1 => @Prod.instMeasurableSpace (RunHistory B t) (B t) (instMeasurableSpaceRunHistory t)
      (mB t)

/-- Product probability measure $\bigotimes_{s=0}^{t-1} \nu_s$ on `RunHistory B t`. -/
@[expose] def runHistoryMeasure {B : ℕ → Type u} [mB : ∀ t, MeasurableSpace (B t)]
    (ν : ∀ t, Measure (B t)) : ∀ t : ℕ, Measure (RunHistory B t)
  | 0 => Measure.dirac PUnit.unit
  | t + 1 => @Measure.prod (RunHistory B t) (B t) (instMeasurableSpaceRunHistory t) (mB t)
      (runHistoryMeasure ν t) (ν t)

/-- `runHistoryMeasure ν t` is a probability measure whenever every step measure `ν s` is a
probability measure. -/
scoped instance instIsProbabilityMeasureRunHistory {B : ℕ → Type u}
    [mB : ∀ t, MeasurableSpace (B t)] (ν : ∀ t, Measure (B t))
    [hν : ∀ t, IsProbabilityMeasure (ν t)] :
    ∀ t : ℕ, IsProbabilityMeasure (runHistoryMeasure ν t)
  | 0 => inferInstanceAs (IsProbabilityMeasure (Measure.dirac PUnit.unit))
  | t + 1 => @Measure.prod.instIsProbabilityMeasure (RunHistory B t) (B t)
      (instMeasurableSpaceRunHistory t) (mB t) (runHistoryMeasure ν t) (ν t)
      (instIsProbabilityMeasureRunHistory ν t) (hν t)

/-- Prefix projection from `RunHistory B T` to `RunHistory B s` for $s \le T$. -/
@[expose] def runPrefix {B : ℕ → Type u} : ∀ {s T : ℕ}, s ≤ T → RunHistory B T → RunHistory B s
  | s, 0, hs, ω => by
      have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
      exact hs0 ▸ ω
  | s, t + 1, hs, ω =>
      if hEq : s = t + 1 then hEq ▸ ω
      else runPrefix (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hs hEq)) ω.1

/-- At $s = T$, `runPrefix le_rfl` is the identity. -/
@[simp]
lemma runPrefix_rfl {B : ℕ → Type u} :
    ∀ {T : ℕ} (ω : RunHistory B T), runPrefix (le_rfl : T ≤ T) ω = ω
  | 0, _ => rfl
  | _ + 1, _ => by simp [runPrefix]

/-- Step projection `runPrefix` through `t + 1` when $s \le t$. -/
lemma runPrefix_succ_of_le {B : ℕ → Type u} {s t : ℕ} (hs : s ≤ t)
    (ω : RunHistory B (t + 1)) :
    runPrefix (Nat.le_succ_of_le hs) ω = runPrefix hs ω.1 := by
  have hne : s ≠ t + 1 := by omega
  simp [runPrefix, hne]

/-- Extraction of the step-$s$ batch sample from `RunHistory B T` for $s < T$. -/
@[expose] def runStep {B : ℕ → Type u} {s T : ℕ} (hlt : s < T) (ω : RunHistory B T) : B s :=
  (runPrefix (Nat.succ_le_of_lt hlt) ω).2

/-- Definitional unfolding of `runStep`. -/
lemma runStep_def {B : ℕ → Type u} {s T : ℕ} (hlt : s < T) (ω : RunHistory B T) :
    runStep hlt ω = (runPrefix (Nat.succ_le_of_lt hlt) ω).2 := rfl

/-- The history component of `runPrefix (Nat.succ_le_of_lt hlt) ω` equals
`runPrefix (Nat.le_of_lt hlt) ω`. -/
lemma runPrefix_succ_fst {B : ℕ → Type u} :
    ∀ {s T : ℕ} (hlt : s < T) (ω : RunHistory B T),
      (runPrefix (Nat.succ_le_of_lt hlt) ω).1 = runPrefix (Nat.le_of_lt hlt) ω
  | _, 0, hlt, _ => (Nat.not_lt_zero _ hlt).elim
  | s, t + 1, hlt, ω => by
      by_cases hEq : s + 1 = t + 1
      · obtain rfl : s = t := Nat.succ.inj hEq
        rw [runPrefix_rfl, runPrefix_succ_of_le le_rfl, runPrefix_rfl]
      · have hle1 : s + 1 ≤ t := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne
          (Nat.succ_le_of_lt hlt) hEq)
        have hlt' : s < t := hle1
        rw [runPrefix_succ_of_le hle1, runPrefix_succ_of_le (Nat.le_of_lt hlt')]
        exact runPrefix_succ_fst hlt' ω.1

/-- Measurability of `runPrefix hs`. -/
lemma measurable_runPrefix {B : ℕ → Type u} [∀ t, MeasurableSpace (B t)] :
    ∀ {s T : ℕ} (hs : s ≤ T), Measurable (runPrefix (B := B) hs)
  | s, 0, hs => by
      have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
      subst hs0
      exact measurable_id
  | s, t + 1, hs => by
      by_cases hEq : s = t + 1
      · subst hEq
        have hid : runPrefix (B := B) hs = id := funext runPrefix_rfl
        rw [hid]
        exact measurable_id
      · have hle : s ≤ t := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hs hEq)
        have hrew : runPrefix (B := B) hs = fun ω : RunHistory B t × B t ↦ runPrefix hle ω.1 :=
          funext fun ω ↦ runPrefix_succ_of_le hle ω
        rw [hrew]
        exact (measurable_runPrefix hle).comp
          (measurable_fst : Measurable fun ω : RunHistory B t × B t ↦ ω.1)

/-- Measurability of `runStep hlt`. -/
lemma measurable_runStep {B : ℕ → Type u} [∀ t, MeasurableSpace (B t)] {s T : ℕ} (hlt : s < T) :
    Measurable (runStep (B := B) hlt) := by
  change Measurable (fun ω : RunHistory B T ↦ (runPrefix (Nat.succ_le_of_lt hlt) ω).2)
  exact (measurable_snd : Measurable fun p : RunHistory B s × B s ↦ p.2).comp
    (measurable_runPrefix (Nat.succ_le_of_lt hlt))

/-- Integrability preservation along `runPrefix hs`. -/
lemma integrable_comp_runPrefix {B : ℕ → Type u} [∀ t, MeasurableSpace (B t)]
    (ν : ∀ t, Measure (B t)) [∀ t, IsProbabilityMeasure (ν t)]
    {F : Type*} [NormedAddCommGroup F] :
    ∀ {s T : ℕ} (hs : s ≤ T) {f : RunHistory B s → F},
      Integrable f (runHistoryMeasure ν s) →
      Integrable (fun ω : RunHistory B T ↦ f (runPrefix hs ω)) (runHistoryMeasure ν T)
  | s, 0, hs, f, hf => by
      have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
      subst hs0
      simpa using hf
  | s, t + 1, hs, f, hf => by
      by_cases hEq : s = t + 1
      · subst hEq
        simpa using hf
      · have hle : s ≤ t := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hs hEq)
        have hrew : (fun ω : RunHistory B (t + 1) ↦ f (runPrefix hs ω)) =
            fun ω : RunHistory B t × B t ↦ f (runPrefix hle ω.1) :=
          funext fun ω ↦ congrArg f (runPrefix_succ_of_le hle ω)
        rw [hrew]
        exact (integrable_comp_runPrefix ν hle hf).comp_fst (ν t)

/-- Marginal integral identity along `runPrefix hs`. -/
theorem integral_comp_runPrefix {B : ℕ → Type u} [∀ t, MeasurableSpace (B t)]
    (ν : ∀ t, Measure (B t)) [∀ t, IsProbabilityMeasure (ν t)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ {s T : ℕ} (hs : s ≤ T) {f : RunHistory B s → F},
      Integrable f (runHistoryMeasure ν s) →
      (∫ ω : RunHistory B T, f (runPrefix hs ω) ∂runHistoryMeasure ν T) =
        ∫ h : RunHistory B s, f h ∂runHistoryMeasure ν s
  | s, 0, hs, f, _ => by
      have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
      subst hs0
      simp
  | s, t + 1, hs, f, hf => by
      by_cases hEq : s = t + 1
      · subst hEq
        simp
      · have hle : s ≤ t := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hs hEq)
        have hrew : (fun ω : RunHistory B (t + 1) ↦ f (runPrefix hs ω)) =
            fun ω : RunHistory B t × B t ↦ f (runPrefix hle ω.1) :=
          funext fun ω ↦ congrArg f (runPrefix_succ_of_le hle ω)
        rw [hrew]
        change (∫ ω : RunHistory B t × B t, f (runPrefix hle ω.1)
          ∂(runHistoryMeasure ν t).prod (ν t)) = _
        exact (integral_comp_fst_prob (runHistoryMeasure ν t) (ν t)
          (integrable_comp_runPrefix ν hle hf)).trans (integral_comp_runPrefix ν hle hf)

/-- Tower property for conditionally zero-mean functions at step $s < T$: if
`∫ b, g (h, b) ∂ν s = 0` for every prefix `h : RunHistory B s`, then `g ∘ runPrefix` integrates to
`0` on `RunHistory B T`. -/
theorem integral_adapted_zero_of_cond_zero {B : ℕ → Type u} [∀ t, MeasurableSpace (B t)]
    (ν : ∀ t, Measure (B t)) [∀ t, IsProbabilityMeasure (ν t)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s T : ℕ} (hlt : s < T) {g : RunHistory B s × B s → F}
    (hg : Integrable g (runHistoryMeasure ν (s + 1)))
    (hcond : ∀ h : RunHistory B s, (∫ b : B s, g (h, b) ∂ν s) = 0) :
    (∫ ω : RunHistory B T, g (runPrefix (Nat.succ_le_of_lt hlt) ω) ∂runHistoryMeasure ν T) = 0 := by
  rw [integral_comp_runPrefix ν (Nat.succ_le_of_lt hlt) hg]
  change (∫ hb : RunHistory B s × B s, g hb ∂(runHistoryMeasure ν s).prod (ν s)) = 0
  rw [integral_prod g hg]
  simp [hcond]

/-- Conditional orthogonality between an adapted vector `w` depending on `RunHistory B s` and a
conditionally zero-mean step-$s$ vector `u`. -/
theorem integral_inner_adapted_eq_zero {B : ℕ → Type u} [∀ t, MeasurableSpace (B t)]
    (ν : ∀ t, Measure (B t)) [∀ t, IsProbabilityMeasure (ν t)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {s T : ℕ} (hlt : s < T) (w : RunHistory B s → E) (u : RunHistory B s → B s → E)
    (hint : Integrable (fun hb : RunHistory B s × B s ↦ ⟪w hb.1, u hb.1 hb.2⟫)
      (runHistoryMeasure ν (s + 1)))
    (hu_int : ∀ h : RunHistory B s, Integrable (u h) (ν s))
    (hu_zero : ∀ h : RunHistory B s, (∫ b : B s, u h b ∂ν s) = 0) :
    (∫ ω : RunHistory B T,
        ⟪w (runPrefix (Nat.le_of_lt hlt) ω), u (runPrefix (Nat.le_of_lt hlt) ω) (runStep hlt ω)⟫
      ∂runHistoryMeasure ν T) = 0 := by
  have hrew : (fun ω : RunHistory B T ↦
        ⟪w (runPrefix (Nat.le_of_lt hlt) ω), u (runPrefix (Nat.le_of_lt hlt) ω) (runStep hlt ω)⟫) =
      fun ω : RunHistory B T ↦
        (fun hb : RunHistory B s × B s ↦ ⟪w hb.1, u hb.1 hb.2⟫)
          (runPrefix (Nat.succ_le_of_lt hlt) ω) := by
    ext ω
    simp [runStep_def, runPrefix_succ_fst hlt ω]
  rw [hrew]
  refine integral_adapted_zero_of_cond_zero ν hlt hint fun h ↦ ?_
  change (∫ b : B s, innerSL ℝ (w h) (u h b) ∂ν s) = 0
  rw [(innerSL ℝ (w h)).integral_comp_comm (hu_int h), hu_zero h, map_zero]

/-- Weighted Pythagoras identity for an adapted scalar weight `c : RunHistory B s → ℝ`, adapted
mean `a : RunHistory B s → E`, and conditionally zero-mean noise `u : RunHistory B s → B s → E`. -/
theorem integral_weighted_norm_add_sq_adapted {B : ℕ → Type u} [∀ t, MeasurableSpace (B t)]
    (ν : ∀ t, Measure (B t)) [∀ t, IsProbabilityMeasure (ν t)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {s T : ℕ} (hlt : s < T) (c : RunHistory B s → ℝ)
    (a : RunHistory B s → E) (u : RunHistory B s → B s → E)
    (ha2 : Integrable (fun hb : RunHistory B s × B s ↦ c hb.1 * ‖a hb.1‖ ^ 2)
      (runHistoryMeasure ν (s + 1)))
    (hu2 : Integrable (fun hb : RunHistory B s × B s ↦ c hb.1 * ‖u hb.1 hb.2‖ ^ 2)
      (runHistoryMeasure ν (s + 1)))
    (hcross : Integrable (fun hb : RunHistory B s × B s ↦ ⟪(2 * c hb.1) • a hb.1, u hb.1 hb.2⟫)
      (runHistoryMeasure ν (s + 1)))
    (hu_int : ∀ h : RunHistory B s, Integrable (u h) (ν s))
    (hu_zero : ∀ h : RunHistory B s, (∫ b : B s, u h b ∂ν s) = 0) :
    (∫ ω : RunHistory B T,
        c (runPrefix (Nat.le_of_lt hlt) ω) *
          ‖a (runPrefix (Nat.le_of_lt hlt) ω) +
            u (runPrefix (Nat.le_of_lt hlt) ω) (runStep hlt ω)‖ ^ 2
      ∂runHistoryMeasure ν T) =
    (∫ ω : RunHistory B T,
        c (runPrefix (Nat.le_of_lt hlt) ω) * ‖a (runPrefix (Nat.le_of_lt hlt) ω)‖ ^ 2
      ∂runHistoryMeasure ν T) +
    (∫ ω : RunHistory B T,
        c (runPrefix (Nat.le_of_lt hlt) ω) *
          ‖u (runPrefix (Nat.le_of_lt hlt) ω) (runStep hlt ω)‖ ^ 2
      ∂runHistoryMeasure ν T) := by
  let fa2 : RunHistory B T → ℝ := fun ω ↦
    c (runPrefix (Nat.le_of_lt hlt) ω) * ‖a (runPrefix (Nat.le_of_lt hlt) ω)‖ ^ 2
  let fu2 : RunHistory B T → ℝ := fun ω ↦
    c (runPrefix (Nat.le_of_lt hlt) ω) *
      ‖u (runPrefix (Nat.le_of_lt hlt) ω) (runStep hlt ω)‖ ^ 2
  let fcross : RunHistory B T → ℝ := fun ω ↦
    ⟪(2 * c (runPrefix (Nat.le_of_lt hlt) ω)) • a (runPrefix (Nat.le_of_lt hlt) ω),
      u (runPrefix (Nat.le_of_lt hlt) ω) (runStep hlt ω)⟫
  have hexp : (fun ω : RunHistory B T ↦
        c (runPrefix (Nat.le_of_lt hlt) ω) *
          ‖a (runPrefix (Nat.le_of_lt hlt) ω) +
            u (runPrefix (Nat.le_of_lt hlt) ω) (runStep hlt ω)‖ ^ 2) =
      fun ω : RunHistory B T ↦ (fa2 ω + fu2 ω) + fcross ω := by
    ext ω
    dsimp [fa2, fu2, fcross]
    rw [norm_add_sq_real, inner_smul_left, RCLike.conj_to_real]
    ring
  have ha2_T : Integrable fa2 (runHistoryMeasure ν T) := by
    have hrew : fa2 = fun ω : RunHistory B T ↦
        (fun hb : RunHistory B s × B s ↦ c hb.1 * ‖a hb.1‖ ^ 2)
          (runPrefix (Nat.succ_le_of_lt hlt) ω) := by
      ext ω; simp [fa2, runPrefix_succ_fst hlt ω]
    rw [hrew]; exact integrable_comp_runPrefix ν (Nat.succ_le_of_lt hlt) ha2
  have hu2_T : Integrable fu2 (runHistoryMeasure ν T) := by
    have hrew : fu2 = fun ω : RunHistory B T ↦
        (fun hb : RunHistory B s × B s ↦ c hb.1 * ‖u hb.1 hb.2‖ ^ 2)
          (runPrefix (Nat.succ_le_of_lt hlt) ω) := by
      ext ω; simp [fu2, runStep_def, runPrefix_succ_fst hlt ω]
    rw [hrew]; exact integrable_comp_runPrefix ν (Nat.succ_le_of_lt hlt) hu2
  have hcross_T : Integrable fcross (runHistoryMeasure ν T) := by
    have hrew : fcross = fun ω : RunHistory B T ↦
        (fun hb : RunHistory B s × B s ↦ ⟪(2 * c hb.1) • a hb.1, u hb.1 hb.2⟫)
          (runPrefix (Nat.succ_le_of_lt hlt) ω) := by
      ext ω; simp [fcross, runStep_def, runPrefix_succ_fst hlt ω]
    rw [hrew]; exact integrable_comp_runPrefix ν (Nat.succ_le_of_lt hlt) hcross
  have h12 : Integrable (fun ω : RunHistory B T ↦ fa2 ω + fu2 ω) (runHistoryMeasure ν T) :=
    ha2_T.add hu2_T
  rw [hexp, integral_add h12 hcross_T, integral_add ha2_T hu2_T]
  have hzero : (∫ ω : RunHistory B T, fcross ω ∂runHistoryMeasure ν T) = 0 :=
    integral_inner_adapted_eq_zero ν hlt (fun h ↦ (2 * c h) • a h) u hcross hu_int hu_zero
  rw [hzero, add_zero]

end RunHistorySpace

end Papers.arxiv_2505_14371
