module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Alcalde, Giovanni Fantuzzi, Enrique
   Zuazua, "Exact Sequence Interpolation with Transformers", arXiv:2502.02270 (v4),
   https://arxiv.org/abs/2502.02270v4, DOI: https://doi.org/10.1007/s44439-026-00005-y. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The Transformer Architecture and Sequence Interpolation Problem

This module formalizes, under standard Lean axioms, the geometric carriers, sequence Hausdorff
distance, admissible sequential datasets, feed-forward layers, hardmax and softmax self-attention
layers, transformer blocks, and multi-block transformer architectures from Sections 1, 3, 6, and 7
of Albert Alcalde, Giovanni Fantuzzi, and Enrique Zuazua, *Exact Sequence Interpolation with
Transformers* (`arXiv:2502.02270v4`).

## Main declarations

* `Token`, `TokenSeq`, `tokenSet`, `seqHausdorffDist`, `range_eq_singleton_iff`: Euclidean tokens
  $\mathbb{R}^d$, finite token sequences $X \in (\mathbb{R}^d)^n$, underlying token sets, the
  discrete Hausdorff distance $d_H(X, Y)$ (`seqHausdorffDist_eq_zero_iff`), and singleton reduction.
* `SeqDataset`, `IsAdmissibleDataset`: sequential
  datasets $\{(X^j, Y^j)\}_{j \in [N]}$ and the standing dataset assumptions.
* `matVec`, `rankOneMat`, `inner_matVec_transpose_mul`, `reluVec`, `FFLayer`: matrix-vector action,
  rank-one outer products $u v^\top$, query-key factorization $A = K^\top Q$, coordinatewise ReLU
  activation, and feed-forward layers.
* `SALayer`, `SALayer.InSubspacesVA`, `hardmaxCluster`, `hardmaxWeight`, `hardmaxMean`,
  `softmaxWeight`, `softmaxMean`: single-head self-attention layers, fixed subspaces
  $\mathcal{V}, \mathcal{A}$, low-rank or scalar structure, and zero-temperature convergence.
* `TransformerBlock`, `Transformer`, `SAFirstBlock`, `SAFirstTransformer`,
  `exists_saFirst_eq_evalHardmax_and_evalSoftmax`: transformer blocks
  $\mathbb{TB}^k = \mathbb{SA}^k \circ \mathbb{FF}^k$, block-order invariance for
  $\mathbb{FF}^k \circ \mathbb{SA}^k$, width/depth padding, parameter count, and equivariance.
* `evalFFOnly`, `not_exists_evalFFOnly_interp_of_shared_token`, `MultiHeadSALayer`, `prefixSeq`:
  feed-forward-only impossibility, multi-head self-attention, and causal prefix reformulation.

## Source correspondence

* Section 1.2 (`\label{ss:prob.statement}`, Problem 1.2 /
  `\label{pb:exactInterp}`, Remark 1.4, Assumption 1.5 / `\label{ass:dataset}`): `Token`,
  `TokenSeq`, `seqHausdorffDist`, `seqHausdorffDist_eq_zero_iff`, `range_eq_singleton_iff`,
  `SeqDataset`, `IsAdmissibleDataset`.
* Section 1.5: `evalFFOnly`,
  `not_exists_evalFFOnly_interp_of_shared_token`.
* Section 3.1: `reluVec`, `FFLayer`, `FFLayer.evalToken`, `FFLayer.evalSeq`, `FFLayer.padWidth`.
* Section 3.2 (`\label{sss:SAlayers}`, query-key parameterization $A = K^\top Q$): `SALayer`,
  `inner_matVec_transpose_mul`, `hardmaxCluster`, `hardmaxWeight`, `hardmaxMean`,
  `SALayer.evalHardmax`, `softmaxWeight`, `softmaxMean`, `SALayer.evalSoftmax`.
* Section 3.3 (`\label{ss:theTransformer}`, subspaces $\mathcal{V},
  \mathcal{A}$, and block-order invariance): `TransformerBlock`, `Transformer`,
  `Transformer.evalHardmax`, `Transformer.evalSoftmax`, `Transformer.effectiveParamCount`,
  `SALayer.InSubspacesVA`, `TransformerBlock.InSubspacesVA`, `Transformer.InSubspacesVA`,
  `SAFirstBlock`, `SAFirstTransformer`, `exists_saFirst_eq_evalHardmax_and_evalSoftmax`.
* Section 6.1: `tendsto_softmaxWeight_nhdsWithin_zero`,
  `tendsto_softmaxMean_nhdsWithin_zero`, `SALayer.tendsto_evalSoftmax_nhdsWithin_zero`,
  `tendsto_softmaxMean_of_hardmaxCluster_eq_singleton`,
  `SALayer.tendsto_evalSoftmax_of_hardmaxCluster_eq_singleton`.
* Section 7.2.3–7.2.4: `MultiHeadSALayer`,
  `prefixSeq`, `causalHardmaxFromPrefix`, `causalSoftmaxFromPrefix`.

## Formalization notes

None.
-/

@[expose] public section

open scoped RealInnerProductSpace Matrix BigOperators Topology

namespace Papers.arxiv_2502_02270

/-! ### Section 1.2: Tokens, Sequences, and Hausdorff Distance -/

/-- A token in $\mathbb{R}^d$ equipped with the Euclidean ($\ell^2$) norm and inner product. -/
abbrev Token (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- A finite sequence of $n$ tokens in $\mathbb{R}^d$. -/
abbrev TokenSeq (d n : ℕ) : Type := Fin n → Token d

/-- The underlying set of tokens $\{x_1, \dots, x_n\} \subset \mathbb{R}^d$ of a token sequence. -/
def tokenSet {d n : ℕ} (X : TokenSeq d n) : Set (Token d) := Set.range X

theorem tokenSet_def {d n : ℕ} (X : TokenSeq d n) : tokenSet X = Set.range X := rfl

@[simp] theorem mem_tokenSet_iff {d n : ℕ} {X : TokenSeq d n} {x : Token d} :
    x ∈ tokenSet X ↔ ∃ i : Fin n, X i = x := Iff.rfl

/-- The discrete Hausdorff distance between two non-empty finite sequences $X \in (\mathbb{R}^d)^n$
and $Y \in (\mathbb{R}^d)^m$:
$d_H(X, Y) = \max(\max_i \min_j \|X_i - Y_j\|_2, \max_j \min_i \|X_i - Y_j\|_2)$. -/
noncomputable def seqHausdorffDist {d n m : ℕ} [NeZero n] [NeZero m]
    (X : TokenSeq d n) (Y : TokenSeq d m) : ℝ :=
  max (Finset.univ.sup' Finset.univ_nonempty fun i ↦
      Finset.univ.inf' Finset.univ_nonempty fun j ↦ ‖X i - Y j‖)
    (Finset.univ.sup' Finset.univ_nonempty fun j ↦
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ ‖X i - Y j‖)

theorem seqHausdorffDist_def {d n m : ℕ} [NeZero n] [NeZero m]
    (X : TokenSeq d n) (Y : TokenSeq d m) :
    seqHausdorffDist X Y = max (Finset.univ.sup' Finset.univ_nonempty fun i ↦
        Finset.univ.inf' Finset.univ_nonempty fun j ↦ ‖X i - Y j‖)
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦
        Finset.univ.inf' Finset.univ_nonempty fun i ↦ ‖X i - Y j‖) := rfl

/-- The discrete Hausdorff distance between any two non-empty token sequences is non-negative. -/
theorem seqHausdorffDist_nonneg {d n m : ℕ} [NeZero n] [NeZero m]
    (X : TokenSeq d n) (Y : TokenSeq d m) : 0 ≤ seqHausdorffDist X Y := by
  have h0 : (0 : ℝ) ≤ Finset.univ.inf' Finset.univ_nonempty fun j : Fin m ↦ ‖X 0 - Y j‖ :=
    Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ norm_nonneg _
  have h1 : (0 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
      Finset.univ.inf' Finset.univ_nonempty fun j : Fin m ↦ ‖X i - Y j‖ :=
    le_trans h0 (Finset.le_sup'
      (fun i : Fin n ↦ Finset.univ.inf' Finset.univ_nonempty fun j : Fin m ↦ ‖X i - Y j‖)
      (Finset.mem_univ (0 : Fin n)))
  exact le_trans h1 (le_max_left _ _)

/-- The discrete Hausdorff distance between non-empty token sequences is symmetric. -/
theorem seqHausdorffDist_comm {d n m : ℕ} [NeZero n] [NeZero m]
    (X : TokenSeq d n) (Y : TokenSeq d m) : seqHausdorffDist X Y = seqHausdorffDist Y X := by
  simp only [seqHausdorffDist, norm_sub_rev, max_comm]

/-- The discrete Hausdorff distance between two non-empty token sequences vanishes if and only if
their underlying token sets coincide. -/
theorem seqHausdorffDist_eq_zero_iff {d n m : ℕ} [NeZero n] [NeZero m]
    (X : TokenSeq d n) (Y : TokenSeq d m) :
    seqHausdorffDist X Y = 0 ↔ Set.range X = Set.range Y := by
  have hmax : seqHausdorffDist X Y = 0 ↔
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
        Finset.univ.inf' Finset.univ_nonempty fun j : Fin m ↦ ‖X i - Y j‖) ≤ 0 ∧
      (Finset.univ.sup' Finset.univ_nonempty fun j : Fin m ↦
        Finset.univ.inf' Finset.univ_nonempty fun i : Fin n ↦ ‖X i - Y j‖) ≤ 0 := by
    rw [← max_le_iff]
    exact ⟨fun h ↦ le_of_eq h, fun h ↦ le_antisymm h (seqHausdorffDist_nonneg X Y)⟩
  rw [hmax, Finset.sup'_le_iff, Finset.sup'_le_iff, Set.Subset.antisymm_iff]
  apply and_congr
  · constructor
    · rintro h _ ⟨i, rfl⟩
      have hi := h i (Finset.mem_univ i); rw [Finset.inf'_le_iff] at hi
      rcases hi with ⟨j, _, hj⟩; exact ⟨j, (sub_eq_zero.mp (norm_le_zero_iff.mp hj)).symm⟩
    · intro h i _; rcases h ⟨i, rfl⟩ with ⟨j, hj⟩
      rw [Finset.inf'_le_iff]; exact ⟨j, Finset.mem_univ j, by simp [hj]⟩
  · constructor
    · rintro h _ ⟨j, rfl⟩
      have hj := h j (Finset.mem_univ j); rw [Finset.inf'_le_iff] at hj
      rcases hj with ⟨i, _, hi⟩; exact ⟨i, sub_eq_zero.mp (norm_le_zero_iff.mp hi)⟩
    · intro h j _; rcases h ⟨j, rfl⟩ with ⟨i, hi⟩
      rw [Finset.inf'_le_iff]; exact ⟨i, Finset.mem_univ i, by simp [hi]⟩

@[simp] theorem seqHausdorffDist_self {d n : ℕ} [NeZero n] (X : TokenSeq d n) :
    seqHausdorffDist X X = 0 := (seqHausdorffDist_eq_zero_iff X X).mpr rfl

/-- The discrete sequence Hausdorff distance coincides with Mathlib's `Metric.hausdorffDist`
between the underlying finite token sets `Set.range X` and `Set.range Y`. -/
theorem seqHausdorffDist_eq_hausdorffDist {d n m : ℕ} [NeZero n] [NeZero m]
    (X : TokenSeq d n) (Y : TokenSeq d m) :
    seqHausdorffDist X Y = Metric.hausdorffDist (Set.range X) (Set.range Y) := by
  apply le_antisymm
  · have hfin : Metric.hausdorffEDist (Set.range X) (Set.range Y) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (Set.range_nonempty X) (Set.range_nonempty Y)
        (Set.finite_range X).isBounded (Set.finite_range Y).isBounded
    have hfin' : Metric.hausdorffEDist (Set.range Y) (Set.range X) ≠ ⊤ := by
      rwa [Metric.hausdorffEDist_comm]
    refine max_le (Finset.sup'_le _ _ fun i _ ↦ ?_) (Finset.sup'_le _ _ fun j _ ↦ ?_)
    · obtain ⟨y, ⟨j, rfl⟩, hy⟩ := (Set.finite_range Y).isCompact.exists_infDist_eq_dist
        (Set.range_nonempty Y) (X i)
      have hle : Finset.univ.inf' Finset.univ_nonempty (fun k : Fin m ↦ ‖X i - Y k‖) ≤
          Metric.infDist (X i) (Set.range Y) := by
        rw [hy, dist_eq_norm]
        exact Finset.inf'_le (fun k : Fin m ↦ ‖X i - Y k‖) (Finset.mem_univ j)
      exact hle.trans (Metric.infDist_le_hausdorffDist_of_mem (Set.mem_range_self i) hfin)
    · obtain ⟨x, ⟨i, rfl⟩, hx⟩ := (Set.finite_range X).isCompact.exists_infDist_eq_dist
        (Set.range_nonempty X) (Y j)
      have hle : Finset.univ.inf' Finset.univ_nonempty (fun k : Fin n ↦ ‖X k - Y j‖) ≤
          Metric.infDist (Y j) (Set.range X) := by
        rw [hx, dist_comm, dist_eq_norm]
        exact Finset.inf'_le (fun k : Fin n ↦ ‖X k - Y j‖) (Finset.mem_univ i)
      rw [Metric.hausdorffDist_comm]
      exact hle.trans (Metric.infDist_le_hausdorffDist_of_mem (Set.mem_range_self j) hfin')
  · refine Metric.hausdorffDist_le_of_mem_dist (seqHausdorffDist_nonneg X Y) ?_ ?_
    · rintro _ ⟨i, rfl⟩
      obtain ⟨j, _, hj⟩ :=
        Finset.exists_mem_eq_inf' Finset.univ_nonempty fun j : Fin m ↦ ‖X i - Y j‖
      refine ⟨Y j, ⟨j, rfl⟩, ?_⟩
      rw [dist_eq_norm, ← hj]
      exact (Finset.le_sup' (fun i : Fin n ↦
        Finset.univ.inf' Finset.univ_nonempty fun j : Fin m ↦ ‖X i - Y j‖)
        (Finset.mem_univ i)).trans (le_max_left _ _)
    · rintro _ ⟨j, rfl⟩
      obtain ⟨i, _, hi⟩ :=
        Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i : Fin n ↦ ‖X i - Y j‖
      refine ⟨X i, ⟨i, rfl⟩, ?_⟩
      rw [dist_comm, dist_eq_norm, ← hi]
      exact (Finset.le_sup' (fun j : Fin m ↦
        Finset.univ.inf' Finset.univ_nonempty fun i : Fin n ↦ ‖X i - Y j‖)
        (Finset.mem_univ j)).trans (le_max_right _ _)

private lemma sup'_univ_comp_equiv {α : Type*} [Fintype α] [Nonempty α]
    {β : Type*} [Fintype β] [Nonempty β] (e : α ≃ β) (f : β → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun a ↦ f (e a)) =
      Finset.univ.sup' Finset.univ_nonempty f := by
  apply le_antisymm
  · rw [Finset.sup'_le_iff]; intro a _; exact Finset.le_sup' f (Finset.mem_univ (e a))
  · rw [Finset.sup'_le_iff]; intro b _
    have hb : f b = f (e (e.symm b)) := by simp
    exact hb ▸ Finset.le_sup' (fun a ↦ f (e a)) (Finset.mem_univ (e.symm b))

private lemma inf'_univ_comp_equiv {α : Type*} [Fintype α] [Nonempty α]
    {β : Type*} [Fintype β] [Nonempty β] (e : α ≃ β) (f : β → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (fun a ↦ f (e a)) =
      Finset.univ.inf' Finset.univ_nonempty f := by
  apply le_antisymm
  · rw [Finset.le_inf'_iff]; intro b _
    have hb : f b = f (e (e.symm b)) := by simp
    exact hb ▸ Finset.inf'_le (fun a ↦ f (e a)) (Finset.mem_univ (e.symm b))
  · rw [Finset.le_inf'_iff]; intro a _; exact Finset.inf'_le f (Finset.mem_univ (e a))

/-- The discrete Hausdorff distance is invariant under reindexing the first sequence. -/
theorem seqHausdorffDist_comp_equiv_left {d n n' m : ℕ} [NeZero n] [NeZero n'] [NeZero m]
    (e : Fin n' ≃ Fin n) (X : TokenSeq d n) (Y : TokenSeq d m) :
    seqHausdorffDist (X ∘ e) Y = seqHausdorffDist X Y := by
  unfold seqHausdorffDist; congr 1
  · exact sup'_univ_comp_equiv e fun i ↦ Finset.univ.inf' Finset.univ_nonempty fun j ↦ ‖X i - Y j‖
  · congr 1; ext j; exact inf'_univ_comp_equiv e fun i ↦ ‖X i - Y j‖

/-- The discrete Hausdorff distance is invariant under reindexing the second sequence. -/
theorem seqHausdorffDist_comp_equiv_right {d n m m' : ℕ} [NeZero n] [NeZero m] [NeZero m']
    (e : Fin m' ≃ Fin m) (X : TokenSeq d n) (Y : TokenSeq d m) :
    seqHausdorffDist X (Y ∘ e) = seqHausdorffDist X Y := by
  rw [seqHausdorffDist_comm, seqHausdorffDist_comp_equiv_left, seqHausdorffDist_comm]

/-- For any non-empty sequence $X \in (\mathbb{R}^d)^n$, the token set of $X$ is the singleton
$\{y\}$ if and only if every token $X_i$ equals $y$. -/
theorem range_eq_singleton_iff {d n : ℕ} [NeZero n] (X : TokenSeq d n) (y : Token d) :
    Set.range X = {y} ↔ ∀ i : Fin n, X i = y := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hi : X i ∈ Set.range X := Set.mem_range_self i
    rwa [h, Set.mem_singleton_iff] at hi
  · ext z
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ h i, fun hz ↦ ⟨0, hz ▸ h 0⟩⟩

/-! ### Section 1.2: Sequential Dataset and Standing Dataset Assumptions -/

/-- A dataset of $N$ input-output pairs of sequences $\{(X^j, Y^j)\}_{j \in [N]}$ in $\mathbb{R}^d$
with input lengths $n_j$ and output lengths $m_j$. -/
structure SeqDataset (d N : ℕ) (n m : Fin N → ℕ) where
  /-- The $N$ input sequences $X^1, \dots, X^N$ of lengths $n_1, \dots, n_N$. -/
  inputs : ∀ j : Fin N, TokenSeq d (n j)
  /-- The $N$ target output sequences $Y^1, \dots, Y^N$ of lengths $m_1, \dots, m_N$. -/
  outputs : ∀ j : Fin N, TokenSeq d (m j)

/-- Standing admissibility conditions on a sequential dataset $\{(X^j, Y^j)\}_{j \in [N]}$:
$0 < m_j \le n_j$, pairwise distinct input token sets, and injective tokens within each input and
output sequence. -/
structure IsAdmissibleDataset {d N : ℕ} {n m : Fin N → ℕ} (D : SeqDataset d N n m) : Prop where
  /-- Each output sequence is non-empty ($m_j > 0$). -/
  outputs_pos : ∀ j : Fin N, 0 < m j
  /-- Each output sequence has length at most the input length ($m_j \le n_j$). -/
  outputs_le_inputs : ∀ j : Fin N, m j ≤ n j
  /-- The input sequences have pairwise distinct token sets. -/
  inputs_pairwise_distinct :
    ∀ ⦃j j' : Fin N⦄, j ≠ j' → Set.range (D.inputs j) ≠ Set.range (D.inputs j')
  /-- Tokens within each input sequence are pairwise distinct. -/
  inputs_tokens_injective : ∀ j : Fin N, Function.Injective (D.inputs j)
  /-- Tokens within each output sequence are pairwise distinct. -/
  outputs_tokens_injective : ∀ j : Fin N, Function.Injective (D.outputs j)

/-- Every input sequence in an admissible dataset has positive length. -/
theorem IsAdmissibleDataset.inputs_pos {d N : ℕ} {n m : Fin N → ℕ}
    {D : SeqDataset d N n m} (hD : IsAdmissibleDataset D) (j : Fin N) : 0 < n j :=
  lt_of_lt_of_le (hD.outputs_pos j) (hD.outputs_le_inputs j)

/-- `NeZero (n j)` witness for an admissible dataset. -/
theorem IsAdmissibleDataset.neZero_inputs {d N : ℕ} {n m : Fin N → ℕ}
    {D : SeqDataset d N n m} (hD : IsAdmissibleDataset D) (j : Fin N) : NeZero (n j) :=
  ⟨Nat.ne_of_gt (hD.inputs_pos j)⟩

/-- `NeZero (m j)` witness for an admissible dataset. -/
theorem IsAdmissibleDataset.neZero_outputs {d N : ℕ} {n m : Fin N → ℕ}
    {D : SeqDataset d N n m} (hD : IsAdmissibleDataset D) (j : Fin N) : NeZero (m j) :=
  ⟨Nat.ne_of_gt (hD.outputs_pos j)⟩

/-! ### Matrix-Vector Helpers on `Token d` -/

/-- Matrix-vector product $M x \in \mathbb{R}^{d_1}$ for $M \in \mathbb{R}^{d_1 \times d_2}$ and
$x \in \mathbb{R}^{d_2}$. -/
noncomputable def matVec {d₁ d₂ : ℕ} (M : Matrix (Fin d₁) (Fin d₂) ℝ) (x : Token d₂) : Token d₁ :=
  WithLp.toLp 2 (M *ᵥ x.ofLp)

/-- Rank-one matrix $u v^\top \in \mathbb{R}^{d \times d}$ formed by the outer product of two tokens
$u, v \in \mathbb{R}^d$. -/
noncomputable def rankOneMat {d : ℕ} (u v : Token d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec u.ofLp v.ofLp

@[simp] theorem rankOneMat_apply {d : ℕ} (u v : Token d) (i j : Fin d) :
    rankOneMat u v i j = u.ofLp i * v.ofLp j := rfl

@[simp] theorem ofLp_matVec {d₁ d₂ : ℕ} (M : Matrix (Fin d₁) (Fin d₂) ℝ) (x : Token d₂) :
    (matVec M x).ofLp = M *ᵥ x.ofLp := rfl
@[simp] theorem matVec_zero {d₁ d₂ : ℕ} (x : Token d₂) :
    matVec (0 : Matrix (Fin d₁) (Fin d₂) ℝ) x = 0 := by ext i; simp [matVec]
@[simp] theorem matVec_zero_right {d₁ d₂ : ℕ} (M : Matrix (Fin d₁) (Fin d₂) ℝ) :
    matVec M (0 : Token d₂) = 0 := by ext i; simp [matVec]
@[simp] theorem matVec_one {d : ℕ} (x : Token d) :
    matVec (1 : Matrix (Fin d) (Fin d) ℝ) x = x := by ext i; simp [matVec]
@[simp] theorem matVec_smul {d₁ d₂ : ℕ} (c : ℝ) (M : Matrix (Fin d₁) (Fin d₂) ℝ) (x : Token d₂) :
    matVec (c • M) x = c • matVec M x := by ext i; simp [matVec, Matrix.smul_mulVec]
@[simp] theorem matVec_smul_right {d₁ d₂ : ℕ} (M : Matrix (Fin d₁) (Fin d₂) ℝ) (c : ℝ)
    (x : Token d₂) : matVec M (c • x) = c • matVec M x := by
  ext i; simp [matVec, Matrix.mulVec_smul]
@[simp] theorem matVec_add {d₁ d₂ : ℕ} (M₁ M₂ : Matrix (Fin d₁) (Fin d₂) ℝ) (x : Token d₂) :
    matVec (M₁ + M₂) x = matVec M₁ x + matVec M₂ x := by ext i; simp [matVec, Matrix.add_mulVec]
@[simp] theorem matVec_add_right {d₁ d₂ : ℕ} (M : Matrix (Fin d₁) (Fin d₂) ℝ) (x y : Token d₂) :
    matVec M (x + y) = matVec M x + matVec M y := by ext i; simp [matVec, Matrix.mulVec_add]
@[simp] theorem matVec_sub_right {d₁ d₂ : ℕ} (M : Matrix (Fin d₁) (Fin d₂) ℝ) (x y : Token d₂) :
    matVec M (x - y) = matVec M x - matVec M y := by ext i; simp [matVec, Matrix.mulVec_sub]

/-- The inner product with the identity matrix action reduces to the standard inner product. -/
theorem inner_matVec_one {d : ℕ} (x y : Token d) :
    ⟪matVec (1 : Matrix (Fin d) (Fin d) ℝ) x, y⟫ = ⟪x, y⟫ := by simp

/-- The inner product with a scalar multiple of the identity matrix scales the inner product. -/
theorem inner_matVec_smul_one {d : ℕ} (c : ℝ) (x y : Token d) :
    ⟪matVec (c • (1 : Matrix (Fin d) (Fin d) ℝ)) x, y⟫ = c * ⟪x, y⟫ := by
  simp [real_inner_smul_left]

/-- Multiplying the rank-one matrix $u v^\top$ by $x$ yields $\langle v, x \rangle u$. -/
@[simp] theorem matVec_rankOneMat {d : ℕ} (u v x : Token d) :
    matVec (rankOneMat u v) x = ⟪v, x⟫ • u := by
  ext i
  simp only [matVec, rankOneMat, WithLp.ofLp_toLp, Matrix.mulVec, Matrix.vecMulVec_apply,
    dotProduct, PiLp.smul_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, smul_eq_mul]
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The inner product $\langle (u v^\top) x, y \rangle$ factors as
$\langle v, x \rangle \langle u, y \rangle$. -/
theorem inner_matVec_rankOneMat {d : ℕ} (u v x y : Token d) :
    ⟪matVec (rankOneMat u v) x, y⟫ = ⟪v, x⟫ * ⟪u, y⟫ := by
  rw [matVec_rankOneMat, real_inner_smul_left]

/-- The matrix-vector product `matVec` is jointly continuous in the matrix and the vector. -/
theorem continuous_matVec {d₁ d₂ : ℕ} :
    Continuous (fun p : Matrix (Fin d₁) (Fin d₂) ℝ × Token d₂ ↦ matVec p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ ↦
    (((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).mul
      ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)))

/-! ### Section 3.1: Feed-Forward Layers -/

/-- Coordinatewise ReLU activation $\sigma(x)_i = \max(0, x_i)$ on $\mathbb{R}^{d'}$. -/
noncomputable def reluVec {d' : ℕ} (x : Token d') : Token d' :=
  WithLp.toLp 2 (fun i ↦ max 0 (x.ofLp i))

@[simp] theorem ofLp_reluVec {d' : ℕ} (x : Token d') (i : Fin d') :
    (reluVec x).ofLp i = max 0 (x.ofLp i) := rfl
@[simp] theorem reluVec_zero {d' : ℕ} : reluVec (0 : Token d') = 0 := by ext i; simp [reluVec]

/-- Coordinatewise ReLU activation is continuous on `Token d'`. -/
theorem continuous_reluVec {d' : ℕ} : Continuous (reluVec : Token d' → Token d') :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    continuous_const.max ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)))

/-- Parameters $(\eta, W, U, b)$ of a feed-forward layer of dimension $d$ and width $d'$. -/
@[ext]
structure FFLayer (d d' : ℕ) where
  /-- Residual weight $\eta \in \mathbb{R}$. -/
  η : ℝ
  /-- Output weight matrix $W \in \mathbb{R}^{d \times d'}$. -/
  W : Matrix (Fin d) (Fin d') ℝ
  /-- Input weight matrix $U \in \mathbb{R}^{d' \times d}$. -/
  U : Matrix (Fin d') (Fin d) ℝ
  /-- Bias vector $b \in \mathbb{R}^{d'}$. -/
  b : Token d'

/-- Token-level evaluation of a feed-forward layer:
$\mathrm{FF}(x) = \eta x + W \sigma(U x + b)$. -/
noncomputable def FFLayer.evalToken {d d' : ℕ} (p : FFLayer d d') (x : Token d) : Token d :=
  p.η • x + matVec p.W (reluVec (matVec p.U x + p.b))

/-- Sequence-level evaluation of a feed-forward layer: $\mathbb{FF}(X)_i = \mathrm{FF}(X_i)$. -/
noncomputable def FFLayer.evalSeq {d d' n : ℕ} (p : FFLayer d d') (X : TokenSeq d n) :
    TokenSeq d n := fun i ↦ p.evalToken (X i)

/-- Feed-forward parameters acting as the identity map ($\eta = 1, W = 0, U = 0, b = 0$). -/
noncomputable def FFLayer.id (d d' : ℕ) : FFLayer d d' := ⟨1, 0, 0, 0⟩

@[simp] theorem FFLayer.evalToken_id {d d' : ℕ} (x : Token d) :
    (FFLayer.id d d').evalToken x = x := by simp [FFLayer.id, FFLayer.evalToken]
@[simp] theorem FFLayer.evalSeq_id {d d' n : ℕ} (X : TokenSeq d n) :
    (FFLayer.id d d').evalSeq X = X := by ext i k; simp [FFLayer.evalSeq]

/-- Width-1 feed-forward parameters realizing the constant translation $x \mapsto x + w$. -/
noncomputable def FFLayer.constShift {d : ℕ} (w : Token d) : FFLayer d 1 :=
  ⟨1, Matrix.of (fun i _ ↦ w.ofLp i), 0, WithLp.toLp 2 (fun _ ↦ 1)⟩

@[simp] theorem FFLayer.evalToken_constShift {d : ℕ} (w x : Token d) :
    (FFLayer.constShift w).evalToken x = x + w := by
  ext i; simp [FFLayer.constShift, FFLayer.evalToken, matVec, reluVec, Matrix.mulVec, dotProduct]
@[simp] theorem FFLayer.evalSeq_constShift {d n : ℕ} (w : Token d) (X : TokenSeq d n) :
    (FFLayer.constShift w).evalSeq X = fun i ↦ X i + w := by ext i k; simp [FFLayer.evalSeq]

/-- Zero-padding a feed-forward layer from width $d_1$ to width $d_2 \ge d_1$. -/
noncomputable def FFLayer.padWidth {d d₁ d₂ : ℕ} (_ : d₁ ≤ d₂) (p : FFLayer d d₁) :
    FFLayer d d₂ where
  η := p.η
  W := Matrix.of fun i j ↦ if hj : j.val < d₁ then p.W i ⟨j.val, hj⟩ else 0
  U := Matrix.of fun j i ↦ if hj : j.val < d₁ then p.U ⟨j.val, hj⟩ i else 0
  b := WithLp.toLp 2 fun j ↦ if hj : j.val < d₁ then p.b.ofLp ⟨j.val, hj⟩ else 0

private lemma sum_fin_dite_lt {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (f : Fin d₁ → ℝ) :
    (∑ j : Fin d₂, if hj : j.val < d₁ then f ⟨j.val, hj⟩ else 0) = ∑ k : Fin d₁, f k := by
  have hsub : (∑ j : Fin d₂, if hj : j.val < d₁ then f ⟨j.val, hj⟩ else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin d₂ ↦ j.val < d₁),
        (if hj : j.val < d₁ then f ⟨j.val, hj⟩ else 0) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_).symm
    rw [Finset.mem_filter] at hj; split_ifs with hlt
    · exact False.elim (hj ⟨Finset.mem_univ j, hlt⟩)
    · rfl
  rw [hsub]
  refine Finset.sum_bij' (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
    (fun k _ ↦ ⟨k.val, Nat.lt_of_lt_of_le k.isLt h⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
    (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl) fun j hj ↦ ?_
  have hj' : j.val < d₁ := (Finset.mem_filter.mp hj).2; split_ifs; rfl

@[simp] theorem FFLayer.evalToken_padWidth {d d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (p : FFLayer d d₁)
    (x : Token d) : (p.padWidth h).evalToken x = p.evalToken x := by
  ext i
  simp only [FFLayer.evalToken, FFLayer.padWidth, PiLp.add_apply, PiLp.smul_apply, ofLp_matVec,
    Matrix.mulVec, dotProduct]
  congr 1
  have hterm :
      (∑ j : Fin d₂,
        Matrix.of (fun i (j : Fin d₂) ↦ if hj : j.val < d₁ then p.W i ⟨j.val, hj⟩ else 0) i j *
          (reluVec (matVec (Matrix.of fun (j : Fin d₂) i ↦
            if hj : j.val < d₁ then p.U ⟨j.val, hj⟩ i else 0) x +
              WithLp.toLp 2 fun (j : Fin d₂) ↦
                if hj : j.val < d₁ then p.b.ofLp ⟨j.val, hj⟩ else 0)).ofLp j) =
      ∑ j : Fin d₂, if hj : j.val < d₁ then
        p.W i ⟨j.val, hj⟩ * (reluVec (matVec p.U x + p.b)).ofLp ⟨j.val, hj⟩ else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.of_apply, ofLp_reluVec, PiLp.add_apply, ofLp_matVec, Matrix.mulVec,
      dotProduct]
    split_ifs with hj <;> [rfl; ring]
  rw [hterm]
  exact sum_fin_dite_lt h fun k : Fin d₁ ↦ p.W i k * (reluVec (matVec p.U x + p.b)).ofLp k

@[simp] theorem FFLayer.evalSeq_padWidth {d d₁ d₂ n : ℕ} (h : d₁ ≤ d₂) (p : FFLayer d d₁)
    (X : TokenSeq d n) : (p.padWidth h).evalSeq X = p.evalSeq X := by
  ext i k; simp [FFLayer.evalSeq]

/-- Augmenting a width-$d'$ feed-forward layer with one extra constant-shift neuron to realize
$x \mapsto \mathrm{FF}(x) + w$ at width $d' + 1$. -/
noncomputable def FFLayer.addShift {d d' : ℕ} (p : FFLayer d d') (w : Token d) :
    FFLayer d (d' + 1) where
  η := p.η
  W := Matrix.of fun i (j : Fin (d' + 1)) ↦
    if hj : j.val < d' then p.W i ⟨j.val, hj⟩ else w.ofLp i
  U := Matrix.of fun (j : Fin (d' + 1)) i ↦
    if hj : j.val < d' then p.U ⟨j.val, hj⟩ i else 0
  b := WithLp.toLp 2 fun (j : Fin (d' + 1)) ↦
    if hj : j.val < d' then p.b.ofLp ⟨j.val, hj⟩ else 1

@[simp] theorem FFLayer.evalToken_addShift {d d' : ℕ} (p : FFLayer d d') (w x : Token d) :
    (p.addShift w).evalToken x = p.evalToken x + w := by
  ext i
  simp only [FFLayer.evalToken, FFLayer.addShift, PiLp.add_apply, PiLp.smul_apply, ofLp_matVec,
    Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte,
    Fin.eta, Fin.val_last, lt_self_iff_false, Matrix.of_apply, ofLp_reluVec]
  have hlast : max (0 : ℝ) ((∑ k : Fin d, 0 * x.ofLp k) + 1) = 1 := by simp
  have hcast : ∀ j : Fin d',
      max (0 : ℝ) ((∑ k : Fin d, p.U j k * x.ofLp k) + p.b.ofLp j) =
        (reluVec (matVec p.U x + p.b)).ofLp j := fun j ↦ rfl
  simp only [hlast, mul_one, hcast, add_assoc]

@[simp] theorem FFLayer.evalSeq_addShift {d d' n : ℕ} (p : FFLayer d d') (w : Token d)
    (X : TokenSeq d n) :
    (p.addShift w).evalSeq X = fun i ↦ p.evalToken (X i) + w := by
  ext i k; simp [FFLayer.evalSeq]

/-- Token-level feed-forward evaluation is continuous in the input token. -/
theorem FFLayer.continuous_evalToken {d d' : ℕ} (p : FFLayer d d') :
    Continuous p.evalToken := by
  unfold FFLayer.evalToken
  refine (continuous_const_smul p.η).add ?_
  have hU : Continuous (fun x : Token d ↦ matVec p.U x + p.b) :=
    (continuous_matVec.comp (continuous_const.prodMk continuous_id)).add continuous_const
  exact continuous_matVec.comp (continuous_const.prodMk (continuous_reluVec.comp hU))

/-- Token-level feed-forward evaluation is jointly continuous in all parameters and the token. -/
theorem FFLayer.continuous_evalToken_uncurry {d d' : ℕ} :
    Continuous (fun q :
        ℝ × Matrix (Fin d) (Fin d') ℝ × Matrix (Fin d') (Fin d) ℝ × Token d' × Token d ↦
      (FFLayer.mk q.1 q.2.1 q.2.2.1 q.2.2.2.1).evalToken q.2.2.2.2) := by
  unfold FFLayer.evalToken
  let Q := ℝ × Matrix (Fin d) (Fin d') ℝ × Matrix (Fin d') (Fin d) ℝ × Token d' × Token d
  have hη : Continuous (fun q : Q ↦ q.1) := continuous_fst
  have hW : Continuous (fun q : Q ↦ q.2.1) := continuous_fst.comp continuous_snd
  have hU : Continuous (fun q : Q ↦ q.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hb : Continuous (fun q : Q ↦ q.2.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hx : Continuous (fun q : Q ↦ q.2.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  exact (hη.smul hx).add (continuous_matVec.comp
    (hW.prodMk (continuous_reluVec.comp ((continuous_matVec.comp (hU.prodMk hx)).add hb))))

/-- Feed-forward sequence evaluation is permutation-equivariant. -/
theorem FFLayer.evalSeq_comp_equiv {d d' n n' : ℕ} (p : FFLayer d d')
    (e : Fin n' ≃ Fin n) (X : TokenSeq d n) : p.evalSeq (X ∘ e) = p.evalSeq X ∘ e := rfl

/-! ### Section 3.2: Self-Attention Layers (Hardmax and Softmax) -/

/-- Parameters $(\rho, V, A)$ of a single-head self-attention layer in dimension $d$. -/
@[ext]
structure SALayer (d : ℕ) where
  /-- Residual weight $\rho \in \mathbb{R}$. -/
  ρ : ℝ
  /-- Value matrix $V \in \mathbb{R}^{d \times d}$. -/
  V : Matrix (Fin d) (Fin d) ℝ
  /-- Attention score matrix $A \in \mathbb{R}^{d \times d}$. -/
  A : Matrix (Fin d) (Fin d) ℝ

/-- Self-attention parameters acting as the identity map ($\rho = 1, V = 0, A = 0$). -/
def SALayer.id (d : ℕ) : SALayer d := ⟨1, 0, 0⟩

/-- A self-attention layer has low-rank or scalar structure when $V$ is a scalar multiple of the
identity and $A$ is either a scalar multiple of the identity or a rank-one matrix $v v^\top$. -/
def SALayer.IsLowRankOrScalar {d : ℕ} (p : SALayer d) : Prop :=
  (∃ α : ℝ, p.V = α • (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
    ((∃ ξ : ℝ, p.A = ξ • (1 : Matrix (Fin d) (Fin d) ℝ)) ∨
      (∃ v : Token d, p.A = rankOneMat v v))

/-- The identity self-attention layer satisfies `SALayer.IsLowRankOrScalar`. -/
theorem SALayer.isLowRankOrScalar_id (d : ℕ) : (SALayer.id d).IsLowRankOrScalar :=
  ⟨⟨0, by simp [SALayer.id]⟩, Or.inl ⟨0, by simp [SALayer.id]⟩⟩

/-- For query and key matrices $Q, K \in \mathbb{R}^{h \times d}$, the attention score
$\langle Q x, K y \rangle$ equals $\langle (K^\top Q) x, y \rangle$. -/
theorem inner_matVec_transpose_mul {d h : ℕ}
    (Q K : Matrix (Fin h) (Fin d) ℝ) (x y : Token d) :
    ⟪matVec (Kᵀ * Q) x, y⟫ = ⟪matVec Q x, matVec K y⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_matVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- The hardmax attention cluster $\mathcal{C}_i(X, A)$ of indices $j \in [n]$ maximizing
$\langle A X_i, X_j \rangle$. -/
noncomputable def hardmaxCluster {d n : ℕ} (X : TokenSeq d n) (A : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ ∀ ℓ : Fin n, ⟪matVec A (X i), X ℓ⟫ ≤ ⟪matVec A (X i), X j⟫

@[simp] theorem mem_hardmaxCluster_iff {d n : ℕ} {X : TokenSeq d n} {A : Matrix (Fin d) (Fin d) ℝ}
    {i j : Fin n} :
    j ∈ hardmaxCluster X A i ↔
      ∀ ℓ : Fin n, ⟪matVec A (X i), X ℓ⟫ ≤ ⟪matVec A (X i), X j⟫ := by simp [hardmaxCluster]

/-- For any non-empty sequence $X$, every hardmax cluster $\mathcal{C}_i(X, A)$ is non-empty. -/
theorem hardmaxCluster_nonempty {d n : ℕ} [NeZero n] (X : TokenSeq d n)
    (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) : (hardmaxCluster X A i).Nonempty := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun k : Fin n ↦ ⟪matVec A (X i), X k⟫) Finset.univ_nonempty
  exact ⟨j, mem_hardmaxCluster_iff.mpr fun ℓ ↦ hj ℓ (Finset.mem_univ ℓ)⟩

/-- The hardmax cluster $\mathcal{C}_i(X, A)$ is $\{j\}$ if and only if $j$ strictly maximizes
$\langle A X_i, X_\ell \rangle$ over all $\ell \ne j$. -/
theorem hardmaxCluster_eq_singleton_iff {d n : ℕ} (X : TokenSeq d n)
    (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin n) :
    hardmaxCluster X A i = {j} ↔
      ∀ ℓ : Fin n, ℓ ≠ j → ⟪matVec A (X i), X ℓ⟫ < ⟪matVec A (X i), X j⟫ := by
  constructor
  · intro h ℓ hℓ
    have hj : j ∈ hardmaxCluster X A i := h ▸ Finset.mem_singleton_self j
    refine lt_of_le_of_ne ((mem_hardmaxCluster_iff.mp hj) ℓ) fun heq ↦ hℓ ?_
    have hℓ_mem : ℓ ∈ hardmaxCluster X A i :=
      mem_hardmaxCluster_iff.mpr fun k ↦ heq ▸ (mem_hardmaxCluster_iff.mp hj) k
    simpa [h] using hℓ_mem
  · intro h; ext k; rw [Finset.mem_singleton, mem_hardmaxCluster_iff]
    refine ⟨fun hk ↦ by_contra fun hkj ↦ (lt_self_iff_false _).mp (lt_of_lt_of_le (h k hkj) (hk j)),
      ?_⟩
    rintro rfl ℓ; exact if hℓ : ℓ = k then hℓ ▸ le_rfl else le_of_lt (h ℓ hℓ)

/-- The hardmax attention weight
$\pi^0_{i\ell}(X, A) = |\mathcal{C}_i(X, A)|^{-1} \mathbf{1}_{\ell \in \mathcal{C}_i(X, A)}$. -/
noncomputable def hardmaxWeight {d n : ℕ} (X : TokenSeq d n) (A : Matrix (Fin d) (Fin d) ℝ)
    (i ℓ : Fin n) : ℝ :=
  if ℓ ∈ hardmaxCluster X A i then ((hardmaxCluster X A i).card : ℝ)⁻¹ else 0

/-- The hardmax attention mean $\mathcal{M}^0_i(X, A) = \sum_\ell \pi^0_{i\ell}(X, A) X_\ell$. -/
noncomputable def hardmaxMean {d n : ℕ} (X : TokenSeq d n) (A : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin n) : Token d := ∑ ℓ : Fin n, hardmaxWeight X A i ℓ • X ℓ

/-- When $\mathcal{C}_i(X, A) = \{j\}$, the hardmax mean $\mathcal{M}^0_i(X, A)$ equals $X_j$. -/
theorem hardmaxMean_eq_of_hardmaxCluster_eq_singleton {d n : ℕ} (X : TokenSeq d n)
    (A : Matrix (Fin d) (Fin d) ℝ) {i j : Fin n} (h : hardmaxCluster X A i = {j}) :
    hardmaxMean X A i = X j := by unfold hardmaxMean hardmaxWeight; simp [h]

/-- Hardmax self-attention evaluation: $\mathrm{SA}^0_i(X) = \rho X_i + V \mathcal{M}^0_i(X, A)$. -/
noncomputable def SALayer.evalHardmax {d n : ℕ} (p : SALayer d) (X : TokenSeq d n) :
    TokenSeq d n := fun i ↦ p.ρ • X i + matVec p.V (hardmaxMean X p.A i)

theorem SALayer.evalHardmax_apply {d n : ℕ} (p : SALayer d) (X : TokenSeq d n) (i : Fin n) :
    p.evalHardmax X i = p.ρ • X i + matVec p.V (hardmaxMean X p.A i) := rfl

@[simp] theorem SALayer.evalHardmax_id {d n : ℕ} (X : TokenSeq d n) :
    (SALayer.id d).evalHardmax X = X := by ext i k; simp [SALayer.id, SALayer.evalHardmax]

/-- Evaluation of a hardmax self-attention layer at index $i$ when $\mathcal{C}_i(X, A) = \{j\}$. -/
theorem SALayer.evalHardmax_apply_of_singleton {d n : ℕ} (p : SALayer d) (X : TokenSeq d n)
    {i j : Fin n} (h : hardmaxCluster X p.A i = {j}) :
    p.evalHardmax X i = p.ρ • X i + matVec p.V (X j) := by
  simp [SALayer.evalHardmax, hardmaxMean_eq_of_hardmaxCluster_eq_singleton X p.A h]

/-- The softmax attention weight at temperature $\tau$:
$\pi^\tau_{i\ell}(X, A) = \exp(\langle A X_i, X_\ell \rangle / \tau) /
  \sum_k \exp(\langle A X_i, X_k \rangle / \tau)$. -/
noncomputable def softmaxWeight {d n : ℕ} (τ : ℝ) (X : TokenSeq d n)
    (A : Matrix (Fin d) (Fin d) ℝ) (i ℓ : Fin n) : ℝ :=
  Real.exp (⟪matVec A (X i), X ℓ⟫ / τ) / ∑ k : Fin n, Real.exp (⟪matVec A (X i), X k⟫ / τ)

/-- The softmax attention mean
$\mathcal{M}^\tau_i(X, A) = \sum_\ell \pi^\tau_{i\ell}(X, A) X_\ell$. -/
noncomputable def softmaxMean {d n : ℕ} (τ : ℝ) (X : TokenSeq d n)
    (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) : Token d :=
  ∑ ℓ : Fin n, softmaxWeight τ X A i ℓ • X ℓ

/-- Softmax self-attention evaluation at temperature $\tau$:
$\mathrm{SA}^\tau_i(X) = \rho X_i + V \mathcal{M}^\tau_i(X, A)$. -/
noncomputable def SALayer.evalSoftmax {d n : ℕ} (τ : ℝ) (p : SALayer d) (X : TokenSeq d n) :
    TokenSeq d n := fun i ↦ p.ρ • X i + matVec p.V (softmaxMean τ X p.A i)

@[simp] theorem SALayer.evalSoftmax_id {d n : ℕ} (τ : ℝ) (X : TokenSeq d n) :
    (SALayer.id d).evalSoftmax τ X = X := by ext i k; simp [SALayer.id, SALayer.evalSoftmax]

/-- Softmax attention weights are always non-negative. -/
theorem softmaxWeight_nonneg {d n : ℕ} (τ : ℝ) (X : TokenSeq d n)
    (A : Matrix (Fin d) (Fin d) ℝ) (i ℓ : Fin n) : 0 ≤ softmaxWeight τ X A i ℓ :=
  div_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)

/-- For a non-empty sequence, the softmax attention weights at each query index $i$ sum to $1$. -/
theorem sum_softmaxWeight_eq_one {d n : ℕ} [NeZero n] (τ : ℝ) (X : TokenSeq d n)
    (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) : ∑ ℓ : Fin n, softmaxWeight τ X A i ℓ = 1 := by
  unfold softmaxWeight; rw [← Finset.sum_div]
  exact div_self (ne_of_gt (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty))

/-- As $\tau \to 0^+$, the softmax weight $\pi^\tau_{i\ell}(X, A)$ converges to
$\pi^0_{i\ell}(X, A)$. -/
theorem tendsto_softmaxWeight_nhdsWithin_zero {d n : ℕ} [NeZero n] (X : TokenSeq d n)
    (A : Matrix (Fin d) (Fin d) ℝ) (i ℓ : Fin n) :
    Filter.Tendsto (fun τ : ℝ ↦ softmaxWeight τ X A i ℓ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (hardmaxWeight X A i ℓ)) := by
  let s : Fin n → ℝ := fun k ↦ ⟪matVec A (X i), X k⟫
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty s
  have hmem_iff : ∀ k : Fin n, k ∈ hardmaxCluster X A i ↔ s k = M := fun k ↦ by
    rw [mem_hardmaxCluster_iff]
    exact ⟨fun hk ↦ le_antisymm (Finset.le_sup' s (Finset.mem_univ k))
        ((Finset.sup'_le_iff Finset.univ_nonempty s).mpr fun m _ ↦ hk m),
      fun hk m ↦ by change s m ≤ s k; rw [hk]; exact Finset.le_sup' s (Finset.mem_univ m)⟩
  have hterm : ∀ k : Fin n, Filter.Tendsto (fun τ : ℝ ↦ Real.exp ((s k - M) / τ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (if k ∈ hardmaxCluster X A i then (1 : ℝ) else 0)) :=
    fun k ↦ by
      by_cases hk : k ∈ hardmaxCluster X A i
      · simp only [hk, ↓reduceIte, (hmem_iff k).mp hk, sub_self, zero_div, Real.exp_zero]
        exact tendsto_const_nhds
      · simp only [hk, ↓reduceIte]
        have hlt : s k - M < 0 := sub_neg.mpr (lt_of_le_of_ne
          (Finset.le_sup' s (Finset.mem_univ k)) ((hmem_iff k).not.mp hk))
        have hdiv : Filter.Tendsto (fun τ : ℝ ↦ (s k - M) / τ)
            (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
          simp only [div_eq_mul_inv]
          exact Filter.Tendsto.const_mul_atTop_of_neg hlt tendsto_inv_nhdsGT_zero
        exact Real.tendsto_exp_atBot.comp hdiv
  have hsum : Filter.Tendsto (fun τ : ℝ ↦ ∑ k : Fin n, Real.exp ((s k - M) / τ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((hardmaxCluster X A i).card : ℝ)) := by
    have hcard : (∑ k : Fin n, if k ∈ hardmaxCluster X A i then (1 : ℝ) else 0) =
        ((hardmaxCluster X A i).card : ℝ) := by simp [hardmaxCluster]
    rw [← hcard]; exact tendsto_finsetSum _ fun k _ ↦ hterm k
  have hcard_ne : ((hardmaxCluster X A i).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (hardmaxCluster_nonempty X A i).card_ne_zero
  have hquot : Filter.Tendsto
      (fun τ : ℝ ↦ Real.exp ((s ℓ - M) / τ) / ∑ k : Fin n, Real.exp ((s k - M) / τ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (hardmaxWeight X A i ℓ)) := by
    have hhw : hardmaxWeight X A i ℓ = (if ℓ ∈ hardmaxCluster X A i then (1 : ℝ) else 0) /
        ((hardmaxCluster X A i).card : ℝ) := by unfold hardmaxWeight; split_ifs <;> ring
    rw [hhw]; exact (hterm ℓ).div hsum hcard_ne
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ _
  unfold softmaxWeight
  have hexp : ∀ k : Fin n,
      Real.exp ((s k - M) / τ) = Real.exp (s k / τ) * Real.exp (-(M / τ)) := fun k ↦ by
    rw [← Real.exp_add, sub_div, sub_eq_add_neg]
  simp only [hexp, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (ne_of_gt (Real.exp_pos _))

/-- As $\tau \to 0^+$, the softmax mean $\mathcal{M}^\tau_i(X, A)$ converges to
$\mathcal{M}^0_i(X, A)$. -/
theorem tendsto_softmaxMean_nhdsWithin_zero {d n : ℕ} [NeZero n] (X : TokenSeq d n)
    (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) :
    Filter.Tendsto (fun τ : ℝ ↦ softmaxMean τ X A i)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (hardmaxMean X A i)) :=
  tendsto_finsetSum _ fun ℓ _ ↦
    (tendsto_softmaxWeight_nhdsWithin_zero X A i ℓ).smul tendsto_const_nhds

/-- As $\tau \to 0^+$, softmax self-attention converges to hardmax self-attention. -/
theorem SALayer.tendsto_evalSoftmax_nhdsWithin_zero {d n : ℕ} [NeZero n] (p : SALayer d)
    (X : TokenSeq d n) :
    Filter.Tendsto (fun τ : ℝ ↦ p.evalSoftmax τ X)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (p.evalHardmax X)) := by
  rw [tendsto_pi_nhds]; intro i
  refine tendsto_const_nhds.add ?_
  exact (continuous_matVec.comp (continuous_const.prodMk continuous_id)).tendsto _ |>.comp
    (tendsto_softmaxMean_nhdsWithin_zero X p.A i)

/-- Perturbed zero-temperature convergence of the softmax attention mean: if $X_\tau \to X_0$ as
$\tau \to 0^+$ and $\mathcal{C}_i(X_0, A) = \{j\}$, then
$\mathcal{M}^\tau_i(X_\tau, A) \to (X_0)_j$. -/
theorem tendsto_softmaxMean_of_hardmaxCluster_eq_singleton {d n : ℕ}
    {X₀ : TokenSeq d n} {XFam : ℝ → TokenSeq d n} {A : Matrix (Fin d) (Fin d) ℝ} {i j : Fin n}
    (hX : Filter.Tendsto XFam (nhdsWithin 0 (Set.Ioi 0)) (nhds X₀))
    (hcl : hardmaxCluster X₀ A i = {j}) :
    Filter.Tendsto (fun τ : ℝ ↦ softmaxMean τ (XFam τ) A i)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (X₀ j)) := by
  rw [tendsto_pi_nhds] at hX
  let s : ℝ → Fin n → ℝ := fun τ k ↦ ⟪matVec A (XFam τ i), XFam τ k⟫
  let s₀ : Fin n → ℝ := fun k ↦ ⟪matVec A (X₀ i), X₀ k⟫
  have hs : ∀ k : Fin n,
      Filter.Tendsto (fun τ : ℝ ↦ s τ k) (nhdsWithin 0 (Set.Ioi 0)) (nhds (s₀ k)) := fun k ↦
    Filter.Tendsto.inner
      ((continuous_matVec.comp (continuous_const.prodMk continuous_id)).tendsto _ |>.comp (hX i))
      (hX k)
  have hterm : ∀ k : Fin n,
      Filter.Tendsto (fun τ : ℝ ↦ Real.exp ((s τ k - s τ j) / τ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (if k = j then (1 : ℝ) else 0)) := fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; simp only [↓reduceIte, sub_self, zero_div, Real.exp_zero]; exact tendsto_const_nhds
    · simp only [hkj, ↓reduceIte]
      have hlt : s₀ k - s₀ j < 0 :=
        sub_neg.mpr ((hardmaxCluster_eq_singleton_iff X₀ A i j).mp hcl k hkj)
      have hdiv : Filter.Tendsto (fun τ : ℝ ↦ (s τ k - s τ j) / τ)
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
        simp only [div_eq_mul_inv]
        exact Filter.Tendsto.neg_mul_atTop hlt ((hs k).sub (hs j)) tendsto_inv_nhdsGT_zero
      exact Real.tendsto_exp_atBot.comp hdiv
  have hsum : Filter.Tendsto (fun τ : ℝ ↦ ∑ k : Fin n, Real.exp ((s τ k - s τ j) / τ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hone : (∑ k : Fin n, if k = j then (1 : ℝ) else 0) = 1 := by simp
    rw [← hone]; exact tendsto_finsetSum _ fun k _ ↦ hterm k
  have hw : ∀ ℓ : Fin n,
      Filter.Tendsto (fun τ : ℝ ↦ softmaxWeight τ (XFam τ) A i ℓ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (if ℓ = j then (1 : ℝ) else 0)) := fun ℓ ↦ by
    have hq : Filter.Tendsto
        (fun τ : ℝ ↦ Real.exp ((s τ ℓ - s τ j) / τ) /
          ∑ k : Fin n, Real.exp ((s τ k - s τ j) / τ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (if ℓ = j then (1 : ℝ) else 0)) := by
      have hq' := (hterm ℓ).div hsum one_ne_zero; rwa [div_one] at hq'
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ _
    unfold softmaxWeight
    have hexp : ∀ k : Fin n, Real.exp ((s τ k - s τ j) / τ) =
        Real.exp (s τ k / τ) * Real.exp (-(s τ j / τ)) := fun k ↦ by
      rw [← Real.exp_add, sub_div, sub_eq_add_neg]
    simp only [hexp, ← Finset.sum_mul]
    exact mul_div_mul_right _ _ (ne_of_gt (Real.exp_pos _))
  have hX₀j : X₀ j = ∑ ℓ : Fin n, (if ℓ = j then (1 : ℝ) else 0) • X₀ ℓ := by simp
  rw [hX₀j]; unfold softmaxMean
  exact tendsto_finsetSum _ fun ℓ _ ↦ (hw ℓ).smul (hX ℓ)

/-- Perturbed zero-temperature convergence of a softmax self-attention layer at index $i$ when
$\mathcal{C}_i(X_0, A) = \{j\}$. -/
theorem SALayer.tendsto_evalSoftmax_apply_of_hardmaxCluster_eq_singleton {d n : ℕ}
    (p : SALayer d) {X₀ : TokenSeq d n} {XFam : ℝ → TokenSeq d n} {i j : Fin n}
    (hX : Filter.Tendsto XFam (nhdsWithin 0 (Set.Ioi 0)) (nhds X₀))
    (hcl : hardmaxCluster X₀ p.A i = {j}) :
    Filter.Tendsto (fun τ : ℝ ↦ p.evalSoftmax τ (XFam τ) i)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (p.evalHardmax X₀ i)) := by
  rw [p.evalHardmax_apply_of_singleton X₀ hcl]
  refine (tendsto_const_nhds.smul ((tendsto_pi_nhds.mp hX) i)).add ?_
  exact (continuous_matVec.comp (continuous_const.prodMk continuous_id)).tendsto _ |>.comp
    (tendsto_softmaxMean_of_hardmaxCluster_eq_singleton hX hcl)

/-- Perturbed zero-temperature convergence of a softmax self-attention layer on the full sequence
when every hardmax cluster $\mathcal{C}_i(X_0, A)$ is a singleton. -/
theorem SALayer.tendsto_evalSoftmax_of_hardmaxCluster_eq_singleton {d n : ℕ}
    (p : SALayer d) {X₀ : TokenSeq d n} {XFam : ℝ → TokenSeq d n}
    (hX : Filter.Tendsto XFam (nhdsWithin 0 (Set.Ioi 0)) (nhds X₀))
    (hcl : ∀ i : Fin n, ∃ j : Fin n, hardmaxCluster X₀ p.A i = {j}) :
    Filter.Tendsto (fun τ : ℝ ↦ p.evalSoftmax τ (XFam τ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (p.evalHardmax X₀)) := by
  rw [tendsto_pi_nhds]; intro i; rcases hcl i with ⟨j, hj⟩
  exact p.tendsto_evalSoftmax_apply_of_hardmaxCluster_eq_singleton hX hj

private lemma hardmaxCluster_comp_equiv {d n n' : ℕ} (e : Fin n' ≃ Fin n)
    (X : TokenSeq d n) (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin n') :
    hardmaxCluster (X ∘ e) A i = (hardmaxCluster X A (e i)).map e.symm.toEmbedding := by
  ext j'; simp only [mem_hardmaxCluster_iff, Finset.mem_map_equiv, Equiv.symm_symm]
  exact ⟨fun h ℓ ↦ by simpa using h (e.symm ℓ), fun h ℓ' ↦ h (e ℓ')⟩

/-- Hardmax self-attention evaluation is permutation-equivariant. -/
theorem SALayer.evalHardmax_comp_equiv {d n n' : ℕ} (p : SALayer d)
    (e : Fin n' ≃ Fin n) (X : TokenSeq d n) : p.evalHardmax (X ∘ e) = p.evalHardmax X ∘ e := by
  ext i : 1; simp only [SALayer.evalHardmax, Function.comp_apply]; congr 1; congr 1
  unfold hardmaxMean hardmaxWeight
  have hcl := hardmaxCluster_comp_equiv e X p.A i
  have hcard : (hardmaxCluster (X ∘ e) p.A i).card = (hardmaxCluster X p.A (e i)).card := by
    rw [hcl, Finset.card_map]
  refine Fintype.sum_equiv e
    (fun ℓ' ↦ (if ℓ' ∈ hardmaxCluster (X ∘ e) p.A i then
      ((hardmaxCluster (X ∘ e) p.A i).card : ℝ)⁻¹ else 0) • (X ∘ e) ℓ')
    (fun ℓ ↦ (if ℓ ∈ hardmaxCluster X p.A (e i) then
      ((hardmaxCluster X p.A (e i)).card : ℝ)⁻¹ else 0) • X ℓ)
    fun ℓ' ↦ by rw [hcard, hcl]; simp

/-- Softmax self-attention evaluation is permutation-equivariant. -/
theorem SALayer.evalSoftmax_comp_equiv {d n n' : ℕ} (τ : ℝ) (p : SALayer d)
    (e : Fin n' ≃ Fin n) (X : TokenSeq d n) :
    p.evalSoftmax τ (X ∘ e) = p.evalSoftmax τ X ∘ e := by
  ext i : 1; simp only [SALayer.evalSoftmax, Function.comp_apply]; congr 1; congr 1
  unfold softmaxMean softmaxWeight
  have hdenom : (∑ k' : Fin n', Real.exp (⟪matVec p.A (X (e i)), X (e k')⟫ / τ)) =
      ∑ k : Fin n, Real.exp (⟪matVec p.A (X (e i)), X k⟫ / τ) :=
    Fintype.sum_equiv e (fun k' ↦ Real.exp (⟪matVec p.A (X (e i)), X (e k')⟫ / τ))
      (fun k ↦ Real.exp (⟪matVec p.A (X (e i)), X k⟫ / τ)) fun _ ↦ rfl
  refine Fintype.sum_equiv e
    (fun ℓ' ↦ (Real.exp (⟪matVec p.A ((X ∘ e) i), (X ∘ e) ℓ'⟫ / τ) /
      ∑ k' : Fin n', Real.exp (⟪matVec p.A ((X ∘ e) i), (X ∘ e) k'⟫ / τ)) • (X ∘ e) ℓ')
    (fun ℓ ↦ (Real.exp (⟪matVec p.A (X (e i)), X ℓ⟫ / τ) /
      ∑ k : Fin n, Real.exp (⟪matVec p.A (X (e i)), X k⟫ / τ)) • X ℓ)
    fun ℓ' ↦ by simp [hdenom]

/-! ### Section 3.3: Transformer Blocks and Multi-Block Transformers -/

/-- A self-attention layer lies in the fixed subspaces
$\mathcal{V} = \{\alpha I_d : \alpha \in \mathbb{R}\}$ and
$\mathcal{A} = \{\xi I_d + u v^\top : \xi \in \mathbb{R},\; u, v \in \mathbb{R}^d\}$. -/
def SALayer.InSubspacesVA {d : ℕ} (p : SALayer d) : Prop :=
  (∃ α : ℝ, p.V = α • 1) ∧ ∃ (ξ : ℝ) (u v : Token d), p.A = ξ • 1 + rankOneMat u v

/-- The identity self-attention layer lies in `SALayer.InSubspacesVA`. -/
theorem SALayer.inSubspacesVA_id (d : ℕ) : (SALayer.id d).InSubspacesVA :=
  ⟨⟨0, by simp [SALayer.id]⟩, ⟨0, 0, 0, by ext i j; simp [SALayer.id, rankOneMat]⟩⟩

/-- Every self-attention layer with `IsLowRankOrScalar` lies in `SALayer.InSubspacesVA`. -/
theorem SALayer.IsLowRankOrScalar.inSubspacesVA {d : ℕ} {p : SALayer d}
    (hp : p.IsLowRankOrScalar) : p.InSubspacesVA := by
  refine ⟨hp.1, ?_⟩
  rcases hp.2 with ⟨ξ, hA⟩ | ⟨v, hA⟩
  · exact ⟨ξ, 0, 0, by ext i j; simp [hA, rankOneMat]⟩
  · exact ⟨0, v, v, by ext i j; simp [hA]⟩

/-- A transformer block $\mathbb{TB} = \mathbb{SA} \circ \mathbb{FF}$ in dimension $d$ with
feed-forward width $d'$. -/
@[ext]
structure TransformerBlock (d d' : ℕ) where
  /-- Feed-forward sublayer parameters. -/
  ff : FFLayer d d'
  /-- Self-attention sublayer parameters. -/
  sa : SALayer d

/-- Hardmax evaluation of a single transformer block:
$\mathbb{TB}^0(X) = \mathbb{SA}^0(\mathbb{FF}(X))$. -/
noncomputable def TransformerBlock.evalHardmax {d d' n : ℕ} (B : TransformerBlock d d')
    (X : TokenSeq d n) : TokenSeq d n := B.sa.evalHardmax (B.ff.evalSeq X)

/-- Softmax evaluation of a single transformer block at temperature $\tau$:
$\mathbb{TB}^\tau(X) = \mathbb{SA}^\tau(\mathbb{FF}(X))$. -/
noncomputable def TransformerBlock.evalSoftmax {d d' n : ℕ} (τ : ℝ) (B : TransformerBlock d d')
    (X : TokenSeq d n) : TokenSeq d n := B.sa.evalSoftmax τ (B.ff.evalSeq X)

/-- The identity transformer block in dimension $d$ with feed-forward width $d'$. -/
noncomputable def TransformerBlock.id (d d' : ℕ) : TransformerBlock d d' :=
  ⟨FFLayer.id d d', SALayer.id d⟩

@[simp] theorem TransformerBlock.evalHardmax_id {d d' n : ℕ} (X : TokenSeq d n) :
    (TransformerBlock.id d d').evalHardmax X = X := by
  simp [TransformerBlock.id, TransformerBlock.evalHardmax]
@[simp] theorem TransformerBlock.evalSoftmax_id {d d' n : ℕ} (τ : ℝ) (X : TokenSeq d n) :
    (TransformerBlock.id d d').evalSoftmax τ X = X := by
  simp [TransformerBlock.id, TransformerBlock.evalSoftmax]

/-- Zero-padding the feed-forward width of a transformer block from $d_1$ to $d_2 \ge d_1$. -/
noncomputable def TransformerBlock.padWidth {d d₁ d₂ : ℕ} (h : d₁ ≤ d₂)
    (B : TransformerBlock d d₁) : TransformerBlock d d₂ := ⟨B.ff.padWidth h, B.sa⟩

@[simp] theorem TransformerBlock.evalHardmax_padWidth {d d₁ d₂ n : ℕ} (h : d₁ ≤ d₂)
    (B : TransformerBlock d d₁) (X : TokenSeq d n) :
    (B.padWidth h).evalHardmax X = B.evalHardmax X := by
  simp [TransformerBlock.padWidth, TransformerBlock.evalHardmax]
@[simp] theorem TransformerBlock.evalSoftmax_padWidth {d d₁ d₂ n : ℕ} (τ : ℝ) (h : d₁ ≤ d₂)
    (B : TransformerBlock d d₁) (X : TokenSeq d n) :
    (B.padWidth h).evalSoftmax τ X = B.evalSoftmax τ X := by
  simp [TransformerBlock.padWidth, TransformerBlock.evalSoftmax]

/-- A transformer block satisfies `IsLowRankOrScalar` when its self-attention layer does. -/
def TransformerBlock.IsLowRankOrScalar {d d' : ℕ} (B : TransformerBlock d d') : Prop :=
  B.sa.IsLowRankOrScalar

theorem TransformerBlock.isLowRankOrScalar_id (d d' : ℕ) :
    (TransformerBlock.id d d').IsLowRankOrScalar := SALayer.isLowRankOrScalar_id d

@[simp] theorem TransformerBlock.isLowRankOrScalar_padWidth {d d₁ d₂ : ℕ} (h : d₁ ≤ d₂)
    (B : TransformerBlock d d₁) :
    (B.padWidth h).IsLowRankOrScalar ↔ B.IsLowRankOrScalar := Iff.rfl

/-- A transformer block lies in `InSubspacesVA` when its self-attention layer does. -/
def TransformerBlock.InSubspacesVA {d d' : ℕ} (B : TransformerBlock d d') : Prop :=
  B.sa.InSubspacesVA
/-- The identity transformer block lies in `TransformerBlock.InSubspacesVA`. -/
theorem TransformerBlock.inSubspacesVA_id (d d' : ℕ) :
    (TransformerBlock.id d d').InSubspacesVA := SALayer.inSubspacesVA_id d
@[simp] theorem TransformerBlock.inSubspacesVA_padWidth {d d₁ d₂ : ℕ} (h : d₁ ≤ d₂)
    (B : TransformerBlock d d₁) : (B.padWidth h).InSubspacesVA ↔ B.InSubspacesVA := Iff.rfl
/-- Every transformer block with `IsLowRankOrScalar` lies in `TransformerBlock.InSubspacesVA`. -/
theorem TransformerBlock.IsLowRankOrScalar.inSubspacesVA {d d' : ℕ} {B : TransformerBlock d d'}
    (hB : B.IsLowRankOrScalar) : B.InSubspacesVA := SALayer.IsLowRankOrScalar.inSubspacesVA hB

/-- Hardmax block evaluation is permutation-equivariant. -/
theorem TransformerBlock.evalHardmax_comp_equiv {d d' n n' : ℕ} (B : TransformerBlock d d')
    (e : Fin n' ≃ Fin n) (X : TokenSeq d n) :
    B.evalHardmax (X ∘ e) = B.evalHardmax X ∘ e := B.sa.evalHardmax_comp_equiv e (B.ff.evalSeq X)

/-- Softmax block evaluation is permutation-equivariant. -/
theorem TransformerBlock.evalSoftmax_comp_equiv {d d' n n' : ℕ} (τ : ℝ)
    (B : TransformerBlock d d') (e : Fin n' ≃ Fin n) (X : TokenSeq d n) :
    B.evalSoftmax τ (X ∘ e) = B.evalSoftmax τ X ∘ e :=
  B.sa.evalSoftmax_comp_equiv τ e (B.ff.evalSeq X)

/-- A multi-block transformer in dimension $d$ with feed-forward width $d'$, represented as the
ordered list of blocks $[\mathbb{TB}^1, \dots, \mathbb{TB}^L]$. -/
abbrev Transformer (d d' : ℕ) : Type := List (TransformerBlock d d')

/-- Hardmax evaluation of a multi-block transformer. -/
noncomputable def Transformer.evalHardmax {d d' n : ℕ} (T : Transformer d d')
    (X : TokenSeq d n) : TokenSeq d n := T.foldl (fun Y B ↦ B.evalHardmax Y) X

/-- Softmax evaluation of a multi-block transformer at temperature $\tau$. -/
noncomputable def Transformer.evalSoftmax {d d' n : ℕ} (τ : ℝ) (T : Transformer d d')
    (X : TokenSeq d n) : TokenSeq d n := T.foldl (fun Y B ↦ B.evalSoftmax τ Y) X

@[simp] theorem Transformer.evalHardmax_nil {d d' n : ℕ} (X : TokenSeq d n) :
    Transformer.evalHardmax ([] : Transformer d d') X = X := rfl
@[simp] theorem Transformer.evalHardmax_cons {d d' n : ℕ} (B : TransformerBlock d d')
    (T : Transformer d d') (X : TokenSeq d n) :
    Transformer.evalHardmax (B :: T) X = Transformer.evalHardmax T (B.evalHardmax X) := rfl
@[simp] theorem Transformer.evalHardmax_append {d d' n : ℕ} (T₁ T₂ : Transformer d d')
    (X : TokenSeq d n) :
    Transformer.evalHardmax (T₁ ++ T₂) X =
      Transformer.evalHardmax T₂ (Transformer.evalHardmax T₁ X) := List.foldl_append
@[simp] theorem Transformer.evalSoftmax_nil {d d' n : ℕ} (τ : ℝ) (X : TokenSeq d n) :
    Transformer.evalSoftmax τ ([] : Transformer d d') X = X := rfl
@[simp] theorem Transformer.evalSoftmax_cons {d d' n : ℕ} (τ : ℝ) (B : TransformerBlock d d')
    (T : Transformer d d') (X : TokenSeq d n) :
    Transformer.evalSoftmax τ (B :: T) X =
      Transformer.evalSoftmax τ T (B.evalSoftmax τ X) := rfl
@[simp] theorem Transformer.evalSoftmax_append {d d' n : ℕ} (τ : ℝ) (T₁ T₂ : Transformer d d')
    (X : TokenSeq d n) :
    Transformer.evalSoftmax τ (T₁ ++ T₂) X =
      Transformer.evalSoftmax τ T₂ (Transformer.evalSoftmax τ T₁ X) := List.foldl_append

@[simp] theorem Transformer.evalHardmax_replicate_id {d d' n : ℕ} (k : ℕ) (X : TokenSeq d n) :
    Transformer.evalHardmax (List.replicate k (TransformerBlock.id d d')) X = X := by
  induction k generalizing X with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, Transformer.evalHardmax_cons, TransformerBlock.evalHardmax_id, ih]

@[simp] theorem Transformer.evalSoftmax_replicate_id {d d' n : ℕ} (τ : ℝ) (k : ℕ)
    (X : TokenSeq d n) :
    Transformer.evalSoftmax τ (List.replicate k (TransformerBlock.id d d')) X = X := by
  induction k generalizing X with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, Transformer.evalSoftmax_cons, TransformerBlock.evalSoftmax_id, ih]

/-- Zero-padding the feed-forward width of every block in a transformer from $d_1$ to
$d_2 \ge d_1$. -/
noncomputable def Transformer.padWidth {d d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (T : Transformer d d₁) :
    Transformer d d₂ := T.map (TransformerBlock.padWidth h)

@[simp] theorem Transformer.length_padWidth {d d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (T : Transformer d d₁) :
    (T.padWidth h).length = T.length := List.length_map _

@[simp] theorem Transformer.evalHardmax_padWidth {d d₁ d₂ n : ℕ} (h : d₁ ≤ d₂)
    (T : Transformer d d₁) (X : TokenSeq d n) :
    Transformer.evalHardmax (T.padWidth h) X = Transformer.evalHardmax T X := by
  induction T generalizing X with
  | nil => rfl
  | cons B T ih =>
    simp only [Transformer.padWidth, List.map_cons, Transformer.evalHardmax_cons,
      TransformerBlock.evalHardmax_padWidth]; exact ih (B.evalHardmax X)

@[simp] theorem Transformer.evalSoftmax_padWidth {d d₁ d₂ n : ℕ} (τ : ℝ) (h : d₁ ≤ d₂)
    (T : Transformer d d₁) (X : TokenSeq d n) :
    Transformer.evalSoftmax τ (T.padWidth h) X = Transformer.evalSoftmax τ T X := by
  induction T generalizing X with
  | nil => rfl
  | cons B T ih =>
    simp only [Transformer.padWidth, List.map_cons, Transformer.evalSoftmax_cons,
      TransformerBlock.evalSoftmax_padWidth]; exact ih (B.evalSoftmax τ X)

/-- A multi-block transformer satisfies `IsLowRankOrScalar` when every block does. -/
def Transformer.IsLowRankOrScalar {d d' : ℕ} (T : Transformer d d') : Prop :=
  ∀ B ∈ T, B.IsLowRankOrScalar

@[simp] theorem Transformer.isLowRankOrScalar_nil {d d' : ℕ} :
    Transformer.IsLowRankOrScalar ([] : Transformer d d') :=
  fun _ h ↦ False.elim (List.not_mem_nil h)
@[simp] theorem Transformer.isLowRankOrScalar_cons {d d' : ℕ} (B : TransformerBlock d d')
    (T : Transformer d d') :
    Transformer.IsLowRankOrScalar (B :: T) ↔ B.IsLowRankOrScalar ∧ T.IsLowRankOrScalar :=
  List.forall_mem_cons
@[simp] theorem Transformer.isLowRankOrScalar_append {d d' : ℕ} (T₁ T₂ : Transformer d d') :
    Transformer.IsLowRankOrScalar (T₁ ++ T₂) ↔ T₁.IsLowRankOrScalar ∧ T₂.IsLowRankOrScalar := by
  simp only [Transformer.IsLowRankOrScalar, List.mem_append]
  exact ⟨fun h ↦ ⟨fun B hB ↦ h B (Or.inl hB), fun B hB ↦ h B (Or.inr hB)⟩,
    fun ⟨h₁, h₂⟩ B hB ↦ hB.elim (h₁ B) (h₂ B)⟩
@[simp] theorem Transformer.isLowRankOrScalar_padWidth {d d₁ d₂ : ℕ} (h : d₁ ≤ d₂)
    (T : Transformer d d₁) :
    Transformer.IsLowRankOrScalar (T.padWidth h) ↔ T.IsLowRankOrScalar := by
  simp [Transformer.padWidth, Transformer.IsLowRankOrScalar]

/-- Padding a transformer with trailing identity blocks to reach target block depth $L$. -/
noncomputable def Transformer.padBlocks {d d' : ℕ} (L : ℕ) (T : Transformer d d') :
    Transformer d d' := T ++ List.replicate (L - T.length) (TransformerBlock.id d d')

@[simp] theorem Transformer.evalHardmax_padBlocks {d d' n : ℕ} (L : ℕ) (T : Transformer d d')
    (X : TokenSeq d n) :
    Transformer.evalHardmax (T.padBlocks L) X = Transformer.evalHardmax T X := by
  simp [Transformer.padBlocks]
@[simp] theorem Transformer.evalSoftmax_padBlocks {d d' n : ℕ} (τ : ℝ) (L : ℕ)
    (T : Transformer d d') (X : TokenSeq d n) :
    Transformer.evalSoftmax τ (T.padBlocks L) X = Transformer.evalSoftmax τ T X := by
  simp [Transformer.padBlocks]

theorem Transformer.length_padBlocks {d d' : ℕ} {L : ℕ} {T : Transformer d d'}
    (h : T.length ≤ L) : (T.padBlocks L).length = L := by
  simp [Transformer.padBlocks, Nat.add_sub_of_le h]

theorem Transformer.isLowRankOrScalar_padBlocks {d d' : ℕ} (L : ℕ) {T : Transformer d d'}
    (hT : T.IsLowRankOrScalar) : Transformer.IsLowRankOrScalar (T.padBlocks L) := by
  rw [Transformer.padBlocks, Transformer.isLowRankOrScalar_append]
  refine ⟨hT, fun B hB ↦ ?_⟩
  rw [(List.mem_replicate.mp hB).2]; exact TransformerBlock.isLowRankOrScalar_id d d'

/-- A multi-block transformer lies in `InSubspacesVA` when every block does. -/
def Transformer.InSubspacesVA {d d' : ℕ} (T : Transformer d d') : Prop :=
  ∀ B ∈ T, B.InSubspacesVA

@[simp] theorem Transformer.inSubspacesVA_nil {d d' : ℕ} :
    Transformer.InSubspacesVA ([] : Transformer d d') :=
  fun _ h ↦ False.elim (List.not_mem_nil h)
@[simp] theorem Transformer.inSubspacesVA_cons {d d' : ℕ} (B : TransformerBlock d d')
    (T : Transformer d d') :
    Transformer.InSubspacesVA (B :: T) ↔ B.InSubspacesVA ∧ T.InSubspacesVA := List.forall_mem_cons
@[simp] theorem Transformer.inSubspacesVA_append {d d' : ℕ} (T₁ T₂ : Transformer d d') :
    Transformer.InSubspacesVA (T₁ ++ T₂) ↔ T₁.InSubspacesVA ∧ T₂.InSubspacesVA := by
  simp only [Transformer.InSubspacesVA, List.mem_append]
  exact ⟨fun h ↦ ⟨fun B hB ↦ h B (Or.inl hB), fun B hB ↦ h B (Or.inr hB)⟩,
    fun ⟨h₁, h₂⟩ B hB ↦ hB.elim (h₁ B) (h₂ B)⟩
@[simp] theorem Transformer.inSubspacesVA_padWidth {d d₁ d₂ : ℕ} (h : d₁ ≤ d₂)
    (T : Transformer d d₁) : Transformer.InSubspacesVA (T.padWidth h) ↔ T.InSubspacesVA := by
  simp [Transformer.padWidth, Transformer.InSubspacesVA]
theorem Transformer.inSubspacesVA_padBlocks {d d' : ℕ} (L : ℕ) {T : Transformer d d'}
    (hT : T.InSubspacesVA) : Transformer.InSubspacesVA (T.padBlocks L) := by
  rw [Transformer.padBlocks, Transformer.inSubspacesVA_append]
  refine ⟨hT, fun B hB ↦ ?_⟩
  rw [(List.mem_replicate.mp hB).2]; exact TransformerBlock.inSubspacesVA_id d d'

/-- Every transformer with `IsLowRankOrScalar` lies in `Transformer.InSubspacesVA`. -/
theorem Transformer.IsLowRankOrScalar.inSubspacesVA {d d' : ℕ} {T : Transformer d d'}
    (hT : T.IsLowRankOrScalar) : T.InSubspacesVA := fun B hB ↦ (hT B hB).inSubspacesVA

/-- The effective parameter count $(2 d d' + d' + d + 4) L$ of an $L$-block low-rank/scalar
transformer with embedding dimension $d$ and feed-forward width $d'$, matching the continuous
parameterization $(\eta, W, U, b, \rho, \alpha, \xi, v)$ with $V = \alpha I_d$ and
$A = \xi I_d + v v^\top$ per block. -/
def Transformer.effectiveParamCount (d d' : ℕ) (T : Transformer d d') : ℕ :=
  (2 * d * d' + d' + d + 4) * T.length

/-- Definitional unfolding of `Transformer.effectiveParamCount`. -/
theorem Transformer.effectiveParamCount_def (d d' : ℕ) (T : Transformer d d') :
    Transformer.effectiveParamCount d d' T = (2 * d * d' + d' + d + 4) * T.length := rfl

/-- Rescaling the score matrix $A \mapsto \tau^{-1} A$ of a self-attention layer to normalize
temperature $\tau$ to $1$. -/
noncomputable def SALayer.rescaleTemp {d : ℕ} (τ : ℝ) (p : SALayer d) : SALayer d :=
  ⟨p.ρ, p.V, τ⁻¹ • p.A⟩

/-- Rescaling the score matrix of a transformer block to normalize temperature $\tau$ to $1$. -/
noncomputable def TransformerBlock.rescaleTemp {d d' : ℕ} (τ : ℝ) (B : TransformerBlock d d') :
    TransformerBlock d d' :=
  ⟨B.ff, B.sa.rescaleTemp τ⟩

/-- Rescaling all attention score matrices of a transformer to normalize temperature $\tau$ to $1$.
-/
noncomputable def Transformer.rescaleTemp {d d' : ℕ} (τ : ℝ) (T : Transformer d d') :
    Transformer d d' :=
  T.map (TransformerBlock.rescaleTemp τ)

@[simp] theorem Transformer.length_rescaleTemp {d d' : ℕ} (τ : ℝ) (T : Transformer d d') :
    (T.rescaleTemp τ).length = T.length := List.length_map _

@[simp] theorem Transformer.effectiveParamCount_rescaleTemp {d d' : ℕ} (τ : ℝ)
    (T : Transformer d d') :
    Transformer.effectiveParamCount d d' (T.rescaleTemp τ) =
      Transformer.effectiveParamCount d d' T := by
  simp [Transformer.effectiveParamCount]

/-- Rescaling by any positive temperature $\tau > 0$ preserves `SALayer.IsLowRankOrScalar`. -/
theorem SALayer.isLowRankOrScalar_rescaleTemp {d : ℕ} {τ : ℝ} (hτ : 0 < τ) {p : SALayer d}
    (hp : p.IsLowRankOrScalar) : (p.rescaleTemp τ).IsLowRankOrScalar := by
  refine ⟨hp.1, ?_⟩
  rcases hp.2 with ⟨ξ, hA⟩ | ⟨v, hA⟩
  · exact Or.inl ⟨τ⁻¹ * ξ, by simp [SALayer.rescaleTemp, hA, mul_smul]⟩
  · refine Or.inr ⟨(Real.sqrt τ)⁻¹ • v, ?_⟩
    ext i j
    simp only [SALayer.rescaleTemp, hA, rankOneMat, Matrix.smul_apply, Matrix.vecMulVec_apply,
      PiLp.smul_apply, smul_eq_mul]
    have hsq : (Real.sqrt τ)⁻¹ * (Real.sqrt τ)⁻¹ = τ⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hτ.le]
    calc τ⁻¹ * (v.ofLp i * v.ofLp j) = ((Real.sqrt τ)⁻¹ * (Real.sqrt τ)⁻¹) *
            (v.ofLp i * v.ofLp j) := by rw [hsq]
      _ = (Real.sqrt τ)⁻¹ * v.ofLp i * ((Real.sqrt τ)⁻¹ * v.ofLp j) := by ring

/-- Rescaling by any positive temperature $\tau > 0$ preserves `Transformer.IsLowRankOrScalar`. -/
theorem Transformer.isLowRankOrScalar_rescaleTemp {d d' : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {T : Transformer d d'} (hT : T.IsLowRankOrScalar) :
    (T.rescaleTemp τ).IsLowRankOrScalar := by
  intro B hB
  rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
  exact SALayer.isLowRankOrScalar_rescaleTemp hτ (hT B₀ hB₀)

/-- Rescaling by any temperature $\tau \in \mathbb{R}$ preserves `SALayer.InSubspacesVA`. -/
theorem SALayer.inSubspacesVA_rescaleTemp {d : ℕ} (τ : ℝ) {p : SALayer d}
    (hp : p.InSubspacesVA) : (p.rescaleTemp τ).InSubspacesVA := by
  rcases hp with ⟨hV, ξ, u, v, hA⟩
  refine ⟨hV, τ⁻¹ * ξ, τ⁻¹ • u, v, ?_⟩
  ext i j; simp [SALayer.rescaleTemp, hA, rankOneMat, mul_assoc]

/-- Rescaling by any temperature $\tau \in \mathbb{R}$ preserves `Transformer.InSubspacesVA`. -/
theorem Transformer.inSubspacesVA_rescaleTemp {d d' : ℕ} (τ : ℝ) {T : Transformer d d'}
    (hT : T.InSubspacesVA) : (T.rescaleTemp τ).InSubspacesVA := by
  intro B hB; rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
  exact SALayer.inSubspacesVA_rescaleTemp τ (hT B₀ hB₀)

/-- Evaluating `p.rescaleTemp τ` at temperature $1$ agrees with evaluating `p` at temperature
$\tau$. -/
@[simp] theorem SALayer.evalSoftmax_one_rescaleTemp {d n : ℕ} (τ : ℝ) (p : SALayer d)
    (X : TokenSeq d n) :
    (p.rescaleTemp τ).evalSoftmax 1 X = p.evalSoftmax τ X := by
  ext i c
  simp only [SALayer.evalSoftmax, SALayer.rescaleTemp, softmaxMean, softmaxWeight,
    matVec_smul, real_inner_smul_left, div_eq_inv_mul, inv_one, one_mul]

/-- Evaluating `B.rescaleTemp τ` at temperature $1$ agrees with evaluating `B` at temperature
$\tau$. -/
@[simp] theorem TransformerBlock.evalSoftmax_one_rescaleTemp {d d' n : ℕ} (τ : ℝ)
    (B : TransformerBlock d d') (X : TokenSeq d n) :
    (B.rescaleTemp τ).evalSoftmax 1 X = B.evalSoftmax τ X :=
  SALayer.evalSoftmax_one_rescaleTemp τ B.sa (B.ff.evalSeq X)

/-- Evaluating `T.rescaleTemp τ` at temperature $1$ agrees with evaluating `T` at temperature
$\tau$. -/
@[simp] theorem Transformer.evalSoftmax_one_rescaleTemp {d d' n : ℕ} (τ : ℝ)
    (T : Transformer d d') (X : TokenSeq d n) :
    (T.rescaleTemp τ).evalSoftmax 1 X = T.evalSoftmax τ X := by
  induction T generalizing X with
  | nil => rfl
  | cons B T ih =>
    simp only [Transformer.rescaleTemp, List.map_cons, Transformer.evalSoftmax_cons,
      TransformerBlock.evalSoftmax_one_rescaleTemp]
    exact ih (B.evalSoftmax τ X)

/-- Hardmax multi-block transformer evaluation is permutation-equivariant. -/
theorem Transformer.evalHardmax_comp_equiv {d d' n n' : ℕ} (T : Transformer d d')
    (e : Fin n' ≃ Fin n) (X : TokenSeq d n) :
    T.evalHardmax (X ∘ e) = T.evalHardmax X ∘ e := by
  induction T generalizing X with
  | nil => rfl
  | cons B T ih =>
    rw [Transformer.evalHardmax_cons, Transformer.evalHardmax_cons,
      B.evalHardmax_comp_equiv e X, ih]

/-- Softmax multi-block transformer evaluation is permutation-equivariant. -/
theorem Transformer.evalSoftmax_comp_equiv {d d' n n' : ℕ} (τ : ℝ) (T : Transformer d d')
    (e : Fin n' ≃ Fin n) (X : TokenSeq d n) :
    T.evalSoftmax τ (X ∘ e) = T.evalSoftmax τ X ∘ e := by
  induction T generalizing X with
  | nil => rfl
  | cons B T ih =>
    rw [Transformer.evalSoftmax_cons, Transformer.evalSoftmax_cons,
      B.evalSoftmax_comp_equiv τ e X, ih]

/-- A self-attention-first block $\mathbb{FF} \circ \mathbb{SA}$ in dimension $d$ and width $d'$. -/
@[ext]
structure SAFirstBlock (d d' : ℕ) where
  /-- Self-attention sublayer parameters. -/
  sa : SALayer d
  /-- Feed-forward sublayer parameters. -/
  ff : FFLayer d d'

/-- Hardmax evaluation of a self-attention-first block: $\mathbb{FF}(\mathbb{SA}^0(X))$. -/
noncomputable def SAFirstBlock.evalHardmax {d d' n : ℕ} (B : SAFirstBlock d d')
    (X : TokenSeq d n) : TokenSeq d n := B.ff.evalSeq (B.sa.evalHardmax X)

/-- Softmax evaluation of an `SAFirstBlock` at $\tau$: $\mathbb{FF}(\mathbb{SA}^\tau(X))$. -/
noncomputable def SAFirstBlock.evalSoftmax {d d' n : ℕ} (τ : ℝ) (B : SAFirstBlock d d')
    (X : TokenSeq d n) : TokenSeq d n := B.ff.evalSeq (B.sa.evalSoftmax τ X)

/-- A self-attention-first block satisfies `IsLowRankOrScalar` when `B.sa` does. -/
def SAFirstBlock.IsLowRankOrScalar {d d' : ℕ} (B : SAFirstBlock d d') : Prop :=
  B.sa.IsLowRankOrScalar

/-- A multi-block self-attention-first transformer in dimension $d$ with feed-forward width $d'$. -/
abbrev SAFirstTransformer (d d' : ℕ) : Type := List (SAFirstBlock d d')

/-- Hardmax evaluation of a multi-block self-attention-first transformer. -/
noncomputable def SAFirstTransformer.evalHardmax {d d' n : ℕ} (T : SAFirstTransformer d d')
    (X : TokenSeq d n) : TokenSeq d n := T.foldl (fun Y B ↦ B.evalHardmax Y) X

/-- Softmax evaluation of a multi-block self-attention-first transformer at temperature $\tau$. -/
noncomputable def SAFirstTransformer.evalSoftmax {d d' n : ℕ} (τ : ℝ)
    (T : SAFirstTransformer d d') (X : TokenSeq d n) : TokenSeq d n :=
  T.foldl (fun Y B ↦ B.evalSoftmax τ Y) X

@[simp] theorem SAFirstTransformer.evalHardmax_nil {d d' n : ℕ} (X : TokenSeq d n) :
    SAFirstTransformer.evalHardmax ([] : SAFirstTransformer d d') X = X := rfl
@[simp] theorem SAFirstTransformer.evalHardmax_cons {d d' n : ℕ} (B : SAFirstBlock d d')
    (T : SAFirstTransformer d d') (X : TokenSeq d n) :
    SAFirstTransformer.evalHardmax (B :: T) X =
      SAFirstTransformer.evalHardmax T (B.evalHardmax X) := rfl
@[simp] theorem SAFirstTransformer.evalSoftmax_nil {d d' n : ℕ} (τ : ℝ) (X : TokenSeq d n) :
    SAFirstTransformer.evalSoftmax τ ([] : SAFirstTransformer d d') X = X := rfl
@[simp] theorem SAFirstTransformer.evalSoftmax_cons {d d' n : ℕ} (τ : ℝ) (B : SAFirstBlock d d')
    (T : SAFirstTransformer d d') (X : TokenSeq d n) :
    SAFirstTransformer.evalSoftmax τ (B :: T) X =
      SAFirstTransformer.evalSoftmax τ T (B.evalSoftmax τ X) := rfl

/-- A self-attention-first transformer satisfies `IsLowRankOrScalar` when every block does. -/
def SAFirstTransformer.IsLowRankOrScalar {d d' : ℕ} (T : SAFirstTransformer d d') : Prop :=
  ∀ B ∈ T, B.IsLowRankOrScalar

@[simp] theorem SAFirstTransformer.isLowRankOrScalar_nil {d d' : ℕ} :
    SAFirstTransformer.IsLowRankOrScalar ([] : SAFirstTransformer d d') :=
  fun _ h ↦ False.elim (List.not_mem_nil h)
@[simp] theorem SAFirstTransformer.isLowRankOrScalar_cons {d d' : ℕ} (B : SAFirstBlock d d')
    (T : SAFirstTransformer d d') :
    SAFirstTransformer.IsLowRankOrScalar (B :: T) ↔
      B.IsLowRankOrScalar ∧ T.IsLowRankOrScalar := List.forall_mem_cons

/-- Shift-pairing translation from a leading `SALayer` and an `FF`-first transformer to an
`SA`-first transformer ending with `FFLayer.id`. -/
noncomputable def SAFirstTransformer.ofTransformerAux {d d' : ℕ} (sa₀ : SALayer d) :
    Transformer d d' → SAFirstTransformer d d'
  | [] => [⟨sa₀, FFLayer.id d d'⟩]
  | B :: T => ⟨sa₀, B.ff⟩ :: SAFirstTransformer.ofTransformerAux B.sa T

@[simp] theorem SAFirstTransformer.length_ofTransformerAux {d d' : ℕ} (sa₀ : SALayer d)
    (T : Transformer d d') : (SAFirstTransformer.ofTransformerAux sa₀ T).length = T.length + 1 := by
  induction T generalizing sa₀ with
  | nil => rfl
  | cons B T ih => simp [SAFirstTransformer.ofTransformerAux, ih, Nat.add_assoc]

theorem SAFirstTransformer.isLowRankOrScalar_ofTransformerAux {d d' : ℕ} {sa₀ : SALayer d}
    {T : Transformer d d'} (hsa : sa₀.IsLowRankOrScalar) (hT : T.IsLowRankOrScalar) :
    (SAFirstTransformer.ofTransformerAux sa₀ T).IsLowRankOrScalar := by
  induction T generalizing sa₀ with
  | nil =>
    rw [SAFirstTransformer.ofTransformerAux, SAFirstTransformer.isLowRankOrScalar_cons]
    exact ⟨hsa, SAFirstTransformer.isLowRankOrScalar_nil⟩
  | cons B T ih =>
    rw [SAFirstTransformer.ofTransformerAux, SAFirstTransformer.isLowRankOrScalar_cons]
    rw [Transformer.isLowRankOrScalar_cons] at hT; exact ⟨hsa, ih hT.1 hT.2⟩

theorem SAFirstTransformer.evalHardmax_ofTransformerAux {d d' n : ℕ} (sa₀ : SALayer d)
    (T : Transformer d d') (X : TokenSeq d n) :
    (SAFirstTransformer.ofTransformerAux sa₀ T).evalHardmax X =
      T.evalHardmax (sa₀.evalHardmax X) := by
  induction T generalizing sa₀ X with
  | nil => simp [SAFirstTransformer.ofTransformerAux, SAFirstBlock.evalHardmax]
  | cons B T ih =>
    simp only [SAFirstTransformer.ofTransformerAux, SAFirstTransformer.evalHardmax_cons,
      SAFirstBlock.evalHardmax, Transformer.evalHardmax_cons]
    exact ih B.sa (B.ff.evalSeq (sa₀.evalHardmax X))

theorem SAFirstTransformer.evalSoftmax_ofTransformerAux {d d' n : ℕ} (τ : ℝ) (sa₀ : SALayer d)
    (T : Transformer d d') (X : TokenSeq d n) :
    (SAFirstTransformer.ofTransformerAux sa₀ T).evalSoftmax τ X =
      T.evalSoftmax τ (sa₀.evalSoftmax τ X) := by
  induction T generalizing sa₀ X with
  | nil => simp [SAFirstTransformer.ofTransformerAux, SAFirstBlock.evalSoftmax]
  | cons B T ih =>
    simp only [SAFirstTransformer.ofTransformerAux, SAFirstTransformer.evalSoftmax_cons,
      SAFirstBlock.evalSoftmax, Transformer.evalSoftmax_cons]
    exact ih B.sa (B.ff.evalSeq (sa₀.evalSoftmax τ X))

/-- Block-order irrelevance: every transformer `T` with $\mathbb{SA} \circ \mathbb{FF}$ blocks is
realized identically in hardmax and softmax evaluation by a self-attention-first transformer `T'`
of depth `T.length + 1`, preserving `IsLowRankOrScalar`. -/
theorem exists_saFirst_eq_evalHardmax_and_evalSoftmax {d d' : ℕ} (T : Transformer d d') :
    ∃ T' : SAFirstTransformer d d',
      T'.length = T.length + 1 ∧
      (T.IsLowRankOrScalar → T'.IsLowRankOrScalar) ∧
      (∀ (n : ℕ) (X : TokenSeq d n), T'.evalHardmax X = T.evalHardmax X) ∧
      (∀ (τ : ℝ) (n : ℕ) (X : TokenSeq d n), T'.evalSoftmax τ X = T.evalSoftmax τ X) :=
  ⟨SAFirstTransformer.ofTransformerAux (SALayer.id d) T,
    SAFirstTransformer.length_ofTransformerAux _ _,
    fun hT ↦ SAFirstTransformer.isLowRankOrScalar_ofTransformerAux
      (SALayer.isLowRankOrScalar_id d) hT,
    fun _ X ↦ by simp [SAFirstTransformer.evalHardmax_ofTransformerAux],
    fun τ _ X ↦ by simp [SAFirstTransformer.evalSoftmax_ofTransformerAux]⟩

/-! ### Section 1.5: Feed-Forward-Only Architectures versus Transformers -/

/-- A feed-forward-only sequence map $\mathrm{T}_{\mathrm{FF}}(X)_i = \varphi(X_i)$ applying the
same token map $\varphi : \mathbb{R}^d \to \mathbb{R}^d$ independently to every token. -/
def evalFFOnly {d n : ℕ} (φ : Token d → Token d) (X : TokenSeq d n) : TokenSeq d n :=
  fun i ↦ φ (X i)

/-- A feed-forward-only sequence map cannot simultaneously interpolate two input sequences
$X^1, X^2$ sharing a token ($X^1_{i_1} = X^2_{i_2}$) when their target token sets $Y^1, Y^2$ are
disjoint. -/
theorem not_exists_evalFFOnly_interp_of_shared_token {d n₁ n₂ m₁ m₂ : ℕ}
    {X₁ : TokenSeq d n₁} {X₂ : TokenSeq d n₂} {Y₁ : TokenSeq d m₁} {Y₂ : TokenSeq d m₂}
    {i₁ : Fin n₁} {i₂ : Fin n₂} (hshare : X₁ i₁ = X₂ i₂)
    (hdisj : Disjoint (Set.range Y₁) (Set.range Y₂)) :
    ¬ ∃ φ : Token d → Token d,
      Set.range (evalFFOnly φ X₁) = Set.range Y₁ ∧
      Set.range (evalFFOnly φ X₂) = Set.range Y₂ := by
  rintro ⟨φ, h₁, h₂⟩
  have hmem₁ : φ (X₁ i₁) ∈ Set.range Y₁ := by rw [← h₁]; exact ⟨i₁, rfl⟩
  have hmem₂ : φ (X₁ i₁) ∈ Set.range Y₂ := by rw [hshare, ← h₂]; exact ⟨i₂, rfl⟩
  exact Set.disjoint_left.mp hdisj hmem₁ hmem₂

/-! ### Section 7.2.3 & 7.2.4: Multi-Head Attention and Causal/Masked Self-Attention -/

/-- Parameters of an $H$-head self-attention layer in dimension $d$: residual weight $\rho$ and
head-specific matrices $V^h, A^h \in \mathbb{R}^{d \times d}$ for $h \in [H]$. -/
@[ext]
structure MultiHeadSALayer (d H : ℕ) where
  /-- Residual weight $\rho \in \mathbb{R}$. -/
  ρ : ℝ
  /-- Per-head value matrices $V^h \in \mathbb{R}^{d \times d}$. -/
  V : Fin H → Matrix (Fin d) (Fin d) ℝ
  /-- Per-head attention score matrices $A^h \in \mathbb{R}^{d \times d}$. -/
  A : Fin H → Matrix (Fin d) (Fin d) ℝ

/-- Hardmax evaluation of an $H$-head self-attention layer:
$\mathrm{SA}^0_i(X) = \rho X_i + \sum_{h=1}^H V^h \mathcal{M}^0_i(X, A^h)$. -/
noncomputable def MultiHeadSALayer.evalHardmax {d H n : ℕ} (p : MultiHeadSALayer d H)
    (X : TokenSeq d n) : TokenSeq d n :=
  fun i ↦ p.ρ • X i + ∑ h : Fin H, matVec (p.V h) (hardmaxMean X (p.A h) i)

/-- Softmax evaluation of an $H$-head self-attention layer at temperature $\tau$:
$\mathrm{SA}^\tau_i(X) = \rho X_i + \sum_{h=1}^H V^h \mathcal{M}^\tau_i(X, A^h)$. -/
noncomputable def MultiHeadSALayer.evalSoftmax {d H n : ℕ} (τ : ℝ) (p : MultiHeadSALayer d H)
    (X : TokenSeq d n) : TokenSeq d n :=
  fun i ↦ p.ρ • X i + ∑ h : Fin H, matVec (p.V h) (softmaxMean τ X (p.A h) i)

/-- Embed a single-head self-attention layer into a 1-head `MultiHeadSALayer`. -/
def SALayer.toMultiHead {d : ℕ} (p : SALayer d) : MultiHeadSALayer d 1 :=
  ⟨p.ρ, fun _ ↦ p.V, fun _ ↦ p.A⟩

@[simp] theorem SALayer.evalHardmax_toMultiHead {d n : ℕ} (p : SALayer d) (X : TokenSeq d n) :
    p.toMultiHead.evalHardmax X = p.evalHardmax X := by
  ext i k; simp [SALayer.toMultiHead, MultiHeadSALayer.evalHardmax, SALayer.evalHardmax]
@[simp] theorem SALayer.evalSoftmax_toMultiHead {d n : ℕ} (τ : ℝ) (p : SALayer d)
    (X : TokenSeq d n) : p.toMultiHead.evalSoftmax τ X = p.evalSoftmax τ X := by
  ext i k; simp [SALayer.toMultiHead, MultiHeadSALayer.evalSoftmax, SALayer.evalSoftmax]

/-- The causal prefix subsequence $X_{\le t} = (X_0, \dots, X_t) \in (\mathbb{R}^d)^{t+1}$ of
$X \in (\mathbb{R}^d)^n$ up to token index $t \in [n]$. -/
def prefixSeq {d n : ℕ} (X : TokenSeq d n) (t : Fin n) : TokenSeq d (t.val + 1) :=
  fun i ↦ X ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt t.isLt)⟩

/-- Masked (causal) hardmax self-attention layer where token $t$ attends only to tokens
$\ell \le t$: $\mathrm{SA}_t(X) = \rho X_t + V \sum_{\ell \le t} \pi^0_{t\ell}(X_{\le t}, A)
X_\ell$. -/
noncomputable def SALayer.evalMaskedHardmax {d n : ℕ} (p : SALayer d) (X : TokenSeq d n) :
    TokenSeq d n :=
  fun t ↦ p.evalHardmax (prefixSeq X t) ⟨t.val, Nat.lt_succ_self t.val⟩

/-- Masked (causal) softmax self-attention layer at temperature $\tau$ where token $t$ attends
only to tokens $\ell \le t$:
$\mathrm{SA}^\tau_t(X) = \rho X_t + V \sum_{\ell \le t} \pi^\tau_{t\ell}(X_{\le t}, A) X_\ell$. -/
noncomputable def SALayer.evalMaskedSoftmax {d n : ℕ} (τ : ℝ) (p : SALayer d) (X : TokenSeq d n) :
    TokenSeq d n :=
  fun t ↦ p.evalSoftmax τ (prefixSeq X t) ⟨t.val, Nat.lt_succ_self t.val⟩

/-- Clamped single-token target $Y_{\min(t, m-1)}$ used in the causal/masked reformulation. -/
def clampedTargetToken {d m : ℕ} [NeZero m] (Y : TokenSeq d m) (t : ℕ) : Token d :=
  if h : t < m then Y ⟨t, h⟩ else Y ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩

/-- For $n \ge m > 0$, the set of clamped prefix targets $\{Y_{\min(t, m-1)}\}_{t \in [n]}$ equals
the target token set of $Y$. -/
theorem range_clampedTargetToken {d n m : ℕ} [NeZero m] (hmn : m ≤ n) (Y : TokenSeq d m) :
    Set.range (fun t : Fin n ↦ clampedTargetToken Y t.val) = Set.range Y := by
  ext y; simp only [Set.mem_range, clampedTargetToken]
  refine ⟨?_, fun ⟨k, hk⟩ ↦ ⟨⟨k.val, Nat.lt_of_lt_of_le k.isLt hmn⟩, by simp [k.isLt, hk]⟩⟩
  rintro ⟨t, rfl⟩
  split_ifs with h
  · exact ⟨⟨t.val, h⟩, rfl⟩
  · exact ⟨⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩, rfl⟩

/-- Causal hardmax transformer evaluation reconstructed from prefix subsequences $X_{\le t}$. -/
noncomputable def causalHardmaxFromPrefix {d d' n : ℕ} (T : Transformer d d')
    (X : TokenSeq d n) : TokenSeq d n :=
  fun t ↦ T.evalHardmax (prefixSeq X t) ⟨t.val, Nat.lt_succ_self t.val⟩

/-- Causal softmax transformer evaluation reconstructed from prefix subsequences $X_{\le t}$. -/
noncomputable def causalSoftmaxFromPrefix {d d' n : ℕ} (τ : ℝ) (T : Transformer d d')
    (X : TokenSeq d n) : TokenSeq d n :=
  fun t ↦ T.evalSoftmax τ (prefixSeq X t) ⟨t.val, Nat.lt_succ_self t.val⟩

/-- For a single transformer block `[B]`, prefix-based causal hardmax evaluation coincides with
applying `B.ff` followed by masked hardmax self-attention `B.sa.evalMaskedHardmax`. -/
theorem causalHardmaxFromPrefix_singleton {d d' n : ℕ} (B : TransformerBlock d d')
    (X : TokenSeq d n) :
    causalHardmaxFromPrefix [B] X = B.sa.evalMaskedHardmax (B.ff.evalSeq X) := rfl

/-- For a single transformer block `[B]`, prefix-based causal softmax evaluation coincides with
applying `B.ff` followed by masked softmax self-attention `B.sa.evalMaskedSoftmax τ`. -/
theorem causalSoftmaxFromPrefix_singleton {d d' n : ℕ} (τ : ℝ) (B : TransformerBlock d d')
    (X : TokenSeq d n) :
    causalSoftmaxFromPrefix τ [B] X = B.sa.evalMaskedSoftmax τ (B.ff.evalSeq X) := rfl

/-- If a hardmax transformer $T$ maps every prefix $X_{\le t}$ to $\{Y_{\min(t, m-1)}\}$ with
$m \le n$, then `causalHardmaxFromPrefix T X` has token set equal to $Y$. -/
theorem range_causalHardmaxFromPrefix_eq {d d' n m : ℕ} [NeZero m] (hmn : m ≤ n)
    (T : Transformer d d') (X : TokenSeq d n) (Y : TokenSeq d m)
    (hinterp : ∀ t : Fin n,
      Set.range (T.evalHardmax (prefixSeq X t)) = {clampedTargetToken Y t.val}) :
    Set.range (causalHardmaxFromPrefix T X) = Set.range Y := by
  have hfun : causalHardmaxFromPrefix T X = fun t : Fin n ↦ clampedTargetToken Y t.val := by
    ext t : 1
    have hmem : causalHardmaxFromPrefix T X t ∈ Set.range (T.evalHardmax (prefixSeq X t)) :=
      ⟨⟨t.val, Nat.lt_succ_self t.val⟩, rfl⟩
    rwa [hinterp t, Set.mem_singleton_iff] at hmem
  rw [hfun, range_clampedTargetToken hmn Y]

/-- If a softmax transformer $T$ at temperature $\tau$ maps every prefix $X_{\le t}$ to
$\{Y_{\min(t, m-1)}\}$ with $m \le n$, then `causalSoftmaxFromPrefix τ T X` has token set equal to
$Y$. -/
theorem range_causalSoftmaxFromPrefix_eq {d d' n m : ℕ} [NeZero m] (τ : ℝ) (hmn : m ≤ n)
    (T : Transformer d d') (X : TokenSeq d n) (Y : TokenSeq d m)
    (hinterp : ∀ t : Fin n,
      Set.range (T.evalSoftmax τ (prefixSeq X t)) = {clampedTargetToken Y t.val}) :
    Set.range (causalSoftmaxFromPrefix τ T X) = Set.range Y := by
  have hfun : causalSoftmaxFromPrefix τ T X = fun t : Fin n ↦ clampedTargetToken Y t.val := by
    ext t : 1
    have hmem : causalSoftmaxFromPrefix τ T X t ∈ Set.range (T.evalSoftmax τ (prefixSeq X t)) :=
      ⟨⟨t.val, Nat.lt_succ_self t.val⟩, rfl⟩
    rwa [hinterp t, Set.mem_singleton_iff] at hmem
  rw [hfun, range_clampedTargetToken hmn Y]

end Papers.arxiv_2502_02270

end
