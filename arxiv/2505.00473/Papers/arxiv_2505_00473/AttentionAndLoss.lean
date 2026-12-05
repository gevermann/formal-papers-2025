module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuwen Sun, Lihong Feng, Peter Benner,
   "Spatially-Enhanced Temporal Fusion Transformer: Interpretable Multi-Output Prediction for
   Parametric Dynamical Systems with Time-Varying Inputs", arXiv:2505.00473 (v2),
   https://arxiv.org/abs/2505.00473. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spatio-Temporal Reshaping, Block-Wise Masked Attention, and Loss Equivalence

This module formalizes Section 3 of Shuwen Sun, Lihong Feng, and Peter Benner,
*"Spatially-Enhanced Temporal Fusion Transformer: Interpretable Multi-Output Prediction for
Parametric Dynamical Systems with Time-Varying Inputs"* (`arXiv:2505.00473v2`).

## Main declarations

* `Papers.«arxiv-2505.00473».TemporalTable`, `Papers.«arxiv-2505.00473».SpatioTemporalTable`,
  `Papers.«arxiv-2505.00473».datasetReshapeEquiv`: lossless reshaping of a standard TFT dataset
  with $n_p n_T$ rows and $n_o$ output columns into a flattened spatio-temporal dataset with
  $n_p n_T n_o$ rows and a single scalar output column (Section 3.1, Eqs. (2)–(3)).
* `Papers.«arxiv-2505.00473».scaledDotProductScores`,
  `Papers.«arxiv-2505.00473».maskedSoftmaxRow`,
  `Papers.«arxiv-2505.00473».maskedAttentionMatrix`,
  `Papers.«arxiv-2505.00473».selfAttentionOutput`,
  `Papers.«arxiv-2505.00473».interpretableMultiHeadAttention`: scaled dot-product masked
  self-attention and head-averaged interpretable multi-head attention weight matrices
  $\overline{\boldsymbol{A}} = \frac{1}{n_h} \sum_{h=1}^{n_h} \boldsymbol{A}_h$
  (Section 3.2, Eqs. (4)–(5)).
* `Papers.«arxiv-2505.00473».causalBlockMask`,
  `Papers.«arxiv-2505.00473».blockMaskedAttention`,
  `Papers.«arxiv-2505.00473».blockMaskedAttention_block_eq_zero_of_lt`,
  `Papers.«arxiv-2505.00473».blockMaskedAttention_block_pos_of_le`,
  `Papers.«arxiv-2505.00473».sum_row_blockMaskedAttention`,
  `Papers.«arxiv-2505.00473».linearCausalBlockMask_singleOutput_eq`: block-wise causal masked
  attention $\widetilde{\boldsymbol{A}} \in \mathbb{R}^{(n_o n_t) \times (n_o n_t)}$, proving
  future-block vanishing ($t_i < t_j$), strict positivity on all present and past blocks
  ($t_j \le t_i$, including intra-step cross-output interactions), row-stochasticity, and exact
  reduction to standard causal attention when $n_o = 1$ (Section 3.2).
* `Papers.«arxiv-2505.00473».quantilePinball`,
  `Papers.«arxiv-2505.00473».quantilePinball_half_cases`,
  `Papers.«arxiv-2505.00473».quantilePinball_half_eq`,
  `Papers.«arxiv-2505.00473».maeDatasetLoss`,
  `Papers.«arxiv-2505.00473».quantileDatasetLoss`,
  `Papers.«arxiv-2505.00473».mseDatasetLoss`,
  `Papers.«arxiv-2505.00473».quantileDatasetLoss_half_eq`,
  `Papers.«arxiv-2505.00473».quantileDatasetLoss_half_eq_single_output`: pinball quantile loss,
  $L_1$-norm MAE loss, auxiliary $L_2$-norm MSE loss, and the equivalence of the $q = 0.5$
  quantile loss with the MAE loss (Section 3.3, Theorem 3.1, Eqs. (6)–(10)).

## Source correspondence

* Section 3.1 (`\label{sec:dataprep}`, `\label{eq:tft_data}`, `\label{eq:motft_data}`):
  `TemporalTable`, `SpatioTemporalTable`, `reshapeToSpatioTemporal`, `reshapeToTemporal`,
  `datasetReshapeEquiv`, `spatioTemporalRowCount`, `spatioTemporalColCount`.
* Section 3.2 (Eqs. (4)–(5)): `scaledDotProductScores`, `maskedSoftmaxRow`,
  `maskedAttentionMatrix`, `selfAttentionOutput`, `interpretableMultiHeadAttention`,
  `causalBlockMask`, `blockMaskedAttention`, `blockMaskedAttention_block_eq_zero_of_lt`,
  `blockMaskedAttention_block_pos_of_le`, `sum_row_blockMaskedAttention`,
  `linearCausalBlockMask_singleOutput_eq`.
* Section 3.3 (`\label{eq:maeloss}`, Theorem 3.1, `\label{eq:qloss}`, Eqs. (8)–(10), and
  `\label{eq:mseloss}` commented out in v2): `posPart`, `quantilePinball`,
  `quantilePinball_half_cases`, `quantilePinball_half_eq`, `stepL1Error`, `stepL2Error`,
  `maeDatasetLoss`, `quantileDatasetLoss`, `mseDatasetLoss`, `quantileDatasetLoss_half_eq`,
  `quantileDatasetLoss_half_eq_single_output`, `mseDatasetLoss_le_maeDatasetLoss`.
-/

@[expose] public section

namespace Papers.arxiv_2505_00473

/-! ### Section 3.1: Spatio-Temporal Dataset Reshaping -/

/-- A multi-output temporal dataset in the standard TFT layout (`\label{eq:tft_data}`), storing
`np` parameter samples, `nT` time steps, `nI` external inputs, `p` static parameters, and `no`
simultaneous outputs per `(parameter, time)` pair. -/
@[ext]
structure TemporalTable (np nT nI p no : ℕ) where
  /-- Time grid $t_1, \dots, t_{n_T}$. -/
  timeGrid : Fin nT → ℝ
  /-- Parameter samples $\boldsymbol{\mu}^1, \dots, \boldsymbol{\mu}^{n_p} \in \mathbb{R}^p$. -/
  params : Fin np → Fin p → ℝ
  /-- External input trajectories $u_r(t_k, \boldsymbol{\mu}^m)$. -/
  inputs : Fin np → Fin nT → Fin nI → ℝ
  /-- Multi-output responses $y_l(t_k, \boldsymbol{\mu}^m)$. -/
  outputs : Fin np → Fin nT → Fin no → ℝ

/-- A flattened spatio-temporal dataset in the SE-TFT layout (`\label{eq:motft_data}`), where
each `(parameter, time)` row is duplicated `no` times so all `no` outputs occupy a single scalar
output column across `np * nT * no` rows. -/
@[ext]
structure SpatioTemporalTable (np nT nI p no : ℕ) where
  /-- Time grid $t_1, \dots, t_{n_T}$. -/
  timeGrid : Fin nT → ℝ
  /-- Parameter samples $\boldsymbol{\mu}^1, \dots, \boldsymbol{\mu}^{n_p} \in \mathbb{R}^p$. -/
  params : Fin np → Fin p → ℝ
  /-- External input trajectories $u_r(t_k, \boldsymbol{\mu}^m)$. -/
  inputs : Fin np → Fin nT → Fin nI → ℝ
  /-- Flattened scalar output column indexed by linear row `r : Fin (np * nT * no)`. -/
  scalarOutput : Fin (np * nT * no) → ℝ

/-- Row-index bijection $((m, k), l) \simeq \mathrm{Fin}(n_p n_T n_o)$ flattening parameter index
`m`, time index `k`, and output-channel index `l` in lexicographic order. -/
def spatioTemporalRowEquiv (np nT no : ℕ) :
    (Fin np × Fin nT) × Fin no ≃ Fin (np * nT * no) :=
  (finProdFinEquiv.prodCongr (Equiv.refl (Fin no))).trans finProdFinEquiv

/-- Total row count $n_p n_T n_o$ of the reshaped SE-TFT dataset (`\label{eq:motft_data}`). -/
def spatioTemporalRowCount (np nT no : ℕ) : ℕ :=
  np * nT * no

/-- Total column count $4 + n_I + p$ of the reshaped SE-TFT dataset (`\label{eq:motft_data}`):
sample counter, parameter ID, time instant, `nI` inputs, `p` parameters, and 1 scalar output. -/
def spatioTemporalColCount (nI p : ℕ) : ℕ :=
  4 + nI + p

/-- Reshape a multi-output `TemporalTable` into a single-output-column
`SpatioTemporalTable` by duplicating `(time, inputs, params)` across the `no` output channels
(`\label{eq:motft_data}`). -/
def reshapeToSpatioTemporal {np nT nI p no : ℕ}
    (T : TemporalTable np nT nI p no) : SpatioTemporalTable np nT nI p no where
  timeGrid := T.timeGrid
  params := T.params
  inputs := T.inputs
  scalarOutput r :=
    let idx := (spatioTemporalRowEquiv np nT no).symm r
    T.outputs idx.1.1 idx.1.2 idx.2

/-- Inverse reshaping recovering the multi-output `TemporalTable` from a `SpatioTemporalTable`. -/
def reshapeToTemporal {np nT nI p no : ℕ}
    (S : SpatioTemporalTable np nT nI p no) : TemporalTable np nT nI p no where
  timeGrid := S.timeGrid
  params := S.params
  inputs := S.inputs
  outputs m k l := S.scalarOutput (spatioTemporalRowEquiv np nT no ((m, k), l))

@[simp]
lemma reshapeToSpatioTemporal_apply {np nT nI p no : ℕ}
    (T : TemporalTable np nT nI p no) (m : Fin np) (k : Fin nT) (l : Fin no) :
    (reshapeToSpatioTemporal T).scalarOutput (spatioTemporalRowEquiv np nT no ((m, k), l)) =
      T.outputs m k l := by
  simp [reshapeToSpatioTemporal]

@[simp]
lemma reshapeToTemporal_apply {np nT nI p no : ℕ}
    (S : SpatioTemporalTable np nT nI p no) (m : Fin np) (k : Fin nT) (l : Fin no) :
    (reshapeToTemporal S).outputs m k l =
      S.scalarOutput (spatioTemporalRowEquiv np nT no ((m, k), l)) :=
  rfl

/-- Lossless bijection between TFT multi-output datasets (`\label{eq:tft_data}`) and SE-TFT
reshaped spatio-temporal datasets (`\label{eq:motft_data}`). -/
def datasetReshapeEquiv (np nT nI p no : ℕ) :
    TemporalTable np nT nI p no ≃ SpatioTemporalTable np nT nI p no where
  toFun := reshapeToSpatioTemporal
  invFun := reshapeToTemporal
  left_inv T := by
    ext m k l <;> simp [reshapeToTemporal, reshapeToSpatioTemporal]
  right_inv S := by
    ext r <;> simp [reshapeToSpatioTemporal, reshapeToTemporal]

/-! ### Section 3.2: Masked Self-Attention and Block-Wise Causal Attention -/

/-- Scaled dot-product attention score matrix $\boldsymbol{Q} \boldsymbol{K}^T / \sqrt{d_k}$
for queries `Q` and keys `K` of width `dk`. -/
noncomputable def scaledDotProductScores {M dk : ℕ}
    (Q K : Matrix (Fin M) (Fin dk) ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  (1 / Real.sqrt (dk : ℝ)) • (Q * K.transpose)

/-- Masked softmax weight at column `j` for a row score vector `scores` and unmasked support
`mask : Finset α`: entries outside `mask` are masked to `0`, while entries inside `mask`
receive `mask.softmax scores j`. -/
noncomputable def maskedSoftmaxRow {α : Type*} [DecidableEq α]
    (mask : Finset α) (scores : α → ℝ) (j : α) : ℝ :=
  if j ∈ mask then mask.softmax scores j else 0

lemma maskedSoftmaxRow_eq_zero_of_not_mem {α : Type*} [DecidableEq α]
    {mask : Finset α} (scores : α → ℝ) {j : α} (hj : j ∉ mask) :
    maskedSoftmaxRow mask scores j = 0 := by
  simp [maskedSoftmaxRow, hj]

lemma maskedSoftmaxRow_eq_softmax_of_mem {α : Type*} [DecidableEq α]
    {mask : Finset α} (scores : α → ℝ) {j : α} (hj : j ∈ mask) :
    maskedSoftmaxRow mask scores j = mask.softmax scores j := by
  simp [maskedSoftmaxRow, hj]

/-- Every entry of `maskedSoftmaxRow` is nonnegative. -/
theorem maskedSoftmaxRow_nonneg {α : Type*} [DecidableEq α]
    (mask : Finset α) (scores : α → ℝ) (j : α) :
    0 ≤ maskedSoftmaxRow mask scores j := by
  by_cases hj : j ∈ mask
  · rw [maskedSoftmaxRow_eq_softmax_of_mem scores hj]
    exact Finset.softmax_nonneg mask scores j
  · rw [maskedSoftmaxRow_eq_zero_of_not_mem scores hj]

/-- Every entry of `maskedSoftmaxRow` is at most `1`. -/
theorem maskedSoftmaxRow_le_one {α : Type*} [DecidableEq α]
    (mask : Finset α) (scores : α → ℝ) (j : α) :
    maskedSoftmaxRow mask scores j ≤ 1 := by
  by_cases hj : j ∈ mask
  · rw [maskedSoftmaxRow_eq_softmax_of_mem scores hj]
    exact Finset.softmax_le_one scores hj
  · rw [maskedSoftmaxRow_eq_zero_of_not_mem scores hj]
    exact zero_le_one

/-- Inside the unmasked set `mask`, every weight of `maskedSoftmaxRow` is strictly positive. -/
theorem maskedSoftmaxRow_pos {α : Type*} [DecidableEq α]
    {mask : Finset α} (scores : α → ℝ) {j : α} (hj : j ∈ mask) :
    0 < maskedSoftmaxRow mask scores j := by
  rw [maskedSoftmaxRow_eq_softmax_of_mem scores hj]
  exact Finset.softmax_pos ⟨j, hj⟩ scores j

/-- When `mask` is nonempty, `maskedSoftmaxRow` sums to `1` over any finite ambient type. -/
theorem sum_maskedSoftmaxRow {α : Type*} [Fintype α] [DecidableEq α]
    {mask : Finset α} (hmask : mask.Nonempty) (scores : α → ℝ) :
    ∑ j : α, maskedSoftmaxRow mask scores j = 1 := by
  calc
    ∑ j : α, maskedSoftmaxRow mask scores j
        = ∑ j : α, if j ∈ mask then mask.softmax scores j else 0 := rfl
    _ = ∑ j ∈ mask, mask.softmax scores j := by
        rw [← Finset.sum_filter]
        congr 1
        ext j
        simp
    _ = 1 := Finset.sum_softmax hmask scores

/-- Masked attention weight matrix $\boldsymbol{A}(\boldsymbol{Q}, \boldsymbol{K})$ obtained by
applying row-wise masked softmax to $\boldsymbol{Q}\boldsymbol{K}^T / \sqrt{d_k}$. -/
noncomputable def maskedAttentionMatrix {M dk : ℕ}
    (rowMask : Fin M → Finset (Fin M))
    (Q K : Matrix (Fin M) (Fin dk) ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦ maskedSoftmaxRow (rowMask i) (scaledDotProductScores Q K i) j

/-- Self-attention output $\mathrm{Attention}(\boldsymbol{Q}, \boldsymbol{K}, \boldsymbol{V})
= \boldsymbol{A}(\boldsymbol{Q}, \boldsymbol{K}) \boldsymbol{V}$ (Eq. (4)). -/
noncomputable def selfAttentionOutput {M dv : ℕ}
    (A : Matrix (Fin M) (Fin M) ℝ) (V : Matrix (Fin M) (Fin dv) ℝ) :
    Matrix (Fin M) (Fin dv) ℝ :=
  A * V

/-- Interpretable multi-head attention weight matrix
$\overline{\boldsymbol{A}} = \frac{1}{n_h} \sum_{h=1}^{n_h} \boldsymbol{A}_h$ obtained by
averaging `nh` masked self-attention weight matrices (Eq. (5)). -/
noncomputable def interpretableMultiHeadAttention {M dk nh : ℕ}
    (rowMask : Fin M → Finset (Fin M))
    (Q K : Fin nh → Matrix (Fin M) (Fin dk) ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  ((nh : ℝ)⁻¹) • ∑ h : Fin nh, maskedAttentionMatrix rowMask (Q h) (K h)

/-- Standard scalar causal mask $\{j \in \mathrm{Fin}\, M \mid j \le i\}$ preventing future
positions $j > i$ from influencing position $i$. -/
def causalScalarMask (M : ℕ) (i : Fin M) : Finset (Fin M) :=
  Finset.univ.filter fun j ↦ j ≤ i

lemma self_mem_causalScalarMask {M : ℕ} (i : Fin M) :
    i ∈ causalScalarMask M i := by
  simp [causalScalarMask]

/-- Spatio-temporal index bijection $\mathrm{Fin}\, n_t \times \mathrm{Fin}\, n_o \simeq
\mathrm{Fin}(n_t n_o)$ pairing time index $t_i$ and output index $k$. -/
def spatioTemporalIndexEquiv (nt no : ℕ) : Fin nt × Fin no ≃ Fin (nt * no) :=
  finProdFinEquiv

/-- Block-wise causal mask for SE-TFT: for a query at time $t_i$ and any output channel, all
keys $(t_j, l)$ with $t_j \le t_i$ are unmasked, while all future time blocks $t_i < t_j$
are masked out. -/
def causalBlockMask (nt no : ℕ) (i : Fin nt) : Finset (Fin nt × Fin no) :=
  Finset.univ.filter fun p ↦ p.1 ≤ i

lemma mem_causalBlockMask_iff {nt no : ℕ} (i j : Fin nt) (l : Fin no) :
    (j, l) ∈ causalBlockMask nt no i ↔ j ≤ i := by
  simp [causalBlockMask]

lemma self_mem_causalBlockMask {nt no : ℕ} (i : Fin nt) (k : Fin no) :
    (i, k) ∈ causalBlockMask nt no i := by
  simp [causalBlockMask]

/-- Linearized block-wise causal mask on $\mathrm{Fin}(n_t n_o)$. -/
def linearCausalBlockMask (nt no : ℕ) (r : Fin (nt * no)) : Finset (Fin (nt * no)) :=
  (causalBlockMask nt no ((spatioTemporalIndexEquiv nt no).symm r).1).map
    (spatioTemporalIndexEquiv nt no).toEmbedding

lemma mem_linearCausalBlockMask_iff {nt no : ℕ} (i j : Fin nt) (k l : Fin no) :
    spatioTemporalIndexEquiv nt no (j, l) ∈
      linearCausalBlockMask nt no (spatioTemporalIndexEquiv nt no (i, k)) ↔ j ≤ i := by
  simp [linearCausalBlockMask, causalBlockMask]

/-- Block-wise masked interpretable multi-head attention weight matrix
$\widetilde{\boldsymbol{A}} \in \mathbb{R}^{(n_t n_o) \times (n_t n_o)}$ of SE-TFT
(Section 3.2). -/
noncomputable def blockMaskedAttention {nt no dk nh : ℕ}
    (Q K : Fin nh → Matrix (Fin (nt * no)) (Fin dk) ℝ) :
    Matrix (Fin (nt * no)) (Fin (nt * no)) ℝ :=
  interpretableMultiHeadAttention (linearCausalBlockMask nt no) Q K

/-- Every entry of the block-wise masked attention matrix $\widetilde{\boldsymbol{A}}$ is
nonnegative. -/
theorem blockMaskedAttention_nonneg {nt no dk nh : ℕ}
    (Q K : Fin nh → Matrix (Fin (nt * no)) (Fin dk) ℝ)
    (r c : Fin (nt * no)) :
    0 ≤ blockMaskedAttention Q K r c := by
  unfold blockMaskedAttention interpretableMultiHeadAttention maskedAttentionMatrix
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg nh))
    (Finset.sum_nonneg fun h _ ↦ maskedSoftmaxRow_nonneg _ _ c)

/-- Future blocks $\widetilde{\boldsymbol{A}}_{i,j}$ with $t_i < t_j$ vanish identically across
all pairs of output channels $(k, l)$. -/
theorem blockMaskedAttention_block_eq_zero_of_lt {nt no dk nh : ℕ}
    (Q K : Fin nh → Matrix (Fin (nt * no)) (Fin dk) ℝ)
    {i j : Fin nt} (hij : i < j) (k l : Fin no) :
    blockMaskedAttention Q K
      (spatioTemporalIndexEquiv nt no (i, k))
      (spatioTemporalIndexEquiv nt no (j, l)) = 0 := by
  have hnotmem : spatioTemporalIndexEquiv nt no (j, l) ∉
      linearCausalBlockMask nt no (spatioTemporalIndexEquiv nt no (i, k)) := by
    rw [mem_linearCausalBlockMask_iff]
    exact not_le.mpr hij
  unfold blockMaskedAttention interpretableMultiHeadAttention maskedAttentionMatrix
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
  have hsum : ∑ h : Fin nh,
      maskedSoftmaxRow (linearCausalBlockMask nt no (spatioTemporalIndexEquiv nt no (i, k)))
        (scaledDotProductScores (Q h) (K h) (spatioTemporalIndexEquiv nt no (i, k)))
        (spatioTemporalIndexEquiv nt no (j, l)) = 0 :=
    Finset.sum_eq_zero fun h _ ↦ maskedSoftmaxRow_eq_zero_of_not_mem _ hnotmem
  rw [hsum, mul_zero]

/-- Present and past blocks $\widetilde{\boldsymbol{A}}_{i,j}$ with $t_j \le t_i$ are strictly
positive for every output pair $(k, l)$ (including intra-step superdiagonal interactions
$t_i = t_j, k < l$) whenever `0 < nh`. -/
theorem blockMaskedAttention_block_pos_of_le {nt no dk nh : ℕ}
    (hnh : 0 < nh)
    (Q K : Fin nh → Matrix (Fin (nt * no)) (Fin dk) ℝ)
    {i j : Fin nt} (hji : j ≤ i) (k l : Fin no) :
    0 < blockMaskedAttention Q K
      (spatioTemporalIndexEquiv nt no (i, k))
      (spatioTemporalIndexEquiv nt no (j, l)) := by
  have hmem : spatioTemporalIndexEquiv nt no (j, l) ∈
      linearCausalBlockMask nt no (spatioTemporalIndexEquiv nt no (i, k)) :=
    (mem_linearCausalBlockMask_iff i j k l).mpr hji
  unfold blockMaskedAttention interpretableMultiHeadAttention maskedAttentionMatrix
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
  have hinv : 0 < (nh : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hnh)
  have hnonempty : (Finset.univ : Finset (Fin nh)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hnh)
  have hsum : 0 < ∑ h : Fin nh,
      maskedSoftmaxRow (linearCausalBlockMask nt no (spatioTemporalIndexEquiv nt no (i, k)))
        (scaledDotProductScores (Q h) (K h) (spatioTemporalIndexEquiv nt no (i, k)))
        (spatioTemporalIndexEquiv nt no (j, l)) :=
    Finset.sum_pos (fun h _ ↦ maskedSoftmaxRow_pos _ hmem) hnonempty
  exact mul_pos hinv hsum

/-- Every row of $\widetilde{\boldsymbol{A}}$ sums to `1` when `0 < nh` (note that `0 < no`
follows automatically whenever `r : Fin (nt * no)` exists). -/
theorem sum_row_blockMaskedAttention {nt no dk nh : ℕ}
    (hnh : 0 < nh)
    (Q K : Fin nh → Matrix (Fin (nt * no)) (Fin dk) ℝ)
    (r : Fin (nt * no)) :
    ∑ c : Fin (nt * no), blockMaskedAttention Q K r c = 1 := by
  obtain ⟨⟨i, k⟩, rfl⟩ := (spatioTemporalIndexEquiv nt no).surjective r
  have hmask_ne :
      (linearCausalBlockMask nt no (spatioTemporalIndexEquiv nt no (i, k))).Nonempty :=
    ⟨spatioTemporalIndexEquiv nt no (i, k),
      (mem_linearCausalBlockMask_iff i i k k).mpr le_rfl⟩
  unfold blockMaskedAttention interpretableMultiHeadAttention maskedAttentionMatrix
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hheads : ∑ h : Fin nh, ∑ c : Fin (nt * no),
      maskedSoftmaxRow (linearCausalBlockMask nt no (spatioTemporalIndexEquiv nt no (i, k)))
        (scaledDotProductScores (Q h) (K h) (spatioTemporalIndexEquiv nt no (i, k))) c =
      (nh : ℝ) := by
    have h1 : ∀ h ∈ (Finset.univ : Finset (Fin nh)),
        ∑ c : Fin (nt * no),
          maskedSoftmaxRow (linearCausalBlockMask nt no (spatioTemporalIndexEquiv nt no (i, k)))
            (scaledDotProductScores (Q h) (K h) (spatioTemporalIndexEquiv nt no (i, k))) c = 1 :=
      fun h _ ↦ sum_maskedSoftmaxRow hmask_ne _
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  rw [hheads, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hnh.ne')]

/-- For a single output ($n_o = 1$), the linearized block-wise causal mask coincides with the
standard scalar causal mask on `Fin nt` (under `nt * 1 = nt`). -/
theorem linearCausalBlockMask_singleOutput_eq (nt : ℕ) (i : Fin nt) :
    linearCausalBlockMask nt 1 (spatioTemporalIndexEquiv nt 1 (i, 0)) =
      (causalScalarMask nt i).map (finCongr (Nat.mul_one nt)).symm.toEmbedding := by
  ext c
  obtain ⟨⟨j, l⟩, rfl⟩ := (spatioTemporalIndexEquiv nt 1).surjective c
  fin_cases l
  simp only [mem_linearCausalBlockMask_iff, Finset.mem_map, causalScalarMask, Finset.mem_filter,
    Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
  constructor
  · intro hji
    refine ⟨j, hji, ?_⟩
    ext
    simp [spatioTemporalIndexEquiv, finProdFinEquiv]
  · rintro ⟨j', hj'i, hj'⟩
    have hval : (j' : ℕ) = (j : ℕ) := by
      have := congrArg Fin.val hj'
      simpa [spatioTemporalIndexEquiv, finProdFinEquiv] using this
    have hj_eq : j = j' := Fin.ext hval.symm
    rwa [hj_eq]

/-! ### Section 3.3: Quantile, MAE, and MSE Loss Functions (Theorem 3.1) -/

/-- Positive-part rectifier $(z)_+ = \max(0, z)$ (Section 3.3). -/
def posPart (z : ℝ) : ℝ :=
  max 0 z

@[simp]
lemma posPart_of_nonneg {z : ℝ} (hz : 0 ≤ z) : posPart z = z :=
  max_eq_right hz

@[simp]
lemma posPart_of_nonpos {z : ℝ} (hz : z ≤ 0) : posPart z = 0 :=
  max_eq_left hz

lemma posPart_nonneg (z : ℝ) : 0 ≤ posPart z :=
  le_max_left 0 z

/-- Scalar pinball (quantile) loss
$\mathcal{Q}(y, \tilde{y}, q) = q (y - \tilde{y})_+ + (1 - q)(\tilde{y} - y)_+$ (Eq. (8)). -/
def quantilePinball (y yHat q : ℝ) : ℝ :=
  q * posPart (y - yHat) + (1 - q) * posPart (yHat - y)

/-- For any quantile level $q \in [0, 1]$, the pinball loss $\mathcal{Q}(y, \tilde{y}, q)$ is
nonnegative. -/
theorem quantilePinball_nonneg (y yHat : ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ quantilePinball y yHat q := by
  unfold quantilePinball
  have h1 : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  exact add_nonneg (mul_nonneg hq0 (posPart_nonneg _)) (mul_nonneg h1 (posPart_nonneg _))

/-- Piecewise expansion of $\mathcal{Q}(y, \tilde{y}, 0.5)$ for $\tilde{y} \le y$ and
$\tilde{y} > y$ (Eq. (9)). -/
theorem quantilePinball_half_cases (y yHat : ℝ) :
    quantilePinball y yHat (1 / 2) =
      if yHat ≤ y then (1 / 2) * (y - yHat) else -(1 / 2) * (y - yHat) := by
  unfold quantilePinball
  split_ifs with h
  · have h1 : 0 ≤ y - yHat := sub_nonneg.mpr h
    have h2 : yHat - y ≤ 0 := sub_nonpos.mpr h
    rw [posPart_of_nonneg h1, posPart_of_nonpos h2]
    ring
  · push Not at h
    have h1 : y - yHat ≤ 0 := sub_nonpos.mpr h.le
    have h2 : 0 ≤ yHat - y := sub_nonneg.mpr h.le
    rw [posPart_of_nonpos h1, posPart_of_nonneg h2]
    ring

/-- At $q = 0.5$, the pinball loss equals half the absolute error:
$\mathcal{Q}(y, \tilde{y}, 0.5) = 0.5 |y - \tilde{y}|$ (Section 3.3). -/
theorem quantilePinball_half_eq (y yHat : ℝ) :
    quantilePinball y yHat (1 / 2) = (1 / 2) * |y - yHat| := by
  rw [quantilePinball_half_cases]
  split_ifs with h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
  · push Not at h
    rw [abs_of_neg (sub_neg.mpr h)]
    ring

/-- Step-wise $\ell^1$ error $\|\boldsymbol{y} - \tilde{\boldsymbol{y}}\|_1$ evaluated on
Mathlib's canonical `WithLp 1 (Fin no → ℝ)` (`PiLp 1`) carrier. -/
noncomputable def stepL1Error {no : ℕ} (y yHat : Fin no → ℝ) : ℝ :=
  ‖WithLp.toLp 1 (y - yHat)‖

/-- Step-wise $\ell^2$ error $\|\boldsymbol{y} - \tilde{\boldsymbol{y}}\|_2$ evaluated on
Mathlib's canonical `EuclideanSpace ℝ (Fin no)` (`WithLp 2`) carrier. -/
noncomputable def stepL2Error {no : ℕ} (y yHat : Fin no → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 (y - yHat) : EuclideanSpace ℝ (Fin no))‖

lemma stepL1Error_eq_sum_abs {no : ℕ} (y yHat : Fin no → ℝ) :
    stepL1Error y yHat = ∑ j : Fin no, |y j - yHat j| := by
  unfold stepL1Error
  rw [PiLp.norm_eq_of_nat 1 (by norm_num)]
  simp [Real.norm_eq_abs]

lemma stepL2Error_sq_eq_sum_sq {no : ℕ} (y yHat : Fin no → ℝ) :
    stepL2Error y yHat ^ 2 = ∑ j : Fin no, (y j - yHat j) ^ 2 := by
  simp [stepL2Error, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

private lemma sum_sq_le_sq_sum_nonneg {ι : Type*} (s : Finset ι)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ih' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- Pointwise comparison $\|\boldsymbol{y} - \tilde{\boldsymbol{y}}\|_2 \le
\|\boldsymbol{y} - \tilde{\boldsymbol{y}}\|_1$. -/
theorem stepL2Error_le_stepL1Error {no : ℕ} (y yHat : Fin no → ℝ) :
    stepL2Error y yHat ≤ stepL1Error y yHat := by
  have hsq : stepL2Error y yHat ^ 2 ≤ stepL1Error y yHat ^ 2 := by
    rw [stepL2Error_sq_eq_sum_sq, stepL1Error_eq_sum_abs]
    have hterm : ∀ j : Fin no, (y j - yHat j) ^ 2 = |y j - yHat j| ^ 2 := fun j ↦ (sq_abs _).symm
    simp_rw [hterm]
    exact sum_sq_le_sq_sum_nonneg Finset.univ fun j _ ↦ abs_nonneg _
  have h2 : 0 ≤ stepL2Error y yHat := norm_nonneg _
  have h1 : 0 ≤ stepL1Error y yHat := norm_nonneg _
  nlinarith

/-- Dataset $L_1$-norm MAE loss
$\mathcal{L}_{MAE} = \sum_{s \in \Omega} \sum_{i \in I}
\frac{\|\boldsymbol{y}_s(t_i) - \tilde{\boldsymbol{y}}_s(t_i)\|_1}
{n_\Omega n_{p_{\mathrm{train}}} n_\tau}$ (`\label{eq:maeloss}`). -/
noncomputable def maeDatasetLoss {ι κ : Type*} {no : ℕ}
    (Ω : Finset ι) (forecastIdx : Finset κ)
    (yTrue yPred : ι → κ → Fin no → ℝ)
    (nOmega nPTrain nTau : ℕ) : ℝ :=
  ∑ s ∈ Ω, ∑ i ∈ forecastIdx,
    stepL1Error (yTrue s i) (yPred s i) / ((nOmega : ℝ) * nPTrain * nTau)

/-- Dataset quantile loss
$\mathcal{L}_{q} = \sum_{s \in \Omega} \sum_{i \in I} \sum_{j=1}^{n_o}
\frac{\mathcal{Q}(y_{s,j}(t_i), \tilde{y}_{s,j}(t_i), q)}
{n_\Omega n_{p_{\mathrm{train}}} n_\tau n_o}$ (`\label{eq:qloss}`). -/
noncomputable def quantileDatasetLoss {ι κ : Type*} {no : ℕ}
    (Ω : Finset ι) (forecastIdx : Finset κ)
    (yTrue yPred : ι → κ → Fin no → ℝ)
    (q : ℝ) (nOmega nPTrain nTau : ℕ) : ℝ :=
  ∑ s ∈ Ω, ∑ i ∈ forecastIdx, ∑ j : Fin no,
    quantilePinball (yTrue s i j) (yPred s i j) q /
      ((nOmega : ℝ) * nPTrain * nTau * no)

/-- Dataset $L_2$-norm MSE loss
$\mathcal{L}_{MSE} = \sum_{s \in \Omega} \sum_{i \in I}
\frac{\|\boldsymbol{y}_s(t_i) - \tilde{\boldsymbol{y}}_s(t_i)\|_2}
{n_\Omega n_{p_{\mathrm{train}}} n_\tau}$ (`\label{eq:mseloss}`, commented out in v2). -/
noncomputable def mseDatasetLoss {ι κ : Type*} {no : ℕ}
    (Ω : Finset ι) (forecastIdx : Finset κ)
    (yTrue yPred : ι → κ → Fin no → ℝ)
    (nOmega nPTrain nTau : ℕ) : ℝ :=
  ∑ s ∈ Ω, ∑ i ∈ forecastIdx,
    stepL2Error (yTrue s i) (yPred s i) / ((nOmega : ℝ) * nPTrain * nTau)

/-- **Theorem 3.1 (Multi-output general form)**: for any output dimension $n_o$, the quantile
loss at $q = 0.5$ (`\label{eq:qloss}`) is proportional to the $L_1$-norm MAE loss
(`\label{eq:maeloss}`): $\mathcal{L}_{q=0.5} = \frac{1}{2 n_o} \mathcal{L}_{MAE}$. -/
theorem quantileDatasetLoss_half_eq {ι κ : Type*} {no : ℕ}
    (Ω : Finset ι) (forecastIdx : Finset κ)
    (yTrue yPred : ι → κ → Fin no → ℝ)
    (nOmega nPTrain nTau : ℕ) :
    quantileDatasetLoss Ω forecastIdx yTrue yPred (1 / 2) nOmega nPTrain nTau =
      (1 / (2 * (no : ℝ))) *
        maeDatasetLoss Ω forecastIdx yTrue yPred nOmega nPTrain nTau := by
  unfold quantileDatasetLoss maeDatasetLoss
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [quantilePinball_half_eq, ← Finset.sum_div, ← Finset.mul_sum,
    ← stepL1Error_eq_sum_abs]
  ring

/-- **Theorem 3.1 (Single-output TFT form, Eq. (10))**: when $n_o = 1$, the quantile loss at
$q = 0.5$ satisfies $\mathcal{L}_{q=0.5} = 0.5\,\mathcal{L}_{MAE}$. -/
theorem quantileDatasetLoss_half_eq_single_output {ι κ : Type*}
    (Ω : Finset ι) (forecastIdx : Finset κ)
    (yTrue yPred : ι → κ → Fin 1 → ℝ)
    (nOmega nPTrain nTau : ℕ) :
    quantileDatasetLoss Ω forecastIdx yTrue yPred (1 / 2) nOmega nPTrain nTau =
      (1 / 2) * maeDatasetLoss Ω forecastIdx yTrue yPred nOmega nPTrain nTau := by
  rw [quantileDatasetLoss_half_eq]
  norm_num

/-- Comparison bound $\mathcal{L}_{MSE} \le \mathcal{L}_{MAE}$ between the $L_2$-norm loss
(`\label{eq:mseloss}`) and the $L_1$-norm loss (`\label{eq:maeloss}`). -/
theorem mseDatasetLoss_le_maeDatasetLoss {ι κ : Type*} {no : ℕ}
    (Ω : Finset ι) (forecastIdx : Finset κ)
    (yTrue yPred : ι → κ → Fin no → ℝ)
    (nOmega nPTrain nTau : ℕ) :
    mseDatasetLoss Ω forecastIdx yTrue yPred nOmega nPTrain nTau ≤
      maeDatasetLoss Ω forecastIdx yTrue yPred nOmega nPTrain nTau := by
  unfold mseDatasetLoss maeDatasetLoss
  have hden : 0 ≤ (nOmega : ℝ) * nPTrain * nTau := by positivity
  refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
  exact div_le_div_of_nonneg_right (stepL2Error_le_stepL1Error (yTrue s i) (yPred s i)) hden

end Papers.arxiv_2505_00473
