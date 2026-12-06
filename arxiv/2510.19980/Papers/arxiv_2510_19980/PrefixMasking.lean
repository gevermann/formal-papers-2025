module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renzhao Liang, Sizhe Xu, Chenggang Xie,
   Jingru Chen, Feiyang Ren, Shu Yang, and Takahiro Yabe, "Abstain Mask Retain Core: Time Series
   Prediction by Adaptive Masking Loss with Representation Consistency", arXiv:2510.19980 (v1),
   https://arxiv.org/abs/2510.19980. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.Frobenius
import Mathlib.Algebra.Order.Chebyshev

/-!
# Prefix Masking and Input Truncation Optimization (`arXiv:2510.19980v1`)

Formalization of Section 3 and Section 3.1 (together with the experimental benchmark parameters and
evaluation metrics from Section 4) of Renzhao Liang, Sizhe Xu, Chenggang Xie, Jingru Chen,
Feiyang Ren, Shu Yang, and Takahiro Yabe, *"Abstain Mask Retain Core: Time Series Prediction by
Adaptive Masking Loss with Representation Consistency"* (`arXiv:2510.19980v1`).

## Main declarations

* `Optimization.historyWindow`, `Optimization.futureWindow`: causal historical window
  $\mathbf{X}_{t-L:t} \in \mathbb{R}^{L \times D}$ and future target window
  $\mathbf{X}_{t+1:t+H} \in \mathbb{R}^{H \times D}$ extracted from a multivariate time series
  $\mathbf{X} \in \mathbb{R}^{T \times D}$.
* `Optimization.historyWindow_time_lt_futureWindow_time`,
  `Optimization.frobenius_norm_sq_historyWindow_add_futureWindow_eq`,
  `Optimization.frobenius_norm_sq_historyWindow_add_futureWindow_le`: strict causal separation
  between historical and future timestep indices and Frobenius norm conservation identities.
* `Optimization.defaultInputLength`, `Optimization.defaultMaskSampleCount`,
  `Optimization.defaultPredictionHorizons`: benchmark configuration constants ($L = 48$, $m = 12$,
  $H \in \{48, 72, 96, 120, 144, 168, 192\}$).
* `Optimization.prefixMask`, `Optimization.prefixMaskLinearMap`,
  `Optimization.prefixMaskContinuousLinearMap`: the prefix masking operator $\mathcal{M}_k$
  zeroing the first $k$ timesteps of an $L \times D$ matrix while preserving dimensions, together
  with its linear and continuous linear operator structures.
* `Optimization.maskedRowFinset`, `Optimization.retainedRowFinset`,
  `Optimization.card_maskedRowFinset`, `Optimization.card_retainedRowFinset`,
  `Optimization.card_retainedRowFinset_48_5`: masked and retained timestep index sets, their
  cardinalities $\min(k, L)$ and $L - \min(k, L)$, and the explicit benchmark instance
  $L = 48, k = 5 \implies L' = 43$.
* `Optimization.inner_prefixMask_left`, `Optimization.inner_prefixMask_sub_self`,
  `Optimization.frobenius_norm_sq_eq_prefixMask_add`, `Optimization.frobenius_norm_prefixMask_le`,
  `Optimization.frobenius_norm_prefixMask_anti`, `Optimization.continuous_prefixMask`,
  `Optimization.measurable_prefixMask`: Hilbert-space self-adjoint orthogonal projection properties
  in the Frobenius inner product, norm contraction, antitonicity in $k$, continuity, and
  measurability.
* `Optimization.sqFrobError`, `Optimization.sampleMSE`, `Optimization.sampleMAE`,
  `Optimization.sq_sampleMAE_le_sampleMSE`: squared Frobenius error, Mean Squared Error (MSE),
  Mean Absolute Error (MAE), and the Cauchy–Schwarz inequality $\mathrm{MAE}^2 \le \mathrm{MSE}$.
* `Optimization.expectedMaskedSqError`, `Optimization.expectedMaskedSqErrorENNReal`,
  `Optimization.empiricalMaskedSqError`, `Optimization.exists_isMinOn_maskCandidates`,
  `Optimization.exists_optimalMaskLen_expectedENNReal`,
  `Optimization.exists_optimalMaskLen_expected`, `Optimization.exists_optimalMaskLen_empirical`,
  `Optimization.minMaskedError`: population and empirical masked prediction objectives and
  existence of an optimal mask length $k^* \in \{1, \dots, L\}$ for $1 \le L$.
* `Optimization.reducedSampleCount`, `Optimization.maskReductionRatio`,
  `Optimization.fifty_lt_maskReductionRatio_iff`, `Optimization.amrc_ratio_reduction_iff`,
  `Optimization.exists_prefixMask_error_reduction_witness`: error-reduction percentage metric
  `Ratio`, majority-improvement and AMRC ratio-reduction equivalences, and an explicit
  benchmark witness where $k^* = 2$ reduces strictly positive unmasked error to zero MSE with
  `Ratio = 100`.

## Source correspondence

`neurips_2025.tex` (`arXiv:2510.19980v1`):

* Section 3 (lines 190–191): `Optimization.historyWindow`,
  `Optimization.futureWindow`, `Optimization.historyWindow_time_lt_futureWindow_time`,
  `Optimization.frobenius_norm_sq_historyWindow_add_futureWindow_le`.
* Section 3.1, Equation (1) (lines 204–211) & line 213:
  `Optimization.prefixMask`, `Optimization.prefixMaskLinearMap`,
  `Optimization.prefixMaskContinuousLinearMap`, `Optimization.maskedRowFinset`,
  `Optimization.retainedRowFinset`, `Optimization.card_retainedRowFinset_48_5`, and Frobenius
  projection lemmas.
* Section 3.1, Equation (2) (lines 213–216):
  `Optimization.expectedMaskedSqError`, `Optimization.expectedMaskedSqErrorENNReal`,
  `Optimization.empiricalMaskedSqError`, `Optimization.exists_isMinOn_maskCandidates`,
  `Optimization.exists_optimalMaskLen_expectedENNReal`,
  `Optimization.exists_optimalMaskLen_expected`, `Optimization.exists_optimalMaskLen_empirical`,
  `Optimization.minMaskedError`, `Optimization.minMaskedError_lt_unmasked_iff`.
* Section 3.1 Table 1 (lines 220, 298), Section 4.1 (lines 484, 497),
  and Section 4.3 Table 4 (lines 699, 728):
  `Optimization.defaultInputLength`, `Optimization.defaultMaskSampleCount`,
  `Optimization.defaultPredictionHorizons`, `Optimization.sampleMSE`, `Optimization.sampleMAE`,
  `Optimization.reducedSampleCount`, `Optimization.maskReductionRatio`,
  `Optimization.fifty_lt_maskReductionRatio_iff`, `Optimization.amrc_ratio_reduction_iff`,
  `Optimization.exists_prefixMask_error_reduction_witness`.
-/

public section

namespace Papers.arxiv_2510_19980.Optimization

open scoped ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace

private lemma frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [sq]

/-! ### Multivariate Time Series Windows and Benchmark Constants -/

/-- Historical observation window of length `L` ending immediately before timestep `t`,
extracting rows `t - L, ..., t - 1` from a `T × D` multivariate time series matrix. -/
def historyWindow {T L D : ℕ} (t : ℕ) (ht : L ≤ t) (htT : t ≤ T)
    (X : Matrix (Fin T) (Fin D) ℝ) : Matrix (Fin L) (Fin D) ℝ :=
  Matrix.of fun (i : Fin L) (j : Fin D) ↦ X ⟨t - L + i.1, by omega⟩ j

theorem historyWindow_def {T L D : ℕ} (t : ℕ) (ht : L ≤ t) (htT : t ≤ T)
    (X : Matrix (Fin T) (Fin D) ℝ) :
    historyWindow t ht htT X =
      Matrix.of fun (i : Fin L) (j : Fin D) ↦ X ⟨t - L + i.1, by omega⟩ j := by
  unfold historyWindow
  rfl

@[simp, grind =]
theorem historyWindow_apply {T L D : ℕ} (t : ℕ) (ht : L ≤ t) (htT : t ≤ T)
    (X : Matrix (Fin T) (Fin D) ℝ) (i : Fin L) (j : Fin D) :
    historyWindow t ht htT X i j = X ⟨t - L + i.1, by omega⟩ j := by
  unfold historyWindow
  rfl

/-- Future target horizon window of length `H` starting at timestep `t`, extracting rows
`t, ..., t + H - 1` from a `T × D` multivariate time series matrix. -/
def futureWindow {T H D : ℕ} (t : ℕ) (htH : t + H ≤ T)
    (X : Matrix (Fin T) (Fin D) ℝ) : Matrix (Fin H) (Fin D) ℝ :=
  Matrix.of fun (i : Fin H) (j : Fin D) ↦ X ⟨t + i.1, by omega⟩ j

theorem futureWindow_def {T H D : ℕ} (t : ℕ) (htH : t + H ≤ T)
    (X : Matrix (Fin T) (Fin D) ℝ) :
    futureWindow t htH X = Matrix.of fun (i : Fin H) (j : Fin D) ↦ X ⟨t + i.1, by omega⟩ j := by
  unfold futureWindow
  rfl

@[simp, grind =]
theorem futureWindow_apply {T H D : ℕ} (t : ℕ) (htH : t + H ≤ T)
    (X : Matrix (Fin T) (Fin D) ℝ) (i : Fin H) (j : Fin D) :
    futureWindow t htH X i j = X ⟨t + i.1, by omega⟩ j := by
  unfold futureWindow
  rfl

/-- Every timestep index in the historical window `t - L + i` strictly precedes every timestep
index in the future horizon window `t + j`. -/
theorem historyWindow_time_lt_futureWindow_time {L H : ℕ} (t : ℕ) (ht : L ≤ t)
    (i : Fin L) (j : Fin H) :
    t - L + i.1 < t + j.1 := by
  omega

/-- The sum of squared Frobenius norms of the historical window and the future horizon window is
bounded above by the squared Frobenius norm of the full multivariate time series. -/
theorem frobenius_norm_sq_historyWindow_add_futureWindow_le {T L H D : ℕ}
    (t : ℕ) (ht : L ≤ t) (htT : t ≤ T) (htH : t + H ≤ T)
    (X : Matrix (Fin T) (Fin D) ℝ) :
    ‖historyWindow t ht htT X‖ ^ 2 + ‖futureWindow t htH X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  let histIdx : Fin L ↪ Fin T :=
    ⟨fun i ↦ ⟨t - L + i.1, by omega⟩, fun a b hab ↦ Fin.ext (by
      have hval : t - L + a.1 = t - L + b.1 := Fin.ext_iff.mp hab
      omega)⟩
  let futIdx : Fin H ↪ Fin T :=
    ⟨fun j ↦ ⟨t + j.1, by omega⟩, fun a b hab ↦ Fin.ext (by
      have hval : t + a.1 = t + b.1 := Fin.ext_iff.mp hab
      omega)⟩
  have hdisj : Disjoint (Finset.univ.map histIdx) (Finset.univ.map futIdx) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨j, _, hEq⟩
    have hlt := historyWindow_time_lt_futureWindow_time t ht i j
    have hval : t + j.1 = t - L + i.1 := Fin.ext_iff.mp hEq
    omega
  have hhist :
      (∑ i : Fin L, ∑ c : Fin D, historyWindow t ht htT X i c ^ 2) =
        ∑ k ∈ Finset.univ.map histIdx, ∑ c : Fin D, X k c ^ 2 := by
    rw [Finset.sum_map]
    rfl
  have hfut :
      (∑ j : Fin H, ∑ c : Fin D, futureWindow t htH X j c ^ 2) =
        ∑ k ∈ Finset.univ.map futIdx, ∑ c : Fin D, X k c ^ 2 := by
    rw [Finset.sum_map]
    rfl
  rw [hhist, hfut, ← Finset.sum_union hdisj]
  exact Finset.sum_le_univ_sum_of_nonneg fun k ↦
    Finset.sum_nonneg fun c _ ↦ sq_nonneg (X k c)

/-- Exact Frobenius norm conservation when the historical window of length `L` and future horizon
window of length `H` partition a time series of length `L + H` at split index `L`. -/
theorem frobenius_norm_sq_historyWindow_add_futureWindow_eq {L H D : ℕ}
    (X : Matrix (Fin (L + H)) (Fin D) ℝ) :
    ‖historyWindow L le_rfl (Nat.le_add_right L H) X‖ ^ 2 +
      ‖futureWindow L le_rfl X‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq,
    Fin.sum_univ_add]
  simp only [historyWindow_apply, futureWindow_apply, Nat.sub_self, zero_add]
  rfl

/-- Default historical input window length `L = 48` used in the benchmark configuration. -/
@[expose] def defaultInputLength : ℕ := 48

/-- Default stochastic mask sample cardinality `m = 12` used in Adaptive Masking Loss. -/
@[expose] def defaultMaskSampleCount : ℕ := 12

/-- Standard multivariate forecasting horizons evaluated in the benchmark experiments. -/
def defaultPredictionHorizons : List ℕ := [48, 72, 96, 120, 144, 168, 192]

/-! ### Prefix Masking Operator -/

/-- Prefix masking operator zeroing out the first `k` timesteps (0-indexed rows `i < k`) of an
`L × D` historical input matrix while retaining the remaining rows unchanged. -/
def prefixMask {L D : ℕ} (k : ℕ) (X : Matrix (Fin L) (Fin D) ℝ) :
    Matrix (Fin L) (Fin D) ℝ :=
  Matrix.of fun (i : Fin L) (j : Fin D) ↦ if (i : ℕ) < k then 0 else X i j

theorem prefixMask_def {L D : ℕ} (k : ℕ) (X : Matrix (Fin L) (Fin D) ℝ) :
    prefixMask k X = Matrix.of fun (i : Fin L) (j : Fin D) ↦ if (i : ℕ) < k then 0 else X i j := by
  unfold prefixMask
  rfl

@[simp, grind =]
theorem prefixMask_apply {L D : ℕ} (k : ℕ) (X : Matrix (Fin L) (Fin D) ℝ)
    (i : Fin L) (j : Fin D) :
    prefixMask k X i j = if (i : ℕ) < k then 0 else X i j := by
  unfold prefixMask
  rfl

theorem prefixMask_apply_of_lt {L D : ℕ} {k : ℕ} (X : Matrix (Fin L) (Fin D) ℝ)
    {i : Fin L} (hi : (i : ℕ) < k) (j : Fin D) :
    prefixMask k X i j = 0 := by
  simp [hi]

theorem prefixMask_apply_of_le {L D : ℕ} {k : ℕ} (X : Matrix (Fin L) (Fin D) ℝ)
    {i : Fin L} (hi : k ≤ (i : ℕ)) (j : Fin D) :
    prefixMask k X i j = X i j := by
  simp [Nat.not_lt.mpr hi]

@[simp, grind =]
theorem prefixMask_zero_steps {L D : ℕ} (X : Matrix (Fin L) (Fin D) ℝ) :
    prefixMask 0 X = X := by
  ext i j
  simp

/-- Masking `k ≥ L` steps annihilates the entire `L × D` input matrix. -/
theorem prefixMask_eq_zero_of_le {L D : ℕ} {k : ℕ} (hk : L ≤ k)
    (X : Matrix (Fin L) (Fin D) ℝ) :
    prefixMask k X = 0 := by
  ext i j
  have hi : (i : ℕ) < k := Nat.lt_of_lt_of_le i.isLt hk
  simp [hi]

@[simp, grind =]
theorem prefixMask_zero {L D : ℕ} (k : ℕ) :
    prefixMask k (0 : Matrix (Fin L) (Fin D) ℝ) = 0 := by
  ext i j
  simp

theorem prefixMask_add {L D : ℕ} (k : ℕ) (X Y : Matrix (Fin L) (Fin D) ℝ) :
    prefixMask k (X + Y) = prefixMask k X + prefixMask k Y := by
  ext i j
  by_cases hi : (i : ℕ) < k <;> simp [hi]

theorem prefixMask_neg {L D : ℕ} (k : ℕ) (X : Matrix (Fin L) (Fin D) ℝ) :
    prefixMask k (-X) = -prefixMask k X := by
  ext i j
  by_cases hi : (i : ℕ) < k <;> simp [hi]

theorem prefixMask_sub {L D : ℕ} (k : ℕ) (X Y : Matrix (Fin L) (Fin D) ℝ) :
    prefixMask k (X - Y) = prefixMask k X - prefixMask k Y := by
  ext i j
  by_cases hi : (i : ℕ) < k <;> simp [hi]

theorem prefixMask_smul {L D : ℕ} (k : ℕ) (c : ℝ) (X : Matrix (Fin L) (Fin D) ℝ) :
    prefixMask k (c • X) = c • prefixMask k X := by
  ext i j
  by_cases hi : (i : ℕ) < k <;> simp [hi]

@[simp, grind =]
theorem prefixMask_comp_prefixMask {L D : ℕ} (k m : ℕ)
    (X : Matrix (Fin L) (Fin D) ℝ) :
    prefixMask k (prefixMask m X) = prefixMask (max k m) X := by
  ext i j
  simp only [prefixMask_apply]
  split_ifs <;> first | rfl | omega

@[grind =]
theorem prefixMask_idem {L D : ℕ} (k : ℕ) (X : Matrix (Fin L) (Fin D) ℝ) :
    prefixMask k (prefixMask k X) = prefixMask k X := by
  simp

/-- Bundled `ℝ`-linear map realizing the prefix masking operator on `Matrix (Fin L) (Fin D) ℝ`. -/
def prefixMaskLinearMap (L D k : ℕ) :
    Matrix (Fin L) (Fin D) ℝ →ₗ[ℝ] Matrix (Fin L) (Fin D) ℝ where
  toFun := prefixMask k
  map_add' := prefixMask_add k
  map_smul' := prefixMask_smul k

theorem prefixMaskLinearMap_def (L D k : ℕ) :
    prefixMaskLinearMap L D k =
      { toFun := prefixMask k
        map_add' := prefixMask_add k
        map_smul' := prefixMask_smul k } := by
  unfold prefixMaskLinearMap
  rfl

@[simp, grind =]
theorem prefixMaskLinearMap_apply (L D k : ℕ) (X : Matrix (Fin L) (Fin D) ℝ) :
    prefixMaskLinearMap L D k X = prefixMask k X := by
  unfold prefixMaskLinearMap
  rfl

/-! ### Masked and Retained Timestep Index Sets -/

/-- Finset of masked row indices `i : Fin L` satisfying `(i : ℕ) < k`. -/
def maskedRowFinset (L k : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun i : Fin L ↦ (i : ℕ) < k

theorem maskedRowFinset_def (L k : ℕ) :
    maskedRowFinset L k = Finset.univ.filter fun i : Fin L ↦ (i : ℕ) < k := by
  unfold maskedRowFinset
  rfl

@[simp, grind =]
theorem mem_maskedRowFinset (L k : ℕ) (i : Fin L) :
    i ∈ maskedRowFinset L k ↔ (i : ℕ) < k := by
  simp [maskedRowFinset]

/-- Finset of retained (unmasked) row indices `i : Fin L` satisfying `k ≤ (i : ℕ)`. -/
def retainedRowFinset (L k : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun i : Fin L ↦ k ≤ (i : ℕ)

theorem retainedRowFinset_def (L k : ℕ) :
    retainedRowFinset L k = Finset.univ.filter fun i : Fin L ↦ k ≤ (i : ℕ) := by
  unfold retainedRowFinset
  rfl

@[simp, grind =]
theorem mem_retainedRowFinset (L k : ℕ) (i : Fin L) :
    i ∈ retainedRowFinset L k ↔ k ≤ (i : ℕ) := by
  simp [retainedRowFinset]

/-- The number of masked rows in `Fin L` under prefix length `k` is `min k L`. -/
theorem card_maskedRowFinset (L k : ℕ) :
    (maskedRowFinset L k).card = min k L := by
  have hmap : (maskedRowFinset L k).map Fin.valEmbedding = Finset.range (min k L) := by
    ext n
    simp only [Finset.mem_map, mem_maskedRowFinset, Fin.valEmbedding_apply, Finset.mem_range,
      Nat.lt_min]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, i.isLt⟩
    · rintro ⟨hk, hL⟩
      exact ⟨⟨n, hL⟩, hk, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, hmap, Finset.card_range]

/-- The number of retained rows in `Fin L` under prefix length `k` is `L - min k L`. -/
theorem card_retainedRowFinset (L k : ℕ) :
    (retainedRowFinset L k).card = L - min k L := by
  have hdisj : Disjoint (maskedRowFinset L k) (retainedRowFinset L k) := by
    rw [Finset.disjoint_left]
    intro i him hir
    rw [mem_maskedRowFinset] at him
    rw [mem_retainedRowFinset] at hir
    omega
  have hunion : maskedRowFinset L k ∪ retainedRowFinset L k = Finset.univ := by
    ext i
    simp only [Finset.mem_union, mem_maskedRowFinset, mem_retainedRowFinset, Finset.mem_univ,
      iff_true]
    omega
  have hsum : (maskedRowFinset L k).card + (retainedRowFinset L k).card = L := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  rw [card_maskedRowFinset] at hsum
  omega

/-- The masked and retained row counts partition the total input length `L`. -/
theorem card_maskedRowFinset_add_card_retainedRowFinset (L k : ℕ) :
    (maskedRowFinset L k).card + (retainedRowFinset L k).card = L := by
  rw [card_maskedRowFinset, card_retainedRowFinset]
  omega

/-- For input length `L = 48` and mask length `k = 5`, `43` timesteps remain unmasked. -/
theorem card_retainedRowFinset_48_5 :
    (retainedRowFinset 48 5).card = 43 := by
  rw [card_retainedRowFinset]
  norm_num

/-- The squared Frobenius norm of `prefixMask k X` equals the sum of squared entries over the
retained rows `retainedRowFinset L k`. -/
theorem frobenius_norm_sq_prefixMask_eq_sum_retained {L D : ℕ} (k : ℕ)
    (X : Matrix (Fin L) (Fin D) ℝ) :
    ‖prefixMask k X‖ ^ 2 = ∑ i ∈ retainedRowFinset L k, ∑ j : Fin D, X i j ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, retainedRowFinset_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : (i : ℕ) < k
  · have hnot : ¬ k ≤ (i : ℕ) := Nat.not_le.mpr hi
    simp [hi, hnot]
  · have hle : k ≤ (i : ℕ) := Nat.le_of_not_lt hi
    simp [hi, hle]

/-! ### Hilbert-Space Projection Geometry in the Frobenius Inner Product -/

/-- Prefix masking is self-adjoint with respect to the real Frobenius inner product. -/
theorem inner_prefixMask_left {L D : ℕ} (k : ℕ)
    (X Y : Matrix (Fin L) (Fin D) ℝ) :
    ⟪prefixMask k X, Y⟫_ℝ = ⟪X, prefixMask k Y⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, prefixMask_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hi : (i : ℕ) < k <;> simp [hi]

/-- The masked matrix `prefixMask k X` is orthogonal to the discarded prefix residual
`X - prefixMask k X` in the real Frobenius inner product. -/
theorem inner_prefixMask_sub_self {L D : ℕ} (k : ℕ)
    (X : Matrix (Fin L) (Fin D) ℝ) :
    ⟪prefixMask k X, X - prefixMask k X⟫_ℝ = 0 := by
  rw [inner_sub_right, ← inner_prefixMask_left k (prefixMask k X) X, prefixMask_idem, sub_self]

/-- Pythagorean decomposition of the squared Frobenius norm into retained and masked components. -/
theorem frobenius_norm_sq_eq_prefixMask_add {L D : ℕ} (k : ℕ)
    (X : Matrix (Fin L) (Fin D) ℝ) :
    ‖X‖ ^ 2 = ‖prefixMask k X‖ ^ 2 + ‖X - prefixMask k X‖ ^ 2 := by
  have hsplit : prefixMask k X + (X - prefixMask k X) = X := add_sub_cancel _ _
  calc
    ‖X‖ ^ 2 = ‖prefixMask k X + (X - prefixMask k X)‖ ^ 2 := by rw [hsplit]
    _ = ‖prefixMask k X‖ ^ 2 + 2 * ⟪prefixMask k X, X - prefixMask k X⟫_ℝ +
          ‖X - prefixMask k X‖ ^ 2 := norm_add_sq_real _ _
    _ = ‖prefixMask k X‖ ^ 2 + ‖X - prefixMask k X‖ ^ 2 := by
          rw [inner_prefixMask_sub_self, mul_zero, add_zero]

/-- Prefix masking is non-expansive in the Frobenius norm. -/
theorem frobenius_norm_prefixMask_le {L D : ℕ} (k : ℕ)
    (X : Matrix (Fin L) (Fin D) ℝ) :
    ‖prefixMask k X‖ ≤ ‖X‖ := by
  have hsq : ‖prefixMask k X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_prefixMask_add k X]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact abs_le_of_sq_le_sq' hsq (norm_nonneg X) |>.2

/-- Increasing the prefix mask length monotonically decreases the Frobenius norm. -/
theorem frobenius_norm_prefixMask_anti {L D : ℕ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (X : Matrix (Fin L) (Fin D) ℝ) :
    ‖prefixMask k₂ X‖ ≤ ‖prefixMask k₁ X‖ := by
  have hcomp : prefixMask k₂ X = prefixMask k₂ (prefixMask k₁ X) := by
    rw [prefixMask_comp_prefixMask, Nat.max_eq_left hk]
  rw [hcomp]
  exact frobenius_norm_prefixMask_le k₂ (prefixMask k₁ X)

/-- Bundled continuous `ℝ`-linear map realizing the prefix masking operator on
`Matrix (Fin L) (Fin D) ℝ` equipped with the Frobenius norm. -/
noncomputable def prefixMaskContinuousLinearMap (L D k : ℕ) :
    Matrix (Fin L) (Fin D) ℝ →L[ℝ] Matrix (Fin L) (Fin D) ℝ :=
  LinearMap.mkContinuous (prefixMaskLinearMap L D k) 1 fun X ↦ by
    simpa only [prefixMaskLinearMap_apply, one_mul] using frobenius_norm_prefixMask_le k X

theorem prefixMaskContinuousLinearMap_def (L D k : ℕ) :
    prefixMaskContinuousLinearMap L D k =
      LinearMap.mkContinuous (prefixMaskLinearMap L D k) 1 (fun X ↦ by
        simpa only [prefixMaskLinearMap_apply, one_mul] using
          frobenius_norm_prefixMask_le k X) := by
  unfold prefixMaskContinuousLinearMap
  rfl

@[simp, grind =]
theorem prefixMaskContinuousLinearMap_apply (L D k : ℕ)
    (X : Matrix (Fin L) (Fin D) ℝ) :
    prefixMaskContinuousLinearMap L D k X = prefixMask k X := by
  unfold prefixMaskContinuousLinearMap
  rfl

/-- Prefix masking is continuous with respect to the Frobenius norm topology. -/
theorem continuous_prefixMask {L D : ℕ} (k : ℕ) :
    Continuous (prefixMask k : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin L) (Fin D) ℝ) :=
  (prefixMaskContinuousLinearMap L D k).continuous

/-- Prefix masking is Borel-measurable on `Matrix (Fin L) (Fin D) ℝ`. -/
theorem measurable_prefixMask {L D : ℕ} (k : ℕ) :
    Measurable (prefixMask k : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin L) (Fin D) ℝ) :=
  (continuous_prefixMask k).measurable

/-! ### Forecasting Error Metrics (MSE and MAE) -/

/-- Squared Frobenius prediction error `‖Yhat - Y‖ ^ 2` between forecast `Yhat` and target `Y`. -/
noncomputable def sqFrobError {H D : ℕ} (Yhat Y : Matrix (Fin H) (Fin D) ℝ) : ℝ :=
  ‖Yhat - Y‖ ^ 2

theorem sqFrobError_def {H D : ℕ} (Yhat Y : Matrix (Fin H) (Fin D) ℝ) :
    sqFrobError Yhat Y = ‖Yhat - Y‖ ^ 2 := by
  unfold sqFrobError
  rfl

/-- Mean Squared Error (MSE) between an `H × D` forecast matrix `Yhat` and ground truth `Y`. -/
noncomputable def sampleMSE {H D : ℕ} (Yhat Y : Matrix (Fin H) (Fin D) ℝ) : ℝ :=
  (1 / ((H * D : ℕ) : ℝ)) * ‖Yhat - Y‖ ^ 2

theorem sampleMSE_def {H D : ℕ} (Yhat Y : Matrix (Fin H) (Fin D) ℝ) :
    sampleMSE Yhat Y = (1 / ((H * D : ℕ) : ℝ)) * ‖Yhat - Y‖ ^ 2 := by
  unfold sampleMSE
  rfl

/-- Mean Absolute Error (MAE) between an `H × D` forecast matrix `Yhat` and ground truth `Y`. -/
noncomputable def sampleMAE {H D : ℕ} (Yhat Y : Matrix (Fin H) (Fin D) ℝ) : ℝ :=
  (1 / ((H * D : ℕ) : ℝ)) * ∑ i : Fin H, ∑ j : Fin D, |Yhat i j - Y i j|

theorem sampleMAE_def {H D : ℕ} (Yhat Y : Matrix (Fin H) (Fin D) ℝ) :
    sampleMAE Yhat Y =
      (1 / ((H * D : ℕ) : ℝ)) * ∑ i : Fin H, ∑ j : Fin D, |Yhat i j - Y i j| := by
  unfold sampleMAE
  rfl

theorem sqFrobError_nonneg {H D : ℕ} (Yhat Y : Matrix (Fin H) (Fin D) ℝ) :
    0 ≤ sqFrobError Yhat Y :=
  sq_nonneg _

theorem sampleMSE_nonneg {H D : ℕ} (Yhat Y : Matrix (Fin H) (Fin D) ℝ) :
    0 ≤ sampleMSE Yhat Y := by
  rw [sampleMSE_def]
  positivity

theorem sampleMAE_nonneg {H D : ℕ} (Yhat Y : Matrix (Fin H) (Fin D) ℝ) :
    0 ≤ sampleMAE Yhat Y := by
  rw [sampleMAE_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

@[simp, grind =]
theorem sqFrobError_self {H D : ℕ} (Y : Matrix (Fin H) (Fin D) ℝ) :
    sqFrobError Y Y = 0 := by
  simp [sqFrobError]

@[simp, grind =]
theorem sampleMSE_self {H D : ℕ} (Y : Matrix (Fin H) (Fin D) ℝ) :
    sampleMSE Y Y = 0 := by
  simp [sampleMSE]

@[simp, grind =]
theorem sampleMAE_self {H D : ℕ} (Y : Matrix (Fin H) (Fin D) ℝ) :
    sampleMAE Y Y = 0 := by
  simp [sampleMAE]

theorem sqFrobError_comm {H D : ℕ} (Yhat Y : Matrix (Fin H) (Fin D) ℝ) :
    sqFrobError Yhat Y = sqFrobError Y Yhat := by
  rw [sqFrobError_def, sqFrobError_def, norm_sub_rev]

theorem sampleMSE_comm {H D : ℕ} (Yhat Y : Matrix (Fin H) (Fin D) ℝ) :
    sampleMSE Yhat Y = sampleMSE Y Yhat := by
  rw [sampleMSE_def, sampleMSE_def, norm_sub_rev]

theorem sampleMAE_comm {H D : ℕ} (Yhat Y : Matrix (Fin H) (Fin D) ℝ) :
    sampleMAE Yhat Y = sampleMAE Y Yhat := by
  rw [sampleMAE_def, sampleMAE_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ abs_sub_comm _ _

theorem sqFrobError_eq_zero_iff {H D : ℕ} (Yhat Y : Matrix (Fin H) (Fin D) ℝ) :
    sqFrobError Yhat Y = 0 ↔ Yhat = Y := by
  rw [sqFrobError_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

theorem sampleMSE_eq_zero_iff {H D : ℕ} (hH : 0 < H) (hD : 0 < D)
    (Yhat Y : Matrix (Fin H) (Fin D) ℝ) :
    sampleMSE Yhat Y = 0 ↔ Yhat = Y := by
  have hHD : (0 : ℝ) < ((H * D : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hH hD)
  have hinv : (1 / ((H * D : ℕ) : ℝ)) ≠ 0 := one_div_ne_zero hHD.ne'
  rw [sampleMSE_def, mul_eq_zero, or_iff_right hinv, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

theorem sampleMAE_eq_zero_iff {H D : ℕ} (hH : 0 < H) (hD : 0 < D)
    (Yhat Y : Matrix (Fin H) (Fin D) ℝ) :
    sampleMAE Yhat Y = 0 ↔ Yhat = Y := by
  have hHD : (0 : ℝ) < ((H * D : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hH hD)
  have hinv : (1 / ((H * D : ℕ) : ℝ)) ≠ 0 := one_div_ne_zero hHD.ne'
  rw [sampleMAE_def, mul_eq_zero, or_iff_right hinv]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ abs_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left]
  constructor
  · intro h
    ext i j
    have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ abs_nonneg _)).mp (h i) j
      (Finset.mem_univ j)
    exact sub_eq_zero.mp (abs_eq_zero.mp hij)
  · rintro rfl i
    simp

/-- By Cauchy–Schwarz over all `H × D` entries, `sampleMAE ^ 2 ≤ sampleMSE`. -/
theorem sq_sampleMAE_le_sampleMSE {H D : ℕ} (Yhat Y : Matrix (Fin H) (Fin D) ℝ) :
    sampleMAE Yhat Y ^ 2 ≤ sampleMSE Yhat Y := by
  rw [sampleMAE_def, sampleMSE_def, mul_pow]
  have hcs :
      (∑ i : Fin H, ∑ j : Fin D, |Yhat i j - Y i j|) ^ 2 ≤
        ((H * D : ℕ) : ℝ) * ‖Yhat - Y‖ ^ 2 := by
    rw [← Fintype.sum_prod_type' (fun i j ↦ |Yhat i j - Y i j|)]
    have hsum := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin H × Fin D)))
      (f := fun p ↦ |Yhat p.1 p.2 - Y p.1 p.2|)
    have hcard : ((Finset.univ : Finset (Fin H × Fin D)).card : ℝ) = ((H * D : ℕ) : ℝ) := by
      simp [Nat.cast_mul]
    rw [hcard] at hsum
    refine hsum.trans_eq ?_
    congr 1
    rw [Fintype.sum_prod_type' (fun i j ↦ |Yhat i j - Y i j| ^ 2), frobenius_norm_sq_eq_sum_sq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [sq_abs]
  have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg (1 / ((H * D : ℕ) : ℝ)))
  refine hmul.trans_eq ?_
  rw [← mul_assoc]
  congr 1
  by_cases h0 : ((H * D : ℕ) : ℝ) = 0
  · simp [h0]
  · field_simp

/-! ### Expected and Empirical Masked Objectives and Optimal Mask Length -/

/-- Population expected squared prediction error under prefix mask length `k`. -/
noncomputable def expectedMaskedSqError {Ω : Type*} [MeasurableSpace Ω] {L H D : ℕ}
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (X : Ω → Matrix (Fin L) (Fin D) ℝ)
    (Y : Ω → Matrix (Fin H) (Fin D) ℝ)
    (P : MeasureTheory.Measure Ω) (k : ℕ) : ℝ :=
  ∫ ω, ‖f (prefixMask k (X ω)) - Y ω‖ ^ 2 ∂P

theorem expectedMaskedSqError_def {Ω : Type*} [MeasurableSpace Ω] {L H D : ℕ}
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (X : Ω → Matrix (Fin L) (Fin D) ℝ)
    (Y : Ω → Matrix (Fin H) (Fin D) ℝ)
    (P : MeasureTheory.Measure Ω) (k : ℕ) :
    expectedMaskedSqError f X Y P k = ∫ ω, ‖f (prefixMask k (X ω)) - Y ω‖ ^ 2 ∂P := by
  unfold expectedMaskedSqError
  rfl

theorem expectedMaskedSqError_nonneg {Ω : Type*} [MeasurableSpace Ω] {L H D : ℕ}
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (X : Ω → Matrix (Fin L) (Fin D) ℝ)
    (Y : Ω → Matrix (Fin H) (Fin D) ℝ)
    (P : MeasureTheory.Measure Ω) (k : ℕ) :
    0 ≤ expectedMaskedSqError f X Y P k := by
  rw [expectedMaskedSqError_def]
  exact MeasureTheory.integral_nonneg fun ω ↦ sq_nonneg _

/-- Extended-nonnegative (`ℝ≥0∞`) population expected squared prediction error under prefix mask
length `k`, assigning `⊤` rather than `0` when the squared error is not `P`-integrable. -/
noncomputable def expectedMaskedSqErrorENNReal {Ω : Type*} [MeasurableSpace Ω] {L H D : ℕ}
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (X : Ω → Matrix (Fin L) (Fin D) ℝ)
    (Y : Ω → Matrix (Fin H) (Fin D) ℝ)
    (P : MeasureTheory.Measure Ω) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ‖f (prefixMask k (X ω)) - Y ω‖ₑ ^ 2 ∂P

theorem expectedMaskedSqErrorENNReal_def {Ω : Type*} [MeasurableSpace Ω] {L H D : ℕ}
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (X : Ω → Matrix (Fin L) (Fin D) ℝ)
    (Y : Ω → Matrix (Fin H) (Fin D) ℝ)
    (P : MeasureTheory.Measure Ω) (k : ℕ) :
    expectedMaskedSqErrorENNReal f X Y P k =
      ∫⁻ ω, ‖f (prefixMask k (X ω)) - Y ω‖ₑ ^ 2 ∂P := by
  unfold expectedMaskedSqErrorENNReal
  rfl

/-- When the squared prediction error is `P`-integrable, `ENNReal.ofReal` of the Bochner
expected error agrees with the extended-nonnegative Lebesgue integral. -/
theorem ofReal_expectedMaskedSqError_eq_ennreal {Ω : Type*} [MeasurableSpace Ω] {L H D : ℕ}
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (X : Ω → Matrix (Fin L) (Fin D) ℝ)
    (Y : Ω → Matrix (Fin H) (Fin D) ℝ)
    (P : MeasureTheory.Measure Ω) (k : ℕ)
    (hint : MeasureTheory.Integrable (fun ω ↦ ‖f (prefixMask k (X ω)) - Y ω‖ ^ 2) P) :
    ENNReal.ofReal (expectedMaskedSqError f X Y P k) =
      expectedMaskedSqErrorENNReal f X Y P k := by
  rw [expectedMaskedSqError_def, expectedMaskedSqErrorENNReal_def,
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (MeasureTheory.ae_of_all P fun ω ↦ sq_nonneg _)]
  refine MeasureTheory.lintegral_congr fun ω ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Integrability of the squared prediction error guarantees finiteness (`≠ ⊤`) of
`expectedMaskedSqErrorENNReal`. -/
theorem expectedMaskedSqErrorENNReal_ne_top_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {L H D : ℕ} (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (X : Ω → Matrix (Fin L) (Fin D) ℝ)
    (Y : Ω → Matrix (Fin H) (Fin D) ℝ)
    (P : MeasureTheory.Measure Ω) (k : ℕ)
    (hint : MeasureTheory.Integrable (fun ω ↦ ‖f (prefixMask k (X ω)) - Y ω‖ ^ 2) P) :
    expectedMaskedSqErrorENNReal f X Y P k ≠ ⊤ := by
  rw [← ofReal_expectedMaskedSqError_eq_ennreal f X Y P k hint]
  exact ENNReal.ofReal_ne_top

/-- When the squared prediction error is `P`-integrable, `expectedMaskedSqError` equals
`(expectedMaskedSqErrorENNReal f X Y P k).toReal`. -/
theorem expectedMaskedSqError_eq_toReal_ennreal {Ω : Type*} [MeasurableSpace Ω] {L H D : ℕ}
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (X : Ω → Matrix (Fin L) (Fin D) ℝ)
    (Y : Ω → Matrix (Fin H) (Fin D) ℝ)
    (P : MeasureTheory.Measure Ω) (k : ℕ)
    (hint : MeasureTheory.Integrable (fun ω ↦ ‖f (prefixMask k (X ω)) - Y ω‖ ^ 2) P) :
    expectedMaskedSqError f X Y P k =
      (expectedMaskedSqErrorENNReal f X Y P k).toReal := by
  rw [← ofReal_expectedMaskedSqError_eq_ennreal f X Y P k hint,
    ENNReal.toReal_ofReal (expectedMaskedSqError_nonneg f X Y P k)]

/-- Empirical average squared prediction error over `n` samples under prefix mask length `k`. -/
noncomputable def empiricalMaskedSqError {n L H D : ℕ}
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (X : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin H) (Fin D) ℝ) (k : ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, ‖f (prefixMask k (X i)) - Y i‖ ^ 2

theorem empiricalMaskedSqError_def {n L H D : ℕ}
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (X : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin H) (Fin D) ℝ) (k : ℕ) :
    empiricalMaskedSqError f X Y k =
      (1 / (n : ℝ)) * ∑ i : Fin n, ‖f (prefixMask k (X i)) - Y i‖ ^ 2 := by
  unfold empiricalMaskedSqError
  rfl

theorem empiricalMaskedSqError_nonneg {n L H D : ℕ}
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (X : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin H) (Fin D) ℝ) (k : ℕ) :
    0 ≤ empiricalMaskedSqError f X Y k := by
  rw [empiricalMaskedSqError_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For any positive input length `1 ≤ L` and linearly ordered error curve `E : ℕ → α`, there
exists an optimal mask length `kStar ∈ Finset.Icc 1 L` minimizing `E` over `{1, ..., L}`. -/
theorem exists_isMinOn_maskCandidates {α : Type*} [LinearOrder α] {L : ℕ} (hL : 1 ≤ L)
    (E : ℕ → α) :
    ∃ kStar ∈ Finset.Icc 1 L, IsMinOn E (Finset.Icc 1 L) kStar := by
  have hne : (Finset.Icc 1 L).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩
  obtain ⟨kStar, hkStar, hmin⟩ := (Finset.Icc 1 L).exists_min_image E hne
  exact ⟨kStar, hkStar, fun k hk ↦ hmin k hk⟩

/-- Unconditional existence of an optimal prefix mask length `kStar ∈ {1, ..., L}` minimizing the
extended-nonnegative population expected squared error `expectedMaskedSqErrorENNReal` (assigning
`⊤` rather than `0` to non-integrable mask candidates). -/
theorem exists_optimalMaskLen_expectedENNReal {Ω : Type*} [MeasurableSpace Ω] {L H D : ℕ}
    (hL : 1 ≤ L) (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (X : Ω → Matrix (Fin L) (Fin D) ℝ) (Y : Ω → Matrix (Fin H) (Fin D) ℝ)
    (P : MeasureTheory.Measure Ω) :
    ∃ kStar ∈ Finset.Icc 1 L,
      IsMinOn (expectedMaskedSqErrorENNReal f X Y P) (Finset.Icc 1 L) kStar :=
  exists_isMinOn_maskCandidates hL (expectedMaskedSqErrorENNReal f X Y P)

/-- Existence of an optimal prefix mask length `kStar ∈ {1, ..., L}` minimizing the real-valued
population expected masked squared prediction error when every candidate `k ∈ {1, ..., L}` has
`P`-integrable squared error (preventing `integral_undef` totalization to `0`). -/
theorem exists_optimalMaskLen_expected {Ω : Type*} [MeasurableSpace Ω] {L H D : ℕ}
    (hL : 1 ≤ L) (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (X : Ω → Matrix (Fin L) (Fin D) ℝ) (Y : Ω → Matrix (Fin H) (Fin D) ℝ)
    (P : MeasureTheory.Measure Ω)
    (hint : ∀ k ∈ Finset.Icc 1 L,
      MeasureTheory.Integrable (fun ω ↦ ‖f (prefixMask k (X ω)) - Y ω‖ ^ 2) P) :
    ∃ kStar ∈ Finset.Icc 1 L,
      IsMinOn (expectedMaskedSqError f X Y P) (Finset.Icc 1 L) kStar := by
  obtain ⟨kStar, hkStar, hmin⟩ := exists_optimalMaskLen_expectedENNReal hL f X Y P
  refine ⟨kStar, hkStar, fun k hk ↦ ?_⟩
  change expectedMaskedSqError f X Y P kStar ≤ expectedMaskedSqError f X Y P k
  rw [expectedMaskedSqError_eq_toReal_ennreal f X Y P kStar (hint kStar hkStar),
    expectedMaskedSqError_eq_toReal_ennreal f X Y P k (hint k hk)]
  exact ENNReal.toReal_mono
    (expectedMaskedSqErrorENNReal_ne_top_of_integrable f X Y P k (hint k hk)) (hmin hk)

/-- Existence of an optimal prefix mask length `kStar ∈ {1, ..., L}` minimizing
`expectedMaskedSqError` under a probability measure `P` when each masked prediction residual is
a.e. strongly measurable and a.e. norm-bounded. -/
theorem exists_optimalMaskLen_expected_of_ae_bound {Ω : Type*} [MeasurableSpace Ω] {L H D : ℕ}
    (hL : 1 ≤ L) (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (X : Ω → Matrix (Fin L) (Fin D) ℝ) (Y : Ω → Matrix (Fin H) (Fin D) ℝ)
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (hmeas : ∀ k ∈ Finset.Icc 1 L,
      MeasureTheory.AEStronglyMeasurable (fun ω ↦ f (prefixMask k (X ω)) - Y ω) P)
    (C : ℝ)
    (hbound : ∀ k ∈ Finset.Icc 1 L, ∀ᵐ ω ∂P, ‖f (prefixMask k (X ω)) - Y ω‖ ≤ C) :
    ∃ kStar ∈ Finset.Icc 1 L,
      IsMinOn (expectedMaskedSqError f X Y P) (Finset.Icc 1 L) kStar := by
  refine exists_optimalMaskLen_expected hL f X Y P fun k hk ↦ ?_
  refine (MeasureTheory.integrable_const (max C 0 ^ 2)).mono'
    ((hmeas k hk).norm.pow 2) ?_
  filter_upwards [hbound k hk] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hω.trans (le_max_left C 0)) 2

/-- Existence of an optimal prefix mask length `kStar ∈ {1, ..., L}` minimizing the empirical
masked squared prediction error over a finite dataset. -/
theorem exists_optimalMaskLen_empirical {n L H D : ℕ} (hL : 1 ≤ L)
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (X : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin H) (Fin D) ℝ) :
    ∃ kStar ∈ Finset.Icc 1 L,
      IsMinOn (empiricalMaskedSqError f X Y) (Finset.Icc 1 L) kStar :=
  exists_isMinOn_maskCandidates hL (empiricalMaskedSqError f X Y)

/-- Minimum error achieved across all positive candidate mask lengths `k ∈ {1, ..., L}`. -/
noncomputable def minMaskedError {L : ℕ} (hL : 1 ≤ L) (E : ℕ → ℝ) : ℝ :=
  ((Finset.Icc 1 L).image E).min'
    ⟨E 1, Finset.mem_image_of_mem E (Finset.mem_Icc.mpr ⟨le_rfl, hL⟩)⟩

theorem minMaskedError_def {L : ℕ} (hL : 1 ≤ L) (E : ℕ → ℝ) :
    minMaskedError hL E =
      ((Finset.Icc 1 L).image E).min'
        ⟨E 1, Finset.mem_image_of_mem E (Finset.mem_Icc.mpr ⟨le_rfl, hL⟩)⟩ := by
  unfold minMaskedError
  rfl

theorem minMaskedError_le {L : ℕ} (hL : 1 ≤ L) (E : ℕ → ℝ)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 L) :
    minMaskedError hL E ≤ E k :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem E hk)

theorem exists_eq_minMaskedError {L : ℕ} (hL : 1 ≤ L) (E : ℕ → ℝ) :
    ∃ kStar ∈ Finset.Icc 1 L, E kStar = minMaskedError hL E := by
  have hmem := Finset.min'_mem ((Finset.Icc 1 L).image E)
    ⟨E 1, Finset.mem_image_of_mem E (Finset.mem_Icc.mpr ⟨le_rfl, hL⟩)⟩
  obtain ⟨kStar, hkStar, hkEq⟩ := Finset.mem_image.mp hmem
  exact ⟨kStar, hkStar, hkEq⟩

/-- The minimum masked error over `{1, ..., L}` strictly improves upon the unmasked error `E 0` if
and only if at least one positive mask length `k ∈ {1, ..., L}` achieves `E k < E 0`. -/
theorem minMaskedError_lt_unmasked_iff {L : ℕ} (hL : 1 ≤ L) (E : ℕ → ℝ) :
    minMaskedError hL E < E 0 ↔ ∃ k ∈ Finset.Icc 1 L, E k < E 0 := by
  constructor
  · intro hlt
    obtain ⟨kStar, hkStar, hkEq⟩ := exists_eq_minMaskedError hL E
    exact ⟨kStar, hkStar, hkEq ▸ hlt⟩
  · rintro ⟨k, hk, hlt⟩
    exact lt_of_le_of_lt (minMaskedError_le hL E hk) hlt

/-! ### Error-Reduction Percentage (`Ratio`) and Benchmark Witness -/

/-- Number of samples `i : Fin n` whose prediction error strictly decreases under at least one
prefix mask length `k ∈ {1, ..., L}`. -/
noncomputable def reducedSampleCount {n : ℕ} (unmaskedErr : Fin n → ℝ)
    (maskedErr : Fin n → ℕ → ℝ) (L : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin n ↦
    ∃ k ∈ Finset.Icc 1 L, maskedErr i k < unmaskedErr i).card

theorem reducedSampleCount_def {n : ℕ} (unmaskedErr : Fin n → ℝ)
    (maskedErr : Fin n → ℕ → ℝ) (L : ℕ) :
    reducedSampleCount unmaskedErr maskedErr L = by
      classical
      exact (Finset.univ.filter fun i : Fin n ↦
        ∃ k ∈ Finset.Icc 1 L, maskedErr i k < unmaskedErr i).card := by
  unfold reducedSampleCount
  rfl

theorem reducedSampleCount_eq_card_filter {n : ℕ} (unmaskedErr : Fin n → ℝ)
    (maskedErr : Fin n → ℕ → ℝ) (L : ℕ)
    [DecidablePred fun i : Fin n ↦ ∃ k ∈ Finset.Icc 1 L, maskedErr i k < unmaskedErr i] :
    reducedSampleCount unmaskedErr maskedErr L =
      (Finset.univ.filter fun i : Fin n ↦
        ∃ k ∈ Finset.Icc 1 L, maskedErr i k < unmaskedErr i).card := by
  rw [reducedSampleCount_def]
  congr 1
  exact Finset.filter_congr_decidable _ _ _

theorem reducedSampleCount_le {n : ℕ} (unmaskedErr : Fin n → ℝ)
    (maskedErr : Fin n → ℕ → ℝ) (L : ℕ) :
    reducedSampleCount unmaskedErr maskedErr L ≤ n := by
  classical
  rw [reducedSampleCount_eq_card_filter]
  simpa using (Finset.card_filter_le (Finset.univ : Finset (Fin n))
    (fun i ↦ ∃ k ∈ Finset.Icc 1 L, maskedErr i k < unmaskedErr i))

/-- Percentage of samples exhibiting strict prediction error reduction under prefix masking. -/
noncomputable def maskReductionRatio {n : ℕ} (unmaskedErr : Fin n → ℝ)
    (maskedErr : Fin n → ℕ → ℝ) (L : ℕ) : ℝ :=
  100 * (reducedSampleCount unmaskedErr maskedErr L : ℝ) / (n : ℝ)

theorem maskReductionRatio_def {n : ℕ} (unmaskedErr : Fin n → ℝ)
    (maskedErr : Fin n → ℕ → ℝ) (L : ℕ) :
    maskReductionRatio unmaskedErr maskedErr L =
      100 * (reducedSampleCount unmaskedErr maskedErr L : ℝ) / (n : ℝ) := by
  unfold maskReductionRatio
  rfl

theorem maskReductionRatio_nonneg {n : ℕ} (unmaskedErr : Fin n → ℝ)
    (maskedErr : Fin n → ℕ → ℝ) (L : ℕ) :
    0 ≤ maskReductionRatio unmaskedErr maskedErr L := by
  rw [maskReductionRatio_def]
  positivity

theorem maskReductionRatio_le_hundred {n : ℕ} (unmaskedErr : Fin n → ℝ)
    (maskedErr : Fin n → ℕ → ℝ) (L : ℕ) :
    maskReductionRatio unmaskedErr maskedErr L ≤ 100 := by
  rw [maskReductionRatio_def]
  by_cases hn : n = 0
  · subst hn
    norm_num
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hle : (reducedSampleCount unmaskedErr maskedErr L : ℝ) ≤ n :=
      Nat.cast_le.mpr (reducedSampleCount_le unmaskedErr maskedErr L)
    rw [div_le_iff₀ hn_pos]
    linarith

/-- For a nonempty dataset (`0 < n`), `50 < Ratio` holds if and only if strictly more than half
of the samples (`n < 2 * reducedSampleCount`) improve under prefix masking. -/
theorem fifty_lt_maskReductionRatio_iff {n : ℕ} (hn : 0 < n)
    (unmaskedErr : Fin n → ℝ) (maskedErr : Fin n → ℕ → ℝ) (L : ℕ) :
    50 < maskReductionRatio unmaskedErr maskedErr L ↔
      n < 2 * reducedSampleCount unmaskedErr maskedErr L := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [maskReductionRatio_def, lt_div_iff₀ hn_pos]
  constructor
  · intro hlt
    have hreal : (n : ℝ) < ((2 * reducedSampleCount unmaskedErr maskedErr L : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_lt.mp hreal
  · intro hlt
    have hreal : ((n : ℕ) : ℝ) < ((2 * reducedSampleCount unmaskedErr maskedErr L : ℕ) : ℝ) :=
      Nat.cast_lt.mpr hlt
    push_cast at hreal
    linarith

/-- On equal-size nonempty datasets (`0 < n`), a lower post-training error-reduction ratio
`Ratio* ≤ Ratio` is equivalent to fewer samples exhibiting post-hoc prefix-masking gains. -/
theorem amrc_ratio_reduction_iff {n : ℕ} (hn : 0 < n)
    (unmaskedBefore unmaskedAfter : Fin n → ℝ)
    (maskedBefore maskedAfter : Fin n → ℕ → ℝ) (L : ℕ) :
    maskReductionRatio unmaskedAfter maskedAfter L ≤
      maskReductionRatio unmaskedBefore maskedBefore L ↔
      reducedSampleCount unmaskedAfter maskedAfter L ≤
        reducedSampleCount unmaskedBefore maskedBefore L := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [maskReductionRatio_def, maskReductionRatio_def, div_le_div_iff_of_pos_right hn_pos]
  constructor
  · intro hle
    have hreal :
        (reducedSampleCount unmaskedAfter maskedAfter L : ℝ) ≤
          (reducedSampleCount unmaskedBefore maskedBefore L : ℝ) := by
      linarith
    exact Nat.cast_le.mp hreal
  · intro hle
    have hreal : (reducedSampleCount unmaskedAfter maskedAfter L : ℝ) ≤
        reducedSampleCount unmaskedBefore maskedBefore L := Nat.cast_le.mpr hle
    linarith

/-- Concrete benchmark witness on `Matrix (Fin 4) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ`
demonstrating strictly positive unmasked MSE, zero MSE at optimal mask length `k* = 2`,
optimality of `k* = 2` over `{1, 2, 3, 4}`, and `Ratio = 100`. -/
theorem exists_prefixMask_error_reduction_witness :
    ∃ (f : Matrix (Fin 4) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (X : Fin 2 → Matrix (Fin 4) (Fin 2) ℝ)
      (Y : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ s, 0 < sampleMSE (f (prefixMask 0 (X s))) (Y s)) ∧
      (∀ s, sampleMSE (f (prefixMask 2 (X s))) (Y s) = 0) ∧
      IsMinOn (empiricalMaskedSqError f X Y) (Finset.Icc 1 4) 2 ∧
      maskReductionRatio
        (fun s ↦ sampleMSE (f (prefixMask 0 (X s))) (Y s))
        (fun s k ↦ sampleMSE (f (prefixMask k (X s))) (Y s)) 4 = 100 := by
  classical
  let f : Matrix (Fin 4) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun M ↦ Matrix.of fun (i : Fin 2) (j : Fin 2) ↦
      M ⟨2 + i.1, by omega⟩ j + M ⟨i.1, by omega⟩ j
  let X0 : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of fun (i : Fin 4) (_ : Fin 2) ↦ if (i : ℕ) < 2 then 1 else ((i : ℕ) : ℝ)
  let Y0 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun (i : Fin 2) (_ : Fin 2) ↦ ((2 + i.1 : ℕ) : ℝ)
  let X1 : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of fun (i : Fin 4) (j : Fin 2) ↦
      if (i : ℕ) < 2 then -1 else ((i.1 + j.1 : ℕ) : ℝ)
  let Y1 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun (i : Fin 2) (j : Fin 2) ↦ ((2 + i.1 + j.1 : ℕ) : ℝ)
  let X : Fin 2 → Matrix (Fin 4) (Fin 2) ℝ := fun s ↦ if s.1 = 0 then X0 else X1
  let Y : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ if s.1 = 0 then Y0 else Y1
  have hmask2 : ∀ s : Fin 2, f (prefixMask 2 (X s)) = Y s := by
    intro s
    ext i j
    fin_cases s <;> fin_cases i <;> fin_cases j <;>
      simp [f, X, Y, X0, Y0, X1, Y1] <;> norm_num
  have hmse2 : ∀ s : Fin 2, sampleMSE (f (prefixMask 2 (X s))) (Y s) = 0 := by
    intro s
    rw [hmask2 s, sampleMSE_self]
  have hmse0 : ∀ s : Fin 2, 0 < sampleMSE (f (prefixMask 0 (X s))) (Y s) := by
    intro s
    have hne : f (prefixMask 0 (X s)) ≠ Y s := by
      intro heq
      have h00 := congr_fun (congr_fun heq 0) 0
      fin_cases s <;> simp [f, X, Y, X0, Y0, X1, Y1] at h00
    have hpos : (0 : ℝ) ≤ sampleMSE (f (prefixMask 0 (X s))) (Y s) :=
      sampleMSE_nonneg _ _
    have hnz : sampleMSE (f (prefixMask 0 (X s))) (Y s) ≠ 0 :=
      mt (sampleMSE_eq_zero_iff (by omega) (by omega) _ _).mp hne
    exact lt_of_le_of_ne hpos hnz.symm
  have hemp2 : empiricalMaskedSqError f X Y 2 = 0 := by
    rw [empiricalMaskedSqError_def]
    simp [hmask2]
  have hmin : IsMinOn (empiricalMaskedSqError f X Y) (Finset.Icc 1 4) 2 := by
    intro k _
    rw [hemp2]
    exact empiricalMaskedSqError_nonneg f X Y k
  have hcnt :
      reducedSampleCount
        (fun s ↦ sampleMSE (f (prefixMask 0 (X s))) (Y s))
        (fun s k ↦ sampleMSE (f (prefixMask k (X s))) (Y s)) 4 = 2 := by
    rw [reducedSampleCount_eq_card_filter,
      Finset.filter_true_of_mem (fun s _ ↦
        ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rw [hmse2 s]; exact hmse0 s⟩),
      Finset.card_univ, Fintype.card_fin]
  have hratio :
      maskReductionRatio
        (fun s ↦ sampleMSE (f (prefixMask 0 (X s))) (Y s))
        (fun s k ↦ sampleMSE (f (prefixMask k (X s))) (Y s)) 4 = 100 := by
    rw [maskReductionRatio_def, hcnt]
    norm_num
  exact ⟨f, X, Y, hmse0, hmse2, hmin, hratio⟩

end Papers.arxiv_2510_19980.Optimization

end
