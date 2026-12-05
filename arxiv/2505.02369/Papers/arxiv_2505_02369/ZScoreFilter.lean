module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent-Daniel Yun, "Sharpness-Aware
   Minimization with Z-Score Gradient Filtering", arXiv:2505.02369 (v1),
   https://arxiv.org/abs/2505.02369. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_02369/README.md.
-/

public import PaperLib.Statistics.Clustering.Standardization
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Process.EmpiricalMeasure
public import TauCeti.Probability.Quantile

/-!
# Z-Score Filtered Sharpness-Aware Minimization Operator

Formalizes the layer-wise Z-score normalization, percentile-based binary gradient masking,
filtered gradient operator, and Sharpness-Aware Minimization (SAM) / ZSharp ascent perturbation
rules from Section 2 of Vincent-Daniel Yun, *Sharpness-Aware Minimization with
Z-Score Gradient Filtering* (`arXiv:2505.02369v1`).

## Main declarations
- `LayeredEuclidean`: $L$-layer Euclidean parameter space $\mathbb{R}^d$ with layer widths
  $d_1, \dots, d_L$ and total dimension $\sum_{\ell} d_\ell$.
- `finrank_layeredEuclidean`: total Euclidean dimension $\sum_{\ell=1}^L d_\ell$.
- `layerSlice`: extracts the $\ell$-th layer gradient vector $g^{(\ell)} \in \mathbb{R}^{d_\ell}$.
- `layerZScore` and `zScoreNorm`: layer-wise Z-score normalization $\Omega(g)$.
- `absZScoreQuantile`: empirical $Q_p$-quantile $q_{Q_p}$ of $|\Omega(g)|$.
- `zScoreMask` and `zScoreFilter`: binary percentile mask $\mathbf{m} \in \{0, 1\}^d$ and
  filtered gradient $g_\Omega = g \odot \mathbf{m}$.
- `samAscentStep` and `zSharpAscentStep`: normalized ascent perturbations for SAM and ZSharp.
- `norm_zScoreFilter_le` and `inner_self_zScoreFilter_eq_norm_sq`: contraction and inner-product
  identities used in the convergence analysis.
- `zScoreFilter_eq_self_of_lt_abs` and `zSharpAscentStep_eq_samAscentStep_of_lt_abs`: recovery
  of standard SAM when the filtering threshold lies below all absolute Z-scores.

## Source correspondence
- `contents/3-methodology.tex:11-13`: layered parameter decomposition $w \in \mathbb{R}^d$ with
  $w^{(\ell)} \in \mathbb{R}^{d_\ell}$ and $\sum_{\ell=1}^L d_\ell = d$.
- `contents/3-methodology.tex:15-25` (Equations (1)–(2)): standard SAM ascent perturbation.
- `contents/3-methodology.tex:32-65` (`\label{zsharp}`, Equations (3)–(4)): layer-wise Z-score
  normalization $\Omega(g^{(\ell)})$, binary mask $\mathbf{m}$, filtered gradient
  $\nabla L(w)_\Omega$, and ZSharp ascent perturbation $\epsilon$.
- `contents/5-results.tex:98-100` & `contents/appendix/a-results.tex:48-50`: reduction of ZSharp
  to standard SAM when all gradient coordinates are retained.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2505_02369

open MeasureTheory ProbabilityTheory TauCeti.Probability

noncomputable section

/-- $L$-layer Euclidean parameter space with layer dimensions `d 0, ..., d (L - 1)` and total
dimension `∑ ℓ, d ℓ`. -/
abbrev LayeredEuclidean (L : ℕ) (d : Fin L → ℕ) : Type :=
  EuclideanSpace ℝ (Σ ℓ : Fin L, Fin (d ℓ))

/-- Total Euclidean dimension of `LayeredEuclidean L d` equals `∑ ℓ, d ℓ`. -/
theorem finrank_layeredEuclidean (L : ℕ) (d : Fin L → ℕ) :
    Module.finrank ℝ (LayeredEuclidean L d) = ∑ ℓ : Fin L, d ℓ := by
  simp [LayeredEuclidean, finrank_euclideanSpace, Fintype.card_sigma]

/-- Extracts the `ℓ`-th layer coordinate vector `g^(ℓ) : Fin (d ℓ) → ℝ` from a layered gradient. -/
def layerSlice {L : ℕ} {d : Fin L → ℕ} (g : LayeredEuclidean L d) (ℓ : Fin L) :
    Fin (d ℓ) → ℝ :=
  fun i ↦ g ⟨ℓ, i⟩

lemma layerSlice_def {L : ℕ} {d : Fin L → ℕ} (g : LayeredEuclidean L d) (ℓ : Fin L) :
    layerSlice g ℓ = fun i ↦ g ⟨ℓ, i⟩ := by
  rfl

@[simp]
lemma layerSlice_apply {L : ℕ} {d : Fin L → ℕ} (g : LayeredEuclidean L d) (ℓ : Fin L)
    (i : Fin (d ℓ)) :
    layerSlice g ℓ i = g ⟨ℓ, i⟩ := by
  rfl

/-- Layer-wise Z-score normalized vector
`Ω(g^(ℓ))_i = (g^(ℓ)_i - μ(g^(ℓ))) / σ(g^(ℓ))` for layer `ℓ`.
When `σ(g^(ℓ)) = 0` (a constant or empty layer), division by zero yields `0`. -/
def layerZScore {L : ℕ} {d : Fin L → ℕ} (g : LayeredEuclidean L d) (ℓ : Fin L) :
    Fin (d ℓ) → ℝ :=
  fun i ↦ centerVec (layerSlice g ℓ) i / sampleStdDev (layerSlice g ℓ)

lemma layerZScore_def {L : ℕ} {d : Fin L → ℕ} (g : LayeredEuclidean L d) (ℓ : Fin L) :
    layerZScore g ℓ = fun i ↦ centerVec (layerSlice g ℓ) i / sampleStdDev (layerSlice g ℓ) := by
  rfl

@[simp]
lemma layerZScore_apply {L : ℕ} {d : Fin L → ℕ} (g : LayeredEuclidean L d) (ℓ : Fin L)
    (i : Fin (d ℓ)) :
    layerZScore g ℓ i = centerVec (layerSlice g ℓ) i / sampleStdDev (layerSlice g ℓ) := by
  rfl

/-- Full layer-wise Z-score normalized gradient `Ω(g)` assembled across all layers `ℓ`. -/
def zScoreNorm {L : ℕ} {d : Fin L → ℕ} (g : LayeredEuclidean L d) :
    LayeredEuclidean L d :=
  WithLp.toLp 2 fun p ↦ layerZScore g p.1 p.2

lemma zScoreNorm_def {L : ℕ} {d : Fin L → ℕ} (g : LayeredEuclidean L d) :
    zScoreNorm g = WithLp.toLp 2 fun p ↦ layerZScore g p.1 p.2 := by
  rfl

@[simp]
lemma zScoreNorm_apply {L : ℕ} {d : Fin L → ℕ} (g : LayeredEuclidean L d)
    (p : Σ ℓ : Fin L, Fin (d ℓ)) :
    zScoreNorm g p = layerZScore g p.1 p.2 := by
  rfl

/-- The `qp`-th empirical quantile `q_{Q_p}` of the entrywise absolute Z-scores `|Ω(g)|`. -/
def absZScoreQuantile {L : ℕ} {d : Fin L → ℕ} [Nonempty (Σ ℓ : Fin L, Fin (d ℓ))]
    (g : LayeredEuclidean L d) (qp : ℝ) : ℝ :=
  (empiricalMeasureOfFintype
    (fun p : Σ ℓ : Fin L, Fin (d ℓ) ↦ |zScoreNorm g p|) : Measure ℝ).quantile qp

lemma absZScoreQuantile_def {L : ℕ} {d : Fin L → ℕ} [Nonempty (Σ ℓ : Fin L, Fin (d ℓ))]
    (g : LayeredEuclidean L d) (qp : ℝ) :
    absZScoreQuantile g qp =
      (empiricalMeasureOfFintype
        (fun p : Σ ℓ : Fin L, Fin (d ℓ) ↦ |zScoreNorm g p|) : Measure ℝ).quantile qp := by
  rfl

/-- Threshold binary mask `m_j ∈ {0, 1}` retaining coordinates where `q < |z_j|`. -/
def thresholdMask {ι : Type*} (z : ι → ℝ) (q : ℝ) (j : ι) : ℝ :=
  if q < |z j| then 1 else 0

lemma thresholdMask_def {ι : Type*} (z : ι → ℝ) (q : ℝ) :
    thresholdMask z q = fun j ↦ if q < |z j| then 1 else 0 := by
  rfl

@[simp]
lemma thresholdMask_apply {ι : Type*} (z : ι → ℝ) (q : ℝ) (j : ι) :
    thresholdMask z q j = if q < |z j| then 1 else 0 := by
  rfl

/-- Percentile-based binary mask `m ∈ {0, 1}^d` for ZSharp, retaining coordinates with
`|Ω(g)_j| > q_{Q_p}`. -/
def zScoreMask {L : ℕ} {d : Fin L → ℕ} [Nonempty (Σ ℓ : Fin L, Fin (d ℓ))]
    (g : LayeredEuclidean L d) (qp : ℝ) (p : Σ ℓ : Fin L, Fin (d ℓ)) : ℝ :=
  thresholdMask (fun q ↦ zScoreNorm g q) (absZScoreQuantile g qp) p

lemma zScoreMask_def {L : ℕ} {d : Fin L → ℕ} [Nonempty (Σ ℓ : Fin L, Fin (d ℓ))]
    (g : LayeredEuclidean L d) (qp : ℝ) :
    zScoreMask g qp = thresholdMask (fun q ↦ zScoreNorm g q) (absZScoreQuantile g qp) := by
  rfl

@[simp]
lemma zScoreMask_apply {L : ℕ} {d : Fin L → ℕ} [Nonempty (Σ ℓ : Fin L, Fin (d ℓ))]
    (g : LayeredEuclidean L d) (qp : ℝ) (p : Σ ℓ : Fin L, Fin (d ℓ)) :
    zScoreMask g qp p = if absZScoreQuantile g qp < |zScoreNorm g p| then 1 else 0 := by
  rfl

/-- Coordinatewise masked gradient `g ⊙ m` for a binary mask `m : ι → ℝ`. -/
def applyMask {ι : Type*} (m : ι → ℝ) (g : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun j ↦ g j * m j

lemma applyMask_def {ι : Type*} (m : ι → ℝ) (g : EuclideanSpace ℝ ι) :
    applyMask m g = WithLp.toLp 2 fun j ↦ g j * m j := by
  rfl

@[simp]
lemma applyMask_apply {ι : Type*} (m : ι → ℝ) (g : EuclideanSpace ℝ ι) (j : ι) :
    applyMask m g j = g j * m j := by
  rfl

/-- Z-score filtered gradient `g_Ω = g ⊙ m` retaining only the top `(1 - Q_p)` fraction of
coordinates by layer-wise absolute Z-score. -/
def zScoreFilter {L : ℕ} {d : Fin L → ℕ} [Nonempty (Σ ℓ : Fin L, Fin (d ℓ))]
    (g : LayeredEuclidean L d) (qp : ℝ) : LayeredEuclidean L d :=
  applyMask (zScoreMask g qp) g

lemma zScoreFilter_def {L : ℕ} {d : Fin L → ℕ} [Nonempty (Σ ℓ : Fin L, Fin (d ℓ))]
    (g : LayeredEuclidean L d) (qp : ℝ) :
    zScoreFilter g qp = applyMask (zScoreMask g qp) g := by
  rfl

@[simp]
lemma zScoreFilter_apply {L : ℕ} {d : Fin L → ℕ} [Nonempty (Σ ℓ : Fin L, Fin (d ℓ))]
    (g : LayeredEuclidean L d) (qp : ℝ) (p : Σ ℓ : Fin L, Fin (d ℓ)) :
    zScoreFilter g qp p = g p * zScoreMask g qp p := by
  rfl

/-- Standard SAM normalized ascent perturbation `ε_SAM = ρ · g / (‖g‖₂ + δ)`. -/
def samAscentStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E) (ρ δ : ℝ) : E :=
  (ρ / (‖g‖ + δ)) • g

lemma samAscentStep_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E) (ρ δ : ℝ) :
    samAscentStep g ρ δ = (ρ / (‖g‖ + δ)) • g := by
  rfl

/-- ZSharp ascent perturbation `ε` using the filtered gradient `g_Ω` when `‖g_Ω‖₂ > 0` and
falling back to the unfiltered gradient `g` otherwise. -/
def zSharpAscentStep {L : ℕ} {d : Fin L → ℕ} [Nonempty (Σ ℓ : Fin L, Fin (d ℓ))]
    (g : LayeredEuclidean L d) (qp ρ δ : ℝ) : LayeredEuclidean L d :=
  let gFilt := zScoreFilter g qp
  if 0 < ‖gFilt‖ then (ρ / (‖gFilt‖ + δ)) • gFilt else (ρ / (‖g‖ + δ)) • g

lemma zSharpAscentStep_def {L : ℕ} {d : Fin L → ℕ} [Nonempty (Σ ℓ : Fin L, Fin (d ℓ))]
    (g : LayeredEuclidean L d) (qp ρ δ : ℝ) :
    zSharpAscentStep g qp ρ δ =
      if 0 < ‖zScoreFilter g qp‖ then (ρ / (‖zScoreFilter g qp‖ + δ)) • zScoreFilter g qp
      else (ρ / (‖g‖ + δ)) • g := by
  rfl

/-! ### Layer-wise Z-score standardization identities -/

/-- Layer-wise Z-scores sum to zero on every layer. -/
theorem sum_layerZScore_eq_zero {L : ℕ} {d : Fin L → ℕ} (g : LayeredEuclidean L d) (ℓ : Fin L) :
    ∑ i : Fin (d ℓ), layerZScore g ℓ i = 0 := by
  simp only [layerZScore_apply, ← Finset.sum_div, sum_centerVec, zero_div]

/-- Layer-wise Z-scores have sample mean zero on every layer. -/
theorem sampleMean_layerZScore_eq_zero {L : ℕ} {d : Fin L → ℕ} (g : LayeredEuclidean L d)
    (ℓ : Fin L) :
    sampleMean (layerZScore g ℓ) = 0 := by
  rw [sampleMean_apply, sum_layerZScore_eq_zero, zero_div]

/-- On a constant layer, the layer-wise Z-score vector vanishes identically. -/
theorem layerZScore_eq_zero_of_const {L : ℕ} {d : Fin L → ℕ} (g : LayeredEuclidean L d)
    (ℓ : Fin L) (hconst : ∀ i j : Fin (d ℓ), layerSlice g ℓ i = layerSlice g ℓ j) :
    layerZScore g ℓ = 0 := by
  ext i
  have hsd : sampleStdDev (layerSlice g ℓ) = 0 := (sampleStdDev_eq_zero_iff _).mpr hconst
  simp [layerZScore_apply, hsd]

/-- On any non-constant layer, the layer-wise Z-scores have unit sample variance. -/
theorem sampleVariance_layerZScore_eq_one_of_exists_ne {L : ℕ} {d : Fin L → ℕ}
    (g : LayeredEuclidean L d) (ℓ : Fin L)
    (hne : ∃ i j : Fin (d ℓ), layerSlice g ℓ i ≠ layerSlice g ℓ j) :
    sampleVariance (layerZScore g ℓ) = 1 := by
  have hvar_pos : 0 < sampleVariance (layerSlice g ℓ) := (sampleVariance_pos_iff _).mpr hne
  have hne_card : (Fintype.card (Fin (d ℓ)) : ℝ) ≠ 0 := by
    have hnonempty : Nonempty (Fin (d ℓ)) := nonempty_of_sampleVariance_pos hvar_pos
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sampleVariance_def, sampleCentralMoment_def, sampleMean_layerZScore_eq_zero]
  have hsq : ∑ i : Fin (d ℓ), (layerZScore g ℓ i - 0) ^ 2 =
      (∑ i : Fin (d ℓ), centerVec (layerSlice g ℓ) i ^ 2) /
        sampleVariance (layerSlice g ℓ) := by
    simp only [sub_zero, layerZScore_apply, div_pow, ← Finset.sum_div, sampleStdDev_sq]
  rw [hsq, div_div, mul_comm, ← div_div]
  have hvar_eq : (∑ i : Fin (d ℓ), centerVec (layerSlice g ℓ) i ^ 2) /
      (Fintype.card (Fin (d ℓ)) : ℝ) = sampleVariance (layerSlice g ℓ) := by
    rw [sampleVariance_def, sampleCentralMoment_eq_sum_centerVec]
  rw [hvar_eq, div_self hvar_pos.ne']

/-- Layer-wise Z-scores are invariant under positive rescaling and uniform shift within a layer. -/
theorem layerZScore_const_mul_pos_add_const {L : ℕ} {d : Fin L → ℕ}
    (g g' : LayeredEuclidean L d) (ℓ : Fin L) {a : ℝ} (ha : 0 < a) (b : ℝ)
    (hrel : ∀ i : Fin (d ℓ), layerSlice g' ℓ i = a * layerSlice g ℓ i + b) :
    layerZScore g' ℓ = layerZScore g ℓ := by
  have hslice : layerSlice g' ℓ = fun i ↦ a * layerSlice g ℓ i + b := funext hrel
  ext i
  simp only [layerZScore_apply, hslice]
  have hcent : centerVec (fun j ↦ a * layerSlice g ℓ j + b) i =
      a * centerVec (layerSlice g ℓ) i := by
    rw [centerVec_add_const, centerVec_const_mul]
  have hsd : sampleStdDev (fun j ↦ a * layerSlice g ℓ j + b) =
      a * sampleStdDev (layerSlice g ℓ) := by
    rw [sampleStdDev_add_const, sampleStdDev_const_mul, abs_of_pos ha]
  rw [hcent, hsd, mul_div_mul_left _ _ ha.ne']

/-! ### Binary mask contraction and inner-product identities -/

/-- Each entry of `thresholdMask z q` is either `0` or `1`. -/
theorem thresholdMask_mem_zero_one {ι : Type*} (z : ι → ℝ) (q : ℝ) (j : ι) :
    thresholdMask z q j = 0 ∨ thresholdMask z q j = 1 := by
  simp only [thresholdMask_apply]
  split_ifs <;> simp

/-- Each entry of `zScoreMask g qp` is either `0` or `1`. -/
theorem zScoreMask_mem_zero_one {L : ℕ} {d : Fin L → ℕ} [Nonempty (Σ ℓ : Fin L, Fin (d ℓ))]
    (g : LayeredEuclidean L d) (qp : ℝ) (p : Σ ℓ : Fin L, Fin (d ℓ)) :
    zScoreMask g qp p = 0 ∨ zScoreMask g qp p = 1 :=
  thresholdMask_mem_zero_one _ _ _

/-- Applying any `{0, 1}`-valued mask contracts the squared Euclidean norm:
`‖applyMask m g‖² ≤ ‖g‖²`. -/
theorem norm_applyMask_sq_le {ι : Type*} [Fintype ι] {m : ι → ℝ}
    (hm : ∀ j, m j = 0 ∨ m j = 1) (g : EuclideanSpace ℝ ι) :
    ‖applyMask m g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [applyMask_apply, Real.norm_eq_abs, sq_abs]
  rcases hm j with h0 | h1
  · simp [h0, sq_nonneg]
  · simp [h1]

/-- Applying any `{0, 1}`-valued mask contracts the Euclidean norm: `‖applyMask m g‖ ≤ ‖g‖`. -/
theorem norm_applyMask_le {ι : Type*} [Fintype ι] {m : ι → ℝ}
    (hm : ∀ j, m j = 0 ∨ m j = 1) (g : EuclideanSpace ℝ ι) :
    ‖applyMask m g‖ ≤ ‖g‖ := by
  have hsq := norm_applyMask_sq_le hm g
  nlinarith [norm_nonneg (applyMask m g), norm_nonneg g]

/-- For any `{0, 1}`-valued mask `m`, `⟪g, applyMask m g⟫ = ‖applyMask m g‖²`. -/
theorem inner_self_applyMask_eq_norm_sq {ι : Type*} [Fintype ι] {m : ι → ℝ}
    (hm : ∀ j, m j = 0 ∨ m j = 1) (g : EuclideanSpace ℝ ι) :
    inner ℝ g (applyMask m g) = ‖applyMask m g‖ ^ 2 := by
  rw [PiLp.inner_apply, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [applyMask_apply, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  rcases hm j with h0 | h1
  · simp [h0]
  · simp [h1, sq]

/-- Z-score gradient filtering contracts the Euclidean norm: `‖g_Ω‖₂ ≤ ‖g‖₂`. -/
theorem norm_zScoreFilter_le {L : ℕ} {d : Fin L → ℕ} [Nonempty (Σ ℓ : Fin L, Fin (d ℓ))]
    (g : LayeredEuclidean L d) (qp : ℝ) :
    ‖zScoreFilter g qp‖ ≤ ‖g‖ :=
  norm_applyMask_le (zScoreMask_mem_zero_one g qp) g

/-- Z-score gradient filtering satisfies `‖g_Ω‖₂² ≤ ‖g‖₂²`. -/
theorem norm_zScoreFilter_sq_le {L : ℕ} {d : Fin L → ℕ} [Nonempty (Σ ℓ : Fin L, Fin (d ℓ))]
    (g : LayeredEuclidean L d) (qp : ℝ) :
    ‖zScoreFilter g qp‖ ^ 2 ≤ ‖g‖ ^ 2 :=
  norm_applyMask_sq_le (zScoreMask_mem_zero_one g qp) g

/-- Inner product of the unfiltered gradient with the Z-score filtered gradient equals
`‖g_Ω‖₂²`. -/
theorem inner_self_zScoreFilter_eq_norm_sq {L : ℕ} {d : Fin L → ℕ}
    [Nonempty (Σ ℓ : Fin L, Fin (d ℓ))] (g : LayeredEuclidean L d) (qp : ℝ) :
    inner ℝ g (zScoreFilter g qp) = ‖zScoreFilter g qp‖ ^ 2 :=
  inner_self_applyMask_eq_norm_sq (zScoreMask_mem_zero_one g qp) g

/-! ### Limiting recovery of SAM and ascent step norm bound -/

/-- When the percentile threshold `q_{Q_p}` lies strictly below every entrywise absolute Z-score,
Z-score filtering retains all coordinates (`g_Ω = g`). -/
theorem zScoreFilter_eq_self_of_lt_abs {L : ℕ} {d : Fin L → ℕ}
    [Nonempty (Σ ℓ : Fin L, Fin (d ℓ))] (g : LayeredEuclidean L d) {qp : ℝ}
    (hlt : ∀ p : Σ ℓ : Fin L, Fin (d ℓ), absZScoreQuantile g qp < |zScoreNorm g p|) :
    zScoreFilter g qp = g := by
  ext p
  rw [zScoreFilter_apply, zScoreMask_apply]
  split_ifs with h
  · ring
  · exact absurd (hlt p) h

/-- When `q_{Q_p} < |Ω(g)_p|` for all coordinates `p`, the ZSharp ascent perturbation coincides
with the standard SAM ascent perturbation. -/
theorem zSharpAscentStep_eq_samAscentStep_of_lt_abs {L : ℕ} {d : Fin L → ℕ}
    [Nonempty (Σ ℓ : Fin L, Fin (d ℓ))] (g : LayeredEuclidean L d) {qp : ℝ} (ρ δ : ℝ)
    (hlt : ∀ p : Σ ℓ : Fin L, Fin (d ℓ), absZScoreQuantile g qp < |zScoreNorm g p|) :
    zSharpAscentStep g qp ρ δ = samAscentStep g ρ δ := by
  have hfilt : zScoreFilter g qp = g := zScoreFilter_eq_self_of_lt_abs g hlt
  rw [zSharpAscentStep_def, samAscentStep_def, hfilt]
  split_ifs with hpos
  · rfl
  · have hzero : ‖g‖ = 0 := le_antisymm (not_lt.mp hpos) (norm_nonneg g)
    have hg0 : g = 0 := norm_eq_zero.mp hzero
    simp [hg0]

/-- For `0 < ρ` and `0 < δ`, the ZSharp ascent perturbation strictly satisfies `‖ε‖₂ < ρ`. -/
theorem norm_zSharpAscentStep_lt {L : ℕ} {d : Fin L → ℕ}
    [Nonempty (Σ ℓ : Fin L, Fin (d ℓ))] (g : LayeredEuclidean L d) (qp : ℝ) {ρ δ : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) :
    ‖zSharpAscentStep g qp ρ δ‖ < ρ := by
  rw [zSharpAscentStep_def]
  split_ifs with hpos
  · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ.le (add_pos hpos hδ).le), div_mul_eq_mul_div,
      div_lt_iff₀ (add_pos hpos hδ)]
    nlinarith
  · have hg_nonneg : 0 ≤ ‖g‖ := norm_nonneg g
    have hnonneg : 0 ≤ ρ / (‖g‖ + δ) := div_nonneg hρ.le (add_pos_of_nonneg_of_pos hg_nonneg hδ).le
    rw [norm_smul, Real.norm_of_nonneg hnonneg, div_mul_eq_mul_div,
      div_lt_iff₀ (add_pos_of_nonneg_of_pos hg_nonneg hδ)]
    nlinarith

end

end Papers.arxiv_2505_02369
