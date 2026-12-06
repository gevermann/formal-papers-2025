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

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2510_19980.PrefixMasking

/-!
# Adaptive Masking Loss (`arXiv:2510.19980v1`)

Formalization of Adaptive Masking Loss (AML) from Section 4.1 (Equations (6)–(10)), Figure 3
(`fig/aml.pdf`), Table 8 (`tab:hyperparam_m`), Appendix A Limitation 1, and Appendix A Limitation 3
of Renzhao Liang, Sizhe Xu, Chenggang Xie, Jingru Chen, Feiyang Ren, Shu Yang, and Takahiro Yabe,
*"Abstain Mask Retain Core: Time Series Prediction by Adaptive Masking Loss with Representation
Consistency"* (`arXiv:2510.19980v1`, `neurips_2025.tex`).

## Main declarations

* `Optimization.uniformMaskMeasure`, `Optimization.iidMaskSamplingMeasure`,
  `Optimization.iidMaskSamplingMeasure_map_eval`, `Optimization.iIndepFun_iidMaskSamplingMeasure`,
  `Optimization.ae_mem_Icc_iidMaskSamplingMeasure`,
  `Optimization.ae_minMaskedError_le_minSampledLoss`,
  `Optimization.iidMaskSamplingMeasure_exists_hit_real`,
  `Optimization.iidMaskSamplingMeasure_optimal_hit_pos`: uniform distribution
  $d(k) = \mathrm{Uniform}\{1, \dots, L\}$, $m$-fold i.i.d. product sampling measure, coordinate
  marginals and mutual independence, almost-sure support in $\{1, \dots, L\}^m$, and exact
  hitting probability $1 - (1 - 1/L)^m$ for exhaustive optima.
* `Optimization.maskedVariant`, `Optimization.maskedVariantLoss`,
  `Optimization.unmaskedVariantLoss`: stochastic prefix-masked input variants
  $\widetilde{X}_{t,s}^{(L)} = \mathcal{M}_{k_s}(X_t^{(L)})$ together with masked and unmasked
  forecasting losses $\ell_s$ and $\ell$.
* `Optimization.exists_optimalMaskVariant`, `Optimization.optimalMaskVariant`,
  `Optimization.optimalMaskVariant_spec`, `Optimization.isMaxOn_lossGain_iff_isMinOn_loss`,
  `Optimization.minSampledLoss`, `Optimization.maxLossGain`,
  `Optimization.maxLossGain_eq_max_sub`, `Optimization.maxLossGain_pos_iff`: existence, canonical
  choice, and variational characterization of the optimal mask variant
  $s^* = \arg\max_s (\ell - \ell_s)$, minimum sampled loss $\ell_{s^*}$, and maximum loss
  reduction gain.
* `Optimization.minMaskedError_le_minSampledLoss`,
  `Optimization.minSampledLoss_eq_minMaskedError_of_surj`,
  `Optimization.maxLossGain_le_unmasked_sub_minMaskedError`,
  `Optimization.minSampledLoss_antitone_extend`, `Optimization.maxLossGain_mono_extend`,
  `Optimization.defaultMaskSampleCount_pos`, `Optimization.four_mul_defaultMaskSampleCount_eq`:
  exhaustive-search lower bound over $\{1, \dots, L\}$, recovery of exhaustive search under
  surjective sampling, monotonicity of optimal loss reduction with respect to sample
  cardinality $m$, and the benchmark ratio $m / L = 12 / 48 = 1 / 4$.
* `Optimization.amlWeight`, `Optimization.amlWeight_nonneg`,
  `Optimization.amlWeight_zero_left`, `Optimization.amlWeight_eq_zero_of_le`,
  `Optimization.amlWeight_eq_zero_iff`, `Optimization.amlWeight_pos_iff`,
  `Optimization.amlWeight_le_one`, `Optimization.amlWeight_mem_Icc`,
  `Optimization.amlWeight_antitone_right`, `Optimization.amlWeight_minSampledLoss_mono_extend`,
  `Optimization.amlWeight_minSampledLoss_eq_zero_of_forall_le`: adaptive regularization weight
  $\beta = \max(0, (\ell - \ell_{s^*}) / \ell)$ (explicitly guarded to `0` when `ℓ ≤ 0`),
  unit-interval bounds, monotonicity under larger loss reductions and larger mask sample counts, and
  deactivation when no sampled prefix mask improves upon the unmasked loss.
* `Optimization.amlLoss`, `Optimization.amlLoss_nonneg`, `Optimization.amlLoss_eq_zero_of_le`,
  `Optimization.amlLoss_self`, `Optimization.amlLoss_eq_zero_iff`,
  `Optimization.amlLoss_pos_iff`, `Optimization.amlLoss_le_normalized_sq_dist`: single-layer
  Adaptive Masking Loss $\mathcal{L}_{\mathrm{AML}}$ and its non-negativity, vanishing, and
  positivity characterizations.
* `Optimization.ThreeStageForecaster`, `Optimization.ThreeStageForecaster.forward`,
  `Optimization.threeStageAmlLoss`, `Optimization.multiLayerAmlLoss`,
  `Optimization.multiLayerAmlLoss_nonneg`, `Optimization.multiLayerAmlLoss_fin_one`,
  `Optimization.multiLayerAmlLoss_fin_three`, `Optimization.exists_threeStageAmlLoss_witness`,
  `Optimization.exists_aml_limitation1_deactivation_witness`: three-stage
  (`Embedding → Backbone → Predictor`) and general $M$-stage AML formulations, specialization to
  $M = 1$ and $M = 3$, and concrete intended-domain active and deactivated witnesses.

## Source correspondence

`neurips_2025.tex` (`arXiv:2510.19980v1`):

* Section 4.1, Equations (6)–(8) (lines 381–391) and Appendix A Limitation 3
  (lines 760–762):
  `Optimization.uniformMaskMeasure`, `Optimization.iidMaskSamplingMeasure`,
  `Optimization.iidMaskSamplingMeasure_map_eval`, `Optimization.iIndepFun_iidMaskSamplingMeasure`,
  `Optimization.ae_mem_Icc_iidMaskSamplingMeasure`,
  `Optimization.iidMaskSamplingMeasure_exists_hit_real`,
  `Optimization.iidMaskSamplingMeasure_optimal_hit_pos`, `Optimization.maskedVariant`,
  `Optimization.maskedVariantLoss`, `Optimization.unmaskedVariantLoss`,
  `Optimization.maskedVariantLoss_eq_unmaskedVariantLoss_of_zero`.
* Section 4.1, Equation (9) (lines 379–380, 393–397) and Appendix Table 8
  (lines 640 & 1374):
  `Optimization.exists_optimalMaskVariant`, `Optimization.optimalMaskVariant`,
  `Optimization.optimalMaskVariant_spec`, `Optimization.isMaxOn_lossGain_iff_isMinOn_loss`,
  `Optimization.minSampledLoss`, `Optimization.maxLossGain`,
  `Optimization.maxLossGain_eq_max_sub`, `Optimization.maxLossGain_pos_iff`,
  `Optimization.minMaskedError_le_minSampledLoss`,
  `Optimization.minSampledLoss_eq_minMaskedError_of_surj`,
  `Optimization.minSampledLoss_antitone_extend`, `Optimization.maxLossGain_mono_extend`.
* Section 4.1, Equation (10) (lines 400–405):
  `Optimization.amlWeight`, `Optimization.amlWeight_mem_Icc`, `Optimization.amlLoss`,
  `Optimization.amlLoss_eq_zero_iff`, `Optimization.amlLoss_pos_iff`,
  `Optimization.amlLoss_le_normalized_sq_dist`.
* Figure 3 (`fig/aml.pdf`, lines 367–372):
  `Optimization.ThreeStageForecaster`, `Optimization.ThreeStageForecaster.forward`,
  `Optimization.threeStageAmlLoss`, `Optimization.threeStageAmlLoss_eq_amlLoss_add`,
  `Optimization.multiLayerAmlLoss`, `Optimization.multiLayerAmlLoss_fin_one`,
  `Optimization.multiLayerAmlLoss_fin_three`, `Optimization.exists_threeStageAmlLoss_witness`.
* Appendix A, Limitation 1 (lines 748–752):
  `Optimization.amlWeight_minSampledLoss_eq_zero_of_forall_le`,
  `Optimization.threeStageAmlLoss_minSampledLoss_eq_zero_of_forall_le`,
  `Optimization.exists_aml_limitation1_deactivation_witness`.
-/

public section

namespace Papers.arxiv_2510_19980.Optimization

open scoped ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace

private lemma frobenius_norm_sq_eq_sum_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [sq]

/-! ### Uniform Mask Distribution `Uniform{1, ..., L}` and Stochastic Mask Sampling -/

/-- Discrete uniform distribution `d(k) = Uniform{1, ..., L}` over valid prefix mask lengths
`{1, ..., L}` for `1 ≤ L`. -/
noncomputable def uniformMaskMeasure {L : ℕ} (_hL : 1 ≤ L) : MeasureTheory.Measure ℕ :=
  MeasureTheory.Measure.uniformOfFinset (Finset.Icc 1 L)

theorem uniformMaskMeasure_def {L : ℕ} (hL : 1 ≤ L) :
    uniformMaskMeasure hL = MeasureTheory.Measure.uniformOfFinset (Finset.Icc 1 L) := by
  unfold uniformMaskMeasure
  rfl

/-- Under `uniformMaskMeasure hL`, each singleton `{k}` has measure `(L : ℝ≥0∞)⁻¹` when
`k ∈ {1, ..., L}` and `0` otherwise. -/
theorem uniformMaskMeasure_apply_singleton {L : ℕ} (hL : 1 ≤ L) (k : ℕ) :
    uniformMaskMeasure hL {k} = if k ∈ Finset.Icc 1 L then (L : ℝ≥0∞)⁻¹ else 0 := by
  rw [uniformMaskMeasure_def, MeasureTheory.Measure.uniformOfFinset_apply_singleton]
  have hcard : (Finset.Icc 1 L).card = L := by simp
  rw [hcard]
  split_ifs <;> rfl

/-- The uniform mask distribution assigns full measure `1` to `{1, ..., L}`. -/
theorem uniformMaskMeasure_Icc {L : ℕ} (hL : 1 ≤ L) :
    uniformMaskMeasure hL (Finset.Icc 1 L : Set ℕ) = 1 := by
  rw [uniformMaskMeasure_def, MeasureTheory.Measure.uniformOfFinset_apply]
  have hcard : (Finset.Icc 1 L).card = L := by simp
  simp only [Finset.mem_coe, Finset.mem_Icc]
  rw [Finset.filter_true_of_mem fun _ hx ↦ Finset.mem_Icc.mp hx, hcard]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top L)

/-- For `1 ≤ L`, `uniformMaskMeasure hL` is a probability measure on `ℕ`. -/
scoped instance instIsProbabilityMeasure_uniformMaskMeasure {L : ℕ} (hL : 1 ≤ L) :
    MeasureTheory.IsProbabilityMeasure (uniformMaskMeasure hL) := by
  refine ⟨?_⟩
  rw [uniformMaskMeasure_def, MeasureTheory.Measure.uniformOfFinset_apply]
  have hcard : (Finset.Icc 1 L).card = L := by simp
  simp only [Set.mem_univ, Finset.filter_true, hcard]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top L)

/-- Product probability law of `m` independent draws `{k_s}_{s=1}^m` from
`d(k) = Uniform{1, ..., L}`. -/
noncomputable def iidMaskSamplingMeasure (m : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    MeasureTheory.Measure (Fin m → ℕ) :=
  MeasureTheory.Measure.pi fun _ ↦ uniformMaskMeasure hL

theorem iidMaskSamplingMeasure_def (m : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    iidMaskSamplingMeasure m hL = MeasureTheory.Measure.pi fun _ ↦ uniformMaskMeasure hL := by
  unfold iidMaskSamplingMeasure
  rfl

/-- For `1 ≤ L`, `iidMaskSamplingMeasure m hL` is a probability measure on `Fin m → ℕ`. -/
scoped instance instIsProbabilityMeasure_iidMaskSamplingMeasure (m : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    MeasureTheory.IsProbabilityMeasure (iidMaskSamplingMeasure m hL) := by
  rw [iidMaskSamplingMeasure_def]
  infer_instance

/-- Every coordinate `k ↦ k s` under `iidMaskSamplingMeasure m hL` has marginal distribution
`uniformMaskMeasure hL` (`Uniform{1, ..., L}`). -/
theorem iidMaskSamplingMeasure_map_eval (m : ℕ) {L : ℕ} (hL : 1 ≤ L) (s : Fin m) :
    (iidMaskSamplingMeasure m hL).map (fun k : Fin m → ℕ ↦ k s) = uniformMaskMeasure hL := by
  rw [iidMaskSamplingMeasure_def, MeasureTheory.Measure.pi_map_eval]
  simp [MeasureTheory.measure_univ]

/-- The `m` sampled mask indices `k ↦ k s` (`s : Fin m`) are mutually independent under
`iidMaskSamplingMeasure m hL`. -/
theorem iIndepFun_iidMaskSamplingMeasure (m : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    ProbabilityTheory.iIndepFun (fun (s : Fin m) (k : Fin m → ℕ) ↦ k s)
      (iidMaskSamplingMeasure m hL) := by
  rw [iidMaskSamplingMeasure_def]
  exact ProbabilityTheory.iIndepFun_pi (X := fun _ (x : ℕ) ↦ x) fun _ ↦ aemeasurable_id

/-- The `m`-fold i.i.d. uniform mask distribution concentrates all probability mass `1` on
tuples `k : Fin m → ℕ` whose entries lie in `{1, ..., L}`. -/
theorem iidMaskSamplingMeasure_pi_Icc (m : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    iidMaskSamplingMeasure m hL {k : Fin m → ℕ | ∀ s : Fin m, k s ∈ Finset.Icc 1 L} = 1 := by
  have hset :
      {k : Fin m → ℕ | ∀ s : Fin m, k s ∈ Finset.Icc 1 L} =
        Set.univ.pi fun _ : Fin m ↦ (Finset.Icc 1 L : Set ℕ) := by
    ext k
    exact ⟨fun hk s _ ↦ hk s, fun hk s ↦ hk s (Set.mem_univ s)⟩
  rw [iidMaskSamplingMeasure_def, hset, MeasureTheory.Measure.pi_pi, Finset.prod_const,
    Finset.card_fin, uniformMaskMeasure_Icc hL, one_pow]

/-- Almost surely under `iidMaskSamplingMeasure m hL`, every sampled mask length satisfies
`k s ∈ Finset.Icc 1 L`. -/
theorem ae_mem_Icc_iidMaskSamplingMeasure (m : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    ∀ᵐ k ∂(iidMaskSamplingMeasure m hL), ∀ s : Fin m, k s ∈ Finset.Icc 1 L := by
  rw [MeasureTheory.ae_iff]
  have hmeas :
      MeasurableSet {k : Fin m → ℕ | ∀ s : Fin m, k s ∈ Finset.Icc 1 L} := by
    have hset :
        {k : Fin m → ℕ | ∀ s : Fin m, k s ∈ Finset.Icc 1 L} =
          Set.univ.pi fun _ : Fin m ↦ (Finset.Icc 1 L : Set ℕ) := by
      ext k
      exact ⟨fun hk s _ ↦ hk s, fun hk s ↦ hk s (Set.mem_univ s)⟩
    rw [hset]
    exact MeasurableSet.univ_pi fun _ ↦ (Finset.Icc 1 L).measurableSet
  rw [show {a : Fin m → ℕ | ¬ ∀ s : Fin m, a s ∈ Finset.Icc 1 L} =
      ({k : Fin m → ℕ | ∀ s : Fin m, k s ∈ Finset.Icc 1 L}ᶜ) from rfl,
    MeasureTheory.prob_compl_eq_zero_iff hmeas]
  exact iidMaskSamplingMeasure_pi_Icc m hL

/-- Each valid mask tuple `k : Fin m → ℕ` with `∀ s, k s ∈ {1, ..., L}` occurs with exact
i.i.d. probability `(L ^ m)⁻¹`. -/
theorem iidMaskSamplingMeasure_singleton_of_mem {m L : ℕ} (hL : 1 ≤ L) {k : Fin m → ℕ}
    (hk : ∀ s : Fin m, k s ∈ Finset.Icc 1 L) :
    iidMaskSamplingMeasure m hL {k} = ((L : ℝ≥0∞) ^ m)⁻¹ := by
  have hset : ({k} : Set (Fin m → ℕ)) = Set.univ.pi fun s : Fin m ↦ ({k s} : Set ℕ) := by
    ext x
    simp [funext_iff]
  rw [iidMaskSamplingMeasure_def, hset, MeasureTheory.Measure.pi_pi]
  have hprod :
      ∏ s : Fin m, uniformMaskMeasure hL {k s} = ∏ _s : Fin m, (L : ℝ≥0∞)⁻¹ := by
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [uniformMaskMeasure_apply_singleton hL (k s)]
    simp [hk s]
  rw [hprod, Finset.prod_const, Finset.card_fin, ENNReal.inv_pow]

/-- `s`-th stochastically masked input variant `prefixMask (k s) X` generated from a tuple of
sampled prefix mask lengths `k : Fin m → ℕ`. -/
def maskedVariant {m L D : ℕ} (k : Fin m → ℕ) (X : Matrix (Fin L) (Fin D) ℝ) (s : Fin m) :
    Matrix (Fin L) (Fin D) ℝ :=
  prefixMask (k s) X

theorem maskedVariant_def {m L D : ℕ} (k : Fin m → ℕ) (X : Matrix (Fin L) (Fin D) ℝ)
    (s : Fin m) :
    maskedVariant k X s = prefixMask (k s) X := by
  unfold maskedVariant
  rfl

@[simp, grind =]
theorem maskedVariant_apply {m L D : ℕ} (k : Fin m → ℕ) (X : Matrix (Fin L) (Fin D) ℝ)
    (s : Fin m) (i : Fin L) (j : Fin D) :
    maskedVariant k X s i j = if (i : ℕ) < k s then 0 else X i j := by
  rw [maskedVariant_def, prefixMask_apply]

/-- Masking `k s ≥ L` timesteps annihilates the `s`-th masked input variant. -/
theorem maskedVariant_eq_zero_of_le {m L D : ℕ} {k : Fin m → ℕ} {s : Fin m}
    (hk : L ≤ k s) (X : Matrix (Fin L) (Fin D) ℝ) :
    maskedVariant k X s = 0 := by
  rw [maskedVariant_def, prefixMask_eq_zero_of_le hk]

/-- Prediction loss `loss (f (maskedVariant k X s)) Y` evaluated on the `s`-th masked variant. -/
def maskedVariantLoss {m L H D : ℕ}
    (loss : Matrix (Fin H) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ → ℝ)
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (k : Fin m → ℕ) (X : Matrix (Fin L) (Fin D) ℝ) (Y : Matrix (Fin H) (Fin D) ℝ)
    (s : Fin m) : ℝ :=
  loss (f (maskedVariant k X s)) Y

theorem maskedVariantLoss_def {m L H D : ℕ}
    (loss : Matrix (Fin H) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ → ℝ)
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (k : Fin m → ℕ) (X : Matrix (Fin L) (Fin D) ℝ) (Y : Matrix (Fin H) (Fin D) ℝ)
    (s : Fin m) :
    maskedVariantLoss loss f k X Y s = loss (f (maskedVariant k X s)) Y := by
  unfold maskedVariantLoss
  rfl

/-- Prediction loss `loss (f X) Y` evaluated on the unmasked original input matrix `X`. -/
def unmaskedVariantLoss {L H D : ℕ}
    (loss : Matrix (Fin H) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ → ℝ)
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (X : Matrix (Fin L) (Fin D) ℝ) (Y : Matrix (Fin H) (Fin D) ℝ) : ℝ :=
  loss (f X) Y

theorem unmaskedVariantLoss_def {L H D : ℕ}
    (loss : Matrix (Fin H) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ → ℝ)
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (X : Matrix (Fin L) (Fin D) ℝ) (Y : Matrix (Fin H) (Fin D) ℝ) :
    unmaskedVariantLoss loss f X Y = loss (f X) Y := by
  unfold unmaskedVariantLoss
  rfl

/-- When a sampled mask index vanishes (`k s = 0`), the masked variant loss equals the unmasked
prediction loss. -/
theorem maskedVariantLoss_eq_unmaskedVariantLoss_of_zero {m L H D : ℕ}
    (loss : Matrix (Fin H) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ → ℝ)
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    {k : Fin m → ℕ} {s : Fin m} (hk : k s = 0)
    (X : Matrix (Fin L) (Fin D) ℝ) (Y : Matrix (Fin H) (Fin D) ℝ) :
    maskedVariantLoss loss f k X Y s = unmaskedVariantLoss loss f X Y := by
  rw [maskedVariantLoss_def, maskedVariant_def, hk, prefixMask_zero_steps,
    unmaskedVariantLoss_def]

/-! ### Optimal Mask Variant Selection and Sample-Cardinality Monotonicity -/

/-- For any positive sample count `0 < m`, there exists an optimal mask index `sStar : Fin m`
maximizing the loss reduction `ℓ - ℓs s` over `Fin m`. -/
theorem exists_optimalMaskVariant {m : ℕ} (hm : 0 < m) (ℓ : ℝ) (ℓs : Fin m → ℝ) :
    ∃ sStar : Fin m, IsMaxOn (fun s ↦ ℓ - ℓs s) (Finset.univ : Finset (Fin m)) sStar := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨sStar, _, hsStar⟩ := (Finset.univ : Finset (Fin m)).exists_max_image
    (fun s ↦ ℓ - ℓs s) hne
  exact ⟨sStar, fun s hs ↦ hsStar s hs⟩

/-- Maximizing the loss gain `ℓ - ℓs s` over `Fin m` is equivalent to minimizing the masked
prediction loss `ℓs s`. -/
theorem isMaxOn_lossGain_iff_isMinOn_loss {m : ℕ} (ℓ : ℝ) (ℓs : Fin m → ℝ) (sStar : Fin m) :
    IsMaxOn (fun s ↦ ℓ - ℓs s) (Finset.univ : Finset (Fin m)) sStar ↔
      IsMinOn ℓs (Finset.univ : Finset (Fin m)) sStar := by
  simp only [IsMaxOn, IsMinOn, IsMaxFilter, IsMinFilter, Filter.eventually_principal,
    Finset.mem_coe, Finset.mem_univ, forall_true_left, sub_le_sub_iff_left]

/-- Minimum sampled prediction loss across `m` stochastic mask candidates (`0 < m`). -/
noncomputable def minSampledLoss {m : ℕ} (hm : 0 < m) (ℓs : Fin m → ℝ) : ℝ :=
  (Finset.univ.image ℓs).min' ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩).image ℓs)

theorem minSampledLoss_def {m : ℕ} (hm : 0 < m) (ℓs : Fin m → ℝ) :
    minSampledLoss hm ℓs =
      (Finset.univ.image ℓs).min' ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩).image ℓs) := by
  unfold minSampledLoss
  rfl

theorem minSampledLoss_le {m : ℕ} (hm : 0 < m) (ℓs : Fin m → ℝ) (s : Fin m) :
    minSampledLoss hm ℓs ≤ ℓs s :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem ℓs (Finset.mem_univ s))

theorem exists_eq_minSampledLoss {m : ℕ} (hm : 0 < m) (ℓs : Fin m → ℝ) :
    ∃ sStar : Fin m, ℓs sStar = minSampledLoss hm ℓs := by
  have hmem := Finset.min'_mem (Finset.univ.image ℓs)
    ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩).image ℓs)
  obtain ⟨sStar, _, hsStar⟩ := Finset.mem_image.mp hmem
  exact ⟨sStar, hsStar⟩

/-- A sample index `sStar` attains `minSampledLoss hm ℓs` if and only if it minimizes `ℓs` over
all sampled candidates. -/
theorem eq_minSampledLoss_iff_isMinOn {m : ℕ} (hm : 0 < m) (ℓs : Fin m → ℝ) (sStar : Fin m) :
    ℓs sStar = minSampledLoss hm ℓs ↔ IsMinOn ℓs (Finset.univ : Finset (Fin m)) sStar := by
  constructor
  · intro hEq s _
    rw [hEq]
    exact minSampledLoss_le hm ℓs s
  · intro hmin
    obtain ⟨s₀, hs₀⟩ := exists_eq_minSampledLoss hm ℓs
    exact le_antisymm (hs₀ ▸ hmin (Finset.mem_univ s₀)) (minSampledLoss_le hm ℓs sStar)

/-- Canonical optimal sampled mask variant index `s* = argmax_s (ℓ - ℓs s)` for `0 < m`. -/
noncomputable def optimalMaskVariant {m : ℕ} (hm : 0 < m) (ℓ : ℝ) (ℓs : Fin m → ℝ) :
    Fin m :=
  Classical.choose (exists_optimalMaskVariant hm ℓ ℓs)

theorem optimalMaskVariant_def {m : ℕ} (hm : 0 < m) (ℓ : ℝ) (ℓs : Fin m → ℝ) :
    optimalMaskVariant hm ℓ ℓs = Classical.choose (exists_optimalMaskVariant hm ℓ ℓs) := by
  unfold optimalMaskVariant
  rfl

theorem optimalMaskVariant_spec {m : ℕ} (hm : 0 < m) (ℓ : ℝ) (ℓs : Fin m → ℝ) :
    IsMaxOn (fun s ↦ ℓ - ℓs s) (Finset.univ : Finset (Fin m))
      (optimalMaskVariant hm ℓ ℓs) :=
  Classical.choose_spec (exists_optimalMaskVariant hm ℓ ℓs)

theorem maskedVariantLoss_optimalMaskVariant {m : ℕ} (hm : 0 < m) (ℓ : ℝ) (ℓs : Fin m → ℝ) :
    ℓs (optimalMaskVariant hm ℓ ℓs) = minSampledLoss hm ℓs :=
  (eq_minSampledLoss_iff_isMinOn hm ℓs (optimalMaskVariant hm ℓ ℓs)).mpr
    ((isMaxOn_lossGain_iff_isMinOn_loss ℓ ℓs (optimalMaskVariant hm ℓ ℓs)).mp
      (optimalMaskVariant_spec hm ℓ ℓs))

/-- If every sampled variant incurs non-negative loss, then `minSampledLoss` is non-negative. -/
theorem minSampledLoss_nonneg {m : ℕ} (hm : 0 < m) {ℓs : Fin m → ℝ}
    (hnonneg : ∀ s : Fin m, 0 ≤ ℓs s) :
    0 ≤ minSampledLoss hm ℓs := by
  obtain ⟨sStar, hsStar⟩ := exists_eq_minSampledLoss hm ℓs
  exact hsStar ▸ hnonneg sStar

/-- Maximum loss reduction gain `ℓ - minSampledLoss hm ℓs` across `m` sampled mask variants. -/
noncomputable def maxLossGain {m : ℕ} (hm : 0 < m) (ℓ : ℝ) (ℓs : Fin m → ℝ) : ℝ :=
  ℓ - minSampledLoss hm ℓs

theorem maxLossGain_def {m : ℕ} (hm : 0 < m) (ℓ : ℝ) (ℓs : Fin m → ℝ) :
    maxLossGain hm ℓ ℓs = ℓ - minSampledLoss hm ℓs := by
  unfold maxLossGain
  rfl

theorem sub_le_maxLossGain {m : ℕ} (hm : 0 < m) (ℓ : ℝ) (ℓs : Fin m → ℝ) (s : Fin m) :
    ℓ - ℓs s ≤ maxLossGain hm ℓ ℓs :=
  sub_le_sub_left (minSampledLoss_le hm ℓs s) ℓ

theorem maxLossGain_eq_max_sub {m : ℕ} (hm : 0 < m) (ℓ : ℝ) (ℓs : Fin m → ℝ) :
    maxLossGain hm ℓ ℓs =
      (Finset.univ.image (fun s ↦ ℓ - ℓs s)).max'
        ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩).image _) := by
  rw [maxLossGain_def]
  apply le_antisymm
  · obtain ⟨sStar, hsStar⟩ := exists_eq_minSampledLoss hm ℓs
    rw [← hsStar]
    exact Finset.le_max' _ _
      (Finset.mem_image_of_mem (fun s ↦ ℓ - ℓs s) (Finset.mem_univ sStar))
  · refine Finset.max'_le _ _ _ ?_
    rintro y hy
    rcases Finset.mem_image.mp hy with ⟨s, _, rfl⟩
    exact sub_le_sub_left (minSampledLoss_le hm ℓs s) ℓ

/-- Any optimal variant `sStar` maximizing `ℓ - ℓs s` achieves
`maxLossGain hm ℓ ℓs = ℓ - ℓs sStar`. -/
theorem maxLossGain_eq_sub_of_isMaxOn {m : ℕ} (hm : 0 < m) (ℓ : ℝ) (ℓs : Fin m → ℝ)
    {sStar : Fin m} (hsStar : IsMaxOn (fun s ↦ ℓ - ℓs s) (Finset.univ : Finset (Fin m)) sStar) :
    maxLossGain hm ℓ ℓs = ℓ - ℓs sStar := by
  have hmin : ℓs sStar = minSampledLoss hm ℓs :=
    (eq_minSampledLoss_iff_isMinOn hm ℓs sStar).mpr
      ((isMaxOn_lossGain_iff_isMinOn_loss ℓ ℓs sStar).mp hsStar)
  rw [maxLossGain_def, hmin]

theorem maxLossGain_pos_iff {m : ℕ} (hm : 0 < m) (ℓ : ℝ) (ℓs : Fin m → ℝ) :
    0 < maxLossGain hm ℓ ℓs ↔ ∃ s : Fin m, ℓs s < ℓ := by
  rw [maxLossGain_def, sub_pos]
  constructor
  · intro hlt
    obtain ⟨sStar, hsStar⟩ := exists_eq_minSampledLoss hm ℓs
    exact ⟨sStar, hsStar ▸ hlt⟩
  · rintro ⟨s, hs⟩
    exact lt_of_le_of_lt (minSampledLoss_le hm ℓs s) hs

theorem maxLossGain_nonpos_iff {m : ℕ} (hm : 0 < m) (ℓ : ℝ) (ℓs : Fin m → ℝ) :
    maxLossGain hm ℓ ℓs ≤ 0 ↔ ∀ s : Fin m, ℓ ≤ ℓs s := by
  rw [← not_lt, maxLossGain_pos_iff]
  push Not
  rfl

/-- Exhaustive-search lower bound: when all sampled mask indices lie in `{1, ..., L}`, the
minimum sampled loss is bounded below by the exhaustive minimum masked error over `{1, ..., L}`. -/
theorem minMaskedError_le_minSampledLoss {m L H D : ℕ} (hL : 1 ≤ L) (hm : 0 < m)
    (loss : Matrix (Fin H) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ → ℝ)
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (k : Fin m → ℕ) (hk : ∀ s : Fin m, k s ∈ Finset.Icc 1 L)
    (X : Matrix (Fin L) (Fin D) ℝ) (Y : Matrix (Fin H) (Fin D) ℝ) :
    minMaskedError hL (fun idx ↦ loss (f (prefixMask idx X)) Y) ≤
      minSampledLoss hm (maskedVariantLoss loss f k X Y) := by
  obtain ⟨sStar, hsStar⟩ := exists_eq_minSampledLoss hm (maskedVariantLoss loss f k X Y)
  rw [← hsStar, maskedVariantLoss_def, maskedVariant_def]
  exact minMaskedError_le hL (fun idx ↦ loss (f (prefixMask idx X)) Y) (hk sStar)

/-- Exact recovery of exhaustive search: when the sampled mask indices cover `{1, ..., L}`
surjectively, the minimum sampled loss equals the exhaustive minimum masked error. -/
theorem minSampledLoss_eq_minMaskedError_of_surj {m L H D : ℕ} (hL : 1 ≤ L) (hm : 0 < m)
    (loss : Matrix (Fin H) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ → ℝ)
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (k : Fin m → ℕ) (hk : ∀ s : Fin m, k s ∈ Finset.Icc 1 L)
    (hsurj : ∀ idx ∈ Finset.Icc 1 L, ∃ s : Fin m, k s = idx)
    (X : Matrix (Fin L) (Fin D) ℝ) (Y : Matrix (Fin H) (Fin D) ℝ) :
    minSampledLoss hm (maskedVariantLoss loss f k X Y) =
      minMaskedError hL (fun idx ↦ loss (f (prefixMask idx X)) Y) := by
  apply le_antisymm
  · obtain ⟨idxStar, hidxStar, hEq⟩ :=
      exists_eq_minMaskedError hL (fun idx ↦ loss (f (prefixMask idx X)) Y)
    obtain ⟨s, hs⟩ := hsurj idxStar hidxStar
    have hle := minSampledLoss_le hm (maskedVariantLoss loss f k X Y) s
    rw [maskedVariantLoss_def, maskedVariant_def, hs, hEq] at hle
    exact hle
  · exact minMaskedError_le_minSampledLoss hL hm loss f k hk X Y

/-- Sample-cardinality monotonicity of minimum sampled loss: extending a mask sample from `m₁` to
`m₂` (`m₁ ≤ m₂`) monotonically decreases the minimum sampled loss. -/
theorem minSampledLoss_antitone_extend {m₁ m₂ L H D : ℕ} (hm₁ : 0 < m₁) (h₁₂ : m₁ ≤ m₂)
    (loss : Matrix (Fin H) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ → ℝ)
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (k₁ : Fin m₁ → ℕ) (k₂ : Fin m₂ → ℕ)
    (hk : ∀ s : Fin m₁, k₂ (Fin.castLE h₁₂ s) = k₁ s)
    (X : Matrix (Fin L) (Fin D) ℝ) (Y : Matrix (Fin H) (Fin D) ℝ) :
    minSampledLoss (lt_of_lt_of_le hm₁ h₁₂) (maskedVariantLoss loss f k₂ X Y) ≤
      minSampledLoss hm₁ (maskedVariantLoss loss f k₁ X Y) := by
  obtain ⟨sStar, hsStar⟩ := exists_eq_minSampledLoss hm₁ (maskedVariantLoss loss f k₁ X Y)
  have hle := minSampledLoss_le (lt_of_lt_of_le hm₁ h₁₂)
    (maskedVariantLoss loss f k₂ X Y) (Fin.castLE h₁₂ sStar)
  rw [maskedVariantLoss_def, maskedVariant_def, hk sStar, ← maskedVariant_def k₁ X sStar,
    ← maskedVariantLoss_def loss f k₁ X Y sStar, hsStar] at hle
  exact hle

/-- Sample-cardinality monotonicity of maximum loss gain: extending a mask sample from `m₁` to
`m₂` (`m₁ ≤ m₂`) monotonically increases the maximum loss reduction gain. -/
theorem maxLossGain_mono_extend {m₁ m₂ L H D : ℕ} (hm₁ : 0 < m₁) (h₁₂ : m₁ ≤ m₂)
    (loss : Matrix (Fin H) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ → ℝ)
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (k₁ : Fin m₁ → ℕ) (k₂ : Fin m₂ → ℕ)
    (hk : ∀ s : Fin m₁, k₂ (Fin.castLE h₁₂ s) = k₁ s)
    (ℓ : ℝ) (X : Matrix (Fin L) (Fin D) ℝ) (Y : Matrix (Fin H) (Fin D) ℝ) :
    maxLossGain hm₁ ℓ (maskedVariantLoss loss f k₁ X Y) ≤
      maxLossGain (lt_of_lt_of_le hm₁ h₁₂) ℓ (maskedVariantLoss loss f k₂ X Y) := by
  rw [maxLossGain_def, maxLossGain_def]
  exact sub_le_sub_left (minSampledLoss_antitone_extend hm₁ h₁₂ loss f k₁ k₂ hk X Y) ℓ

/-- Exhaustive-search upper bound on maximum loss gain: when all sampled mask indices lie in
`{1, ..., L}`, the maximum sampled loss gain is at most the exhaustive gain
`unmaskedVariantLoss loss f X Y - minMaskedError hL ...`. -/
theorem maxLossGain_le_unmasked_sub_minMaskedError {m L H D : ℕ} (hL : 1 ≤ L) (hm : 0 < m)
    (loss : Matrix (Fin H) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ → ℝ)
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (k : Fin m → ℕ) (hk : ∀ s : Fin m, k s ∈ Finset.Icc 1 L)
    (X : Matrix (Fin L) (Fin D) ℝ) (Y : Matrix (Fin H) (Fin D) ℝ) :
    maxLossGain hm (unmaskedVariantLoss loss f X Y) (maskedVariantLoss loss f k X Y) ≤
      unmaskedVariantLoss loss f X Y -
        minMaskedError hL (fun idx ↦ loss (f (prefixMask idx X)) Y) := by
  rw [maxLossGain_def]
  exact sub_le_sub_left (minMaskedError_le_minSampledLoss hL hm loss f k hk X Y) _

/-- Almost surely under the `m`-fold i.i.d. uniform mask sampling law `iidMaskSamplingMeasure m hL`,
the minimum sampled loss is bounded below by the exhaustive minimum masked error over
`{1, ..., L}`. -/
theorem ae_minMaskedError_le_minSampledLoss {m L H D : ℕ} (hL : 1 ≤ L) (hm : 0 < m)
    (loss : Matrix (Fin H) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ → ℝ)
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (X : Matrix (Fin L) (Fin D) ℝ) (Y : Matrix (Fin H) (Fin D) ℝ) :
    ∀ᵐ k ∂(iidMaskSamplingMeasure m hL),
      minMaskedError hL (fun idx ↦ loss (f (prefixMask idx X)) Y) ≤
        minSampledLoss hm (maskedVariantLoss loss f k X Y) :=
  (ae_mem_Icc_iidMaskSamplingMeasure m hL).mono fun k hk ↦
    minMaskedError_le_minSampledLoss hL hm loss f k hk X Y

/-- Almost surely under the `m`-fold i.i.d. uniform mask sampling law `iidMaskSamplingMeasure m hL`,
the maximum sampled loss gain is bounded above by the exhaustive optimal gain over
`{1, ..., L}`. -/
theorem ae_maxLossGain_le_unmasked_sub_minMaskedError {m L H D : ℕ} (hL : 1 ≤ L) (hm : 0 < m)
    (loss : Matrix (Fin H) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ → ℝ)
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (X : Matrix (Fin L) (Fin D) ℝ) (Y : Matrix (Fin H) (Fin D) ℝ) :
    ∀ᵐ k ∂(iidMaskSamplingMeasure m hL),
      maxLossGain hm (unmaskedVariantLoss loss f X Y) (maskedVariantLoss loss f k X Y) ≤
        unmaskedVariantLoss loss f X Y -
          minMaskedError hL (fun idx ↦ loss (f (prefixMask idx X)) Y) :=
  (ae_mem_Icc_iidMaskSamplingMeasure m hL).mono fun k hk ↦
    maxLossGain_le_unmasked_sub_minMaskedError hL hm loss f k hk X Y

/-- Under `m` independent draws from `Uniform{1, ..., L}`, the probability of missing a target
mask length `idx ∈ {1, ..., L}` on all `m` draws equals `(1 - (L : ℝ≥0∞)⁻¹) ^ m`. -/
theorem iidMaskSamplingMeasure_not_hit (m : ℕ) {L : ℕ} (hL : 1 ≤ L) {idx : ℕ}
    (hidx : idx ∈ Finset.Icc 1 L) :
    iidMaskSamplingMeasure m hL {k : Fin m → ℕ | ∀ s : Fin m, k s ≠ idx} =
      (1 - (L : ℝ≥0∞)⁻¹) ^ m := by
  have hset :
      {k : Fin m → ℕ | ∀ s : Fin m, k s ≠ idx} =
        Set.univ.pi fun _ : Fin m ↦ ({idx}ᶜ : Set ℕ) := by
    ext k
    simp
  rw [iidMaskSamplingMeasure_def, hset, MeasureTheory.Measure.pi_pi]
  have hcomp : uniformMaskMeasure hL ({idx}ᶜ : Set ℕ) = 1 - (L : ℝ≥0∞)⁻¹ := by
    rw [MeasureTheory.measure_compl (measurableSet_singleton idx)
      (MeasureTheory.measure_ne_top _ _), MeasureTheory.measure_univ,
      uniformMaskMeasure_apply_singleton hL idx]
    simp [hidx]
  simp_rw [hcomp]
  rw [Finset.prod_const, Finset.card_fin]

/-- Under `m` independent draws from `Uniform{1, ..., L}`, the probability of hitting a target
mask length `idx ∈ {1, ..., L}` at least once equals `1 - (1 - (L : ℝ)⁻¹) ^ m`. -/
theorem iidMaskSamplingMeasure_exists_hit_real (m : ℕ) {L : ℕ} (hL : 1 ≤ L) {idx : ℕ}
    (hidx : idx ∈ Finset.Icc 1 L) :
    (iidMaskSamplingMeasure m hL).real {k : Fin m → ℕ | ∃ s : Fin m, k s = idx} =
      1 - (1 - (L : ℝ)⁻¹) ^ m := by
  have hmeas : MeasurableSet {k : Fin m → ℕ | ∀ s : Fin m, k s ≠ idx} := by
    have hset :
        {k : Fin m → ℕ | ∀ s : Fin m, k s ≠ idx} =
          Set.univ.pi fun _ : Fin m ↦ ({idx}ᶜ : Set ℕ) := by
      ext k
      simp
    rw [hset]
    exact MeasurableSet.univ_pi fun _ ↦ (measurableSet_singleton idx).compl
  have hcompl :
      {k : Fin m → ℕ | ∃ s : Fin m, k s = idx} =
        {k : Fin m → ℕ | ∀ s : Fin m, k s ≠ idx}ᶜ := by
    ext k
    simp
  rw [hcompl, MeasureTheory.measureReal_compl hmeas, MeasureTheory.measureReal_def,
    MeasureTheory.measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one,
    iidMaskSamplingMeasure_not_hit m hL hidx]
  have hL_ge_one : (1 : ℝ≥0∞) ≤ (L : ℝ≥0∞) := by exact_mod_cast hL
  have hinv_le : (L : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hL_ge_one
  rw [ENNReal.toReal_pow, ENNReal.toReal_sub_of_le hinv_le ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- For any positive sample count `0 < m` and target mask length `idx ∈ {1, ..., L}`, `idx` is
sampled at least once with strictly positive probability under `iidMaskSamplingMeasure m hL`. -/
theorem iidMaskSamplingMeasure_exists_hit_pos {m L : ℕ} (hm : 0 < m) (hL : 1 ≤ L) {idx : ℕ}
    (hidx : idx ∈ Finset.Icc 1 L) :
    0 < (iidMaskSamplingMeasure m hL).real {k : Fin m → ℕ | ∃ s : Fin m, k s = idx} := by
  rw [iidMaskSamplingMeasure_exists_hit_real m hL hidx]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL_ge_one : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hinv_pos : 0 < (L : ℝ)⁻¹ := inv_pos.mpr hL_pos
  have hinv_le : (L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL_ge_one
  have hbase_nonneg : 0 ≤ 1 - (L : ℝ)⁻¹ := sub_nonneg.mpr hinv_le
  have hbase_lt : 1 - (L : ℝ)⁻¹ < 1 := sub_lt_self 1 hinv_pos
  have hpow_lt : (1 - (L : ℝ)⁻¹) ^ m < 1 := pow_lt_one₀ hbase_nonneg hbase_lt hm.ne'
  linarith

/-- For any positive sample count `0 < m` and `1 ≤ L`, the `m`-fold i.i.d. uniform mask sampling
law assigns strictly positive probability to valid tuples `k` achieving exact recovery of the
exhaustive minimum masked error `minSampledLoss = minMaskedError`. -/
theorem iidMaskSamplingMeasure_optimal_hit_pos {m L H D : ℕ} (hm : 0 < m) (hL : 1 ≤ L)
    (loss : Matrix (Fin H) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ → ℝ)
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (X : Matrix (Fin L) (Fin D) ℝ) (Y : Matrix (Fin H) (Fin D) ℝ) :
    0 < (iidMaskSamplingMeasure m hL).real
      {k : Fin m → ℕ |
        (∀ s : Fin m, k s ∈ Finset.Icc 1 L) ∧
        minSampledLoss hm (maskedVariantLoss loss f k X Y) =
          minMaskedError hL (fun idx ↦ loss (f (prefixMask idx X)) Y)} := by
  let E : ℕ → ℝ := fun idx ↦ loss (f (prefixMask idx X)) Y
  obtain ⟨kStar, hkStar_mem, hkStar_eq⟩ := exists_eq_minMaskedError hL E
  let A : Set (Fin m → ℕ) := {k : Fin m → ℕ | ∃ s : Fin m, k s = kStar}
  let B : Set (Fin m → ℕ) := {k : Fin m → ℕ | ∀ s : Fin m, k s ∈ Finset.Icc 1 L}
  let T : Set (Fin m → ℕ) :=
    {k : Fin m → ℕ |
      (∀ s : Fin m, k s ∈ Finset.Icc 1 L) ∧
      minSampledLoss hm (maskedVariantLoss loss f k X Y) = minMaskedError hL E}
  have hsub : A ∩ B ⊆ T := by
    rintro k ⟨⟨s, hs⟩, hkB⟩
    refine ⟨hkB, le_antisymm ?_ (minMaskedError_le_minSampledLoss hL hm loss f k hkB X Y)⟩
    have hle := minSampledLoss_le hm (maskedVariantLoss loss f k X Y) s
    rw [maskedVariantLoss_def, maskedVariant_def, hs] at hle
    exact hle.trans_eq hkStar_eq
  have hB_meas : MeasurableSet B := by
    have hset : B = Set.univ.pi fun _ : Fin m ↦ (Finset.Icc 1 L : Set ℕ) := by
      ext k
      exact ⟨fun hk s _ ↦ hk s, fun hk s ↦ hk s (Set.mem_univ s)⟩
    rw [hset]
    exact MeasurableSet.univ_pi fun _ ↦ (Finset.Icc 1 L).measurableSet
  have hAB_eq : (iidMaskSamplingMeasure m hL) (A ∩ B) = (iidMaskSamplingMeasure m hL) A := by
    have hB_one : (iidMaskSamplingMeasure m hL) B = 1 := iidMaskSamplingMeasure_pi_Icc m hL
    have hBc_zero : (iidMaskSamplingMeasure m hL) Bᶜ = 0 :=
      (MeasureTheory.prob_compl_eq_zero_iff hB_meas).mpr hB_one
    refine le_antisymm (MeasureTheory.measure_mono Set.inter_subset_left) ?_
    have hle : (iidMaskSamplingMeasure m hL) A ≤
        (iidMaskSamplingMeasure m hL) (A ∩ B) + (iidMaskSamplingMeasure m hL) Bᶜ := by
      calc
        (iidMaskSamplingMeasure m hL) A
          ≤ (iidMaskSamplingMeasure m hL) ((A ∩ B) ∪ Bᶜ) := by
            refine MeasureTheory.measure_mono fun x hx ↦ ?_
            by_cases hxB : x ∈ B
            · exact Or.inl ⟨hx, hxB⟩
            · exact Or.inr hxB
        _ ≤ (iidMaskSamplingMeasure m hL) (A ∩ B) + (iidMaskSamplingMeasure m hL) Bᶜ :=
            MeasureTheory.measure_union_le _ _
    simpa [hBc_zero] using hle
  have hreal_eq : (iidMaskSamplingMeasure m hL).real (A ∩ B) =
      (iidMaskSamplingMeasure m hL).real A := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def, hAB_eq]
  have hposA : 0 < (iidMaskSamplingMeasure m hL).real A :=
    iidMaskSamplingMeasure_exists_hit_pos hm hL hkStar_mem
  have hleT : (iidMaskSamplingMeasure m hL).real (A ∩ B) ≤
      (iidMaskSamplingMeasure m hL).real T :=
    MeasureTheory.measureReal_mono hsub
  exact lt_of_lt_of_le (hreal_eq ▸ hposA) hleT

/-- Positivity of the default mask sample cardinality `defaultMaskSampleCount = 12`. -/
theorem defaultMaskSampleCount_pos : 0 < defaultMaskSampleCount :=
  by decide

/-- Benchmark hyperparameter ratio `m / L = 12 / 48 = 1 / 4` relating `defaultMaskSampleCount`
and `defaultInputLength`. -/
theorem four_mul_defaultMaskSampleCount_eq :
    4 * defaultMaskSampleCount = defaultInputLength :=
  rfl

/-! ### Adaptive Regularization Weight `β` -/

/-- Adaptive weighting coefficient `β = max 0 ((ℓ - ℓStar) / ℓ)` when `0 < ℓ` (and explicitly
`0` when `ℓ ≤ 0`) scaling the AML regularization term according to relative prediction-loss
reduction. -/
noncomputable def amlWeight (ℓ ℓStar : ℝ) : ℝ :=
  if ℓ ≤ 0 then 0 else max 0 ((ℓ - ℓStar) / ℓ)

theorem amlWeight_def (ℓ ℓStar : ℝ) :
    amlWeight ℓ ℓStar = if ℓ ≤ 0 then 0 else max 0 ((ℓ - ℓStar) / ℓ) := by
  unfold amlWeight
  rfl

/-- For strictly positive baseline loss `0 < ℓ`, `amlWeight ℓ ℓStar` equals
`max 0 ((ℓ - ℓStar) / ℓ)`. -/
theorem amlWeight_eq_max_of_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (ℓStar : ℝ) :
    amlWeight ℓ ℓStar = max 0 ((ℓ - ℓStar) / ℓ) := by
  rw [amlWeight_def]
  exact ite_eq_right_iff.mpr fun hle ↦ absurd hℓ (not_lt.mpr hle)

theorem amlWeight_nonneg (ℓ ℓStar : ℝ) :
    0 ≤ amlWeight ℓ ℓStar := by
  rw [amlWeight_def]
  split_ifs
  · exact le_rfl
  · exact le_max_left 0 _

@[simp, grind =]
theorem amlWeight_zero_left (ℓStar : ℝ) :
    amlWeight 0 ℓStar = 0 := by
  rw [amlWeight_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h

@[simp, grind =]
theorem amlWeight_self (ℓ : ℝ) :
    amlWeight ℓ ℓ = 0 := by
  rw [amlWeight_def]
  split_ifs
  · rfl
  · simp

theorem amlWeight_eq_zero_of_le {ℓ ℓStar : ℝ} (hℓ : 0 ≤ ℓ) (hle : ℓ ≤ ℓStar) :
    amlWeight ℓ ℓStar = 0 := by
  rcases eq_or_lt_of_le hℓ with rfl | hpos
  · exact amlWeight_zero_left ℓStar
  · rw [amlWeight_eq_max_of_pos hpos]
    exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hℓ)

theorem amlWeight_eq_zero_iff {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (ℓStar : ℝ) :
    amlWeight ℓ ℓStar = 0 ↔ ℓ = 0 ∨ ℓ ≤ ℓStar := by
  constructor
  · intro hzero
    rcases eq_or_lt_of_le hℓ with rfl | hpos
    · exact Or.inl rfl
    · rw [amlWeight_eq_max_of_pos hpos, max_eq_left_iff] at hzero
      refine Or.inr (sub_nonpos.mp (le_of_not_gt fun hsub ↦ ?_))
      exact absurd (div_pos hsub hpos) (not_lt.mpr hzero)
  · rintro (rfl | hle)
    · exact amlWeight_zero_left ℓStar
    · exact amlWeight_eq_zero_of_le hℓ hle

theorem amlWeight_pos_iff {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (ℓStar : ℝ) :
    0 < amlWeight ℓ ℓStar ↔ 0 < ℓ ∧ ℓStar < ℓ := by
  rw [lt_iff_le_and_ne, and_iff_right (amlWeight_nonneg ℓ ℓStar), ne_comm, ne_eq,
    amlWeight_eq_zero_iff hℓ]
  push Not
  constructor
  · rintro ⟨hne, hlt⟩
    exact ⟨lt_of_le_of_ne hℓ (Ne.symm hne), hlt⟩
  · rintro ⟨hpos, hlt⟩
    exact ⟨hpos.ne', hlt⟩

theorem amlWeight_le_one {ℓ ℓStar : ℝ} (hℓ : 0 ≤ ℓ) (hℓStar : 0 ≤ ℓStar) :
    amlWeight ℓ ℓStar ≤ 1 := by
  rcases eq_or_lt_of_le hℓ with rfl | hpos
  · rw [amlWeight_zero_left]
    exact zero_le_one
  · rw [amlWeight_eq_max_of_pos hpos]
    exact max_le zero_le_one (div_le_one_of_le₀ (sub_le_self ℓ hℓStar) hℓ)

theorem amlWeight_mem_Icc {ℓ ℓStar : ℝ} (hℓ : 0 ≤ ℓ) (hℓStar : 0 ≤ ℓStar) :
    amlWeight ℓ ℓStar ∈ Set.Icc 0 1 :=
  ⟨amlWeight_nonneg ℓ ℓStar, amlWeight_le_one hℓ hℓStar⟩

/-- For non-negative baseline loss `0 ≤ ℓ`, smaller optimal masked loss `ℓ₂ ≤ ℓ₁` (greater loss
reduction) yields a larger adaptive regularization weight `amlWeight ℓ ℓ₁ ≤ amlWeight ℓ ℓ₂`. -/
theorem amlWeight_antitone_right {ℓ ℓ₁ ℓ₂ : ℝ} (hℓ : 0 ≤ ℓ) (h : ℓ₂ ≤ ℓ₁) :
    amlWeight ℓ ℓ₁ ≤ amlWeight ℓ ℓ₂ := by
  rcases eq_or_lt_of_le hℓ with rfl | hpos
  · simp [amlWeight_zero_left]
  · rw [amlWeight_eq_max_of_pos hpos, amlWeight_eq_max_of_pos hpos]
    exact max_le_max_left 0 (div_le_div_of_nonneg_right (sub_le_sub_left h ℓ) hℓ)

/-- Limitation 1 deactivation: when the unmasked loss is non-negative (`0 ≤ ℓ`) and no sampled
prefix mask improves upon the unmasked loss (`∀ s, ℓ ≤ ℓs s`), the adaptive coefficient `β`
remains zero, deactivating AML regularization. -/
theorem amlWeight_minSampledLoss_eq_zero_of_forall_le {m : ℕ} (hm : 0 < m)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {ℓs : Fin m → ℝ} (hge : ∀ s : Fin m, ℓ ≤ ℓs s) :
    amlWeight ℓ (minSampledLoss hm ℓs) = 0 := by
  refine amlWeight_eq_zero_of_le hℓ ?_
  obtain ⟨sStar, hsStar⟩ := exists_eq_minSampledLoss hm ℓs
  rw [← hsStar]
  exact hge sStar

/-- Positivity of the adaptive weight `β` under sampled mask evaluation holds if and only if the
unmasked loss is strictly positive and at least one sampled mask achieves strictly lower loss. -/
theorem amlWeight_minSampledLoss_pos_iff {m : ℕ} (hm : 0 < m)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (ℓs : Fin m → ℝ) :
    0 < amlWeight ℓ (minSampledLoss hm ℓs) ↔ 0 < ℓ ∧ ∃ s : Fin m, ℓs s < ℓ := by
  rw [amlWeight_pos_iff hℓ]
  constructor
  · rintro ⟨hpos, hlt⟩
    obtain ⟨sStar, hsStar⟩ := exists_eq_minSampledLoss hm ℓs
    exact ⟨hpos, sStar, hsStar ▸ hlt⟩
  · rintro ⟨hpos, s, hs⟩
    exact ⟨hpos, lt_of_le_of_lt (minSampledLoss_le hm ℓs s) hs⟩

/-- Extending the mask sample from `m₁` to `m₂` (`m₁ ≤ m₂`) monotonically increases the adaptive
weight `amlWeight ℓ (minSampledLoss ...)` whenever the baseline loss `ℓ` is non-negative. -/
theorem amlWeight_minSampledLoss_mono_extend {m₁ m₂ L H D : ℕ} (hm₁ : 0 < m₁) (h₁₂ : m₁ ≤ m₂)
    (loss : Matrix (Fin H) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ → ℝ)
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (k₁ : Fin m₁ → ℕ) (k₂ : Fin m₂ → ℕ)
    (hk : ∀ s : Fin m₁, k₂ (Fin.castLE h₁₂ s) = k₁ s)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (X : Matrix (Fin L) (Fin D) ℝ) (Y : Matrix (Fin H) (Fin D) ℝ) :
    amlWeight ℓ (minSampledLoss hm₁ (maskedVariantLoss loss f k₁ X Y)) ≤
      amlWeight ℓ (minSampledLoss (lt_of_lt_of_le hm₁ h₁₂)
        (maskedVariantLoss loss f k₂ X Y)) :=
  amlWeight_antitone_right hℓ (minSampledLoss_antitone_extend hm₁ h₁₂ loss f k₁ k₂ hk X Y)

/-! ### Single-Layer, Three-Stage, and Multi-Layer Adaptive Masking Loss -/

/-- Single-layer Adaptive Masking Loss `β * (1 / (D₁ * D₂)) * ‖Z - ZStar‖ ^ 2` penalizing the
normalized squared Frobenius distance between original representation `Z` and optimal masked
representation `ZStar`. -/
noncomputable def amlLoss {D₁ D₂ : ℕ} (ℓ ℓStar : ℝ)
    (Z ZStar : Matrix (Fin D₁) (Fin D₂) ℝ) : ℝ :=
  amlWeight ℓ ℓStar * ((1 / ((D₁ * D₂ : ℕ) : ℝ)) * ‖Z - ZStar‖ ^ 2)

theorem amlLoss_def {D₁ D₂ : ℕ} (ℓ ℓStar : ℝ)
    (Z ZStar : Matrix (Fin D₁) (Fin D₂) ℝ) :
    amlLoss ℓ ℓStar Z ZStar =
      amlWeight ℓ ℓStar * ((1 / ((D₁ * D₂ : ℕ) : ℝ)) * ‖Z - ZStar‖ ^ 2) := by
  unfold amlLoss
  rfl

/-- Expresses `amlLoss` directly as the product of `amlWeight` and `sampleMSE`. -/
theorem amlLoss_eq_amlWeight_mul_sampleMSE {D₁ D₂ : ℕ} (ℓ ℓStar : ℝ)
    (Z ZStar : Matrix (Fin D₁) (Fin D₂) ℝ) :
    amlLoss ℓ ℓStar Z ZStar = amlWeight ℓ ℓStar * sampleMSE Z ZStar := by
  rw [amlLoss_def, sampleMSE_def]

theorem amlLoss_nonneg {D₁ D₂ : ℕ} (ℓ ℓStar : ℝ)
    (Z ZStar : Matrix (Fin D₁) (Fin D₂) ℝ) :
    0 ≤ amlLoss ℓ ℓStar Z ZStar := by
  rw [amlLoss_def]
  exact mul_nonneg (amlWeight_nonneg ℓ ℓStar) (by positivity)

theorem amlLoss_eq_zero_of_le {D₁ D₂ : ℕ} {ℓ ℓStar : ℝ} (hℓ : 0 ≤ ℓ) (hle : ℓ ≤ ℓStar)
    (Z ZStar : Matrix (Fin D₁) (Fin D₂) ℝ) :
    amlLoss ℓ ℓStar Z ZStar = 0 := by
  rw [amlLoss_def, amlWeight_eq_zero_of_le hℓ hle, zero_mul]

@[simp, grind =]
theorem amlLoss_self {D₁ D₂ : ℕ} (ℓ ℓStar : ℝ) (Z : Matrix (Fin D₁) (Fin D₂) ℝ) :
    amlLoss ℓ ℓStar Z Z = 0 := by
  simp [amlLoss_def]

@[simp, grind =]
theorem amlLoss_zero_left {D₁ D₂ : ℕ} (ℓStar : ℝ)
    (Z ZStar : Matrix (Fin D₁) (Fin D₂) ℝ) :
    amlLoss 0 ℓStar Z ZStar = 0 := by
  simp [amlLoss_def]

theorem amlLoss_eq_zero_iff {D₁ D₂ : ℕ} (ℓ ℓStar : ℝ) (hℓ : 0 ≤ ℓ)
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (Z ZStar : Matrix (Fin D₁) (Fin D₂) ℝ) :
    amlLoss ℓ ℓStar Z ZStar = 0 ↔ ℓ = 0 ∨ ℓ ≤ ℓStar ∨ Z = ZStar := by
  rw [amlLoss_eq_amlWeight_mul_sampleMSE, mul_eq_zero, amlWeight_eq_zero_iff hℓ,
    sampleMSE_eq_zero_iff hD₁ hD₂, or_assoc]

theorem amlLoss_pos_iff {D₁ D₂ : ℕ} (ℓ ℓStar : ℝ) (hℓ : 0 ≤ ℓ)
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (Z ZStar : Matrix (Fin D₁) (Fin D₂) ℝ) :
    0 < amlLoss ℓ ℓStar Z ZStar ↔ 0 < ℓ ∧ ℓStar < ℓ ∧ Z ≠ ZStar := by
  rw [lt_iff_le_and_ne, and_iff_right (amlLoss_nonneg ℓ ℓStar Z ZStar), ne_comm, ne_eq,
    amlLoss_eq_zero_iff ℓ ℓStar hℓ hD₁ hD₂]
  push Not
  constructor
  · rintro ⟨hne, hlt, hZ⟩
    exact ⟨lt_of_le_of_ne hℓ (Ne.symm hne), hlt, hZ⟩
  · rintro ⟨hpos, hlt, hZ⟩
    exact ⟨hpos.ne', hlt, hZ⟩

theorem amlLoss_le_normalized_sq_dist {D₁ D₂ : ℕ} (ℓ ℓStar : ℝ) (hℓ : 0 ≤ ℓ)
    (hℓStar : 0 ≤ ℓStar) (Z ZStar : Matrix (Fin D₁) (Fin D₂) ℝ) :
    amlLoss ℓ ℓStar Z ZStar ≤ (1 / ((D₁ * D₂ : ℕ) : ℝ)) * ‖Z - ZStar‖ ^ 2 := by
  rw [amlLoss_def]
  exact mul_le_of_le_one_left (by positivity) (amlWeight_le_one hℓ hℓStar)

/-- For fixed representations `Z` and `ZStar` and non-negative baseline loss `0 ≤ ℓ`, a smaller
optimal masked loss `ℓ₂ ≤ ℓ₁` (greater loss reduction) produces a larger single-layer AML
regularization penalty. -/
theorem amlLoss_antitone_loss {D₁ D₂ : ℕ} {ℓ ℓ₁ ℓ₂ : ℝ} (hℓ : 0 ≤ ℓ) (h : ℓ₂ ≤ ℓ₁)
    (Z ZStar : Matrix (Fin D₁) (Fin D₂) ℝ) :
    amlLoss ℓ ℓ₁ Z ZStar ≤ amlLoss ℓ ℓ₂ Z ZStar := by
  rw [amlLoss_def, amlLoss_def]
  exact mul_le_mul_of_nonneg_right (amlWeight_antitone_right hℓ h) (by positivity)

/-- Three-stage time-series forecasting architecture (`Embedding → Backbone → Predictor`) mapping
`L × D` input windows through intermediate representations of shapes `LE × DE` and `LB × DB` to
`H × D` horizon predictions. -/
@[ext]
structure ThreeStageForecaster (L D LE DE LB DB H : ℕ) where
  /-- Input embedding layer mapping `L × D` windows to `LE × DE` representations. -/
  embed : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin LE) (Fin DE) ℝ
  /-- Backbone encoder mapping `LE × DE` embeddings to `LB × DB` latent features. -/
  backbone : Matrix (Fin LE) (Fin DE) ℝ → Matrix (Fin LB) (Fin DB) ℝ
  /-- Prediction head mapping `LB × DB` latent features to `H × D` horizon forecasts. -/
  predictor : Matrix (Fin LB) (Fin DB) ℝ → Matrix (Fin H) (Fin D) ℝ

/-- End-to-end forward pass `predictor (backbone (embed X))` of a three-stage forecaster. -/
def ThreeStageForecaster.forward {L D LE DE LB DB H : ℕ}
    (F : ThreeStageForecaster L D LE DE LB DB H)
    (X : Matrix (Fin L) (Fin D) ℝ) : Matrix (Fin H) (Fin D) ℝ :=
  F.predictor (F.backbone (F.embed X))

theorem ThreeStageForecaster.forward_def {L D LE DE LB DB H : ℕ}
    (F : ThreeStageForecaster L D LE DE LB DB H)
    (X : Matrix (Fin L) (Fin D) ℝ) :
    F.forward X = F.predictor (F.backbone (F.embed X)) := by
  unfold ThreeStageForecaster.forward
  exact (rfl : F.predictor (F.backbone (F.embed X)) = _)

/-- Three-stage Adaptive Masking Loss multiplying `amlWeight ℓ ℓStar` by the sum of layer-wise
MSE discrepancies across the embedding (`W_E, W_E'`), backbone (`W_B, W_B'`), and predictor
(`W_P, W_P'`) stages between `X` and `prefixMask kStar X`. -/
noncomputable def threeStageAmlLoss {L D LE DE LB DB H : ℕ}
    (F : ThreeStageForecaster L D LE DE LB DB H)
    (ℓ ℓStar : ℝ) (kStar : ℕ) (X : Matrix (Fin L) (Fin D) ℝ) : ℝ :=
  let XMask := prefixMask kStar X
  let wE := F.embed X
  let wB := F.backbone wE
  let wP := F.predictor wB
  let wE' := F.embed XMask
  let wB' := F.backbone wE'
  let wP' := F.predictor wB'
  amlWeight ℓ ℓStar * (sampleMSE wE wE' + sampleMSE wB wB' + sampleMSE wP wP')

theorem threeStageAmlLoss_def {L D LE DE LB DB H : ℕ}
    (F : ThreeStageForecaster L D LE DE LB DB H)
    (ℓ ℓStar : ℝ) (kStar : ℕ) (X : Matrix (Fin L) (Fin D) ℝ) :
    threeStageAmlLoss F ℓ ℓStar kStar X =
      amlWeight ℓ ℓStar *
        (sampleMSE (F.embed X) (F.embed (prefixMask kStar X)) +
         sampleMSE (F.backbone (F.embed X)) (F.backbone (F.embed (prefixMask kStar X))) +
         sampleMSE (F.predictor (F.backbone (F.embed X)))
           (F.predictor (F.backbone (F.embed (prefixMask kStar X))))) := by
  unfold threeStageAmlLoss
  exact (rfl : amlWeight ℓ ℓStar *
    (sampleMSE (F.embed X) (F.embed (prefixMask kStar X)) + _ + _) = _)

/-- Decomposes `threeStageAmlLoss` as the sum of single-layer `amlLoss` terms across the
embedding, backbone, and predictor stages. -/
theorem threeStageAmlLoss_eq_amlLoss_add {L D LE DE LB DB H : ℕ}
    (F : ThreeStageForecaster L D LE DE LB DB H)
    (ℓ ℓStar : ℝ) (kStar : ℕ) (X : Matrix (Fin L) (Fin D) ℝ) :
    threeStageAmlLoss F ℓ ℓStar kStar X =
      amlLoss ℓ ℓStar (F.embed X) (F.embed (prefixMask kStar X)) +
      amlLoss ℓ ℓStar (F.backbone (F.embed X)) (F.backbone (F.embed (prefixMask kStar X))) +
      amlLoss ℓ ℓStar (F.forward X) (F.forward (prefixMask kStar X)) := by
  rw [threeStageAmlLoss_def, F.forward_def, F.forward_def,
    amlLoss_eq_amlWeight_mul_sampleMSE, amlLoss_eq_amlWeight_mul_sampleMSE,
    amlLoss_eq_amlWeight_mul_sampleMSE]
  ring

theorem threeStageAmlLoss_nonneg {L D LE DE LB DB H : ℕ}
    (F : ThreeStageForecaster L D LE DE LB DB H)
    (ℓ ℓStar : ℝ) (kStar : ℕ) (X : Matrix (Fin L) (Fin D) ℝ) :
    0 ≤ threeStageAmlLoss F ℓ ℓStar kStar X := by
  rw [threeStageAmlLoss_def]
  exact mul_nonneg (amlWeight_nonneg ℓ ℓStar)
    (add_nonneg (add_nonneg (sampleMSE_nonneg (F.embed X) _)
      (sampleMSE_nonneg (F.backbone (F.embed X)) _))
      (sampleMSE_nonneg (F.predictor (F.backbone (F.embed X))) _))

@[simp, grind =]
theorem threeStageAmlLoss_zero_steps {L D LE DE LB DB H : ℕ}
    (F : ThreeStageForecaster L D LE DE LB DB H)
    (ℓ ℓStar : ℝ) (X : Matrix (Fin L) (Fin D) ℝ) :
    threeStageAmlLoss F ℓ ℓStar 0 X = 0 := by
  rw [threeStageAmlLoss_def, prefixMask_zero_steps,
    sampleMSE_self (F.embed X), sampleMSE_self (F.backbone (F.embed X)),
    sampleMSE_self (F.predictor (F.backbone (F.embed X))), add_zero, add_zero, mul_zero]

@[simp, grind =]
theorem threeStageAmlLoss_zero_left {L D LE DE LB DB H : ℕ}
    (F : ThreeStageForecaster L D LE DE LB DB H)
    (ℓStar : ℝ) (kStar : ℕ) (X : Matrix (Fin L) (Fin D) ℝ) :
    threeStageAmlLoss F 0 ℓStar kStar X = 0 := by
  rw [threeStageAmlLoss_def F 0 ℓStar kStar X, amlWeight_zero_left, zero_mul]

theorem threeStageAmlLoss_eq_zero_of_le {L D LE DE LB DB H : ℕ}
    (F : ThreeStageForecaster L D LE DE LB DB H)
    {ℓ ℓStar : ℝ} (hℓ : 0 ≤ ℓ) (hle : ℓ ≤ ℓStar)
    (kStar : ℕ) (X : Matrix (Fin L) (Fin D) ℝ) :
    threeStageAmlLoss F ℓ ℓStar kStar X = 0 := by
  rw [threeStageAmlLoss_def F ℓ ℓStar kStar X, amlWeight_eq_zero_of_le hℓ hle, zero_mul]

/-- Characterization of when `threeStageAmlLoss` vanishes for positive embedding dimensions
(`0 < LE`, `0 < DE`) and non-negative baseline loss (`0 ≤ ℓ`): either `ℓ = 0`, `ℓ ≤ ℓStar`, or
the embedding representation is invariant under `prefixMask kStar`. -/
theorem threeStageAmlLoss_eq_zero_iff {L D LE DE LB DB H : ℕ}
    (F : ThreeStageForecaster L D LE DE LB DB H)
    (ℓ ℓStar : ℝ) (hℓ : 0 ≤ ℓ) (hLE : 0 < LE) (hDE : 0 < DE)
    (kStar : ℕ) (X : Matrix (Fin L) (Fin D) ℝ) :
    threeStageAmlLoss F ℓ ℓStar kStar X = 0 ↔
      ℓ = 0 ∨ ℓ ≤ ℓStar ∨ F.embed X = F.embed (prefixMask kStar X) := by
  rw [threeStageAmlLoss_def, mul_eq_zero, amlWeight_eq_zero_iff hℓ, or_assoc]
  refine or_congr_right (or_congr_right ?_)
  have h1 : 0 ≤ sampleMSE (F.embed X) (F.embed (prefixMask kStar X)) := sampleMSE_nonneg _ _
  have h2 : 0 ≤ sampleMSE (F.backbone (F.embed X)) (F.backbone (F.embed (prefixMask kStar X))) :=
    sampleMSE_nonneg _ _
  have h3 : 0 ≤ sampleMSE (F.predictor (F.backbone (F.embed X)))
      (F.predictor (F.backbone (F.embed (prefixMask kStar X)))) :=
    sampleMSE_nonneg _ _
  constructor
  · intro hsum
    have hE0 : sampleMSE (F.embed X) (F.embed (prefixMask kStar X)) = 0 := by linarith
    exact (sampleMSE_eq_zero_iff hLE hDE _ _).mp hE0
  · intro hEq
    rw [hEq, sampleMSE_self, sampleMSE_self, sampleMSE_self, add_zero, add_zero]

/-- Characterization of strict positivity of `threeStageAmlLoss` for positive embedding
dimensions (`0 < LE`, `0 < DE`) and non-negative baseline loss (`0 ≤ ℓ`). -/
theorem threeStageAmlLoss_pos_iff {L D LE DE LB DB H : ℕ}
    (F : ThreeStageForecaster L D LE DE LB DB H)
    (ℓ ℓStar : ℝ) (hℓ : 0 ≤ ℓ) (hLE : 0 < LE) (hDE : 0 < DE)
    (kStar : ℕ) (X : Matrix (Fin L) (Fin D) ℝ) :
    0 < threeStageAmlLoss F ℓ ℓStar kStar X ↔
      0 < ℓ ∧ ℓStar < ℓ ∧ F.embed X ≠ F.embed (prefixMask kStar X) := by
  rw [lt_iff_le_and_ne, and_iff_right (threeStageAmlLoss_nonneg F ℓ ℓStar kStar X), ne_comm,
    ne_eq, threeStageAmlLoss_eq_zero_iff F ℓ ℓStar hℓ hLE hDE kStar X]
  push Not
  constructor
  · rintro ⟨hne, hlt, hE⟩
    exact ⟨lt_of_le_of_ne hℓ (Ne.symm hne), hlt, hE⟩
  · rintro ⟨hpos, hlt, hE⟩
    exact ⟨hpos.ne', hlt, hE⟩

/-- Limitation 1 deactivation for three-stage forecasters: when `0 ≤ ℓ` and no sampled prefix mask
reduces the prediction loss below `ℓ`, `threeStageAmlLoss` vanishes identically. -/
theorem threeStageAmlLoss_minSampledLoss_eq_zero_of_forall_le {m L D LE DE LB DB H : ℕ}
    (hm : 0 < m) (F : ThreeStageForecaster L D LE DE LB DB H)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {ℓs : Fin m → ℝ} (hge : ∀ s : Fin m, ℓ ≤ ℓs s)
    (kStar : ℕ) (X : Matrix (Fin L) (Fin D) ℝ) :
    threeStageAmlLoss F ℓ (minSampledLoss hm ℓs) kStar X = 0 := by
  rw [threeStageAmlLoss_def F ℓ (minSampledLoss hm ℓs) kStar X,
    amlWeight_minSampledLoss_eq_zero_of_forall_le hm hℓ hge, zero_mul]

/-- General `M`-stage Adaptive Masking Loss `amlWeight ℓ ℓStar * ∑ r : Fin M, layerMSE r`. -/
noncomputable def multiLayerAmlLoss {M : ℕ} (ℓ ℓStar : ℝ) (layerMSE : Fin M → ℝ) : ℝ :=
  amlWeight ℓ ℓStar * ∑ r : Fin M, layerMSE r

theorem multiLayerAmlLoss_def {M : ℕ} (ℓ ℓStar : ℝ) (layerMSE : Fin M → ℝ) :
    multiLayerAmlLoss ℓ ℓStar layerMSE = amlWeight ℓ ℓStar * ∑ r : Fin M, layerMSE r := by
  unfold multiLayerAmlLoss
  rfl

theorem multiLayerAmlLoss_nonneg {M : ℕ} (ℓ ℓStar : ℝ) {layerMSE : Fin M → ℝ}
    (hMSE : ∀ r : Fin M, 0 ≤ layerMSE r) :
    0 ≤ multiLayerAmlLoss ℓ ℓStar layerMSE := by
  rw [multiLayerAmlLoss_def]
  exact mul_nonneg (amlWeight_nonneg ℓ ℓStar) (Finset.sum_nonneg fun r _ ↦ hMSE r)

@[simp, grind =]
theorem multiLayerAmlLoss_zero_left {M : ℕ} (ℓStar : ℝ) (layerMSE : Fin M → ℝ) :
    multiLayerAmlLoss 0 ℓStar layerMSE = 0 := by
  simp [multiLayerAmlLoss_def]

@[simp, grind =]
theorem multiLayerAmlLoss_zero_layer {M : ℕ} (ℓ ℓStar : ℝ) :
    multiLayerAmlLoss ℓ ℓStar (fun _ : Fin M ↦ 0) = 0 := by
  simp [multiLayerAmlLoss_def]

theorem multiLayerAmlLoss_eq_zero_of_le {M : ℕ} {ℓ ℓStar : ℝ} (hℓ : 0 ≤ ℓ) (hle : ℓ ≤ ℓStar)
    (layerMSE : Fin M → ℝ) :
    multiLayerAmlLoss ℓ ℓStar layerMSE = 0 := by
  rw [multiLayerAmlLoss_def, amlWeight_eq_zero_of_le hℓ hle, zero_mul]

/-- Specializing `multiLayerAmlLoss` to `M = 1` stage recovers single-layer `amlLoss`. -/
theorem multiLayerAmlLoss_fin_one {D₁ D₂ : ℕ} (ℓ ℓStar : ℝ)
    (Z ZStar : Matrix (Fin D₁) (Fin D₂) ℝ) :
    multiLayerAmlLoss ℓ ℓStar (fun (_ : Fin 1) ↦ sampleMSE Z ZStar) =
      amlLoss ℓ ℓStar Z ZStar := by
  rw [multiLayerAmlLoss_def, Fin.sum_univ_one, amlLoss_eq_amlWeight_mul_sampleMSE]

/-- Specializing `multiLayerAmlLoss` to `M = 3` stages with embedding, backbone, and predictor
layer MSEs recovers `threeStageAmlLoss`. -/
theorem multiLayerAmlLoss_fin_three {L D LE DE LB DB H : ℕ}
    (F : ThreeStageForecaster L D LE DE LB DB H)
    (ℓ ℓStar : ℝ) (kStar : ℕ) (X : Matrix (Fin L) (Fin D) ℝ) :
    multiLayerAmlLoss ℓ ℓStar
      ![sampleMSE (F.embed X) (F.embed (prefixMask kStar X)),
        sampleMSE (F.backbone (F.embed X)) (F.backbone (F.embed (prefixMask kStar X))),
        sampleMSE (F.forward X) (F.forward (prefixMask kStar X))] =
      threeStageAmlLoss F ℓ ℓStar kStar X := by
  rw [multiLayerAmlLoss_def, threeStageAmlLoss_def, F.forward_def,
    F.forward_def, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-! ### Concrete Intended-Domain Witnesses -/

private lemma sampleMSE_fin2_eq (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    sampleMSE A B = (1 / 4 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2, (A i j - B i j) ^ 2 := by
  rw [sampleMSE_def, frobenius_norm_sq_eq_sum_sq]
  simp

/-- Concrete intended-domain witness on `ThreeStageForecaster 4 2 4 2 4 2 2` exhibiting strictly
positive baseline MSE `ℓ = 2`, optimal masked MSE `ℓStar = 1 / 2 < ℓ` at `kStar = 2`, strictly
interior adaptive weight `amlWeight ℓ ℓStar = 3 / 4 ∈ (0, 1]`, and strictly positive three-stage
AML loss `threeStageAmlLoss > 0` across all three distinct stages (`embed`, `backbone`,
`predictor`). -/
theorem exists_threeStageAmlLoss_witness :
    ∃ (F : ThreeStageForecaster 4 2 4 2 4 2 2)
      (k : Fin 2 → ℕ)
      (X : Matrix (Fin 4) (Fin 2) ℝ)
      (Y : Matrix (Fin 2) (Fin 2) ℝ)
      (sStar : Fin 2),
      (∀ s : Fin 2, k s ∈ Finset.Icc 1 4) ∧
      IsMaxOn (fun s ↦ unmaskedVariantLoss sampleMSE F.forward X Y -
        maskedVariantLoss sampleMSE F.forward k X Y s)
        (Finset.univ : Finset (Fin 2)) sStar ∧
      0 < unmaskedVariantLoss sampleMSE F.forward X Y ∧
      minSampledLoss (by decide : 0 < 2) (maskedVariantLoss sampleMSE F.forward k X Y) <
        unmaskedVariantLoss sampleMSE F.forward X Y ∧
      0 < amlWeight (unmaskedVariantLoss sampleMSE F.forward X Y)
        (minSampledLoss (by decide : 0 < 2) (maskedVariantLoss sampleMSE F.forward k X Y)) ∧
      amlWeight (unmaskedVariantLoss sampleMSE F.forward X Y)
        (minSampledLoss (by decide : 0 < 2) (maskedVariantLoss sampleMSE F.forward k X Y)) ≤ 1 ∧
      0 < threeStageAmlLoss F
        (unmaskedVariantLoss sampleMSE F.forward X Y)
        (minSampledLoss (by decide : 0 < 2) (maskedVariantLoss sampleMSE F.forward k X Y))
        (k sStar) X := by
  let F : ThreeStageForecaster 4 2 4 2 4 2 2 :=
    { embed := fun M ↦ M
      backbone := prefixMask 1
      predictor := fun M ↦ Matrix.of fun (i : Fin 2) (j : Fin 2) ↦
        M ⟨2 + i.1, by omega⟩ j + M ⟨i.1, by omega⟩ j }
  let k : Fin 2 → ℕ := fun s ↦ s.1 + 1
  let X : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of fun (i : Fin 4) (_ : Fin 2) ↦
      if i.1 = 0 then 1 else if i.1 = 1 then 3 else ((i : ℕ) : ℝ)
  let Y : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun (i : Fin 2) (_ : Fin 2) ↦ if i.1 = 0 then 2 else 4
  have hk_mem : ∀ s : Fin 2, k s ∈ Finset.Icc 1 4 := by
    intro s
    fin_cases s <;> simp [k]
  have hℓ : unmaskedVariantLoss sampleMSE F.forward X Y = 2 := by
    rw [unmaskedVariantLoss_def, sampleMSE_fin2_eq, ThreeStageForecaster.forward_def]
    simp [F, X, Y, Fin.sum_univ_two]; norm_num
  have hℓ0 : maskedVariantLoss sampleMSE F.forward k X Y 0 = 2 := by
    rw [maskedVariantLoss_def, sampleMSE_fin2_eq, ThreeStageForecaster.forward_def]
    simp [F, X, Y, k, Fin.sum_univ_two]; norm_num
  have hℓ1 : maskedVariantLoss sampleMSE F.forward k X Y 1 = 1 / 2 := by
    rw [maskedVariantLoss_def, sampleMSE_fin2_eq, ThreeStageForecaster.forward_def]
    simp [F, X, Y, k, Fin.sum_univ_two]; norm_num
  have hmin_loss :
      minSampledLoss (by decide : 0 < 2) (maskedVariantLoss sampleMSE F.forward k X Y) = 1 / 2 := by
    apply le_antisymm
    · rw [← hℓ1]
      exact minSampledLoss_le (by decide : 0 < 2) _ 1
    · obtain ⟨s, hs⟩ := exists_eq_minSampledLoss (by decide : 0 < 2)
        (maskedVariantLoss sampleMSE F.forward k X Y)
      rw [← hs]
      fin_cases s <;> dsimp <;> linarith [hℓ0, hℓ1]
  have hmax : IsMaxOn (fun s ↦ unmaskedVariantLoss sampleMSE F.forward X Y -
      maskedVariantLoss sampleMSE F.forward k X Y s)
      (Finset.univ : Finset (Fin 2)) 1 := by
    intro s _
    fin_cases s <;> dsimp <;> linarith [hℓ, hℓ0, hℓ1]
  have hweight : amlWeight (unmaskedVariantLoss sampleMSE F.forward X Y)
      (minSampledLoss (by decide : 0 < 2) (maskedVariantLoss sampleMSE F.forward k X Y)) =
      3 / 4 := by
    rw [hℓ, hmin_loss, amlWeight_def]
    norm_num
  have haml : 0 < threeStageAmlLoss F
      (unmaskedVariantLoss sampleMSE F.forward X Y)
      (minSampledLoss (by decide : 0 < 2) (maskedVariantLoss sampleMSE F.forward k X Y))
      (k 1) X := by
    rw [threeStageAmlLoss_pos_iff F _ _ (by linarith [hℓ]) (by decide) (by decide)]
    refine ⟨by linarith [hℓ], by linarith [hℓ, hmin_loss], ?_⟩
    intro hEq
    have h00 := congr_fun (congr_fun hEq 0) 0
    simp [F, X, k, prefixMask_apply] at h00
  exact ⟨F, k, X, Y, 1, hk_mem, hmax, by linarith [hℓ], by linarith [hℓ, hmin_loss],
    by linarith [hweight], by linarith [hweight], haml⟩

/-- Concrete witness of Limitation 1: when prefix timesteps carry essential predictive signal so
that every sampled prefix mask increases prediction error (`ℓ < ℓs s`), the embedding discrepancy
remains strictly positive while `amlWeight` and `threeStageAmlLoss` vanish identically. -/
theorem exists_aml_limitation1_deactivation_witness :
    ∃ (F : ThreeStageForecaster 4 2 4 2 4 2 2)
      (k : Fin 2 → ℕ)
      (X : Matrix (Fin 4) (Fin 2) ℝ)
      (Y : Matrix (Fin 2) (Fin 2) ℝ),
      0 < unmaskedVariantLoss sampleMSE F.forward X Y ∧
      (∀ s : Fin 2,
        unmaskedVariantLoss sampleMSE F.forward X Y <
          maskedVariantLoss sampleMSE F.forward k X Y s) ∧
      (∀ s : Fin 2, F.embed X ≠ F.embed (prefixMask (k s) X)) ∧
      amlWeight (unmaskedVariantLoss sampleMSE F.forward X Y)
        (minSampledLoss (by decide : 0 < 2) (maskedVariantLoss sampleMSE F.forward k X Y)) = 0 ∧
      ∀ s : Fin 2,
        threeStageAmlLoss F
          (unmaskedVariantLoss sampleMSE F.forward X Y)
          (minSampledLoss (by decide : 0 < 2) (maskedVariantLoss sampleMSE F.forward k X Y))
          (k s) X = 0 := by
  let F : ThreeStageForecaster 4 2 4 2 4 2 2 :=
    { embed := fun M ↦ M
      backbone := fun M ↦ M
      predictor := fun M ↦ Matrix.of fun (i : Fin 2) (j : Fin 2) ↦
        M ⟨2 + i.1, by omega⟩ j + M ⟨i.1, by omega⟩ j }
  let k : Fin 2 → ℕ := fun s ↦ s.1 + 1
  let X : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of fun (i : Fin 4) (_ : Fin 2) ↦
      if i.1 = 0 then 1 else if i.1 = 1 then 3 else ((i : ℕ) : ℝ)
  let Y : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun (i : Fin 2) (_ : Fin 2) ↦ if i.1 = 0 then 4 else 5
  have hℓ : unmaskedVariantLoss sampleMSE F.forward X Y = 1 := by
    rw [unmaskedVariantLoss_def, sampleMSE_fin2_eq, ThreeStageForecaster.forward_def]
    simp [F, X, Y, Fin.sum_univ_two]; norm_num
  have hℓ0 : maskedVariantLoss sampleMSE F.forward k X Y 0 = 5 / 2 := by
    rw [maskedVariantLoss_def, sampleMSE_fin2_eq, ThreeStageForecaster.forward_def]
    simp [F, X, Y, k, Fin.sum_univ_two]; norm_num
  have hℓ1 : maskedVariantLoss sampleMSE F.forward k X Y 1 = 4 := by
    rw [maskedVariantLoss_def, sampleMSE_fin2_eq, ThreeStageForecaster.forward_def]
    simp [F, X, Y, k, Fin.sum_univ_two]; norm_num
  have hlt : ∀ s : Fin 2,
      unmaskedVariantLoss sampleMSE F.forward X Y <
        maskedVariantLoss sampleMSE F.forward k X Y s := by
    intro s
    fin_cases s <;> dsimp <;> linarith [hℓ, hℓ0, hℓ1]
  have hle : ∀ s : Fin 2,
      unmaskedVariantLoss sampleMSE F.forward X Y ≤
        maskedVariantLoss sampleMSE F.forward k X Y s :=
    fun s ↦ (hlt s).le
  have hne : ∀ s : Fin 2, F.embed X ≠ F.embed (prefixMask (k s) X) := by
    intro s hEq
    have h00 := congr_fun (congr_fun hEq 0) 0
    fin_cases s <;> simp [F, X, k, prefixMask_apply] at h00
  exact ⟨F, k, X, Y, by linarith [hℓ], hlt, hne,
    amlWeight_minSampledLoss_eq_zero_of_forall_le (by decide : 0 < 2) (by linarith [hℓ]) hle,
    fun s ↦ threeStageAmlLoss_minSampledLoss_eq_zero_of_forall_le (by decide : 0 < 2) F
      (by linarith [hℓ]) hle (k s) X⟩

end Papers.arxiv_2510_19980.Optimization

end
