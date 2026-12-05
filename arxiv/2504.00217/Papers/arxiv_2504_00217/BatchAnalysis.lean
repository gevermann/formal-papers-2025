module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Zheng, Andrew Lamperski,
   "Non-Asymptotic Analysis of Classical Spectrum Estimators for $L$-mixing Time-series Data
   with Estimated Means", arXiv:2504.00217 (v2), https://arxiv.org/abs/2504.00217. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00217.MeanEstimate

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Non-Asymptotic Error Bound for the Batch Spectrum Estimator

Formalizes the algebraic four-term error decomposition and the non-asymptotic $L^q$
concentration bound for the batch spectrum estimator $\hat{\mathbf{\Phi}}_k(s)$ from Zheng and
Lamperski (`arXiv:2504.00217v2`):
- `Papers.arxiv_2504_00217.batchSpectrumEst_sub_expected_eq`: four-term decomposition of
  $\hat{\mathbf{\Phi}}_k(s) - \bar{\Phi}(s)$ isolating the centered outer-product average, the
  two mean-estimation cross terms, and the quadratic mean-estimation term.
- `Papers.arxiv_2504_00217.theorem_main_batch`: $O(1/\sqrt{k})$ concentration bound on
  $\|\hat{\mathbf{\Phi}}_k(s) - \bar{\Phi}(s)\|_{L_q}$ for $k \ge 1$ and $q \ge 1$.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_00217

section BatchAnalysis

variable {n : ℕ}

private lemma outerComplex_add_left (u₁ u₂ v : EuclideanSpace ℂ (Fin n)) :
    outerComplex (u₁ + u₂) v = outerComplex u₁ v + outerComplex u₂ v := by
  ext a b
  simp only [outerComplex_apply, Matrix.add_apply, PiLp.add_apply]
  ring

private lemma outerComplex_add_right (u v₁ v₂ : EuclideanSpace ℂ (Fin n)) :
    outerComplex u (v₁ + v₂) = outerComplex u v₁ + outerComplex u v₂ := by
  ext a b
  simp only [outerComplex_apply, Matrix.add_apply, PiLp.add_apply, star_add]
  ring

private lemma outerComplex_add_self (u v : EuclideanSpace ℂ (Fin n)) :
    outerComplex (u + v) (u + v) =
      outerComplex u u + outerComplex u v + outerComplex v u + outerComplex v v := by
  rw [outerComplex_add_left, outerComplex_add_right, outerComplex_add_right]
  abel

/-- Algebraic four-term decomposition of the batch spectrum estimation error
$\hat{\mathbf{\Phi}}_k(s) - \bar{\Phi}(s)$ for $k \ge 1$. -/
theorem batchSpectrumEst_sub_expected_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (M K : ℕ) (w : ℕ → ℝ → ℂ)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 1 ≤ k) (s : ℝ) (ω : Ω) :
    let Ytilde := fun i ↦ centeredSegmentFourier μ M K w Y i s ω
    let Δμ := windowSum M w s • toComplexVec (processMean μ Y - runningMean M K Y k ω)
    batchSpectrumEst M K w Y k s ω - expectedSegmentSpectrum μ M K w Y s =
      (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k,
        (outerComplex (Ytilde i) (Ytilde i) - expectedSegmentSpectrum μ M K w Y s) +
      (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, outerComplex (Ytilde i) Δμ +
      (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, outerComplex Δμ (Ytilde i) +
      (k : ℝ)⁻¹ • ∑ _i ∈ Finset.range k, outerComplex Δμ Δμ := by
  intro Ytilde Δμ
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff : ∀ i : ℕ,
      segmentFourier M K w Y i s ω -
        windowSum M w s • toComplexVec (runningMean M K Y k ω) =
      Ytilde i + Δμ := fun i ↦ by
    dsimp only [Ytilde, Δμ]
    rw [centeredSegmentFourier_def, toComplexVec_sub, smul_sub]
    abel
  have hexp_avg : expectedSegmentSpectrum μ M K w Y s =
      (k : ℝ)⁻¹ • ∑ _i ∈ Finset.range k, expectedSegmentSpectrum μ M K w Y s := by
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hk0, one_smul]
  have hterm : ∀ i ∈ Finset.range k,
      (let d := segmentFourier M K w Y i s ω -
        windowSum M w s • toComplexVec (runningMean M K Y k ω)
       outerComplex d d) - expectedSegmentSpectrum μ M K w Y s =
      ((outerComplex (Ytilde i) (Ytilde i) - expectedSegmentSpectrum μ M K w Y s) +
        outerComplex (Ytilde i) Δμ) +
        outerComplex Δμ (Ytilde i) + outerComplex Δμ Δμ := fun i _ ↦ by
    dsimp only
    rw [hdiff i, outerComplex_add_self]
    abel
  calc batchSpectrumEst M K w Y k s ω - expectedSegmentSpectrum μ M K w Y s
      = ((k : ℝ)⁻¹ • ∑ i ∈ Finset.range k,
          let d := segmentFourier M K w Y i s ω -
            windowSum M w s • toComplexVec (runningMean M K Y k ω)
          outerComplex d d) -
        (k : ℝ)⁻¹ • ∑ _i ∈ Finset.range k, expectedSegmentSpectrum μ M K w Y s := by
          rw [batchSpectrumEst_def, ← hexp_avg]
    _ = (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k,
          ((let d := segmentFourier M K w Y i s ω -
              windowSum M w s • toComplexVec (runningMean M K Y k ω)
            outerComplex d d) - expectedSegmentSpectrum μ M K w Y s) := by
          rw [← smul_sub, ← Finset.sum_sub_distrib]
    _ = (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k,
          (((outerComplex (Ytilde i) (Ytilde i) - expectedSegmentSpectrum μ M K w Y s) +
            outerComplex (Ytilde i) Δμ) +
            outerComplex Δμ (Ytilde i) + outerComplex Δμ Δμ) := by
          rw [Finset.sum_congr rfl hterm]
    _ = (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k,
          (outerComplex (Ytilde i) (Ytilde i) - expectedSegmentSpectrum μ M K w Y s) +
        (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, outerComplex (Ytilde i) Δμ +
        (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, outerComplex Δμ (Ytilde i) +
        (k : ℝ)⁻¹ • ∑ _i ∈ Finset.range k, outerComplex Δμ Δμ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            smul_add, smul_add, smul_add]

private lemma memLp_outerComplex_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → EuclideanSpace ℂ (Fin n)} {q : ℝ≥0} (hq : 1 ≤ q)
    (hu : MemLp u ((4 * q : ℝ≥0) : ℝ≥0∞) μ) (hv : MemLp v ((4 * q : ℝ≥0) : ℝ≥0∞) μ) :
    MemLp (fun ω ↦ outerComplex (u ω) (v ω)) ((2 * q : ℝ≥0) : ℝ≥0∞) μ := by
  have hae : AEStronglyMeasurable (fun ω ↦ outerComplex (u ω) (v ω)) μ :=
    continuous_outerComplex.comp_aestronglyMeasurable
      (hu.aestronglyMeasurable.prodMk hv.aestronglyMeasurable)
  have hnorm_eq : (fun ω ↦ ‖outerComplex (u ω) (v ω)‖) = fun ω ↦ ‖u ω‖ * ‖v ω‖ :=
    funext fun ω ↦ norm_outerComplex _ _
  have hmul : MemLp (fun ω ↦ ‖u ω‖ * ‖v ω‖) ((2 * q : ℝ≥0) : ℝ≥0∞) μ :=
    memLp_mul_of_memLp_four hq hu.norm hv.norm
  rw [memLp_iff]
  exact ((eLpNorm_norm (fun ω ↦ outerComplex (u ω) (v ω)) hae).symm.trans
    (by rw [hnorm_eq])).trans_lt hmul.eLpNorm_lt_top

private lemma eLpNorm_outerComplex_le_holder {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → EuclideanSpace ℂ (Fin n)} {q : ℝ≥0} (hq : 1 ≤ q)
    (hu : MemLp u ((4 * q : ℝ≥0) : ℝ≥0∞) μ) (hv : MemLp v ((4 * q : ℝ≥0) : ℝ≥0∞) μ) :
    (eLpNorm (fun ω ↦ outerComplex (u ω) (v ω)) ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
      (eLpNorm u ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal *
        (eLpNorm v ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal := by
  have hae : AEStronglyMeasurable (fun ω ↦ outerComplex (u ω) (v ω)) μ :=
    continuous_outerComplex.comp_aestronglyMeasurable
      (hu.aestronglyMeasurable.prodMk hv.aestronglyMeasurable)
  have hnorm_eq : (fun ω ↦ ‖outerComplex (u ω) (v ω)‖) = fun ω ↦ ‖u ω‖ * ‖v ω‖ :=
    funext fun ω ↦ norm_outerComplex _ _
  have hhol := eLpNorm_mul_le_holder hq hu.norm hv.norm
  rw [eLpNorm_norm u hu.aestronglyMeasurable, eLpNorm_norm v hv.aestronglyMeasurable] at hhol
  calc (eLpNorm (fun ω ↦ outerComplex (u ω) (v ω)) ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal
      = (eLpNorm (fun ω ↦ ‖outerComplex (u ω) (v ω)‖) ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal := by
          rw [eLpNorm_norm _ hae]; rfl
    _ = (eLpNorm (fun ω ↦ ‖u ω‖ * ‖v ω‖) ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal := by rw [hnorm_eq]
    _ ≤ (eLpNorm u ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal *
          (eLpNorm v ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal := hhol

private lemma eLpNorm_finsetSum_real_toReal_le {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) (f : ι → Ω → ℝ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    (eLpNorm (fun ω ↦ ∑ i ∈ s, f i ω) p μ).toReal ≤
      ∑ i ∈ s, (eLpNorm (f i) p μ).toReal := by
  have hfn : (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i :=
    funext fun ω ↦ (Finset.sum_apply ω s f).symm
  have hle : eLpNorm (∑ i ∈ s, f i) p μ ≤ ∑ i ∈ s, eLpNorm (f i) p μ :=
    eLpNorm_sum_le hp
  have hne : ∑ i ∈ s, eLpNorm (f i) p μ ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i hi ↦ (hf i hi).eLpNorm_ne_top
  rw [hfn]
  exact (ENNReal.toReal_mono hne hle).trans_eq
    (ENNReal.toReal_sum fun i hi ↦ (hf i hi).eLpNorm_ne_top)

private lemma eLpNorm_avg_outerComplex_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : ℕ → Ω → EuclideanSpace ℂ (Fin n)} {k : ℕ} {q : ℝ≥0} (hk : 1 ≤ k) (hq : 1 ≤ q)
    (hu : ∀ i ∈ Finset.range k, MemLp (u i) ((4 * q : ℝ≥0) : ℝ≥0∞) μ)
    (hv : ∀ i ∈ Finset.range k, MemLp (v i) ((4 * q : ℝ≥0) : ℝ≥0∞) μ)
    {Bu Bv : ℝ} (hBu : 0 ≤ Bu)
    (huB : ∀ i ∈ Finset.range k, (eLpNorm (u i) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤ Bu)
    (hvB : ∀ i ∈ Finset.range k, (eLpNorm (v i) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤ Bv) :
    MemLp (fun ω ↦ (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, outerComplex (u i ω) (v i ω))
      ((2 * q : ℝ≥0) : ℝ≥0∞) μ ∧
    (eLpNorm (fun ω ↦ (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, outerComplex (u i ω) (v i ω))
      ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤ Bu * Bv := by
  have h2q : (1 : ℝ≥0) ≤ 2 * q := hq.trans (le_mul_of_one_le_left' (by norm_num))
  have h2q' : (1 : ℝ≥0∞) ≤ ((2 * q : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast h2q
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
  let F : Ω → Matrix (Fin n) (Fin n) ℂ := fun ω ↦
    (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, outerComplex (u i ω) (v i ω)
  change MemLp F ((2 * q : ℝ≥0) : ℝ≥0∞) μ ∧
    (eLpNorm F ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤ Bu * Bv
  have hmem_term : ∀ i ∈ Finset.range k,
      MemLp (fun ω ↦ outerComplex (u i ω) (v i ω)) ((2 * q : ℝ≥0) : ℝ≥0∞) μ := fun i hi ↦
    memLp_outerComplex_pair hq (hu i hi) (hv i hi)
  have hF_meas : AEStronglyMeasurable F μ := by
    have hsum_meas : AEStronglyMeasurable
        (∑ i ∈ Finset.range k, fun ω ↦ outerComplex (u i ω) (v i ω)) μ :=
      Finset.aestronglyMeasurable_sum (Finset.range k) fun i hi ↦
        (hmem_term i hi).aestronglyMeasurable
    have hfn : F = fun ω ↦ (k : ℝ)⁻¹ •
        (∑ i ∈ Finset.range k, fun ω' ↦ outerComplex (u i ω') (v i ω')) ω := by
      ext ω; simp only [F, Finset.sum_apply]
    rw [hfn]
    exact hsum_meas.const_smul ((k : ℝ)⁻¹)
  let G : Ω → ℝ := fun ω ↦
    (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, ‖outerComplex (u i ω) (v i ω)‖
  have hG_mem : MemLp G ((2 * q : ℝ≥0) : ℝ≥0∞) μ := by
    have hsum_norm : MemLp (fun ω ↦ ∑ i ∈ Finset.range k, ‖outerComplex (u i ω) (v i ω)‖)
        ((2 * q : ℝ≥0) : ℝ≥0∞) μ :=
      memLp_finsetSum (Finset.range k) fun i hi ↦ (hmem_term i hi).norm
    exact hsum_norm.const_mul ((k : ℝ)⁻¹)
  have hpt : ∀ ω : Ω, ‖F ω‖ ≤ ‖G ω‖ := fun ω ↦ by
    have hG_nn : 0 ≤ G ω := mul_nonneg (inv_nonneg.mpr hk_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    rw [Real.norm_of_nonneg hG_nn]
    dsimp only [F, G]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hk_pos.le)
  have hdom : eLpNorm F ((2 * q : ℝ≥0) : ℝ≥0∞) μ ≤ eLpNorm G ((2 * q : ℝ≥0) : ℝ≥0∞) μ :=
    eLpNorm_mono_ae hF_meas (Eventually.of_forall hpt)
  have hF_mem : MemLp F ((2 * q : ℝ≥0) : ℝ≥0∞) μ :=
    hG_mem.of_le hF_meas (Eventually.of_forall hpt)
  refine ⟨hF_mem, ?_⟩
  have hG_eq : eLpNorm G ((2 * q : ℝ≥0) : ℝ≥0∞) μ =
      ENNReal.ofReal ((k : ℝ)⁻¹) *
        eLpNorm (fun ω ↦ ∑ i ∈ Finset.range k, ‖outerComplex (u i ω) (v i ω)‖)
          ((2 * q : ℝ≥0) : ℝ≥0∞) μ := by
    change eLpNorm (((k : ℝ)⁻¹) • fun ω ↦ ∑ i ∈ Finset.range k, ‖outerComplex (u i ω) (v i ω)‖)
      ((2 * q : ℝ≥0) : ℝ≥0∞) μ = _
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (inv_nonneg.mpr hk_pos.le)]
  have hsum_le : (eLpNorm (fun ω ↦ ∑ i ∈ Finset.range k, ‖outerComplex (u i ω) (v i ω)‖)
      ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤ (k : ℝ) * (Bu * Bv) := by
    calc (eLpNorm (fun ω ↦ ∑ i ∈ Finset.range k, ‖outerComplex (u i ω) (v i ω)‖)
            ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal
        ≤ ∑ i ∈ Finset.range k,
            (eLpNorm (fun ω ↦ ‖outerComplex (u i ω) (v i ω)‖)
              ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal :=
            eLpNorm_finsetSum_real_toReal_le (Finset.range k) _ h2q'
              (fun i hi ↦ (hmem_term i hi).norm)
      _ = ∑ i ∈ Finset.range k,
            (eLpNorm (fun ω ↦ outerComplex (u i ω) (v i ω))
              ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [eLpNorm_norm _ (hmem_term i hi).aestronglyMeasurable]; rfl
      _ ≤ ∑ _i ∈ Finset.range k, Bu * Bv := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            exact (eLpNorm_outerComplex_le_holder hq (hu i hi) (hv i hi)).trans
              (mul_le_mul (huB i hi) (hvB i hi) ENNReal.toReal_nonneg hBu)
      _ = (k : ℝ) * (Bu * Bv) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc (eLpNorm F ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal
      ≤ (eLpNorm G ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal :=
          ENNReal.toReal_mono hG_mem.eLpNorm_ne_top hdom
    _ = (k : ℝ)⁻¹ *
          (eLpNorm (fun ω ↦ ∑ i ∈ Finset.range k, ‖outerComplex (u i ω) (v i ω)‖)
            ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal := by
          rw [hG_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hk_pos.le)]
    _ ≤ (k : ℝ)⁻¹ * ((k : ℝ) * (Bu * Bv)) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hk_pos.le)
    _ = Bu * Bv := by rw [← mul_assoc, inv_mul_cancel₀ hk0, one_mul]

private lemma memLp_and_eLpNorm_batchMeanShift_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    {M K k : ℕ} {q : ℝ≥0} {w : ℕ → ℝ → ℂ} (hw : IsValidWindow M K w) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (s : ℝ) :
    MemLp (fun ω ↦ windowSum M w s • toComplexVec (processMean μ Y - runningMean M K Y k ω))
      ((4 * q : ℝ≥0) : ℝ≥0∞) μ ∧
    (eLpNorm (fun ω ↦ windowSum M w s • toComplexVec (processMean μ Y - runningMean M K Y k ω))
      ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤ constMeanC μ 𝒢 Y M K (2 * q) / Real.sqrt k := by
  let Δμ : Ω → EuclideanSpace ℂ (Fin n) := fun ω ↦
    windowSum M w s • toComplexVec (processMean μ Y - runningMean M K Y k ω)
  change MemLp Δμ ((4 * q : ℝ≥0) : ℝ≥0∞) μ ∧
    (eLpNorm Δμ ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤ constMeanC μ 𝒢 Y M K (2 * q) / Real.sqrt k
  have hw' := (isValidWindow_def M K w).mp hw
  have hM : 1 ≤ M := hw'.1.trans hw'.2.1
  have h2q_ge : (1 : ℝ≥0) ≤ 2 * q := hq.trans (le_mul_of_one_le_left' (by norm_num))
  have h4q : (1 : ℝ≥0) ≤ 4 * q := hq.trans (le_mul_of_one_le_left' (by norm_num))
  have hYc_mix := hY.sub_const (processMean μ Y)
  have hdiff_eq : (fun ω ↦ runningMean M K Y k ω - processMean μ Y) =
      fun ω ↦ ((M * k : ℝ))⁻¹ • ∑ l ∈ Finset.range ((k - 1) * K + M),
        (overlapCount M K k l : ℝ) • (Y l ω - processMean μ Y) :=
    funext fun ω ↦ runningMean_sub_processMean_eq_sum μ M K Y hk hM ω
  have hmem_run : MemLp (fun ω ↦ runningMean M K Y k ω - processMean μ Y)
      ((4 * q : ℝ≥0) : ℝ≥0∞) μ := by
    rw [hdiff_eq]
    exact (memLp_finsetSum (Finset.range ((k - 1) * K + M)) fun l _ ↦
      (hYc_mix.memLp h4q l).const_smul (overlapCount M K k l : ℝ)).const_smul ((M * k : ℝ))⁻¹
  have hmem_neg : MemLp (fun ω ↦ processMean μ Y - runningMean M K Y k ω)
      ((4 * q : ℝ≥0) : ℝ≥0∞) μ := by
    have hneg : (fun ω ↦ processMean μ Y - runningMean M K Y k ω) =
        fun ω ↦ -(runningMean M K Y k ω - processMean μ Y) :=
      funext fun ω ↦ (neg_sub _ _).symm
    rw [hneg]
    exact hmem_run.neg
  have hmem_cx : MemLp (fun ω ↦ toComplexVec (processMean μ Y - runningMean M K Y k ω))
      ((4 * q : ℝ≥0) : ℝ≥0∞) μ := by
    rw [memLp_iff, eLpNorm_toComplexVec _ hmem_neg.aestronglyMeasurable]
    exact hmem_neg.eLpNorm_lt_top
  have hmem_Δ : MemLp Δμ ((4 * q : ℝ≥0) : ℝ≥0∞) μ := hmem_cx.const_smul (windowSum M w s)
  refine ⟨hmem_Δ, ?_⟩
  have hnorm_le : ∀ ω : Ω,
      ‖Δμ ω‖ ≤ ‖Real.sqrt M * ‖runningMean M K Y k ω - processMean μ Y‖‖ := fun ω ↦ by
    dsimp only [Δμ]
    rw [norm_smul, norm_toComplexVec, norm_sub_rev,
      Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg M) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (norm_windowSum_le_sqrt hw s) (norm_nonneg _)
  have heLp_le : eLpNorm Δμ ((4 * q : ℝ≥0) : ℝ≥0∞) μ ≤
      ENNReal.ofReal (Real.sqrt M) *
        eLpNorm (fun ω ↦ runningMean M K Y k ω - processMean μ Y)
          ((4 * q : ℝ≥0) : ℝ≥0∞) μ := by
    calc eLpNorm Δμ ((4 * q : ℝ≥0) : ℝ≥0∞) μ
        ≤ eLpNorm (fun ω ↦ Real.sqrt M * ‖runningMean M K Y k ω - processMean μ Y‖)
            ((4 * q : ℝ≥0) : ℝ≥0∞) μ :=
            eLpNorm_mono_ae hmem_Δ.aestronglyMeasurable (Eventually.of_forall hnorm_le)
      _ = eLpNorm ((Real.sqrt M) • fun ω ↦ ‖runningMean M K Y k ω - processMean μ Y‖)
            ((4 * q : ℝ≥0) : ℝ≥0∞) μ := rfl
      _ = ENNReal.ofReal (Real.sqrt M) *
            eLpNorm (fun ω ↦ ‖runningMean M K Y k ω - processMean μ Y‖)
              ((4 * q : ℝ≥0) : ℝ≥0∞) μ := by
            rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (Real.sqrt_nonneg M)]
      _ = ENNReal.ofReal (Real.sqrt M) *
            eLpNorm (fun ω ↦ runningMean M K Y k ω - processMean μ Y)
              ((4 * q : ℝ≥0) : ℝ≥0∞) μ := by
            rw [eLpNorm_norm _ hmem_run.aestronglyMeasurable]
  have hmean_err : (eLpNorm (fun ω ↦ runningMean M K Y k ω - processMean μ Y)
      ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
      constMeanC μ 𝒢 Y M K (2 * q) / (Real.sqrt M * Real.sqrt k) := by
    have hfun : (fun ω ↦ runningMean M K Y k ω - processMean μ Y) =
        fun ω ↦ onlineMeanEst M K Y k ω - processMean μ Y :=
      funext fun ω ↦ by rw [onlineMeanEst_eq_runningMean M K Y hk ω]
    have hlem2 := lemma_mean_estimate_error hY hstat hw'.1 hw'.2.1 hk h2q_ge
    have hexp : (2 * (2 * q) : ℝ≥0) = 4 * q := by ring
    rw [hexp] at hlem2
    rwa [hfun]
  have hsqrtM_ne : Real.sqrt M ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
  calc (eLpNorm Δμ ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal
      ≤ (ENNReal.ofReal (Real.sqrt M) *
          eLpNorm (fun ω ↦ runningMean M K Y k ω - processMean μ Y)
            ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmem_run.eLpNorm_ne_top)
            heLp_le
    _ = Real.sqrt M *
          (eLpNorm (fun ω ↦ runningMean M K Y k ω - processMean μ Y)
            ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg M)]
    _ ≤ Real.sqrt M * (constMeanC μ 𝒢 Y M K (2 * q) / (Real.sqrt M * Real.sqrt k)) :=
          mul_le_mul_of_nonneg_left hmean_err (Real.sqrt_nonneg M)
    _ = constMeanC μ 𝒢 Y M K (2 * q) / Real.sqrt k := by
          rw [← mul_div_assoc, mul_div_mul_left _ _ hsqrtM_ne]

private lemma memLp_and_eLpNorm_batchTerm1_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    {M K k : ℕ} {q : ℝ≥0} {w : ℕ → ℝ → ℂ} (hw : IsValidWindow M K w) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (s : ℝ) :
    MemLp (fun ω ↦ (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k,
      (outerComplex (centeredSegmentFourier μ M K w Y i s ω)
        (centeredSegmentFourier μ M K w Y i s ω) - expectedSegmentSpectrum μ M K w Y s))
      ((2 * q : ℝ≥0) : ℝ≥0∞) μ ∧
    (eLpNorm (fun ω ↦ (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k,
      (outerComplex (centeredSegmentFourier μ M K w Y i s ω)
        (centeredSegmentFourier μ M K w Y i s ω) - expectedSegmentSpectrum μ M K w Y s))
      ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
      4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) *
        (constC1 μ 𝒢 Y (2 * q)) ^ 3 * constC2 μ 𝒢 Y M K (2 * q)) / Real.sqrt k := by
  let T₁ : Ω → Matrix (Fin n) (Fin n) ℂ := fun ω ↦ (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k,
    (outerComplex (centeredSegmentFourier μ M K w Y i s ω)
      (centeredSegmentFourier μ M K w Y i s ω) - expectedSegmentSpectrum μ M K w Y s)
  change MemLp T₁ ((2 * q : ℝ≥0) : ℝ≥0∞) μ ∧
    (eLpNorm T₁ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
      4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) *
        (constC1 μ 𝒢 Y (2 * q)) ^ 3 * constC2 μ 𝒢 Y M K (2 * q)) / Real.sqrt k
  have h2q : (1 : ℝ≥0) ≤ 2 * q := hq.trans (le_mul_of_one_le_left' (by norm_num))
  let W : ℕ → Ω → Matrix (Fin n) (Fin n) ℂ := fun i ω ↦
    outerComplex (centeredSegmentFourier μ M K w Y i s ω)
      (centeredSegmentFourier μ M K w Y i s ω)
  let Φbar : Matrix (Fin n) (Fin n) ℂ := expectedSegmentSpectrum μ M K w Y s
  let Wc : ℕ → Ω → Matrix (Fin n) (Fin n) ℂ := fun i ω ↦ W i ω - Φbar
  have hlem1 := lemma_L_mixing_constant_collection hY hstat hw hq s
  have hW_mix : IsDiscreteLMixing μ (segmentPast ℱ M K) (segmentFuture 𝒢 M K) W := hlem1.2.1
  have hWc_mix : IsDiscreteLMixing μ (segmentPast ℱ M K) (segmentFuture 𝒢 M K) Wc :=
    hW_mix.sub_const Φbar
  have hWc_zero : ∀ i : ℕ, ∫ ω, Wc i ω ∂μ = 0 := fun i ↦ by
    dsimp only [Wc, W, Φbar]
    rw [integral_sub (hW_mix.integrable i) (integrable_const Φbar), integral_const Φbar,
      probReal_univ, one_smul, integral_outerComplex_centeredSegmentFourier_eq hY hstat M K w i s,
      sub_self]
  have hT1_eq : T₁ = fun ω ↦ ∑ i ∈ Finset.range k, (((k : ℝ)⁻¹ : ℝ) : ℂ) • Wc i ω := by
    funext ω
    change (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, Wc i ω =
      ∑ i ∈ Finset.range k, (((k : ℝ)⁻¹ : ℝ) : ℂ) • Wc i ω
    rw [Finset.smul_sum]
    refine Finset.sum_congr (s₁ := Finset.range k) rfl fun i _ ↦ ?_
    ext a b
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  have hmem_T1 : MemLp T₁ ((2 * q : ℝ≥0) : ℝ≥0∞) μ := by
    have hT1_meas : AEStronglyMeasurable T₁ μ := by
      have hsum_meas : AEStronglyMeasurable (∑ i ∈ Finset.range k, Wc i) μ :=
        Finset.aestronglyMeasurable_sum (Finset.range k) fun i _ ↦
          (hWc_mix.memLp h2q i).aestronglyMeasurable
      have hfn : T₁ = fun ω ↦ (k : ℝ)⁻¹ • (∑ i ∈ Finset.range k, Wc i) ω := by
        funext ω; simp only [T₁, Wc, W, Φbar, Finset.sum_apply]
      rw [hfn]
      exact hsum_meas.const_smul ((k : ℝ)⁻¹)
    let G₁ : Ω → ℝ := fun ω ↦ |(k : ℝ)⁻¹| * ∑ i ∈ Finset.range k, ‖Wc i ω‖
    have hG1_mem : MemLp G₁ ((2 * q : ℝ≥0) : ℝ≥0∞) μ :=
      (memLp_finsetSum (Finset.range k) fun i _ ↦
        (hWc_mix.memLp h2q i).norm).const_mul |(k : ℝ)⁻¹|
    refine hG1_mem.of_le hT1_meas (Eventually.of_forall fun ω ↦ ?_)
    have hG1_nn : 0 ≤ G₁ ω :=
      mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    rw [Real.norm_of_nonneg hG1_nn]
    change ‖(k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, Wc i ω‖ ≤
      |(k : ℝ)⁻¹| * ∑ i ∈ Finset.range k, ‖Wc i ω‖
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _)
  refine ⟨hmem_T1, ?_⟩
  have hMWc : momentBound μ Wc (2 * q) ≤ 2 * (constC1 μ 𝒢 Y (2 * q)) ^ 2 := by
    have hsub := momentBound_sub_mean_le hW_mix h2q
    have heq : (fun i ω ↦ W i ω - ∫ ω', W 0 ω' ∂μ) = Wc := by
      ext i ω
      dsimp only [Wc, W, Φbar]
      rw [integral_outerComplex_centeredSegmentFourier_eq hY hstat M K w 0 s]
    have hMW : momentBound μ W (2 * q) ≤ (constC1 μ 𝒢 Y (2 * q)) ^ 2 := hlem1.2.2.2.2.1
    rw [heq] at hsub
    exact hsub.trans (mul_le_mul_of_nonneg_left hMW zero_le_two)
  have hGWc : mixingSum μ (segmentFuture 𝒢 M K) Wc (2 * q) ≤
      6 * constC1 μ 𝒢 Y (2 * q) * constC2 μ 𝒢 Y M K (2 * q) := by
    have hsub : mixingSum μ (segmentFuture 𝒢 M K) Wc (2 * q) =
        mixingSum μ (segmentFuture 𝒢 M K) W (2 * q) :=
      mixingSum_sub_const hW_mix Φbar (2 * q)
    exact hsub.trans_le hlem1.2.2.2.2.2
  have hbound := theorem_L_mixing_sum_matrix hWc_mix hWc_zero
    (fun _ ↦ (((k : ℝ)⁻¹ : ℝ) : ℂ)) k q hq
  rw [← hT1_eq] at hbound
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw_sum : ∑ _i ∈ Finset.range k, ‖(((k : ℝ)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (k : ℝ)⁻¹ := by
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    rw [sq, ← mul_assoc, mul_inv_cancel₀ hk0, one_mul]
  rw [hw_sum] at hbound
  have hC1_nn : 0 ≤ constC1 μ 𝒢 Y (2 * q) := by rw [constC1_def]; positivity
  have hC2_nn : 0 ≤ constC2 μ 𝒢 Y M K (2 * q) := by
    rw [constC2_def]
    exact add_nonneg (mul_nonneg (mul_nonneg zero_le_two (by positivity)) hC1_nn)
      (mul_nonneg (by positivity) (mixingSum_nonneg μ _ _ _))
  have h2q1 : (0 : ℝ) ≤ (2 * (q : ℝ) - 1) := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  let A : ℝ := 6 * (2 * (q : ℝ) - 1) *
    (constC1 μ 𝒢 Y (2 * q)) ^ 3 * constC2 μ 𝒢 Y M K (2 * q)
  have hA_nn : 0 ≤ A := by
    dsimp only [A]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h2q1) (pow_nonneg hC1_nn 3)) hC2_nn
  have hrad : 2 * (2 * (q : ℝ) - 1) * momentBound μ Wc (2 * q) *
      mixingSum μ (segmentFuture 𝒢 M K) Wc (2 * q) * (k : ℝ)⁻¹ ≤
      (4 * A) * (k : ℝ)⁻¹ := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 := mul_le_mul_of_nonneg_left hMWc (by positivity : 0 ≤ 2 * (2 * (q : ℝ) - 1))
    have h0 : 0 ≤ 2 * (2 * (q : ℝ) - 1) * (2 * (constC1 μ 𝒢 Y (2 * q)) ^ 2) :=
      mul_nonneg (by positivity) (mul_nonneg zero_le_two (sq_nonneg _))
    have h2 := mul_le_mul h1 hGWc (mixingSum_nonneg μ _ _ _) h0
    have halg : 2 * (2 * (q : ℝ) - 1) * (2 * (constC1 μ 𝒢 Y (2 * q)) ^ 2) *
        (6 * constC1 μ 𝒢 Y (2 * q) * constC2 μ 𝒢 Y M K (2 * q)) = 4 * A := by
      dsimp only [A]; ring
    exact h2.trans_eq halg
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc (eLpNorm T₁ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal
      ≤ 2 * Real.sqrt (2 * (2 * (q : ℝ) - 1) * momentBound μ Wc (2 * q) *
          mixingSum μ (segmentFuture 𝒢 M K) Wc (2 * q) * (k : ℝ)⁻¹) := hbound
    _ ≤ 2 * Real.sqrt ((4 * A) * (k : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) zero_le_two
    _ = 4 * Real.sqrt A / Real.sqrt k := by
          rw [Real.sqrt_mul (mul_nonneg (by norm_num) hA_nn), Real.sqrt_mul (by norm_num),
            hsqrt4, Real.sqrt_inv, div_eq_mul_inv]
          ring

private lemma memLp_and_theorem_main_batch {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    {M K k : ℕ} {q : ℝ≥0} {w : ℕ → ℝ → ℂ} (hw : IsValidWindow M K w) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (s : ℝ) :
    MemLp (fun ω ↦ batchSpectrumEst M K w Y k s ω -
      expectedSegmentSpectrum μ M K w Y s) q μ ∧
    (eLpNorm (fun ω ↦ batchSpectrumEst M K w Y k s ω -
      expectedSegmentSpectrum μ M K w Y s) q μ).toReal ≤
      (4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) *
        (constC1 μ 𝒢 Y (2 * q)) ^ 3 * constC2 μ 𝒢 Y M K (2 * q)) +
        2 * constC1 μ 𝒢 Y (2 * q) * constMeanC μ 𝒢 Y M K (2 * q) +
        (constMeanC μ 𝒢 Y M K (2 * q)) ^ 2) / Real.sqrt k := by
  have h2q_ge : (1 : ℝ≥0) ≤ 2 * q := hq.trans (le_mul_of_one_le_left' (by norm_num))
  have h4q : (1 : ℝ≥0) ≤ 4 * q := hq.trans (le_mul_of_one_le_left' (by norm_num))
  have h2q' : (1 : ℝ≥0∞) ≤ ((2 * q : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast h2q_ge
  let Ytilde : ℕ → Ω → EuclideanSpace ℂ (Fin n) := fun i ω ↦
    centeredSegmentFourier μ M K w Y i s ω
  let Δμ : Ω → EuclideanSpace ℂ (Fin n) := fun ω ↦
    windowSum M w s • toComplexVec (processMean μ Y - runningMean M K Y k ω)
  let T₁ : Ω → Matrix (Fin n) (Fin n) ℂ := fun ω ↦
    (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k,
      (outerComplex (Ytilde i ω) (Ytilde i ω) - expectedSegmentSpectrum μ M K w Y s)
  let T₂ : Ω → Matrix (Fin n) (Fin n) ℂ := fun ω ↦
    (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, outerComplex (Ytilde i ω) (Δμ ω)
  let T₃ : Ω → Matrix (Fin n) (Fin n) ℂ := fun ω ↦
    (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, outerComplex (Δμ ω) (Ytilde i ω)
  let T₄ : Ω → Matrix (Fin n) (Fin n) ℂ := fun ω ↦
    (k : ℝ)⁻¹ • ∑ _i ∈ Finset.range k, outerComplex (Δμ ω) (Δμ ω)
  have hYtilde_mix := (lemma_L_mixing_constant_collection hY hstat hw hq s).1
  have hYtilde_mem : ∀ i : ℕ, MemLp (Ytilde i) ((4 * q : ℝ≥0) : ℝ≥0∞) μ := fun i ↦
    hYtilde_mix.memLp h4q i
  have hC1_nn : 0 ≤ constC1 μ 𝒢 Y (2 * q) := by rw [constC1_def]; positivity
  have hYtilde_bound : ∀ i : ℕ, (eLpNorm (Ytilde i) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
      constC1 μ 𝒢 Y (2 * q) := fun i ↦ by
    dsimp only [Ytilde]
    have h1 := hYtilde_mix.eLpNorm_le_momentBound h4q i
    have h2 := momentBound_centeredSegmentFourier_le hY hstat hw h2q_ge s
    have hexp : (2 * (2 * q) : ℝ≥0) = 4 * q := by ring
    rw [hexp] at h2
    exact h1.trans h2
  have hΔ := memLp_and_eLpNorm_batchMeanShift_le hY hstat hw hk hq s
  have hΔ_mem : MemLp Δμ ((4 * q : ℝ≥0) : ℝ≥0∞) μ := hΔ.1
  have hΔ_bound : (eLpNorm Δμ ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
      constMeanC μ 𝒢 Y M K (2 * q) / Real.sqrt k := hΔ.2
  have hΔ_nn : 0 ≤ constMeanC μ 𝒢 Y M K (2 * q) / Real.sqrt k :=
    ENNReal.toReal_nonneg.trans hΔ_bound
  have hT1 := memLp_and_eLpNorm_batchTerm1_le hY hstat hw hk hq s
  have hT2 := eLpNorm_avg_outerComplex_le hk hq (fun i _ ↦ hYtilde_mem i) (fun _ _ ↦ hΔ_mem)
    hC1_nn (fun i _ ↦ hYtilde_bound i) (fun _ _ ↦ hΔ_bound)
  have hT3 := eLpNorm_avg_outerComplex_le hk hq (fun _ _ ↦ hΔ_mem) (fun i _ ↦ hYtilde_mem i)
    hΔ_nn (fun _ _ ↦ hΔ_bound) (fun i _ ↦ hYtilde_bound i)
  have hT4 := eLpNorm_avg_outerComplex_le hk hq (fun _ _ ↦ hΔ_mem) (fun _ _ ↦ hΔ_mem)
    hΔ_nn (fun _ _ ↦ hΔ_bound) (fun _ _ ↦ hΔ_bound)
  have hT4_le : (eLpNorm T₄ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
      (constMeanC μ 𝒢 Y M K (2 * q)) ^ 2 / Real.sqrt k := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hsqrt_le : Real.sqrt k ≤ (k : ℝ) := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      exact Real.sqrt_le_iff.mpr ⟨hk_pos.le, by nlinarith⟩
    have hsq_eq : (constMeanC μ 𝒢 Y M K (2 * q) / Real.sqrt k) *
        (constMeanC μ 𝒢 Y M K (2 * q) / Real.sqrt k) =
        (constMeanC μ 𝒢 Y M K (2 * q)) ^ 2 / k := by
      rw [div_mul_div_comm, ← sq, ← sq, Real.sq_sqrt hk_pos.le]
    calc (eLpNorm T₄ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal
        ≤ (constMeanC μ 𝒢 Y M K (2 * q) / Real.sqrt k) *
            (constMeanC μ 𝒢 Y M K (2 * q) / Real.sqrt k) := hT4.2
      _ = (constMeanC μ 𝒢 Y M K (2 * q)) ^ 2 / k := hsq_eq
      _ ≤ (constMeanC μ 𝒢 Y M K (2 * q)) ^ 2 / Real.sqrt k :=
            div_le_div_of_nonneg_left (sq_nonneg _) (Real.sqrt_pos.mpr hk_pos) hsqrt_le
  let D : Ω → Matrix (Fin n) (Fin n) ℂ := fun ω ↦
    batchSpectrumEst M K w Y k s ω - expectedSegmentSpectrum μ M K w Y s
  have hD_eq : D = fun ω ↦ T₁ ω + T₂ ω + T₃ ω + T₄ ω :=
    funext fun ω ↦ batchSpectrumEst_sub_expected_eq μ M K w Y hk s ω
  have hD_meas : AEStronglyMeasurable D μ := by
    rw [hD_eq]
    exact ((hT1.1.aestronglyMeasurable.add hT2.1.aestronglyMeasurable).add
      hT3.1.aestronglyMeasurable).add hT4.1.aestronglyMeasurable
  have hD_norm_mem : MemLp (fun ω ↦ ‖D ω‖) ((2 * q : ℝ≥0) : ℝ≥0∞) μ := by
    have hdom_mem : MemLp (fun ω ↦ ‖T₁ ω‖ + ‖T₂ ω‖ + ‖T₃ ω‖ + ‖T₄ ω‖)
        ((2 * q : ℝ≥0) : ℝ≥0∞) μ :=
      ((hT1.1.norm.add hT2.1.norm).add hT3.1.norm).add hT4.1.norm
    refine hdom_mem.of_le hD_meas.norm (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (add_nonneg (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (norm_nonneg _)) (norm_nonneg _)), hD_eq]
    calc ‖T₁ ω + T₂ ω + T₃ ω + T₄ ω‖
        ≤ ‖T₁ ω + T₂ ω + T₃ ω‖ + ‖T₄ ω‖ := norm_add_le _ _
      _ ≤ ‖T₁ ω + T₂ ω‖ + ‖T₃ ω‖ + ‖T₄ ω‖ := add_le_add_left (norm_add_le _ _) _
      _ ≤ ‖T₁ ω‖ + ‖T₂ ω‖ + ‖T₃ ω‖ + ‖T₄ ω‖ :=
            add_le_add_left (add_le_add_left (norm_add_le _ _) _) _
  have hD_norm_2q : eLpNorm D ((2 * q : ℝ≥0) : ℝ≥0∞) μ =
      eLpNorm (fun ω ↦ ‖D ω‖) ((2 * q : ℝ≥0) : ℝ≥0∞) μ :=
    (eLpNorm_norm D hD_meas).symm
  have hD_norm_q : eLpNorm D q μ = eLpNorm (fun ω ↦ ‖D ω‖) q μ :=
    (eLpNorm_norm D hD_meas).symm
  have hq_le_2q : (q : ℝ≥0∞) ≤ ((2 * q : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast (le_mul_of_one_le_left' (a := q) (by norm_num : (1 : ℝ≥0) ≤ 2))
  have hD_mem_q : MemLp D q μ := by
    rw [memLp_iff, hD_norm_q]
    exact (eLpNorm_le_eLpNorm_of_exponent_le (f := fun ω ↦ ‖D ω‖) hq_le_2q).trans_lt
      hD_norm_mem.eLpNorm_lt_top
  refine ⟨hD_mem_q, ?_⟩
  have hD_2q : (eLpNorm D ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
      (4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) *
        (constC1 μ 𝒢 Y (2 * q)) ^ 3 * constC2 μ 𝒢 Y M K (2 * q)) +
        2 * constC1 μ 𝒢 Y (2 * q) * constMeanC μ 𝒢 Y M K (2 * q) +
        (constMeanC μ 𝒢 Y M K (2 * q)) ^ 2) / Real.sqrt k := by
    have htri : eLpNorm (fun ω ↦ ‖D ω‖) ((2 * q : ℝ≥0) : ℝ≥0∞) μ ≤
        eLpNorm (fun ω ↦ ‖T₁ ω‖ + ‖T₂ ω‖ + ‖T₃ ω‖ + ‖T₄ ω‖) ((2 * q : ℝ≥0) : ℝ≥0∞) μ :=
      eLpNorm_mono_ae hD_meas.norm (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _),
          Real.norm_of_nonneg (add_nonneg (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
            (norm_nonneg _)) (norm_nonneg _)), hD_eq]
        calc ‖T₁ ω + T₂ ω + T₃ ω + T₄ ω‖
            ≤ ‖T₁ ω + T₂ ω + T₃ ω‖ + ‖T₄ ω‖ := norm_add_le _ _
          _ ≤ ‖T₁ ω + T₂ ω‖ + ‖T₃ ω‖ + ‖T₄ ω‖ := add_le_add_left (norm_add_le _ _) _
          _ ≤ ‖T₁ ω‖ + ‖T₂ ω‖ + ‖T₃ ω‖ + ‖T₄ ω‖ :=
                add_le_add_left (add_le_add_left (norm_add_le _ _) _) _)
    have htri_sum : eLpNorm (fun ω ↦ ‖T₁ ω‖ + ‖T₂ ω‖ + ‖T₃ ω‖ + ‖T₄ ω‖)
        ((2 * q : ℝ≥0) : ℝ≥0∞) μ ≤
        eLpNorm (fun ω ↦ ‖T₁ ω‖) ((2 * q : ℝ≥0) : ℝ≥0∞) μ +
          eLpNorm (fun ω ↦ ‖T₂ ω‖) ((2 * q : ℝ≥0) : ℝ≥0∞) μ +
          eLpNorm (fun ω ↦ ‖T₃ ω‖) ((2 * q : ℝ≥0) : ℝ≥0∞) μ +
          eLpNorm (fun ω ↦ ‖T₄ ω‖) ((2 * q : ℝ≥0) : ℝ≥0∞) μ :=
      (eLpNorm_add_le h2q').trans
        (add_le_add_left ((eLpNorm_add_le h2q').trans
          (add_le_add_left (eLpNorm_add_le h2q') _)) _)
    have hne12 : eLpNorm T₁ ((2 * q : ℝ≥0) : ℝ≥0∞) μ +
        eLpNorm T₂ ((2 * q : ℝ≥0) : ℝ≥0∞) μ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hT1.1.eLpNorm_ne_top, hT2.1.eLpNorm_ne_top⟩
    have hne123 : eLpNorm T₁ ((2 * q : ℝ≥0) : ℝ≥0∞) μ + eLpNorm T₂ ((2 * q : ℝ≥0) : ℝ≥0∞) μ +
        eLpNorm T₃ ((2 * q : ℝ≥0) : ℝ≥0∞) μ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hne12, hT3.1.eLpNorm_ne_top⟩
    have hne1234 : eLpNorm T₁ ((2 * q : ℝ≥0) : ℝ≥0∞) μ + eLpNorm T₂ ((2 * q : ℝ≥0) : ℝ≥0∞) μ +
        eLpNorm T₃ ((2 * q : ℝ≥0) : ℝ≥0∞) μ + eLpNorm T₄ ((2 * q : ℝ≥0) : ℝ≥0∞) μ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hne123, hT4.1.eLpNorm_ne_top⟩
    have hreal : (eLpNorm D ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
        (eLpNorm T₁ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal +
          (eLpNorm T₂ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal +
          (eLpNorm T₃ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal +
          (eLpNorm T₄ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal := by
      rw [hD_norm_2q]
      rw [eLpNorm_norm T₁ hT1.1.aestronglyMeasurable, eLpNorm_norm T₂ hT2.1.aestronglyMeasurable,
        eLpNorm_norm T₃ hT3.1.aestronglyMeasurable, eLpNorm_norm T₄ hT4.1.aestronglyMeasurable]
        at htri_sum
      calc (eLpNorm (fun ω ↦ ‖D ω‖) ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal
          ≤ (eLpNorm T₁ ((2 * q : ℝ≥0) : ℝ≥0∞) μ + eLpNorm T₂ ((2 * q : ℝ≥0) : ℝ≥0∞) μ +
              eLpNorm T₃ ((2 * q : ℝ≥0) : ℝ≥0∞) μ + eLpNorm T₄ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal :=
              ENNReal.toReal_mono hne1234 (htri.trans htri_sum)
        _ = (eLpNorm T₁ ((2 * q : ℝ≥0) : ℝ≥0∞) μ + eLpNorm T₂ ((2 * q : ℝ≥0) : ℝ≥0∞) μ +
              eLpNorm T₃ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal +
              (eLpNorm T₄ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal :=
              ENNReal.toReal_add hne123 hT4.1.eLpNorm_ne_top
        _ = (eLpNorm T₁ ((2 * q : ℝ≥0) : ℝ≥0∞) μ + eLpNorm T₂ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal +
              (eLpNorm T₃ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal +
              (eLpNorm T₄ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal := by
              rw [ENNReal.toReal_add hne12 hT3.1.eLpNorm_ne_top]
        _ = (eLpNorm T₁ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal +
              (eLpNorm T₂ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal +
              (eLpNorm T₃ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal +
              (eLpNorm T₄ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal := by
              rw [ENNReal.toReal_add hT1.1.eLpNorm_ne_top hT2.1.eLpNorm_ne_top]
    have hsum_terms : (eLpNorm T₁ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal +
        (eLpNorm T₂ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal +
        (eLpNorm T₃ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal +
        (eLpNorm T₄ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
        (4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) *
          (constC1 μ 𝒢 Y (2 * q)) ^ 3 * constC2 μ 𝒢 Y M K (2 * q)) +
          2 * constC1 μ 𝒢 Y (2 * q) * constMeanC μ 𝒢 Y M K (2 * q) +
          (constMeanC μ 𝒢 Y M K (2 * q)) ^ 2) / Real.sqrt k := by
      have h2 := hT2.2
      have h3 := hT3.2
      rw [← mul_div_assoc] at h2
      rw [div_mul_eq_mul_div, mul_comm (constMeanC μ 𝒢 Y M K (2 * q)) _] at h3
      have hsum := add_le_add (add_le_add (add_le_add hT1.2 h2) h3) hT4_le
      have halg : 4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) *
            (constC1 μ 𝒢 Y (2 * q)) ^ 3 * constC2 μ 𝒢 Y M K (2 * q)) / Real.sqrt k +
          constC1 μ 𝒢 Y (2 * q) * constMeanC μ 𝒢 Y M K (2 * q) / Real.sqrt k +
          constC1 μ 𝒢 Y (2 * q) * constMeanC μ 𝒢 Y M K (2 * q) / Real.sqrt k +
          (constMeanC μ 𝒢 Y M K (2 * q)) ^ 2 / Real.sqrt k =
          (4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) *
            (constC1 μ 𝒢 Y (2 * q)) ^ 3 * constC2 μ 𝒢 Y M K (2 * q)) +
            2 * constC1 μ 𝒢 Y (2 * q) * constMeanC μ 𝒢 Y M K (2 * q) +
            (constMeanC μ 𝒢 Y M K (2 * q)) ^ 2) / Real.sqrt k := by
        ring
      exact hsum.trans_eq halg
    exact hreal.trans hsum_terms
  have hmon : (eLpNorm D q μ).toReal ≤ (eLpNorm D ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal := by
    rw [hD_norm_q, hD_norm_2q]
    exact ENNReal.toReal_mono hD_norm_mem.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (f := fun ω ↦ ‖D ω‖) hq_le_2q)
  exact hmon.trans hD_2q

/-- The batch spectrum estimation error $\hat{\mathbf{\Phi}}_k(s) - \bar{\Phi}(s)$ belongs to
$L^q(\mu)$ for $k \ge 1$ and $q \ge 1$. -/
lemma memLp_batchSpectrumEst_sub_expected {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    {M K k : ℕ} {q : ℝ≥0} {w : ℕ → ℝ → ℂ} (hw : IsValidWindow M K w) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (s : ℝ) :
    MemLp (fun ω ↦ batchSpectrumEst M K w Y k s ω -
      expectedSegmentSpectrum μ M K w Y s) q μ :=
  (memLp_and_theorem_main_batch hY hstat hw hk hq s).1

/-- Non-asymptotic $L^q$ concentration bound for the batch spectrum estimator
$\hat{\mathbf{\Phi}}_k(s)$ around $\bar{\Phi}(s)$ for $k \ge 1$ and $q \ge 1$. -/
theorem theorem_main_batch {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    {M K k : ℕ} {q : ℝ≥0} {w : ℕ → ℝ → ℂ} (hw : IsValidWindow M K w) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (s : ℝ) :
    (eLpNorm (fun ω ↦ batchSpectrumEst M K w Y k s ω -
      expectedSegmentSpectrum μ M K w Y s) q μ).toReal ≤
      (4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) *
        (constC1 μ 𝒢 Y (2 * q)) ^ 3 * constC2 μ 𝒢 Y M K (2 * q)) +
        2 * constC1 μ 𝒢 Y (2 * q) * constMeanC μ 𝒢 Y M K (2 * q) +
        (constMeanC μ 𝒢 Y M K (2 * q)) ^ 2) / Real.sqrt k :=
  (memLp_and_theorem_main_batch hY hstat hw hk hq s).2

end BatchAnalysis

end Papers.arxiv_2504_00217
