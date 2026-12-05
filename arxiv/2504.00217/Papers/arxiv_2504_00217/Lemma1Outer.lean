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

public import Papers.arxiv_2504_00217.Lemma1AndLemma2

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Outer-Product $L$-Mixing Inheritance and Complete Lemma 1

Completes Lemma 1 (`lem:L-mixing_constant_collection`, Section 4.1) of Zheng and Lamperski
(`arXiv:2504.00217v2`) for the matrix-valued outer product
$\tilde{\mathbf{y}}_i(s)\tilde{\mathbf{y}}_i(s)^\star$:
- `Papers.arxiv_2504_00217.momentBound_outerCenteredSegmentFourier_le`:
  $M_{2q}(\tilde{\mathbf{y}}(s)\tilde{\mathbf{y}}(s)^\star) \le c_{1,2q}^2$.
- `Papers.arxiv_2504_00217.isDiscreteLMixing_and_mixingSum_outerCenteredSegmentFourier_le`:
  $L$-mixing inheritance and
  $\Gamma_{d,2q}(\tilde{\mathbf{y}}(s)\tilde{\mathbf{y}}(s)^\star) \le 6 c_{1,2q} c_{2,2q}$.
- `Papers.arxiv_2504_00217.lemma_L_mixing_constant_collection`: bundled statement of all four
  bounds of Lemma 1 (`lem:L-mixing_constant_collection`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_00217

section OuterLemma1

variable {n : ℕ}

private lemma memLp_outerComplex_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → EuclideanSpace ℂ (Fin n)} {q : ℝ≥0} (hq : 1 ≤ q)
    (hf : MemLp f ((4 * q : ℝ≥0) : ℝ≥0∞) μ) :
    MemLp (fun ω ↦ outerComplex (f ω) (f ω)) ((2 * q : ℝ≥0) : ℝ≥0∞) μ := by
  have hae : AEStronglyMeasurable (fun ω ↦ outerComplex (f ω) (f ω)) μ :=
    continuous_outerComplex.comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.prodMk hf.aestronglyMeasurable)
  have hnorm_eq : (fun ω ↦ ‖outerComplex (f ω) (f ω)‖) = fun ω ↦ ‖f ω‖ ^ 2 :=
    funext fun ω ↦ (norm_outerComplex _ _).trans (sq _).symm
  have hsq_mem : MemLp (fun ω ↦ ‖f ω‖ ^ 2) ((2 * q : ℝ≥0) : ℝ≥0∞) μ := by
    have hsq_fn : (fun ω ↦ ‖f ω‖ ^ 2) = fun ω ↦ ‖f ω‖ * ‖f ω‖ := funext fun ω ↦ sq _
    rw [hsq_fn]
    exact memLp_mul_of_memLp_four hq hf.norm hf.norm
  rw [memLp_iff]
  exact ((eLpNorm_norm (fun ω ↦ outerComplex (f ω) (f ω)) hae).symm.trans
    (by rw [hnorm_eq])).trans_lt hsq_mem.eLpNorm_lt_top

/-- Moment bound $M_{2q}(\tilde{\mathbf{y}}(s)\tilde{\mathbf{y}}(s)^\star) \le c_{1,2q}^2$
from Lemma 1 (`lem:L-mixing_constant_collection`). -/
theorem momentBound_outerCenteredSegmentFourier_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    {M K : ℕ} {q : ℝ≥0} {w : ℕ → ℝ → ℂ} (hw : IsValidWindow M K w) (hq : 1 ≤ q)
    (s : ℝ) :
    momentBound μ (fun i ω ↦
      outerComplex (centeredSegmentFourier μ M K w Y i s ω)
        (centeredSegmentFourier μ M K w Y i s ω)) (2 * q) ≤
      (constC1 μ 𝒢 Y (2 * q)) ^ 2 := by
  have h2q_ge1 : (1 : ℝ≥0) ≤ 2 * q := hq.trans (by rw [two_mul]; exact le_self_add)
  have h4q_nn : (1 : ℝ≥0) ≤ 4 * q :=
    hq.trans (le_mul_of_one_le_left' (by norm_num))
  have hU_prop := isDiscreteLMixing_and_mixingSum_centeredSegmentFourier_le
    hY hstat hw h2q_ge1 s
  have hU_mix := hU_prop.1
  have h4 : (4 * q : ℝ≥0) = 2 * (2 * q) := by ring
  have hM4q : momentBound μ (fun i ω ↦ centeredSegmentFourier μ M K w Y i s ω) (4 * q) ≤
      constC1 μ 𝒢 Y (2 * q) := by
    rw [h4]
    exact momentBound_centeredSegmentFourier_le hY hstat hw h2q_ge1 s
  refine momentBound_le_of_bound (sq_nonneg _) (fun i ↦ ?_) (fun i ↦ ?_)
  · have hmem4q :
        MemLp (fun ω ↦ centeredSegmentFourier μ M K w Y i s ω) ((4 * q : ℝ≥0) : ℝ≥0∞) μ :=
      hU_mix.memLp h4q_nn i
    have hnorm_eq : (fun ω ↦ ‖outerComplex (centeredSegmentFourier μ M K w Y i s ω)
        (centeredSegmentFourier μ M K w Y i s ω)‖) =
        fun ω ↦ ‖centeredSegmentFourier μ M K w Y i s ω‖ ^ 2 :=
      funext fun ω ↦ (norm_outerComplex _ _).trans (sq _).symm
    have hae_meas : AEStronglyMeasurable
        (fun ω ↦ outerComplex (centeredSegmentFourier μ M K w Y i s ω)
          (centeredSegmentFourier μ M K w Y i s ω)) μ :=
      continuous_outerComplex.comp_aestronglyMeasurable
        (hmem4q.aestronglyMeasurable.prodMk hmem4q.aestronglyMeasurable)
    have heLp_eq : eLpNorm (fun ω ↦ outerComplex (centeredSegmentFourier μ M K w Y i s ω)
        (centeredSegmentFourier μ M K w Y i s ω)) ((2 * q : ℝ≥0) : ℝ≥0∞) μ =
        eLpNorm (fun ω ↦ ‖centeredSegmentFourier μ M K w Y i s ω‖ ^ 2)
          ((2 * q : ℝ≥0) : ℝ≥0∞) μ :=
      (eLpNorm_norm (fun ω ↦ outerComplex (centeredSegmentFourier μ M K w Y i s ω)
        (centeredSegmentFourier μ M K w Y i s ω)) hae_meas).symm.trans (by rw [hnorm_eq])
    have hsq_le := eLpNorm_norm_sq_le hq hmem4q
    have hU_le : (eLpNorm (fun ω ↦ centeredSegmentFourier μ M K w Y i s ω)
        ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤ constC1 μ 𝒢 Y (2 * q) :=
      (hU_mix.eLpNorm_le_momentBound h4q_nn i).trans hM4q
    calc (eLpNorm (fun ω ↦ outerComplex (centeredSegmentFourier μ M K w Y i s ω)
            (centeredSegmentFourier μ M K w Y i s ω)) ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal
        = (eLpNorm (fun ω ↦ ‖centeredSegmentFourier μ M K w Y i s ω‖ ^ 2)
            ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal := by rw [heLp_eq]
      _ ≤ ((eLpNorm (fun ω ↦ centeredSegmentFourier μ M K w Y i s ω)
            ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal) ^ 2 := hsq_le
      _ ≤ (constC1 μ 𝒢 Y (2 * q)) ^ 2 :=
          pow_le_pow_left₀ ENNReal.toReal_nonneg hU_le 2
  · have hmem4q :
        MemLp (fun ω ↦ centeredSegmentFourier μ M K w Y i s ω) ((4 * q : ℝ≥0) : ℝ≥0∞) μ :=
      hU_mix.memLp h4q_nn i
    exact (memLp_outerComplex_of_memLp_four hq hmem4q).eLpNorm_ne_top

private lemma mixingCoeff_outer_le_four_mul {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {U : ℕ → Ω → EuclideanSpace ℂ (Fin n)}
    (hU : IsDiscreteLMixing μ ℱ 𝒢 U) {q : ℝ≥0} (hq : 1 ≤ q) (l : ℕ) :
    mixingCoeff μ 𝒢 (fun i ω ↦ outerComplex (U i ω) (U i ω)) (2 * q) l ≤
      4 * momentBound μ U (4 * q) * mixingCoeff μ 𝒢 U (4 * q) l := by
  have h2q_nn : (1 : ℝ≥0) ≤ 2 * q := hq.trans (by rw [two_mul]; exact le_self_add)
  have h4q_nn : (1 : ℝ≥0) ≤ 4 * q :=
    hq.trans (le_mul_of_one_le_left' (by norm_num))
  have h2q_inf : (1 : ℝ≥0∞) ≤ ((2 * q : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast h2q_nn
  have h4q_inf : (1 : ℝ≥0∞) ≤ ((4 * q : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast h4q_nn
  let W : ℕ → Ω → Matrix (Fin n) (Fin n) ℂ := fun i ω ↦ outerComplex (U i ω) (U i ω)
  have hrhs_nn : 0 ≤ 4 * momentBound μ U (4 * q) * mixingCoeff μ 𝒢 U (4 * q) l :=
    mul_nonneg (mul_nonneg (by norm_num) (momentBound_nonneg μ U _))
      (mixingCoeff_nonneg μ 𝒢 U _ _)
  have hW_mem : ∀ i : ℕ, MemLp (W i) ((2 * q : ℝ≥0) : ℝ≥0∞) μ := fun i ↦
    memLp_outerComplex_of_memLp_four hq (hU.memLp h4q_nn i)
  refine mixingCoeff_le_of_bound hrhs_nn (fun i hli ↦ ?_) (fun i _ ↦ ?_)
  · let V : Ω → EuclideanSpace ℂ (Fin n) := μ[U i | 𝒢 (i - l)]
    let What : Ω → Matrix (Fin n) (Fin n) ℂ := fun ω ↦ outerComplex (V ω) (V ω)
    have hUi : MemLp (U i) ((4 * q : ℝ≥0) : ℝ≥0∞) μ := hU.memLp h4q_nn i
    have hVi : MemLp V ((4 * q : ℝ≥0) : ℝ≥0∞) μ := hUi.condExp h4q_inf
    have hWhat_meas : StronglyMeasurable[𝒢 (i - l)] What :=
      continuous_outerComplex.comp_stronglyMeasurable
        (stronglyMeasurable_condExp.prodMk stronglyMeasurable_condExp)
    have hWhat_mem : MemLp What ((2 * q : ℝ≥0) : ℝ≥0∞) μ :=
      memLp_outerComplex_of_memLp_four hq hVi
    have hWi_mem : MemLp (W i) ((2 * q : ℝ≥0) : ℝ≥0∞) μ := hW_mem i
    have hce_le := eLpNorm_sub_condExp_le_two_mul_sub (μ := μ)
      (hU.pastFuture.future_le (i - l)) h2q_nn hWi_mem hWhat_mem hWhat_meas
    have hne_rhs : 2 * eLpNorm (fun ω ↦ W i ω - What ω) ((2 * q : ℝ≥0) : ℝ≥0∞) μ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top (hWi_mem.sub hWhat_mem).eLpNorm_ne_top
    have hstep1 : (eLpNorm (fun ω ↦ W i ω - (μ[W i | 𝒢 (i - l)]) ω)
        ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
        2 * (eLpNorm (fun ω ↦ W i ω - What ω) ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal :=
      (ENNReal.toReal_mono hne_rhs hce_le).trans_eq (by simp)
    have hpt : ∀ ω : Ω, ‖W i ω - What ω‖ ≤ ‖‖U i ω - V ω‖ * (‖U i ω‖ + ‖V ω‖)‖ := fun ω ↦
      (norm_outerComplex_sub_outerComplex_le (U i ω) (V ω)).trans
        (le_of_eq (Real.norm_of_nonneg
          (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))).symm)
    have hmem_dom := memLp_mul_of_memLp_four hq (hUi.sub hVi).norm (hUi.norm.add hVi.norm)
    have hdom : eLpNorm (fun ω ↦ W i ω - What ω) ((2 * q : ℝ≥0) : ℝ≥0∞) μ ≤
        eLpNorm (fun ω ↦ ‖U i ω - V ω‖ * (‖U i ω‖ + ‖V ω‖)) ((2 * q : ℝ≥0) : ℝ≥0∞) μ :=
      eLpNorm_mono_ae (hWi_mem.sub hWhat_mem).aestronglyMeasurable (Eventually.of_forall hpt)
    have hhol := eLpNorm_mul_le_holder hq (hUi.sub hVi).norm (hUi.norm.add hVi.norm)
    have hsum_norm : (eLpNorm (fun ω ↦ ‖U i ω‖ + ‖V ω‖) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
        (eLpNorm (fun ω ↦ ‖U i ω‖) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal +
          (eLpNorm (fun ω ↦ ‖V ω‖) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal := by
      have htri : eLpNorm (fun ω ↦ ‖U i ω‖ + ‖V ω‖) ((4 * q : ℝ≥0) : ℝ≥0∞) μ ≤
          eLpNorm (fun ω ↦ ‖U i ω‖) ((4 * q : ℝ≥0) : ℝ≥0∞) μ +
            eLpNorm (fun ω ↦ ‖V ω‖) ((4 * q : ℝ≥0) : ℝ≥0∞) μ :=
        eLpNorm_add_le h4q_inf
      have hne : eLpNorm (fun ω ↦ ‖U i ω‖) ((4 * q : ℝ≥0) : ℝ≥0∞) μ +
          eLpNorm (fun ω ↦ ‖V ω‖) ((4 * q : ℝ≥0) : ℝ≥0∞) μ ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨hUi.norm.eLpNorm_ne_top, hVi.norm.eLpNorm_ne_top⟩
      exact (ENNReal.toReal_mono hne htri).trans_eq (ENNReal.toReal_add
        hUi.norm.eLpNorm_ne_top hVi.norm.eLpNorm_ne_top)
    have hV_le_U : (eLpNorm (fun ω ↦ ‖V ω‖) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
        (eLpNorm (fun ω ↦ ‖U i ω‖) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal := by
      rw [eLpNorm_norm _ hVi.aestronglyMeasurable, eLpNorm_norm _ hUi.aestronglyMeasurable]
      exact ENNReal.toReal_mono hUi.eLpNorm_ne_top (eLpNorm_condExp_le_eLpNorm (U i) h4q_inf)
    have hU_le_M : (eLpNorm (fun ω ↦ ‖U i ω‖) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
        momentBound μ U (4 * q) := by
      rw [eLpNorm_norm _ hUi.aestronglyMeasurable]
      exact hU.eLpNorm_le_momentBound h4q_nn i
    have hdiff_le_G :
        (eLpNorm (fun ω ↦ ‖U i ω - V ω‖) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
        mixingCoeff μ 𝒢 U (4 * q) l := by
      change (eLpNorm (fun ω ↦ ‖(U i - V) ω‖) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤ _
      rw [eLpNorm_norm _ (hUi.sub hVi).aestronglyMeasurable]
      exact hU.eLpNorm_sub_condExp_le_mixingCoeff h4q_nn hli
    have hstep2 : (eLpNorm (fun ω ↦ W i ω - What ω) ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
        mixingCoeff μ 𝒢 U (4 * q) l * (2 * momentBound μ U (4 * q)) := by
      calc (eLpNorm (fun ω ↦ W i ω - What ω) ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal
          ≤ (eLpNorm (fun ω ↦ ‖U i ω - V ω‖ * (‖U i ω‖ + ‖V ω‖))
              ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal :=
            ENNReal.toReal_mono hmem_dom.eLpNorm_ne_top hdom
        _ ≤ (eLpNorm (fun ω ↦ ‖U i ω - V ω‖) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal *
              (eLpNorm (fun ω ↦ ‖U i ω‖ + ‖V ω‖) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal := hhol
        _ ≤ mixingCoeff μ 𝒢 U (4 * q) l * (2 * momentBound μ U (4 * q)) :=
            mul_le_mul hdiff_le_G (by linarith) ENNReal.toReal_nonneg
              (mixingCoeff_nonneg μ 𝒢 U _ _)
    calc (eLpNorm (fun ω ↦ W i ω - (μ[W i | 𝒢 (i - l)]) ω) ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal
        ≤ 2 * (eLpNorm (fun ω ↦ W i ω - What ω) ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal := hstep1
      _ ≤ 2 * (mixingCoeff μ 𝒢 U (4 * q) l * (2 * momentBound μ U (4 * q))) := by linarith
      _ = 4 * momentBound μ U (4 * q) * mixingCoeff μ 𝒢 U (4 * q) l := by ring
  · exact ((hW_mem i).sub ((hW_mem i).condExp h2q_inf)).eLpNorm_ne_top

/-- $L$-mixing property and $\Gamma_{d,2q}(\tilde{\mathbf{y}}(s)\tilde{\mathbf{y}}(s)^\star) \le
6 c_{1,2q} c_{2,2q}$ from Lemma 1 (`lem:L-mixing_constant_collection`). -/
theorem isDiscreteLMixing_and_mixingSum_outerCenteredSegmentFourier_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    {M K : ℕ} {q : ℝ≥0} {w : ℕ → ℝ → ℂ} (hw : IsValidWindow M K w) (hq : 1 ≤ q)
    (s : ℝ) :
    IsDiscreteLMixing μ (segmentPast ℱ M K) (segmentFuture 𝒢 M K)
      (fun i ω ↦ outerComplex (centeredSegmentFourier μ M K w Y i s ω)
        (centeredSegmentFourier μ M K w Y i s ω)) ∧
    mixingSum μ (segmentFuture 𝒢 M K)
      (fun i ω ↦ outerComplex (centeredSegmentFourier μ M K w Y i s ω)
        (centeredSegmentFourier μ M K w Y i s ω)) (2 * q) ≤
      6 * constC1 μ 𝒢 Y (2 * q) * constC2 μ 𝒢 Y M K (2 * q) := by
  have h2q_ge1 : (1 : ℝ≥0) ≤ 2 * q := hq.trans (by rw [two_mul]; exact le_self_add)
  have hU_prop := isDiscreteLMixing_and_mixingSum_centeredSegmentFourier_le
    hY hstat hw h2q_ge1 s
  have hU_mix := hU_prop.1
  let U : ℕ → Ω → EuclideanSpace ℂ (Fin n) :=
    fun i ω ↦ centeredSegmentFourier μ M K w Y i s ω
  let W : ℕ → Ω → Matrix (Fin n) (Fin n) ℂ := fun i ω ↦ outerComplex (U i ω) (U i ω)
  have hW_mom_lt : ∀ {r : ℝ≥0}, 1 ≤ r →
      ⨆ i : ℕ, eLpNorm (W i) ((2 * r : ℝ≥0) : ℝ≥0∞) μ < ⊤ := fun {r} hr ↦ by
    have h4r_nn : (1 : ℝ≥0) ≤ 4 * r :=
      hr.trans (le_mul_of_one_le_left' (by norm_num))
    refine (iSup_le fun i ↦ ?_).trans_lt
      (ENNReal.ofReal_lt_top (r := (momentBound μ U (4 * r)) ^ 2))
    have hUi : MemLp (U i) ((4 * r : ℝ≥0) : ℝ≥0∞) μ := hU_mix.memLp h4r_nn i
    have hae : AEStronglyMeasurable (W i) μ :=
      continuous_outerComplex.comp_aestronglyMeasurable
        (hUi.aestronglyMeasurable.prodMk hUi.aestronglyMeasurable)
    have hnorm_eq : (fun ω ↦ ‖W i ω‖) = fun ω ↦ ‖U i ω‖ ^ 2 :=
      funext fun ω ↦ (norm_outerComplex _ _).trans (sq _).symm
    have hsq_mem : MemLp (fun ω ↦ ‖U i ω‖ ^ 2) ((2 * r : ℝ≥0) : ℝ≥0∞) μ := by
      have hsq_fn : (fun ω ↦ ‖U i ω‖ ^ 2) = fun ω ↦ ‖U i ω‖ * ‖U i ω‖ := funext fun ω ↦ sq _
      rw [hsq_fn]
      exact memLp_mul_of_memLp_four hr hUi.norm hUi.norm
    have hsq_le := eLpNorm_norm_sq_le hr hUi
    have hU_le : (eLpNorm (U i) ((4 * r : ℝ≥0) : ℝ≥0∞) μ).toReal ≤ momentBound μ U (4 * r) :=
      hU_mix.eLpNorm_le_momentBound h4r_nn i
    calc eLpNorm (W i) ((2 * r : ℝ≥0) : ℝ≥0∞) μ
        = eLpNorm (fun ω ↦ ‖U i ω‖ ^ 2) ((2 * r : ℝ≥0) : ℝ≥0∞) μ :=
          (eLpNorm_norm (W i) hae).symm.trans (by rw [hnorm_eq])
      _ = ENNReal.ofReal (eLpNorm (fun ω ↦ ‖U i ω‖ ^ 2) ((2 * r : ℝ≥0) : ℝ≥0∞) μ).toReal :=
          (ENNReal.ofReal_toReal hsq_mem.eLpNorm_ne_top).symm
      _ ≤ ENNReal.ofReal (((eLpNorm (U i) ((4 * r : ℝ≥0) : ℝ≥0∞) μ).toReal) ^ 2) :=
          ENNReal.ofReal_le_ofReal hsq_le
      _ ≤ ENNReal.ofReal ((momentBound μ U (4 * r)) ^ 2) :=
          ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ENNReal.toReal_nonneg hU_le 2)
  have hW_mix : IsDiscreteLMixing μ (segmentPast ℱ M K) (segmentFuture 𝒢 M K) W := by
    rw [isDiscreteLMixing_def]
    refine ⟨hU_mix.pastFuture, fun i ↦ continuous_outerComplex.comp_stronglyMeasurable
        ((hU_mix.stronglyMeasurable i).prodMk (hU_mix.stronglyMeasurable i)),
      fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · have hr2 : r ≤ 2 * r := by rw [two_mul]; exact le_self_add
      have hr2_inf : (r : ℝ≥0∞) ≤ ((2 * r : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast hr2
      have h4r_nn : (1 : ℝ≥0) ≤ 4 * r :=
        hr.trans (le_mul_of_one_le_left' (by norm_num))
      refine (iSup_le fun i ↦ ?_).trans_lt (hW_mom_lt hr)
      have hae : AEStronglyMeasurable (W i) μ :=
        continuous_outerComplex.comp_aestronglyMeasurable
          ((hU_mix.memLp h4r_nn i).aestronglyMeasurable.prodMk
            (hU_mix.memLp h4r_nn i).aestronglyMeasurable)
      calc eLpNorm (W i) r μ
          = eLpNorm (fun ω ↦ ‖W i ω‖) r μ := (eLpNorm_norm (W i) hae).symm
        _ ≤ eLpNorm (fun ω ↦ ‖W i ω‖) ((2 * r : ℝ≥0) : ℝ≥0∞) μ :=
            eLpNorm_le_eLpNorm_of_exponent_le (f := fun ω ↦ ‖W i ω‖) hr2_inf
        _ = eLpNorm (W i) ((2 * r : ℝ≥0) : ℝ≥0∞) μ := eLpNorm_norm (W i) hae
        _ ≤ ⨆ j, eLpNorm (W j) ((2 * r : ℝ≥0) : ℝ≥0∞) μ :=
            le_iSup (fun j ↦ eLpNorm (W j) ((2 * r : ℝ≥0) : ℝ≥0∞) μ) i
    · have hr2 : r ≤ 2 * r := by rw [two_mul]; exact le_self_add
      have hr2_inf : (r : ℝ≥0∞) ≤ ((2 * r : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast hr2
      have h2r_nn : (1 : ℝ≥0) ≤ 2 * r := hr.trans hr2
      have h2r_inf : (1 : ℝ≥0∞) ≤ ((2 * r : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast h2r_nn
      have h4r_nn : (1 : ℝ≥0) ≤ 4 * r :=
        hr.trans (le_mul_of_one_le_left' (by norm_num))
      let a : ℕ → ℝ≥0∞ := fun l ↦ ⨆ i : ℕ, ⨆ (_ : l ≤ i),
        eLpNorm (fun ω ↦ W i ω - (μ[W i | segmentFuture 𝒢 M K (i - l)]) ω) r μ
      let a2r : ℕ → ℝ≥0∞ := fun l ↦ ⨆ i : ℕ, ⨆ (_ : l ≤ i),
        eLpNorm (fun ω ↦ W i ω - (μ[W i | segmentFuture 𝒢 M K (i - l)]) ω)
          ((2 * r : ℝ≥0) : ℝ≥0∞) μ
      have ha_le_a2r : ∀ l : ℕ, a l ≤ a2r l := fun l ↦
        iSup₂_le fun i hli ↦ by
          have hWi2r : MemLp (W i) ((2 * r : ℝ≥0) : ℝ≥0∞) μ :=
            memLp_outerComplex_of_memLp_four hr (hU_mix.memLp h4r_nn i)
          have hae_d : AEStronglyMeasurable
              (fun ω ↦ W i ω - (μ[W i | segmentFuture 𝒢 M K (i - l)]) ω) μ :=
            hWi2r.aestronglyMeasurable.sub (hWi2r.condExp h2r_inf).aestronglyMeasurable
          calc eLpNorm (fun ω ↦ W i ω - (μ[W i | segmentFuture 𝒢 M K (i - l)]) ω) r μ
              = eLpNorm (fun ω ↦ ‖W i ω - (μ[W i | segmentFuture 𝒢 M K (i - l)]) ω‖) r μ :=
                (eLpNorm_norm _ hae_d).symm
            _ ≤ eLpNorm (fun ω ↦ ‖W i ω - (μ[W i | segmentFuture 𝒢 M K (i - l)]) ω‖)
                  ((2 * r : ℝ≥0) : ℝ≥0∞) μ :=
                eLpNorm_le_eLpNorm_of_exponent_le
                  (f := fun ω ↦ ‖W i ω - (μ[W i | segmentFuture 𝒢 M K (i - l)]) ω‖) hr2_inf
            _ = eLpNorm (fun ω ↦ W i ω - (μ[W i | segmentFuture 𝒢 M K (i - l)]) ω)
                  ((2 * r : ℝ≥0) : ℝ≥0∞) μ :=
                eLpNorm_norm _ hae_d
            _ ≤ a2r l :=
                le_iSup₂ (f := fun j (_ : l ≤ j) ↦
                  eLpNorm (fun ω ↦ W j ω - (μ[W j | segmentFuture 𝒢 M K (j - l)]) ω)
                    ((2 * r : ℝ≥0) : ℝ≥0∞) μ) i hli
      have ha2r_ne : ∀ l : ℕ, a2r l ≠ ⊤ := fun l ↦ by
        refine ((iSup₂_le fun i _ ↦ ?_).trans_lt
          (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top 2))
            (hW_mom_lt hr))).ne
        exact (eLpNorm_sub_condExp_le_two_mul (μ := μ)
          (m := segmentFuture 𝒢 M K (i - l)) h2r_nn).trans
          (mul_le_mul' le_rfl (le_iSup (fun j ↦ eLpNorm (W j) ((2 * r : ℝ≥0) : ℝ≥0∞) μ) i))
      have hsum_2r : Summable (fun l ↦ (a2r l).toReal) := by
        have hdom : ∀ l : ℕ, (a2r l).toReal ≤
            4 * momentBound μ U (4 * r) *
              mixingCoeff μ (segmentFuture 𝒢 M K) U (4 * r) l := fun l ↦ by
          have h2c : (a2r l).toReal = mixingCoeff μ (segmentFuture 𝒢 M K) W (2 * r) l := by
            rw [mixingCoeff_def]; rfl
          rw [h2c]
          exact mixingCoeff_outer_le_four_mul hU_mix hr l
        exact ((hU_mix.summable_mixingCoeff h4r_nn).mul_left _).of_nonneg_of_le
          (fun _ ↦ ENNReal.toReal_nonneg) hdom
      let b : ℕ → ℝ≥0 := fun l ↦ (a2r l).toNNReal
      have hb_sum : Summable b := NNReal.summable_coe.mp hsum_2r
      have htop : (∑' l : ℕ, (b l : ℝ≥0∞)) ≠ ⊤ :=
        ENNReal.tsum_coe_ne_top_iff_summable.mpr hb_sum
      have heq_a2r : (fun l : ℕ ↦ (b l : ℝ≥0∞)) = a2r :=
        funext fun l ↦ ENNReal.coe_toNNReal (ha2r_ne l)
      rw [heq_a2r] at htop
      exact (tsum_le_tsum ha_le_a2r).trans_lt (lt_top_iff_ne_top.mpr htop)
  refine ⟨hW_mix, ?_⟩
  have h4q_nn : (1 : ℝ≥0) ≤ 4 * q :=
    hq.trans (le_mul_of_one_le_left' (by norm_num))
  have h4 : (4 * q : ℝ≥0) = 2 * (2 * q) := by ring
  have hM4q : momentBound μ U (4 * q) ≤ constC1 μ 𝒢 Y (2 * q) := by
    rw [h4]
    exact momentBound_centeredSegmentFourier_le hY hstat hw h2q_ge1 s
  have hG4q : mixingSum μ (segmentFuture 𝒢 M K) U (4 * q) ≤ constC2 μ 𝒢 Y M K (2 * q) := by
    rw [h4]
    exact hU_prop.2
  have hC1_nn : 0 ≤ constC1 μ 𝒢 Y (2 * q) := by rw [constC1_def]; positivity
  have hC2_nn : 0 ≤ constC2 μ 𝒢 Y M K (2 * q) := by
    rw [constC2_def]
    exact add_nonneg (mul_nonneg (mul_nonneg zero_le_two (by positivity)) hC1_nn)
      (mul_nonneg (by positivity) (mixingSum_nonneg μ _ _ _))
  change mixingSum μ (segmentFuture 𝒢 M K) W (2 * q) ≤
    6 * constC1 μ 𝒢 Y (2 * q) * constC2 μ 𝒢 Y M K (2 * q)
  rw [mixingSum_def]
  calc ∑' l : ℕ, mixingCoeff μ (segmentFuture 𝒢 M K) W (2 * q) l
      ≤ ∑' l : ℕ, (4 * momentBound μ U (4 * q)) *
          mixingCoeff μ (segmentFuture 𝒢 M K) U (4 * q) l :=
        (hW_mix.summable_mixingCoeff h2q_ge1).tsum_le_tsum
          (fun l ↦ mixingCoeff_outer_le_four_mul hU_mix hq l)
          ((hU_mix.summable_mixingCoeff h4q_nn).mul_left _)
    _ = (4 * momentBound μ U (4 * q)) * mixingSum μ (segmentFuture 𝒢 M K) U (4 * q) := by
        rw [tsum_mul_left, mixingSum_def]
    _ ≤ (4 * constC1 μ 𝒢 Y (2 * q)) * constC2 μ 𝒢 Y M K (2 * q) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hM4q (by norm_num)) hG4q
          (mixingSum_nonneg μ _ _ _) (mul_nonneg zero_le_four hC1_nn)
    _ ≤ 6 * constC1 μ 𝒢 Y (2 * q) * constC2 μ 𝒢 Y M K (2 * q) := by
        nlinarith [mul_nonneg hC1_nn hC2_nn]

/-- Complete statement of Lemma 1 (`lem:L-mixing_constant_collection`, Section 3.1):
both $\tilde{\mathbf{y}}_i(s)$ and $\tilde{\mathbf{y}}_i(s)\tilde{\mathbf{y}}_i(s)^\star$
are $L$-mixing with respect to $(\mathcal{G}_i, \mathcal{G}_i^+)$ and satisfy the four
moment and mixing-sum bounds. -/
theorem lemma_L_mixing_constant_collection {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    {M K : ℕ} {q : ℝ≥0} {w : ℕ → ℝ → ℂ} (hw : IsValidWindow M K w) (hq : 1 ≤ q)
    (s : ℝ) :
    IsDiscreteLMixing μ (segmentPast ℱ M K) (segmentFuture 𝒢 M K)
      (fun i ω ↦ centeredSegmentFourier μ M K w Y i s ω) ∧
    IsDiscreteLMixing μ (segmentPast ℱ M K) (segmentFuture 𝒢 M K)
      (fun i ω ↦ outerComplex (centeredSegmentFourier μ M K w Y i s ω)
        (centeredSegmentFourier μ M K w Y i s ω)) ∧
    momentBound μ (fun i ω ↦ centeredSegmentFourier μ M K w Y i s ω) (2 * q) ≤
      constC1 μ 𝒢 Y q ∧
    mixingSum μ (segmentFuture 𝒢 M K)
      (fun i ω ↦ centeredSegmentFourier μ M K w Y i s ω) (2 * q) ≤
      constC2 μ 𝒢 Y M K q ∧
    momentBound μ (fun i ω ↦ outerComplex (centeredSegmentFourier μ M K w Y i s ω)
      (centeredSegmentFourier μ M K w Y i s ω)) (2 * q) ≤
      (constC1 μ 𝒢 Y (2 * q)) ^ 2 ∧
    mixingSum μ (segmentFuture 𝒢 M K)
      (fun i ω ↦ outerComplex (centeredSegmentFourier μ M K w Y i s ω)
        (centeredSegmentFourier μ M K w Y i s ω)) (2 * q) ≤
      6 * constC1 μ 𝒢 Y (2 * q) * constC2 μ 𝒢 Y M K (2 * q) := by
  have h1 := isDiscreteLMixing_and_mixingSum_centeredSegmentFourier_le hY hstat hw hq s
  have h2 := momentBound_centeredSegmentFourier_le hY hstat hw hq s
  have h3 := momentBound_outerCenteredSegmentFourier_le hY hstat hw hq s
  have h4 := isDiscreteLMixing_and_mixingSum_outerCenteredSegmentFourier_le hY hstat hw hq s
  exact ⟨h1.1, h4.1, h2, h1.2, h3, h4.2⟩

end OuterLemma1

end Papers.arxiv_2504_00217
