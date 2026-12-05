module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Dolinsky, "Exponential hedging for the
   Ornstein–Uhlenbeck process in the presence of linear price impact", arXiv:2509.25472,
   https://arxiv.org/abs/2509.25472, DOI: https://doi.org/10.1017/jpr.2026.10124. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25472.UniformDualMoments

import PaperLib.Probability.Kernel.CondExpKernel
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.BrownianMotion.Martingale

/-!
# Convergence of Truncated Dual Girsanov Measures

Proves that the dual objective `dualObjective` along the `[-K, K]`-truncated dual Girsanov
measures $\mathbb{Q}_K = \mathrm{simpleDualMeasure}(\dots, \mathrm{truncatedDualRefDrift}\;K)$
converges to `optimalCertaintyEquivalent` as $K \to \infty$ (`tendsto_dualObjective_truncatedDual`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2509.25472».tendsto_dualObjective_truncatedDual`: convergence
  `dualObjective δ Φ₀ μ S₀ hW T Q_K → optimalCertaintyEquivalent δ Φ₀ μ S₀ T` as `K → ∞`.

## Source correspondence

* Section 2, Lemma 2.1 (`\label{lem1}`), lines 342–371 of
  `arxiv.tex`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
  TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2509_25472

section TruncatedDualConvergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma continuous_riccatiP11_cut {δ : ℝ} (hδ : 0 < δ) (T : ℝ≥0) :
    Continuous fun r : ℝ ↦ riccatiP11 δ (max 0 ((T : ℝ) - r)) :=
  (contDiffOn_riccatiP11 hδ (n := 0)).continuousOn.comp_continuous
    (continuous_const.max (continuous_const.sub continuous_id)) fun _ ↦ le_max_left 0 _

private lemma continuous_riccatiP12_cut {δ : ℝ} (hδ : 0 < δ) (T : ℝ≥0) :
    Continuous fun r : ℝ ↦ riccatiP12 δ (max 0 ((T : ℝ) - r)) :=
  (contDiffOn_riccatiP12 hδ (n := 0)).continuousOn.comp_continuous
    (continuous_const.max (continuous_const.sub continuous_id)) fun _ ↦ le_max_left 0 _

private lemma markov_tail_prob_le {P Q : Measure Ω} [IsProbabilityMeasure Q]
    {W : ℝ≥0 → Ω → ℝ} (hQP : Q ≪ P) (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω)
    (μ S₀ : ℝ) (T : ℝ≥0) {msup : Ω → ℝ}
    (hmsup_ae : pathSupSq (ouCenteredPrice μ S₀ W) T =ᵐ[P] msup)
    {D₁ D₂ M_sup K : ℝ} (hK : 0 < K)
    (hB1_int : Integrable (pathSupSq (ouCenteredPrice μ S₀ W) T) Q)
    (hB1_le : ∫ ω, pathSupSq (ouCenteredPrice μ S₀ W) T ω ∂Q ≤ 1 + M_sup)
    {E : Set Ω} (hE_def : E = {ω | K < D₁ + D₂ * Real.sqrt (msup ω)})
    (hE_meas : MeasurableSet E) :
    Q.real E ≤ (2 * D₁ ^ 2 + 2 * D₂ ^ 2 * (1 + M_sup)) / K ^ 2 := by
  let B := ouCenteredPrice μ S₀ W
  have hdom_int : Integrable (fun ω ↦ 2 * D₁ ^ 2 + 2 * D₂ ^ 2 * pathSupSq B T ω) Q :=
    (integrable_const (2 * D₁ ^ 2)).add (hB1_int.const_mul (2 * D₂ ^ 2))
  have hdom_le :
      ∫ ω, 2 * D₁ ^ 2 + 2 * D₂ ^ 2 * pathSupSq B T ω ∂Q ≤
        2 * D₁ ^ 2 + 2 * D₂ ^ 2 * (1 + M_sup) := by
    rw [integral_add (integrable_const (2 * D₁ ^ 2)) (hB1_int.const_mul (2 * D₂ ^ 2)),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
    have hmul : 2 * D₂ ^ 2 * ∫ ω, pathSupSq B T ω ∂Q ≤ 2 * D₂ ^ 2 * (1 + M_sup) :=
      mul_le_mul_of_nonneg_left hB1_le (by positivity)
    linarith
  have hsub_ae : E.indicator (fun _ ↦ K ^ 2) ≤ᵐ[Q]
      fun ω ↦ 2 * D₁ ^ 2 + 2 * D₂ ^ 2 * pathSupSq B T ω := by
    filter_upwards [hQP hmsup_ae] with ω hω
    by_cases hmem : ω ∈ E
    · rw [Set.indicator_of_mem hmem]
      have hKlt : K < D₁ + D₂ * Real.sqrt (pathSupSq B T ω) := by
        have hmem' := hmem
        rw [hE_def] at hmem'
        change K < D₁ + D₂ * Real.sqrt (msup ω) at hmem'
        rwa [← hω] at hmem'
      have hsq1 : K ^ 2 ≤ (D₁ + D₂ * Real.sqrt (pathSupSq B T ω)) ^ 2 :=
        pow_le_pow_left₀ hK.le hKlt.le 2
      have hsq2 : (D₁ + D₂ * Real.sqrt (pathSupSq B T ω)) ^ 2 ≤
          2 * D₁ ^ 2 + 2 * (D₂ * Real.sqrt (pathSupSq B T ω)) ^ 2 := by
        nlinarith [sq_nonneg (D₁ - D₂ * Real.sqrt (pathSupSq B T ω))]
      have hMnn := pathSupSq_nonneg T (continuous_ouCenteredPrice μ S₀ (hWc ω))
      rw [mul_pow, Real.sq_sqrt hMnn] at hsq2
      linarith
    · rw [Set.indicator_of_notMem hmem]
      have hMnn := pathSupSq_nonneg T (continuous_ouCenteredPrice μ S₀ (hWc ω))
      positivity
  have hint_ind : Integrable (E.indicator (fun _ ↦ K ^ 2)) Q :=
    (integrable_const (K ^ 2)).indicator hE_meas
  have hle := integral_mono_ae hint_ind hdom_int hsub_ae
  rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul] at hle
  exact (le_div_iff₀ (sq_pos_of_pos hK)).mpr (hle.trans hdom_le)

private lemma klDiv_truncated_le {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω)
    {δ : ℝ} (hδ : 0 < δ) (Φ₀ μ S₀ : ℝ) (T : ℝ≥0)
    {D₁ D₂ M_sup A₁ A₂ B₁ B₂ : ℝ} (hM_sup : 0 ≤ M_sup)
    (hG_lin : ∀ (t : ℝ≥0) {ω : Ω}, Continuous (fun s ↦ W s ω) →
      |dualRefDrift δ Φ₀ μ S₀ W T t ω| ≤
        D₁ + D₂ * Real.sqrt (pathSupSq (ouCenteredPrice μ S₀ W) T ω))
    (hV_bnd : ∀ {ω : Ω}, Continuous (fun s ↦ W s ω) →
      |portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω| ≤
        A₁ + A₂ * pathSupSq (ouCenteredPrice μ S₀ W) T ω)
    (hX_bnd : ∀ {ω : Ω}, Continuous (fun s ↦ ouCenteredPrice μ S₀ W s ω) →
      |ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T ω| ≤
        B₁ + B₂ * pathSupSq (ouCenteredPrice μ S₀ W) T ω)
    {msup : Ω → ℝ} (hmsup_ae_P : pathSupSq (ouCenteredPrice μ S₀ W) T =ᵐ[P] msup)
    {K : ℝ} (hK0 : 0 < K)
    {E : Set Ω} (hE_def : E = {ω | K < D₁ + D₂ * Real.sqrt (msup ω)})
    (hE_meas : MeasurableSet E)
    (hE_markov : (simpleDualMeasure hW hWc μ S₀ T (truncatedDualRefDrift δ Φ₀ μ S₀ W T K)).real E ≤
      (2 * D₁ ^ 2 + 2 * D₂ ^ 2 * (1 + M_sup)) / K ^ 2)
    (hB4_int : Integrable (fun ω ↦ pathSupSq (ouCenteredPrice μ S₀ W) T ω ^ 2)
      (simpleDualMeasure hW hWc μ S₀ T (truncatedDualRefDrift δ Φ₀ μ S₀ W T K)))
    (hB4_le : ∫ ω, pathSupSq (ouCenteredPrice μ S₀ W) T ω ^ 2
      ∂(simpleDualMeasure hW hWc μ S₀ T (truncatedDualRefDrift δ Φ₀ μ S₀ W T K)) ≤ M_sup)
    (hB1_int : Integrable (pathSupSq (ouCenteredPrice μ S₀ W) T)
      (simpleDualMeasure hW hWc μ S₀ T (truncatedDualRefDrift δ Φ₀ μ S₀ W T K)))
    (hB1_le : ∫ ω, pathSupSq (ouCenteredPrice μ S₀ W) T ω
      ∂(simpleDualMeasure hW hWc μ S₀ T (truncatedDualRefDrift δ Φ₀ μ S₀ W T K)) ≤ 1 + M_sup) :
    let GK := truncatedDualRefDrift δ Φ₀ μ S₀ W T K
    let QK := simpleDualMeasure hW hWc μ S₀ T GK
    let Qhat := optimalDualMeasure δ Φ₀ μ S₀ hW T
    let C₀ := optimalCertaintyEquivalent δ Φ₀ μ S₀ T
    let C_markov := 2 * D₁ ^ 2 + 2 * D₂ ^ 2 * (1 + M_sup)
    let C_llr := 2 * (2 * (T : ℝ) * (2 * D₁ ^ 2 + 2 * D₂ ^ 2 * (1 + M_sup)) +
      (1 / 2 : ℝ) * (T : ℝ) ^ 2 * (8 * D₁ ^ 4 + 8 * D₂ ^ 4 * M_sup)) +
      2 * (2 * (|C₀| + A₁ + B₁) ^ 2 + 2 * (A₂ + B₂) ^ 2 * M_sup)
    (klDiv QK Qhat).toReal ≤ Real.sqrt (C_markov * C_llr) / K := by
  let R := refMeasure hW μ S₀ T
  let Qhat := optimalDualMeasure δ Φ₀ μ S₀ hW T
  let B := ouCenteredPrice μ S₀ W
  let Gref := dualRefDrift δ Φ₀ μ S₀ W T
  let GK := truncatedDualRefDrift δ Φ₀ μ S₀ W T K
  let QK := simpleDualMeasure hW hWc μ S₀ T GK
  let φh := optimalFeedbackStrategy δ Φ₀ μ S₀ W T
  let C₀ := optimalCertaintyEquivalent δ Φ₀ μ S₀ T
  let C_markov : ℝ := 2 * D₁ ^ 2 + 2 * D₂ ^ 2 * (1 + M_sup)
  let C_llr : ℝ := 2 * (2 * (T : ℝ) * (2 * D₁ ^ 2 + 2 * D₂ ^ 2 * (1 + M_sup)) +
    (1 / 2 : ℝ) * (T : ℝ) ^ 2 * (8 * D₁ ^ 4 + 8 * D₂ ^ 4 * M_sup)) +
    2 * (2 * (|C₀| + A₁ + B₁) ^ 2 + 2 * (A₂ + B₂) ^ 2 * M_sup)
  let hR_bm := (isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have : IsProbabilityMeasure R := isProbabilityMeasure_refMeasure hW hWc μ S₀ T
  have : IsProbabilityMeasure Qhat := isProbabilityMeasure_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T
  have hPQhat : P ≪ Qhat := absolutelyContinuous_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T
  have hcR : ∀ᵐ ω ∂R, Continuous fun t : ℝ≥0 ↦ ouRefBrownian μ S₀ W T t ω :=
    .of_forall fun ω ↦ continuous_ouRefBrownian μ S₀ (hWc ω)
  have hGref_loc := locallyBrownianIntegrable_dualRefDrift hW hWc hδ Φ₀ μ S₀ T
  have hGK_pred : IsStronglyPredictable ℱ GK :=
    isStronglyPredictable_truncatedDualRefDrift hW hWc hδ Φ₀ μ S₀ T K
  have hGK_bdd (s : ℝ≥0) (_ : s ∈ Ioc 0 T) (ω : Ω) : |GK s ω| ≤ K :=
    (abs_truncatedDualRefDrift_le hK0.le s ω).1
  have hGK_dom (s : ℝ≥0) (_ : s ∈ Ioc 0 T) (ω : Ω) : |GK s ω| ≤ |Gref s ω| :=
    (abs_truncatedDualRefDrift_le hK0.le s ω).2
  have hGK_gt (s : ℝ≥0) (hs : T < s) (ω : Ω) : GK s ω = 0 :=
    truncatedDualRefDrift_eq_zero_of_gt hK0.le hs ω
  have hGK_loc := locallyBrownianIntegrable_of_bdd_Ioc_gt hW hWc μ S₀ hGK_pred hK0.le hGK_bdd hGK_gt
  have hGK_biQ (Q' : Measure Ω) [IsFiniteMeasure Q'] : BrownianIntegrable ℱ Q' GK :=
    brownianIntegrable_of_bdd_Ioc_gt Q' hGK_pred hK0.le hGK_bdd hGK_gt
  obtain ⟨hQ_prob, hQR, _, hQP, _, hWK_bm, hWK_b⟩ :=
    isFilteredPreBrownianReal_simpleDualMeasure hW hWc μ S₀ T hGK_loc hGK_bdd
  obtain ⟨hllr_R, hllr_Q, hkl⟩ :=
    llr_simpleDualMeasure_bounded_ae_eq hW hWc μ S₀ T hGK_pred hK0.le hGK_bdd hGK_gt
  have hQ_QQhat : QK ≪ Qhat := hQP.trans hPQhat
  have hkl_vanish : llr QK Qhat =ᵐ[QK] E.indicator (llr QK Qhat) := by
    have hchain := TauCeti.llr_add_llr hQ_QQhat hQR
    have hloc_diff : hR_bm.localItoIntegral (Gref - GK) T =ᵐ[R]
        hR_bm.localItoIntegral Gref T - hR_bm.localItoIntegral GK T :=
      (hR_bm.localItoIntegral_sub_indist hcR hGref_loc hGK_loc).ae_eq_eval T
    have hloc_zero := hR_bm.localItoIntegral_eq_zero_on_event_ae hcR (hGref_loc.sub hGK_loc) T
    have hGK_ito := (hR_bm.localItoIntegral_eq_itoIntegral_indist hcR (hGK_biQ R)).ae_eq_eval T
    have hQhat_llr := llr_optimalDualMeasure_refMeasure_ae_eq hW hWc hδ Φ₀ μ S₀ T
    filter_upwards [hchain, hQR hllr_R, hQR hQhat_llr, hQR hloc_diff, hQR hloc_zero,
      hQR hGK_ito, hQP hmsup_ae_P] with ω hc h1 h2 h3 h4 h5 hmsup
    by_cases hmem : ω ∈ E
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]
      have hle_K : D₁ + D₂ * Real.sqrt (pathSupSq B T ω) ≤ K := by
        have hnot : ¬ K < D₁ + D₂ * Real.sqrt (msup ω) := by
          have hmem' := hmem; rw [hE_def] at hmem'; exact hmem'
        rw [← hmsup] at hnot; exact not_lt.mp hnot
      have hagree : ∀ s ∈ Ioc 0 T, GK s ω = Gref s ω := fun s _ ↦ by
        have hs_bd : |Gref s ω| ≤ K := (hG_lin s (hWc ω)).trans hle_K
        dsimp only [GK]; rw [truncatedDualRefDrift_apply]
        rw [min_eq_right (abs_le.mp hs_bd).2, max_eq_right (abs_le.mp hs_bd).1]
      have hz0 : hR_bm.localItoIntegral (Gref - GK) T ω = 0 :=
        h4 fun s hs ↦ sub_eq_zero.mpr (hagree s hs).symm
      have hloc_eq : hR_bm.localItoIntegral Gref T ω = hR_bm.itoIntegral GK T ω := by
        have h3' : hR_bm.localItoIntegral (Gref - GK) T ω =
            hR_bm.localItoIntegral Gref T ω - hR_bm.localItoIntegral GK T ω := h3
        linarith
      have hqv_eq : itoQuadVar GK T ω = itoQuadVar Gref T ω := by
        rw [itoQuadVar_apply, itoQuadVar_apply]
        exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [hagree s hs]
      have hR_eq : llr QK R ω = llr Qhat R ω := by rw [h1, h2, hloc_eq, hqv_eq]
      change llr QK Qhat ω + llr Qhat R ω = llr QK R ω at hc
      linarith
  have hG_quad_bd (ω : Ω) :
      itoQuadVar GK T ω ≤ (T : ℝ) * (2 * D₁ ^ 2 + 2 * D₂ ^ 2 * pathSupSq B T ω) := by
    have hcst := integrableOn_const (μ := nnvolume) (s := Ioc 0 T)
      (C := 2 * D₁ ^ 2 + 2 * D₂ ^ 2 * pathSupSq B T ω)
      (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
    have hGK_sq_on : IntegrableOn (fun s ↦ (GK s ω) ^ 2) (Ioc 0 T) nnvolume :=
      IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
        (((hGK_pred.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk (measurable_const (a := ω)))).pow_const 2).aestronglyMeasurable
        (K ^ 2)
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hGK_bdd s hs ω) 2)
    rw [itoQuadVar_apply]
    calc ∫ s in Ioc 0 T, (GK s ω) ^ 2 ∂nnvolume
        ≤ ∫ _ in Ioc 0 T, (2 * D₁ ^ 2 + 2 * D₂ ^ 2 * pathSupSq B T ω) ∂nnvolume := by
          refine setIntegral_mono_on hGK_sq_on hcst measurableSet_Ioc fun s hs ↦ ?_
          have h1 := (hGK_dom s hs ω).trans (hG_lin s (hWc ω))
          have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [sq_abs] at h2
          have hMnn := pathSupSq_nonneg T (continuous_ouCenteredPrice μ S₀ (hWc ω))
          have h3 : (D₁ + D₂ * Real.sqrt (pathSupSq B T ω)) ^ 2 ≤
              2 * D₁ ^ 2 + 2 * (D₂ * Real.sqrt (pathSupSq B T ω)) ^ 2 := by
            nlinarith [sq_nonneg (D₁ - D₂ * Real.sqrt (pathSupSq B T ω))]
          rw [mul_pow, Real.sq_sqrt hMnn] at h3
          linarith
      _ = (T : ℝ) * (2 * D₁ ^ 2 + 2 * D₂ ^ 2 * pathSupSq B T ω) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
            ENNReal.coe_toReal, mul_comm]
  have hG_quad_sq_bd (ω : Ω) : (itoQuadVar GK T ω) ^ 2 ≤
      (T : ℝ) ^ 2 * (8 * D₁ ^ 4 + 8 * D₂ ^ 4 * (pathSupSq B T ω) ^ 2) := by
    have h1 := pow_le_pow_left₀ (itoQuadVar_nonneg GK T ω) (hG_quad_bd ω) 2
    have h2 : (2 * D₁ ^ 2 + 2 * D₂ ^ 2 * pathSupSq B T ω) ^ 2 ≤
        8 * D₁ ^ 4 + 8 * D₂ ^ 4 * (pathSupSq B T ω) ^ 2 := by
      nlinarith [sq_nonneg (2 * D₁ ^ 2 - 2 * D₂ ^ 2 * pathSupSq B T ω)]
    calc (itoQuadVar GK T ω) ^ 2
        ≤ ((T : ℝ) * (2 * D₁ ^ 2 + 2 * D₂ ^ 2 * pathSupSq B T ω)) ^ 2 := h1
      _ = (T : ℝ) ^ 2 * (2 * D₁ ^ 2 + 2 * D₂ ^ 2 * pathSupSq B T ω) ^ 2 := by ring
      _ ≤ (T : ℝ) ^ 2 * (8 * D₁ ^ 4 + 8 * D₂ ^ 4 * (pathSupSq B T ω) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have hGK_bi : BrownianIntegrable ℱ QK GK := hGK_biQ QK
  have hI_lp : MemLp (hWK_bm.itoIntegral GK T) 2 QK :=
    hWK_bm.memLp_itoIntegral hWK_b.cont hGK_bi T
  have hqv_sm : StronglyMeasurable (itoQuadVar GK T) :=
    ((isStronglyPredictable_itoQuadVar hGK_pred).stronglyAdapted T).mono (ℱ.le T)
  have hqv_lp : MemLp (itoQuadVar GK T) 2 QK := by
    refine (memLp_two_iff_integrable_sq hqv_sm.aestronglyMeasurable).mpr ?_
    refine ((integrable_const ((T : ℝ) ^ 2 * (8 * D₁ ^ 4))).add
      (hB4_int.const_mul ((T : ℝ) ^ 2 * (8 * D₂ ^ 4)))).mono'
      (hqv_sm.pow 2).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    exact (hG_quad_sq_bd ω).trans_eq (by ring)
  have hllr_QR_lp : MemLp (llr QK R) 2 QK :=
    (hI_lp.add (hqv_lp.const_mul (1 / 2 : ℝ))).ae_eq hllr_Q.symm
  have hllr_QR_sq : ∫ ω, (llr QK R ω) ^ 2 ∂QK ≤
      2 * (T : ℝ) * (2 * D₁ ^ 2 + 2 * D₂ ^ 2 * (1 + M_sup)) +
        (1 / 2 : ℝ) * (T : ℝ) ^ 2 * (8 * D₁ ^ 4 + 8 * D₂ ^ 4 * M_sup) := by
    have hI_sq : ∫ ω, (hWK_bm.itoIntegral GK T ω) ^ 2 ∂QK = ∫ ω, itoQuadVar GK T ω ∂QK := by
      have hbi_tm : MemLp (Function.uncurry GK) 2 ((timeMeasure T).prod QK) := by
        simpa only [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] using hGK_bi.memLp T
      rw [hWK_bm.integral_sq_itoIntegral hWK_b.cont hGK_bi T,
        show (∫ p : ℝ≥0 × Ω, (GK p.1 p.2) ^ 2 ∂((timeMeasure T).prod QK)) =
          ∫ p : ℝ≥0 × Ω, (Function.uncurry GK p) ^ 2 ∂((timeMeasure T).prod QK) from rfl,
        integral_prod_symm _ hbi_tm.integrable_sq]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only [Function.uncurry]
      rw [itoQuadVar_apply, timeMeasure_def, ← nnvolume_def]
    have hI_sq_le : ∫ ω, (hWK_bm.itoIntegral GK T ω) ^ 2 ∂QK ≤
        (T : ℝ) * (2 * D₁ ^ 2 + 2 * D₂ ^ 2 * (1 + M_sup)) := by
      rw [hI_sq]
      have hint := integral_mono (hqv_lp.integrable one_le_two)
        ((integrable_const ((T : ℝ) * (2 * D₁ ^ 2))).add
          (hB1_int.const_mul ((T : ℝ) * (2 * D₂ ^ 2))))
        fun ω ↦ by
          dsimp only [Pi.add_apply]
          exact (hG_quad_bd ω).trans_eq (by ring)
      simp only [Pi.add_apply] at hint
      rw [integral_add (integrable_const ((T : ℝ) * (2 * D₁ ^ 2)))
          (hB1_int.const_mul ((T : ℝ) * (2 * D₂ ^ 2))),
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at hint
      have hmul : (T : ℝ) * (2 * D₂ ^ 2) * ∫ ω, pathSupSq B T ω ∂QK ≤
          (T : ℝ) * (2 * D₂ ^ 2) * (1 + M_sup) :=
        mul_le_mul_of_nonneg_left hB1_le (by positivity)
      linarith
    have hqv_sq_le : ∫ ω, (itoQuadVar GK T ω) ^ 2 ∂QK ≤
        (T : ℝ) ^ 2 * (8 * D₁ ^ 4 + 8 * D₂ ^ 4 * M_sup) := by
      have hint := integral_mono hqv_lp.integrable_sq
        ((integrable_const ((T : ℝ) ^ 2 * (8 * D₁ ^ 4))).add
          (hB4_int.const_mul ((T : ℝ) ^ 2 * (8 * D₂ ^ 4))))
        fun ω ↦ by
          dsimp only [Pi.add_apply]
          exact (hG_quad_sq_bd ω).trans_eq (by ring)
      simp only [Pi.add_apply] at hint
      rw [integral_add (integrable_const ((T : ℝ) ^ 2 * (8 * D₁ ^ 4)))
          (hB4_int.const_mul ((T : ℝ) ^ 2 * (8 * D₂ ^ 4))),
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at hint
      have hmul : (T : ℝ) ^ 2 * (8 * D₂ ^ 4) * ∫ ω, (pathSupSq B T ω) ^ 2 ∂QK ≤
          (T : ℝ) ^ 2 * (8 * D₂ ^ 4) * M_sup :=
        mul_le_mul_of_nonneg_left hB4_le (by positivity)
      linarith
    have hsq_congr : (fun ω ↦ (llr QK R ω) ^ 2) =ᵐ[QK]
        fun ω ↦ (hWK_bm.itoIntegral GK T ω + (1 / 2 : ℝ) * itoQuadVar GK T ω) ^ 2 :=
      hllr_Q.mono fun ω hω ↦ by dsimp only; rw [hω]
    have hdom_le : ∫ ω, (hWK_bm.itoIntegral GK T ω + (1 / 2 : ℝ) * itoQuadVar GK T ω) ^ 2 ∂QK ≤
        ∫ ω, (2 * (hWK_bm.itoIntegral GK T ω) ^ 2 +
          (1 / 2 : ℝ) * (itoQuadVar GK T ω) ^ 2) ∂QK := by
      refine integral_mono ((hI_lp.add (hqv_lp.const_mul _)).integrable_sq)
        ((hI_lp.integrable_sq.const_mul 2).add (hqv_lp.integrable_sq.const_mul (1 / 2 : ℝ)))
        fun ω ↦ ?_
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (hWK_bm.itoIntegral GK T ω - (1 / 2 : ℝ) * itoQuadVar GK T ω)]
    rw [integral_congr_ae hsq_congr]
    refine hdom_le.trans ?_
    rw [integral_add (hI_lp.integrable_sq.const_mul 2) (hqv_lp.integrable_sq.const_mul (1 / 2 : ℝ)),
      integral_const_mul, integral_const_mul]
    linarith
  let tail : Ω → ℝ := fun ω ↦ -ouLogDensityPathwise μ S₀ B T ω - C₀ +
    portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φh T ω
  have htail_ae : (fun ω ↦ llr QK R ω + tail ω) =ᵐ[QK] llr QK Qhat := by
    filter_upwards [llr_sub_optimalDualMeasure_ae_eq hW hWc hδ Φ₀ μ S₀ T hQR] with ω hω
    dsimp only [tail, C₀, R, Qhat, φh] at hω ⊢
    linarith
  have htail_sq_pt (ω : Ω) :
      (tail ω) ^ 2 ≤ 2 * (|C₀| + A₁ + B₁) ^ 2 + 2 * (A₂ + B₂) ^ 2 * (pathSupSq B T ω) ^ 2 := by
    have habs : |tail ω| ≤ (|C₀| + A₁ + B₁) + (A₂ + B₂) * pathSupSq B T ω := by
      have hV := hV_bnd (hWc ω)
      have hX := hX_bnd (continuous_ouCenteredPrice μ S₀ (hWc ω))
      have t1 := abs_add_le (-ouLogDensityPathwise μ S₀ B T ω - C₀)
        (portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φh T ω)
      have t2 := abs_sub (-ouLogDensityPathwise μ S₀ B T ω) C₀
      rw [abs_neg] at t2
      dsimp only [tail]; linarith
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hsq
    have h2ab : ((|C₀| + A₁ + B₁) + (A₂ + B₂) * pathSupSq B T ω) ^ 2 ≤
        2 * (|C₀| + A₁ + B₁) ^ 2 + 2 * ((A₂ + B₂) * pathSupSq B T ω) ^ 2 := by
      nlinarith [sq_nonneg ((|C₀| + A₁ + B₁) - (A₂ + B₂) * pathSupSq B T ω)]
    linarith [hsq.trans h2ab]
  have htail_lp : MemLp tail 2 QK := by
    have hX_int := integrable_ouLogDensityPathwise_of_klDiv_ne_top hW hWc μ S₀ T hQR hkl
    have hV_int := integrable_portfolioWealth_optimal_of_klDiv_ne_top hW hWc hδ Φ₀ μ S₀ T hQR hkl
    have haesm := ((hX_int.neg.sub (integrable_const C₀)).add hV_int).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq haesm).mpr ?_
    refine ((integrable_const (2 * (|C₀| + A₁ + B₁) ^ 2)).add
      (hB4_int.const_mul (2 * (A₂ + B₂) ^ 2))).mono' (haesm.pow 2) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    exact (htail_sq_pt ω).trans_eq (by ring)
  have hllr_QQhat_lp : MemLp (llr QK Qhat) 2 QK := (hllr_QR_lp.add htail_lp).ae_eq htail_ae
  have hllr_QQhat_sq : ∫ ω, (llr QK Qhat ω) ^ 2 ∂QK ≤ C_llr := by
    have hsq_le : ∫ ω, (llr QK Qhat ω) ^ 2 ∂QK ≤
        2 * ∫ ω, (llr QK R ω) ^ 2 ∂QK + 2 * ∫ ω, (tail ω) ^ 2 ∂QK := by
      have hae : (fun ω ↦ (llr QK Qhat ω) ^ 2) ≤ᵐ[QK]
          (fun ω ↦ 2 * (llr QK R ω) ^ 2) + fun ω ↦ 2 * (tail ω) ^ 2 :=
        htail_ae.mono fun ω hω ↦ by
          dsimp only [Pi.add_apply] at hω ⊢
          rw [← hω]
          nlinarith [sq_nonneg (llr QK R ω - tail ω)]
      have hint := integral_mono_ae hllr_QQhat_lp.integrable_sq
        ((hllr_QR_lp.integrable_sq.const_mul 2).add (htail_lp.integrable_sq.const_mul 2)) hae
      simp only [Pi.add_apply] at hint
      rw [integral_add (hllr_QR_lp.integrable_sq.const_mul 2)
          (htail_lp.integrable_sq.const_mul 2),
        integral_const_mul, integral_const_mul] at hint
      exact hint
    have htail_sq_le : ∫ ω, (tail ω) ^ 2 ∂QK ≤
        2 * (|C₀| + A₁ + B₁) ^ 2 + 2 * (A₂ + B₂) ^ 2 * M_sup := by
      have hint := integral_mono htail_lp.integrable_sq
        ((integrable_const (2 * (|C₀| + A₁ + B₁) ^ 2)).add
          (hB4_int.const_mul (2 * (A₂ + B₂) ^ 2)))
        fun ω ↦ by
          dsimp only [Pi.add_apply]
          exact (htail_sq_pt ω).trans_eq (by ring)
      simp only [Pi.add_apply] at hint
      rw [integral_add (integrable_const (2 * (|C₀| + A₁ + B₁) ^ 2))
          (hB4_int.const_mul (2 * (A₂ + B₂) ^ 2)),
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at hint
      have hmul : 2 * (A₂ + B₂) ^ 2 * ∫ ω, (pathSupSq B T ω) ^ 2 ∂QK ≤
          2 * (A₂ + B₂) ^ 2 * M_sup :=
        mul_le_mul_of_nonneg_left hB4_le (by positivity)
      linarith
    dsimp only [C_llr]; linarith
  have hind_lp : MemLp (E.indicator (fun _ ↦ (1 : ℝ))) 2 QK :=
    MemLp.of_bound ((aestronglyMeasurable_const).indicator hE_meas) 1 (.of_forall fun ω ↦ by
      by_cases h : ω ∈ E <;> simp [h])
  have hind_sq : ∫ ω, (E.indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2 ∂QK = QK.real E := by
    rw [show (fun ω ↦ (E.indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2) =
        E.indicator (fun _ ↦ (1 : ℝ)) from funext fun ω ↦ by
          by_cases h : ω ∈ E <;> simp [h],
      integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one]
  have hkl_int_eq : (klDiv QK Qhat).toReal =
      ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω * llr QK Qhat ω ∂QK := by
    rw [toReal_klDiv_of_measure_eq hQ_QQhat (by simp only [measure_univ])]
    refine integral_congr_ae (hkl_vanish.mono fun ω hω ↦ ?_)
    dsimp only at hω ⊢
    by_cases h : ω ∈ E
    · rw [Set.indicator_of_mem h, one_mul]
    · rw [hω, Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
  have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq hind_lp hllr_QQhat_lp
  rw [← hkl_int_eq, hind_sq] at hcs
  have hsq_bd : ((klDiv QK Qhat).toReal) ^ 2 ≤ (C_markov * C_llr) / K ^ 2 := by
    calc ((klDiv QK Qhat).toReal) ^ 2
        ≤ QK.real E * ∫ ω, (llr QK Qhat ω) ^ 2 ∂QK := hcs
      _ ≤ (C_markov / K ^ 2) * C_llr :=
          mul_le_mul hE_markov hllr_QQhat_sq (integral_nonneg fun _ ↦ sq_nonneg _)
            (by dsimp [C_markov]; positivity)
      _ = (C_markov * C_llr) / K ^ 2 := by ring
  calc (klDiv QK Qhat).toReal
      ≤ Real.sqrt (((klDiv QK Qhat).toReal) ^ 2) :=
          (le_abs_self _).trans_eq (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((C_markov * C_llr) / K ^ 2) := Real.sqrt_le_sqrt hsq_bd
    _ = Real.sqrt (C_markov * C_llr) / K := by
        rw [Real.sqrt_div (by dsimp [C_markov, C_llr]; positivity), Real.sqrt_sq hK0.le]

private lemma condExp_sub_truncated_le {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω)
    {δ : ℝ} (hδ : 0 < δ) (Φ₀ μ S₀ : ℝ) (T : ℝ≥0)
    {D₁ D₂ M_sup Kσ K : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hM_sup : 0 ≤ M_sup)
    (hKσ : 0 ≤ Kσ) (hK0 : 0 < K)
    (hG_lin : ∀ (t : ℝ≥0) {ω : Ω}, Continuous (fun s ↦ W s ω) →
      |dualRefDrift δ Φ₀ μ S₀ W T t ω| ≤
        D₁ + D₂ * Real.sqrt (pathSupSq (ouCenteredPrice μ S₀ W) T ω))
    (hCσ : ∀ s ∈ Icc (0 : ℝ≥0) T, |(1 : ℝ) - riccatiP12 δ (max 0 ((T : ℝ) - (s : ℝ)))| ≤ Kσ)
    {msup : Ω → ℝ} (hmsup_ae_P : pathSupSq (ouCenteredPrice μ S₀ W) T =ᵐ[P] msup)
    {E : Set Ω} (hE_def : E = {ω | K < D₁ + D₂ * Real.sqrt (msup ω)})
    (hE_meas : MeasurableSet E)
    (hE_markov : (simpleDualMeasure hW hWc μ S₀ T (truncatedDualRefDrift δ Φ₀ μ S₀ W T K)).real E ≤
      (2 * D₁ ^ 2 + 2 * D₂ ^ 2 * (1 + M_sup)) / K ^ 2)
    (hB4_int : Integrable (fun ω ↦ pathSupSq (ouCenteredPrice μ S₀ W) T ω ^ 2)
      (simpleDualMeasure hW hWc μ S₀ T (truncatedDualRefDrift δ Φ₀ μ S₀ W T K)))
    (hB4_le : ∫ ω, pathSupSq (ouCenteredPrice μ S₀ W) T ω ^ 2
      ∂(simpleDualMeasure hW hWc μ S₀ T (truncatedDualRefDrift δ Φ₀ μ S₀ W T K)) ≤ M_sup)
    {t : ℝ≥0} (ht : t ∈ Ioc 0 T) :
    let GK := truncatedDualRefDrift δ Φ₀ μ S₀ W T K
    let QK := simpleDualMeasure hW hWc μ S₀ T GK
    let B := ouCenteredPrice μ S₀ W
    let φh := optimalFeedbackStrategy δ Φ₀ μ S₀ W T
    let C_markov := 2 * D₁ ^ 2 + 2 * D₂ ^ 2 * (1 + M_sup)
    let C_Z4 := (4 * (T : ℝ) ^ 2 * Kσ ^ 2) ^ 2 * (8 * D₁ ^ 4 + 8 * D₂ ^ 4 * M_sup)
    ∫ ω, (φh t ω - δ * QK[fun ω' ↦ B T ω' - B t ω' | ℱ t] ω) ^ 2 ∂QK ≤
      δ ^ 2 * (Real.sqrt (C_markov * C_Z4) / K) := by
  let B := ouCenteredPrice μ S₀ W
  let Gref := dualRefDrift δ Φ₀ μ S₀ W T
  let GK := truncatedDualRefDrift δ Φ₀ μ S₀ W T K
  let QK := simpleDualMeasure hW hWc μ S₀ T GK
  let σM := optimalFeedbackDiffusion δ T
  let C_markov : ℝ := 2 * D₁ ^ 2 + 2 * D₂ ^ 2 * (1 + M_sup)
  let C_Z4 : ℝ := (4 * (T : ℝ) ^ 2 * Kσ ^ 2) ^ 2 * (8 * D₁ ^ 4 + 8 * D₂ ^ 4 * M_sup)
  have hGref_loc := locallyBrownianIntegrable_dualRefDrift hW hWc hδ Φ₀ μ S₀ T
  have hGK_pred : IsStronglyPredictable ℱ GK :=
    isStronglyPredictable_truncatedDualRefDrift hW hWc hδ Φ₀ μ S₀ T K
  have hGK_bdd (s : ℝ≥0) (_ : s ∈ Ioc 0 T) (ω : Ω) : |GK s ω| ≤ K :=
    (abs_truncatedDualRefDrift_le hK0.le s ω).1
  have hGK_dom (s : ℝ≥0) (_ : s ∈ Ioc 0 T) (ω : Ω) : |GK s ω| ≤ |Gref s ω| :=
    (abs_truncatedDualRefDrift_le hK0.le s ω).2
  have hGK_gt (s : ℝ≥0) (hs : T < s) (ω : Ω) : GK s ω = 0 :=
    truncatedDualRefDrift_eq_zero_of_gt hK0.le hs ω
  have hGK_loc := locallyBrownianIntegrable_of_bdd_Ioc_gt hW hWc μ S₀ hGK_pred hK0.le hGK_bdd hGK_gt
  obtain ⟨_, _, _, hQP, _, _, _⟩ :=
    isFilteredPreBrownianReal_simpleDualMeasure hW hWc μ S₀ T hGK_loc hGK_bdd
  have hcon := integral_sq_condExp_sub_optimalFeedback_le hW hWc hδ Φ₀ μ S₀ hGK_pred hK0.le
    hGK_bdd hGK_gt ht.2
  let Z : Ω → ℝ := fun ω ↦ ∫ s in Ioc t T, σM s * (GK s ω - Gref s ω) ∂nnvolume
  have hZ_bnd (ω : Ω) : |Z ω| ≤ 2 * (T : ℝ) * Kσ * (D₁ + D₂ * Real.sqrt (pathSupSq B T ω)) := by
    have hG_on : IntegrableOn (fun s ↦ Gref s ω) (Ioc t T) nnvolume := by
      let dr_cont : ℝ≥0 → ℝ := fun s ↦
        (riccatiP11 δ (max 0 ((T : ℝ) - (s : ℝ))) * (μ - ouStockPrice μ S₀ W s ω) +
          (riccatiP12 δ (max 0 ((T : ℝ) - (s : ℝ))) - 1) *
            optimalSharePosition δ Φ₀ μ S₀ W T s ω) + (μ - S₀ - B s ω)
      have hcont : Continuous dr_cont :=
        ((((continuous_riccatiP11_cut hδ T).comp NNReal.continuous_coe).mul
            (continuous_const.sub (continuous_ouStockPrice μ S₀ (hWc ω)))).add
          ((((continuous_riccatiP12_cut hδ T).comp NNReal.continuous_coe).sub
            continuous_const).mul
            (continuous_optimalSharePosition hδ Φ₀ μ S₀ (hWc ω)))).add
          (continuous_const.sub (continuous_ouCenteredPrice μ S₀ (hWc ω)))
      refine ((integrableOn_Ioc_of_continuous hcont T).mono_set
        (Ioc_subset_Ioc_left bot_le)).congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
      dsimp only [Gref, dr_cont]
      rw [dualRefDrift_apply, ite_eq_left hs.2, dualDensityDrift_apply, ite_eq_left hs.2,
        ouDrift_eq_sub_ouCenteredPrice,
        max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.2))]
    have hGK_on : IntegrableOn (fun s ↦ GK s ω) (Ioc t T) nnvolume :=
      IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
        ((hGK_pred.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable K
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          rw [Real.norm_eq_abs]; exact hGK_bdd s ⟨bot_le.trans_lt hs.1, hs.2⟩ ω)
    have hσ_on : IntegrableOn (fun s ↦ σM s * (GK s ω - Gref s ω)) (Ioc t T) nnvolume := by
      refine ((hGK_on.sub hG_on).norm.const_mul Kσ).mono' ?_ ?_
      · exact (((brownianIntegrable_optimalFeedbackDiffusion (ℱ := ℱ) (Q := QK)
          hδ T).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable.mul
          (hGK_on.sub hG_on).aestronglyMeasurable
      · refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        have hσs : |σM s| ≤ Kσ := by
          dsimp only [σM]; rw [optimalFeedbackDiffusion_apply, ite_eq_left hs.2,
            ← max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.2))]
          exact hCσ s ⟨bot_le, hs.2⟩
        exact mul_le_mul_of_nonneg_right hσs (abs_nonneg _)
    have hcst := integrableOn_const (μ := nnvolume) (s := Ioc t T)
      (C := 2 * Kσ * (D₁ + D₂ * Real.sqrt (pathSupSq B T ω)))
      (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
    calc |Z ω| ≤ ∫ s in Ioc t T, |σM s * (GK s ω - Gref s ω)| ∂nnvolume := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun s ↦ σM s * (GK s ω - Gref s ω))
      _ ≤ ∫ _ in Ioc t T, 2 * Kσ * (D₁ + D₂ * Real.sqrt (pathSupSq B T ω)) ∂nnvolume := by
          refine setIntegral_mono_on hσ_on.norm hcst measurableSet_Ioc fun s hs ↦ ?_
          have hσs : |σM s| ≤ Kσ := by
            dsimp only [σM]; rw [optimalFeedbackDiffusion_apply, ite_eq_left hs.2,
              ← max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.2))]
            exact hCσ s ⟨bot_le, hs.2⟩
          have hGs : |Gref s ω| ≤ D₁ + D₂ * Real.sqrt (pathSupSq B T ω) := hG_lin s (hWc ω)
          have hGKs : |GK s ω| ≤ D₁ + D₂ * Real.sqrt (pathSupSq B T ω) :=
            (hGK_dom s ⟨bot_le.trans_lt hs.1, hs.2⟩ ω).trans hGs
          have hdiff : |GK s ω - Gref s ω| ≤ 2 * (D₁ + D₂ * Real.sqrt (pathSupSq B T ω)) :=
            (abs_sub _ _).trans (by linarith)
          rw [abs_mul]
          exact (mul_le_mul hσs hdiff (abs_nonneg _) hKσ).trans_eq (by ring)
      _ = ((T : ℝ) - (t : ℝ)) * (2 * Kσ * (D₁ + D₂ * Real.sqrt (pathSupSq B T ω))) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
            ENNReal.coe_toReal, NNReal.coe_sub ht.2]
      _ ≤ 2 * (T : ℝ) * Kσ * (D₁ + D₂ * Real.sqrt (pathSupSq B T ω)) := by
          have hsub : (T : ℝ) - (t : ℝ) ≤ (T : ℝ) := by linarith [t.coe_nonneg]
          calc ((T : ℝ) - (t : ℝ)) * (2 * Kσ * (D₁ + D₂ * Real.sqrt (pathSupSq B T ω)))
              ≤ (T : ℝ) * (2 * Kσ * (D₁ + D₂ * Real.sqrt (pathSupSq B T ω))) :=
                mul_le_mul_of_nonneg_right hsub (by positivity)
            _ = 2 * (T : ℝ) * Kσ * (D₁ + D₂ * Real.sqrt (pathSupSq B T ω)) := by ring
  have hZ_vanish :
      (fun ω ↦ (Z ω) ^ 2) =ᵐ[QK] fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) ω * (Z ω) ^ 2 := by
    filter_upwards [hQP hmsup_ae_P] with ω hmsup
    by_cases hmem : ω ∈ E
    · rw [Set.indicator_of_mem hmem, one_mul]
    · have hle_K : D₁ + D₂ * Real.sqrt (pathSupSq B T ω) ≤ K := by
        have hnot : ¬ K < D₁ + D₂ * Real.sqrt (msup ω) := by
          have hmem' := hmem; rw [hE_def] at hmem'; exact hmem'
        rw [← hmsup] at hnot; exact not_lt.mp hnot
      have hZ0 : Z ω = 0 := setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ by
        have hs_bd : |Gref s ω| ≤ K := (hG_lin s (hWc ω)).trans hle_K
        have hGK_eq : GK s ω = Gref s ω := by
          dsimp only [GK]; rw [truncatedDualRefDrift_apply,
            min_eq_right (abs_le.mp hs_bd).2, max_eq_right (abs_le.mp hs_bd).1]
        rw [hGK_eq, sub_self, mul_zero]
      rw [Set.indicator_of_notMem hmem, zero_mul, hZ0, zero_pow two_ne_zero]
  have hZ2_aem : AEStronglyMeasurable (fun ω ↦ (Z ω) ^ 2) QK := by
    have hunc : StronglyMeasurable (fun q : ℝ≥0 × Ω ↦ σM q.1 * (GK q.1 q.2 - Gref q.1 q.2)) :=
      ((brownianIntegrable_optimalFeedbackDiffusion (ℱ := ℱ) (Q := QK)
        hδ T).isStronglyPredictable.mono ℱ.predictable_le_prod).mul
        ((hGK_pred.mono ℱ.predictable_le_prod).sub
          (hGref_loc.isStronglyPredictable.mono ℱ.predictable_le_prod))
    have : IsFiniteMeasure (nnvolume.restrict (Ioc t T)) :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    exact (hunc.integral_prod_left.pow 2).aestronglyMeasurable
  have hZ4_bnd (ω : Ω) : ((Z ω) ^ 2) ^ 2 ≤
      (4 * (T : ℝ) ^ 2 * Kσ ^ 2) ^ 2 * (8 * D₁ ^ 4 + 8 * D₂ ^ 4 * (pathSupSq B T ω) ^ 2) := by
    have hMnn := pathSupSq_nonneg T (continuous_ouCenteredPrice μ S₀ (hWc ω))
    have hsq1 : (Z ω) ^ 2 ≤
        4 * (T : ℝ) ^ 2 * Kσ ^ 2 * (2 * D₁ ^ 2 + 2 * D₂ ^ 2 * pathSupSq B T ω) := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hZ_bnd ω) 2
      rw [sq_abs] at h1
      have h2' : (D₁ + D₂ * Real.sqrt (pathSupSq B T ω)) ^ 2 ≤
          2 * D₁ ^ 2 + 2 * (D₂ * Real.sqrt (pathSupSq B T ω)) ^ 2 := by
        nlinarith [sq_nonneg (D₁ - D₂ * Real.sqrt (pathSupSq B T ω))]
      rw [mul_pow, Real.sq_sqrt hMnn] at h2'
      have h2 : (D₁ + D₂ * Real.sqrt (pathSupSq B T ω)) ^ 2 ≤
          2 * D₁ ^ 2 + 2 * D₂ ^ 2 * pathSupSq B T ω := by linarith
      have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * (T : ℝ) ^ 2 * Kσ ^ 2)
      exact h1.trans ((by ring : (2 * (T : ℝ) * Kσ * (D₁ + D₂ * Real.sqrt (pathSupSq B T ω))) ^ 2 =
        4 * (T : ℝ) ^ 2 * Kσ ^ 2 * (D₁ + D₂ * Real.sqrt (pathSupSq B T ω)) ^ 2).symm ▸ hmul)
    have hsq2 := pow_le_pow_left₀ (sq_nonneg (Z ω)) hsq1 2
    have h3 : (2 * D₁ ^ 2 + 2 * D₂ ^ 2 * pathSupSq B T ω) ^ 2 ≤
        8 * D₁ ^ 4 + 8 * D₂ ^ 4 * (pathSupSq B T ω) ^ 2 := by
      nlinarith [sq_nonneg (2 * D₁ ^ 2 - 2 * D₂ ^ 2 * pathSupSq B T ω)]
    have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (4 * (T : ℝ) ^ 2 * Kσ ^ 2) ^ 2)
    exact hsq2.trans ((by ring : (4 * (T : ℝ) ^ 2 * Kσ ^ 2 *
        (2 * D₁ ^ 2 + 2 * D₂ ^ 2 * pathSupSq B T ω)) ^ 2 =
      (4 * (T : ℝ) ^ 2 * Kσ ^ 2) ^ 2 * (2 * D₁ ^ 2 + 2 * D₂ ^ 2 * pathSupSq B T ω) ^ 2).symm ▸ hmul)
  have hZ2_lp : MemLp (fun ω ↦ (Z ω) ^ 2) 2 QK := by
    refine (memLp_two_iff_integrable_sq hZ2_aem).mpr ?_
    refine ((integrable_const ((4 * (T : ℝ) ^ 2 * Kσ ^ 2) ^ 2 * (8 * D₁ ^ 4))).add
      (hB4_int.const_mul ((4 * (T : ℝ) ^ 2 * Kσ ^ 2) ^ 2 * (8 * D₂ ^ 4)))).mono'
      (hZ2_aem.pow 2) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    exact (hZ4_bnd ω).trans_eq (by ring)
  have hZ4_int_le : ∫ ω, ((Z ω) ^ 2) ^ 2 ∂QK ≤ C_Z4 := by
    have hint := integral_mono hZ2_lp.integrable_sq
      ((integrable_const ((4 * (T : ℝ) ^ 2 * Kσ ^ 2) ^ 2 * (8 * D₁ ^ 4))).add
        (hB4_int.const_mul ((4 * (T : ℝ) ^ 2 * Kσ ^ 2) ^ 2 * (8 * D₂ ^ 4))))
      fun ω ↦ by
        dsimp only [Pi.add_apply]
        exact (hZ4_bnd ω).trans_eq (by ring)
    simp only [Pi.add_apply] at hint
    rw [integral_add (integrable_const ((4 * (T : ℝ) ^ 2 * Kσ ^ 2) ^ 2 * (8 * D₁ ^ 4)))
        (hB4_int.const_mul ((4 * (T : ℝ) ^ 2 * Kσ ^ 2) ^ 2 * (8 * D₂ ^ 4))),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at hint
    have hmul : (4 * (T : ℝ) ^ 2 * Kσ ^ 2) ^ 2 * (8 * D₂ ^ 4) * ∫ ω, (pathSupSq B T ω) ^ 2 ∂QK ≤
        (4 * (T : ℝ) ^ 2 * Kσ ^ 2) ^ 2 * (8 * D₂ ^ 4) * M_sup :=
      mul_le_mul_of_nonneg_left hB4_le (by positivity)
    dsimp only [C_Z4]; linarith
  have hind_lp : MemLp (E.indicator (fun _ ↦ (1 : ℝ))) 2 QK :=
    MemLp.of_bound ((aestronglyMeasurable_const).indicator hE_meas) 1 (.of_forall fun ω ↦ by
      by_cases h : ω ∈ E <;> simp [h])
  have hind_sq : ∫ ω, (E.indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2 ∂QK = QK.real E := by
    rw [show (fun ω ↦ (E.indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2) =
        E.indicator (fun _ ↦ (1 : ℝ)) from funext fun ω ↦ by
          by_cases h : ω ∈ E <;> simp [h],
      integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one]
  have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq hind_lp hZ2_lp
  rw [← integral_congr_ae hZ_vanish, hind_sq] at hcs
  have hZ2_bd : ∫ ω, (Z ω) ^ 2 ∂QK ≤ Real.sqrt (C_markov * C_Z4) / K := by
    have hsq : (∫ ω, (Z ω) ^ 2 ∂QK) ^ 2 ≤ (C_markov * C_Z4) / K ^ 2 := by
      calc (∫ ω, (Z ω) ^ 2 ∂QK) ^ 2
          ≤ QK.real E * ∫ ω, ((Z ω) ^ 2) ^ 2 ∂QK := hcs
        _ ≤ (C_markov / K ^ 2) * C_Z4 :=
            mul_le_mul hE_markov hZ4_int_le (integral_nonneg fun _ ↦ sq_nonneg _)
              (by dsimp [C_markov]; positivity)
        _ = (C_markov * C_Z4) / K ^ 2 := by ring
    calc ∫ ω, (Z ω) ^ 2 ∂QK
        ≤ Real.sqrt ((∫ ω, (Z ω) ^ 2 ∂QK) ^ 2) :=
          (le_abs_self _).trans_eq (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((C_markov * C_Z4) / K ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (C_markov * C_Z4) / K := by
          rw [Real.sqrt_div (by dsimp [C_markov, C_Z4]; positivity), Real.sqrt_sq hK0.le]
  exact hcon.trans (mul_le_mul_of_nonneg_left hZ2_bd (sq_nonneg δ))

private lemma integrableOn_condExp_sub_sq {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) {K : ℝ} (hK0 : 0 < K) :
    let QK := simpleDualMeasure hW hWc μ S₀ T (truncatedDualRefDrift δ Φ₀ μ S₀ W T K)
    let B := ouCenteredPrice μ S₀ W
    let φh := optimalFeedbackStrategy δ Φ₀ μ S₀ W T
    IntegrableOn (fun t ↦ ∫ ω, (φh t ω - δ * QK[fun ω' ↦ B T ω' - B t ω' | ℱ t] ω) ^ 2 ∂QK)
      (Ioc 0 T) nnvolume := by
  let GK := truncatedDualRefDrift δ Φ₀ μ S₀ W T K
  let QK := simpleDualMeasure hW hWc μ S₀ T GK
  let B := ouCenteredPrice μ S₀ W
  let φh := optimalFeedbackStrategy δ Φ₀ μ S₀ W T
  have hGK_pred : IsStronglyPredictable ℱ GK :=
    isStronglyPredictable_truncatedDualRefDrift hW hWc hδ Φ₀ μ S₀ T K
  have hGK_bdd (s : ℝ≥0) (_ : s ∈ Ioc 0 T) (ω : Ω) : |GK s ω| ≤ K :=
    (abs_truncatedDualRefDrift_le hK0.le s ω).1
  have hGK_gt (s : ℝ≥0) (hs : T < s) (ω : Ω) : GK s ω = 0 :=
    truncatedDualRefDrift_eq_zero_of_gt hK0.le hs ω
  have hGK_loc := locallyBrownianIntegrable_of_bdd_Ioc_gt hW hWc μ S₀ hGK_pred hK0.le hGK_bdd hGK_gt
  obtain ⟨hQ_prob, hQR, _, _, _, _, _⟩ :=
    isFilteredPreBrownianReal_simpleDualMeasure hW hWc μ S₀ T hGK_loc hGK_bdd
  obtain ⟨_, _, hkl⟩ :=
    llr_simpleDualMeasure_bounded_ae_eq hW hWc μ S₀ T hGK_pred hK0.le hGK_bdd hGK_gt
  let f₁ : ℝ≥0 → ℝ := fun t ↦ ∫ ω, (φh t ω) ^ 2 ∂QK
  let f₂ : ℝ≥0 → ℝ := fun t ↦ ∫ ω, φh t ω * (B T ω - B (min t T) ω) ∂QK
  let f₃ : ℝ≥0 → ℝ := fun t ↦ ∫ ω, (QK[fun ω' ↦ B T ω' - B t ω' | ℱ t] ω) ^ 2 ∂QK
  obtain ⟨K₁, K₂, hK₁, hK₂, hφ_lin⟩ :=
    exists_linear_bound_optimalFeedbackStrategy (W := W) hδ Φ₀ μ S₀ T
  have hsup := integrable_pathSupSq_of_klDiv_ne_top hW hWc μ S₀ T hQR hkl
  have hBT_lp := memLp_ouCenteredPrice_of_klDiv_ne_top hW hWc μ S₀ T hQR hkl le_rfl
  have hW_adp : StronglyAdapted ℱ W := fun s ↦ (hW.adapted s).stronglyMeasurable
  have hB_adp := stronglyAdapted_ouCenteredPrice μ S₀ hW_adp hWc
  have hφ_adp := stronglyAdapted_optimalFeedbackStrategy hδ Φ₀ μ S₀ hW_adp hWc T
  have hφ_cont : ∀ ω, Continuous fun t : ℝ≥0 ↦ φh t ω := fun ω ↦
    continuous_optimalFeedbackStrategy hδ Φ₀ μ S₀ (hWc ω)
  have hB_cont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω := fun ω ↦
    continuous_ouCenteredPrice μ S₀ (hWc ω)
  have hφ_sq_pt (t : ℝ≥0) (ω : Ω) :
      (φh t ω) ^ 2 ≤ 2 * K₁ ^ 2 + 2 * K₂ ^ 2 * pathSupSq B T ω := by
    have h1 := hφ_lin t (hWc ω)
    have hM_nn := pathSupSq_nonneg T (hB_cont ω)
    have h2 : (K₁ + K₂ * Real.sqrt (pathSupSq B T ω)) ^ 2 ≤
        2 * K₁ ^ 2 + 2 * (K₂ * Real.sqrt (pathSupSq B T ω)) ^ 2 := by
      nlinarith [sq_nonneg (K₁ - K₂ * Real.sqrt (pathSupSq B T ω))]
    calc (φh t ω) ^ 2 = |φh t ω| ^ 2 := (sq_abs _).symm
      _ ≤ (K₁ + K₂ * Real.sqrt (pathSupSq B T ω)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ 2 * K₁ ^ 2 + 2 * (K₂ * Real.sqrt (pathSupSq B T ω)) ^ 2 := h2
      _ = 2 * K₁ ^ 2 + 2 * K₂ ^ 2 * pathSupSq B T ω := by rw [mul_pow, Real.sq_sqrt hM_nn]; ring
  have hφ_lp (t : ℝ≥0) : MemLp (φh t) 2 QK := by
    have hsm : StronglyMeasurable (φh t) := (hφ_adp t).mono (ℱ.le t)
    refine (memLp_two_iff_integrable_sq hsm.aestronglyMeasurable).mpr ?_
    refine ((integrable_const (2 * K₁ ^ 2)).add (hsup.const_mul (2 * K₂ ^ 2))).mono'
      (hsm.pow 2).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hφ_sq_pt t ω
  have hf₁_cont : Continuous f₁ :=
    MeasureTheory.continuous_of_dominated (F := fun t ω ↦ (φh t ω) ^ 2)
      (bound := fun ω ↦ 2 * K₁ ^ 2 + 2 * K₂ ^ 2 * pathSupSq B T ω)
      (fun t ↦ (hφ_lp t).integrable_sq.aestronglyMeasurable)
      (fun t ↦ .of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hφ_sq_pt t ω)
      ((integrable_const (2 * K₁ ^ 2)).add (hsup.const_mul (2 * K₂ ^ 2)))
      (.of_forall fun ω ↦ (hφ_cont ω).pow 2)
  have hf₂_cont : Continuous f₂ :=
    MeasureTheory.continuous_of_dominated
      (F := fun t ω ↦ φh t ω * (B T ω - B (min t T) ω))
      (bound := fun ω ↦ 2 * K₁ ^ 2 + (2 * K₂ ^ 2 + 4) * pathSupSq B T ω)
      (fun t ↦ (((hφ_lp t).integrable one_le_two).aestronglyMeasurable.mul
        ((hBT_lp.integrable one_le_two).aestronglyMeasurable.sub
          (((hB_adp (min t T)).mono (ℱ.le (min t T))).aestronglyMeasurable))))
      (fun t ↦ .of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hMnn := pathSupSq_nonneg T (hB_cont ω)
        have hB_diff_sq : (B T ω - B (min t T) ω) ^ 2 ≤ 4 * pathSupSq B T ω := by
          have h1 := sq_le_pathSupSq (le_refl T) (hB_cont ω)
          have h2 := sq_le_pathSupSq (min_le_right t T) (hB_cont ω)
          nlinarith [sq_nonneg (B T ω + B (min t T) ω)]
        have hcross : |φh t ω| * |B T ω - B (min t T) ω| ≤
            (φh t ω) ^ 2 + (B T ω - B (min t T) ω) ^ 2 := by
          nlinarith [sq_nonneg (|φh t ω| - |B T ω - B (min t T) ω|), sq_abs (φh t ω),
            sq_abs (B T ω - B (min t T) ω)]
        linarith [hφ_sq_pt t ω])
      ((integrable_const (2 * K₁ ^ 2)).add (hsup.const_mul (2 * K₂ ^ 2 + 4)))
      (.of_forall fun ω ↦ (hφ_cont ω).mul
        (continuous_const.sub ((hB_cont ω).comp (continuous_id.min continuous_const))))
  have hf₁_int : IntegrableOn f₁ (Ioc 0 T) nnvolume := integrableOn_Ioc_of_continuous hf₁_cont T
  have hf₂_int : IntegrableOn f₂ (Ioc 0 T) nnvolume := integrableOn_Ioc_of_continuous hf₂_cont T
  have hf₃_int : IntegrableOn f₃ (Ioc 0 T) nnvolume :=
    integrableOn_integral_sq_condExp_sub hW hWc μ S₀ T hQR hkl
  refine ((hf₁_int.sub (hf₂_int.const_mul (2 * δ))).add
    (hf₃_int.const_mul (δ ^ 2))).congr_fun ?_ measurableSet_Ioc
  intro t ht
  have hmin : min t T = t := min_eq_left ht.2
  let CE : Ω → ℝ := QK[fun ω' ↦ B T ω' - B t ω' | ℱ t]
  have hdiff_lp : MemLp (fun ω ↦ B T ω - B t ω) 2 QK :=
    hBT_lp.sub (memLp_ouCenteredPrice_of_klDiv_ne_top hW hWc μ S₀ T hQR hkl ht.2)
  have hCE_lp : MemLp CE 2 QK := hdiff_lp.condExp one_le_two
  have hce_mul : ∫ ω, φh t ω * CE ω ∂QK = f₂ t := by
    dsimp only [f₂]; rw [hmin]
    have hce := ProbabilityTheory.integral_condExp_mul_eq (ℱ.le t) hdiff_lp (hφ_lp t)
      (hφ_adp t).aestronglyMeasurable
    calc ∫ ω, φh t ω * CE ω ∂QK
        = ∫ ω, CE ω * φh t ω ∂QK := integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _)
      _ = ∫ ω, (B T ω - B t ω) * φh t ω ∂QK := hce
      _ = ∫ ω, φh t ω * (B T ω - B t ω) ∂QK :=
          integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _)
  have h1 : Integrable (fun ω ↦ (φh t ω) ^ 2) QK := (hφ_lp t).integrable_sq
  have h2 : Integrable (fun ω ↦ 2 * δ * (φh t ω * CE ω)) QK :=
    ((hφ_lp t).integrable_mul hCE_lp).const_mul (2 * δ)
  have h3 : Integrable (fun ω ↦ δ ^ 2 * (CE ω) ^ 2) QK := hCE_lp.integrable_sq.const_mul (δ ^ 2)
  dsimp only [Pi.add_apply, Pi.sub_apply, f₁, f₃]; rw [← hce_mul]
  calc (∫ ω, (φh t ω) ^ 2 ∂QK) - 2 * δ * ∫ ω, φh t ω * CE ω ∂QK +
        δ ^ 2 * ∫ ω, (CE ω) ^ 2 ∂QK
      = (∫ ω, (φh t ω) ^ 2 - 2 * δ * (φh t ω * CE ω) ∂QK) + ∫ ω, δ ^ 2 * (CE ω) ^ 2 ∂QK := by
          rw [integral_sub h1 h2, integral_const_mul, integral_const_mul]
    _ = ∫ ω, ((φh t ω) ^ 2 - 2 * δ * (φh t ω * CE ω) + δ ^ 2 * (CE ω) ^ 2) ∂QK :=
          (integral_add (h1.sub h2) h3).symm
    _ = ∫ ω, (φh t ω - δ * CE ω) ^ 2 ∂QK := integral_congr_ae (.of_forall fun ω ↦ by ring)

/-- Convergence of the dual objective along `[-K, K]`-truncated dual Girsanov measures
`Q_K = simpleDualMeasure hW hWc μ S₀ T (truncatedDualRefDrift δ Φ₀ μ S₀ W T K)` to the optimal
certainty equivalent `optimalCertaintyEquivalent δ Φ₀ μ S₀ T` as `K → ∞` (`0 < δ`). -/
theorem tendsto_dualObjective_truncatedDual {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    Tendsto (fun K : ℝ ↦ dualObjective δ Φ₀ μ S₀ hW T
        (simpleDualMeasure hW hWc μ S₀ T (truncatedDualRefDrift δ Φ₀ μ S₀ W T K)))
      atTop (𝓝 (optimalCertaintyEquivalent δ Φ₀ μ S₀ T)) := by
  let B := ouCenteredPrice μ S₀ W
  let Gref := dualRefDrift δ Φ₀ μ S₀ W T
  let GK (K : ℝ) := truncatedDualRefDrift δ Φ₀ μ S₀ W T K
  let QK (K : ℝ) := simpleDualMeasure hW hWc μ S₀ T (GK K)
  let Qhat := optimalDualMeasure δ Φ₀ μ S₀ hW T
  let φh := optimalFeedbackStrategy δ Φ₀ μ S₀ W T
  let C₀ := optimalCertaintyEquivalent δ Φ₀ μ S₀ T
  obtain ⟨D₁, D₂, hD₁, hD₂, hG_lin⟩ := exists_linear_bound_dualRefDrift (W := W) hδ Φ₀ μ S₀ T
  obtain ⟨M_sup, hM_sup, h_unif⟩ :=
    exists_uniform_supSq_moments_of_dominated hW hWc hδ Φ₀ μ S₀ T
  obtain ⟨A₁, A₂, _, _, hV_bnd⟩ :=
    exists_quad_bound_portfolioWealth_optimal (W := W) hδ Φ₀ μ S₀ T
  obtain ⟨B₁, B₂, _, _, hX_bnd⟩ := exists_quad_bound_ouLogDensityPathwise μ S₀ B T
  have hW_adp : StronglyAdapted ℱ W := fun s ↦ (hW.adapted s).stronglyMeasurable
  have hB_adp := stronglyAdapted_ouCenteredPrice μ S₀ hW_adp hWc
  have hmsup_aem : AEMeasurable (pathSupSq B T) P :=
    aemeasurable_pathSupSq (fun t ↦ ((hB_adp t).mono (ℱ.le t)).aemeasurable) T
      (.of_forall fun ω ↦ continuous_ouCenteredPrice μ S₀ (hWc ω))
  let msup : Ω → ℝ := hmsup_aem.mk (pathSupSq B T)
  have hmsup_meas : Measurable msup := hmsup_aem.measurable_mk
  have hmsup_ae_P : pathSupSq B T =ᵐ[P] msup := hmsup_aem.ae_eq_mk
  let E (K : ℝ) : Set Ω := {ω | K < D₁ + D₂ * Real.sqrt (msup ω)}
  have hE_meas (K : ℝ) : MeasurableSet (E K) :=
    measurableSet_lt measurable_const
      (measurable_const.add (measurable_const.mul hmsup_meas.sqrt))
  let σ_fn : ℝ≥0 → ℝ := fun r ↦ 1 - riccatiP12 δ (max 0 ((T : ℝ) - (r : ℝ)))
  have hσ_cont : Continuous σ_fn :=
    continuous_const.sub ((continuous_riccatiP12_cut hδ T).comp NNReal.continuous_coe)
  obtain ⟨Cσ, hCσ_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ≥0) T) hσ_cont.continuousOn
  let Kσ : ℝ := max Cσ 0
  have hKσ : 0 ≤ Kσ := le_max_right _ _
  have hCσ (s : ℝ≥0) (hs : s ∈ Icc (0 : ℝ≥0) T) :
      |(1 : ℝ) - riccatiP12 δ (max 0 ((T : ℝ) - (s : ℝ)))| ≤ Kσ :=
    (hCσ_raw s hs).trans (le_max_left _ _)
  let C_markov : ℝ := 2 * D₁ ^ 2 + 2 * D₂ ^ 2 * (1 + M_sup)
  let C_Z4 : ℝ := (4 * (T : ℝ) ^ 2 * Kσ ^ 2) ^ 2 * (8 * D₁ ^ 4 + 8 * D₂ ^ 4 * M_sup)
  let C_llr : ℝ := 2 * (2 * (T : ℝ) * (2 * D₁ ^ 2 + 2 * D₂ ^ 2 * (1 + M_sup)) +
    (1 / 2 : ℝ) * (T : ℝ) ^ 2 * (8 * D₁ ^ 4 + 8 * D₂ ^ 4 * M_sup)) +
    2 * (2 * (|C₀| + A₁ + B₁) ^ 2 + 2 * (A₂ + B₂) ^ 2 * M_sup)
  let C_tot : ℝ := Real.sqrt (C_markov * C_llr) +
    (1 / (2 * δ)) * (T : ℝ) * δ ^ 2 * Real.sqrt (C_markov * C_Z4)
  have hgap_bound : ∀ K : ℝ, 1 ≤ K →
      0 ≤ dualObjective δ Φ₀ μ S₀ hW T (QK K) - C₀ ∧
      dualObjective δ Φ₀ μ S₀ hW T (QK K) - C₀ ≤ C_tot / K := by
    intro K hK1
    have hKpos : 0 < K := zero_lt_one.trans_le hK1
    have hGK_pred := isStronglyPredictable_truncatedDualRefDrift hW hWc hδ Φ₀ μ S₀ T K
    have hGK_bdd (s : ℝ≥0) (_ : s ∈ Ioc 0 T) (ω : Ω) : |GK K s ω| ≤ K :=
      (abs_truncatedDualRefDrift_le hKpos.le s ω).1
    have hGK_dom (s : ℝ≥0) (_ : s ∈ Ioc 0 T) (ω : Ω) : |GK K s ω| ≤ |Gref s ω| :=
      (abs_truncatedDualRefDrift_le hKpos.le s ω).2
    have hGK_gt (s : ℝ≥0) (hs : T < s) (ω : Ω) : GK K s ω = 0 :=
      truncatedDualRefDrift_eq_zero_of_gt hKpos.le hs ω
    have hGK_loc :=
      locallyBrownianIntegrable_of_bdd_Ioc_gt hW hWc μ S₀ hGK_pred hKpos.le hGK_bdd hGK_gt
    obtain ⟨hQ_prob, hQR, hRQ, hQP, _, _, _⟩ :=
      isFilteredPreBrownianReal_simpleDualMeasure hW hWc μ S₀ T hGK_loc hGK_bdd
    obtain ⟨_, _, hkl⟩ :=
      llr_simpleDualMeasure_bounded_ae_eq hW hWc μ S₀ T hGK_pred hKpos.le hGK_bdd hGK_gt
    obtain ⟨hB4_int, hB4_le, hB1_int, hB1_le⟩ := h_unif hGK_loc hKpos.le hGK_bdd hGK_dom
    have hE_markov := markov_tail_prob_le hQP hWc μ S₀ T hmsup_ae_P hKpos hB1_int hB1_le rfl
      (hE_meas K)
    have hQ_adm : IsDualAdmissibleMeasure hW μ S₀ T (QK K) :=
      (isDualAdmissibleMeasure_iff hW μ S₀ T (QK K)).mpr ⟨hQ_prob, hQR, hRQ, hkl⟩
    have hgap := dualObjective_sub_optimalCertaintyEquivalent hW hWc hδ Φ₀ μ S₀ T hQR hkl
    have hgap_nn : 0 ≤ dualObjective δ Φ₀ μ S₀ hW T (QK K) - C₀ := by
      have := optimalCertaintyEquivalent_le_dualObjective hW hWc hδ Φ₀ μ S₀ T hQ_adm
      dsimp only [C₀]; linarith
    have hkl_term := klDiv_truncated_le hW hWc hδ Φ₀ μ S₀ T hM_sup
      hG_lin hV_bnd hX_bnd hmsup_ae_P hKpos rfl (hE_meas K) hE_markov hB4_int hB4_le hB1_int hB1_le
    have hce_pt : ∀ t ∈ Ioc 0 T,
        ∫ ω, (φh t ω - δ * (QK K)[fun ω' ↦ B T ω' - B t ω' | ℱ t] ω) ^ 2 ∂(QK K) ≤
          δ ^ 2 * (Real.sqrt (C_markov * C_Z4) / K) :=
      fun t ht ↦ condExp_sub_truncated_le hW hWc hδ Φ₀ μ S₀ T hD₁ hD₂ hM_sup hKσ hKpos hG_lin
        hCσ hmsup_ae_P rfl (hE_meas K) hE_markov hB4_int hB4_le ht
    have hce_int_on := integrableOn_condExp_sub_sq hW hWc hδ Φ₀ μ S₀ T hKpos
    have hce_int_le : ∫ t in Ioc 0 T,
        ∫ ω, (φh t ω - δ * (QK K)[fun ω' ↦ B T ω' - B t ω' | ℱ t] ω) ^ 2 ∂(QK K) ∂nnvolume ≤
        (T : ℝ) * δ ^ 2 * (Real.sqrt (C_markov * C_Z4) / K) := by
      calc ∫ t in Ioc 0 T,
            ∫ ω, (φh t ω - δ * (QK K)[fun ω' ↦ B T ω' - B t ω' | ℱ t] ω) ^ 2 ∂(QK K) ∂nnvolume
          ≤ ∫ _ in Ioc 0 T, δ ^ 2 * (Real.sqrt (C_markov * C_Z4) / K) ∂nnvolume :=
            setIntegral_mono_on hce_int_on
              (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
              measurableSet_Ioc hce_pt
        _ = (T : ℝ) * δ ^ 2 * (Real.sqrt (C_markov * C_Z4) / K) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
              ENNReal.coe_toReal]; ring
    refine ⟨hgap_nn, ?_⟩
    rw [hgap]
    have h2 : (1 / (2 * δ)) * ∫ t in Ioc 0 T,
        ∫ ω, (φh t ω - δ * (QK K)[fun ω' ↦ B T ω' - B t ω' | ℱ t] ω) ^ 2 ∂(QK K) ∂nnvolume ≤
        (1 / (2 * δ)) * ((T : ℝ) * δ ^ 2 * (Real.sqrt (C_markov * C_Z4) / K)) :=
      mul_le_mul_of_nonneg_left hce_int_le (by positivity)
    calc (klDiv (QK K) Qhat).toReal + (1 / (2 * δ)) * ∫ t in Ioc 0 T,
            ∫ ω, (φh t ω - δ * (QK K)[fun ω' ↦ B T ω' - B t ω' | ℱ t] ω) ^ 2 ∂(QK K) ∂nnvolume
        ≤ Real.sqrt (C_markov * C_llr) / K +
            (1 / (2 * δ)) * ((T : ℝ) * δ ^ 2 * (Real.sqrt (C_markov * C_Z4) / K)) :=
          add_le_add hkl_term h2
      _ = C_tot / K := by dsimp only [C_tot]; ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun K ↦ norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun K : ℝ ↦ C_tot / K) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with K hK1
  obtain ⟨hnn, hle⟩ := hgap_bound K hK1
  rwa [Real.norm_eq_abs, abs_of_nonneg hnn]

end TruncatedDualConvergence

end Papers.arxiv_2509_25472

end
