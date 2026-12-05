module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadezhda Gribkova, Mengqi Wang, Ričardas
   Zitikis, "Fundamentals of non-parametric statistical inference for integrated quantiles",
   arXiv:2501.17722, https://arxiv.org/abs/2501.17722, DOI:
   https://doi.org/10.1016/j.risk.2025.100026. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17722.GeneralConsistencyBias
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky

/-!
# Quantile Continuity Criterion and Asymptotic Distribution Transfer for Integrated Quantiles

Design-free quantile consistency under continuity of `genInvCdf F`, rate-`A_n` remainder
negligibility under Kolmogorov tightness, and Slutsky asymptotic distribution equivalences for
scaled upper-, lower-, and middle-layer integrated quantile estimators (re-exporting consistency
and bias results from `Papers.«arxiv-2501.17722».GeneralConsistencyBias`).

## Main declarations

* `Papers.«arxiv-2501.17722».tendstoInDistribution_iff_of_tendstoInMeasure_sub`: symmetric
  distributional equivalence under an $o_{\mathbb{P}}(1)$ difference.
* `Papers.«arxiv-2501.17722».tendsto_measureReal_abs_genInvCdf_sub_gt_of_continuousAt`,
  `Papers.«arxiv-2501.17722».tendstoInMeasure_genInvCdf_of_continuousAt`,
  `Papers.«arxiv-2501.17722».tendsto_measureReal_kolmogorovCdfDist_of_tight`,
  `Papers.«arxiv-2501.17722».tendstoInMeasure_genInvCdf_of_continuousAt_of_tight`: quantile
  consistency from uniform CDF convergence or Kolmogorov tightness when `genInvCdf F` is
  continuous at `p`.
* `Papers.«arxiv-2501.17722».tendsto_measureReal_mul_quantileRem_gt`,
  `Papers.«arxiv-2501.17722».tendstoInMeasure_mul_quantileRem`: $o_{\mathbb{P}}(1)$ negligibility
  of the scaled remainder `A n * quantileRem p F (F_n n ω)`.
* `Papers.«arxiv-2501.17722».mul_upperLayerInt_sub_tendstoInMeasure`,
  `Papers.«arxiv-2501.17722».tendstoInDistribution_mul_upperLayerInt_iff`,
  `Papers.«arxiv-2501.17722».tendstoInDistribution_mul_upperLayerInt_iff_of_continuousAt`,
  `Papers.«arxiv-2501.17722».tendstoInDistribution_mul_upperLayerInt_iff_of_measurable`:
  asymptotic distribution transfer for the upper-layer integrated quantile.
* `Papers.«arxiv-2501.17722».mul_lowerLayerInt_sub_tendstoInMeasure`,
  `Papers.«arxiv-2501.17722».tendstoInDistribution_mul_lowerLayerInt_iff`,
  `Papers.«arxiv-2501.17722».tendstoInDistribution_mul_lowerLayerInt_iff_of_continuousAt`,
  `Papers.«arxiv-2501.17722».tendstoInDistribution_mul_lowerLayerInt_iff_of_measurable`:
  asymptotic distribution transfer for the lower-layer integrated quantile.
* `Papers.«arxiv-2501.17722».mul_middleLayerInt_sub_tendstoInMeasure`,
  `Papers.«arxiv-2501.17722».tendstoInDistribution_mul_middleLayerInt_iff`,
  `Papers.«arxiv-2501.17722».tendstoInDistribution_mul_middleLayerInt_iff_of_continuousAt`,
  `Papers.«arxiv-2501.17722».tendstoInDistribution_mul_middleLayerInt_iff_of_measurable`:
  asymptotic distribution transfer for the middle-layer integrated quantile.

## Source correspondence

Formalizes Nadezhda Gribkova, Mengqi Wang, and Ričardas Zitikis, *Fundamentals of non-parametric
statistical inference for integrated quantiles*, `arXiv:2501.17722v3`
(`IntegratedQ-21.tex`):
* `\label{lemma-1}`: `tendsto_measureReal_abs_genInvCdf_sub_gt_of_continuousAt`,
  `tendstoInMeasure_genInvCdf_of_continuousAt`, `tendsto_measureReal_kolmogorovCdfDist_of_tight`,
  `tendstoInMeasure_genInvCdf_of_continuousAt_of_tight`.
* `\label{corollary-3upper}`, `\eqref{cond-1upper}`, `\eqref{cond-2upper}`,
  `\eqref{eq-1dupper}`, `\eqref{eq-1dupper-a}`, `\eqref{eq-1dupper-b}`:
  `tendsto_measureReal_mul_quantileRem_gt`, `tendstoInMeasure_mul_quantileRem`,
  `mul_upperLayerInt_sub_tendstoInMeasure`, `tendstoInDistribution_mul_upperLayerInt_iff`,
  `tendstoInDistribution_mul_upperLayerInt_iff_of_continuousAt`,
  `tendstoInDistribution_mul_upperLayerInt_iff_of_measurable`.
* `\label{corollary-3lower}`, `\eqref{eq-1da}`, `\eqref{eq-1da-a}`, `\eqref{eq-1da-b}`:
  `mul_lowerLayerInt_sub_tendstoInMeasure`, `tendstoInDistribution_mul_lowerLayerInt_iff`,
  `tendstoInDistribution_mul_lowerLayerInt_iff_of_continuousAt`,
  `tendstoInDistribution_mul_lowerLayerInt_iff_of_measurable`.
* `\label{corollary-3middle}`, `\eqref{eq-1db}`, `\eqref{eq-1db-a}`, `\eqref{eq-1db-b}`:
  `mul_middleLayerInt_sub_tendstoInMeasure`, `tendstoInDistribution_mul_middleLayerInt_iff`,
  `tendstoInDistribution_mul_middleLayerInt_iff_of_continuousAt`,
  `tendstoInDistribution_mul_middleLayerInt_iff_of_measurable`.
-/

public section

namespace Papers.arxiv_2501_17722

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Quantile continuity criterion and asymptotic distribution transfer -/

section QuantileContinuityAndAsymptoticDistribution

private lemma kolmogorovCdfDist_nonneg_inf {F G : ℝ → ℝ} (hF : IsCdf F) (hG : IsCdf G) :
    0 ≤ kolmogorovCdfDist F G :=
  (abs_nonneg _).trans
    (abs_sub_le_kolmogorovCdfDist (bddAbove_range_abs_sub_of_Icc hF.mem_Icc hG.mem_Icc) 0)

private lemma intervalIntegrable_cdf_inf {F : ℝ → ℝ} (hF : IsCdf F) (a b : ℝ) :
    IntervalIntegrable F volume a b :=
  hF.monotone.intervalIntegrable

private lemma measureReal_mono_ae_inf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A B : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ A → ω ∈ B) :
    P.real A ≤ P.real B := by
  have hsub : A ⊆ B ∪ {ω | ¬(ω ∈ A → ω ∈ B)} := fun ω hA ↦
    (em (ω ∈ A → ω ∈ B)).elim (fun hAB ↦ Or.inl (hAB hA)) Or.inr
  exact ENNReal.toReal_mono (measure_ne_top P B) ((measure_mono hsub).trans
    ((measure_union_le _ _).trans_eq (by rw [ae_iff.mp h, add_zero])))

private lemma tendstoInMeasure_of_eventually_ae_zero_inf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {l : Filter ℕ}
    (h : ∀ᶠ n in l, ∀ᵐ ω ∂P, X n ω = 0) :
    TendstoInMeasure P X l (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_tendsto_measureReal_lt]
  intro ε hε
  refine tendsto_const_nhds.congr' (h.mono fun n hn ↦ ?_)
  symm
  refine le_antisymm ?_ measureReal_nonneg
  calc P.real {ω | ε < |X n ω - 0|}
      ≤ P.real (∅ : Set Ω) := measureReal_mono_ae_inf (hn.mono fun ω h0 hgt ↦ by
        simp [h0] at hgt; linarith)
    _ = 0 := measureReal_empty

private lemma tendstoInMeasure_sub_zero_add_inf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : ℕ → Ω → ℝ} {l : Filter ℕ}
    (hX : TendstoInMeasure P X l (fun _ ↦ 0)) (hY : TendstoInMeasure P Y l (fun _ ↦ 0)) :
    TendstoInMeasure P (fun n ω ↦ X n ω + Y n ω) l (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_tendsto_measureReal_lt] at hX hY ⊢
  intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε)))
  have hsub : {ω | ε < |X n ω + Y n ω - 0|} ⊆
      {ω | ε / 2 < |X n ω|} ∪ {ω | ε / 2 < |Y n ω|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, sub_zero, Set.mem_union] at hω ⊢
    by_contra! hle
    linarith [abs_add_le (X n ω) (Y n ω), hle.1, hle.2]
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

private lemma tendstoInMeasure_sub_zero_neg_inf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {l : Filter ℕ}
    (hX : TendstoInMeasure P X l (fun _ ↦ 0)) :
    TendstoInMeasure P (fun n ω ↦ -X n ω) l (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_tendsto_measureReal_lt] at hX ⊢
  intro ε hε; simpa only [sub_zero, abs_neg] using hX ε hε

private lemma tendstoInMeasure_iff_of_sub_tendstoInMeasure_inf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X Y : ℕ → Ω → ℝ} {l : Filter ℕ}
    (hdiff : TendstoInMeasure P (fun n ω ↦ X n ω - Y n ω) l (fun _ ↦ 0)) :
    TendstoInMeasure P X l (fun _ ↦ 0) ↔ TendstoInMeasure P Y l (fun _ ↦ 0) :=
  ⟨fun hX ↦ (show Y = fun n ω ↦ X n ω + -(X n ω - Y n ω) by ext; ring) ▸
      tendstoInMeasure_sub_zero_add_inf hX (tendstoInMeasure_sub_zero_neg_inf hdiff),
   fun hY ↦ (show X = fun n ω ↦ Y n ω + (X n ω - Y n ω) by ext; ring) ▸
      tendstoInMeasure_sub_zero_add_inf hY hdiff⟩

/-- Distributional equivalence under an asymptotically negligible difference in probability. -/
theorem tendstoInDistribution_iff_of_tendstoInMeasure_sub {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X Y : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {l : Filter ℕ}
    [l.IsCountablyGenerated] (hX : ∀ n, AEMeasurable (X n) P) (hY : ∀ n, AEMeasurable (Y n) P)
    (hdiff : TendstoInMeasure P (fun n ω ↦ X n ω - Y n ω) l (fun _ ↦ 0)) :
    TendstoInDistribution X l Z (fun _ ↦ P) P' ↔
      TendstoInDistribution Y l Z (fun _ ↦ P) P' := by
  have hdist : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ dist (Y n ω) (X n ω)}) l (𝓝 0) := by
    intro ε hε
    simpa only [Real.dist_eq, abs_sub_comm (Y _ _), sub_zero] using
      (tendstoInMeasure_iff_measureReal_dist.mp hdiff) ε hε
  refine ⟨fun hXZ ↦ tendstoInDistribution_of_tendsto_measure_dist_ge hXZ hY hdist,
    fun hYZ ↦ tendstoInDistribution_of_tendsto_measure_dist_ge hYZ hX fun ε hε ↦ ?_⟩
  simpa only [Real.dist_eq, abs_sub_comm (X _ _)] using hdist ε hε

private lemma tendstoInDistribution_neg_iff {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Y : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {l : Filter ℕ} :
    TendstoInDistribution (fun n ω ↦ -Y n ω) l Z (fun _ ↦ P) P' ↔
      TendstoInDistribution Y l (fun ω' ↦ -Z ω') (fun _ ↦ P) P' := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hc := h.continuous_comp continuous_neg
    have hY : (fun i ↦ Neg.neg ∘ fun ω ↦ -Y i ω) = Y := by ext n ω; exact neg_neg (Y n ω)
    exact hY ▸ hc
  · have hc := h.continuous_comp continuous_neg
    have hZ : (Neg.neg ∘ fun ω' ↦ -Z ω') = Z := by ext ω'; exact neg_neg (Z ω')
    exact hZ ▸ hc

/-- Quantile consistency (`P.real` tail form) from uniform CDF convergence when `genInvCdf F` is
continuous at `p ∈ (0, 1)`. -/
theorem tendsto_measureReal_abs_genInvCdf_sub_gt_of_continuousAt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : ℝ → ℝ} (hF : IsCdf F)
    {F_n : ℕ → Ω → ℝ → ℝ} (hFn : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, IsCdf (F_n n ω))
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hcont : ContinuousAt (genInvCdf F) p)
    (h_unif : ∀ δ > 0, Tendsto (fun n ↦ P.real {ω | δ < kolmogorovCdfDist (F_n n ω) F})
      atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ε < |genInvCdf (F_n n ω) p - genInvCdf F p|}) atTop (𝓝 0) := by
  obtain ⟨hleft, hright⟩ := (continuousAt_genInvCdf_iff hF hp).mp hcont (ε / 2) (half_pos hε)
  have hmod : 0 < quantileModulus F p (ε / 2) := by
    rw [quantileModulus_apply]; exact lt_min (sub_pos.mpr hleft) (sub_pos.mpr hright)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (hFn.mono fun n hn ↦ measureReal_mono_ae_inf (hn.mono fun ω hG hgt ↦ ?_))
    (h_unif (quantileModulus F p (ε / 2) / 2) (half_pos hmod))
  simp only [Set.mem_ofPred_eq] at hgt ⊢
  by_contra! hle
  linarith [hG.abs_genInvCdf_sub_le_of_kolmogorovCdfDist_lt hF hp.1
    (hle.trans_lt (half_lt_self hmod))]

/-- Quantile consistency (`TendstoInMeasure`) from uniform CDF convergence when `genInvCdf F` is
continuous at `p ∈ (0, 1)`. -/
theorem tendstoInMeasure_genInvCdf_of_continuousAt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : ℝ → ℝ} (hF : IsCdf F)
    {F_n : ℕ → Ω → ℝ → ℝ} (hFn : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, IsCdf (F_n n ω))
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hcont : ContinuousAt (genInvCdf F) p)
    (h_unif : ∀ δ > 0, Tendsto (fun n ↦ P.real {ω | δ < kolmogorovCdfDist (F_n n ω) F})
      atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω ↦ genInvCdf (F_n n ω) p) atTop (fun _ ↦ genInvCdf F p) := by
  rw [tendstoInMeasure_iff_tendsto_measureReal_lt]
  intro ε hε
  exact tendsto_measureReal_abs_genInvCdf_sub_gt_of_continuousAt hF hFn hp hcont h_unif hε

/-- Uniform CDF convergence from Kolmogorov tightness at rate `A n → +∞`. -/
theorem tendsto_measureReal_kolmogorovCdfDist_of_tight {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : ℝ → ℝ} {F_n : ℕ → Ω → ℝ → ℝ}
    {A : ℕ → ℝ} (hA : Tendsto A atTop atTop)
    (h_tight : ∀ η > 0, ∃ K > 0, ∀ᶠ n in atTop,
      P.real {ω | K < A n * kolmogorovCdfDist (F_n n ω) F} < η)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ P.real {ω | δ < kolmogorovCdfDist (F_n n ω) F}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨K, _, hK⟩ := h_tight η hη
  filter_upwards [hK, hA.eventually (eventually_gt_atTop (max 0 (K / δ)))] with n hn hAn
  have hAn_pos : 0 < A n := (le_max_left 0 (K / δ)).trans_lt hAn
  have hK_lt : K < A n * δ := (div_lt_iff₀ hδ).mp ((le_max_right 0 (K / δ)).trans_lt hAn)
  have hsub : {ω | δ < kolmogorovCdfDist (F_n n ω) F} ⊆
      {ω | K < A n * kolmogorovCdfDist (F_n n ω) F} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact hK_lt.trans (mul_lt_mul_of_pos_left hω hAn_pos)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono hsub).trans_lt hn

/-- Quantile consistency from Kolmogorov tightness at rate `A n → +∞` when `genInvCdf F` is
continuous at `p ∈ (0, 1)`. -/
theorem tendstoInMeasure_genInvCdf_of_continuousAt_of_tight {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : ℝ → ℝ} (hF : IsCdf F)
    {F_n : ℕ → Ω → ℝ → ℝ} (hFn : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, IsCdf (F_n n ω))
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hcont : ContinuousAt (genInvCdf F) p)
    {A : ℕ → ℝ} (hA : Tendsto A atTop atTop)
    (h_tight : ∀ η > 0, ∃ K > 0, ∀ᶠ n in atTop,
      P.real {ω | K < A n * kolmogorovCdfDist (F_n n ω) F} < η) :
    TendstoInMeasure P (fun n ω ↦ genInvCdf (F_n n ω) p) atTop (fun _ ↦ genInvCdf F p) :=
  tendstoInMeasure_genInvCdf_of_continuousAt hF hFn hp hcont
    (fun _ hδ ↦ tendsto_measureReal_kolmogorovCdfDist_of_tight hA h_tight hδ)

/-- Scaled remainder `A n * quantileRem p F (F_n n ω)` converges in probability to `0` under
quantile consistency at `p` and Kolmogorov tightness at rate `A n`. -/
theorem tendsto_measureReal_mul_quantileRem_gt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : ℝ → ℝ} (hF : IsCdf F)
    {F_n : ℕ → Ω → ℝ → ℝ} (hFn : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, IsCdf (F_n n ω))
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {A : ℕ → ℝ} (hA_nonneg : ∀ᶠ n in atTop, 0 ≤ A n)
    (h_q_cons : ∀ δ > 0, Tendsto
      (fun n ↦ P.real {ω | δ < |genInvCdf (F_n n ω) p - genInvCdf F p|}) atTop (𝓝 0))
    (h_tight : ∀ η > 0, ∃ K > 0, ∀ᶠ n in atTop,
      P.real {ω | K < A n * kolmogorovCdfDist (F_n n ω) F} < η)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ε < |A n * quantileRem p F (F_n n ω)|}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨K, hK_pos, hK⟩ := h_tight (η / 2) (half_pos hη)
  have hq := (h_q_cons (ε / K) (div_pos hε hK_pos)).eventually (gt_mem_nhds (half_pos hη))
  filter_upwards [hFn, hA_nonneg, hK, hq] with n hn hAn hKn hqn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hle : P.real {ω | ε < |A n * quantileRem p F (F_n n ω)|} ≤
      P.real {ω | ε / K < |genInvCdf (F_n n ω) p - genInvCdf F p|} +
        P.real {ω | K < A n * kolmogorovCdfDist (F_n n ω) F} := by
    refine (measureReal_mono_ae_inf (hn.mono fun ω hG hgt ↦ ?_)).trans (measureReal_union_le _ _)
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hgt ⊢
    by_contra! hboth
    have habs : |A n * quantileRem p F (F_n n ω)| = A n * quantileRem p F (F_n n ω) :=
      abs_of_nonneg (mul_nonneg hAn (quantileRem_nonneg hG hp))
    have hrem : A n * quantileRem p F (F_n n ω) ≤ ε := by
      calc A n * quantileRem p F (F_n n ω)
          ≤ A n * (|genInvCdf (F_n n ω) p - genInvCdf F p| * kolmogorovCdfDist (F_n n ω) F) :=
            mul_le_mul_of_nonneg_left (quantileRem_le_mul_kolmogorovCdfDist hF hG hp) hAn
        _ = |genInvCdf (F_n n ω) p - genInvCdf F p| * (A n * kolmogorovCdfDist (F_n n ω) F) := by
            ring
        _ ≤ (ε / K) * K := mul_le_mul hboth.1 hboth.2
            (mul_nonneg hAn (kolmogorovCdfDist_nonneg_inf hG hF)) (div_nonneg hε.le hK_pos.le)
        _ = ε := div_mul_cancel₀ _ hK_pos.ne'
    linarith
  linarith

/-- Scaled remainder `A n * quantileRem p F (F_n n ω)` converges in `P`-measure to `0`. -/
theorem tendstoInMeasure_mul_quantileRem {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : ℝ → ℝ} (hF : IsCdf F)
    {F_n : ℕ → Ω → ℝ → ℝ} (hFn : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, IsCdf (F_n n ω))
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {A : ℕ → ℝ} (hA_nonneg : ∀ᶠ n in atTop, 0 ≤ A n)
    (h_q_cons : ∀ δ > 0, Tendsto
      (fun n ↦ P.real {ω | δ < |genInvCdf (F_n n ω) p - genInvCdf F p|}) atTop (𝓝 0))
    (h_tight : ∀ η > 0, ∃ K > 0, ∀ᶠ n in atTop,
      P.real {ω | K < A n * kolmogorovCdfDist (F_n n ω) F} < η) :
    TendstoInMeasure P (fun n ω ↦ A n * quantileRem p F (F_n n ω)) atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_tendsto_measureReal_lt]
  intro ε hε
  simpa only [sub_zero] using
    tendsto_measureReal_mul_quantileRem_gt hF hFn hp hA_nonneg h_q_cons h_tight hε

/-- Scaled asymptotic expansion in probability for `upperLayerInt (F_n n ω) p`. -/
theorem mul_upperLayerInt_sub_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : ℝ → ℝ} (hF : IsUpperMomentCdf 1 F)
    {F_n : ℕ → Ω → ℝ → ℝ} (hFn : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, IsUpperMomentCdf 1 (F_n n ω))
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {A : ℕ → ℝ} (hA_nonneg : ∀ᶠ n in atTop, 0 ≤ A n)
    (h_q_cons : ∀ δ > 0, Tendsto
      (fun n ↦ P.real {ω | δ < |genInvCdf (F_n n ω) p - genInvCdf F p|}) atTop (𝓝 0))
    (h_tight : ∀ η > 0, ∃ K > 0, ∀ᶠ n in atTop,
      P.real {ω | K < A n * kolmogorovCdfDist (F_n n ω) F} < η) :
    TendstoInMeasure P
      (fun n ω ↦ A n * (upperLayerInt (F_n n ω) p - upperLayerInt F p) -
        A n * ∫ x in Set.Ioi (genInvCdf F p), (F x - F_n n ω x)) atTop (fun _ ↦ 0) := by
  have hrem := tendstoInMeasure_sub_zero_neg_inf (tendstoInMeasure_mul_quantileRem hF.isCdf
    (hFn.mono fun _ h ↦ h.mono fun _ hG ↦ hG.isCdf) hp hA_nonneg h_q_cons h_tight)
  have hdiff : TendstoInMeasure P
      (fun n ω ↦ (A n * (upperLayerInt (F_n n ω) p - upperLayerInt F p) -
        A n * ∫ x in Set.Ioi (genInvCdf F p), (F x - F_n n ω x)) -
        (-(A n * quantileRem p F (F_n n ω)))) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_of_eventually_ae_zero_inf (hFn.mono fun n hn ↦ hn.mono fun ω hG ↦ by
      rw [hF.upperLayerInt_sub_eq hG hp]; ring)
  exact (tendstoInMeasure_iff_of_sub_tendstoInMeasure_inf hdiff).mpr hrem

/-- Asymptotic distribution equivalence for `A n * (upperLayerInt (F_n n ω) p - upperLayerInt F p)`
under quantile consistency at `p` and Kolmogorov tightness at rate `A n`. -/
theorem tendstoInDistribution_mul_upperLayerInt_iff {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {F : ℝ → ℝ} (hF : IsUpperMomentCdf 1 F)
    {F_n : ℕ → Ω → ℝ → ℝ} (hFn : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, IsUpperMomentCdf 1 (F_n n ω))
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {A : ℕ → ℝ} (hA_nonneg : ∀ᶠ n in atTop, 0 ≤ A n)
    (h_q_cons : ∀ δ > 0, Tendsto
      (fun n ↦ P.real {ω | δ < |genInvCdf (F_n n ω) p - genInvCdf F p|}) atTop (𝓝 0))
    (h_tight : ∀ η > 0, ∃ K > 0, ∀ᶠ n in atTop,
      P.real {ω | K < A n * kolmogorovCdfDist (F_n n ω) F} < η)
    (hX_meas : ∀ n, AEMeasurable (fun ω ↦ A n * (upperLayerInt (F_n n ω) p - upperLayerInt F p)) P)
    (hY_meas : ∀ n, AEMeasurable
      (fun ω ↦ A n * ((∫ x in Set.Ioi (genInvCdf F p), (1 - F_n n ω x)) -
        ∫ x in Set.Ioi (genInvCdf F p), (1 - F x))) P)
    (Z : Ω' → ℝ) :
    TendstoInDistribution (fun n ω ↦ A n * (upperLayerInt (F_n n ω) p - upperLayerInt F p))
        atTop Z (fun _ ↦ P) P' ↔
      TendstoInDistribution (fun n ω ↦ A n * ((∫ x in Set.Ioi (genInvCdf F p), (1 - F_n n ω x)) -
        ∫ x in Set.Ioi (genInvCdf F p), (1 - F x))) atTop Z (fun _ ↦ P) P' := by
  have hcongr : TendstoInMeasure P
      (fun n ω ↦ (A n * (upperLayerInt (F_n n ω) p - upperLayerInt F p) -
        A n * ∫ x in Set.Ioi (genInvCdf F p), (F x - F_n n ω x)) -
        (A n * (upperLayerInt (F_n n ω) p - upperLayerInt F p) -
          A n * ((∫ x in Set.Ioi (genInvCdf F p), (1 - F_n n ω x)) -
            ∫ x in Set.Ioi (genInvCdf F p), (1 - F x)))) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_of_eventually_ae_zero_inf (hFn.mono fun n hn ↦ hn.mono fun ω hG ↦ by
      rw [hF.setIntegral_Ioi_sub_eq_one_sub_sub hG hp]; ring)
  exact tendstoInDistribution_iff_of_tendstoInMeasure_sub hX_meas hY_meas
    ((tendstoInMeasure_iff_of_sub_tendstoInMeasure_inf hcongr).mp
      (mul_upperLayerInt_sub_tendstoInMeasure hF hFn hp hA_nonneg h_q_cons h_tight))

/-- Asymptotic distribution equivalence for `upperLayerInt` assuming continuity of `genInvCdf F`
at `p`, `A n → +∞`, and Kolmogorov tightness at rate `A n`. -/
theorem tendstoInDistribution_mul_upperLayerInt_iff_of_continuousAt {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {F : ℝ → ℝ} (hF : IsUpperMomentCdf 1 F)
    {F_n : ℕ → Ω → ℝ → ℝ} (hFn : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, IsUpperMomentCdf 1 (F_n n ω))
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hcont : ContinuousAt (genInvCdf F) p)
    {A : ℕ → ℝ} (hA : Tendsto A atTop atTop)
    (h_tight : ∀ η > 0, ∃ K > 0, ∀ᶠ n in atTop,
      P.real {ω | K < A n * kolmogorovCdfDist (F_n n ω) F} < η)
    (hX_meas : ∀ n, AEMeasurable (fun ω ↦ A n * (upperLayerInt (F_n n ω) p - upperLayerInt F p)) P)
    (hY_meas : ∀ n, AEMeasurable
      (fun ω ↦ A n * ((∫ x in Set.Ioi (genInvCdf F p), (1 - F_n n ω x)) -
        ∫ x in Set.Ioi (genInvCdf F p), (1 - F x))) P)
    (Z : Ω' → ℝ) :
    TendstoInDistribution (fun n ω ↦ A n * (upperLayerInt (F_n n ω) p - upperLayerInt F p))
        atTop Z (fun _ ↦ P) P' ↔
      TendstoInDistribution (fun n ω ↦ A n * ((∫ x in Set.Ioi (genInvCdf F p), (1 - F_n n ω x)) -
        ∫ x in Set.Ioi (genInvCdf F p), (1 - F x))) atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_mul_upperLayerInt_iff hF hFn hp
    (hA.eventually (eventually_ge_atTop 0))
    (fun _ hδ ↦ tendsto_measureReal_abs_genInvCdf_sub_gt_of_continuousAt hF.isCdf
      (hFn.mono fun _ h ↦ h.mono fun _ hG ↦ hG.isCdf) hp hcont
      (fun _ hη ↦ tendsto_measureReal_kolmogorovCdfDist_of_tight hA h_tight hη) hδ)
    h_tight hX_meas hY_meas Z

/-- Asymptotic distribution equivalence for `upperLayerInt` under coordinatewise measurability of
each random CDF `F_n n`, continuity of `genInvCdf F` at `p`, `A n → +∞`, and Kolmogorov tightness
at rate `A n`. -/
theorem tendstoInDistribution_mul_upperLayerInt_iff_of_measurable {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {F : ℝ → ℝ} (hF : IsUpperMomentCdf 1 F)
    {F_n : ℕ → Ω → ℝ → ℝ} (hFn : ∀ n, ∀ᵐ ω ∂P, IsUpperMomentCdf 1 (F_n n ω))
    (hFn_meas : ∀ n x, Measurable (fun ω ↦ F_n n ω x))
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hcont : ContinuousAt (genInvCdf F) p)
    {A : ℕ → ℝ} (hA : Tendsto A atTop atTop)
    (h_tight : ∀ η > 0, ∃ K > 0, ∀ᶠ n in atTop,
      P.real {ω | K < A n * kolmogorovCdfDist (F_n n ω) F} < η)
    (Z : Ω' → ℝ) :
    TendstoInDistribution (fun n ω ↦ A n * (upperLayerInt (F_n n ω) p - upperLayerInt F p))
        atTop Z (fun _ ↦ P) P' ↔
      TendstoInDistribution (fun n ω ↦ A n * ((∫ x in Set.Ioi (genInvCdf F p), (1 - F_n n ω x)) -
        ∫ x in Set.Ioi (genInvCdf F p), (1 - F x))) atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_mul_upperLayerInt_iff_of_continuousAt hF (Eventually.of_forall hFn) hp
    hcont hA h_tight
    (fun n ↦ ((aemeasurable_upperLayerInt_of_ae ((hFn n).mono fun _ h ↦ h.isCdf)
      (hFn_meas n) hp).sub_const _).const_mul (A n))
    (fun n ↦ ((aemeasurable_setIntegral_one_sub_cdf_of_ae ((hFn n).mono fun _ h ↦ h.isCdf)
      (hFn_meas n) _).sub_const _).const_mul (A n)) Z

/-- Scaled asymptotic expansion in probability for `lowerLayerInt (F_n n ω) p`. -/
theorem mul_lowerLayerInt_sub_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : ℝ → ℝ} (hF : IsLowerMomentCdf 1 F)
    {F_n : ℕ → Ω → ℝ → ℝ} (hFn : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, IsLowerMomentCdf 1 (F_n n ω))
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {A : ℕ → ℝ} (hA_nonneg : ∀ᶠ n in atTop, 0 ≤ A n)
    (h_q_cons : ∀ δ > 0, Tendsto
      (fun n ↦ P.real {ω | δ < |genInvCdf (F_n n ω) p - genInvCdf F p|}) atTop (𝓝 0))
    (h_tight : ∀ η > 0, ∃ K > 0, ∀ᶠ n in atTop,
      P.real {ω | K < A n * kolmogorovCdfDist (F_n n ω) F} < η) :
    TendstoInMeasure P
      (fun n ω ↦ A n * (lowerLayerInt (F_n n ω) p - lowerLayerInt F p) -
        A n * ∫ x in Set.Iic (genInvCdf F p), (F x - F_n n ω x)) atTop (fun _ ↦ 0) := by
  have hrem := tendstoInMeasure_mul_quantileRem hF.isCdf
    (hFn.mono fun _ h ↦ h.mono fun _ hG ↦ hG.isCdf) hp hA_nonneg h_q_cons h_tight
  have hdiff : TendstoInMeasure P
      (fun n ω ↦ (A n * (lowerLayerInt (F_n n ω) p - lowerLayerInt F p) -
        A n * ∫ x in Set.Iic (genInvCdf F p), (F x - F_n n ω x)) -
        A n * quantileRem p F (F_n n ω)) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_of_eventually_ae_zero_inf (hFn.mono fun n hn ↦ hn.mono fun ω hG ↦ by
      rw [hF.lowerLayerInt_sub_eq hG hp]; ring)
  exact (tendstoInMeasure_iff_of_sub_tendstoInMeasure_inf hdiff).mpr hrem

/-- Asymptotic distribution equivalence for `A n * (lowerLayerInt (F_n n ω) p - lowerLayerInt F p)`
with negated limit `-Z` for the centered lower cumulative integral. -/
theorem tendstoInDistribution_mul_lowerLayerInt_iff {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {F : ℝ → ℝ} (hF : IsLowerMomentCdf 1 F)
    {F_n : ℕ → Ω → ℝ → ℝ} (hFn : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, IsLowerMomentCdf 1 (F_n n ω))
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {A : ℕ → ℝ} (hA_nonneg : ∀ᶠ n in atTop, 0 ≤ A n)
    (h_q_cons : ∀ δ > 0, Tendsto
      (fun n ↦ P.real {ω | δ < |genInvCdf (F_n n ω) p - genInvCdf F p|}) atTop (𝓝 0))
    (h_tight : ∀ η > 0, ∃ K > 0, ∀ᶠ n in atTop,
      P.real {ω | K < A n * kolmogorovCdfDist (F_n n ω) F} < η)
    (hX_meas : ∀ n, AEMeasurable (fun ω ↦ A n * (lowerLayerInt (F_n n ω) p - lowerLayerInt F p)) P)
    (hY_meas : ∀ n, AEMeasurable (fun ω ↦ A n * ((∫ x in Set.Iic (genInvCdf F p), F_n n ω x) -
      ∫ x in Set.Iic (genInvCdf F p), F x)) P)
    (Z : Ω' → ℝ) :
    TendstoInDistribution (fun n ω ↦ A n * (lowerLayerInt (F_n n ω) p - lowerLayerInt F p))
        atTop Z (fun _ ↦ P) P' ↔
      TendstoInDistribution (fun n ω ↦ A n * ((∫ x in Set.Iic (genInvCdf F p), F_n n ω x) -
        ∫ x in Set.Iic (genInvCdf F p), F x)) atTop (fun ω' ↦ -Z ω') (fun _ ↦ P) P' := by
  have hcongr : TendstoInMeasure P
      (fun n ω ↦ (A n * (lowerLayerInt (F_n n ω) p - lowerLayerInt F p) -
        A n * ∫ x in Set.Iic (genInvCdf F p), (F x - F_n n ω x)) -
        (A n * (lowerLayerInt (F_n n ω) p - lowerLayerInt F p) -
          (-(A n * ((∫ x in Set.Iic (genInvCdf F p), F_n n ω x) -
            ∫ x in Set.Iic (genInvCdf F p), F x))))) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_of_eventually_ae_zero_inf (hFn.mono fun n hn ↦ hn.mono fun ω hG ↦ by
      rw [hF.setIntegral_Iic_sub_eq hG hp]; ring)
  rw [tendstoInDistribution_iff_of_tendstoInMeasure_sub hX_meas (fun n ↦ (hY_meas n).neg)
    ((tendstoInMeasure_iff_of_sub_tendstoInMeasure_inf hcongr).mp
      (mul_lowerLayerInt_sub_tendstoInMeasure hF hFn hp hA_nonneg h_q_cons h_tight))]
  exact tendstoInDistribution_neg_iff

/-- Asymptotic distribution equivalence for `lowerLayerInt` assuming continuity of `genInvCdf F`
at `p`, `A n → +∞`, and Kolmogorov tightness at rate `A n`. -/
theorem tendstoInDistribution_mul_lowerLayerInt_iff_of_continuousAt {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {F : ℝ → ℝ} (hF : IsLowerMomentCdf 1 F)
    {F_n : ℕ → Ω → ℝ → ℝ} (hFn : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, IsLowerMomentCdf 1 (F_n n ω))
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hcont : ContinuousAt (genInvCdf F) p)
    {A : ℕ → ℝ} (hA : Tendsto A atTop atTop)
    (h_tight : ∀ η > 0, ∃ K > 0, ∀ᶠ n in atTop,
      P.real {ω | K < A n * kolmogorovCdfDist (F_n n ω) F} < η)
    (hX_meas : ∀ n, AEMeasurable (fun ω ↦ A n * (lowerLayerInt (F_n n ω) p - lowerLayerInt F p)) P)
    (hY_meas : ∀ n, AEMeasurable (fun ω ↦ A n * ((∫ x in Set.Iic (genInvCdf F p), F_n n ω x) -
      ∫ x in Set.Iic (genInvCdf F p), F x)) P)
    (Z : Ω' → ℝ) :
    TendstoInDistribution (fun n ω ↦ A n * (lowerLayerInt (F_n n ω) p - lowerLayerInt F p))
        atTop Z (fun _ ↦ P) P' ↔
      TendstoInDistribution (fun n ω ↦ A n * ((∫ x in Set.Iic (genInvCdf F p), F_n n ω x) -
        ∫ x in Set.Iic (genInvCdf F p), F x)) atTop (fun ω' ↦ -Z ω') (fun _ ↦ P) P' :=
  tendstoInDistribution_mul_lowerLayerInt_iff hF hFn hp
    (hA.eventually (eventually_ge_atTop 0))
    (fun _ hδ ↦ tendsto_measureReal_abs_genInvCdf_sub_gt_of_continuousAt hF.isCdf
      (hFn.mono fun _ h ↦ h.mono fun _ hG ↦ hG.isCdf) hp hcont
      (fun _ hη ↦ tendsto_measureReal_kolmogorovCdfDist_of_tight hA h_tight hη) hδ)
    h_tight hX_meas hY_meas Z

/-- Asymptotic distribution equivalence for `lowerLayerInt` under coordinatewise measurability of
each random CDF `F_n n`, continuity of `genInvCdf F` at `p`, `A n → +∞`, and Kolmogorov tightness
at rate `A n`. -/
theorem tendstoInDistribution_mul_lowerLayerInt_iff_of_measurable {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {F : ℝ → ℝ} (hF : IsLowerMomentCdf 1 F)
    {F_n : ℕ → Ω → ℝ → ℝ} (hFn : ∀ n, ∀ᵐ ω ∂P, IsLowerMomentCdf 1 (F_n n ω))
    (hFn_meas : ∀ n x, Measurable (fun ω ↦ F_n n ω x))
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hcont : ContinuousAt (genInvCdf F) p)
    {A : ℕ → ℝ} (hA : Tendsto A atTop atTop)
    (h_tight : ∀ η > 0, ∃ K > 0, ∀ᶠ n in atTop,
      P.real {ω | K < A n * kolmogorovCdfDist (F_n n ω) F} < η)
    (Z : Ω' → ℝ) :
    TendstoInDistribution (fun n ω ↦ A n * (lowerLayerInt (F_n n ω) p - lowerLayerInt F p))
        atTop Z (fun _ ↦ P) P' ↔
      TendstoInDistribution (fun n ω ↦ A n * ((∫ x in Set.Iic (genInvCdf F p), F_n n ω x) -
        ∫ x in Set.Iic (genInvCdf F p), F x)) atTop (fun ω' ↦ -Z ω') (fun _ ↦ P) P' :=
  tendstoInDistribution_mul_lowerLayerInt_iff_of_continuousAt hF (Eventually.of_forall hFn) hp
    hcont hA h_tight
    (fun n ↦ ((aemeasurable_lowerLayerInt_of_ae ((hFn n).mono fun _ h ↦ h.isCdf)
      (hFn_meas n) hp).sub_const _).const_mul (A n))
    (fun n ↦ ((aemeasurable_setIntegral_cdf_of_ae ((hFn n).mono fun _ h ↦ h.isCdf)
      (hFn_meas n) _).sub_const _).const_mul (A n)) Z

/-- Scaled asymptotic expansion in probability for `middleLayerInt (F_n n ω) p₁ p₂`. -/
theorem mul_middleLayerInt_sub_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : ℝ → ℝ} (hF : IsCdf F)
    {F_n : ℕ → Ω → ℝ → ℝ} (hFn : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, IsCdf (F_n n ω))
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1)
    {A : ℕ → ℝ} (hA_nonneg : ∀ᶠ n in atTop, 0 ≤ A n)
    (h_q1_cons : ∀ δ > 0, Tendsto
      (fun n ↦ P.real {ω | δ < |genInvCdf (F_n n ω) p₁ - genInvCdf F p₁|}) atTop (𝓝 0))
    (h_q2_cons : ∀ δ > 0, Tendsto
      (fun n ↦ P.real {ω | δ < |genInvCdf (F_n n ω) p₂ - genInvCdf F p₂|}) atTop (𝓝 0))
    (h_tight : ∀ η > 0, ∃ K > 0, ∀ᶠ n in atTop,
      P.real {ω | K < A n * kolmogorovCdfDist (F_n n ω) F} < η) :
    TendstoInMeasure P
      (fun n ω ↦ A n * (middleLayerInt (F_n n ω) p₁ p₂ - middleLayerInt F p₁ p₂) -
        A n * ∫ x in genInvCdf F p₁..genInvCdf F p₂, (F x - F_n n ω x)) atTop (fun _ ↦ 0) := by
  have hrem := tendstoInMeasure_sub_zero_add_inf
    (tendstoInMeasure_mul_quantileRem hF hFn ⟨hp₁.trans hp₁₂, hp₂⟩ hA_nonneg h_q2_cons h_tight)
    (tendstoInMeasure_sub_zero_neg_inf
      (tendstoInMeasure_mul_quantileRem hF hFn ⟨hp₁, hp₁₂.trans hp₂⟩ hA_nonneg h_q1_cons h_tight))
  have hdiff : TendstoInMeasure P
      (fun n ω ↦ (A n * (middleLayerInt (F_n n ω) p₁ p₂ - middleLayerInt F p₁ p₂) -
        A n * ∫ x in genInvCdf F p₁..genInvCdf F p₂, (F x - F_n n ω x)) -
        (A n * quantileRem p₂ F (F_n n ω) + -(A n * quantileRem p₁ F (F_n n ω))))
      atTop (fun _ ↦ 0) :=
    tendstoInMeasure_of_eventually_ae_zero_inf (hFn.mono fun n hn ↦ hn.mono fun ω hG ↦ by
      rw [middleLayerInt_sub_eq hF hG hp₁ hp₁₂ hp₂]; ring)
  exact (tendstoInMeasure_iff_of_sub_tendstoInMeasure_inf hdiff).mpr hrem

/-- Asymptotic distribution equivalence for `middleLayerInt (F_n n ω) p₁ p₂` with negated limit
`-Z` for the centered middle interval integral. -/
theorem tendstoInDistribution_mul_middleLayerInt_iff {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {F : ℝ → ℝ} (hF : IsCdf F)
    {F_n : ℕ → Ω → ℝ → ℝ} (hFn : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, IsCdf (F_n n ω))
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1)
    {A : ℕ → ℝ} (hA_nonneg : ∀ᶠ n in atTop, 0 ≤ A n)
    (h_q1_cons : ∀ δ > 0, Tendsto
      (fun n ↦ P.real {ω | δ < |genInvCdf (F_n n ω) p₁ - genInvCdf F p₁|}) atTop (𝓝 0))
    (h_q2_cons : ∀ δ > 0, Tendsto
      (fun n ↦ P.real {ω | δ < |genInvCdf (F_n n ω) p₂ - genInvCdf F p₂|}) atTop (𝓝 0))
    (h_tight : ∀ η > 0, ∃ K > 0, ∀ᶠ n in atTop,
      P.real {ω | K < A n * kolmogorovCdfDist (F_n n ω) F} < η)
    (hX_meas : ∀ n, AEMeasurable
      (fun ω ↦ A n * (middleLayerInt (F_n n ω) p₁ p₂ - middleLayerInt F p₁ p₂)) P)
    (hY_meas : ∀ n, AEMeasurable
      (fun ω ↦ A n * ((∫ x in genInvCdf F p₁..genInvCdf F p₂, F_n n ω x) -
        ∫ x in genInvCdf F p₁..genInvCdf F p₂, F x)) P)
    (Z : Ω' → ℝ) :
    TendstoInDistribution
        (fun n ω ↦ A n * (middleLayerInt (F_n n ω) p₁ p₂ - middleLayerInt F p₁ p₂))
        atTop Z (fun _ ↦ P) P' ↔
      TendstoInDistribution (fun n ω ↦ A n * ((∫ x in genInvCdf F p₁..genInvCdf F p₂, F_n n ω x) -
        ∫ x in genInvCdf F p₁..genInvCdf F p₂, F x)) atTop (fun ω' ↦ -Z ω') (fun _ ↦ P) P' := by
  have hcongr : TendstoInMeasure P
      (fun n ω ↦ (A n * (middleLayerInt (F_n n ω) p₁ p₂ - middleLayerInt F p₁ p₂) -
        A n * ∫ x in genInvCdf F p₁..genInvCdf F p₂, (F x - F_n n ω x)) -
        (A n * (middleLayerInt (F_n n ω) p₁ p₂ - middleLayerInt F p₁ p₂) -
          (-(A n * ((∫ x in genInvCdf F p₁..genInvCdf F p₂, F_n n ω x) -
            ∫ x in genInvCdf F p₁..genInvCdf F p₂, F x))))) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_of_eventually_ae_zero_inf (hFn.mono fun n hn ↦ hn.mono fun ω hG ↦ by
      rw [intervalIntegral.integral_sub (intervalIntegrable_cdf_inf hF _ _)
        (intervalIntegrable_cdf_inf hG _ _)]; ring)
  rw [tendstoInDistribution_iff_of_tendstoInMeasure_sub hX_meas (fun n ↦ (hY_meas n).neg)
    ((tendstoInMeasure_iff_of_sub_tendstoInMeasure_inf hcongr).mp
      (mul_middleLayerInt_sub_tendstoInMeasure hF hFn hp₁ hp₁₂ hp₂ hA_nonneg h_q1_cons
        h_q2_cons h_tight))]
  exact tendstoInDistribution_neg_iff

/-- Asymptotic distribution equivalence for `middleLayerInt` assuming continuity of `genInvCdf F`
at `p₁` and `p₂`, `A n → +∞`, and Kolmogorov tightness at rate `A n`. -/
theorem tendstoInDistribution_mul_middleLayerInt_iff_of_continuousAt {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {F : ℝ → ℝ} (hF : IsCdf F)
    {F_n : ℕ → Ω → ℝ → ℝ} (hFn : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, IsCdf (F_n n ω))
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1)
    (hcont₁ : ContinuousAt (genInvCdf F) p₁) (hcont₂ : ContinuousAt (genInvCdf F) p₂)
    {A : ℕ → ℝ} (hA : Tendsto A atTop atTop)
    (h_tight : ∀ η > 0, ∃ K > 0, ∀ᶠ n in atTop,
      P.real {ω | K < A n * kolmogorovCdfDist (F_n n ω) F} < η)
    (hX_meas : ∀ n, AEMeasurable
      (fun ω ↦ A n * (middleLayerInt (F_n n ω) p₁ p₂ - middleLayerInt F p₁ p₂)) P)
    (hY_meas : ∀ n, AEMeasurable
      (fun ω ↦ A n * ((∫ x in genInvCdf F p₁..genInvCdf F p₂, F_n n ω x) -
        ∫ x in genInvCdf F p₁..genInvCdf F p₂, F x)) P)
    (Z : Ω' → ℝ) :
    TendstoInDistribution
        (fun n ω ↦ A n * (middleLayerInt (F_n n ω) p₁ p₂ - middleLayerInt F p₁ p₂))
        atTop Z (fun _ ↦ P) P' ↔
      TendstoInDistribution (fun n ω ↦ A n * ((∫ x in genInvCdf F p₁..genInvCdf F p₂, F_n n ω x) -
        ∫ x in genInvCdf F p₁..genInvCdf F p₂, F x)) atTop (fun ω' ↦ -Z ω') (fun _ ↦ P) P' :=
  tendstoInDistribution_mul_middleLayerInt_iff hF hFn hp₁ hp₁₂ hp₂
    (hA.eventually (eventually_ge_atTop 0))
    (fun _ hδ ↦ tendsto_measureReal_abs_genInvCdf_sub_gt_of_continuousAt hF hFn
      ⟨hp₁, hp₁₂.trans hp₂⟩ hcont₁
      (fun _ hη ↦ tendsto_measureReal_kolmogorovCdfDist_of_tight hA h_tight hη) hδ)
    (fun _ hδ ↦ tendsto_measureReal_abs_genInvCdf_sub_gt_of_continuousAt hF hFn
      ⟨hp₁.trans hp₁₂, hp₂⟩ hcont₂
      (fun _ hη ↦ tendsto_measureReal_kolmogorovCdfDist_of_tight hA h_tight hη) hδ)
    h_tight hX_meas hY_meas Z

/-- Asymptotic distribution equivalence for `middleLayerInt` under coordinatewise measurability of
each random CDF `F_n n`, continuity of `genInvCdf F` at `p₁` and `p₂`, `A n → +∞`, and Kolmogorov
tightness at rate `A n`. -/
theorem tendstoInDistribution_mul_middleLayerInt_iff_of_measurable {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {F : ℝ → ℝ} (hF : IsCdf F)
    {F_n : ℕ → Ω → ℝ → ℝ} (hFn : ∀ n, ∀ᵐ ω ∂P, IsCdf (F_n n ω))
    (hFn_meas : ∀ n x, Measurable (fun ω ↦ F_n n ω x))
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1)
    (hcont₁ : ContinuousAt (genInvCdf F) p₁) (hcont₂ : ContinuousAt (genInvCdf F) p₂)
    {A : ℕ → ℝ} (hA : Tendsto A atTop atTop)
    (h_tight : ∀ η > 0, ∃ K > 0, ∀ᶠ n in atTop,
      P.real {ω | K < A n * kolmogorovCdfDist (F_n n ω) F} < η)
    (Z : Ω' → ℝ) :
    TendstoInDistribution
        (fun n ω ↦ A n * (middleLayerInt (F_n n ω) p₁ p₂ - middleLayerInt F p₁ p₂))
        atTop Z (fun _ ↦ P) P' ↔
      TendstoInDistribution (fun n ω ↦ A n * ((∫ x in genInvCdf F p₁..genInvCdf F p₂, F_n n ω x) -
        ∫ x in genInvCdf F p₁..genInvCdf F p₂, F x)) atTop (fun ω' ↦ -Z ω') (fun _ ↦ P) P' :=
  tendstoInDistribution_mul_middleLayerInt_iff_of_continuousAt hF (Eventually.of_forall hFn)
    hp₁ hp₁₂ hp₂ hcont₁ hcont₂ hA h_tight
    (fun n ↦ ((aemeasurable_middleLayerInt_of_ae (hFn n) (hFn_meas n) hp₁ hp₂).sub_const
      _).const_mul (A n))
    (fun n ↦ ((aemeasurable_intervalIntegral_cdf_of_ae (hFn n) (hFn_meas n) _ _).sub_const
      _).const_mul (A n)) Z

end QuantileContinuityAndAsymptoticDistribution

end Papers.arxiv_2501_17722
