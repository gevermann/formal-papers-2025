module

/- Source paper attribution (adapted work):
   Adapted from: Elena Kulinskaya and David C. Hoaglin, "Point and interval estimators of a
   changepoint in stochastical dominance between two distributions", arXiv:2512.08823,
   https://arxiv.org/abs/2512.08823. Copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original authors is implied.
-/

public import PaperLib.Probability.Concentration.EmpiricalBernstein
public import PaperLib.Statistics.Sufficiency.CochranSampleMean
public import TauCeti.Probability.Distributions.FisherSnedecor.ChiSquared

import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Two-Sample Normal Variance Ratio and Independence of Means and Standard Deviations

Formalization of the two-sample normal distributional foundations from Section 3
(`\label{sec:estA}`, lines 133–145) of Elena Kulinskaya and David C. Hoaglin, *Point and interval
estimators of a changepoint in stochastical dominance between two distributions*
(`arXiv:2512.08823`, `stoch_dominance.tex`).

For two independent i.i.d. normal samples `X₁ : ι₁ → Ω → ℝ` with `X₁ i ~ N(μ₁, σ₁ ^ 2)` and
`X₂ : ι₂ → Ω → ℝ` with `X₂ j ~ N(μ₂, σ₂ ^ 2)` (`0 < σ₁`, `0 < σ₂`, `1 < Fintype.card ι₁`,
`1 < Fintype.card ι₂`), we establish:
1. Exact bridge identities and measurability / almost-everywhere positivity of
   `ProbabilityTheory.unbiasedSampleVariance` and `ProbabilityTheory.unbiasedSampleStdDev`.
2. Independence of `(sampleMean X₁, sampleMean X₂)` from `(unbiasedSampleStdDev X₁,
   unbiasedSampleStdDev X₂)`, from the standard-deviation ratio `s₁ / s₂`, and of the mean
   difference `sampleMean X₁ - sampleMean X₂` from `s₁ / s₂`.
3. The scaled chi-squared law of `unbiasedSampleVariance X / σ ^ 2` and Fisher's F law
   `fisherSnedecorMeasure (n₁ - 1) (n₂ - 1)` for `(s₁ ^ 2 / σ₁ ^ 2) / (s₂ ^ 2 / σ₂ ^ 2)` and
   `(s₁ / s₂) ^ 2 ~ (σ₁ ^ 2 / σ₂ ^ 2) * F_{n₁ - 1, n₂ - 1}`.
4. Group splitting `Papers.arxiv_2512_08823.indepFun_sum_elim_to_groups` and the canonical
   two-sample Gaussian product measure `Papers.arxiv_2512_08823.twoSampleNormalProdMeasure`
   together with `Fin n₁`, `Fin n₂` specializations (`_fin`) and non-degenerate witnesses.

## Main declarations

- `Papers.arxiv_2512_08823.unbiasedSampleVariance_eq_sampleSumSqDev_div`,
  `Papers.arxiv_2512_08823.unbiasedSampleStdDev_eq_sqrt_sampleSumSqDev_div`: algebraic bridges to
  `ProbabilityTheory.sampleSumSqDev`.
- `Papers.arxiv_2512_08823.aemeasurable_sampleMean_comp`,
  `Papers.arxiv_2512_08823.aemeasurable_unbiasedSampleVariance_comp`,
  `Papers.arxiv_2512_08823.aemeasurable_unbiasedSampleStdDev_comp`: a.e. measurability of sample
  statistics for a.e. measurable random-variable families.
- `Papers.arxiv_2512_08823.hasLaw_unbiasedSampleVariance_div_sq`,
  `Papers.arxiv_2512_08823.ae_pos_unbiasedSampleVariance`,
  `Papers.arxiv_2512_08823.ae_pos_unbiasedSampleStdDev`: scaled chi-squared law and almost-sure
  positivity for normal samples (`1 < Fintype.card ι`, `0 < σ`).
- `Papers.arxiv_2512_08823.indepFun_sampleMean_unbiasedSampleVariance`,
  `Papers.arxiv_2512_08823.indepFun_sampleMean_unbiasedSampleStdDev`,
  `Papers.arxiv_2512_08823.indepFun_twoSample_means_variances`,
  `Papers.arxiv_2512_08823.indepFun_twoSample_means_stdDevs`,
  `Papers.arxiv_2512_08823.indepFun_twoSample_means_stdDevRatio`,
  `Papers.arxiv_2512_08823.indepFun_twoSample_diffMeans_stdDevRatio`: single-sample and
  two-sample independence of sample means and sample variances / standard deviations / ratio
  `s₁ / s₂`.
- `Papers.arxiv_2512_08823.hasLaw_twoSample_varianceRatio_fisherSnedecor`,
  `Papers.arxiv_2512_08823.hasLaw_twoSample_stdDevRatio_sq`: Fisher--Snedecor F law for the
  variance ratio and scaled F law for `(s₁ / s₂) ^ 2`.
- `Papers.arxiv_2512_08823.indepFun_sum_elim_to_groups`: splitting a combined `Sum.elim`
  independent family into two internally independent, mutually independent sample blocks.
- `Papers.arxiv_2512_08823.twoSampleNormalProdMeasure`,
  `Papers.arxiv_2512_08823.instIsProbabilityMeasureTwoSampleNormalProdMeasure`,
  `Papers.arxiv_2512_08823.hasLaw_fst_twoSampleNormalProdMeasure`,
  `Papers.arxiv_2512_08823.hasLaw_snd_twoSampleNormalProdMeasure`,
  `Papers.arxiv_2512_08823.hasLaw_coord_fst_twoSampleNormalProdMeasure`,
  `Papers.arxiv_2512_08823.hasLaw_coord_snd_twoSampleNormalProdMeasure`,
  `Papers.arxiv_2512_08823.iIndepFun_fst_twoSampleNormalProdMeasure`,
  `Papers.arxiv_2512_08823.iIndepFun_snd_twoSampleNormalProdMeasure`,
  `Papers.arxiv_2512_08823.indepFun_fst_snd_twoSampleNormalProdMeasure`: canonical two-sample
  Gaussian product measure and coordinate laws/independence.
- `_fin` specializations (`hasLaw_unbiasedSampleVariance_div_sq_fin`,
  `ae_pos_unbiasedSampleVariance_fin`, `ae_pos_unbiasedSampleStdDev_fin`,
  `indepFun_twoSample_means_stdDevs_fin`, `indepFun_twoSample_means_stdDevRatio_fin`,
  `indepFun_twoSample_diffMeans_stdDevRatio_fin`,
  `hasLaw_twoSample_varianceRatio_fisherSnedecor_fin`, `hasLaw_twoSample_stdDevRatio_sq_fin`) and
  canonical product-measure witnesses (`hasLaw_twoSample_stdDevRatio_sq_two_three_witness`).

## Source correspondence

Corresponds to `stoch_dominance.tex`, Section 3
(`\label{sec:estA}`, lines 133–145):
- Independence of sample means and sample variances of normal random variables (line 141):
  `Papers.arxiv_2512_08823.indepFun_sampleMean_unbiasedSampleVariance`,
  `Papers.arxiv_2512_08823.indepFun_sampleMean_unbiasedSampleStdDev`,
  `Papers.arxiv_2512_08823.indepFun_twoSample_means_variances`,
  `Papers.arxiv_2512_08823.indepFun_twoSample_means_stdDevs`,
  `Papers.arxiv_2512_08823.indepFun_twoSample_means_stdDevRatio`,
  `Papers.arxiv_2512_08823.indepFun_twoSample_diffMeans_stdDevRatio`.
- `(s₁ / s₂) ^ 2 ~ (σ₁ ^ 2 / σ₂ ^ 2) F_{n₁ - 1, n₂ - 1}` and positivity of `s₁, s₂` (line 143):
  `Papers.arxiv_2512_08823.hasLaw_unbiasedSampleVariance_div_sq`,
  `Papers.arxiv_2512_08823.ae_pos_unbiasedSampleVariance`,
  `Papers.arxiv_2512_08823.ae_pos_unbiasedSampleStdDev`,
  `Papers.arxiv_2512_08823.hasLaw_twoSample_varianceRatio_fisherSnedecor`,
  `Papers.arxiv_2512_08823.hasLaw_twoSample_stdDevRatio_sq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_08823

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal

section BridgesAndMeasurability

private lemma measurable_sampleMean_fun {ι : Type*} [Fintype ι] :
    Measurable (sampleMean : (ι → ℝ) → ℝ) := by
  rw [sampleMean_def]
  fun_prop

/-- Bridge expressing `ProbabilityTheory.unbiasedSampleVariance` in terms of
`ProbabilityTheory.sampleSumSqDev`. -/
theorem unbiasedSampleVariance_eq_sampleSumSqDev_div {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    unbiasedSampleVariance x = sampleSumSqDev x / ((Fintype.card ι : ℝ) - 1) := by
  rw [unbiasedSampleVariance_def, sampleSumSqDev_def]

/-- Bridge expressing `ProbabilityTheory.unbiasedSampleStdDev` as the square root of
`sampleSumSqDev x / ((Fintype.card ι : ℝ) - 1)`. -/
lemma unbiasedSampleStdDev_eq_sqrt_sampleSumSqDev_div {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    unbiasedSampleStdDev x = √(sampleSumSqDev x / ((Fintype.card ι : ℝ) - 1)) := by
  rw [unbiasedSampleStdDev_def, unbiasedSampleVariance_eq_sampleSumSqDev_div]

/-- Almost-everywhere measurability of `sampleMean` evaluated on a finite family of a.e. measurable
random variables. -/
lemma aemeasurable_sampleMean_comp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) :
    AEMeasurable (fun ω ↦ sampleMean (fun i ↦ X i ω)) P :=
  measurable_sampleMean_fun.comp_aemeasurable (aemeasurable_pi_iff.mpr hX)

/-- Almost-everywhere measurability of `unbiasedSampleVariance` evaluated on a finite family of
a.e. measurable random variables. -/
lemma aemeasurable_unbiasedSampleVariance_comp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) :
    AEMeasurable (fun ω ↦ unbiasedSampleVariance (fun i ↦ X i ω)) P :=
  measurable_unbiasedSampleVariance.comp_aemeasurable (aemeasurable_pi_iff.mpr hX)

/-- Almost-everywhere measurability of `unbiasedSampleStdDev` evaluated on a finite family of a.e.
measurable random variables. -/
lemma aemeasurable_unbiasedSampleStdDev_comp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) :
    AEMeasurable (fun ω ↦ unbiasedSampleStdDev (fun i ↦ X i ω)) P :=
  measurable_unbiasedSampleStdDev.comp_aemeasurable (aemeasurable_pi_iff.mpr hX)

end BridgesAndMeasurability

section SingleSampleNormal

/-- For mutually independent `X i ~ N(μ, σ ^ 2)` over a finite index type `ι` with
`1 < Fintype.card ι` and `0 < σ`, the scaled unbiased sample variance
`unbiasedSampleVariance X / σ ^ 2` has the distribution of `χ²_{n - 1} / (n - 1)`. -/
theorem hasLaw_unbiasedSampleVariance_div_sq
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {X : ι → Ω → ℝ} {μ σ : ℝ} (hcard : 1 < Fintype.card ι) (hσ : 0 < σ)
    (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ unbiasedSampleVariance (fun i ↦ X i ω) / σ ^ 2)
      ((chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)).map
        (fun y ↦ y / ((Fintype.card ι : ℝ) - 1))) P := by
  let _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hss := hasLaw_sampleSumSqDev_div_sq_of_iIndepFun hσ hind hX
  have hmap : HasLaw (fun y : ℝ ↦ y / ((Fintype.card ι : ℝ) - 1))
      ((chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)).map
        (fun y ↦ y / ((Fintype.card ι : ℝ) - 1)))
      (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) :=
    hasLaw_map (by fun_prop : Measurable fun y : ℝ ↦ y / ((Fintype.card ι : ℝ) - 1)).aemeasurable
  have hscaled := hmap.fun_comp hss
  refine hscaled.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [unbiasedSampleVariance_eq_sampleSumSqDev_div, div_right_comm]

/-- For mutually independent `X i ~ N(μ, σ ^ 2)` with `1 < Fintype.card ι` and `0 < σ`, the
unbiased sample variance is strictly positive almost surely. -/
theorem ae_pos_unbiasedSampleVariance
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {X : ι → Ω → ℝ} {μ σ : ℝ} (hcard : 1 < Fintype.card ι) (hσ : 0 < σ)
    (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∀ᵐ ω ∂P, 0 < unbiasedSampleVariance (fun i ↦ X i ω) := by
  let _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hdf : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have h1 : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hcard
    linarith
  have hss := hasLaw_sampleSumSqDev_div_sq_of_iIndepFun hσ hind hX
  have hchi : ∀ᵐ ω ∂P, 0 < sampleSumSqDev (fun i ↦ X i ω) / σ ^ 2 := by
    have hmap : ∀ᵐ y ∂P.map (fun ω ↦ sampleSumSqDev (fun i ↦ X i ω) / σ ^ 2), y ∈ Ioi 0 := by
      rw [hss.map_eq]
      exact ae_pos_chiSquaredMeasure hdf
    exact (ae_map_iff hss.aemeasurable measurableSet_Ioi).mp hmap
  refine hchi.mono fun ω hω ↦ ?_
  rw [unbiasedSampleVariance_eq_sampleSumSqDev_div]
  have hnum : 0 < sampleSumSqDev (fun i ↦ X i ω) := by
    have hmul := mul_pos hω (sq_pos_of_pos hσ)
    rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hσ.ne')] at hmul
  exact div_pos hnum hdf

/-- For mutually independent `X i ~ N(μ, σ ^ 2)` with `1 < Fintype.card ι` and `0 < σ`, the
unbiased sample standard deviation is strictly positive almost surely. -/
theorem ae_pos_unbiasedSampleStdDev
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {X : ι → Ω → ℝ} {μ σ : ℝ} (hcard : 1 < Fintype.card ι) (hσ : 0 < σ)
    (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∀ᵐ ω ∂P, 0 < unbiasedSampleStdDev (fun i ↦ X i ω) := by
  refine (ae_pos_unbiasedSampleVariance hcard hσ hind hX).mono fun ω hω ↦ ?_
  rw [unbiasedSampleStdDev_def]
  exact Real.sqrt_pos.mpr hω

/-- Independence of `sampleMean` and `unbiasedSampleVariance` for mutually independent
`X i ~ N(μ, σ ^ 2)` (`[Nonempty ι]`, `0 < σ`). -/
theorem indepFun_sampleMean_unbiasedSampleVariance
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] {P : Measure Ω}
    {X : ι → Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    IndepFun (fun ω ↦ sampleMean (fun i ↦ X i ω))
      (fun ω ↦ unbiasedSampleVariance (fun i ↦ X i ω)) P := by
  have hind0 := indepFun_sampleMean_sampleSumSqDev_of_iIndepFun hσ hind hX
  have heq : (fun ω ↦ unbiasedSampleVariance (fun i ↦ X i ω)) =
      (fun s : ℝ ↦ s / ((Fintype.card ι : ℝ) - 1)) ∘
        (fun ω ↦ sampleSumSqDev (fun i ↦ X i ω)) := by
    funext ω
    exact unbiasedSampleVariance_eq_sampleSumSqDev_div _
  rw [heq]
  exact hind0.comp measurable_id (measurable_id.div_const _)

/-- Independence of `sampleMean` and `unbiasedSampleStdDev` for mutually independent
`X i ~ N(μ, σ ^ 2)` (`[Nonempty ι]`, `0 < σ`). -/
theorem indepFun_sampleMean_unbiasedSampleStdDev
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] {P : Measure Ω}
    {X : ι → Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    IndepFun (fun ω ↦ sampleMean (fun i ↦ X i ω))
      (fun ω ↦ unbiasedSampleStdDev (fun i ↦ X i ω)) P := by
  have hind0 := indepFun_sampleMean_unbiasedSampleVariance hσ hind hX
  have heq : (fun ω ↦ unbiasedSampleStdDev (fun i ↦ X i ω)) =
      Real.sqrt ∘ (fun ω ↦ unbiasedSampleVariance (fun i ↦ X i ω)) := by
    funext ω
    exact unbiasedSampleStdDev_def _
  rw [heq]
  exact hind0.comp measurable_id Real.continuous_sqrt.measurable

end SingleSampleNormal

section GroupSplitting

/-- Splitting a combined independent family `Sum.elim X₁ X₂` over countable index types `ι₁, ι₂`
yields internal independence of `X₁`, internal independence of `X₂`, and mutual independence of
the two sample vectors `(X₁ · ω)` and `(X₂ · ω)`. -/
theorem indepFun_sum_elim_to_groups
    {Ω ι₁ ι₂ E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [Countable ι₁] [Countable ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → E} {X₂ : ι₂ → Ω → E}
    (hind : iIndepFun (Sum.elim X₁ X₂) P)
    (hX₁ : ∀ i, AEMeasurable (X₁ i) P) (hX₂ : ∀ j, AEMeasurable (X₂ j) P) :
    iIndepFun X₁ P ∧ iIndepFun X₂ P ∧
      IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P := by
  have hind₁ : iIndepFun X₁ P := iIndepFun.precomp (g := Sum.inl) Sum.inl_injective hind
  have hind₂ : iIndepFun X₂ P := iIndepFun.precomp (g := Sum.inr) Sum.inr_injective hind
  let Y₁ : ι₁ → Ω → E := fun i ↦ (hX₁ i).mk (X₁ i)
  let Y₂ : ι₂ → Ω → E := fun j ↦ (hX₂ j).mk (X₂ j)
  have hY₁_meas : ∀ i, Measurable (Y₁ i) := fun i ↦ (hX₁ i).measurable_mk
  have hY₂_meas : ∀ j, Measurable (Y₂ j) := fun j ↦ (hX₂ j).measurable_mk
  have hsum_ae : ∀ k : ι₁ ⊕ ι₂, Sum.elim X₁ X₂ k =ᵐ[P] Sum.elim Y₁ Y₂ k := by
    rintro (i | j)
    · exact (hX₁ i).ae_eq_mk
    · exact (hX₂ j).ae_eq_mk
  have hindY : iIndepFun (Sum.elim Y₁ Y₂) P := hind.congr hsum_ae
  have hindY₁₂ : IndepFun (fun ω i ↦ Y₁ i ω) (fun ω j ↦ Y₂ j ω) P :=
    hindY.indepFun_fun_sumElim hY₁_meas hY₂_meas
  have hvec₁ : (fun ω i ↦ Y₁ i ω) =ᵐ[P] (fun ω i ↦ X₁ i ω) := by
    have hall : ∀ᵐ ω ∂P, ∀ i, Y₁ i ω = X₁ i ω :=
      ae_all_iff.mpr fun i ↦ (hX₁ i).ae_eq_mk.symm
    exact hall.mono fun ω hω ↦ funext hω
  have hvec₂ : (fun ω j ↦ Y₂ j ω) =ᵐ[P] (fun ω j ↦ X₂ j ω) := by
    have hall : ∀ᵐ ω ∂P, ∀ j, Y₂ j ω = X₂ j ω :=
      ae_all_iff.mpr fun j ↦ (hX₂ j).ae_eq_mk.symm
    exact hall.mono fun ω hω ↦ funext hω
  exact ⟨hind₁, hind₂, hindY₁₂.congr hvec₁ hvec₂⟩

end GroupSplitting

section TwoSampleNormal

private lemma map_prodProdProdComm_prod
    {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ]
    (μ₁ : Measure α) (ν₁ : Measure β) (μ₂ : Measure γ) (ν₂ : Measure δ)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₂] :
    ((μ₁.prod ν₁).prod (μ₂.prod ν₂)).map (Equiv.prodProdProdComm α β γ δ) =
      (μ₁.prod μ₂).prod (ν₁.prod ν₂) := by
  have hmeas : Measurable (Equiv.prodProdProdComm α β γ δ) := by
    change Measurable (fun p : (α × β) × (γ × δ) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
    fun_prop
  apply Measure.ext_prod
  intro s t hs ht
  have hpre (p : α × β) :
      Prod.mk p ⁻¹' (Equiv.prodProdProdComm α β γ δ ⁻¹' (s ×ˢ t)) =
        (Prod.mk p.1 ⁻¹' s) ×ˢ (Prod.mk p.2 ⁻¹' t) := by
    ext q
    simp [Equiv.prodProdProdComm]
  rw [Measure.prod_prod, Measure.prod_apply hs, Measure.prod_apply ht,
    Measure.map_apply hmeas (hs.prod ht), Measure.prod_apply (hmeas (hs.prod ht))]
  simp_rw [hpre, Measure.prod_prod]
  exact lintegral_prod_mul (measurable_measure_prodMk_left hs).aemeasurable
    (measurable_measure_prodMk_left ht).aemeasurable

private lemma indepFun_prodMk_prodMk_of_indepFun
    {Ω α β γ δ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {P : Measure Ω} [IsProbabilityMeasure P]
    {U₁ : Ω → α} {V₁ : Ω → β} {U₂ : Ω → γ} {V₂ : Ω → δ}
    (hU₁ : AEMeasurable U₁ P) (hV₁ : AEMeasurable V₁ P)
    (hU₂ : AEMeasurable U₂ P) (hV₂ : AEMeasurable V₂ P)
    (hUV₁ : IndepFun U₁ V₁ P) (hUV₂ : IndepFun U₂ V₂ P)
    (hpair : IndepFun (fun ω ↦ (U₁ ω, V₁ ω)) (fun ω ↦ (U₂ ω, V₂ ω)) P) :
    IndepFun (fun ω ↦ (U₁ ω, U₂ ω)) (fun ω ↦ (V₁ ω, V₂ ω)) P := by
  have hU₁₂ : IndepFun U₁ U₂ P := hpair.comp measurable_fst measurable_fst
  have hV₁₂ : IndepFun V₁ V₂ P := hpair.comp measurable_snd measurable_snd
  have hmap₁ := hUV₁.map_prod_eq_prod_map_map hU₁ hV₁
  have hmap₂ := hUV₂.map_prod_eq_prod_map_map hU₂ hV₂
  have hmapU := hU₁₂.map_prod_eq_prod_map_map hU₁ hU₂
  have hmapV := hV₁₂.map_prod_eq_prod_map_map hV₁ hV₂
  have hmap_pair := hpair.map_prod_eq_prod_map_map (hU₁.prodMk hV₁) (hU₂.prodMk hV₂)
  have hcomm_meas : Measurable (Equiv.prodProdProdComm α β γ δ) := by
    change Measurable (fun p : (α × β) × (γ × δ) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
    fun_prop
  have hfour :
      P.map (fun ω ↦ ((U₁ ω, U₂ ω), (V₁ ω, V₂ ω))) =
        (P.map (fun ω ↦ (U₁ ω, U₂ ω))).prod (P.map (fun ω ↦ (V₁ ω, V₂ ω))) := by
    have hcomp : (fun ω ↦ ((U₁ ω, U₂ ω), (V₁ ω, V₂ ω))) =
        (Equiv.prodProdProdComm α β γ δ) ∘ (fun ω ↦ ((U₁ ω, V₁ ω), (U₂ ω, V₂ ω))) := by
      funext ω
      rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hcomm_meas.aemeasurable
      ((hU₁.prodMk hV₁).prodMk (hU₂.prodMk hV₂)), hmap_pair, hmap₁, hmap₂,
      map_prodProdProdComm_prod, ← hmapU, ← hmapV]
  exact (indepFun_iff_map_prod_eq_prod_map_map (hU₁.prodMk hU₂) (hV₁.prodMk hV₂)).mpr hfour

/-- For two independent normal samples `X₁` and `X₂`, the pair of sample means
`(sampleMean X₁, sampleMean X₂)` is independent of the pair of unbiased sample variances
`(unbiasedSampleVariance X₁, unbiasedSampleVariance X₂)`. -/
theorem indepFun_twoSample_means_variances
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂]
    [Nonempty ι₁] [Nonempty ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P) :
    IndepFun
      (fun ω ↦ (sampleMean (fun i ↦ X₁ i ω), sampleMean (fun j ↦ X₂ j ω)))
      (fun ω ↦
        (unbiasedSampleVariance (fun i ↦ X₁ i ω), unbiasedSampleVariance (fun j ↦ X₂ j ω))) P := by
  let _ : IsProbabilityMeasure P := hind₁.isProbabilityMeasure
  have h1 := indepFun_sampleMean_unbiasedSampleVariance hσ₁ hind₁ hX₁
  have h2 := indepFun_sampleMean_unbiasedSampleVariance hσ₂ hind₂ hX₂
  have hm1 : Measurable (fun x : ι₁ → ℝ ↦ (sampleMean x, unbiasedSampleVariance x)) :=
    measurable_sampleMean_fun.prodMk measurable_unbiasedSampleVariance
  have hm2 : Measurable (fun x : ι₂ → ℝ ↦ (sampleMean x, unbiasedSampleVariance x)) :=
    measurable_sampleMean_fun.prodMk measurable_unbiasedSampleVariance
  have h12 : IndepFun
      (fun ω ↦ (sampleMean (fun i ↦ X₁ i ω), unbiasedSampleVariance (fun i ↦ X₁ i ω)))
      (fun ω ↦ (sampleMean (fun j ↦ X₂ j ω), unbiasedSampleVariance (fun j ↦ X₂ j ω))) P :=
    hind₁₂.comp hm1 hm2
  exact indepFun_prodMk_prodMk_of_indepFun
    (aemeasurable_sampleMean_comp fun i ↦ (hX₁ i).aemeasurable)
    (aemeasurable_unbiasedSampleVariance_comp fun i ↦ (hX₁ i).aemeasurable)
    (aemeasurable_sampleMean_comp fun j ↦ (hX₂ j).aemeasurable)
    (aemeasurable_unbiasedSampleVariance_comp fun j ↦ (hX₂ j).aemeasurable)
    h1 h2 h12

/-- For two independent normal samples `X₁` and `X₂`, the pair of sample means
`(sampleMean X₁, sampleMean X₂)` is independent of the pair of unbiased sample standard deviations
`(unbiasedSampleStdDev X₁, unbiasedSampleStdDev X₂)`. -/
theorem indepFun_twoSample_means_stdDevs
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂]
    [Nonempty ι₁] [Nonempty ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P) :
    IndepFun
      (fun ω ↦ (sampleMean (fun i ↦ X₁ i ω), sampleMean (fun j ↦ X₂ j ω)))
      (fun ω ↦
        (unbiasedSampleStdDev (fun i ↦ X₁ i ω), unbiasedSampleStdDev (fun j ↦ X₂ j ω))) P := by
  have hind_var := indepFun_twoSample_means_variances hσ₁ hσ₂ hind₁ hind₂ hind₁₂ hX₁ hX₂
  have hsqrt : Measurable (fun p : ℝ × ℝ ↦ (√p.1, √p.2)) :=
    (Real.continuous_sqrt.measurable.comp measurable_fst).prodMk
      (Real.continuous_sqrt.measurable.comp measurable_snd)
  have heq : (fun ω ↦
      (unbiasedSampleStdDev (fun i ↦ X₁ i ω), unbiasedSampleStdDev (fun j ↦ X₂ j ω))) =
      (fun p : ℝ × ℝ ↦ (√p.1, √p.2)) ∘ (fun ω ↦
        (unbiasedSampleVariance (fun i ↦ X₁ i ω), unbiasedSampleVariance (fun j ↦ X₂ j ω))) := by
    funext ω
    simp only [Function.comp_apply, unbiasedSampleStdDev_def]
  rw [heq]
  exact hind_var.comp measurable_id hsqrt

/-- For two independent normal samples `X₁` and `X₂`, the pair of sample means
`(sampleMean X₁, sampleMean X₂)` is independent of the standard-deviation ratio
`unbiasedSampleStdDev X₁ / unbiasedSampleStdDev X₂`. -/
theorem indepFun_twoSample_means_stdDevRatio
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂]
    [Nonempty ι₁] [Nonempty ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P) :
    IndepFun
      (fun ω ↦ (sampleMean (fun i ↦ X₁ i ω), sampleMean (fun j ↦ X₂ j ω)))
      (fun ω ↦ unbiasedSampleStdDev (fun i ↦ X₁ i ω) / unbiasedSampleStdDev (fun j ↦ X₂ j ω))
      P :=
  (indepFun_twoSample_means_stdDevs hσ₁ hσ₂ hind₁ hind₂ hind₁₂ hX₁ hX₂).comp measurable_id
    (measurable_fst.div measurable_snd)

/-- For two independent normal samples `X₁` and `X₂`, the difference of sample means
`sampleMean X₁ - sampleMean X₂` is independent of the standard-deviation ratio
`unbiasedSampleStdDev X₁ / unbiasedSampleStdDev X₂`. -/
theorem indepFun_twoSample_diffMeans_stdDevRatio
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂]
    [Nonempty ι₁] [Nonempty ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P) :
    IndepFun
      (fun ω ↦ sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω))
      (fun ω ↦ unbiasedSampleStdDev (fun i ↦ X₁ i ω) / unbiasedSampleStdDev (fun j ↦ X₂ j ω))
      P :=
  (indepFun_twoSample_means_stdDevRatio hσ₁ hσ₂ hind₁ hind₂ hind₁₂ hX₁ hX₂).comp
    (measurable_fst.sub measurable_snd) measurable_id

/-- **Two-sample normal variance ratio F law**: for independent normal samples `X₁ : ι₁ → Ω → ℝ`
(`X₁ i ~ N(μ₁, σ₁ ^ 2)`) and `X₂ : ι₂ → Ω → ℝ` (`X₂ j ~ N(μ₂, σ₂ ^ 2)`) with
`1 < Fintype.card ι₁`, `1 < Fintype.card ι₂`, `0 < σ₁`, and `0 < σ₂`, the normalized variance ratio
`(unbiasedSampleVariance X₁ / σ₁ ^ 2) / (unbiasedSampleVariance X₂ / σ₂ ^ 2)` has Fisher's F law
`fisherSnedecorMeasure ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1)`. -/
theorem hasLaw_twoSample_varianceRatio_fisherSnedecor
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hcard₁ : 1 < Fintype.card ι₁) (hcard₂ : 1 < Fintype.card ι₂)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P) :
    HasLaw
      (fun ω ↦
        (unbiasedSampleVariance (fun i ↦ X₁ i ω) / σ₁ ^ 2) /
          (unbiasedSampleVariance (fun j ↦ X₂ j ω) / σ₂ ^ 2))
      (fisherSnedecorMeasure ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1)) P := by
  let _ : Nonempty ι₁ := Fintype.card_pos_iff.mp (by omega)
  let _ : Nonempty ι₂ := Fintype.card_pos_iff.mp (by omega)
  have hm : (0 : ℝ) < (Fintype.card ι₁ : ℝ) - 1 := by
    have h1 : (1 : ℝ) < Fintype.card ι₁ := by exact_mod_cast hcard₁
    linarith
  have hn : (0 : ℝ) < (Fintype.card ι₂ : ℝ) - 1 := by
    have h2 : (1 : ℝ) < Fintype.card ι₂ := by exact_mod_cast hcard₂
    linarith
  have hchi₁ := hasLaw_sampleSumSqDev_div_sq_of_iIndepFun hσ₁ hind₁ hX₁
  have hchi₂ := hasLaw_sampleSumSqDev_div_sq_of_iIndepFun hσ₂ hind₂ hX₂
  have hind_chi : IndepFun
      (fun ω ↦ sampleSumSqDev (fun i ↦ X₁ i ω) / σ₁ ^ 2)
      (fun ω ↦ sampleSumSqDev (fun j ↦ X₂ j ω) / σ₂ ^ 2) P :=
    hind₁₂.comp (measurable_sampleSumSqDev.div_const _) (measurable_sampleSumSqDev.div_const _)
  have hF := hasLaw_fisherSnedecor_of_chiSquared hm hn hind_chi hchi₁ hchi₂
  refine hF.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [unbiasedSampleVariance_eq_sampleSumSqDev_div, unbiasedSampleVariance_eq_sampleSumSqDev_div,
    div_right_comm (sampleSumSqDev (fun i ↦ X₁ i ω)),
    div_right_comm (sampleSumSqDev (fun j ↦ X₂ j ω))]

/-- **Squared standard-deviation ratio scaled F law**: under the same two-sample normal assumptions,
`(unbiasedSampleStdDev X₁ / unbiasedSampleStdDev X₂) ^ 2` has law
`(fisherSnedecorMeasure ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1)).map
(fun f ↦ (σ₁ ^ 2 / σ₂ ^ 2) * f)`. -/
theorem hasLaw_twoSample_stdDevRatio_sq
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hcard₁ : 1 < Fintype.card ι₁) (hcard₂ : 1 < Fintype.card ι₂)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P) :
    HasLaw
      (fun ω ↦
        (unbiasedSampleStdDev (fun i ↦ X₁ i ω) / unbiasedSampleStdDev (fun j ↦ X₂ j ω)) ^ 2)
      ((fisherSnedecorMeasure ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1)).map
        (fun f ↦ (σ₁ ^ 2 / σ₂ ^ 2) * f)) P := by
  have hF := hasLaw_twoSample_varianceRatio_fisherSnedecor hcard₁ hcard₂ hσ₁ hσ₂
    hind₁ hind₂ hind₁₂ hX₁ hX₂
  have hscaled := (hasLaw_map (measurable_const_mul (σ₁ ^ 2 / σ₂ ^ 2)).aemeasurable).fun_comp hF
  refine hscaled.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [div_pow, unbiasedSampleStdDev_sq, unbiasedSampleStdDev_sq]
  by_cases hv₂ : unbiasedSampleVariance (fun j ↦ X₂ j ω) = 0
  · simp [hv₂]
  · field_simp [hσ₁.ne', hσ₂.ne', hv₂]

end TwoSampleNormal

section FinSpecializations

/-- `Fin n` specialization of
`Papers.arxiv_2512_08823.hasLaw_unbiasedSampleVariance_div_sq`. -/
theorem hasLaw_unbiasedSampleVariance_div_sq_fin
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 1 < n)
    {X : Fin n → Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ unbiasedSampleVariance (fun i ↦ X i ω) / σ ^ 2)
      ((chiSquaredMeasure ((n : ℝ) - 1)).map (fun y ↦ y / ((n : ℝ) - 1))) P := by
  simpa [Fintype.card_fin] using
    hasLaw_unbiasedSampleVariance_div_sq (ι := Fin n) (by simpa [Fintype.card_fin] using hn)
      hσ hind hX

/-- `Fin n` specialization of `Papers.arxiv_2512_08823.ae_pos_unbiasedSampleVariance`. -/
theorem ae_pos_unbiasedSampleVariance_fin
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 1 < n)
    {X : Fin n → Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∀ᵐ ω ∂P, 0 < unbiasedSampleVariance (fun i ↦ X i ω) :=
  ae_pos_unbiasedSampleVariance (ι := Fin n) (by simpa [Fintype.card_fin] using hn) hσ hind hX

/-- `Fin n` specialization of `Papers.arxiv_2512_08823.ae_pos_unbiasedSampleStdDev`. -/
theorem ae_pos_unbiasedSampleStdDev_fin
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 1 < n)
    {X : Fin n → Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∀ᵐ ω ∂P, 0 < unbiasedSampleStdDev (fun i ↦ X i ω) :=
  ae_pos_unbiasedSampleStdDev (ι := Fin n) (by simpa [Fintype.card_fin] using hn) hσ hind hX

/-- `Fin n₁`, `Fin n₂` specialization of
`Papers.arxiv_2512_08823.indepFun_twoSample_means_stdDevs`. -/
theorem indepFun_twoSample_means_stdDevs_fin
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    {X₁ : Fin n₁ → Ω → ℝ} {X₂ : Fin n₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P) :
    IndepFun
      (fun ω ↦ (sampleMean (fun i ↦ X₁ i ω), sampleMean (fun j ↦ X₂ j ω)))
      (fun ω ↦
        (unbiasedSampleStdDev (fun i ↦ X₁ i ω), unbiasedSampleStdDev (fun j ↦ X₂ j ω))) P := by
  let _ : Nonempty (Fin n₁) := ⟨⟨0, hn₁⟩⟩
  let _ : Nonempty (Fin n₂) := ⟨⟨0, hn₂⟩⟩
  exact indepFun_twoSample_means_stdDevs hσ₁ hσ₂ hind₁ hind₂ hind₁₂ hX₁ hX₂

/-- `Fin n₁`, `Fin n₂` specialization of
`Papers.arxiv_2512_08823.indepFun_twoSample_means_stdDevRatio`. -/
theorem indepFun_twoSample_means_stdDevRatio_fin
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    {X₁ : Fin n₁ → Ω → ℝ} {X₂ : Fin n₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P) :
    IndepFun
      (fun ω ↦ (sampleMean (fun i ↦ X₁ i ω), sampleMean (fun j ↦ X₂ j ω)))
      (fun ω ↦ unbiasedSampleStdDev (fun i ↦ X₁ i ω) / unbiasedSampleStdDev (fun j ↦ X₂ j ω))
      P := by
  let _ : Nonempty (Fin n₁) := ⟨⟨0, hn₁⟩⟩
  let _ : Nonempty (Fin n₂) := ⟨⟨0, hn₂⟩⟩
  exact indepFun_twoSample_means_stdDevRatio hσ₁ hσ₂ hind₁ hind₂ hind₁₂ hX₁ hX₂

/-- `Fin n₁`, `Fin n₂` specialization of
`Papers.arxiv_2512_08823.indepFun_twoSample_diffMeans_stdDevRatio`. -/
theorem indepFun_twoSample_diffMeans_stdDevRatio_fin
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    {X₁ : Fin n₁ → Ω → ℝ} {X₂ : Fin n₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P) :
    IndepFun
      (fun ω ↦ sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω))
      (fun ω ↦ unbiasedSampleStdDev (fun i ↦ X₁ i ω) / unbiasedSampleStdDev (fun j ↦ X₂ j ω))
      P := by
  let _ : Nonempty (Fin n₁) := ⟨⟨0, hn₁⟩⟩
  let _ : Nonempty (Fin n₂) := ⟨⟨0, hn₂⟩⟩
  exact indepFun_twoSample_diffMeans_stdDevRatio hσ₁ hσ₂ hind₁ hind₂ hind₁₂ hX₁ hX₂

/-- `Fin n₁`, `Fin n₂` specialization of
`Papers.arxiv_2512_08823.hasLaw_twoSample_varianceRatio_fisherSnedecor`. -/
theorem hasLaw_twoSample_varianceRatio_fisherSnedecor_fin
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n₁ n₂ : ℕ} (hn₁ : 1 < n₁) (hn₂ : 1 < n₂)
    {X₁ : Fin n₁ → Ω → ℝ} {X₂ : Fin n₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P) :
    HasLaw
      (fun ω ↦
        (unbiasedSampleVariance (fun i ↦ X₁ i ω) / σ₁ ^ 2) /
          (unbiasedSampleVariance (fun j ↦ X₂ j ω) / σ₂ ^ 2))
      (fisherSnedecorMeasure ((n₁ : ℝ) - 1) ((n₂ : ℝ) - 1)) P := by
  simpa [Fintype.card_fin] using
    hasLaw_twoSample_varianceRatio_fisherSnedecor
      (by simpa [Fintype.card_fin] using hn₁)
      (by simpa [Fintype.card_fin] using hn₂)
      hσ₁ hσ₂ hind₁ hind₂ hind₁₂ hX₁ hX₂

/-- `Fin n₁`, `Fin n₂` specialization of
`Papers.arxiv_2512_08823.hasLaw_twoSample_stdDevRatio_sq`. -/
theorem hasLaw_twoSample_stdDevRatio_sq_fin
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n₁ n₂ : ℕ} (hn₁ : 1 < n₁) (hn₂ : 1 < n₂)
    {X₁ : Fin n₁ → Ω → ℝ} {X₂ : Fin n₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P) :
    HasLaw
      (fun ω ↦
        (unbiasedSampleStdDev (fun i ↦ X₁ i ω) / unbiasedSampleStdDev (fun j ↦ X₂ j ω)) ^ 2)
      ((fisherSnedecorMeasure ((n₁ : ℝ) - 1) ((n₂ : ℝ) - 1)).map
        (fun f ↦ (σ₁ ^ 2 / σ₂ ^ 2) * f)) P := by
  simpa [Fintype.card_fin] using
    hasLaw_twoSample_stdDevRatio_sq
      (by simpa [Fintype.card_fin] using hn₁)
      (by simpa [Fintype.card_fin] using hn₂)
      hσ₁ hσ₂ hind₁ hind₂ hind₁₂ hX₁ hX₂

end FinSpecializations

section CanonicalProductMeasure

/-- Canonical two-sample independent Gaussian product measure on `(Fin n₁ → ℝ) × (Fin n₂ → ℝ)`
with sample sizes `n₁, n₂`, means `μ₁, μ₂`, and standard deviations `σ₁, σ₂`. -/
def twoSampleNormalProdMeasure (n₁ n₂ : ℕ) (μ₁ σ₁ μ₂ σ₂ : ℝ) :
    Measure ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
  (Measure.pi fun _ : Fin n₁ ↦ gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩).prod
    (Measure.pi fun _ : Fin n₂ ↦ gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩)

/-- Unfolding lemma for `Papers.arxiv_2512_08823.twoSampleNormalProdMeasure`. -/
lemma twoSampleNormalProdMeasure_def (n₁ n₂ : ℕ) (μ₁ σ₁ μ₂ σ₂ : ℝ) :
    twoSampleNormalProdMeasure n₁ n₂ μ₁ σ₁ μ₂ σ₂ =
      (Measure.pi fun _ : Fin n₁ ↦ gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩).prod
        (Measure.pi fun _ : Fin n₂ ↦ gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) := by
  rfl

/-- `twoSampleNormalProdMeasure` is unconditionally a probability measure. -/
scoped instance instIsProbabilityMeasureTwoSampleNormalProdMeasure (n₁ n₂ : ℕ) (μ₁ σ₁ μ₂ σ₂ : ℝ) :
    IsProbabilityMeasure (twoSampleNormalProdMeasure n₁ n₂ μ₁ σ₁ μ₂ σ₂) := by
  let _ := instIsProbabilityMeasureGaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩
  let _ := instIsProbabilityMeasureGaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
  rw [twoSampleNormalProdMeasure_def]
  infer_instance

/-- Law of the first sample projection `Prod.fst` under `twoSampleNormalProdMeasure`. -/
theorem hasLaw_fst_twoSampleNormalProdMeasure (n₁ n₂ : ℕ) (μ₁ σ₁ μ₂ σ₂ : ℝ) :
    HasLaw (Prod.fst : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) → Fin n₁ → ℝ)
      (Measure.pi fun _ : Fin n₁ ↦ gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩)
      (twoSampleNormalProdMeasure n₁ n₂ μ₁ σ₁ μ₂ σ₂) := by
  let _ := instIsProbabilityMeasureGaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩
  let _ := instIsProbabilityMeasureGaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
  rw [twoSampleNormalProdMeasure_def]
  exact MeasureTheory.measurePreserving_fst.hasLaw

/-- Law of the second sample projection `Prod.snd` under `twoSampleNormalProdMeasure`. -/
theorem hasLaw_snd_twoSampleNormalProdMeasure (n₁ n₂ : ℕ) (μ₁ σ₁ μ₂ σ₂ : ℝ) :
    HasLaw (Prod.snd : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) → Fin n₂ → ℝ)
      (Measure.pi fun _ : Fin n₂ ↦ gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩)
      (twoSampleNormalProdMeasure n₁ n₂ μ₁ σ₁ μ₂ σ₂) := by
  let _ := instIsProbabilityMeasureGaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩
  let _ := instIsProbabilityMeasureGaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
  rw [twoSampleNormalProdMeasure_def]
  exact MeasureTheory.measurePreserving_snd.hasLaw

/-- Marginal law `N(μ₁, σ₁ ^ 2)` of each coordinate `ω.1 i` under `twoSampleNormalProdMeasure`. -/
theorem hasLaw_coord_fst_twoSampleNormalProdMeasure (n₁ n₂ : ℕ) (μ₁ σ₁ μ₂ σ₂ : ℝ) (i : Fin n₁) :
    HasLaw (fun ω : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦ ω.1 i)
      (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩)
      (twoSampleNormalProdMeasure n₁ n₂ μ₁ σ₁ μ₂ σ₂) := by
  let _ := instIsProbabilityMeasureGaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩
  exact (MeasureTheory.measurePreserving_eval _ i).hasLaw.fun_comp
    (hasLaw_fst_twoSampleNormalProdMeasure n₁ n₂ μ₁ σ₁ μ₂ σ₂)

/-- Marginal law `N(μ₂, σ₂ ^ 2)` of each coordinate `ω.2 j` under `twoSampleNormalProdMeasure`. -/
theorem hasLaw_coord_snd_twoSampleNormalProdMeasure (n₁ n₂ : ℕ) (μ₁ σ₁ μ₂ σ₂ : ℝ) (j : Fin n₂) :
    HasLaw (fun ω : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦ ω.2 j)
      (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩)
      (twoSampleNormalProdMeasure n₁ n₂ μ₁ σ₁ μ₂ σ₂) := by
  let _ := instIsProbabilityMeasureGaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
  exact (MeasureTheory.measurePreserving_eval _ j).hasLaw.fun_comp
    (hasLaw_snd_twoSampleNormalProdMeasure n₁ n₂ μ₁ σ₁ μ₂ σ₂)

/-- Mutual independence of the first-sample coordinates `ω ↦ ω.1 i` under
`twoSampleNormalProdMeasure`. -/
theorem iIndepFun_fst_twoSampleNormalProdMeasure (n₁ n₂ : ℕ) (μ₁ σ₁ μ₂ σ₂ : ℝ) :
    iIndepFun (fun (i : Fin n₁) (ω : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) ↦ ω.1 i)
      (twoSampleNormalProdMeasure n₁ n₂ μ₁ σ₁ μ₂ σ₂) :=
  (iIndepFun_iff_hasLaw_pi_pi
    (hasLaw_coord_fst_twoSampleNormalProdMeasure n₁ n₂ μ₁ σ₁ μ₂ σ₂)).mpr
      (hasLaw_fst_twoSampleNormalProdMeasure n₁ n₂ μ₁ σ₁ μ₂ σ₂)

/-- Mutual independence of the second-sample coordinates `ω ↦ ω.2 j` under
`twoSampleNormalProdMeasure`. -/
theorem iIndepFun_snd_twoSampleNormalProdMeasure (n₁ n₂ : ℕ) (μ₁ σ₁ μ₂ σ₂ : ℝ) :
    iIndepFun (fun (j : Fin n₂) (ω : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) ↦ ω.2 j)
      (twoSampleNormalProdMeasure n₁ n₂ μ₁ σ₁ μ₂ σ₂) :=
  (iIndepFun_iff_hasLaw_pi_pi
    (hasLaw_coord_snd_twoSampleNormalProdMeasure n₁ n₂ μ₁ σ₁ μ₂ σ₂)).mpr
      (hasLaw_snd_twoSampleNormalProdMeasure n₁ n₂ μ₁ σ₁ μ₂ σ₂)

/-- Independence of the two sample blocks `Prod.fst` and `Prod.snd` under
`twoSampleNormalProdMeasure`. -/
theorem indepFun_fst_snd_twoSampleNormalProdMeasure (n₁ n₂ : ℕ) (μ₁ σ₁ μ₂ σ₂ : ℝ) :
    IndepFun (Prod.fst : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) → Fin n₁ → ℝ) Prod.snd
      (twoSampleNormalProdMeasure n₁ n₂ μ₁ σ₁ μ₂ σ₂) := by
  let _ := instIsProbabilityMeasureGaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩
  let _ := instIsProbabilityMeasureGaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
  rw [twoSampleNormalProdMeasure_def]
  exact indepFun_prod measurable_id measurable_id

/-- Concrete instantiation of two-sample independence and `(s₁ / s₂) ^ 2` law on the canonical
product space for `n₁ = 2`, `n₂ = 3`, `μ₁ = 0`, `σ₁ = 1`, `μ₂ = 1`, `σ₂ = 2`. -/
theorem hasLaw_twoSample_stdDevRatio_sq_two_three_witness :
    IndepFun
        (fun ω : (Fin 2 → ℝ) × (Fin 3 → ℝ) ↦ (sampleMean ω.1, sampleMean ω.2))
        (fun ω : (Fin 2 → ℝ) × (Fin 3 → ℝ) ↦
          unbiasedSampleStdDev ω.1 / unbiasedSampleStdDev ω.2)
        (twoSampleNormalProdMeasure 2 3 0 1 1 2) ∧
      HasLaw
        (fun ω : (Fin 2 → ℝ) × (Fin 3 → ℝ) ↦
          (unbiasedSampleStdDev ω.1 / unbiasedSampleStdDev ω.2) ^ 2)
        ((fisherSnedecorMeasure 1 2).map (fun f ↦ (1 / 4 : ℝ) * f))
        (twoSampleNormalProdMeasure 2 3 0 1 1 2) := by
  have hind := indepFun_twoSample_means_stdDevRatio_fin (n₁ := 2) (n₂ := 3)
    (by decide : 0 < 2) (by decide : 0 < 3) one_pos (by norm_num : (0 : ℝ) < 2)
    (iIndepFun_fst_twoSampleNormalProdMeasure 2 3 0 1 1 2)
    (iIndepFun_snd_twoSampleNormalProdMeasure 2 3 0 1 1 2)
    (indepFun_fst_snd_twoSampleNormalProdMeasure 2 3 0 1 1 2)
    (hasLaw_coord_fst_twoSampleNormalProdMeasure 2 3 0 1 1 2)
    (hasLaw_coord_snd_twoSampleNormalProdMeasure 2 3 0 1 1 2)
  have hlaw := hasLaw_twoSample_stdDevRatio_sq_fin (n₁ := 2) (n₂ := 3)
    (by decide : 1 < 2) (by decide : 1 < 3) one_pos (by norm_num : (0 : ℝ) < 2)
    (iIndepFun_fst_twoSampleNormalProdMeasure 2 3 0 1 1 2)
    (iIndepFun_snd_twoSampleNormalProdMeasure 2 3 0 1 1 2)
    (indepFun_fst_snd_twoSampleNormalProdMeasure 2 3 0 1 1 2)
    (hasLaw_coord_fst_twoSampleNormalProdMeasure 2 3 0 1 1 2)
    (hasLaw_coord_snd_twoSampleNormalProdMeasure 2 3 0 1 1 2)
  have hdeg₁ : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  have hdeg₂ : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
  have hscale : ((1 : ℝ) ^ 2 / (2 : ℝ) ^ 2) = 1 / 4 := by norm_num
  rw [hdeg₁, hdeg₂, hscale] at hlaw
  exact ⟨hind, hlaw⟩

end CanonicalProductMeasure

end Papers.arxiv_2512_08823
