module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared N. Lakhani, "Models with Accelerated
   Failure Conditionals", arXiv:2511.15769 (v1), https://arxiv.org/abs/2511.15769v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Kernel.BivariateDensity
public import PaperLib.Statistics.Dependence.Copula.Sklar
public import PaperLib.Statistics.Dependence.Quadrant.Hoeffding
public import PaperLib.Statistics.Survival.Defs
public import Papers.arxiv_2511_15769.Defs
public import TauCeti.Probability.Distributions.MultivariateT.PDF
public import TauCeti.Probability.Distributions.StudentT.Quantile
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Papers.arxiv_2511_15769.JointMeasure
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.MultivariateT.Marginal

/-!
# Survival Hoeffding Covariance, Quadrant Dependence, Student-$t$ Copula, and Simulation

This module proves the positive-quadrant survival Hoeffding covariance integral, quadrant
dependence and covariance sign/independence properties (Theorem 1,
`main.tex:161-183`), the bivariate Student-$t$ copula construction, copula density
$c = \partial_u \partial_v C$, Sklar joint-density and quantile-simulation laws (Section 8.1.1,
Steps 1–3, `main.tex:616-660`), copula quantile-simulation moment and correlation identities, and
independence-proposal Metropolis–Hastings acceptance / log-acceptance identities
(`main.tex:702-721`) for models with accelerated failure conditionals (`arXiv:2511.15769v1`).

## Main declarations

* `Papers.arxiv_2511_15769.covariance_eq_iteratedIntegral_afc`
* `Papers.arxiv_2511_15769.covariance_eq_iteratedIntegral_afc_of_nqd`
* `Papers.arxiv_2511_15769.isNegQuadrantDepFun_of_afc_monotone`
* `Papers.arxiv_2511_15769.isPosQuadrantDepFun_of_afc_antitone`
* `Papers.arxiv_2511_15769.covariance_nonpos_of_afc_monotone`
* `Papers.arxiv_2511_15769.covariance_nonneg_of_afc_antitone`
* `Papers.arxiv_2511_15769.covariance_sign_of_afc_deriv`
* `Papers.arxiv_2511_15769.indepFun_and_covariance_eq_zero_of_afc_const`
* `Papers.arxiv_2511_15769.corrMat2`, `Papers.arxiv_2511_15769.corrMat2_posDef`,
  `Papers.arxiv_2511_15769.corrMat2_det`, `Papers.arxiv_2511_15769.corrMat2_inv_quad`
* `Papers.arxiv_2511_15769.bivariateTMeasure`, `Papers.arxiv_2511_15769.bivariateTPDFReal`,
  `Papers.arxiv_2511_15769.hasBivariatePDF_bivariateTMeasure`
* `Papers.arxiv_2511_15769.studentTCopula`,
  `Papers.arxiv_2511_15769.studentTCopula_eq_jointCdf_quantile`,
  `Papers.arxiv_2511_15769.studentTCopulaMeasure`,
  `Papers.arxiv_2511_15769.sklarCopula_studentTCopulaMeasure`
* `Papers.arxiv_2511_15769.studentTCopulaDensity`,
  `Papers.arxiv_2511_15769.hasBivariatePDF_studentTCopulaMeasure`,
  `Papers.arxiv_2511_15769.hasDerivAt_studentTCopula_mixed`,
  `Papers.arxiv_2511_15769.hasBivariatePDF_sklar_quantile`,
  `Papers.arxiv_2511_15769.hasBivariatePDF_studentTCopula_quantile`
* `Papers.arxiv_2511_15769.pearsonCorr_eq_copulaDensity_integral`,
  `Papers.arxiv_2511_15769.pearsonCorr_studentTCopula_quantile`
* `Papers.arxiv_2511_15769.hasLaw_quantile_simulation`,
  `Papers.arxiv_2511_15769.sklarCopula_quantile_simulation`,
  `Papers.arxiv_2511_15769.sklarCopula_studentTCopula_quantile_simulation`
* `Papers.arxiv_2511_15769.mhAcceptRatio_eq_div_div`
* `Papers.arxiv_2511_15769.log_mhAcceptRatio`

## Source correspondence

Source file: `main.tex` (`arXiv:2511.15769v1`):
* Theorem 1 and survival Hoeffding proof (`main.tex:161-183`):
  `covariance_eq_iteratedIntegral_afc`, `covariance_eq_iteratedIntegral_afc_of_nqd`,
  `isNegQuadrantDepFun_of_afc_monotone`, `isPosQuadrantDepFun_of_afc_antitone`,
  `covariance_nonpos_of_afc_monotone`, `covariance_nonneg_of_afc_antitone`,
  `covariance_sign_of_afc_deriv`, `indepFun_and_covariance_eq_zero_of_afc_const`.
* Section 8.1.1 Step 1 (`main.tex:616-640`): `corrMat2`, `bivariateTMeasure`, `bivariateTPDFReal`,
  `hasBivariatePDF_bivariateTMeasure`, `studentTCopula`, `studentTCopula_eq_jointCdf_quantile`,
  `studentTCopulaMeasure`, `sklarCopula_studentTCopulaMeasure`, `studentTCopulaDensity`,
  `hasBivariatePDF_studentTCopulaMeasure`, `hasDerivAt_studentTCopula_mixed`,
  `hasBivariatePDF_sklar_quantile`, `hasBivariatePDF_studentTCopula_quantile`.
* Section 8.1.1 Step 2 (`main.tex:643-655`):
  `pearsonCorr_eq_copulaDensity_integral`, `pearsonCorr_studentTCopula_quantile`.
* Section 8.1.1 Step 3 (`main.tex:657-659`):
  `hasLaw_quantile_simulation`, `sklarCopula_quantile_simulation`,
  `sklarCopula_studentTCopula_quantile_simulation`.
* Independence-proposal Metropolis–Hastings acceptance ratio (`main.tex:702-721`):
  `mhAcceptRatio_eq_div_div`, `log_mhAcceptRatio`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_15769

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology RealInnerProductSpace

/-! ### Survival Hoeffding covariance and Theorem 1 -/

private lemma isProbabilityMeasure_map_of_measurable {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → α} (hf : Measurable f) : IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

private lemma survivalDiff_afc_eq {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {S₀ S₁ β : ℝ → ℝ}
    (h : HasAcceleratedFailureConditionals X Y P S₀ S₁ β)
    (hS₀_zero : Tendsto S₀ (𝓝[>] 0) (𝓝 1))
    (hβ_zero : Tendsto β (𝓝[>] 0) (𝓝 (β 0)))
    (hβ0_pos : 0 < β 0) (hS₁_cont : ContinuousOn S₁ (Ioi 0)) (x y : ℝ) :
    let π := P.map (fun ω ↦ (X ω, Y ω))
    jointSurvival π x y - (1 - cdf π.fst x) * (1 - cdf π.snd y) =
      if 0 < x ∧ 0 < y then S₀ x * (S₁ (β x * y) - S₁ (β 0 * y)) else 0 := by
  intro π
  have hraw := h
  rw [hasAcceleratedFailureConditionals_iff] at hraw
  have hmXY : Measurable (fun ω ↦ (X ω, Y ω)) := hraw.1.prodMk hraw.2.1
  have : IsProbabilityMeasure π := isProbabilityMeasure_map_of_measurable hmXY
  have : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map_of_measurable hraw.1
  have : IsProbabilityMeasure (P.map Y) := isProbabilityMeasure_map_of_measurable hraw.2.1
  have hfst : π.fst = P.map X := by
    rw [Measure.fst, Measure.map_map measurable_fst hmXY]; rfl
  have hsnd : π.snd = P.map Y := by
    rw [Measure.snd, Measure.map_map measurable_snd hmXY]; rfl
  have h1_fst : 1 - cdf π.fst x = P.real {ω | x < X ω} := by
    rw [hfst, ← survivalFun_def, survivalFun_eq_measureReal_Ioi (P.map X),
      Measure.real, Measure.real, Measure.map_apply hraw.1 measurableSet_Ioi]; rfl
  have h1_snd : 1 - cdf π.snd y = P.real {ω | y < Y ω} := by
    rw [hsnd, ← survivalFun_def, survivalFun_eq_measureReal_Ioi (P.map Y),
      Measure.real, Measure.real, Measure.map_apply hraw.2.1 measurableSet_Ioi]; rfl
  have hjs : jointSurvival π x y = P.real {ω | x < X ω ∧ y < Y ω} := by
    rw [jointSurvival_def, Measure.real, Measure.real]
    dsimp only [π]
    rw [Measure.map_apply hmXY (measurableSet_Ioi.prod measurableSet_Ioi)]; rfl
  rw [hjs, h1_fst, h1_snd]
  have hxpos : ∀ᵐ ω ∂P, 0 < X ω := by rw [ae_iff]; simpa [not_lt] using hraw.2.2.1
  have hypos : ∀ᵐ ω ∂P, 0 < Y ω := by rw [ae_iff]; simpa [not_lt] using hraw.2.2.2.1
  by_cases hxy : 0 < x ∧ 0 < y
  · rcases hxy with ⟨hx, hy⟩
    simp only [hx, hy, and_self, ↓reduceIte]
    have hY_eq : P.real {ω | y < Y ω} = S₁ (β 0 * y) :=
      h.marginal_snd_gt hS₀_zero hβ_zero hy
        (hS₁_cont.continuousAt (Ioi_mem_nhds (mul_pos hβ0_pos hy)))
    rw [hraw.2.2.2.2.2 x hx y hy, hraw.2.2.2.2.1 x hx, hY_eq]
    ring
  · simp only [hxy, ↓reduceIte]
    by_cases hx : 0 < x
    · have hy : y ≤ 0 := not_lt.mp (fun hy ↦ hxy ⟨hx, hy⟩)
      have h1_eq : P {ω | x < X ω ∧ y < Y ω} = P {ω | x < X ω} :=
        measure_congr (by filter_upwards [hypos] with ω hω; simp [hy.trans_lt hω])
      have h2_eq : P {ω | y < Y ω} = P univ :=
        measure_congr (by filter_upwards [hypos] with ω hω; simp [hy.trans_lt hω])
      simp [Measure.real, h1_eq, h2_eq]
    · have hx_le : x ≤ 0 := not_lt.mp hx
      have h1_eq : P {ω | x < X ω ∧ y < Y ω} = P {ω | y < Y ω} :=
        measure_congr (by filter_upwards [hxpos] with ω hω; simp [hx_le.trans_lt hω])
      have h2_eq : P {ω | x < X ω} = P univ :=
        measure_congr (by filter_upwards [hxpos] with ω hω; simp [hx_le.trans_lt hω])
      simp [Measure.real, h1_eq, h2_eq]

/-- Positive-quadrant survival Hoeffding covariance integral for accelerated failure conditionals
(`main.tex:179-181`):
`cov[X, Y; P] = ∫ x in (0, ∞), ∫ y in (0, ∞), S₀ x * (S₁ (β x * y) - S₁ (β 0 * y))`. -/
theorem covariance_eq_iteratedIntegral_afc {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {S₀ S₁ β : ℝ → ℝ}
    (h : HasAcceleratedFailureConditionals X Y P S₀ S₁ β)
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hS₀_zero : Tendsto S₀ (𝓝[>] 0) (𝓝 1))
    (hβ_zero : Tendsto β (𝓝[>] 0) (𝓝 (β 0)))
    (hβ0_pos : 0 < β 0) (hS₁_cont : ContinuousOn S₁ (Ioi 0)) :
    cov[X, Y; P] = ∫ x in Ioi 0, ∫ y in Ioi 0, S₀ x * (S₁ (β x * y) - S₁ (β 0 * y)) := by
  let π := P.map (fun ω ↦ (X ω, Y ω))
  have hraw := h
  rw [hasAcceleratedFailureConditionals_iff] at hraw
  have hmXY : Measurable (fun ω ↦ (X ω, Y ω)) := hraw.1.prodMk hraw.2.1
  have : IsProbabilityMeasure π := isProbabilityMeasure_map_of_measurable hmXY
  have hfst : π.fst = P.map X := by
    rw [Measure.fst, Measure.map_map measurable_fst hmXY]; rfl
  have hsnd : π.snd = P.map Y := by
    rw [Measure.snd, Measure.map_map measurable_snd hmXY]; rfl
  let F : ℝ × ℝ → ℝ := fun p ↦
    if 0 < p.1 ∧ 0 < p.2 then S₀ p.1 * (S₁ (β p.1 * p.2) - S₁ (β 0 * p.2)) else 0
  have hF_eq :
      (fun p : ℝ × ℝ ↦ jointCdf π p.1 p.2 - cdf (P.map X) p.1 * cdf (P.map Y) p.2) = F := by
    ext ⟨x, y⟩
    rw [← hfst, ← hsnd, ← jointSurvival_sub_eq_jointCdf_sub (π := π) x y]
    exact survivalDiff_afc_eq h hS₀_zero hβ_zero hβ0_pos hS₁_cont x y
  have hint_F : Integrable F (volume : Measure (ℝ × ℝ)) := by
    rw [← hF_eq]
    exact integrable_jointCdf_sub_cdf_mul hX hY
  rw [covariance_eq_integral_jointCdf_sub hX hY, hF_eq]
  have hsupp : (∫ p : ℝ × ℝ, F p) = ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), F p := by
    rw [← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioi)]
    congr 1; ext ⟨x, y⟩
    by_cases hxy : 0 < x ∧ 0 < y <;> simp [F, hxy]
  rw [hsupp]
  have hint_on : IntegrableOn F (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (volume : Measure (ℝ × ℝ)) :=
    hint_F.integrableOn
  rw [Measure.volume_eq_prod] at hint_on ⊢
  rw [setIntegral_prod F hint_on]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  simp [F, mem_Ioi.mp hx, mem_Ioi.mp hy]

/-- Positive-quadrant survival Hoeffding covariance integral for negatively quadrant dependent
`L¹` AFC pairs (`main.tex:179-181`, `389-390`, `534-535`). -/
theorem covariance_eq_iteratedIntegral_afc_of_nqd {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {S₀ S₁ β : ℝ → ℝ}
    (h : HasAcceleratedFailureConditionals X Y P S₀ S₁ β)
    (hX : Integrable X P) (hY : Integrable Y P) (hNQD : IsNegQuadrantDepFun X Y P)
    (hS₀_zero : Tendsto S₀ (𝓝[>] 0) (𝓝 1)) (hβ_zero : Tendsto β (𝓝[>] 0) (𝓝 (β 0)))
    (hβ0_pos : 0 < β 0) (hS₁_cont : ContinuousOn S₁ (Ioi 0)) :
    cov[X, Y; P] = ∫ x in Ioi 0, ∫ y in Ioi 0, S₀ x * (S₁ (β x * y) - S₁ (β 0 * y)) := by
  have hraw := h; rw [hasAcceleratedFailureConditionals_iff] at hraw
  let π := P.map (fun ω ↦ (X ω, Y ω))
  have : IsProbabilityMeasure π := isProbabilityMeasure_map_of_measurable (hraw.1.prodMk hraw.2.1)
  refine covariance_eq_iteratedIntegral_afc_of_survival_le h hX hY (fun x _ y _ ↦ ?_)
    hS₀_zero hβ_zero hβ0_pos hS₁_cont
  have hnqd := (isNegQuadrantDep_iff_jointSurvival.mp
    ((isNegQuadrantDepFun_iff_map hraw.1.aemeasurable hraw.2.1.aemeasurable).mp hNQD)) x y
  have h1 : jointSurvival π x y = P.real {ω | x < X ω ∧ y < Y ω} := by
    rw [jointSurvival_def, Measure.real, Measure.real,
      Measure.map_apply (hraw.1.prodMk hraw.2.1) (measurableSet_Ioi.prod measurableSet_Ioi)]; rfl
  have h2 : 1 - cdf π.fst x = P.real {ω | x < X ω} := by
    rw [Measure.fst, Measure.map_map measurable_fst (hraw.1.prodMk hraw.2.1), ← survivalFun_def,
      survivalFun_eq_measureReal_Ioi, Measure.real, Measure.real,
      Measure.map_apply (measurable_fst.comp (hraw.1.prodMk hraw.2.1)) measurableSet_Ioi]; rfl
  have h3 : 1 - cdf π.snd y = P.real {ω | y < Y ω} := by
    rw [Measure.snd, Measure.map_map measurable_snd (hraw.1.prodMk hraw.2.1), ← survivalFun_def,
      survivalFun_eq_measureReal_Ioi, Measure.real, Measure.real,
      Measure.map_apply (measurable_snd.comp (hraw.1.prodMk hraw.2.1)) measurableSet_Ioi]; rfl
  rw [h1, h2, h3] at hnqd
  simpa [Measure.real, ENNReal.ofReal_mul measureReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top P _)] using ENNReal.ofReal_le_ofReal hnqd

/-- Non-decreasing acceleration `β` on `[0, ∞)` induces negative quadrant dependence
`IsNegQuadrantDepFun X Y P`. -/
theorem isNegQuadrantDepFun_of_afc_monotone {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {S₀ S₁ β : ℝ → ℝ}
    (h : HasAcceleratedFailureConditionals X Y P S₀ S₁ β)
    (hS₀_zero : Tendsto S₀ (𝓝[>] 0) (𝓝 1))
    (hβ_zero : Tendsto β (𝓝[>] 0) (𝓝 (β 0)))
    (hβ0_pos : 0 < β 0)
    (hS₁_anti : AntitoneOn S₁ (Ioi 0))
    (hS₁_cont : ContinuousOn S₁ (Ioi 0))
    (hβ_mono : MonotoneOn β (Ici 0)) :
    IsNegQuadrantDepFun X Y P := by
  have hraw := h
  rw [hasAcceleratedFailureConditionals_iff] at hraw
  have hmXY : Measurable (fun ω ↦ (X ω, Y ω)) := hraw.1.prodMk hraw.2.1
  let π := P.map (fun ω ↦ (X ω, Y ω))
  have : IsProbabilityMeasure π := isProbabilityMeasure_map_of_measurable hmXY
  rw [isNegQuadrantDepFun_iff_map hraw.1.aemeasurable hraw.2.1.aemeasurable,
    isNegQuadrantDep_iff_jointSurvival]
  intro x y
  rw [← sub_nonpos, survivalDiff_afc_eq h hS₀_zero hβ_zero hβ0_pos hS₁_cont x y]
  by_cases hxy : 0 < x ∧ 0 < y
  · rcases hxy with ⟨hx, hy⟩
    simp only [hx, hy, and_self, ↓reduceIte]
    have hS0_nn : 0 ≤ S₀ x := by
      rw [← hraw.2.2.2.2.1 x hx]; exact measureReal_nonneg
    have hβ_le : β 0 ≤ β x := hβ_mono (le_refl 0) hx.le hx.le
    have ht0 : 0 < β 0 * y := mul_pos hβ0_pos hy
    have htx : 0 < β x * y := mul_pos (hβ0_pos.trans_le hβ_le) hy
    have hS1_le : S₁ (β x * y) ≤ S₁ (β 0 * y) :=
      hS₁_anti ht0 htx (mul_le_mul_of_nonneg_right hβ_le hy.le)
    exact mul_nonpos_of_nonneg_of_nonpos hS0_nn (sub_nonpos.mpr hS1_le)
  · simp [hxy]

/-- Non-increasing acceleration `β` on `[0, ∞)` (with `β x > 0` for `x ≥ 0`) induces positive
quadrant dependence `IsPosQuadrantDepFun X Y P`. -/
theorem isPosQuadrantDepFun_of_afc_antitone {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {S₀ S₁ β : ℝ → ℝ}
    (h : HasAcceleratedFailureConditionals X Y P S₀ S₁ β)
    (hS₀_zero : Tendsto S₀ (𝓝[>] 0) (𝓝 1))
    (hβ_zero : Tendsto β (𝓝[>] 0) (𝓝 (β 0)))
    (hβ_pos : ∀ x ≥ 0, 0 < β x)
    (hS₁_anti : AntitoneOn S₁ (Ioi 0))
    (hS₁_cont : ContinuousOn S₁ (Ioi 0))
    (hβ_anti : AntitoneOn β (Ici 0)) :
    IsPosQuadrantDepFun X Y P := by
  have hraw := h
  rw [hasAcceleratedFailureConditionals_iff] at hraw
  have hmXY : Measurable (fun ω ↦ (X ω, Y ω)) := hraw.1.prodMk hraw.2.1
  let π := P.map (fun ω ↦ (X ω, Y ω))
  have : IsProbabilityMeasure π := isProbabilityMeasure_map_of_measurable hmXY
  rw [isPosQuadrantDepFun_iff_map hraw.1.aemeasurable hraw.2.1.aemeasurable,
    isPosQuadrantDep_iff_jointSurvival]
  intro x y
  rw [← sub_nonneg,
    survivalDiff_afc_eq h hS₀_zero hβ_zero (hβ_pos 0 (le_refl 0)) hS₁_cont x y]
  by_cases hxy : 0 < x ∧ 0 < y
  · rcases hxy with ⟨hx, hy⟩
    simp only [hx, hy, and_self, ↓reduceIte]
    have hS0_nn : 0 ≤ S₀ x := by
      rw [← hraw.2.2.2.2.1 x hx]; exact measureReal_nonneg
    have hβ_le : β x ≤ β 0 := hβ_anti (le_refl 0) hx.le hx.le
    have htx : 0 < β x * y := mul_pos (hβ_pos x hx.le) hy
    have ht0 : 0 < β 0 * y := mul_pos (hβ_pos 0 (le_refl 0)) hy
    have hS1_ge : S₁ (β 0 * y) ≤ S₁ (β x * y) :=
      hS₁_anti htx ht0 (mul_le_mul_of_nonneg_right hβ_le hy.le)
    exact mul_nonneg hS0_nn (sub_nonneg.mpr hS1_ge)
  · simp [hxy]

/-- First implication of Theorem 1 (`main.tex:161-174`): non-decreasing `β` on
`[0, ∞)` implies `cov[X, Y; P] ≤ 0`. -/
theorem covariance_nonpos_of_afc_monotone {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {S₀ S₁ β : ℝ → ℝ}
    (h : HasAcceleratedFailureConditionals X Y P S₀ S₁ β)
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hS₀_zero : Tendsto S₀ (𝓝[>] 0) (𝓝 1))
    (hβ_zero : Tendsto β (𝓝[>] 0) (𝓝 (β 0)))
    (hβ0_pos : 0 < β 0)
    (hS₁_anti : AntitoneOn S₁ (Ioi 0))
    (hS₁_cont : ContinuousOn S₁ (Ioi 0))
    (hβ_mono : MonotoneOn β (Ici 0)) :
    cov[X, Y; P] ≤ 0 :=
  (isNegQuadrantDepFun_of_afc_monotone h hS₀_zero hβ_zero hβ0_pos hS₁_anti hS₁_cont
    hβ_mono).covariance_nonpos hX hY

/-- Second implication of Theorem 1 (`main.tex:161-174`): non-increasing positive
`β` on `[0, ∞)` implies `0 ≤ cov[X, Y; P]`. -/
theorem covariance_nonneg_of_afc_antitone {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {S₀ S₁ β : ℝ → ℝ}
    (h : HasAcceleratedFailureConditionals X Y P S₀ S₁ β)
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hS₀_zero : Tendsto S₀ (𝓝[>] 0) (𝓝 1))
    (hβ_zero : Tendsto β (𝓝[>] 0) (𝓝 (β 0)))
    (hβ_pos : ∀ x ≥ 0, 0 < β x)
    (hS₁_anti : AntitoneOn S₁ (Ioi 0))
    (hS₁_cont : ContinuousOn S₁ (Ioi 0))
    (hβ_anti : AntitoneOn β (Ici 0)) :
    0 ≤ cov[X, Y; P] :=
  (isPosQuadrantDepFun_of_afc_antitone h hS₀_zero hβ_zero hβ_pos hS₁_anti hS₁_cont
    hβ_anti).covariance_nonneg hX hY

/-- Derivative formulation of Theorem 1 (`main.tex:161-174`):
`β' ≥ 0` on `(0, ∞)` implies `cov[X, Y; P] ≤ 0`, and `β' ≤ 0` on `(0, ∞)` implies
`0 ≤ cov[X, Y; P]`. -/
theorem covariance_sign_of_afc_deriv {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {S₀ S₁ β β' : ℝ → ℝ}
    (h : HasAcceleratedFailureConditionals X Y P S₀ S₁ β)
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hS₀_zero : Tendsto S₀ (𝓝[>] 0) (𝓝 1))
    (hβ_cont : ContinuousWithinAt β (Ici 0) 0)
    (hβ_pos : ∀ x ≥ 0, 0 < β x)
    (hβ_deriv : ∀ x > 0, HasDerivAt β (β' x) x)
    (hS₁_anti : AntitoneOn S₁ (Ioi 0))
    (hS₁_cont : ContinuousOn S₁ (Ioi 0)) :
    ((∀ x > 0, 0 ≤ β' x) → cov[X, Y; P] ≤ 0) ∧
      ((∀ x > 0, β' x ≤ 0) → 0 ≤ cov[X, Y; P]) := by
  have hβ_on : ContinuousOn β (Ici 0) := by
    intro x hx
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
    · exact hβ_cont
    · exact (hβ_deriv x hx_pos).continuousAt.continuousWithinAt
  have hβ_zero : Tendsto β (𝓝[>] 0) (𝓝 (β 0)) :=
    hβ_cont.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  constructor
  · intro hnn
    have hmono : MonotoneOn β (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hβ_on ?_ ?_
      · intro x hx; rw [interior_Ici] at hx
        exact (hβ_deriv x hx).differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Ici] at hx
        rw [(hβ_deriv x hx).deriv]; exact hnn x hx
    exact covariance_nonpos_of_afc_monotone h hX hY hS₀_zero hβ_zero (hβ_pos 0 (le_refl 0))
      hS₁_anti hS₁_cont hmono
  · intro hnp
    have hanti : AntitoneOn β (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hβ_on ?_ ?_
      · intro x hx; rw [interior_Ici] at hx
        exact (hβ_deriv x hx).differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Ici] at hx
        rw [(hβ_deriv x hx).deriv]; exact hnp x hx
    exact covariance_nonneg_of_afc_antitone h hX hY hS₀_zero hβ_zero hβ_pos hS₁_anti hS₁_cont
      hanti

/-- Constant-acceleration case from the proof of Theorem 1 (`main.tex:182`): if
`β(x) = c > 0` for all `x ≥ 0`, then `X` and `Y` are independent (`X ⟂ᵢ[P] Y`) and
`cov[X, Y; P] = 0`. -/
theorem indepFun_and_covariance_eq_zero_of_afc_const {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {S₀ S₁ β : ℝ → ℝ} {c : ℝ}
    (h : HasAcceleratedFailureConditionals X Y P S₀ S₁ β)
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hS₀_zero : Tendsto S₀ (𝓝[>] 0) (𝓝 1))
    (hc : 0 < c) (hβ_const : ∀ x ≥ 0, β x = c)
    (hS₁_anti : AntitoneOn S₁ (Ioi 0))
    (hS₁_cont : ContinuousOn S₁ (Ioi 0)) :
    X ⟂ᵢ[P] Y ∧ cov[X, Y; P] = 0 := by
  have hraw := h; rw [hasAcceleratedFailureConditionals_iff] at hraw
  have hβ0 : β 0 = c := hβ_const 0 (le_refl 0)
  have hβ_zero : Tendsto β (𝓝[>] 0) (𝓝 (β 0)) := by
    rw [hβ0]
    exact tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hβ_const x (mem_Ioi.mp hx).le).symm)
  have hβ_pos : ∀ x ≥ 0, 0 < β x := fun x hx ↦ by rw [hβ_const x hx]; exact hc
  have hβ_mono : MonotoneOn β (Ici 0) := fun x hx y hy _ ↦ by
    rw [hβ_const x hx, hβ_const y hy]
  have hβ_anti : AntitoneOn β (Ici 0) := fun x hx y hy _ ↦ by
    rw [hβ_const x hx, hβ_const y hy]
  have hnqd := isNegQuadrantDepFun_of_afc_monotone h hS₀_zero hβ_zero (by rw [hβ0]; exact hc)
    hS₁_anti hS₁_cont hβ_mono
  have hpqd := isPosQuadrantDepFun_of_afc_antitone h hS₀_zero hβ_zero hβ_pos
    hS₁_anti hS₁_cont hβ_anti
  have hindep : X ⟂ᵢ[P] Y :=
    (isPosQuadrantDepFun_and_isNegQuadrantDepFun_iff_indepFun
      hraw.1.aemeasurable hraw.2.1.aemeasurable).mp ⟨hpqd, hnqd⟩
  exact ⟨hindep, hindep.covariance_eq_zero hX hY⟩

/-! ### Copula quantile-simulation correlation and Metropolis–Hastings identities -/

/-- Copula-density correlation and quantile-expectation representation (`main.tex:646-659`): if
`(U, V)` has bivariate density `c` supported on `(0, 1)²` with uniform marginals and
`X = μX.quantile ∘ U`, `Y = μY.quantile ∘ V`, then `E[X] = ∫_0^1 F_X⁻¹(u) du`,
`E[Y] = ∫_0^1 F_Y⁻¹(v) dv`, and `pearsonCorr X Y P` equals the unit-square copula-density
integral divided by `√Var[X] √Var[Y]`. -/
theorem pearsonCorr_eq_copulaDensity_integral {Ω : Type*} [MeasurableSpace Ω]
    {U V : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    {c : ℝ → ℝ → ℝ}
    (hUV : HasBivariatePDF U V P c)
    (hc_supp : ∀ u v, ¬ (u ∈ Ioo 0 1 ∧ v ∈ Ioo 0 1) → c u v = 0)
    (hU : P.map U = volume.restrict (Ioo (0 : ℝ) 1))
    (hV : P.map V = volume.restrict (Ioo (0 : ℝ) 1))
    (hX_lp : MemLp id 2 μX) (hY_lp : MemLp id 2 μY) :
    let X : Ω → ℝ := fun ω ↦ μX.quantile (U ω)
    let Y : Ω → ℝ := fun ω ↦ μY.quantile (V ω)
    (∫ ω, X ω ∂P) = (∫ u in Ioo 0 1, μX.quantile u) ∧
      (∫ ω, Y ω ∂P) = (∫ v in Ioo 0 1, μY.quantile v) ∧
      pearsonCorr X Y P =
        ((∫ u in Ioo 0 1, ∫ v in Ioo 0 1, μX.quantile u * μY.quantile v * c u v) -
            (∫ u in Ioo 0 1, μX.quantile u) * (∫ v in Ioo 0 1, μY.quantile v)) /
          (√Var[X; P] * √Var[Y; P]) := by
  intro X Y
  have hU_meas : Measurable U := hUV.measurable_left
  have hV_meas : Measurable V := hUV.measurable_right
  have hmX : Measurable X := μX.measurable_quantile.comp hU_meas
  have hmY : Measurable Y := μY.measurable_quantile.comp hV_meas
  have hX_map : P.map X = μX := by
    have : P.map X = (P.map U).map μX.quantile :=
      (Measure.map_map μX.measurable_quantile hU_meas).symm
    rw [this, hU, Measure.map_quantile_volume_Ioo]
  have hY_map : P.map Y = μY := by
    have : P.map Y = (P.map V).map μY.quantile :=
      (Measure.map_map μY.measurable_quantile hV_meas).symm
    rw [this, hV, Measure.map_quantile_volume_Ioo]
  have hX_mem : MemLp X 2 P := by
    rw [← hX_map] at hX_lp
    exact (memLp_map_measure_iff hX_lp.aestronglyMeasurable hmX.aemeasurable).mp hX_lp
  have hY_mem : MemLp Y 2 P := by
    rw [← hY_map] at hY_lp
    exact (memLp_map_measure_iff hY_lp.aestronglyMeasurable hmY.aemeasurable).mp hY_lp
  have hEX : (∫ ω, X ω ∂P) = ∫ u in Ioo 0 1, μX.quantile u := by
    rw [Measure.setIntegral_quantile_eq_integral μX, ← hX_map]
    exact (integral_map hmX.aemeasurable aemeasurable_id.aestronglyMeasurable).symm
  have hEY : (∫ ω, Y ω ∂P) = ∫ v in Ioo 0 1, μY.quantile v := by
    rw [Measure.setIntegral_quantile_eq_integral μY, ← hY_map]
    exact (integral_map hmY.aemeasurable aemeasurable_id.aestronglyMeasurable).symm
  refine ⟨hEX, hEY, ?_⟩
  rw [pearsonCorr_def, covariance_eq_sub hX_mem hY_mem]
  have hφ_meas : Measurable (Function.uncurry fun u v : ℝ ↦ μX.quantile u * μY.quantile v) :=
    (μX.measurable_quantile.comp measurable_fst).mul
      (μY.measurable_quantile.comp measurable_snd)
  have hXY_int : Integrable (fun ω ↦ X ω * Y ω) P := hX_mem.integrable_mul hY_mem
  have hEXY : (∫ ω, (X * Y) ω ∂P) =
      ∫ u in Ioo 0 1, ∫ v in Ioo 0 1, μX.quantile u * μY.quantile v * c u v := by
    change (∫ ω, μX.quantile (U ω) * μY.quantile (V ω) ∂P) = _
    rw [hUV.integral_comp_eq hφ_meas hXY_int]
    have houter : (∫ u, ∫ v, μX.quantile u * μY.quantile v * c u v) =
        ∫ u in Ioo 0 1, ∫ v, μX.quantile u * μY.quantile v * c u v := by
      rw [← integral_indicator measurableSet_Ioo]
      congr 1; ext u
      by_cases hu : u ∈ Ioo (0 : ℝ) 1
      · simp [Set.indicator_of_mem, hu]
      · have hzero : ∀ v, c u v = 0 := fun v ↦ hc_supp u v (fun h ↦ hu h.1)
        simp [Set.indicator_of_notMem, hu, hzero]
    rw [houter]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [← integral_indicator measurableSet_Ioo]
    congr 1; ext v
    by_cases hv : v ∈ Ioo (0 : ℝ) 1
    · simp [Set.indicator_of_mem, hv]
    · simp [Set.indicator_of_notMem, hv, hc_supp u v (fun h ↦ hv h.2)]
  rw [hEXY, hEX, hEY]

/-- Likelihood-to-marginal ratio rewriting of the independence-proposal Metropolis–Hastings
acceptance ratio (`main.tex:705-707`). -/
theorem mhAcceptRatio_eq_div_div {fXY : ℝ → ℝ → ℝ} {fX fY : ℝ → ℝ}
    {x y xStar yStar : ℝ}
    (hfX : fX x ≠ 0) (hfY : fY y ≠ 0) (hfXs : fX xStar ≠ 0) (hfYs : fY yStar ≠ 0) :
    mhAcceptRatio fXY fX fY x y xStar yStar =
      min ((fXY xStar yStar / (fX xStar * fY yStar)) / (fXY x y / (fX x * fY y))) 1 := by
  rw [mhAcceptRatio_def]
  congr 1
  field_simp [hfX, hfY, hfXs, hfYs]

/-- Logarithmic representation of the independence-proposal Metropolis–Hastings acceptance ratio
for numerical stability (`main.tex:711-720`). -/
theorem log_mhAcceptRatio {fXY : ℝ → ℝ → ℝ} {fX fY : ℝ → ℝ}
    {x y xStar yStar : ℝ}
    (hfXY : 0 < fXY x y) (hfXYs : 0 < fXY xStar yStar)
    (hfX : 0 < fX x) (hfY : 0 < fY y)
    (hfXs : 0 < fX xStar) (hfYs : 0 < fY yStar) :
    Real.log (mhAcceptRatio fXY fX fY x y xStar yStar) =
      min
        ((Real.log (fXY xStar yStar) - Real.log (fX xStar) - Real.log (fY yStar)) -
          (Real.log (fXY x y) - Real.log (fX x) - Real.log (fY y)))
        0 := by
  rw [mhAcceptRatio_eq_div_div hfX.ne' hfY.ne' hfXs.ne' hfYs.ne']
  set rStar := fXY xStar yStar / (fX xStar * fY yStar)
  set rCur := fXY x y / (fX x * fY y)
  have hrStar : 0 < rStar := div_pos hfXYs (mul_pos hfXs hfYs)
  have hrCur : 0 < rCur := div_pos hfXY (mul_pos hfX hfY)
  have hquot : 0 < rStar / rCur := div_pos hrStar hrCur
  have hlog_min : Real.log (min (rStar / rCur) 1) = min (Real.log (rStar / rCur)) 0 := by
    rcases le_total (rStar / rCur) 1 with hle | hge
    · rw [min_eq_left hle, min_eq_left (Real.log_nonpos hquot.le hle)]
    · rw [min_eq_right hge, Real.log_one, min_eq_right (Real.log_nonneg hge)]
  rw [hlog_min]
  congr 1
  rw [Real.log_div hrStar.ne' hrCur.ne',
    Real.log_div hfXYs.ne' (mul_pos hfXs hfYs).ne',
    Real.log_div hfXY.ne' (mul_pos hfX hfY).ne',
    Real.log_mul hfXs.ne' hfYs.ne',
    Real.log_mul hfX.ne' hfY.ne']
  ring

/-! ### Student-$t$ copula construction, density, and quantile simulation (`main.tex:616-660`) -/

section StudentTCopula

open TauCeti

/-- The `2 × 2` correlation matrix with unit diagonal and off-diagonal correlation `ρ`
(`main.tex:624-633`). -/
def corrMat2 (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else ρ

/-- Definitional unfolding of `corrMat2`. -/
theorem corrMat2_def (ρ : ℝ) :
    corrMat2 ρ = Matrix.of fun i j ↦ if i = j then 1 else ρ := by rfl

/-- Entrywise evaluation of `corrMat2`. -/
@[simp, grind =]
theorem corrMat2_apply (ρ : ℝ) (i j : Fin 2) :
    corrMat2 ρ i j = if i = j then 1 else ρ := by rfl

/-- For `ρ ∈ (-1, 1)`, the `2 × 2` correlation matrix `corrMat2 ρ` is positive definite. -/
theorem corrMat2_posDef {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) : (corrMat2 ρ).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [corrMat2_apply]
  · have hquad : dotProduct (star x) (Matrix.mulVec (corrMat2 ρ) x) =
        (x 0 + ρ * x 1) ^ 2 + (1 - ρ ^ 2) * x 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, corrMat2_apply]; ring
    have h1m : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
    rw [hquad]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> simp [h0, hx1])
      rw [hx1, mul_zero, add_zero]; positivity
    · positivity

/-- Determinant of the `2 × 2` correlation matrix: `det (corrMat2 ρ) = 1 - ρ ^ 2`. -/
@[simp]
theorem corrMat2_det (ρ : ℝ) : (corrMat2 ρ).det = 1 - ρ ^ 2 := by
  rw [Matrix.det_fin_two]; simp [corrMat2_apply]; ring

/-- Entrywise formula for the inverse `(corrMat2 ρ)⁻¹` when `ρ ∈ (-1, 1)`. -/
theorem corrMat2_inv_apply {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (i j : Fin 2) :
    (corrMat2 ρ)⁻¹ i j = (1 - ρ ^ 2)⁻¹ * (if i = j then 1 else -ρ) := by
  have h1m : 1 - ρ ^ 2 ≠ 0 := by nlinarith [hρ.1, hρ.2]
  have hmul : corrMat2 ρ * Matrix.of (fun a b : Fin 2 ↦ (1 - ρ ^ 2)⁻¹ *
      (if a = b then 1 else -ρ)) = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, corrMat2_apply] <;> field_simp [h1m] <;> ring
  rw [Matrix.inv_eq_right_inv hmul]; rfl

/-- Inverse quadratic form `xᵀ (corrMat2 ρ)⁻¹ x` in terms of coordinates `x 0, x 1`. -/
theorem corrMat2_inv_quad {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, (corrMat2 ρ)⁻¹.toEuclideanLin x⟫ =
      (x 0 ^ 2 - 2 * ρ * x 0 * x 1 + x 1 ^ 2) / (1 - ρ ^ 2) := by
  have h1m : 1 - ρ ^ 2 ≠ 0 := by nlinarith [hρ.1, hρ.2]
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    RCLike.inner_apply, conj_trivial]
  rw [corrMat2_inv_apply hρ 0 0, corrMat2_inv_apply hρ 0 1,
    corrMat2_inv_apply hρ 1 0, corrMat2_inv_apply hρ 1 1]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, one_ne_zero]; field_simp [h1m]; ring

/-- Standard bivariate Student-$t$ probability measure on `ℝ × ℝ` with degrees of freedom `ν`
and correlation `ρ`, obtained by pushing `multivariateTMeasure 0 (corrMat2 ρ) ν` forward to
`ℝ × ℝ` (`main.tex:628-633`). -/
def bivariateTMeasure (ν ρ : ℝ) : Measure (ℝ × ℝ) :=
  (Probability.multivariateTMeasure 0 (corrMat2 ρ) ν).map (fun x ↦ (x 0, x 1))

/-- Definitional unfolding of `bivariateTMeasure`. -/
theorem bivariateTMeasure_def (ν ρ : ℝ) :
    bivariateTMeasure ν ρ =
      (Probability.multivariateTMeasure 0 (corrMat2 ρ) ν).map (fun x ↦ (x 0, x 1)) := by rfl

/-- For `ν > 0` and `ρ ∈ (-1, 1)`, `bivariateTMeasure ν ρ` is a probability measure. -/
theorem isProbabilityMeasure_bivariateTMeasure {ν ρ : ℝ}
    (hν : 0 < ν) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) : IsProbabilityMeasure (bivariateTMeasure ν ρ) := by
  have _ := Probability.isProbabilityMeasure_multivariateTMeasure 0 hν
    (corrMat2_posDef hρ).posSemidef
  rw [bivariateTMeasure_def]; exact isProbabilityMeasure_map_of_measurable (by fun_prop)

/-- The first marginal of `bivariateTMeasure ν ρ` is the univariate Student-$t(ν)$ law. -/
theorem fst_bivariateTMeasure_eq {ν ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    (bivariateTMeasure ν ρ).fst = Probability.studentTMeasure ν := by
  rw [bivariateTMeasure_def, Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
  exact (Probability.map_eval_multivariateTMeasure 0
    (corrMat2_posDef hρ).posSemidef ν 0).trans (by simp [corrMat2_apply])

/-- The second marginal of `bivariateTMeasure ν ρ` is the univariate Student-$t(ν)$ law. -/
theorem snd_bivariateTMeasure_eq {ν ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    (bivariateTMeasure ν ρ).snd = Probability.studentTMeasure ν := by
  rw [bivariateTMeasure_def, Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
  exact (Probability.map_eval_multivariateTMeasure 0
    (corrMat2_posDef hρ).posSemidef ν 1).trans (by simp [corrMat2_apply])

private lemma nullSingletonClass_studentTMeasure (ν : ℝ) :
    NullSingletonClass (Probability.studentTMeasure ν) := by
  rw [Probability.studentTMeasure_def]; infer_instance

/-- The first marginal of `bivariateTMeasure ν ρ` is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_fst_bivariateTMeasure (ν : ℝ) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (-1 : ℝ) 1) : NullSingletonClass (bivariateTMeasure ν ρ).fst := by
  rw [fst_bivariateTMeasure_eq hρ]; exact nullSingletonClass_studentTMeasure ν

/-- The second marginal of `bivariateTMeasure ν ρ` is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_snd_bivariateTMeasure (ν : ℝ) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (-1 : ℝ) 1) : NullSingletonClass (bivariateTMeasure ν ρ).snd := by
  rw [snd_bivariateTMeasure_eq hρ]; exact nullSingletonClass_studentTMeasure ν

private def equivFinTwoProd : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ))

private lemma equivFinTwoProd_symm_eq (t₁ t₂ : ℝ) :
    equivFinTwoProd.symm (t₁, t₂) =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then t₁ else t₂) := by
  ext i; fin_cases i <;> rfl

/-- Real-valued bivariate Student-$t$ joint density on `ℝ × ℝ` (`main.tex:628-633`). -/
def bivariateTPDFReal (ν ρ t₁ t₂ : ℝ) : ℝ :=
  Probability.multivariateTPDFReal 0 (corrMat2 ρ) ν
    (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then t₁ else t₂))

/-- Definitional unfolding of `bivariateTPDFReal`. -/
theorem bivariateTPDFReal_def (ν ρ t₁ t₂ : ℝ) :
    bivariateTPDFReal ν ρ t₁ t₂ =
      Probability.multivariateTPDFReal 0 (corrMat2 ρ) ν
        (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then t₁ else t₂)) := by rfl

/-- Explicit closed-form density of the bivariate Student-$t(ν, ρ)$ law for `ν > 0` and
`ρ ∈ (-1, 1)`. -/
theorem bivariateTPDFReal_of_pos {ν ρ : ℝ} (hν : 0 < ν) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (t₁ t₂ : ℝ) :
    bivariateTPDFReal ν ρ t₁ t₂ =
      Real.Gamma ((ν + 2) / 2) /
          (Real.Gamma (ν / 2) * (ν * Real.pi) * √(1 - ρ ^ 2)) *
        (1 + (t₁ ^ 2 - 2 * ρ * t₁ * t₂ + t₂ ^ 2) / (ν * (1 - ρ ^ 2))) ^
          (-((ν + 2) / 2)) := by
  rw [bivariateTPDFReal_def, Probability.multivariateTPDFReal_of_posDef 0 hν (corrMat2_posDef hρ)]
  simp only [Fintype.card_fin, Nat.cast_ofNat, sub_zero, corrMat2_det]
  rw [corrMat2_inv_quad hρ, show (ν * Real.pi) ^ ((2 : ℝ) / 2) = ν * Real.pi by norm_num,
    div_div, mul_comm (1 - ρ ^ 2) ν]; rfl

/-- Nonnegativity of `bivariateTPDFReal`. -/
theorem bivariateTPDFReal_nonneg (ν ρ t₁ t₂ : ℝ) : 0 ≤ bivariateTPDFReal ν ρ t₁ t₂ :=
  Probability.multivariateTPDFReal_nonneg 0 (corrMat2 ρ) ν _

/-- Strict positivity of `bivariateTPDFReal` for `ν > 0` and `ρ ∈ (-1, 1)`. -/
theorem bivariateTPDFReal_pos {ν ρ : ℝ} (hν : 0 < ν) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (t₁ t₂ : ℝ) :
    0 < bivariateTPDFReal ν ρ t₁ t₂ :=
  Probability.multivariateTPDFReal_pos 0 hν (corrMat2_posDef hρ) _

private lemma measurable_toLp_finTwo :
    Measurable (fun p : ℝ × ℝ ↦
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then p.1 else p.2)) := by
  have heq : (fun p : ℝ × ℝ ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then p.1 else p.2)) =
      equivFinTwoProd.symm := by ext p i; exact (equivFinTwoProd_symm_eq p.1 p.2 ▸ rfl)
  rw [heq]; exact equivFinTwoProd.symm.measurable

/-- Joint Borel measurability of `Function.uncurry (bivariateTPDFReal ν ρ)`. -/
theorem measurable_uncurry_bivariateTPDFReal (ν ρ : ℝ) :
    Measurable (Function.uncurry (bivariateTPDFReal ν ρ)) :=
  (Probability.measurable_multivariateTPDFReal 0 (corrMat2 ρ) ν).comp measurable_toLp_finTwo

/-- Joint continuity of `Function.uncurry (bivariateTPDFReal ν ρ)` for `ν > 0` and
`ρ ∈ (-1, 1)`. -/
theorem continuous_uncurry_bivariateTPDFReal {ν ρ : ℝ}
    (hν : 0 < ν) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    Continuous (Function.uncurry (bivariateTPDFReal ν ρ)) := by
  have h1m : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hbase_pos : ∀ p : ℝ × ℝ,
      0 < 1 + (p.1 ^ 2 - 2 * ρ * p.1 * p.2 + p.2 ^ 2) / (ν * (1 - ρ ^ 2)) := fun p ↦ by
    have hq : 0 ≤ p.1 ^ 2 - 2 * ρ * p.1 * p.2 + p.2 ^ 2 := by
      rw [show p.1 ^ 2 - 2 * ρ * p.1 * p.2 + p.2 ^ 2 =
          (1 - ρ ^ 2) * p.1 ^ 2 + (p.2 - ρ * p.1) ^ 2 by ring]; positivity
    positivity
  have heq : Function.uncurry (bivariateTPDFReal ν ρ) = fun p : ℝ × ℝ ↦
      Real.Gamma ((ν + 2) / 2) / (Real.Gamma (ν / 2) * (ν * Real.pi) * √(1 - ρ ^ 2)) *
        (1 + (p.1 ^ 2 - 2 * ρ * p.1 * p.2 + p.2 ^ 2) / (ν * (1 - ρ ^ 2))) ^
          (-((ν + 2) / 2)) := by ext p; exact bivariateTPDFReal_of_pos hν hρ p.1 p.2
  rw [heq]
  exact continuous_const.mul
    (Continuous.rpow_const (by fun_prop) fun p ↦ Or.inl (hbase_pos p).ne')

/-- `bivariateTMeasure ν ρ` has planar joint Lebesgue density `bivariateTPDFReal ν ρ`. -/
theorem hasBivariatePDF_bivariateTMeasure {ν ρ : ℝ}
    (hν : 0 < ν) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    HasBivariatePDF Prod.fst Prod.snd (bivariateTMeasure ν ρ) (bivariateTPDFReal ν ρ) := by
  refine ⟨measurable_fst, measurable_snd, measurable_uncurry_bivariateTPDFReal ν ρ,
    bivariateTPDFReal_nonneg ν ρ, ?_⟩
  have hmp : MeasurePreserving equivFinTwoProd volume volume :=
    (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).comp
      (PiLp.volume_preserving_ofLp (Fin 2))
  have hmap : (bivariateTMeasure ν ρ).map (fun p : ℝ × ℝ ↦ (p.1, p.2)) =
      (Probability.multivariateTMeasure 0 (corrMat2 ρ) ν).map equivFinTwoProd := by
    rw [show (fun p : ℝ × ℝ ↦ (p.1, p.2)) = id from rfl, Measure.map_id, bivariateTMeasure_def]
    rfl
  rw [hmap, Probability.multivariateTMeasure_eq_withDensity 0 hν (corrMat2_posDef hρ),
    MeasurableEquiv.map_withDensity, hmp.map_eq]
  congr 1; ext p
  rw [Probability.multivariateTPDF_eq_ofReal, equivFinTwoProd_symm_eq p.1 p.2]; rfl

/-- The bivariate Student-$t$ copula `C_{ν, ρ}` on `[0, 1]²`, extracted via Sklar's theorem from
`bivariateTMeasure ν ρ` (`main.tex:624-633`). -/
def studentTCopula (ν ρ : ℝ) (hν : 0 < ν) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) : Copula :=
  let _ := isProbabilityMeasure_bivariateTMeasure hν hρ
  let _ := nullSingletonClass_fst_bivariateTMeasure ν hρ
  let _ := nullSingletonClass_snd_bivariateTMeasure ν hρ
  sklarCopula (bivariateTMeasure ν ρ)

/-- Definitional unfolding of `studentTCopula`. -/
theorem studentTCopula_def (ν ρ : ℝ) (hν : 0 < ν) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    studentTCopula ν ρ hν hρ =
      let _ := isProbabilityMeasure_bivariateTMeasure hν hρ
      let _ := nullSingletonClass_fst_bivariateTMeasure ν hρ
      let _ := nullSingletonClass_snd_bivariateTMeasure ν hρ
      sklarCopula (bivariateTMeasure ν ρ) := by rfl

/-- Pointwise evaluation of `studentTCopula` on `unitInterval × unitInterval`. -/
@[simp, grind =]
theorem studentTCopula_apply (ν ρ : ℝ) (hν : 0 < ν) (hρ : -1 < ρ ∧ ρ < 1) (u v : unitInterval) :
    studentTCopula ν ρ hν hρ u v =
      (bivariateTMeasure ν ρ).real
        {z : ℝ × ℝ | cdf (Probability.studentTMeasure ν) z.1 ≤ u ∧
          cdf (Probability.studentTMeasure ν) z.2 ≤ v} := by
  have hρ' : ρ ∈ Ioo (-1 : ℝ) 1 := hρ
  change studentTCopula ν ρ hν hρ' u v = _
  rw [studentTCopula_def, sklarCopula_apply, fst_bivariateTMeasure_eq hρ',
    snd_bivariateTMeasure_eq hρ']

/-- Exact formula `C_{ν, ρ}(u, v) = t_{2, ν}(t_ν⁻¹(u), t_ν⁻¹(v); ρ)` on `(0, 1)²`
(`main.tex:628-629`). -/
theorem studentTCopula_eq_jointCdf_quantile {ν ρ : ℝ}
    (hν : 0 < ν) (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    (studentTCopula ν ρ hν hρ).cdf u v =
      jointCdf (bivariateTMeasure ν ρ)
        ((Probability.studentTMeasure ν).quantile u)
        ((Probability.studentTMeasure ν).quantile v) := by
  let _ := isProbabilityMeasure_bivariateTMeasure hν hρ
  let _ := nullSingletonClass_fst_bivariateTMeasure ν hρ
  let _ := nullSingletonClass_snd_bivariateTMeasure ν hρ
  let _ := Probability.isProbabilityMeasure_studentTMeasure hν
  rw [Copula.cdf_of_mem_Icc _ ⟨hu.1.le, hu.2.le⟩ ⟨hv.1.le, hv.2.le⟩, studentTCopula_def,
    jointCdf_eq_sklarCopula (bivariateTMeasure ν ρ)]
  have hcdf_u : cdf (bivariateTMeasure ν ρ).fst
      ((Probability.studentTMeasure ν).quantile u) = u := by
    rw [fst_bivariateTMeasure_eq hρ]
    exact Measure.cdf_quantile _ (Probability.continuous_cdf_studentTMeasure hν) hu.1 hu.2
  have hcdf_v : cdf (bivariateTMeasure ν ρ).snd
      ((Probability.studentTMeasure ν).quantile v) = v := by
    rw [snd_bivariateTMeasure_eq hρ]
    exact Measure.cdf_quantile _ (Probability.continuous_cdf_studentTMeasure hν) hv.1 hv.2
  congr 1 <;> apply Subtype.ext <;> simp [coe_cdfUnit, hcdf_u, hcdf_v]

/-- The bivariate Student-$t$ copula probability measure on `ℝ × ℝ`, obtained by transforming
`bivariateTMeasure ν ρ` coordinatewise via the univariate Student-$t(ν)$ CDF
(`main.tex:625-626`). -/
def studentTCopulaMeasure (ν ρ : ℝ) : Measure (ℝ × ℝ) :=
  (bivariateTMeasure ν ρ).map
    (Prod.map (cdf (Probability.studentTMeasure ν)) (cdf (Probability.studentTMeasure ν)))

/-- Definitional unfolding of `studentTCopulaMeasure`. -/
theorem studentTCopulaMeasure_def (ν ρ : ℝ) :
    studentTCopulaMeasure ν ρ =
      (bivariateTMeasure ν ρ).map
        (Prod.map (cdf (Probability.studentTMeasure ν))
          (cdf (Probability.studentTMeasure ν))) := by rfl

/-- For `ν > 0` and `ρ ∈ (-1, 1)`, `studentTCopulaMeasure ν ρ` is a probability measure. -/
theorem isProbabilityMeasure_studentTCopulaMeasure {ν ρ : ℝ}
    (hν : 0 < ν) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    IsProbabilityMeasure (studentTCopulaMeasure ν ρ) := by
  have _ := isProbabilityMeasure_bivariateTMeasure hν hρ
  rw [studentTCopulaMeasure_def]
  exact isProbabilityMeasure_map_of_measurable
    ((monotone_cdf _).measurable.prodMap (monotone_cdf _).measurable)

/-- The first marginal of `studentTCopulaMeasure ν ρ` is uniform on `(0, 1)`. -/
theorem fst_studentTCopulaMeasure_eq {ν ρ : ℝ} (hν : 0 < ν) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    (studentTCopulaMeasure ν ρ).fst = volume.restrict (Ioo (0 : ℝ) 1) := by
  have _ := Probability.isProbabilityMeasure_studentTMeasure hν
  have _ := nullSingletonClass_studentTMeasure ν
  have hmF : Measurable (cdf (Probability.studentTMeasure ν)) := (monotone_cdf _).measurable
  rw [studentTCopulaMeasure_def, Measure.fst, Measure.map_map measurable_fst (hmF.prodMap hmF)]
  change (bivariateTMeasure ν ρ).map (cdf (Probability.studentTMeasure ν) ∘ Prod.fst) = _
  rw [← Measure.map_map hmF measurable_fst, ← Measure.fst, fst_bivariateTMeasure_eq hρ,
    Measure.cdf_map_eq_volume_restrict, MeasureTheory.restrict_Ioo_eq_restrict_Icc]

/-- The second marginal of `studentTCopulaMeasure ν ρ` is uniform on `(0, 1)`. -/
theorem snd_studentTCopulaMeasure_eq {ν ρ : ℝ} (hν : 0 < ν) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    (studentTCopulaMeasure ν ρ).snd = volume.restrict (Ioo (0 : ℝ) 1) := by
  have _ := Probability.isProbabilityMeasure_studentTMeasure hν
  have _ := nullSingletonClass_studentTMeasure ν
  have hmF : Measurable (cdf (Probability.studentTMeasure ν)) := (monotone_cdf _).measurable
  rw [studentTCopulaMeasure_def, Measure.snd, Measure.map_map measurable_snd (hmF.prodMap hmF)]
  change (bivariateTMeasure ν ρ).map (cdf (Probability.studentTMeasure ν) ∘ Prod.snd) = _
  rw [← Measure.map_map hmF measurable_snd, ← Measure.snd, snd_bivariateTMeasure_eq hρ,
    Measure.cdf_map_eq_volume_restrict, MeasureTheory.restrict_Ioo_eq_restrict_Icc]

/-- The first marginal of `studentTCopulaMeasure ν ρ` is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_fst_studentTCopulaMeasure {ν ρ : ℝ}
    (hν : 0 < ν) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    NullSingletonClass (studentTCopulaMeasure ν ρ).fst := by
  rw [fst_studentTCopulaMeasure_eq hν hρ]; infer_instance

/-- The second marginal of `studentTCopulaMeasure ν ρ` is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_snd_studentTCopulaMeasure {ν ρ : ℝ}
    (hν : 0 < ν) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    NullSingletonClass (studentTCopulaMeasure ν ρ).snd := by
  rw [snd_studentTCopulaMeasure_eq hν hρ]; infer_instance

/-- Sklar's copula of `studentTCopulaMeasure ν ρ` equals `studentTCopula ν ρ`. -/
theorem sklarCopula_studentTCopulaMeasure {ν ρ : ℝ} (hν : 0 < ν) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    let _ := isProbabilityMeasure_studentTCopulaMeasure hν hρ
    let _ := nullSingletonClass_fst_studentTCopulaMeasure hν hρ
    let _ := nullSingletonClass_snd_studentTCopulaMeasure hν hρ
    sklarCopula (studentTCopulaMeasure ν ρ) = studentTCopula ν ρ hν hρ := by
  intro _ _ _
  let _ := isProbabilityMeasure_bivariateTMeasure hν hρ
  let _ := nullSingletonClass_fst_bivariateTMeasure ν hρ
  let _ := nullSingletonClass_snd_bivariateTMeasure ν hρ
  have hinv := sklarCopula_map_prodMap (bivariateTMeasure ν ρ)
    (Probability.strictMono_cdf_studentTMeasure hν)
    (Probability.strictMono_cdf_studentTMeasure hν)
  have hwrap : ∀ (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
      [NullSingletonClass π.fst] [NullSingletonClass π.snd],
      π = (bivariateTMeasure ν ρ).map (Prod.map (cdf (Probability.studentTMeasure ν))
        (cdf (Probability.studentTMeasure ν))) → sklarCopula π = studentTCopula ν ρ hν hρ := by
    rintro π _ _ _ rfl; rw [studentTCopula_def]; exact hinv
  exact hwrap (studentTCopulaMeasure ν ρ) (studentTCopulaMeasure_def ν ρ)

/-- Student-$t$ copula density `c_{ν, ρ}(u, v)` on `(0, 1)²`, extended by `0` outside
(`main.tex:636-640`). -/
def studentTCopulaDensity (ν ρ u v : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) 1 ∧ v ∈ Ioo (0 : ℝ) 1 then
    let x := (Probability.studentTMeasure ν).quantile u
    let y := (Probability.studentTMeasure ν).quantile v
    bivariateTPDFReal ν ρ x y /
      (Probability.studentTPDFReal ν x * Probability.studentTPDFReal ν y)
  else 0

/-- Definitional unfolding of `studentTCopulaDensity`. -/
theorem studentTCopulaDensity_def (ν ρ u v : ℝ) :
    studentTCopulaDensity ν ρ u v =
      if u ∈ Ioo (0 : ℝ) 1 ∧ v ∈ Ioo (0 : ℝ) 1 then
        let x := (Probability.studentTMeasure ν).quantile u
        let y := (Probability.studentTMeasure ν).quantile v
        bivariateTPDFReal ν ρ x y /
          (Probability.studentTPDFReal ν x * Probability.studentTPDFReal ν y)
      else 0 := by rfl

/-- Evaluation of `studentTCopulaDensity` on the open unit square `(0, 1)²`. -/
@[simp, grind =]
theorem studentTCopulaDensity_of_mem (ν ρ : ℝ) {u v : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    studentTCopulaDensity ν ρ u v =
      let x := (Probability.studentTMeasure ν).quantile u
      let y := (Probability.studentTMeasure ν).quantile v
      bivariateTPDFReal ν ρ x y /
        (Probability.studentTPDFReal ν x * Probability.studentTPDFReal ν y) := by
  rw [studentTCopulaDensity_def, ite_eq_left_iff]
  exact fun hn ↦ (hn ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩).elim

/-- Vanishing of `studentTCopulaDensity` outside `(0, 1)²`. -/
theorem studentTCopulaDensity_of_not_mem (ν ρ : ℝ) {u v : ℝ}
    (h : ¬ (u ∈ Ioo (0 : ℝ) 1 ∧ v ∈ Ioo (0 : ℝ) 1)) : studentTCopulaDensity ν ρ u v = 0 := by
  rw [studentTCopulaDensity_def, ite_eq_right_iff]; exact fun hp ↦ (h hp).elim

/-- Nonnegativity of `studentTCopulaDensity` everywhere on `ℝ × ℝ`. -/
theorem studentTCopulaDensity_nonneg (ν ρ u v : ℝ) : 0 ≤ studentTCopulaDensity ν ρ u v := by
  rw [studentTCopulaDensity_def]; split_ifs
  · exact div_nonneg (bivariateTPDFReal_nonneg _ _ _ _) (mul_nonneg
      (Probability.studentTPDFReal_nonneg _ _) (Probability.studentTPDFReal_nonneg _ _))
  · exact le_rfl

/-- Joint Borel measurability of `Function.uncurry (studentTCopulaDensity ν ρ)`. -/
theorem measurable_uncurry_studentTCopulaDensity (ν ρ : ℝ) :
    Measurable (Function.uncurry (studentTCopulaDensity ν ρ)) := by
  have hq : Measurable (Probability.studentTMeasure ν).quantile := Measure.measurable_quantile _
  have hf := Probability.measurable_studentTPDFReal ν
  exact Measurable.ite (measurableSet_Ioo.prod measurableSet_Ioo)
    (((measurable_uncurry_bivariateTPDFReal ν ρ).comp (hq.prodMap hq)).div
      ((hf.comp (hq.comp measurable_fst)).mul (hf.comp (hq.comp measurable_snd))))
    measurable_const

private lemma continuous_studentTPDFReal {ν : ℝ} (hν : 0 < ν) :
    Continuous (Probability.studentTPDFReal ν) := by
  have heq : Probability.studentTPDFReal ν = fun x : ℝ ↦ Real.Gamma ((ν + 1) / 2) /
      (√(ν * Real.pi) * Real.Gamma (ν / 2)) * (1 + x ^ 2 / ν) ^ (-((ν + 1) / 2)) := by
    ext x; exact Probability.studentTPDFReal_of_pos hν x
  rw [heq]
  exact continuous_const.mul (Continuous.rpow_const (by fun_prop) fun x ↦ Or.inl (by positivity))

private lemma cdf_studentTMeasure_mem_Ioo {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    cdf (Probability.studentTMeasure ν) x ∈ Ioo (0 : ℝ) 1 := by
  have hmono := Probability.strictMono_cdf_studentTMeasure hν
  exact ⟨(cdf_nonneg _ (x - 1)).trans_lt (hmono (by linarith)),
    (hmono (by linarith)).trans_le (cdf_le_one _ (x + 1))⟩

private lemma image_univ_cdf_studentTMeasure {ν : ℝ} (hν : 0 < ν) :
    cdf (Probability.studentTMeasure ν) '' Set.univ = Ioo (0 : ℝ) 1 := by
  ext u
  refine ⟨by rintro ⟨x, _, rfl⟩; exact cdf_studentTMeasure_mem_Ioo hν x, fun hu ↦ ?_⟩
  have _ := Probability.isProbabilityMeasure_studentTMeasure hν
  exact ⟨(Probability.studentTMeasure ν).quantile u, trivial,
    Measure.cdf_quantile _ (Probability.continuous_cdf_studentTMeasure hν) hu.1 hu.2⟩

private lemma quantile_cdf_studentTMeasure {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    (Probability.studentTMeasure ν).quantile (cdf (Probability.studentTMeasure ν) x) = x :=
  Measure.quantile_cdf _ ((Probability.strictMono_cdf_studentTMeasure hν).strictMonoOn _)
    (cdf_studentTMeasure_mem_Ioo hν x)

private lemma hasDerivAt_cdf_studentTMeasure {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    HasDerivAt (cdf (Probability.studentTMeasure ν)) (Probability.studentTPDFReal ν x) x := by
  have _ := Probability.isProbabilityMeasure_studentTMeasure hν
  have hμ : Probability.studentTMeasure ν =
      volume.withDensity fun t ↦ ENNReal.ofReal (Probability.studentTPDFReal ν t) := by
    rw [Probability.studentTMeasure_def,
      show Probability.studentTPDF ν = fun t ↦ ENNReal.ofReal (Probability.studentTPDFReal ν t)
        from funext (Probability.studentTPDF_eq_ofReal ν)]
  exact Probability.hasDerivAt_cdf_of_eq_withDensity hμ
    (Probability.measurable_studentTPDFReal ν).aemeasurable
    (ae_of_all _ (Probability.studentTPDFReal_nonneg ν))
    (continuous_studentTPDFReal hν).continuousAt

/-- `studentTCopulaMeasure ν ρ` has planar joint Lebesgue density `studentTCopulaDensity ν ρ`
(`main.tex:625-640`). -/
theorem hasBivariatePDF_studentTCopulaMeasure {ν ρ : ℝ}
    (hν : 0 < ν) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    HasBivariatePDF Prod.fst Prod.snd (studentTCopulaMeasure ν ρ)
      (studentTCopulaDensity ν ρ) := by
  refine ⟨measurable_fst, measurable_snd, measurable_uncurry_studentTCopulaDensity ν ρ,
    studentTCopulaDensity_nonneg ν ρ, ?_⟩
  have hid : (fun ω : ℝ × ℝ ↦ (ω.1, ω.2)) = id := rfl
  rw [hid, Measure.map_id]
  let F := cdf (Probability.studentTMeasure ν); let f := Probability.studentTPDFReal ν
  let cD : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (studentTCopulaDensity ν ρ p.1 p.2)
  have hmF : Measurable F := (monotone_cdf _).measurable
  have h1d : ∀ {k : ℝ → ℝ≥0∞},
      ∫⁻ u in Ioo (0 : ℝ) 1, k u = ∫⁻ x, ENNReal.ofReal (f x) * k (F x) := fun {k} ↦ by
    rw [← image_univ_cdf_studentTMeasure hν, lintegral_image_eq_lintegral_abs_deriv_mul
        MeasurableSet.univ (fun x _ ↦ (hasDerivAt_cdf_studentTMeasure hν x).hasDerivWithinAt)
        (Probability.strictMono_cdf_studentTMeasure hν).injective.injOn, setLIntegral_univ]
    exact lintegral_congr fun x ↦ by rw [abs_of_pos (Probability.studentTPDFReal_pos hν x)]
  refine Measure.ext fun S hS ↦ ?_
  have hbiv_wd := (hasBivariatePDF_bivariateTMeasure hν hρ).map_eq_withDensity
  rw [hid, Measure.map_id] at hbiv_wd
  rw [studentTCopulaMeasure_def, Measure.map_apply (hmF.prodMap hmF) hS, hbiv_wd,
    withDensity_apply _ ((hmF.prodMap hmF) hS), withDensity_apply _ hS,
    ← lintegral_indicator ((hmF.prodMap hmF) hS), ← lintegral_indicator hS,
    Measure.volume_eq_prod]
  have hm_lhs : Measurable (((Prod.map F F) ⁻¹' S).indicator
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (bivariateTPDFReal ν ρ p.1 p.2))) :=
    (measurable_uncurry_bivariateTPDFReal ν ρ).ennreal_ofReal.indicator ((hmF.prodMap hmF) hS)
  have hm_rhs : Measurable (S.indicator cD) :=
    (measurable_uncurry_studentTCopulaDensity ν ρ).ennreal_ofReal.indicator hS
  rw [lintegral_prod _ hm_lhs.aemeasurable, lintegral_prod _ hm_rhs.aemeasurable]
  have houter : (∫⁻ u : ℝ, ∫⁻ v : ℝ, S.indicator cD (u, v)) =
      ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) 1, S.indicator cD (u, v) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · simp only [indicator_of_mem hu, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun v ↦ ?_
      by_cases hv : v ∈ Ioo (0 : ℝ) 1
      · simp [hv]
      · simp [hv, cD, studentTCopulaDensity_of_not_mem ν ρ (fun h ↦ hv h.2)]
    · simp only [indicator_of_notMem hu]
      exact (lintegral_congr fun v ↦ by
        by_cases hp : (u, v) ∈ S <;>
          simp [hp, cD, studentTCopulaDensity_of_not_mem ν ρ (fun h ↦ hu h.1)]).trans
        lintegral_zero
  rw [houter, h1d]; symm; refine lintegral_congr fun x ↦ ?_
  have hfx_pos : 0 < f x := Probability.studentTPDFReal_pos hν x
  have hm_y : Measurable (fun y : ℝ ↦ ENNReal.ofReal (f y) * S.indicator cD (F x, F y)) :=
    (Probability.measurable_studentTPDFReal ν).ennreal_ofReal.mul
      (hm_rhs.comp (measurable_const.prodMk hmF))
  rw [h1d, ← lintegral_const_mul _ hm_y]
  refine lintegral_congr fun y ↦ ?_
  have hfy_pos : 0 < f y := Probability.studentTPDFReal_pos hν y
  by_cases hmem : (F x, F y) ∈ S
  · simp only [indicator_of_mem hmem, cD,
      indicator_of_mem (show (x, y) ∈ Prod.map F F ⁻¹' S from hmem)]
    have hx_m := cdf_studentTMeasure_mem_Ioo hν x; have hy_m := cdf_studentTMeasure_mem_Ioo hν y
    rw [studentTCopulaDensity_of_mem ν ρ hx_m.1 hx_m.2 hy_m.1 hy_m.2,
      quantile_cdf_studentTMeasure hν x, quantile_cdf_studentTMeasure hν y,
      ← ENNReal.ofReal_mul hfy_pos.le, ← ENNReal.ofReal_mul hfx_pos.le]
    dsimp only [f]; congr 1; field_simp [hfx_pos.ne', hfy_pos.ne']
  · simp [indicator_of_notMem hmem,
      indicator_of_notMem (show (x, y) ∉ Prod.map F F ⁻¹' S from hmem)]

private lemma hasDerivAt_quantile_studentTMeasure {ν u₀ : ℝ}
    (hν : 0 < ν) (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (Probability.studentTMeasure ν).quantile
      (Probability.studentTPDFReal ν ((Probability.studentTMeasure ν).quantile u₀))⁻¹ u₀ := by
  have _ := Probability.isProbabilityMeasure_studentTMeasure hν
  have hg := (Measure.continuousOn_quantile _
    ((Probability.strictMono_cdf_studentTMeasure hν).strictMonoOn _)).continuousAt
    (Ioo_mem_nhds hu₀.1 hu₀.2)
  have hf := hasDerivAt_cdf_studentTMeasure hν ((Probability.studentTMeasure ν).quantile u₀)
  have hfg : ∀ᶠ u in 𝓝 u₀,
      cdf (Probability.studentTMeasure ν) ((Probability.studentTMeasure ν).quantile u) = u := by
    filter_upwards [Ioo_mem_nhds hu₀.1 hu₀.2] with u hu
    exact Measure.cdf_quantile _ (Probability.continuous_cdf_studentTMeasure hν) hu.1 hu.2
  exact HasDerivAt.of_local_left_inverse hg hf (Probability.studentTPDFReal_pos hν _).ne' hfg

private lemma bivariateTPDFReal_le_const_mul_studentTPDFReal {ν ρ : ℝ}
    (hν : 0 < ν) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    ∃ M > 0, ∀ x y : ℝ, bivariateTPDFReal ν ρ x y ≤ M * Probability.studentTPDFReal ν x := by
  have h1m : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  set C₂ := Real.Gamma ((ν + 2) / 2) / (Real.Gamma (ν / 2) * (ν * Real.pi) * √(1 - ρ ^ 2))
  set C₁ := Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * Real.Gamma (ν / 2))
  have hC₂ : 0 < C₂ := div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (mul_pos hν Real.pi_pos))
      (Real.sqrt_pos.mpr h1m))
  have hC₁ : 0 < C₁ := Probability.studentT_const_pos hν
  refine ⟨C₂ / C₁, div_pos hC₂ hC₁, fun x y ↦ ?_⟩
  rw [bivariateTPDFReal_of_pos hν hρ x y, Probability.studentTPDFReal_of_pos hν x]
  have hq : (1 - ρ ^ 2) * x ^ 2 ≤ x ^ 2 - 2 * ρ * x * y + y ^ 2 := by
    linarith [sq_nonneg (y - ρ * x)]
  have hdiv : x ^ 2 / ν ≤ (x ^ 2 - 2 * ρ * x * y + y ^ 2) / (ν * (1 - ρ ^ 2)) := by
    have h := div_le_div_of_nonneg_right hq (mul_pos h1m hν).le
    rwa [mul_div_mul_left _ _ h1m.ne', mul_comm (1 - ρ ^ 2) ν] at h
  have h1 : 1 ≤ 1 + x ^ 2 / ν := le_add_of_nonneg_right (by positivity)
  have hs1 : (1 + (x ^ 2 - 2 * ρ * x * y + y ^ 2) / (ν * (1 - ρ ^ 2))) ^ (-((ν + 2) / 2)) ≤
      (1 + x ^ 2 / ν) ^ (-((ν + 2) / 2)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) ((add_le_add_iff_left 1).mpr hdiv) (by linarith)
  have hs2 := Real.rpow_le_rpow_of_exponent_le h1 (by linarith : -((ν + 2) / 2) ≤ -((ν + 1) / 2))
  calc C₂ * (1 + (x ^ 2 - 2 * ρ * x * y + y ^ 2) / (ν * (1 - ρ ^ 2))) ^ (-((ν + 2) / 2))
      ≤ C₂ * (1 + x ^ 2 / ν) ^ (-((ν + 1) / 2)) :=
        mul_le_mul_of_nonneg_left (hs1.trans hs2) hC₂.le
    _ = (C₂ / C₁) * (C₁ * (1 + x ^ 2 / ν) ^ (-((ν + 1) / 2))) := by field_simp [hC₁.ne']

private lemma setIntegral_Iic_hasDerivAt {g : ℝ → ℝ} (hg_int : Integrable g volume)
    {z₀ : ℝ} (hg_cont : ContinuousAt g z₀) :
    HasDerivAt (fun z : ℝ ↦ ∫ t in Iic z, g t) (g z₀) z₀ := by
  have hconst : ∀ z : ℝ,
      ∫ t in Iic z, g t = (∫ t in Iic (0 : ℝ), g t) + ∫ t in (0 : ℝ)..z, g t := fun z ↦ by
    have hd : ∀ a b : ℝ, Disjoint (Iic a) (Ioc a b) := fun a b ↦
      disjoint_left.mpr fun t ht1 ht2 ↦ (mem_Ioc.mp ht2).1.not_ge ht1
    rcases le_total 0 z with hz | hz
    · rw [← Iic_union_Ioc_eq_Iic hz, setIntegral_union (hd 0 z) measurableSet_Ioc
        hg_int.integrableOn hg_int.integrableOn, ← intervalIntegral.integral_of_le hz]
    · have hu := setIntegral_union (hd z 0) measurableSet_Ioc
        (hg_int.integrableOn (s := Iic z)) (hg_int.integrableOn (s := Ioc z 0))
      rw [Iic_union_Ioc_eq_Iic hz] at hu; rw [intervalIntegral.integral_of_ge hz, hu]; ring
  exact ((intervalIntegral.integral_hasDerivAt_right hg_int.intervalIntegrable
    hg_int.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont).const_add
    _).congr_of_eventuallyEq (Eventually.of_forall hconst)

/-- Mixed partial derivative identity `c_{ν, ρ}(u₀, v₀) = ∂_{u₀} ∂_{v₀} C_{ν, ρ}(u₀, v₀)` on
`(0, 1)²` (`main.tex:639-640`). -/
theorem hasDerivAt_studentTCopula_mixed {ν ρ : ℝ}
    (hν : 0 < ν) (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    {u₀ v₀ : ℝ} (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun u ↦ deriv (fun v ↦ (studentTCopula ν ρ hν hρ).cdf u v) v₀)
      (studentTCopulaDensity ν ρ u₀ v₀) u₀ := by
  let _ := isProbabilityMeasure_bivariateTMeasure hν hρ
  let q := (Probability.studentTMeasure ν).quantile
  let g := bivariateTPDFReal ν ρ; let f := Probability.studentTPDFReal ν
  have hbiv_pdf := hasBivariatePDF_bivariateTMeasure hν hρ
  have hg_int : Integrable (Function.uncurry g) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hbiv_pdf.integrable_uncurry
  have hg_cont := continuous_uncurry_bivariateTPDFReal hν hρ
  obtain ⟨M, _, hM⟩ := bivariateTPDFReal_le_const_mul_studentTPDFReal hν hρ
  have hcdf_eq : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
      (studentTCopula ν ρ hν hρ).cdf u v =
        ∫ x in Iic (q u), ∫ y in Iic (q v), g x y := fun u hu v hv ↦ by
    rw [studentTCopula_eq_jointCdf_quantile hν hρ hu hv, jointCdf_def, Measure.real]
    exact hbiv_pdf.toReal_measure_le_and_le (q u) (q v)
  have hderiv_v : ∀ u ∈ Ioo (0 : ℝ) 1,
      deriv (fun v ↦ (studentTCopula ν ρ hν hρ).cdf u v) v₀ =
        (∫ x in Iic (q u), g x (q v₀)) / f (q v₀) := by
    intro u hu
    let H : ℝ → ℝ := fun y ↦ ∫ x in Iic (q u), g x y
    have hH_int : Integrable H volume := by
      let φ : ℝ × ℝ → ℝ := (Iic (q u) ×ˢ Set.univ).indicator (Function.uncurry g)
      have hφ_int : Integrable φ (volume.prod volume) :=
        hg_int.mono' ((measurable_uncurry_bivariateTPDFReal ν ρ).indicator
            (measurableSet_Iic.prod MeasurableSet.univ)).aestronglyMeasurable
          (Eventually.of_forall fun p ↦ by
            by_cases hp : p ∈ Iic (q u) ×ˢ Set.univ
            · simp only [φ, indicator_of_mem hp, Real.norm_eq_abs]
              exact (abs_of_nonneg (bivariateTPDFReal_nonneg ν ρ p.1 p.2)).le
            · simp only [φ, indicator_of_notMem hp, norm_zero]
              exact bivariateTPDFReal_nonneg ν ρ p.1 p.2)
      refine hφ_int.integral_prod_right.congr (Eventually.of_forall fun y ↦ ?_)
      dsimp only [H]; rw [← integral_indicator measurableSet_Iic]
      congr 1; ext x; by_cases hx : x ≤ q u <;> simp [φ, hx]
    have hH_cont : Continuous H := continuous_of_dominated (μ := volume.restrict (Iic (q u)))
      (fun y ↦ ((measurable_uncurry_bivariateTPDFReal ν ρ).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (fun y ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (bivariateTPDFReal_nonneg ν ρ x y)]; exact hM x y)
      ((Probability.integrable_studentTPDFReal ν).const_mul M).integrableOn
      (Eventually.of_forall fun x ↦ hg_cont.comp (continuous_const.prodMk continuous_id))
    have hcomp := HasDerivAt.comp v₀ (setIntegral_Iic_hasDerivAt hH_int hH_cont.continuousAt)
      (hasDerivAt_quantile_studentTMeasure hν hv₀)
    have hev : (fun v ↦ (studentTCopula ν ρ hν hρ).cdf u v) =ᶠ[𝓝 v₀]
        (fun v ↦ ∫ y in Iic (q v), H y) := by
      filter_upwards [Ioo_mem_nhds hv₀.1 hv₀.2] with v hv
      rw [hcdf_eq u hu v hv]
      exact integral_integral_swap (by rw [Measure.prod_restrict]; exact hg_int.integrableOn)
    rw [(hcomp.congr_of_eventuallyEq hev).deriv, div_eq_mul_inv]
  have hK_int : Integrable (fun x ↦ g x (q v₀)) volume :=
    ((Probability.integrable_studentTPDFReal ν).const_mul M).mono'
      ((measurable_uncurry_bivariateTPDFReal ν ρ).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (bivariateTPDFReal_nonneg ν ρ x (q v₀))]; exact hM x (q v₀))
  have houter := (HasDerivAt.comp u₀ (setIntegral_Iic_hasDerivAt hK_int
      (hg_cont.comp (continuous_id.prodMk continuous_const)).continuousAt)
    (hasDerivAt_quantile_studentTMeasure hν hu₀)).div_const (f (q v₀))
  refine (houter.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hu₀.1 hu₀.2)
    fun u hu ↦ hderiv_v u hu)).congr_deriv ?_
  rw [studentTCopulaDensity_of_mem ν ρ hu₀.1 hu₀.2 hv₀.1 hv₀.2]
  dsimp only [q, g, f]; field_simp [(Probability.studentTPDFReal_pos hν _).ne']

private lemma setLIntegral_withDensity_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {f : ℝ → ℝ} (hf : Measurable f)
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    {A : Set ℝ} (hA : MeasurableSet A) {k : ℝ → ℝ≥0∞} (hk : Measurable k) :
    ∫⁻ x in A, ENNReal.ofReal (f x) * k (cdf μ x) =
      ∫⁻ u in μ.quantile ⁻¹' A ∩ Ioo (0 : ℝ) 1, k u := by
  have hmF : Measurable (cdf μ) := (monotone_cdf μ).measurable
  calc ∫⁻ x in A, ENNReal.ofReal (f x) * k (cdf μ x)
      = ∫⁻ x in A, k (cdf μ x) ∂μ := by
        nth_rw 2 [hμ]
        rw [restrict_withDensity hA, lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal
          (show Measurable (fun x ↦ k (cdf μ x)) from hk.comp hmF)]; rfl
    _ = ∫⁻ u in μ.quantile ⁻¹' A, k (cdf μ (μ.quantile u))
          ∂(volume.restrict (Ioo (0 : ℝ) 1)) := by
        have h := setLIntegral_map (μ := volume.restrict (Ioo (0 : ℝ) 1))
          hA (hk.comp hmF) (Measure.measurable_quantile μ)
        rwa [Measure.map_quantile_volume_Ioo] at h
    _ = ∫⁻ u in μ.quantile ⁻¹' A ∩ Ioo (0 : ℝ) 1, k (cdf μ (μ.quantile u)) := by
        rw [Measure.restrict_restrict ((Measure.measurable_quantile μ) hA), inter_comm]
    _ = ∫⁻ u in μ.quantile ⁻¹' A ∩ Ioo (0 : ℝ) 1, k u :=
        setLIntegral_congr_fun (((Measure.measurable_quantile μ) hA).inter measurableSet_Ioo)
          fun u hu ↦ by rw [Measure.cdf_quantile_of_noAtoms μ hu.2.1 hu.2.2]

/-- **Sklar's joint density formula (`main.tex:636-637`)**: if `(U, V)` has bivariate density `c`
supported on `(0, 1)²` and `μX, μY` have Lebesgue densities `fX, fY ≥ 0`, then
`X = μX.quantile ∘ U`, `Y = μY.quantile ∘ V` has joint bivariate density
`f_{X,Y}(x, y) = c(F_X(x), F_Y(y)) f_X(x) f_Y(y)`. -/
theorem hasBivariatePDF_sklar_quantile {Ω : Type*} [MeasurableSpace Ω]
    {U V : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    {fX fY : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hfX_meas : Measurable fX) (hfX_nn : ∀ x, 0 ≤ fX x)
    (hμX : μX = volume.withDensity (fun x ↦ ENNReal.ofReal (fX x)))
    (hfY_meas : Measurable fY) (hfY_nn : ∀ y, 0 ≤ fY y)
    (hμY : μY = volume.withDensity (fun y ↦ ENNReal.ofReal (fY y)))
    (hUV : HasBivariatePDF U V P c)
    (hc_supp : ∀ u v, ¬ (u ∈ Ioo (0 : ℝ) 1 ∧ v ∈ Ioo (0 : ℝ) 1) → c u v = 0) :
    HasBivariatePDF (fun ω ↦ μX.quantile (U ω)) (fun ω ↦ μY.quantile (V ω)) P
      (fun x y ↦ c (cdf μX x) (cdf μY y) * fX x * fY y) := by
  let X : Ω → ℝ := fun ω ↦ μX.quantile (U ω); let Y : Ω → ℝ := fun ω ↦ μY.quantile (V ω)
  let g : ℝ → ℝ → ℝ := fun x y ↦ c (cdf μX x) (cdf μY y) * fX x * fY y
  let cE : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (c p.1 p.2)
  have hmX : Measurable X := (Measure.measurable_quantile μX).comp hUV.measurable_left
  have hmY : Measurable Y := (Measure.measurable_quantile μY).comp hUV.measurable_right
  have hmFY : Measurable (cdf μY) := (monotone_cdf μY).measurable
  have hmg : Measurable (Function.uncurry g) :=
    ((hUV.measurable_uncurry.comp ((monotone_cdf μX).measurable.prodMap hmFY)).mul
      (hfX_meas.comp measurable_fst)).mul (hfY_meas.comp measurable_snd)
  refine ⟨hmX, hmY, hmg, fun x y ↦ mul_nonneg (mul_nonneg (hUV.nonneg _ _) (hfX_nn x))
    (hfY_nn y), ?_⟩
  have hnullX : NullSingletonClass μX := by rw [hμX]; infer_instance
  have hnullY : NullSingletonClass μY := by rw [hμY]; infer_instance
  let π₁ : Measure (ℝ × ℝ) := P.map (fun ω ↦ (X ω, Y ω))
  let π₂ : Measure (ℝ × ℝ) := volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (g p.1 p.2))
  have hrect : ∀ {A B : Set ℝ}, MeasurableSet A → MeasurableSet B →
      π₂ (A ×ˢ B) = π₁ (A ×ˢ B) := by
    intro A B hA hB
    let A' := μX.quantile ⁻¹' A ∩ Ioo (0 : ℝ) 1; let B' := μY.quantile ⁻¹' B ∩ Ioo (0 : ℝ) 1
    have hA' : MeasurableSet A' := ((Measure.measurable_quantile μX) hA).inter measurableSet_Ioo
    have hB' : MeasurableSet B' := ((Measure.measurable_quantile μY) hB).inter measurableSet_Ioo
    have hπ₂ : π₂ (A ×ˢ B) = ∫⁻ u in A', ∫⁻ v in B', cE (u, v) := by
      have hm_ind : Measurable (fun p : ℝ × ℝ ↦
          (A ×ˢ B).indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (g p.1 p.2)) p) :=
        hmg.ennreal_ofReal.indicator (hA.prod hB)
      rw [withDensity_apply _ (hA.prod hB), ← lintegral_indicator (hA.prod hB),
        Measure.volume_eq_prod, lintegral_prod _ hm_ind.aemeasurable]
      have houter : (∫⁻ x : ℝ, ∫⁻ y : ℝ,
            (A ×ˢ B).indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (g p.1 p.2)) (x, y)) =
          ∫⁻ x in A, ENNReal.ofReal (fX x) *
            ∫⁻ y in B, ENNReal.ofReal (fY y) * cE (cdf μX x, cdf μY y) := by
        rw [← lintegral_indicator hA]; refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ A
        · simp only [indicator_of_mem hx]
          have hm_fc : Measurable (B.indicator fun y : ℝ ↦
              ENNReal.ofReal (fY y) * cE (cdf μX x, cdf μY y)) :=
            (hfY_meas.ennreal_ofReal.mul (hUV.measurable_uncurry.comp
              (measurable_const.prodMk hmFY)).ennreal_ofReal).indicator hB
          rw [← lintegral_indicator hB, ← lintegral_const_mul _ hm_fc]
          refine lintegral_congr fun y ↦ ?_
          by_cases hy : y ∈ B
          · simp only [indicator_of_mem (show (x, y) ∈ A ×ˢ B from ⟨hx, hy⟩),
              indicator_of_mem hy, g, cE]
            rw [ENNReal.ofReal_mul (mul_nonneg (hUV.nonneg _ _) (hfX_nn x)),
              ENNReal.ofReal_mul (hUV.nonneg _ _)]; ring
          · simp [hy]
        · simp [hx]
      have hinner : ∀ x : ℝ, (∫⁻ y in B, ENNReal.ofReal (fY y) * cE (cdf μX x, cdf μY y)) =
          ∫⁻ v in B', cE (cdf μX x, v) := fun x ↦ setLIntegral_withDensity_cdf hfY_meas hμY hB
        (k := fun v ↦ cE (cdf μX x, v))
        (hUV.measurable_uncurry.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
      rw [houter]; simp_rw [hinner]
      exact setLIntegral_withDensity_cdf hfX_meas hμX hA
        (Measurable.lintegral_prod_right (f := fun u v ↦ cE (u, v)) hUV.measurable_ofReal_uncurry)
    have hπ₁ : π₁ (A ×ˢ B) = ∫⁻ u in A', ∫⁻ v in B', cE (u, v) := by
      have hm_q := (Measure.measurable_quantile μX).prodMap (Measure.measurable_quantile μY)
      have hmABq : MeasurableSet ((μX.quantile ⁻¹' A) ×ˢ (μY.quantile ⁻¹' B)) :=
        ((Measure.measurable_quantile μX) hA).prod ((Measure.measurable_quantile μY) hB)
      rw [show π₁ = (P.map (fun ω ↦ (U ω, V ω))).map (Prod.map μX.quantile μY.quantile) from
          (Measure.map_map hm_q (hUV.measurable_left.prodMk hUV.measurable_right)).symm,
        Measure.map_apply hm_q (hA.prod hB),
        show Prod.map μX.quantile μY.quantile ⁻¹' (A ×ˢ B) =
          (μX.quantile ⁻¹' A) ×ˢ (μY.quantile ⁻¹' B) from rfl,
        hUV.map_eq_withDensity, withDensity_apply _ hmABq, ← lintegral_indicator hmABq]
      have hind : ((μX.quantile ⁻¹' A) ×ˢ (μY.quantile ⁻¹' B)).indicator cE =
          (A' ×ˢ B').indicator cE := by
        ext ⟨u, v⟩; by_cases h1 : u ∈ Ioo (0 : ℝ) 1 ∧ v ∈ Ioo (0 : ℝ) 1
        · by_cases huA : u ∈ μX.quantile ⁻¹' A <;> by_cases hvB : v ∈ μY.quantile ⁻¹' B <;>
            simp [A', B', h1.1, h1.2, huA, hvB]
        · have hn : (u, v) ∉ A' ×ˢ B' := fun h ↦ h1 ⟨h.1.2, h.2.2⟩
          by_cases h2 : (u, v) ∈ (μX.quantile ⁻¹' A) ×ˢ (μY.quantile ⁻¹' B) <;>
            simp [hn, h2, cE, hc_supp u v h1]
      rw [hind, Measure.volume_eq_prod,
        lintegral_prod _ (hUV.measurable_ofReal_uncurry.indicator (hA'.prod hB')).aemeasurable,
        ← lintegral_indicator hA']
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ A'
      · simp only [indicator_of_mem hu, ← lintegral_indicator hB']
        exact lintegral_congr fun v ↦ by by_cases hv : v ∈ B' <;> simp [hu, hv, cE]
      · simp [hu]
    rw [hπ₂, hπ₁]
  have _ : IsProbabilityMeasure π₁ := isProbabilityMeasure_map_of_measurable (hmX.prodMk hmY)
  have _ : IsProbabilityMeasure π₂ := ⟨by
    simpa [Set.univ_prod_univ, measure_univ] using hrect MeasurableSet.univ MeasurableSet.univ⟩
  refine (eq_of_jointCdf_eq fun x y ↦ ?_).symm
  rw [jointCdf_def, jointCdf_def, measureReal_def, measureReal_def,
    hrect measurableSet_Iic measurableSet_Iic]

/-- Sklar's joint density formula (`main.tex:636-637`) specialized to
`studentTCopulaMeasure ν ρ`. -/
theorem hasBivariatePDF_studentTCopula_quantile {ν ρ : ℝ}
    (hν : 0 < ν) (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    {fX fY : ℝ → ℝ}
    (hfX_meas : Measurable fX) (hfX_nn : ∀ x, 0 ≤ fX x)
    (hμX : μX = volume.withDensity (fun x ↦ ENNReal.ofReal (fX x)))
    (hfY_meas : Measurable fY) (hfY_nn : ∀ y, 0 ≤ fY y)
    (hμY : μY = volume.withDensity (fun y ↦ ENNReal.ofReal (fY y))) :
    HasBivariatePDF (fun p : ℝ × ℝ ↦ μX.quantile p.1) (fun p : ℝ × ℝ ↦ μY.quantile p.2)
      (studentTCopulaMeasure ν ρ)
      (fun x y ↦ studentTCopulaDensity ν ρ (cdf μX x) (cdf μY y) * fX x * fY y) := by
  let _ := isProbabilityMeasure_studentTCopulaMeasure hν hρ
  exact hasBivariatePDF_sklar_quantile hfX_meas hfX_nn hμX hfY_meas hfY_nn hμY
    (hasBivariatePDF_studentTCopulaMeasure hν hρ)
    (fun u v h ↦ studentTCopulaDensity_of_not_mem ν ρ h)

/-- Section 8.1.1 Step 2 (`main.tex:643-655`) instantiated directly for the Student-$t$ copula
measure `studentTCopulaMeasure ν ρ` and density `studentTCopulaDensity ν ρ`. -/
theorem pearsonCorr_studentTCopula_quantile {ν ρ : ℝ}
    (hν : 0 < ν) (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (hX_lp : MemLp id 2 μX) (hY_lp : MemLp id 2 μY) :
    let P := studentTCopulaMeasure ν ρ
    let X : ℝ × ℝ → ℝ := fun p ↦ μX.quantile p.1
    let Y : ℝ × ℝ → ℝ := fun p ↦ μY.quantile p.2
    (∫ p, X p ∂P) = (∫ u in Ioo 0 1, μX.quantile u) ∧
      (∫ p, Y p ∂P) = (∫ v in Ioo 0 1, μY.quantile v) ∧
      pearsonCorr X Y P =
        ((∫ u in Ioo 0 1, ∫ v in Ioo 0 1,
            μX.quantile u * μY.quantile v * studentTCopulaDensity ν ρ u v) -
            (∫ u in Ioo 0 1, μX.quantile u) * (∫ v in Ioo 0 1, μY.quantile v)) /
          (√Var[X; P] * √Var[Y; P]) := by
  let _ := isProbabilityMeasure_studentTCopulaMeasure hν hρ
  exact pearsonCorr_eq_copulaDensity_integral
    (hasBivariatePDF_studentTCopulaMeasure hν hρ)
    (fun u v h ↦ studentTCopulaDensity_of_not_mem ν ρ h)
    (fst_studentTCopulaMeasure_eq hν hρ) (snd_studentTCopulaMeasure_eq hν hρ) hX_lp hY_lp

private lemma aemeasurable_of_map_eq_volume_Ioo {Ω : Type*} [MeasurableSpace Ω]
    {U : Ω → ℝ} {P : Measure Ω} (hU : P.map U = volume.restrict (Ioo (0 : ℝ) 1)) :
    AEMeasurable U P := by
  by_contra hnot
  rcases eq_or_ne P 0 with rfl | hP
  · have h1 := hU ▸ Measure.map_zero (f := U); simp at h1
  · have h0 : (volume.restrict (Ioo (0 : ℝ) 1)) {(Classical.ofNonempty : ℝ)} = 0 :=
      le_zero_iff.mp ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton)
    have hsing := congrArg (fun m : Measure ℝ ↦ m {(Classical.ofNonempty : ℝ)})
      (hU ▸ Measure.map_of_not_aemeasurable_of_ne_zero hnot hP)
    rw [h0, Measure.dirac_apply' _ (measurableSet_singleton _)] at hsing; simp at hsing

/-- Section 8.1.1 Step 3 (`main.tex:657-659`), marginal law preservation: quantile transforms of
a pair `(U, V)` with uniform marginals on `(0, 1)` realize the target marginal laws `μX` and
`μY`. -/
theorem hasLaw_quantile_simulation {Ω : Type*} [MeasurableSpace Ω]
    {U V : Ω → ℝ} {P : Measure Ω}
    {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (hU : P.map U = volume.restrict (Ioo (0 : ℝ) 1))
    (hV : P.map V = volume.restrict (Ioo (0 : ℝ) 1)) :
    HasLaw (fun ω ↦ μX.quantile (U ω)) μX P ∧
      HasLaw (fun ω ↦ μY.quantile (V ω)) μY P := by
  have hUm := aemeasurable_of_map_eq_volume_Ioo hU
  have hVm := aemeasurable_of_map_eq_volume_Ioo hV
  refine ⟨⟨(Measure.measurable_quantile μX).comp_aemeasurable hUm, ?_⟩,
      ⟨(Measure.measurable_quantile μY).comp_aemeasurable hVm, ?_⟩⟩
  · change P.map (μX.quantile ∘ U) = μX
    rw [← (Measure.measurable_quantile μX).aemeasurable.map_map_of_aemeasurable hUm,
      hU, Measure.map_quantile_volume_Ioo]
  · change P.map (μY.quantile ∘ V) = μY
    rw [← (Measure.measurable_quantile μY).aemeasurable.map_map_of_aemeasurable hVm,
      hV, Measure.map_quantile_volume_Ioo]

private lemma cdf_volume_restrict_Ioo_of_mem {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    cdf (volume.restrict (Ioo (0 : ℝ) 1)) u = u := by
  have _ : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have hinter : Iic u ∩ Ioo (0 : ℝ) 1 = Ioc (0 : ℝ) u := by
    ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
    exact ⟨fun ⟨ht1, ht2, _⟩ ↦ ⟨ht2, ht1⟩, fun ⟨ht1, ht2⟩ ↦ ⟨ht2, ht1, ht2.trans_lt hu.2⟩⟩
  rw [cdf_eq_real, measureReal_def, Measure.restrict_apply measurableSet_Iic, hinter,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hu.1.le]

/-- Section 8.1.1 Step 3 (`main.tex:657-659`), joint distribution and copula invariance: if
`(U, V)` has uniform marginals on `(0, 1)` and copula `C = sklarCopula (P.map (U, V))`, then
`(X, Y) = (μX.quantile ∘ U, μY.quantile ∘ V)` has joint CDF `C(F_X(x), F_Y(y))` and Sklar copula
`C`. -/
theorem sklarCopula_quantile_simulation {Ω : Type*} [MeasurableSpace Ω]
    {U V : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μX] [NullSingletonClass μY]
    (hU : P.map U = volume.restrict (Ioo (0 : ℝ) 1))
    (hV : P.map V = volume.restrict (Ioo (0 : ℝ) 1)) :
    have hae : ∀ {W : Ω → ℝ},
        P.map W = volume.restrict (Ioo (0 : ℝ) 1) → AEMeasurable W P := fun {W} hW ↦ by
      by_contra hnot
      have h0 : (volume.restrict (Ioo (0 : ℝ) 1)) {(Classical.ofNonempty : ℝ)} = 0 :=
        le_zero_iff.mp ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton)
      have hc := congrArg (fun m : Measure ℝ ↦ m {(Classical.ofNonempty : ℝ)})
        (hW ▸ Measure.map_of_not_aemeasurable_of_ne_zero hnot (IsProbabilityMeasure.ne_zero P))
      rw [h0, Measure.dirac_apply' _ (measurableSet_singleton _)] at hc; simp at hc
    let πUV := P.map (fun ω ↦ (U ω, V ω))
    have hUVm : AEMeasurable (fun ω ↦ (U ω, V ω)) P := (hae hU).prodMk (hae hV)
    have hfstUV : πUV.fst = volume.restrict (Ioo (0 : ℝ) 1) := by
      dsimp only [πUV]
      rwa [Measure.fst, measurable_fst.aemeasurable.map_map_of_aemeasurable hUVm]
    have hsndUV : πUV.snd = volume.restrict (Ioo (0 : ℝ) 1) := by
      dsimp only [πUV]
      rwa [Measure.snd, measurable_snd.aemeasurable.map_map_of_aemeasurable hUVm]
    let _ : NullSingletonClass πUV.fst := by rw [hfstUV]; infer_instance
    let _ : NullSingletonClass πUV.snd := by rw [hsndUV]; infer_instance
    let C := sklarCopula πUV
    let πXY := P.map (fun ω ↦ (μX.quantile (U ω), μY.quantile (V ω)))
    have hXYm : AEMeasurable (fun ω ↦ (μX.quantile (U ω), μY.quantile (V ω))) P :=
      ((Measure.measurable_quantile μX).comp_aemeasurable (hae hU)).prodMk
        ((Measure.measurable_quantile μY).comp_aemeasurable (hae hV))
    have hfstXY : πXY.fst = μX := by
      dsimp only [πXY]; rw [Measure.fst, measurable_fst.aemeasurable.map_map_of_aemeasurable hXYm]
      exact (hasLaw_quantile_simulation (μX := μX) (μY := μY) hU hV).1.map_eq
    have hsndXY : πXY.snd = μY := by
      dsimp only [πXY]; rw [Measure.snd, measurable_snd.aemeasurable.map_map_of_aemeasurable hXYm]
      exact (hasLaw_quantile_simulation (μX := μX) (μY := μY) hU hV).2.map_eq
    let _ : NullSingletonClass πXY.fst := by rw [hfstXY]; infer_instance
    let _ : NullSingletonClass πXY.snd := by rw [hsndXY]; infer_instance
    (∀ x y : ℝ, jointCdf πXY x y = C (cdfUnit μX x) (cdfUnit μY y)) ∧ sklarCopula πXY = C := by
  intro hae πUV hUVm hfstUV hsndUV _ _ C πXY hXYm hfstXY hsndXY _ _
  have hjoint : ∀ x y : ℝ, jointCdf πXY x y = C (cdfUnit μX x) (cdfUnit μY y) := by
    intro x y
    have hq_meas := (Measure.measurable_quantile μX).prodMap (Measure.measurable_quantile μY)
    have hcomp : πXY = πUV.map (Prod.map μX.quantile μY.quantile) := by
      dsimp only [πXY, πUV]; rw [hq_meas.aemeasurable.map_map_of_aemeasurable hUVm]; rfl
    rw [jointCdf_def, hcomp, measureReal_def,
      Measure.map_apply hq_meas (measurableSet_Iic.prod measurableSet_Iic),
      sklarCopula_apply, measureReal_def]
    congr 1; refine measure_congr ?_
    have hU_ae : ∀ᵐ z : ℝ × ℝ ∂πUV, z.1 ∈ Ioo (0 : ℝ) 1 := by
      change πUV (Prod.fst ⁻¹' (Ioo (0 : ℝ) 1)ᶜ) = 0
      rw [← Measure.fst_apply measurableSet_Ioo.compl, hfstUV,
        Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]
    have hV_ae : ∀ᵐ z : ℝ × ℝ ∂πUV, z.2 ∈ Ioo (0 : ℝ) 1 := by
      change πUV (Prod.snd ⁻¹' (Ioo (0 : ℝ) 1)ᶜ) = 0
      rw [← Measure.snd_apply measurableSet_Ioo.compl, hsndUV,
        Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]
    filter_upwards [hU_ae, hV_ae] with z hz1 hz2
    simp only [mem_preimage, mem_prod, mem_Iic, coe_cdfUnit, Prod.map_fst, Prod.map_snd]
    rw [hfstUV, hsndUV, cdf_volume_restrict_Ioo_of_mem hz1, cdf_volume_restrict_Ioo_of_mem hz2,
      μX.quantile_le_iff hz1.1 hz1.2, μY.quantile_le_iff hz2.1 hz2.2]
  refine ⟨hjoint, (eq_sklarCopula_of_jointCdf_eq πXY fun x y ↦ ?_).symm⟩
  rw [hjoint x y, hfstXY, hsndXY]

/-- Section 8.1.1 Step 3 (`main.tex:657-659`) specialized directly to the Student-$t$ copula
measure `studentTCopulaMeasure ν ρ` and copula `studentTCopula ν ρ`. -/
theorem sklarCopula_studentTCopula_quantile_simulation {ν ρ : ℝ}
    (hν : 0 < ν) (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μX] [NullSingletonClass μY] :
    let P := studentTCopulaMeasure ν ρ
    let _ : IsProbabilityMeasure P := isProbabilityMeasure_studentTCopulaMeasure hν hρ
    let πXY := P.map (fun p : ℝ × ℝ ↦ (μX.quantile p.1, μY.quantile p.2))
    have hfstXY : πXY.fst = μX := by
      dsimp only [πXY]; rw [Measure.fst, Measure.map_map measurable_fst (by
        exact ((Measure.measurable_quantile μX).comp measurable_fst).prodMk
          ((Measure.measurable_quantile μY).comp measurable_snd))]
      exact (hasLaw_quantile_simulation (μX := μX) (μY := μY)
        (fst_studentTCopulaMeasure_eq hν hρ) (snd_studentTCopulaMeasure_eq hν hρ)).1.map_eq
    have hsndXY : πXY.snd = μY := by
      dsimp only [πXY]; rw [Measure.snd, Measure.map_map measurable_snd (by
        exact ((Measure.measurable_quantile μX).comp measurable_fst).prodMk
          ((Measure.measurable_quantile μY).comp measurable_snd))]
      exact (hasLaw_quantile_simulation (μX := μX) (μY := μY)
        (fst_studentTCopulaMeasure_eq hν hρ) (snd_studentTCopulaMeasure_eq hν hρ)).2.map_eq
    let _ : NullSingletonClass πXY.fst := by rw [hfstXY]; infer_instance
    let _ : NullSingletonClass πXY.snd := by rw [hsndXY]; infer_instance
    HasLaw (fun p : ℝ × ℝ ↦ μX.quantile p.1) μX P ∧
      HasLaw (fun p : ℝ × ℝ ↦ μY.quantile p.2) μY P ∧
      (∀ x y : ℝ, jointCdf πXY x y =
        studentTCopula ν ρ hν hρ (cdfUnit μX x) (cdfUnit μY y)) ∧
      sklarCopula πXY = studentTCopula ν ρ hν hρ := by
  let _ := isProbabilityMeasure_studentTCopulaMeasure hν hρ
  have hsim := sklarCopula_quantile_simulation (μX := μX) (μY := μY)
    (fst_studentTCopulaMeasure_eq hν hρ) (snd_studentTCopulaMeasure_eq hν hρ)
  have hlaw := hasLaw_quantile_simulation (μX := μX) (μY := μY)
    (fst_studentTCopulaMeasure_eq hν hρ) (snd_studentTCopulaMeasure_eq hν hρ)
  have hid : (studentTCopulaMeasure ν ρ).map (fun p : ℝ × ℝ ↦ (p.1, p.2)) =
      studentTCopulaMeasure ν ρ := by
    rw [show (fun p : ℝ × ℝ ↦ (p.1, p.2)) = id from rfl, Measure.map_id]
  have hC : ∀ (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
      [NullSingletonClass π.fst] [NullSingletonClass π.snd],
      π = studentTCopulaMeasure ν ρ → sklarCopula π = studentTCopula ν ρ hν hρ := by
    rintro π _ _ _ rfl; exact sklarCopula_studentTCopulaMeasure hν hρ
  have hC_map := @hC ((studentTCopulaMeasure ν ρ).map (fun p : ℝ × ℝ ↦ (p.1, p.2)))
    (by rw [hid]; exact isProbabilityMeasure_studentTCopulaMeasure hν hρ)
    (by rw [hid]; exact nullSingletonClass_fst_studentTCopulaMeasure hν hρ)
    (by rw [hid]; exact nullSingletonClass_snd_studentTCopulaMeasure hν hρ) hid
  refine ⟨hlaw.1, hlaw.2, ?_, ?_⟩
  · intro x y; have h1 := hsim.1 x y; rwa [hC_map] at h1
  · have h2 := hsim.2; rwa [hC_map] at h2

end StudentTCopula

end Papers.arxiv_2511_15769
