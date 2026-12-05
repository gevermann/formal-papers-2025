module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Nino G. Tinio, Mokhtar Z. Alaya, Salim
   Bouzebda, "Bounds in Wasserstein Distance for Locally Stationary Functional Time Series",
   arXiv:2504.06453 (v1), https://arxiv.org/abs/2504.06453. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06453.BernsteinBlocking
public import Papers.arxiv_2504_06453.DenominatorOp
public import Papers.arxiv_2504_06453.FunctionalModel

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement

/-!
# Wasserstein Convergence Rates, Conditional Mean Bounds, and $L^2([0, 1])$ Instantiations

Establishes joint measurability of the Nadaraya–Watson empirical conditional CDF and Wasserstein
distances, Minkowski's integral inequality, the uniform $L^2$, $L^1$, $W_r^r$, conditional-mean, and
fractal-bandwidth Wasserstein convergence rates for locally stationary functional time series, and
unconditional instantiations on `FnModelSpace` under standard Lean axioms.

## Main declarations

* `measurable_cdf_nwCondMeasure_uncurry`, `measurable_wassersteinDist_nwCondMeasure`,
  `eLpNorm_wassersteinDistOne_le_integral_eLpNorm_cdf_sub`,
  `abs_nwMean_sub_condKernelMean_le_wassersteinDistOne`.
* `hasVolumetricSmallBall_of_rpow`, `eventually_l2Norm_wassersteinDistOne_le`,
  `eventually_expected_wassersteinDistOne_le`,
  `eventually_expected_wassersteinDistOne_le_of_additive`,
  `isUniformBigOInProbability_wassersteinDistOne`, `eventually_expected_wassersteinDist_rpow_le`,
  `eventually_expected_abs_nwMean_sub_le`, `eventually_expected_wassersteinDistOne_fractal_le`.
* `eventually_integral_fnModel_nwZ_sq_le`, `eventually_expected_fnModel_wassersteinDistOne_le`,
  `isUniformBigOInProbability_fnModel_wassersteinDistOne`,
  `eventually_expected_fnModel_wassersteinDist_rpow_le`,
  `eventually_l2Norm_fnModel_wassersteinDistOne_le`, `eventually_expected_fnModel_nwMean_sub_le`,
  `eventually_expected_fnModel_wassersteinDistOne_fractal_le`.

## Source correspondence

Corresponds to `wasslsfts.tex` (`arXiv:2504.06453v1`), Section 3.2
(Theorem 1 `\label{Theorem: convergence of EW1}`, Corollary 1 `\label{Remark: bound EW_s-s}`,
Corollary 2 `\label{corollary: convergence of the 2nd moment}`, Eq. (12)
`\label{eqn: minkowski's inequality}`, Proposition 1 `\label{prop: |mhat-m| leq W1}`, Proposition 2
`\label{corollary: convergence of EW1 chosen h}`, L382–441) and Appendix B, Subsections B.1–B.5
(`\label{appendix: proof of convergence of EW1}`–L945).

## Formalization notes

In `wasslsfts.tex` (`arXiv:2504.06453v1`), Theorem 1, Corollary 2, and Propositions 1–2 (L386–438,
L846–935) omit Corollary 1's bounded-response condition `|Y_{t,T}| ≤ M` (L399) and Ferraty–Vieu's
volumetric small-ball condition (`HasVolumetricSmallBall`, automatic for Proposition 2's power-law
`φ(u) = u^{τ_0}`), while L870 applies Cauchy–Schwarz to `𝔼[J_{t,T}^{-2}]` where `J_{t,T}` can hit
`0`; splitting on `{c₀ / 8 ≤ nwJ}` vs `{nwJ < c₀ / 8}` yields deterministic moment and `O_P` rates,
and L433 vs L941's two-sided fractal rate `c_h T^{-ξ} ≤ h_T ≤ C_h T^{-ξ}` is made explicit
(`README.md#formalization-notes`).
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2504_06453

/-! ### 1. Measurability, `MemLp`, and Minkowski's Integral Inequality -/

section MeasurabilityAndMinkowski
variable {ℋ : Type*} [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]

/-- Measurability of `nwDenomSum` for measurable spatial kernel `K₂` and covariates `X a`. -/
theorem measurable_nwDenomSum {Ω₀ : Type*} [MeasurableSpace Ω₀] (K₁ : ℝ → ℝ) {K₂ : ℝ → ℝ}
    (hK₂_meas : Measurable K₂) (h : ℝ) {T : ℕ} {X : Fin T → Ω₀ → ℋ}
    (hX : ∀ a : Fin T, Measurable (X a)) (u : ℝ) (x : ℋ) :
    Measurable fun ω ↦ nwDenomSum K₁ K₂ h (fun a ↦ X a ω) u x := by
  simp_rw [nwDenomSum_def, scaledKernel_apply]
  exact Finset.measurable_sum Finset.univ fun a _ ↦ measurable_const.mul
    (hK₂_meas.comp (((continuous_const.dist continuous_id).measurable.comp (hX a)).div_const h))
/-- Measurability of `nwWeight ... a` for measurable spatial kernel `K₂` and covariates `X a`. -/
theorem measurable_nwWeight {Ω₀ : Type*} [MeasurableSpace Ω₀] (K₁ : ℝ → ℝ) {K₂ : ℝ → ℝ}
    (hK₂_meas : Measurable K₂) (h : ℝ) {T : ℕ} {X : Fin T → Ω₀ → ℋ}
    (hX : ∀ a : Fin T, Measurable (X a)) (u : ℝ) (x : ℋ) (a : Fin T) :
    Measurable fun ω ↦ nwWeight K₁ K₂ h (fun a' ↦ X a' ω) u x a := by
  simp_rw [nwWeight_def, scaledKernel_apply]
  have hm : Measurable fun ω ↦ K₂ (dist x (X a ω) / h) := hK₂_meas.comp
    (((continuous_const.dist continuous_id).measurable.comp (hX a)).div_const h)
  exact (measurable_const.mul hm).div (measurable_nwDenomSum K₁ hK₂_meas h hX u x)
private lemma finset_sum_measure_apply_local {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (m : ι → Measure α) (A : Set α) : (∑ i ∈ s, m i) A = ∑ i ∈ s, m i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]
/-- Joint Borel measurability of `(ω, y) ↦ cdf (nwCondMeasure K₁ K₂ h (X · ω) (Y · ω) u x) y`. -/
theorem measurable_cdf_nwCondMeasure_uncurry {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {K₁ K₂ : ℝ → ℝ} (hK₁ : ∀ v, 0 ≤ K₁ v) (hK₂ : ∀ v, 0 ≤ K₂ v) (hK₂_meas : Measurable K₂)
    (h : ℝ) {T : ℕ} {X : Fin T → Ω₀ → ℋ} (hX : ∀ a : Fin T, Measurable (X a))
    {Y : Fin T → Ω₀ → ℝ} (hY : ∀ a : Fin T, Measurable (Y a)) (u : ℝ) (x : ℋ) :
    Measurable fun p : Ω₀ × ℝ ↦
      cdf (nwCondMeasure K₁ K₂ h (fun a ↦ X a p.1) (fun a ↦ Y a p.1) u x) p.2 := by
  let S : Set (Ω₀ × ℝ) := {p : Ω₀ × ℝ | 0 < nwDenomSum K₁ K₂ h (fun a ↦ X a p.1) u x}
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    ((measurable_nwDenomSum K₁ hK₂_meas h hX u x).comp measurable_fst)
  let E : Fin T → Set (Ω₀ × ℝ) := fun a ↦ {p : Ω₀ × ℝ | Y a p.1 ≤ p.2}
  let f₁ : Ω₀ × ℝ → ℝ := fun p ↦ ∑ a : Fin T,
    nwWeight K₁ K₂ h (fun a' ↦ X a' p.1) u x a * (E a).indicator (fun _ ↦ (1 : ℝ)) p
  have hf₁ : Measurable f₁ := Finset.measurable_sum Finset.univ fun a _ ↦
    ((measurable_nwWeight K₁ hK₂_meas h hX u x a).comp measurable_fst).mul
      (measurable_const.indicator (measurableSet_le ((hY a).comp measurable_fst) measurable_snd))
  have hf₂ : Measurable fun p : Ω₀ × ℝ ↦ cdf (Measure.dirac (0 : ℝ)) p.2 :=
    (monotone_cdf (Measure.dirac (0 : ℝ))).measurable.comp measurable_snd
  suffices hEq : (fun p : Ω₀ × ℝ ↦
      cdf (nwCondMeasure K₁ K₂ h (fun a ↦ X a p.1) (fun a ↦ Y a p.1) u x) p.2) =
      S.indicator f₁ + Sᶜ.indicator (fun p : Ω₀ × ℝ ↦ cdf (Measure.dirac (0 : ℝ)) p.2) by
    rw [hEq]; exact (hf₁.indicator hS).add (hf₂.indicator hS.compl)
  ext p; rw [Pi.add_apply]; by_cases hp : p ∈ S
  · rw [Set.indicator_of_mem hp, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hp), add_zero,
      cdf_eq_real, Measure.real, nwCondMeasure_of_pos hK₁ hK₂ (fun a ↦ Y a p.1) hp,
      finset_sum_measure_apply_local]
    simp only [smul_apply, smul_eq_mul, f₁]
    rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (nwWeight_nonneg hK₁ hK₂ h (fun a' ↦ X a' p.1)
      u x a), Measure.dirac_apply' _ measurableSet_Iic]
    by_cases hya : Y a p.1 ≤ p.2
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hya), Pi.one_apply, ENNReal.toReal_one,
        Set.indicator_of_mem (show p ∈ E a from hya)]
    · rw [Set.indicator_of_notMem (mt Set.mem_Iic.mp hya), ENNReal.toReal_zero,
        Set.indicator_of_notMem (show p ∉ E a from hya)]
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_mem (Set.mem_compl hp), zero_add]
    exact congrArg (fun ν : Measure ℝ ↦ cdf ν p.2)
      (nwCondMeasure_of_nonpos K₁ K₂ h (fun a ↦ X a p.1) (fun a ↦ Y a p.1) u x (not_lt.mp hp))
private lemma comp_prodMk_right_eq {Ω₀ α β : Type*} (C : α → ℝ → β) (M : Ω₀ → α) (y : ℝ) :
    (fun ω : Ω₀ ↦ C (M ω) y) = (fun p : Ω₀ × ℝ ↦ C (M p.1) p.2) ∘ fun ω : Ω₀ ↦ (ω, y) := rfl
/-- Point-evaluation measurability of `ω ↦ cdf (nwCondMeasure K₁ K₂ h (X · ω) (Y · ω) u x) y`. -/
theorem measurable_cdf_nwCondMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {K₁ K₂ : ℝ → ℝ} (hK₁ : ∀ v, 0 ≤ K₁ v) (hK₂ : ∀ v, 0 ≤ K₂ v) (hK₂_meas : Measurable K₂)
    (h : ℝ) {T : ℕ} {X : Fin T → Ω₀ → ℋ} (hX : ∀ a : Fin T, Measurable (X a))
    {Y : Fin T → Ω₀ → ℝ} (hY : ∀ a : Fin T, Measurable (Y a)) (u : ℝ) (x : ℋ) (y : ℝ) :
    Measurable fun ω : Ω₀ ↦
      cdf (nwCondMeasure K₁ K₂ h (fun a ↦ X a ω) (fun a ↦ Y a ω) u x) y := by
  rw [comp_prodMk_right_eq (fun ν t ↦ cdf ν t)
    (fun ω ↦ nwCondMeasure K₁ K₂ h (fun a ↦ X a ω) (fun a ↦ Y a ω) u x) y]
  exact (measurable_cdf_nwCondMeasure_uncurry hK₁ hK₂ hK₂_meas h hX hY u x).comp
    measurable_prodMk_right
private lemma measurable_quantile_of_measurable_cdf {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (μ : Ω₀ → Measure ℝ) (hcdf : ∀ t : ℝ, Measurable fun ω ↦ cdf (μ ω) t) :
    Measurable ({q : Ω₀ × ℝ | q.2 ∈ Set.Ioo (0 : ℝ) 1}.indicator
      fun q : Ω₀ × ℝ ↦ (μ q.1).quantile q.2) := by
  apply measurable_of_Iic; intro t
  let A : Set (Ω₀ × ℝ) := {q : Ω₀ × ℝ | q.2 ∈ Set.Ioo (0 : ℝ) 1}
  have hA : MeasurableSet A := measurable_snd measurableSet_Ioo
  suffices (A.indicator (fun q : Ω₀ × ℝ ↦ (μ q.1).quantile q.2) ⁻¹' Set.Iic t) =
      (A ∩ {q | q.2 ≤ cdf (μ q.1) t}) ∪ (Aᶜ ∩ {q | (0 : ℝ) ≤ t}) by
    rw [this]; exact (hA.inter (measurableSet_le measurable_snd ((hcdf t).comp
      measurable_fst))).union (hA.compl.inter (measurableSet_le measurable_const measurable_const))
  ext q; by_cases hq : q ∈ A
  · have hq' : q.2 ∈ Set.Ioo (0 : ℝ) 1 := hq
    simp only [Set.mem_preimage, Set.mem_Iic, Set.indicator_of_mem hq, Set.mem_union,
      Set.mem_inter_iff, Set.mem_compl_iff, hq, not_true_eq_false, false_and, or_false,
      true_and, Set.mem_ofPred_eq]
    exact Measure.quantile_le_iff (μ q.1) hq'.1 hq'.2
  · simp [hq]
/-- Measurability of `ω ↦ wassersteinDist r (nwCondMeasure K₁ K₂ h (X · ω) (Y · ω) u x) ν` for
every `1 ≤ r` and probability measure `ν` on `ℝ`, without any boundedness restriction on `Y`. -/
theorem measurable_wassersteinDist_nwCondMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {K₁ K₂ : ℝ → ℝ} (hK₁ : ∀ v, 0 ≤ K₁ v) (hK₂ : ∀ v, 0 ≤ K₂ v) (hK₂_meas : Measurable K₂)
    (h : ℝ) {T : ℕ} {X : Fin T → Ω₀ → ℋ} (hX : ∀ a : Fin T, Measurable (X a))
    {Y : Fin T → Ω₀ → ℝ} (hY : ∀ a : Fin T, Measurable (Y a)) (u : ℝ) (x : ℋ)
    {r : ℝ} (hr : 1 ≤ r) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Measurable fun ω : Ω₀ ↦
      wassersteinDist r (nwCondMeasure K₁ K₂ h (fun a ↦ X a ω) (fun a ↦ Y a ω) u x) ν := by
  let μhat : Ω₀ → Measure ℝ := fun ω ↦ nwCondMeasure K₁ K₂ h (fun a ↦ X a ω) (fun a ↦ Y a ω) u x
  let A : Set (Ω₀ × ℝ) := {q : Ω₀ × ℝ | q.2 ∈ Set.Ioo (0 : ℝ) 1}
  let qhat : Ω₀ × ℝ → ℝ := A.indicator fun q ↦ (μhat q.1).quantile q.2
  have hqhat := measurable_quantile_of_measurable_cdf μhat
    (measurable_cdf_nwCondMeasure hK₁ hK₂ hK₂_meas h hX hY u x)
  have hlint : Measurable fun ω : Ω₀ ↦
      ∫⁻ z in Set.Ioo (0 : ℝ) 1, ‖qhat (ω, z) - ν.quantile z‖ₑ ^ r :=
    (((hqhat.sub ((Measure.measurable_quantile ν).comp measurable_snd)).eNorm).pow_const
      r).lintegral_prod_right'
  suffices hEq : (fun ω : Ω₀ ↦ wassersteinDist r (μhat ω) ν) = fun ω : Ω₀ ↦
      ((∫⁻ z in Set.Ioo (0 : ℝ) 1, ‖qhat (ω, z) - ν.quantile z‖ₑ ^ r) ^ (1 / r)).toReal by
    rw [hEq]; exact (hlint.pow_const (1 / r)).ennreal_toReal
  ext ω; rw [wassersteinDist_def, TauCeti.wassersteinEDist_eq_lintegral_rpow_enorm_quantile_sub
    (by simpa using ENNReal.ofReal_le_ofReal hr) ENNReal.ofReal_ne_top (μhat ω) ν,
    ENNReal.toReal_ofReal (zero_le_one.trans hr)]
  congr 2; refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun z hz ↦ ?_)
  have hm : (ω, z) ∈ A := hz; simp only [qhat, Set.indicator_of_mem hm]
/-- Measurability of `ω ↦ wassersteinDistOne (nwCondMeasure K₁ K₂ h (X · ω) (Y · ω) u x) ν`. -/
theorem measurable_wassersteinDistOne_nwCondMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {K₁ K₂ : ℝ → ℝ} (hK₁ : ∀ v, 0 ≤ K₁ v) (hK₂ : ∀ v, 0 ≤ K₂ v) (hK₂_meas : Measurable K₂)
    (h : ℝ) {T : ℕ} {X : Fin T → Ω₀ → ℋ} (hX : ∀ a : Fin T, Measurable (X a))
    {Y : Fin T → Ω₀ → ℝ} (hY : ∀ a : Fin T, Measurable (Y a)) (u : ℝ) (x : ℋ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Measurable fun ω : Ω₀ ↦
      wassersteinDistOne (nwCondMeasure K₁ K₂ h (fun a ↦ X a ω) (fun a ↦ Y a ω) u x) ν := by
  simpa only [wassersteinDist_one_eq] using
    measurable_wassersteinDist_nwCondMeasure hK₁ hK₂ hK₂_meas h hX hY u x le_rfl ν
/-- `ω ↦ wassersteinDistOne (nwCondMeasure ...) ν` belongs to `L^q(μ₀)` under bounded responses. -/
theorem memLp_wassersteinDistOne_nwCondMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ₀ : Measure Ω₀} [IsFiniteMeasure μ₀] {K₁ K₂ : ℝ → ℝ} (hK₁ : ∀ v, 0 ≤ K₁ v)
    (hK₂ : ∀ v, 0 ≤ K₂ v) (hK₂_meas : Measurable K₂) (h : ℝ) {T : ℕ}
    {X : Fin T → Ω₀ → ℋ} (hX : ∀ a : Fin T, Measurable (X a))
    {Y : Fin T → Ω₀ → ℝ} (hY : ∀ a : Fin T, Measurable (Y a))
    {M : ℝ} (hM : 0 ≤ M) (hY_bound : ∀ a : Fin T, ∀ᵐ ω ∂μ₀, |Y a ω| ≤ M) (u : ℝ) (x : ℋ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν_supp : ν (Set.Icc (-M) M) = 1) (q : ℝ≥0∞) :
    MemLp (fun ω ↦
      wassersteinDistOne (nwCondMeasure K₁ K₂ h (fun a ↦ X a ω) (fun a ↦ Y a ω) u x) ν) q μ₀ :=
  MemLp.of_bound (measurable_wassersteinDistOne_nwCondMeasure hK₁ hK₂ hK₂_meas h hX hY u x
    ν).aestronglyMeasurable (2 * M) ((ae_all_iff.mpr hY_bound).mono fun ω hω ↦
      (Real.norm_of_nonneg (wassersteinDistOne_nonneg _ _)).trans_le
        (wassersteinDistOne_le_two_mul_of_support_Icc hM
          (nwCondMeasure_Icc_eq_one K₁ K₂ h (fun a ↦ X a ω) hM hω u x) hν_supp))
/-- `ω ↦ (wassersteinDist r (nwCondMeasure ...) ν) ^ r` is integrable for all `1 ≤ r`. -/
theorem integrable_wassersteinDist_rpow_nwCondMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ₀ : Measure Ω₀} [IsFiniteMeasure μ₀] {K₁ K₂ : ℝ → ℝ} (hK₁ : ∀ v, 0 ≤ K₁ v)
    (hK₂ : ∀ v, 0 ≤ K₂ v) (hK₂_meas : Measurable K₂) (h : ℝ) {T : ℕ}
    {X : Fin T → Ω₀ → ℋ} (hX : ∀ a : Fin T, Measurable (X a))
    {Y : Fin T → Ω₀ → ℝ} (hY : ∀ a : Fin T, Measurable (Y a))
    {M : ℝ} (hM : 0 ≤ M) (hY_bound : ∀ a : Fin T, ∀ᵐ ω ∂μ₀, |Y a ω| ≤ M) (u : ℝ) (x : ℋ)
    {r : ℝ} (hr : 1 ≤ r) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_supp : ν (Set.Icc (-M) M) = 1) :
    Integrable (fun ω ↦
      (wassersteinDist r (nwCondMeasure K₁ K₂ h (fun a ↦ X a ω) (fun a ↦ Y a ω) u x) ν) ^ r)
      μ₀ := by
  have hm :=
    (measurable_wassersteinDist_nwCondMeasure hK₁ hK₂ hK₂_meas h hX hY u x hr ν).pow_const r
  refine (MemLp.of_bound hm.aestronglyMeasurable ((2 * M) ^ (r - 1) * (2 * M))
    ((ae_all_iff.mpr hY_bound).mono fun ω hω ↦ ?_)).integrable le_rfl
  have hsupp := nwCondMeasure_Icc_eq_one K₁ K₂ h (fun a ↦ X a ω) hM hω u x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (wassersteinDist_nonneg _ _ _) r)]
  exact (wassersteinDist_rpow_le_of_support_Icc hM hr hsupp hν_supp).2.trans
    (mul_le_mul_of_nonneg_left (wassersteinDistOne_le_two_mul_of_support_Icc hM hsupp hν_supp)
      (Real.rpow_nonneg (by positivity) _))
/-- Extended-real Minkowski integral inequality for `1`-Wasserstein empirical CDF error (`1 ≤ r`).
-/
theorem eLpNorm_wassersteinDistOne_le_lintegral_eLpNorm_cdf_sub
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [SFinite μ₀]
    {K₁ K₂ : ℝ → ℝ} (hK₁ : ∀ v, 0 ≤ K₁ v) (hK₂ : ∀ v, 0 ≤ K₂ v) (hK₂_meas : Measurable K₂)
    (h : ℝ) {T : ℕ} {X : Fin T → Ω₀ → ℋ} (hX : ∀ a : Fin T, Measurable (X a))
    {Y : Fin T → Ω₀ → ℝ} (hY : ∀ a : Fin T, Measurable (Y a)) (u : ℝ) (x : ℋ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {r : ℝ} (hr : 1 ≤ r) :
    eLpNorm (fun ω ↦
        wassersteinDistOne (nwCondMeasure K₁ K₂ h (fun a ↦ X a ω) (fun a ↦ Y a ω) u x) ν)
        (ENNReal.ofReal r) μ₀ ≤
      ∫⁻ y : ℝ, eLpNorm (fun ω ↦
        cdf (nwCondMeasure K₁ K₂ h (fun a ↦ X a ω) (fun a ↦ Y a ω) u x) y - cdf ν y)
        (ENNReal.ofReal r) μ₀ := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
  let μhat : Ω₀ → Measure ℝ := fun ω ↦ nwCondMeasure K₁ K₂ h (fun a ↦ X a ω) (fun a ↦ Y a ω) u x
  let f : Ω₀ → ℝ → ℝ≥0∞ := fun ω y ↦ ‖cdf (μhat ω) y - cdf ν y‖ₑ
  have hf_meas : Measurable (Function.uncurry f) :=
    ((measurable_cdf_nwCondMeasure_uncurry hK₁ hK₂ hK₂_meas h hX hY u x).sub
      ((monotone_cdf ν).measurable.comp measurable_snd)).eNorm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
    (measurable_wassersteinDistOne_nwCondMeasure hK₁ hK₂ hK₂_meas h hX hY u x
      ν).aestronglyMeasurable, ENNReal.toReal_ofReal hr_pos.le]
  have hpt : ∀ ω : Ω₀, ‖wassersteinDistOne (μhat ω) ν‖ₑ ^ r ≤ (∫⁻ y : ℝ, f ω y) ^ r := fun ω ↦ by
    refine ENNReal.rpow_le_rpow ?_ hr_pos.le
    rw [Real.eNorm_of_nonneg (wassersteinDistOne_nonneg _ _), wassersteinDistOne_def,
      ← TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub (μhat ω) ν]
    exact ENNReal.ofReal_toReal_le
  refine (ENNReal.rpow_le_rpow (lintegral_mono hpt) (by positivity)).trans
    ((TauCeti.lintegral_Lp_lintegral_le (μ := μ₀) (ν := (volume : Measure ℝ))
      hf_meas.aemeasurable hr).trans_eq (lintegral_congr fun y ↦ ?_))
  have hfy : Measurable fun ω : Ω₀ ↦ cdf (μhat ω) y - cdf ν y :=
    (measurable_cdf_nwCondMeasure hK₁ hK₂ hK₂_meas h hX hY u x y).sub measurable_const
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hfy.aestronglyMeasurable,
    ENNReal.toReal_ofReal hr_pos.le]
omit [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ] in
private lemma eLpNorm_cdf_nwCondMeasure_sub_eq_zero_of_notMem_Icc
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} (K₁ K₂ : ℝ → ℝ) (h : ℝ) {T : ℕ}
    (X : Fin T → Ω₀ → ℋ) {Y : Fin T → Ω₀ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hY_bound : ∀ a : Fin T, ∀ᵐ ω ∂μ₀, |Y a ω| ≤ M) (u : ℝ) (x : ℋ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν_supp : ν (Set.Icc (-M) M) = 1)
    (p : ℝ≥0∞) {y : ℝ} (hy : y ∉ Set.Icc (-M) M) :
    eLpNorm (fun ω ↦
      cdf (nwCondMeasure K₁ K₂ h (fun a ↦ X a ω) (fun a ↦ Y a ω) u x) y - cdf ν y) p μ₀ = 0 := by
  refine eLpNorm_eq_zero_of_ae_zero ((ae_all_iff.mpr hY_bound).mono fun ω hω ↦ ?_)
  have hsupp := nwCondMeasure_Icc_eq_one K₁ K₂ h (fun a ↦ X a ω) hM hω u x
  rcases lt_or_ge y (-M) with hlt | hge
  · simp [cdf_eq_zero_of_lt_neg_of_Icc_eq_one hsupp hlt,
      cdf_eq_zero_of_lt_neg_of_Icc_eq_one hν_supp hlt]
  · have hgt : M < y := lt_of_not_ge fun hle ↦ hy ⟨hge, hle⟩
    simp [cdf_eq_one_of_le_of_Icc_eq_one hsupp hgt.le,
      cdf_eq_one_of_le_of_Icc_eq_one hν_supp hgt.le]
/-- Real-valued Minkowski integral inequality for `1`-Wasserstein empirical CDF error over `ℝ`
across all `1 ≤ r` when `|Y a ω| ≤ M` a.e. (`0 ≤ M`) and `ν ([-M, M]) = 1`. -/
theorem eLpNorm_wassersteinDistOne_le_integral_eLpNorm_cdf_sub
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsFiniteMeasure μ₀]
    {K₁ K₂ : ℝ → ℝ} (hK₁ : ∀ v, 0 ≤ K₁ v) (hK₂ : ∀ v, 0 ≤ K₂ v) (hK₂_meas : Measurable K₂)
    (h : ℝ) {T : ℕ} {X : Fin T → Ω₀ → ℋ} (hX : ∀ a : Fin T, Measurable (X a))
    {Y : Fin T → Ω₀ → ℝ} (hY : ∀ a : Fin T, Measurable (Y a))
    {M : ℝ} (hM : 0 ≤ M) (hY_bound : ∀ a : Fin T, ∀ᵐ ω ∂μ₀, |Y a ω| ≤ M)
    (u : ℝ) (x : ℋ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_supp : ν (Set.Icc (-M) M) = 1) {r : ℝ} (hr : 1 ≤ r) :
    Integrable (fun y : ℝ ↦ (eLpNorm (fun ω ↦
        cdf (nwCondMeasure K₁ K₂ h (fun a ↦ X a ω) (fun a ↦ Y a ω) u x) y - cdf ν y)
        (ENNReal.ofReal r) μ₀).toReal) volume ∧
      (eLpNorm (fun ω ↦
          wassersteinDistOne (nwCondMeasure K₁ K₂ h (fun a ↦ X a ω) (fun a ↦ Y a ω) u x) ν)
          (ENNReal.ofReal r) μ₀).toReal ≤
        ∫ y : ℝ, (eLpNorm (fun ω ↦
          cdf (nwCondMeasure K₁ K₂ h (fun a ↦ X a ω) (fun a ↦ Y a ω) u x) y - cdf ν y)
          (ENNReal.ofReal r) μ₀).toReal := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
  let μhat : Ω₀ → Measure ℝ := fun ω ↦ nwCondMeasure K₁ K₂ h (fun a ↦ X a ω) (fun a ↦ Y a ω) u x
  let E : ℝ → ℝ≥0∞ := fun y ↦ eLpNorm (fun ω ↦ cdf (μhat ω) y - cdf ν y) (ENNReal.ofReal r) μ₀
  have hfy : ∀ y : ℝ, Measurable fun ω : Ω₀ ↦ cdf (μhat ω) y - cdf ν y := fun y ↦
    (measurable_cdf_nwCondMeasure hK₁ hK₂ hK₂_meas h hX hY u x y).sub measurable_const
  have hE_meas : Measurable E := by
    have hf : Measurable fun p : Ω₀ × ℝ ↦ ‖cdf (μhat p.1) p.2 - cdf ν p.2‖ₑ ^ r :=
      (((measurable_cdf_nwCondMeasure_uncurry hK₁ hK₂ hK₂_meas h hX hY u x).sub
        ((monotone_cdf ν).measurable.comp measurable_snd)).eNorm).pow_const r
    have hE_eq : E = fun y : ℝ ↦ (∫⁻ ω : Ω₀, ‖cdf (μhat ω) y - cdf ν y‖ₑ ^ r ∂μ₀) ^ (1 / r) :=
      funext fun y ↦ by
        dsimp only [E]; rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
          (hfy y).aestronglyMeasurable, ENNReal.toReal_ofReal hr_pos.le]
    rw [hE_eq]; exact hf.lintegral_prod_left'.pow_const (1 / r)
  let B : ℝ≥0∞ := (μ₀ Set.univ) ^ (1 / r)
  have hB_fin : B ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ₀ _)
  have hE_le : ∀ y : ℝ, E y ≤ B := fun y ↦ by
    simpa [B, ENNReal.toReal_ofReal hr_pos.le] using eLpNorm_le_of_ae_bound (μ := μ₀)
      (p := ENNReal.ofReal r) (hfy y).aestronglyMeasurable (C := 1) (Eventually.of_forall fun ω ↦
        (Real.norm_eq_abs _).trans_le (abs_le.mpr
          ⟨by linarith [cdf_nonneg (μhat ω) y, cdf_le_one ν y],
            by linarith [cdf_le_one (μhat ω) y, cdf_nonneg ν y]⟩))
  have hg_int : Integrable (fun y ↦ (E y).toReal) volume := by
    refine ((integrableOn_const (C := B.toReal) (s := Set.Icc (-M) M) (μ := volume)
      measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc).mono'
      hE_meas.ennreal_toReal.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    by_cases hy : y ∈ Set.Icc (-M) M
    · rw [Set.indicator_of_mem hy]; exact ENNReal.toReal_mono hB_fin (hE_le y)
    · rw [Set.indicator_of_notMem hy]; dsimp only [E, μhat]
      rw [eLpNorm_cdf_nwCondMeasure_sub_eq_zero_of_notMem_Icc K₁ K₂ h X hM hY_bound u x
        hν_supp (ENNReal.ofReal r) hy]; simp
  refine ⟨hg_int, ?_⟩
  have hmink := eLpNorm_wassersteinDistOne_le_lintegral_eLpNorm_cdf_sub
    (μ₀ := μ₀) hK₁ hK₂ hK₂_meas h hX hY u x ν hr
  rw [show ∫⁻ y : ℝ, E y = ENNReal.ofReal (∫ y : ℝ, (E y).toReal) from
    (ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall fun _ ↦
      ENNReal.toReal_nonneg)).trans (lintegral_congr fun y ↦
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top hB_fin (hE_le y))) |>.symm] at hmink
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmink).trans_eq
    (ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg))
/-- Compact-support form of Minkowski's integral inequality over `Set.Icc (-M) M` for `1 ≤ r`. -/
theorem eLpNorm_wassersteinDistOne_le_setIntegral_Icc_eLpNorm_cdf_sub
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsFiniteMeasure μ₀]
    {K₁ K₂ : ℝ → ℝ} (hK₁ : ∀ v, 0 ≤ K₁ v) (hK₂ : ∀ v, 0 ≤ K₂ v) (hK₂_meas : Measurable K₂)
    (h : ℝ) {T : ℕ} {X : Fin T → Ω₀ → ℋ} (hX : ∀ a : Fin T, Measurable (X a))
    {Y : Fin T → Ω₀ → ℝ} (hY : ∀ a : Fin T, Measurable (Y a))
    {M : ℝ} (hM : 0 ≤ M) (hY_bound : ∀ a : Fin T, ∀ᵐ ω ∂μ₀, |Y a ω| ≤ M)
    (u : ℝ) (x : ℋ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_supp : ν (Set.Icc (-M) M) = 1) {r : ℝ} (hr : 1 ≤ r) :
    (eLpNorm (fun ω ↦
        wassersteinDistOne (nwCondMeasure K₁ K₂ h (fun a ↦ X a ω) (fun a ↦ Y a ω) u x) ν)
        (ENNReal.ofReal r) μ₀).toReal ≤
      ∫ y in Set.Icc (-M) M, (eLpNorm (fun ω ↦
        cdf (nwCondMeasure K₁ K₂ h (fun a ↦ X a ω) (fun a ↦ Y a ω) u x) y - cdf ν y)
        (ENNReal.ofReal r) μ₀).toReal := by
  refine (eLpNorm_wassersteinDistOne_le_integral_eLpNorm_cdf_sub
    hK₁ hK₂ hK₂_meas h hX hY hM hY_bound u x hν_supp hr).2.trans_eq ?_
  rw [← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ Set.Icc (-M) M
  · simp [hy]
  · simp [hy, eLpNorm_cdf_nwCondMeasure_sub_eq_zero_of_notMem_Icc K₁ K₂ h X hM hY_bound u x
      hν_supp (ENNReal.ofReal r) hy]
end MeasurabilityAndMinkowski

/-- Unconditional pointwise Kantorovich–Rubinstein mean error bound
`|m̂ - m^\star| ≤ W₁(π̂, π^\star)`, requiring zero boundedness assumption on `Y`. -/
theorem abs_nwMean_sub_condKernelMean_le_wassersteinDistOne {ℋ : Type*}
    [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] (K₁ K₂ : ℝ → ℝ) (h : ℝ)
    {T : ℕ} (X : Fin T → ℋ) (Y : Fin T → ℝ) (u : ℝ)
    {πStar : ∀ T : ℕ, Fin T → Kernel ℋ ℝ} (t : Fin T) [IsMarkovKernel (πStar T t)]
    {x : ℋ} (hπ_int : Integrable id (πStar T t x)) :
    |nwMean K₁ K₂ h X Y u x - condKernelMean πStar T t x| ≤
      wassersteinDistOne (nwCondMeasure K₁ K₂ h X Y u x) (πStar T t x) := by
  have : IsProbabilityMeasure (πStar T t x) :=
    @IsMarkovKernel.isProbabilityMeasure _ _ _ _ _ inferInstance x
  let μhat : Measure ℝ := nwCondMeasure K₁ K₂ h X Y u x
  have hμ_int : Integrable id μhat := integrable_id_nwCondMeasure K₁ K₂ h X Y u x
  have hq_int := ((Measure.integrableOn_quantile_iff μhat).mpr hμ_int).sub
    ((Measure.integrableOn_quantile_iff (πStar T t x)).mpr hπ_int)
  refine abs_integral_sub_integral_le_wassersteinDistOne hμ_int hπ_int ?_
  rw [TauCeti.wassersteinEDist_eq_eLpNorm_quantile_sub le_rfl μhat (πStar T t x)]
  exact (memLp_one_iff_integrable.mpr hq_int).eLpNorm_lt_top.ne

/-! ### 2. Good/Bad Event Split, Wasserstein Rates, Conditional Mean, and Fractal Bandwidth -/

section Helpers
private lemma eLpNorm_two_toReal_eq_sqrt_integral_sq {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) {f : Ω₀ → ℝ} (hf : Measurable f) :
    (eLpNorm f 2 ν).toReal = √(∫ ω, (f ω) ^ 2 ∂ν) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable]
  norm_num; rw [← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]; congr 1
  rw [lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs],
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hf.pow_const 2).aestronglyMeasurable]
private lemma integral_le_eLpNorm_two_toReal {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ν : Measure Ω₀} [IsProbabilityMeasure ν] {f : Ω₀ → ℝ}
    (hf_meas : Measurable f) (hf_L2 : MemLp f 2 ν) :
    ∫ ω, f ω ∂ν ≤ (eLpNorm f 2 ν).toReal := by
  rw [eLpNorm_two_toReal_eq_sqrt_integral_sq ν hf_meas]
  have hvar : 0 ≤ Var[f; ν] := variance_nonneg f ν
  have hsub : Var[f; ν] = (∫ ω, (f ω) ^ 2 ∂ν) - (∫ ω, f ω ∂ν) ^ 2 := variance_eq_sub hf_L2
  exact (le_abs_self (∫ ω, f ω ∂ν)).trans
    ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt (by linarith)))
private lemma integrable_id_of_Icc_eq_one {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {M : ℝ} (hν : ν (Set.Icc (-M) M) = 1) : Integrable id ν :=
  (MemLp.of_bound aestronglyMeasurable_id M
    ((ae_iff.mpr ((prob_compl_eq_zero_iff measurableSet_Icc).mpr hν)).mono fun _ hy ↦
      (Real.norm_eq_abs _).trans_le (abs_le.mpr hy))).integrable le_rfl
private lemma memLp_nwZ_two {ℋ Ω₀ : Type*} [PseudoMetricSpace ℋ] [MeasurableSpace ℋ]
    [OpensMeasurableSpace ℋ] [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsFiniteMeasure μ₀]
    (K₁ : ℝ → ℝ) {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ} (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    (h φh : ℝ) {T : ℕ} {X : Fin T → Ω₀ → ℋ} (hX : ∀ a : Fin T, Measurable (X a))
    {Y : Fin T → Ω₀ → ℝ} (hY : ∀ a : Fin T, Measurable (Y a))
    (u : ℝ) (x : ℋ) (y : ℝ) {F : ℝ} (hF0 : 0 ≤ F) (hF1 : F ≤ 1) :
    MemLp (fun ω ↦ nwZ K₁ K₂ h φh (fun a ↦ X a ω) (fun a ↦ Y a ω) u x y F) 2 μ₀ := by
  have hterm : ∀ a : Fin T, MemLp (fun ω ↦ nwZTerm K₂ h x (X a ω) (Y a ω) y F) 2 μ₀ := fun a ↦ by
    have hm : Measurable fun ω ↦ nwZTerm K₂ h x (X a ω) (Y a ω) y F := by
      simp_rw [nwZTerm_apply, scaledKernel_apply]
      exact (hK₂.measurable.comp
        (((continuous_const.dist continuous_id).measurable.comp (hX a)).div_const h)).mul
        ((Measurable.ite (hY a measurableSet_Iic) measurable_const measurable_const).sub
          measurable_const)
    exact MemLp.of_bound hm.aestronglyMeasurable (K₂ 0) (Eventually.of_forall fun ω ↦
      (Real.norm_eq_abs _).trans_le
        ((abs_nwZTerm_le hK₂.nonneg h x (X a ω) (Y a ω) y hF0 hF1).trans (hK₂.le_at_zero _)))
  have hsum : MemLp (fun ω ↦ ∑ a : Fin T, scaledKernel K₁ h (u - rescaledTime T a) *
      nwZTerm K₂ h x (X a ω) (Y a ω) y F) 2 μ₀ := by
    simpa only [Finset.sum_apply] using memLp_finsetSum Finset.univ fun a _ ↦ (hterm a).const_mul _
  simpa only [nwZ_def] using hsum.const_mul (1 / ((T : ℝ) * h * φh))
private lemma integrable_nwMean_sub {ℋ Ω₀ : Type*} [PseudoMetricSpace ℋ] [MeasurableSpace ℋ]
    [OpensMeasurableSpace ℋ] [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsFiniteMeasure μ₀]
    {K₁ K₂ : ℝ → ℝ} (hK₁ : ∀ v, 0 ≤ K₁ v) (hK₂ : ∀ v, 0 ≤ K₂ v) (hK₂_meas : Measurable K₂)
    (h : ℝ) {T : ℕ} {X : Fin T → Ω₀ → ℋ} (hX : ∀ a : Fin T, Measurable (X a))
    {Y : Fin T → Ω₀ → ℝ} (hY : ∀ a : Fin T, Measurable (Y a))
    {M : ℝ} (hM : 0 ≤ M) (hY_bound : ∀ a : Fin T, ∀ᵐ ω ∂μ₀, |Y a ω| ≤ M)
    (u : ℝ) {πStar : ∀ T : ℕ, Fin T → Kernel ℋ ℝ} (t : Fin T) [IsMarkovKernel (πStar T t)]
    {x : ℋ} (hπ_supp : πStar T t x (Set.Icc (-M) M) = 1) :
    Integrable (fun ω : Ω₀ ↦
      nwMean K₁ K₂ h (fun a ↦ X a ω) (fun a ↦ Y a ω) u x - condKernelMean πStar T t x) μ₀ := by
  have : IsProbabilityMeasure (πStar T t x) :=
    @IsMarkovKernel.isProbabilityMeasure _ _ _ _ _ inferInstance x
  have hm : Measurable fun ω : Ω₀ ↦ nwMean K₁ K₂ h (fun a ↦ X a ω) (fun a ↦ Y a ω) u x := by
    simp_rw [nwMean_eq_nwMeanSum hK₁ hK₂]
    exact Finset.measurable_sum Finset.univ fun a _ ↦
      (measurable_nwWeight K₁ hK₂_meas h hX u x a).mul (hY a)
  refine (MemLp.of_bound (hm.sub measurable_const).aestronglyMeasurable (2 * M)
    ((ae_all_iff.mpr hY_bound).mono fun ω hω ↦ ?_)).integrable le_rfl
  exact (Real.norm_eq_abs _).trans_le ((abs_nwMean_sub_condKernelMean_le_wassersteinDistOne
    K₁ K₂ h (fun a ↦ X a ω) (fun a ↦ Y a ω) u t (integrable_id_of_Icc_eq_one hπ_supp)).trans
    (wassersteinDistOne_le_two_mul_of_support_Icc hM
      (nwCondMeasure_Icc_eq_one K₁ K₂ h (fun a ↦ X a ω) hM hω u x) hπ_supp))
private lemma uniformBigO_of_interior_abs_bound {ℋ : Type*} {Ω : ℕ → Type*}
    [∀ T, MeasurableSpace (Ω T)] {μ : ∀ T : ℕ, Measure (Ω T)} [∀ T, IsFiniteMeasure (μ T)]
    {C₁ : ℝ} {h : ℕ → ℝ} {S : Set ℋ} {G : ∀ T : ℕ, InteriorSTParam C₁ h S T → Ω T → ℝ}
    {rate : ℕ → ℝ} (hrate : ∀ᶠ T in atTop, 0 ≤ rate T)
    (hint : ∀ (T : ℕ) (p_st : InteriorSTParam C₁ h S T), Integrable (G T p_st) (μ T))
    (hbnd : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ T in atTop,
      ∀ p_st : InteriorSTParam C₁ h S T, ∫ ω, |G T p_st ω| ∂(μ T) ≤ C₀ * rate T) :
    IsUniformBigOInProbability μ G rate := by
  obtain ⟨C₀, hC₀, hev⟩ := hbnd
  refine isUniformBigOInProbability_of_eventually_integral_abs_le hC₀.le
    (Eventually.of_forall hint) ?_
  filter_upwards [hrate, hev] with T hr0 hT p_st; rw [abs_of_nonneg hr0]; exact hT p_st
end Helpers

section FractalBandwidthSchedule
/-- Every `IsRegularBandwidth h φ` admits a canonical valid Bernstein blocking sequence. -/
theorem exists_isBlockingSeq_of_isRegularBandwidth {h : ℕ → ℝ} {φ : ℝ → ℝ}
    (hb : IsRegularBandwidth h φ) : ∃ q : ℕ → ℕ, IsBlockingSeq h φ q := by
  let s : ℕ → ℝ := fun T ↦ √((T : ℝ) * h T * φ (h T))
  let q : ℕ → ℕ := fun T ↦ ⌊√(s T)⌋₊ + 1
  have hss_top := Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hb.tendsto_mul_atTop)
  refine ⟨q, ⟨fun _ ↦ Nat.succ_pos _,
    tendsto_atTop_mono (fun T ↦ by exact_mod_cast (Nat.lt_floor_add_one (√(s T))).le) hss_top, ?_⟩⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hss_top)
    (Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) ?_
  filter_upwards [hss_top.eventually_ge_atTop 1] with T hss1
  have hss1' : 1 ≤ √(s T) := hss1
  have hss_pos : 0 < √(s T) := zero_lt_one.trans_le hss1'
  have hs_pos : 0 < s T := by by_contra hnp; linarith [Real.sqrt_eq_zero_of_nonpos (not_lt.mp hnp)]
  have hq_le : (q T : ℝ) ≤ 2 * √(s T) := by
    have := Nat.floor_le (Real.sqrt_nonneg (s T))
    have : (q T : ℝ) = (⌊√(s T)⌋₊ : ℝ) + 1 := Nat.cast_add_one _; linarith
  calc (q T : ℝ) / s T ≤ (2 * √(s T)) / (√(s T) * √(s T)) := by
        rw [Real.mul_self_sqrt hs_pos.le]; exact div_le_div_of_nonneg_right hq_le hs_pos.le
    _ = 2 / √(s T) := mul_div_mul_right 2 (√(s T)) hss_pos.ne'
private lemma fractal_denom_lower_bound {h : ℕ → ℝ} {φ : ℝ → ℝ} {τ₀ ξ h₀ c_h : ℝ}
    (hτ₀ : 1 < τ₀) (hφ : ∀ u ∈ Set.Ioc 0 h₀, φ u = u ^ τ₀) (hc_h : 0 < c_h)
    {T : ℕ} (hT1 : 1 ≤ T) (hhT : h T ∈ Set.Ioc 0 h₀) (hh_lo : c_h * (T : ℝ) ^ (-ξ) ≤ h T) :
    c_h ^ (1 + τ₀) * (T : ℝ) ^ (1 / 2 - ξ * (1 + τ₀)) ≤ √(T : ℝ) * h T * φ (h T) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  have h1τ_pos : 0 < 1 + τ₀ := by linarith
  have hh_pow : c_h ^ (1 + τ₀) * (T : ℝ) ^ (-ξ * (1 + τ₀)) ≤ h T * φ (h T) :=
    ((by rw [Real.mul_rpow hc_h.le (Real.rpow_nonneg hT_pos.le _), ← Real.rpow_mul hT_pos.le] :
      c_h ^ (1 + τ₀) * (T : ℝ) ^ (-ξ * (1 + τ₀)) = (c_h * (T : ℝ) ^ (-ξ)) ^ (1 + τ₀)).le.trans
      (Real.rpow_le_rpow (mul_nonneg hc_h.le (Real.rpow_nonneg hT_pos.le _)) hh_lo
        h1τ_pos.le)).trans_eq (by rw [hφ (h T) hhT, Real.rpow_add hhT.1, Real.rpow_one])
  calc c_h ^ (1 + τ₀) * (T : ℝ) ^ (1 / 2 - ξ * (1 + τ₀))
      = (T : ℝ) ^ (1 / 2 : ℝ) * (c_h ^ (1 + τ₀) * (T : ℝ) ^ (-ξ * (1 + τ₀))) := by
        rw [mul_left_comm, ← Real.rpow_add hT_pos]; congr 2; ring
    _ ≤ √(T : ℝ) * h T * φ (h T) := by
        rw [Real.sqrt_eq_rpow, mul_assoc]
        exact mul_le_mul_of_nonneg_left hh_pow (Real.rpow_nonneg hT_pos.le _)
/-- Bandwidth regularity `IsRegularBandwidth h φ` for `φ(u) = u ^ τ₀` on `(0, h₀]` (`1 < τ₀`) and
`c_h T^(-ξ) ≤ h_T ≤ C_h T^(-ξ)` with `0 < ξ < 1 / (2 * (1 + τ₀))` and `0 < c_h ≤ C_h`. -/
theorem isRegularBandwidth_of_fractal_rate {h : ℕ → ℝ} {φ : ℝ → ℝ}
    {τ₀ ξ h₀ c_h C_h : ℝ} (hτ₀ : 1 < τ₀) (hξ_pos : 0 < ξ)
    (hξ_lt : ξ < 1 / (2 * (1 + τ₀))) (hh₀ : 0 < h₀)
    (hφ : ∀ u ∈ Set.Ioc 0 h₀, φ u = u ^ τ₀) (hc_h : 0 < c_h) (hC_h : c_h ≤ C_h)
    (hh_rate : ∀ᶠ T : ℕ in atTop, c_h * (T : ℝ) ^ (-ξ) ≤ h T ∧ h T ≤ C_h * (T : ℝ) ^ (-ξ)) :
    IsRegularBandwidth h φ := by
  have h1τ_pos : 0 < 1 + τ₀ := by linarith
  have hCh_pos : 0 < C_h := hc_h.trans_le hC_h
  have hexp_pos : 0 < 1 / 2 - ξ * (1 + τ₀) := by
    have := (lt_div_iff₀ (by positivity)).mp hξ_lt; linarith
  have hev_pos : ∀ᶠ T : ℕ in atTop, 0 < h T :=
    (eventually_ge_atTop 1).and hh_rate |>.mono fun T ⟨hT1, hhT⟩ ↦
      lt_of_lt_of_le (mul_pos hc_h (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hT1) (-ξ))) hhT.1
  have htend_zero : Tendsto h atTop (𝓝 0) := by
    have hup : Tendsto (fun T : ℕ ↦ C_h * (T : ℝ) ^ (-ξ)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp
        (((tendsto_rpow_atTop hξ_pos).comp tendsto_natCast_atTop_atTop).const_mul_atTop
          (inv_pos.mpr hCh_pos))).congr fun T ↦ by
        dsimp only [Function.comp_apply]; rw [mul_inv, inv_inv, Real.rpow_neg (Nat.cast_nonneg T)]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (hev_pos.mono fun _ hp ↦ hp.le) (hh_rate.mono fun _ hhT ↦ hhT.2)
  refine ⟨hev_pos, htend_zero, tendsto_atTop_mono' atTop ?_
    (((tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (Real.rpow_pos_of_pos hc_h (1 + τ₀)))⟩
  filter_upwards [eventually_ge_atTop 1, hev_pos,
    htend_zero.eventually (Iic_mem_nhds hh₀), hh_rate] with T hT1 hh_pos hh_le hhT
  exact fractal_denom_lower_bound hτ₀ hφ hc_h hT1 ⟨hh_pos, hh_le⟩ hhT.1
/-- Existence of a valid Bernstein blocking sequence under fractal small-ball conditions. -/
theorem exists_isBlockingSeq_of_fractal_rate {h : ℕ → ℝ} {φ : ℝ → ℝ}
    {τ₀ ξ h₀ c_h C_h : ℝ} (hτ₀ : 1 < τ₀) (hξ_pos : 0 < ξ)
    (hξ_lt : ξ < 1 / (2 * (1 + τ₀))) (hh₀ : 0 < h₀)
    (hφ : ∀ u ∈ Set.Ioc 0 h₀, φ u = u ^ τ₀) (hc_h : 0 < c_h) (hC_h : c_h ≤ C_h)
    (hh_rate : ∀ᶠ T : ℕ in atTop, c_h * (T : ℝ) ^ (-ξ) ≤ h T ∧ h T ≤ C_h * (T : ℝ) ^ (-ξ)) :
    ∃ q : ℕ → ℕ, IsBlockingSeq h φ q :=
  exists_isBlockingSeq_of_isRegularBandwidth
    (isRegularBandwidth_of_fractal_rate hτ₀ hξ_pos hξ_lt hh₀ hφ hc_h hC_h hh_rate)
/-- For `1 < τ₀` and `0 < ξ < 1 / (2 * (1 + τ₀))`, `1 / T^(1/2 - ξ(1 + τ₀)) + 1 / T^ξ → 0`. -/
theorem tendsto_fractal_rate_zero {τ₀ ξ : ℝ} (hτ₀ : 1 < τ₀) (hξ_pos : 0 < ξ)
    (hξ_lt : ξ < 1 / (2 * (1 + τ₀))) :
    Tendsto (fun T : ℕ ↦ 1 / (T : ℝ) ^ (1 / 2 - ξ * (1 + τ₀)) + 1 / (T : ℝ) ^ ξ)
      atTop (𝓝 0) := by
  have h1τ_pos : 0 < 1 + τ₀ := by linarith
  have hexp_pos : 0 < 1 / 2 - ξ * (1 + τ₀) := by
    have := (lt_div_iff₀ (by positivity)).mp hξ_lt; linarith
  have h1 := ((tendsto_rpow_neg_atTop hexp_pos).comp tendsto_natCast_atTop_atTop).congr fun T ↦ by
    rw [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg T), inv_eq_one_div]
  have h2 := ((tendsto_rpow_neg_atTop hξ_pos).comp tendsto_natCast_atTop_atTop).congr fun T ↦ by
    rw [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg T), inv_eq_one_div]
  simpa using h1.add h2
private lemma fractal_rate_bound_eventually {h : ℕ → ℝ} {φ : ℝ → ℝ}
    {τ₀ ξ h₀ c_h C_h : ℝ} (hτ₀ : 1 < τ₀) (hh₀ : 0 < h₀)
    (hφ : ∀ u ∈ Set.Ioc 0 h₀, φ u = u ^ τ₀) (hc_h : 0 < c_h) (hC_h : c_h ≤ C_h)
    (hb : IsRegularBandwidth h φ)
    (hh_rate : ∀ᶠ T : ℕ in atTop, c_h * (T : ℝ) ^ (-ξ) ≤ h T ∧ h T ≤ C_h * (T : ℝ) ^ (-ξ)) :
    ∃ K_f : ℝ, 0 < K_f ∧ ∀ᶠ T : ℕ in atTop,
      1 / (√(T : ℝ) * h T * φ (h T)) + h T ≤
        K_f * (1 / (T : ℝ) ^ (1 / 2 - ξ * (1 + τ₀)) + 1 / (T : ℝ) ^ ξ) := by
  have hc_pow_pos : 0 < c_h ^ (1 + τ₀) := Real.rpow_pos_of_pos hc_h _
  let K_f : ℝ := max (1 / c_h ^ (1 + τ₀)) C_h
  refine ⟨K_f, lt_max_of_lt_right (hc_h.trans_le hC_h), ?_⟩
  filter_upwards [eventually_ge_atTop 1, hb.eventually_mem_Ioc hh₀, hh_rate] with T hT1 hhT hh_b
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  have hterm1 : 1 / (√(T : ℝ) * h T * φ (h T)) ≤
      K_f * (1 / (T : ℝ) ^ (1 / 2 - ξ * (1 + τ₀))) :=
    ((div_le_div_of_nonneg_left zero_le_one
      (mul_pos hc_pow_pos (Real.rpow_pos_of_pos hT_pos _))
      (fractal_denom_lower_bound hτ₀ hφ hc_h hT1 hhT hh_b.1)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hterm2 : h T ≤ K_f * (1 / (T : ℝ) ^ ξ) :=
    (hh_b.2.trans_eq (by rw [Real.rpow_neg hT_pos.le, one_div])).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  linarith
/-- Any power-law small-ball function `φ(u) = u ^ τ₀` on `(0, h₀]` (`0 < τ₀`) automatically
satisfies `HasVolumetricSmallBall φ h₀ (1 / (τ₀ + 1))`. -/
theorem hasVolumetricSmallBall_of_rpow {φ : ℝ → ℝ} {h₀ τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hφ : ∀ u ∈ Set.Ioc 0 h₀, φ u = u ^ τ₀) :
    HasVolumetricSmallBall φ h₀ (1 / (τ₀ + 1)) where
  c_φ_pos := div_pos zero_lt_one (by linarith)
  integrableOn_φ_scale h hh := by
    have hcont : ContinuousOn (fun s : ℝ ↦ s ^ τ₀ * h ^ τ₀) (Set.Icc 0 1) :=
      (Continuous.rpow_const continuous_id fun _ ↦ Or.inr hτ₀.le).continuousOn.mul
        continuousOn_const
    refine ((hcont.integrableOn_Icc.congr_set_ae Ioc_ae_eq_Icc).congr_fun (fun s hs ↦ ?_)
      measurableSet_Ioc).congr_set_ae Ioc_ae_eq_Icc.symm
    have hsh : s * h ∈ Set.Ioc 0 h₀ :=
      ⟨mul_pos hs.1 hh.1, (mul_le_of_le_one_left hh.1.le hs.2).trans hh.2⟩
    rw [hφ (s * h) hsh, Real.mul_rpow hs.1.le hh.1.le]
  integral_φ_ge h hh := by
    have heq : Set.EqOn (fun s : ℝ ↦ φ (s * h)) (fun s : ℝ ↦ s ^ τ₀ * h ^ τ₀) (Set.Ioc 0 1) :=
      fun s hs ↦ by
        dsimp only
        have hsh : s * h ∈ Set.Ioc 0 h₀ :=
          ⟨mul_pos hs.1 hh.1, (mul_le_of_le_one_left hh.1.le hs.2).trans hh.2⟩
        rw [hφ (s * h) hsh, Real.mul_rpow hs.1.le hh.1.le]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc heq,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_mul_const,
      integral_rpow (Or.inl (by linarith)), Real.one_rpow,
      Real.zero_rpow (by linarith : τ₀ + 1 ≠ 0), sub_zero, hφ h hh]
end FractalBandwidthSchedule

section MainConvergenceTheorems
variable {ℋ : Type*} [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]
  {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
  {X : ∀ T : ℕ, Fin T → Ω T → ℋ} {Xstat : ℝ → ∀ T : ℕ, Fin T → Ω T → ℋ}
  {U : ℝ → ∀ T : ℕ, Fin T → Ω T → ℝ} {Y : ∀ T : ℕ, Fin T → Ω T → ℝ}
  {μ : ∀ T : ℕ, Measure (Ω T)} [∀ T, IsProbabilityMeasure (μ T)] {ρ C_U : ℝ}
  {πStar : ∀ T : ℕ, Fin T → Kernel ℋ ℝ} {L_F : ℝ}
  {K₁ : ℝ → ℝ} {C₁ L₁ : ℝ} {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ}
  {S : Set ℋ} {φ : ℝ → ℝ} {ψ : ℋ → ℝ} {h₀ C_low C_high ψ_min ψ_max c_φ : ℝ}
  {h : ℕ → ℝ} {A γ p ζ : ℝ}

omit [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ] [∀ T, IsProbabilityMeasure (μ T)] in
private lemma eventually_rate_nonneg
    (hsb : IsSmallBallProcess Xstat μ S φ ψ h₀ C_low C_high ψ_min ψ_max)
    (hb : IsRegularBandwidth h φ) :
    ∀ᶠ T : ℕ in atTop, 0 ≤ 1 / (√(T : ℝ) * h T * φ (h T)) + h T :=
  (hb.eventually_mem_Ioc hsb.h₀_pos).mono fun T hhT ↦ by
    have := hhT.1; have := hsb.φ_pos (h T) hhT; positivity
private lemma eventually_eLpNorm_cdf_nwCondMeasure_sub_le
    (hls : IsLocallyStationaryArray X Xstat U μ ρ C_U) (hρ : 1 ≤ ρ)
    (hlaw : IsLipschitzCondLaw X Y μ πStar L_F) (hK₁ : IsSymmetricTimeKernel K₁ C₁ L₁)
    (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    (hsb : IsSmallBallProcess Xstat μ S φ ψ h₀ C_low C_high ψ_min ψ_max)
    (hvol : HasVolumetricSmallBall φ h₀ c_φ)
    (hb : IsRegularBandwidth h φ)
    (hmix : IsArithmeticBetaMixing (fun T a ω ↦ (X T a ω, Y T a ω)) μ A γ p ζ)
    {q : ℕ → ℕ} (hq : IsBlockingSeq h φ q) :
    ∃ C_cdf : ℝ, 0 < C_cdf ∧ ∀ᶠ T in atTop, ∀ t : Fin T,
      rescaledTime T t ∈ interiorTimeInterval C₁ (h T) → ∀ x ∈ S, ∀ y : ℝ,
        (eLpNorm (fun ω ↦ cdf (nwCondMeasure K₁ K₂ (h T) (fun a ↦ X T a ω) (fun a ↦ Y T a ω)
          (rescaledTime T t) x) y - cdf (πStar T t x) y) 2 (μ T)).toReal ≤
          C_cdf * (1 / (√(T : ℝ) * h T * φ (h T)) + h T) := by
  let c₀ : ℝ := (-C₂') * C_low * c_φ * ψ_min
  have hc₀_pos : 0 < c₀ :=
    mul_pos (mul_pos (mul_pos (neg_pos.mpr hK₂.C₂'_neg) hsb.C_low_pos) hvol.c_φ_pos) hsb.ψ_min_pos
  have hc8_pos : 0 < c₀ / 8 := by positivity
  obtain ⟨C_tail, hC_tail_pos, htail_ev⟩ :=
    eventually_measureReal_nwJ_lt_le hls hρ hK₁ hK₂ hsb hvol hb hmix.fst
  obtain ⟨C_Z, hCZ_pos, hZ_ev⟩ := eventually_integral_nwZ_sq_le hls hρ hlaw hK₁ hK₂ hsb hb hmix hq
  let C_sq : ℝ := (8 / c₀) ^ 2 * C_Z + C_tail
  have hCsq_pos : 0 < C_sq := by positivity
  refine ⟨√C_sq, Real.sqrt_pos.mpr hCsq_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hb.eventually_mem_Ioc hsb.h₀_pos, htail_ev, hZ_ev]
    with T hT1 hhT htail hZ t ht x hx y
  have : IsProbabilityMeasure (πStar T t x) :=
    @IsMarkovKernel.isProbabilityMeasure _ _ _ _ _ (hlaw.isMarkov T t) x
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  have hh_pos : 0 < h T := hhT.1; have hφ_pos : 0 < φ (h T) := hsb.φ_pos (h T) hhT
  set u : ℝ := rescaledTime T t; set F : ℝ := cdf (πStar T t x) y
  let Δ : Ω T → ℝ := fun ω ↦
    cdf (nwCondMeasure K₁ K₂ (h T) (fun a ↦ X T a ω) (fun a ↦ Y T a ω) u x) y - F
  let Z : Ω T → ℝ := fun ω ↦
    nwZ K₁ K₂ (h T) (φ (h T)) (fun a ↦ X T a ω) (fun a ↦ Y T a ω) u x y F
  let B : Set (Ω T) := {ω : Ω T | nwJ K₁ K₂ (h T) (φ (h T)) (fun a ↦ X T a ω) u x < c₀ / 8}
  have hΔ_meas : Measurable Δ := (measurable_cdf_nwCondMeasure hK₁.nonneg hK₂.nonneg
    hK₂.measurable (h T) (hlaw.measurable_X T) (hlaw.measurable_Y T) u x y).sub measurable_const
  have hB_meas : MeasurableSet B := measurableSet_lt (by
    simp_rw [nwJ_def]; exact measurable_const.mul
      (measurable_nwDenomSum K₁ hK₂.measurable (h T) (hlaw.measurable_X T) u x)) measurable_const
  have hΔ_abs : ∀ ω : Ω T, |Δ ω| ≤ 1 := fun ω ↦ abs_le.mpr
    ⟨by linarith [cdf_nonneg (nwCondMeasure K₁ K₂ (h T) (fun a ↦ X T a ω)
        (fun a ↦ Y T a ω) u x) y, cdf_le_one (πStar T t x) y],
      by linarith [cdf_le_one (nwCondMeasure K₁ K₂ (h T) (fun a ↦ X T a ω)
        (fun a ↦ Y T a ω) u x) y, cdf_nonneg (πStar T t x) y]⟩
  have hΔ_sq_int := (MemLp.of_bound (μ := μ T) hΔ_meas.aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hΔ_abs ω))).integrable_sq
  have hZ_sq_int := (memLp_nwZ_two (μ₀ := μ T) K₁ hK₂ (h T) (φ (h T)) (hlaw.measurable_X T)
    (hlaw.measurable_Y T) u x y (cdf_nonneg (πStar T t x) y)
    (cdf_le_one (πStar T t x) y)).integrable_sq
  have hB_int := (integrable_const (μ := μ T) (1 : ℝ)).indicator hB_meas
  have hpt : ∀ ω : Ω T,
      (Δ ω) ^ 2 ≤ (8 / c₀) ^ 2 * (Z ω) ^ 2 + B.indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω]
      have hsq1 : (Δ ω) ^ 2 ≤ 1 := ((sq_abs _).symm.le.trans
        (pow_le_pow_left₀ (abs_nonneg _) (hΔ_abs ω) 2)).trans_eq (one_pow 2)
      nlinarith [mul_nonneg (sq_nonneg (8 / c₀)) (sq_nonneg (Z ω))]
    · rw [Set.indicator_of_notMem hω, add_zero]
      have hratio := (abs_cdf_nwCondMeasure_sub_le_of_le_nwJ hK₁.nonneg hK₂.nonneg hT1 hh_pos hφ_pos
        (fun a ↦ Y T a ω) hc8_pos (not_lt.mp hω) y F).trans_eq
          (by ring : 1 / (c₀ / 8) * |Z ω| = (8 / c₀) * |Z ω|)
      exact ((sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hratio 2)).trans_eq
        (by rw [mul_pow, sq_abs])
  have hint_le : ∫ ω, (Δ ω) ^ 2 ∂(μ T) ≤
      (8 / c₀) ^ 2 * (∫ ω, (Z ω) ^ 2 ∂(μ T)) + (μ T).real B := by
    refine (integral_mono hΔ_sq_int ((hZ_sq_int.const_mul _).add hB_int) hpt).trans_eq ?_
    change ∫ ω, ((8 / c₀) ^ 2 * (Z ω) ^ 2 + B.indicator (fun _ ↦ (1 : ℝ)) ω) ∂(μ T) = _
    rw [integral_add (hZ_sq_int.const_mul _) hB_int, integral_const_mul,
      integral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_one]
  set r₁ : ℝ := 1 / (√(T : ℝ) * h T * φ (h T)); have hr₁_nn : 0 ≤ r₁ := by positivity
  have hr₁_sq : r₁ ^ 2 = 1 / ((T : ℝ) * (h T) ^ 2 * (φ (h T)) ^ 2) := by
    dsimp only [r₁]; rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt hT_pos.le]
  have hsq_bound : ∫ ω, (Δ ω) ^ 2 ∂(μ T) ≤ C_sq * (r₁ + h T) ^ 2 := by
    refine (show ∫ ω, (Δ ω) ^ 2 ∂(μ T) ≤ C_sq * (r₁ ^ 2 + (h T) ^ 2) by
      dsimp only [C_sq]; rw [hr₁_sq]
      have := div_eq_mul_one_div C_tail ((T : ℝ) * (h T) ^ 2 * (φ (h T)) ^ 2)
      nlinarith [mul_le_mul_of_nonneg_left (hZ t ht x hx y) (sq_nonneg (8 / c₀)),
        htail u ht x hx, sq_nonneg (h T), hC_tail_pos]).trans ?_
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hr₁_nn hh_pos.le]) hCsq_pos.le
  rw [eLpNorm_two_toReal_eq_sqrt_integral_sq (μ T) hΔ_meas]
  exact (Real.sqrt_le_sqrt hsq_bound).trans_eq
    (by rw [Real.sqrt_mul hCsq_pos.le, Real.sqrt_sq (add_nonneg hr₁_nn hh_pos.le)])

section CompactSupportRates
variable (hls : IsLocallyStationaryArray X Xstat U μ ρ C_U) (hρ : 1 ≤ ρ)
  (hlaw : IsLipschitzCondLaw X Y μ πStar L_F) (hK₁ : IsSymmetricTimeKernel K₁ C₁ L₁)
  (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
  (hsb : IsSmallBallProcess Xstat μ S φ ψ h₀ C_low C_high ψ_min ψ_max)
  (hvol : HasVolumetricSmallBall φ h₀ c_φ)
  (hb : IsRegularBandwidth h φ)
  (hmix : IsArithmeticBetaMixing (fun T a ω ↦ (X T a ω, Y T a ω)) μ A γ p ζ)
  {q : ℕ → ℕ} (hq : IsBlockingSeq h φ q) {M : ℝ} (hM : 0 ≤ M)
  (hY_bound : ∀ (T : ℕ) (a : Fin T), ∀ᵐ ω ∂(μ T), |Y T a ω| ≤ M)
  (hπ_supp : ∀ (T : ℕ) (t : Fin T), ∀ x ∈ S, πStar T t x (Set.Icc (-M) M) = 1)
include hls hρ hlaw hK₁ hK₂ hsb hvol hb hmix hq hM hY_bound hπ_supp

/-- Uniform `L²` convergence rate for `W₁(π̂, π^\star)` under compact support `[-M, M]`. -/
theorem eventually_l2Norm_wassersteinDistOne_le :
    ∃ C_W : ℝ, 0 < C_W ∧ ∀ᶠ T in atTop, ∀ t : Fin T,
      rescaledTime T t ∈ interiorTimeInterval C₁ (h T) → ∀ x ∈ S,
        (eLpNorm (fun ω ↦ wassersteinDistOne
          (nwCondMeasure K₁ K₂ (h T) (fun a ↦ X T a ω) (fun a ↦ Y T a ω) (rescaledTime T t) x)
          (πStar T t x)) 2 (μ T)).toReal ≤ C_W * (1 / (√(T : ℝ) * h T * φ (h T)) + h T) := by
  obtain ⟨C_cdf, hC_pos, hev⟩ :=
    eventually_eLpNorm_cdf_nwCondMeasure_sub_le hls hρ hlaw hK₁ hK₂ hsb hvol hb hmix hq
  refine ⟨(2 * M + 1) * C_cdf, by positivity, ?_⟩
  filter_upwards [hb.eventually_mem_Ioc hsb.h₀_pos, hev] with T hhT hT t ht x hx
  have : IsProbabilityMeasure (πStar T t x) :=
    @IsMarkovKernel.isProbabilityMeasure _ _ _ _ _ (hlaw.isMarkov T t) x
  have hh_pos : 0 < h T := hhT.1; have hφ_pos : 0 < φ (h T) := hsb.φ_pos (h T) hhT
  have hr2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hmink_int := (eLpNorm_wassersteinDistOne_le_integral_eLpNorm_cdf_sub (μ₀ := μ T)
    hK₁.nonneg hK₂.nonneg hK₂.measurable (h T) (hlaw.measurable_X T) (hlaw.measurable_Y T)
    hM (hY_bound T) (rescaledTime T t) x (hπ_supp T t x hx) one_le_two).1
  have hmink_icc := eLpNorm_wassersteinDistOne_le_setIntegral_Icc_eLpNorm_cdf_sub (μ₀ := μ T)
    hK₁.nonneg hK₂.nonneg hK₂.measurable (h T) (hlaw.measurable_X T) (hlaw.measurable_Y T)
    hM (hY_bound T) (rescaledTime T t) x (hπ_supp T t x hx) one_le_two
  rw [hr2] at hmink_int hmink_icc
  set rate : ℝ := 1 / (√(T : ℝ) * h T * φ (h T)) + h T; have hrate_nn : 0 ≤ rate := by positivity
  refine hmink_icc.trans ((setIntegral_mono hmink_int.integrableOn
    (integrableOn_const (C := C_cdf * rate) (hs := measure_Icc_lt_top.ne))
    (fun y ↦ hT t ht x hx y)).trans ?_)
  simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]
  rw [show M - -M = 2 * M by ring, ENNReal.toReal_ofReal (by linarith)]; nlinarith
/-- Uniform expected `1`-Wasserstein rate `𝔼[W₁(π̂, π^\star)] = O(1 / (√T h φ(h)) + h)`. -/
theorem eventually_expected_wassersteinDistOne_le :
    ∃ C_W : ℝ, 0 < C_W ∧ ∀ᶠ T in atTop, ∀ t : Fin T,
      rescaledTime T t ∈ interiorTimeInterval C₁ (h T) → ∀ x ∈ S,
        ∫ ω, wassersteinDistOne
          (nwCondMeasure K₁ K₂ (h T) (fun a ↦ X T a ω) (fun a ↦ Y T a ω) (rescaledTime T t) x)
          (πStar T t x) ∂(μ T) ≤ C_W * (1 / (√(T : ℝ) * h T * φ (h T)) + h T) := by
  obtain ⟨C_W, hCW_pos, hev⟩ := eventually_l2Norm_wassersteinDistOne_le
    hls hρ hlaw hK₁ hK₂ hsb hvol hb hmix hq hM hY_bound hπ_supp
  refine ⟨C_W, hCW_pos, hev.mono fun T hT t ht x hx ↦ ?_⟩
  have : IsProbabilityMeasure (πStar T t x) :=
    @IsMarkovKernel.isProbabilityMeasure _ _ _ _ _ (hlaw.isMarkov T t) x
  exact (integral_le_eLpNorm_two_toReal
    (measurable_wassersteinDistOne_nwCondMeasure hK₁.nonneg hK₂.nonneg hK₂.measurable (h T)
      (hlaw.measurable_X T) (hlaw.measurable_Y T) (rescaledTime T t) x (πStar T t x))
    (memLp_wassersteinDistOne_nwCondMeasure hK₁.nonneg hK₂.nonneg hK₂.measurable (h T)
      (hlaw.measurable_X T) (hlaw.measurable_Y T) hM (hY_bound T)
      (rescaledTime T t) x (hπ_supp T t x hx) 2)).trans (hT t ht x hx)
/-- Uniform `O_P(1 / (√T h φ(h)) + h)` convergence of `W₁(π̂, π^\star)` on `InteriorSTParam`. -/
theorem isUniformBigOInProbability_wassersteinDistOne :
    IsUniformBigOInProbability μ
      (fun T (p_st : InteriorSTParam C₁ h S T) ω ↦ wassersteinDistOne
        (nwCondMeasure K₁ K₂ (h T) (fun a ↦ X T a ω) (fun a ↦ Y T a ω)
          (rescaledTime T p_st.1.1) p_st.1.2) (πStar T p_st.1.1 p_st.1.2))
      (fun T ↦ 1 / (√(T : ℝ) * h T * φ (h T)) + h T) := by
  obtain ⟨C_W, hCW_pos, hev⟩ := eventually_expected_wassersteinDistOne_le
    hls hρ hlaw hK₁ hK₂ hsb hvol hb hmix hq hM hY_bound hπ_supp
  refine uniformBigO_of_interior_abs_bound (eventually_rate_nonneg hsb hb) (fun T p_st ↦ ?_)
    ⟨C_W, hCW_pos, hev.mono fun T hT p_st ↦ by
      simpa only [abs_of_nonneg (wassersteinDistOne_nonneg _ _)] using
        hT p_st.1.1 p_st.2.1 p_st.1.2 p_st.2.2⟩
  have : IsProbabilityMeasure (πStar T p_st.1.1 p_st.1.2) :=
    @IsMarkovKernel.isProbabilityMeasure _ _ _ _ _ (hlaw.isMarkov T p_st.1.1) p_st.1.2
  exact (memLp_wassersteinDistOne_nwCondMeasure hK₁.nonneg hK₂.nonneg hK₂.measurable (h T)
    (hlaw.measurable_X T) (hlaw.measurable_Y T) hM (hY_bound T) (rescaledTime T p_st.1.1)
    p_st.1.2 (hπ_supp T p_st.1.1 p_st.1.2 p_st.2.2) 1).integrable le_rfl
/-- Uniform expected `W_r^r(π̂, π^\star)` rate `O(1 / (√T h φ(h)) + h)` for every `1 ≤ r`. -/
theorem eventually_expected_wassersteinDist_rpow_le {r : ℝ} (hr : 1 ≤ r) :
    ∃ C_r : ℝ, 0 < C_r ∧ ∀ᶠ T in atTop, ∀ t : Fin T,
      rescaledTime T t ∈ interiorTimeInterval C₁ (h T) → ∀ x ∈ S,
        ∫ ω, (wassersteinDist r
          (nwCondMeasure K₁ K₂ (h T) (fun a ↦ X T a ω) (fun a ↦ Y T a ω) (rescaledTime T t) x)
          (πStar T t x)) ^ r ∂(μ T) ≤ C_r * (1 / (√(T : ℝ) * h T * φ (h T)) + h T) := by
  obtain ⟨C_W, hCW_pos, hev⟩ := eventually_expected_wassersteinDistOne_le
    hls hρ hlaw hK₁ hK₂ hsb hvol hb hmix hq hM hY_bound hπ_supp
  have hfac_nn : 0 ≤ (2 * M) ^ (r - 1) := Real.rpow_nonneg (by positivity) _
  refine ⟨((2 * M) ^ (r - 1) + 1) * C_W, by positivity, ?_⟩
  filter_upwards [eventually_rate_nonneg hsb hb, hev] with T hrate_nn hT t ht x hx
  have : IsProbabilityMeasure (πStar T t x) :=
    @IsMarkovKernel.isProbabilityMeasure _ _ _ _ _ (hlaw.isMarkov T t) x
  have hint_r := integrable_wassersteinDist_rpow_nwCondMeasure hK₁.nonneg hK₂.nonneg
    hK₂.measurable (h T) (hlaw.measurable_X T) (hlaw.measurable_Y T) hM (hY_bound T)
    (rescaledTime T t) x hr (hπ_supp T t x hx)
  have hint_1 := (memLp_wassersteinDistOne_nwCondMeasure hK₁.nonneg hK₂.nonneg hK₂.measurable
    (h T) (hlaw.measurable_X T) (hlaw.measurable_Y T) hM (hY_bound T)
    (rescaledTime T t) x (hπ_supp T t x hx) 1).integrable le_rfl
  have hae := (ae_all_iff.mpr (hY_bound T)).mono fun ω hω ↦
    (wassersteinDist_rpow_le_of_support_Icc hM hr
      (nwCondMeasure_Icc_eq_one K₁ K₂ (h T) (fun a ↦ X T a ω) hM hω (rescaledTime T t) x)
      (hπ_supp T t x hx)).2
  have h1 := (integral_mono_ae hint_r (hint_1.const_mul _) hae).trans_eq (integral_const_mul _ _)
  nlinarith [mul_le_mul_of_nonneg_left (hT t ht x hx) hfac_nn]
/-- Uniform `O_P(1 / (√T h φ(h)) + h)` convergence of `W_r^r(π̂, π^\star)` for any `1 ≤ r`. -/
theorem isUniformBigOInProbability_wassersteinDist_rpow {r : ℝ} (hr : 1 ≤ r) :
    IsUniformBigOInProbability μ
      (fun T (p_st : InteriorSTParam C₁ h S T) ω ↦ (wassersteinDist r
        (nwCondMeasure K₁ K₂ (h T) (fun a ↦ X T a ω) (fun a ↦ Y T a ω)
          (rescaledTime T p_st.1.1) p_st.1.2) (πStar T p_st.1.1 p_st.1.2)) ^ r)
      (fun T ↦ 1 / (√(T : ℝ) * h T * φ (h T)) + h T) := by
  obtain ⟨C_r, hCr_pos, hev⟩ := eventually_expected_wassersteinDist_rpow_le
    hls hρ hlaw hK₁ hK₂ hsb hvol hb hmix hq hM hY_bound hπ_supp hr
  refine uniformBigO_of_interior_abs_bound (eventually_rate_nonneg hsb hb) (fun T p_st ↦ ?_)
    ⟨C_r, hCr_pos, hev.mono fun T hT p_st ↦ by
      simpa only [abs_of_nonneg (Real.rpow_nonneg (wassersteinDist_nonneg _ _ _) r)] using
        hT p_st.1.1 p_st.2.1 p_st.1.2 p_st.2.2⟩
  have : IsProbabilityMeasure (πStar T p_st.1.1 p_st.1.2) :=
    @IsMarkovKernel.isProbabilityMeasure _ _ _ _ _ (hlaw.isMarkov T p_st.1.1) p_st.1.2
  exact integrable_wassersteinDist_rpow_nwCondMeasure hK₁.nonneg hK₂.nonneg hK₂.measurable
    (h T) (hlaw.measurable_X T) (hlaw.measurable_Y T) hM (hY_bound T) (rescaledTime T p_st.1.1)
    p_st.1.2 hr (hπ_supp T p_st.1.1 p_st.1.2 p_st.2.2)
/-- Uniform expected `L¹` error bound `𝔼[|m̂ - m^\star|] = O(1 / (√T h φ(h)) + h)`. -/
theorem eventually_expected_abs_nwMean_sub_le :
    ∃ C_m : ℝ, 0 < C_m ∧ ∀ᶠ T in atTop, ∀ t : Fin T,
      rescaledTime T t ∈ interiorTimeInterval C₁ (h T) → ∀ x ∈ S,
        ∫ ω, |nwMean K₁ K₂ (h T) (fun a ↦ X T a ω) (fun a ↦ Y T a ω) (rescaledTime T t) x -
          condKernelMean πStar T t x| ∂(μ T) ≤
          C_m * (1 / (√(T : ℝ) * h T * φ (h T)) + h T) := by
  obtain ⟨C_W, hCW_pos, hev⟩ := eventually_expected_wassersteinDistOne_le
    hls hρ hlaw hK₁ hK₂ hsb hvol hb hmix hq hM hY_bound hπ_supp
  refine ⟨C_W, hCW_pos, hev.mono fun T hT t ht x hx ↦ ?_⟩
  have hmk : IsMarkovKernel (πStar T t) := hlaw.isMarkov T t
  have : IsProbabilityMeasure (πStar T t x) := @IsMarkovKernel.isProbabilityMeasure _ _ _ _ _ hmk x
  exact (integral_mono
    (integrable_nwMean_sub hK₁.nonneg hK₂.nonneg hK₂.measurable (h T)
      (hlaw.measurable_X T) (hlaw.measurable_Y T) hM (hY_bound T)
      (rescaledTime T t) t (hπ_supp T t x hx)).abs
    ((memLp_wassersteinDistOne_nwCondMeasure hK₁.nonneg hK₂.nonneg hK₂.measurable (h T)
      (hlaw.measurable_X T) (hlaw.measurable_Y T) hM (hY_bound T)
      (rescaledTime T t) x (hπ_supp T t x hx) 1).integrable le_rfl)
    fun ω ↦ abs_nwMean_sub_condKernelMean_le_wassersteinDistOne K₁ K₂ (h T) (fun a ↦ X T a ω)
      (fun a ↦ Y T a ω) (rescaledTime T t) t
      (integrable_id_of_Icc_eq_one (hπ_supp T t x hx))).trans (hT t ht x hx)
/-- Uniform `O_P(1 / (√T h φ(h)) + h)` convergence of `m̂ - m^\star` on `InteriorSTParam`. -/
theorem isUniformBigOInProbability_nwMean_sub :
    IsUniformBigOInProbability μ
      (fun T (p_st : InteriorSTParam C₁ h S T) ω ↦
        nwMean K₁ K₂ (h T) (fun a ↦ X T a ω) (fun a ↦ Y T a ω)
          (rescaledTime T p_st.1.1) p_st.1.2 - condKernelMean πStar T p_st.1.1 p_st.1.2)
      (fun T ↦ 1 / (√(T : ℝ) * h T * φ (h T)) + h T) := by
  obtain ⟨C_m, hCm_pos, hev⟩ := eventually_expected_abs_nwMean_sub_le
    hls hρ hlaw hK₁ hK₂ hsb hvol hb hmix hq hM hY_bound hπ_supp
  refine uniformBigO_of_interior_abs_bound (eventually_rate_nonneg hsb hb) (fun T p_st ↦ ?_)
    ⟨C_m, hCm_pos, hev.mono fun T hT p_st ↦ hT p_st.1.1 p_st.2.1 p_st.1.2 p_st.2.2⟩
  have : IsMarkovKernel (πStar T p_st.1.1) := hlaw.isMarkov T p_st.1.1
  exact integrable_nwMean_sub hK₁.nonneg hK₂.nonneg hK₂.measurable (h T)
    (hlaw.measurable_X T) (hlaw.measurable_Y T) hM (hY_bound T)
    (rescaledTime T p_st.1.1) p_st.1.1 (hπ_supp T p_st.1.1 p_st.1.2 p_st.2.2)
end CompactSupportRates

/-- Additive-regression specialization of `eventually_expected_wassersteinDistOne_le`. -/
theorem eventually_expected_wassersteinDistOne_le_of_additive
    {ε : ∀ T : ℕ, Fin T → Ω T → ℝ} {mStar : ℝ → ℋ → ℝ}
    (hls : IsLocallyStationaryArray X Xstat U μ ρ C_U) (hρ : 1 ≤ ρ)
    (hreg : ∀ T : ℕ, IsAdditiveRegression (X T) (Y T) (ε T) mStar (μ T))
    (hlaw : IsLipschitzCondLaw X Y μ πStar L_F) (hK₁ : IsSymmetricTimeKernel K₁ C₁ L₁)
    (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    (hsb : IsSmallBallProcess Xstat μ S φ ψ h₀ C_low C_high ψ_min ψ_max)
    (hvol : HasVolumetricSmallBall φ h₀ c_φ)
    (hb : IsRegularBandwidth h φ)
    (hmix_err : IsArithmeticBetaMixing (fun T a ω ↦ (X T a ω, ε T a ω)) μ A γ p ζ)
    {q : ℕ → ℕ} (hq : IsBlockingSeq h φ q) {M : ℝ} (hM : 0 ≤ M)
    (hY_bound : ∀ (T : ℕ) (a : Fin T), ∀ᵐ ω ∂(μ T), |Y T a ω| ≤ M)
    (hπ_supp : ∀ (T : ℕ) (t : Fin T), ∀ x ∈ S, πStar T t x (Set.Icc (-M) M) = 1) :
    ∃ C_W : ℝ, 0 < C_W ∧ ∀ᶠ T in atTop, ∀ t : Fin T,
      rescaledTime T t ∈ interiorTimeInterval C₁ (h T) → ∀ x ∈ S,
        ∫ ω, wassersteinDistOne
          (nwCondMeasure K₁ K₂ (h T) (fun a ↦ X T a ω) (fun a ↦ Y T a ω) (rescaledTime T t) x)
          (πStar T t x) ∂(μ T) ≤ C_W * (1 / (√(T : ℝ) * h T * φ (h T)) + h T) := by
  let Y' : ∀ T : ℕ, Fin T → Ω T → ℝ := fun T a ω ↦ mStar (rescaledTime T a) (X T a ω) + ε T a ω
  have hmix_Y' := hmix_err.pair_add_of_pair (fun T a ↦ (hreg T).measurable_mStar_comp a)
  have hlaw_Y' : IsLipschitzCondLaw X Y' μ πStar L_F := {
    measurable_X := hlaw.measurable_X, isMarkov := hlaw.isMarkov
    measurable_Y := fun T a ↦ measurable_snd.comp (hmix_Y'.measurable_W T a)
    cond_law := fun T a {Aset Bset} hA hB ↦ by
      have hae : (X T a ⁻¹' Aset ∩ Y' T a ⁻¹' Bset : Set (Ω T)) =ᵐ[μ T]
          (X T a ⁻¹' Aset ∩ Y T a ⁻¹' Bset) := ((hreg T).eq_add a).mono fun ω hω ↦ by
        change (X T a ω ∈ Aset ∧ Y' T a ω ∈ Bset) ↔ (X T a ω ∈ Aset ∧ Y T a ω ∈ Bset)
        dsimp only [Y']; rw [← hω]
      rw [measure_congr hae, hlaw.cond_law T a hA hB]
    L_F_nonneg := hlaw.L_F_nonneg, cdf_lipschitz := hlaw.cdf_lipschitz }
  have hY'_bound : ∀ (T : ℕ) (a : Fin T), ∀ᵐ ω ∂(μ T), |Y' T a ω| ≤ M := fun T a ↦ by
    filter_upwards [(hreg T).eq_add a, hY_bound T a] with ω hEq hB; dsimp only [Y']; rwa [← hEq]
  obtain ⟨C_W, hCW_pos, hev⟩ := eventually_expected_wassersteinDistOne_le
    hls hρ hlaw_Y' hK₁ hK₂ hsb hvol hb hmix_Y' hq hM hY'_bound hπ_supp
  refine ⟨C_W, hCW_pos, hev.mono fun T hT t ht x hx ↦ ?_⟩
  rw [integral_congr_ae (g := fun ω ↦ wassersteinDistOne
      (nwCondMeasure K₁ K₂ (h T) (fun a ↦ X T a ω) (fun a ↦ Y' T a ω) (rescaledTime T t) x)
      (πStar T t x))
    ((ae_all_iff.mpr fun a ↦ (hreg T).eq_add a).mono fun ω hω ↦ by dsimp only; rw [funext hω])]
  exact hT t ht x hx

section FractalRates
variable (hls : IsLocallyStationaryArray X Xstat U μ ρ C_U) (hρ : 1 ≤ ρ)
  (hlaw : IsLipschitzCondLaw X Y μ πStar L_F) (hK₁ : IsSymmetricTimeKernel K₁ C₁ L₁)
  (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
  (hsb : IsSmallBallProcess Xstat μ S φ ψ h₀ C_low C_high ψ_min ψ_max)
  (hmix : IsArithmeticBetaMixing (fun T a ω ↦ (X T a ω, Y T a ω)) μ A γ p ζ)
  {M : ℝ} (hM : 0 ≤ M) (hY_bound : ∀ (T : ℕ) (a : Fin T), ∀ᵐ ω ∂(μ T), |Y T a ω| ≤ M)
  (hπ_supp : ∀ (T : ℕ) (t : Fin T), ∀ x ∈ S, πStar T t x (Set.Icc (-M) M) = 1)
  {τ₀ ξ c_h C_h : ℝ} (hτ₀ : 1 < τ₀) (hξ_pos : 0 < ξ)
  (hξ_lt : ξ < 1 / (2 * (1 + τ₀))) (hφ : ∀ u ∈ Set.Ioc 0 h₀, φ u = u ^ τ₀)
  (hc_h : 0 < c_h) (hC_h : c_h ≤ C_h)
  (hh_rate : ∀ᶠ T : ℕ in atTop, c_h * (T : ℝ) ^ (-ξ) ≤ h T ∧ h T ≤ C_h * (T : ℝ) ^ (-ξ))
include hls hρ hlaw hK₁ hK₂ hsb hmix hM hY_bound hπ_supp hτ₀ hξ_pos hξ_lt hφ hc_h hC_h hh_rate

/-- Uniform expected `1`-Wasserstein rate `O(1 / T^(1/2 - ξ(1 + τ₀)) + 1 / T^ξ)` for fractal-type
processes (`φ(u) = u ^ τ₀` on `(0, h₀]`, `1 < τ₀`) with `c_h T^(-ξ) ≤ h_T ≤ C_h T^(-ξ)`. -/
theorem eventually_expected_wassersteinDistOne_fractal_le :
    ∃ C_frac : ℝ, 0 < C_frac ∧ ∀ᶠ T in atTop, ∀ t : Fin T,
      rescaledTime T t ∈ interiorTimeInterval C₁ (h T) → ∀ x ∈ S,
        ∫ ω, wassersteinDistOne
          (nwCondMeasure K₁ K₂ (h T) (fun a ↦ X T a ω) (fun a ↦ Y T a ω) (rescaledTime T t) x)
          (πStar T t x) ∂(μ T) ≤
          C_frac * (1 / (T : ℝ) ^ (1 / 2 - ξ * (1 + τ₀)) + 1 / (T : ℝ) ^ ξ) := by
  have hb := isRegularBandwidth_of_fractal_rate hτ₀ hξ_pos hξ_lt hsb.h₀_pos hφ hc_h hC_h hh_rate
  have hvol := hasVolumetricSmallBall_of_rpow (zero_lt_one.trans hτ₀) hφ
  obtain ⟨q, hq⟩ := exists_isBlockingSeq_of_isRegularBandwidth hb
  obtain ⟨C_W, hCW_pos, hev⟩ := eventually_expected_wassersteinDistOne_le
    hls hρ hlaw hK₁ hK₂ hsb hvol hb hmix hq hM hY_bound hπ_supp
  obtain ⟨K_f, hKf_pos, hfb⟩ := fractal_rate_bound_eventually hτ₀ hsb.h₀_pos hφ hc_h hC_h hb hh_rate
  refine ⟨C_W * K_f, mul_pos hCW_pos hKf_pos, ?_⟩
  filter_upwards [hev, hfb] with T hT hTf t ht x hx
  exact (hT t ht x hx).trans ((mul_le_mul_of_nonneg_left hTf hCW_pos.le).trans_eq (by ring))
/-- Uniform `O_P(1 / T^(1/2 - ξ(1 + τ₀)) + 1 / T^ξ)` convergence of `W₁(π̂, π^\star)` for
fractal-type processes across all interior grid parameters `InteriorSTParam C₁ h S T`. -/
theorem isUniformBigOInProbability_wassersteinDistOne_fractal :
    IsUniformBigOInProbability μ
      (fun T (p_st : InteriorSTParam C₁ h S T) ω ↦ wassersteinDistOne
        (nwCondMeasure K₁ K₂ (h T) (fun a ↦ X T a ω) (fun a ↦ Y T a ω)
          (rescaledTime T p_st.1.1) p_st.1.2) (πStar T p_st.1.1 p_st.1.2))
      (fun T ↦ 1 / (T : ℝ) ^ (1 / 2 - ξ * (1 + τ₀)) + 1 / (T : ℝ) ^ ξ) := by
  obtain ⟨C_frac, hCf_pos, hev⟩ := eventually_expected_wassersteinDistOne_fractal_le
    hls hρ hlaw hK₁ hK₂ hsb hmix hM hY_bound hπ_supp hτ₀ hξ_pos hξ_lt hφ hc_h hC_h hh_rate
  refine uniformBigO_of_interior_abs_bound
    (Eventually.of_forall fun T ↦ add_nonneg
      (div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg T) _))
      (div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg T) _)))
    (fun T p_st ↦ ?_)
    ⟨C_frac, hCf_pos, hev.mono fun T hT p_st ↦ by
      simpa only [abs_of_nonneg (wassersteinDistOne_nonneg _ _)] using
        hT p_st.1.1 p_st.2.1 p_st.1.2 p_st.2.2⟩
  have : IsProbabilityMeasure (πStar T p_st.1.1 p_st.1.2) :=
    @IsMarkovKernel.isProbabilityMeasure _ _ _ _ _ (hlaw.isMarkov T p_st.1.1) p_st.1.2
  exact (memLp_wassersteinDistOne_nwCondMeasure hK₁.nonneg hK₂.nonneg hK₂.measurable (h T)
    (hlaw.measurable_X T) (hlaw.measurable_Y T) hM (hY_bound T) (rescaledTime T p_st.1.1)
    p_st.1.2 (hπ_supp T p_st.1.1 p_st.1.2 p_st.2.2) 1).integrable le_rfl
end FractalRates
end MainConvergenceTheorems

/-! ### 3. Unconditional End-to-End Instantiations on Infinite-Dimensional `FnModelSpace` -/

section FnModelInstantiations
private abbrev fnLS := isLocallyStationaryArray_fnModelCovariate
private abbrev fnLaw := isLipschitzCondLaw_fnModel
private abbrev fnK1 := isSymmetricTimeKernel_fnModelTimeKernel
private abbrev fnK2 := isTypeIISpaceKernel_fnModelSpaceKernel
private abbrev fnSB := isSmallBallProcess_fnModelStatCovariate
private abbrev fnVol := hasVolumetricSmallBall_fnModelSmallBallPhi
private abbrev fnHB := isRegularBandwidth_fnModelBandwidth
private abbrev fnMix := isArithmeticBetaMixing_fnModelResponse
private abbrev fnBlk := isBlockingSeq_fnModelBlockingSeq
private lemma fnModel_supp (T : ℕ) (t : Fin T) (x : FnModelSpace) (_ : x ∈ fnModelSmallBallSet) :
    fnModelCondLaw T t x (Set.Icc (-2) 2) = 1 := fnModelCondLaw_Icc_eq_one T t x

/-- Unconditional numerator second-moment bound on `FnModelSpace` (`Lp ℝ 2 unitIntervalMeasure`). -/
theorem eventually_integral_fnModel_nwZ_sq_le :
    ∃ C_Z : ℝ, 0 < C_Z ∧ ∀ᶠ T in atTop, ∀ t : Fin T,
      rescaledTime T t ∈ interiorTimeInterval 1 (fnModelBandwidth T) →
      ∀ x ∈ fnModelSmallBallSet, ∀ y : ℝ,
        ∫ ω, (nwZ fnModelTimeKernel fnModelSpaceKernel (fnModelBandwidth T)
          (fnModelSmallBallPhi (fnModelBandwidth T)) (fun a ↦ fnModelCovariate T a ω)
          (fun a ↦ fnModelResponse T a ω) (rescaledTime T t) x y
          (cdf (fnModelCondLaw T t x) y)) ^ 2 ∂(fnModelMeasure T) ≤
          C_Z * (1 / ((T : ℝ) * (fnModelBandwidth T) ^ 2 *
            (fnModelSmallBallPhi (fnModelBandwidth T)) ^ 2) + (fnModelBandwidth T) ^ 2) :=
  eventually_integral_nwZ_sq_le_of_additive fnLS one_le_two isAdditiveRegression_fnModel fnLaw
    fnK1 fnK2 fnSB fnHB isArithmeticBetaMixing_fnModelNoise fnBlk
/-- Unconditional expected `1`-Wasserstein convergence rate on `FnModelSpace`. -/
theorem eventually_expected_fnModel_wassersteinDistOne_le :
    ∃ C_W : ℝ, 0 < C_W ∧ ∀ᶠ T in atTop, ∀ t : Fin T,
      rescaledTime T t ∈ interiorTimeInterval 1 (fnModelBandwidth T) →
      ∀ x ∈ fnModelSmallBallSet,
        ∫ ω, wassersteinDistOne
          (nwCondMeasure fnModelTimeKernel fnModelSpaceKernel (fnModelBandwidth T)
            (fun a ↦ fnModelCovariate T a ω) (fun a ↦ fnModelResponse T a ω)
            (rescaledTime T t) x) (fnModelCondLaw T t x) ∂(fnModelMeasure T) ≤
          C_W * (1 / (√(T : ℝ) * fnModelBandwidth T *
            fnModelSmallBallPhi (fnModelBandwidth T)) + fnModelBandwidth T) :=
  eventually_expected_wassersteinDistOne_le_of_additive fnLS one_le_two isAdditiveRegression_fnModel
    fnLaw fnK1 fnK2 fnSB fnVol fnHB isArithmeticBetaMixing_fnModelNoise fnBlk zero_le_two
    ae_abs_fnModelResponse_le fnModel_supp
/-- Unconditional `L²` norm convergence rate for `W₁` on `FnModelSpace`. -/
theorem eventually_l2Norm_fnModel_wassersteinDistOne_le :
    ∃ C_W : ℝ, 0 < C_W ∧ ∀ᶠ T in atTop, ∀ t : Fin T,
      rescaledTime T t ∈ interiorTimeInterval 1 (fnModelBandwidth T) →
      ∀ x ∈ fnModelSmallBallSet,
        (eLpNorm (fun ω ↦ wassersteinDistOne
          (nwCondMeasure fnModelTimeKernel fnModelSpaceKernel (fnModelBandwidth T)
            (fun a ↦ fnModelCovariate T a ω) (fun a ↦ fnModelResponse T a ω)
            (rescaledTime T t) x) (fnModelCondLaw T t x)) 2 (fnModelMeasure T)).toReal ≤
          C_W * (1 / (√(T : ℝ) * fnModelBandwidth T *
            fnModelSmallBallPhi (fnModelBandwidth T)) + fnModelBandwidth T) :=
  eventually_l2Norm_wassersteinDistOne_le fnLS one_le_two fnLaw fnK1 fnK2 fnSB fnVol fnHB fnMix
    fnBlk zero_le_two ae_abs_fnModelResponse_le fnModel_supp
/-- Unconditional uniform `O_P` `1`-Wasserstein convergence rate on `FnModelSpace`. -/
theorem isUniformBigOInProbability_fnModel_wassersteinDistOne :
    IsUniformBigOInProbability fnModelMeasure
      (fun T (p_st : InteriorSTParam 1 fnModelBandwidth fnModelSmallBallSet T) ω ↦
        wassersteinDistOne
          (nwCondMeasure fnModelTimeKernel fnModelSpaceKernel (fnModelBandwidth T)
            (fun a ↦ fnModelCovariate T a ω) (fun a ↦ fnModelResponse T a ω)
            (rescaledTime T p_st.1.1) p_st.1.2) (fnModelCondLaw T p_st.1.1 p_st.1.2))
      (fun T ↦ 1 / (√(T : ℝ) * fnModelBandwidth T *
        fnModelSmallBallPhi (fnModelBandwidth T)) + fnModelBandwidth T) :=
  isUniformBigOInProbability_wassersteinDistOne fnLS one_le_two fnLaw fnK1 fnK2 fnSB fnVol fnHB
    fnMix fnBlk zero_le_two ae_abs_fnModelResponse_le fnModel_supp
/-- Unconditional expected `W_r^r` convergence rate on `FnModelSpace` for every `1 ≤ r`. -/
theorem eventually_expected_fnModel_wassersteinDist_rpow_le {r : ℝ} (hr : 1 ≤ r) :
    ∃ C_r : ℝ, 0 < C_r ∧ ∀ᶠ T in atTop, ∀ t : Fin T,
      rescaledTime T t ∈ interiorTimeInterval 1 (fnModelBandwidth T) →
      ∀ x ∈ fnModelSmallBallSet,
        ∫ ω, (wassersteinDist r
          (nwCondMeasure fnModelTimeKernel fnModelSpaceKernel (fnModelBandwidth T)
            (fun a ↦ fnModelCovariate T a ω) (fun a ↦ fnModelResponse T a ω)
            (rescaledTime T t) x) (fnModelCondLaw T t x)) ^ r ∂(fnModelMeasure T) ≤
          C_r * (1 / (√(T : ℝ) * fnModelBandwidth T *
            fnModelSmallBallPhi (fnModelBandwidth T)) + fnModelBandwidth T) :=
  eventually_expected_wassersteinDist_rpow_le fnLS one_le_two fnLaw fnK1 fnK2 fnSB fnVol fnHB fnMix
    fnBlk zero_le_two ae_abs_fnModelResponse_le fnModel_supp hr
/-- Unconditional expected `L¹` convergence rate for `nwMean` against `fnModelMeanFn`. -/
theorem eventually_expected_fnModel_nwMean_sub_le :
    ∃ C_m : ℝ, 0 < C_m ∧ ∀ᶠ T in atTop, ∀ t : Fin T,
      rescaledTime T t ∈ interiorTimeInterval 1 (fnModelBandwidth T) →
      ∀ x ∈ fnModelSmallBallSet,
        ∫ ω, |nwMean fnModelTimeKernel fnModelSpaceKernel (fnModelBandwidth T)
          (fun a ↦ fnModelCovariate T a ω) (fun a ↦ fnModelResponse T a ω)
          (rescaledTime T t) x - fnModelMeanFn (rescaledTime T t) x| ∂(fnModelMeasure T) ≤
          C_m * (1 / (√(T : ℝ) * fnModelBandwidth T *
            fnModelSmallBallPhi (fnModelBandwidth T)) + fnModelBandwidth T) := by
  obtain ⟨C_m, hCm_pos, hev⟩ := eventually_expected_abs_nwMean_sub_le fnLS one_le_two fnLaw fnK1
    fnK2 fnSB fnVol fnHB fnMix fnBlk zero_le_two ae_abs_fnModelResponse_le fnModel_supp
  exact ⟨C_m, hCm_pos, hev.mono fun T hT t ht x hx ↦ by
    simpa only [condKernelMean_fnModelCondLaw] using hT t ht x hx⟩
private lemma eventually_fnModelBandwidth_two_sided :
    ∀ᶠ T : ℕ in atTop,
      (2 : ℝ) ^ (-(1 / 8 : ℝ)) * (T : ℝ) ^ (-(1 / 8 : ℝ)) ≤ fnModelBandwidth T ∧
        fnModelBandwidth T ≤ 1 * (T : ℝ) ^ (-(1 / 8 : ℝ)) := by
  filter_upwards [eventually_ge_atTop 2] with T hT2
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hT2_pos : (0 : ℝ) < ((T + 2 : ℕ) : ℝ) := by positivity
  have hlo_base : ((T + 2 : ℕ) : ℝ) ≤ 2 * (T : ℝ) := by exact_mod_cast (by omega : T + 2 ≤ 2 * T)
  have hpow_hi := Real.rpow_le_rpow hT2_pos.le hlo_base (by norm_num : (0 : ℝ) ≤ 1 / 8)
  have hpow_lo := Real.rpow_le_rpow hT_pos.le
    (by exact_mod_cast Nat.le_add_right T 2 : (T : ℝ) ≤ ((T + 2 : ℕ) : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 8)
  rw [fnModelBandwidth_def]; refine ⟨?_, ?_⟩
  · calc (2 : ℝ) ^ (-(1 / 8 : ℝ)) * (T : ℝ) ^ (-(1 / 8 : ℝ))
        = ((2 * (T : ℝ)) ^ (1 / 8 : ℝ))⁻¹ := by
          rw [Real.mul_rpow zero_le_two hT_pos.le, mul_inv,
            Real.rpow_neg zero_le_two, Real.rpow_neg hT_pos.le]
      _ ≤ (((T + 2 : ℕ) : ℝ) ^ (1 / 8 : ℝ))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos hT2_pos _) hpow_hi
      _ = ((T + 2 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) := (Real.rpow_neg hT2_pos.le _).symm
  · calc ((T + 2 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))
        = (((T + 2 : ℕ) : ℝ) ^ (1 / 8 : ℝ))⁻¹ := Real.rpow_neg hT2_pos.le _
      _ ≤ ((T : ℝ) ^ (1 / 8 : ℝ))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hT_pos _) hpow_lo
      _ = 1 * (T : ℝ) ^ (-(1 / 8 : ℝ)) := by rw [one_mul, Real.rpow_neg hT_pos.le]
/-- Unconditional explicit polynomial `O(T ^ (-1 / 8))` (`τ₀ = 2`, `ξ = 1 / 8`) expected
`1`-Wasserstein rate on `FnModelSpace`, paired with interior spatio-temporal nonemptiness. -/
theorem eventually_expected_fnModel_wassersteinDistOne_fractal_le :
    ∃ C_W : ℝ, 0 < C_W ∧ ∀ᶠ T in atTop,
      Nonempty (InteriorSTParam 1 fnModelBandwidth fnModelSmallBallSet T) ∧
      ∀ t : Fin T, rescaledTime T t ∈ interiorTimeInterval 1 (fnModelBandwidth T) →
      ∀ x ∈ fnModelSmallBallSet,
        ∫ ω, wassersteinDistOne
          (nwCondMeasure fnModelTimeKernel fnModelSpaceKernel (fnModelBandwidth T)
            (fun a ↦ fnModelCovariate T a ω) (fun a ↦ fnModelResponse T a ω)
            (rescaledTime T t) x) (fnModelCondLaw T t x) ∂(fnModelMeasure T) ≤
          C_W * (T : ℝ) ^ (-1 / 8 : ℝ) := by
  have hc_le_one : (2 : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 1 := (Real.rpow_neg zero_le_two _).le.trans
    (inv_le_one_of_one_le₀ (Real.one_le_rpow one_le_two (by norm_num)))
  obtain ⟨C_f, hCf_pos, hev⟩ := eventually_expected_wassersteinDistOne_fractal_le
    fnLS one_le_two fnLaw fnK1 fnK2 fnSB fnMix zero_le_two ae_abs_fnModelResponse_le fnModel_supp
    (τ₀ := 2) (ξ := 1 / 8) (c_h := (2 : ℝ) ^ (-(1 / 8 : ℝ))) (C_h := 1)
    one_lt_two (by norm_num) (by norm_num)
    (fun u _ ↦ by rw [fnModelSmallBallPhi_apply, Real.rpow_two])
    (Real.rpow_pos_of_pos zero_lt_two _) hc_le_one eventually_fnModelBandwidth_two_sided
  refine ⟨2 * C_f, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_nonempty_fnModel_interiorSTParam, hev]
    with T _ hne hT
  refine ⟨hne, fun t ht x hx ↦ (hT t ht x hx).trans_eq ?_⟩
  rw [show (1 / 2 - (1 / 8 : ℝ) * (1 + 2)) = (1 / 8 : ℝ) by norm_num,
    show (-1 / 8 : ℝ) = -(1 / 8 : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg T), ← one_div]
  ring
end FnModelInstantiations

end Papers.arxiv_2504_06453
end
