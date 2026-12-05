module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Maleki Almani, "Insights into
   Tail-Based and Order Statistics", arXiv:2511.04784, https://arxiv.org/abs/2511.04784.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2511_04784.AsymptoticNumerator
public import Papers.arxiv_2511_04784.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Independence.InfinitePi

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Dirac

/-!
# Explicit Counterexamples to Theorem 5.1 of arXiv:2511.04784

Explicit counterexamples demonstrating the two statement discrepancies in Theorem 5.1
(`\label{thm: asymp.norm}`, display `(5.2)`) of Hamidreza Maleki Almani, *Insights into Tail-Based
and Order Statistics* (`arXiv:2511.04784`), formalized in Lean with standard Lean axioms.

We establish:
1. **Asymptotic variance discrepancy on `uniformMeasure 0 1` at $p = 1/2$**
   (`exists_uniform_orderStatTailMean_variance_limit_ne_formula`): on the canonical i.i.d. sequence
   with marginal $\mu = \mathrm{uniformMeasure}\; 0\; 1$, all standing hypotheses of Theorem 5.1
   hold (`IsProbabilityMeasure μ`, `NullSingletonClass μ`, `MemLp id 2 μ`, `Continuous (cdf μ)`,
   $\mu.\mathrm{quantile}(1/2) = 1/2$, and right-uniqueness `∀ ε > 0, 1/2 < cdf μ (1/2 + ε)`),
   yet the rescaled variance $n \cdot \mathrm{Var}(U_n(1/2))$ converges to
   $\mathrm{centeredTailVariance}\; \mu\; (1/2) = 5/192$ rather than the paper's formula
   $(b^+_{1/2})^2 + (b^-_{1/2})^2 + 2 a^+_{1/2} a^-_{1/2} = \mathrm{tailVariance}\; \mu\; (1/2) =
   29/192$, and $\sqrt{n}(U_n(1/2) - a_{1/2})$ does not converge in distribution to
   $\mathcal{N}(0, 29/192)$.
2. **Non-Gaussian limit on a continuous-CDF bimodal plateau law at $p = 1/2$**
   (`exists_continuousCdf_plateau_not_tendstoInDistribution_gaussian`): for the atomless
   square-integrable Borel probability law $\mu_{\mathrm{plat}}$ obtained by mixing
   $\mathrm{uniformMeasure}\; 0\; 1$ and $\mathrm{uniformMeasure}\; 2\; 3$ with weights $1/2$ each,
   `cdf μ_plat` is continuous everywhere and equals $1/2$ on $[1, 2]$, so
   $\mu_{\mathrm{plat}}.\mathrm{quantile}(1/2) = 1$ and $a_1 = 5/4$, while along the odd
   subsequence $n = 2m + 1$ the fluctuations $\sqrt{n}(U_n(1/2) - 5/4)$ fail to converge in
   distribution to $\mathcal{N}(0, v)$ for every $v \in \mathbb{R}_{\ge 0}$.

## Main declarations

* `Papers.«arxiv-2511.04784».tailMoment_uniformMeasure_zero_one_half`,
  `Papers.«arxiv-2511.04784».tailSecondMoment_uniformMeasure_zero_one_half`,
  `Papers.«arxiv-2511.04784».tailVariance_uniformMeasure_zero_one_half`,
  `Papers.«arxiv-2511.04784».centeredTailVariance_uniformMeasure_zero_one_half`: exact tail
  moment and variance values for $\mathrm{uniformMeasure}\; 0\; 1$ at $q_{1/2} = 1/2$.
* `Papers.«arxiv-2511.04784».exists_uniform_orderStatTailMean_variance_limit_ne_formula`:
  counterexample to the asymptotic variance formula $(b^+_{q_p})^2 + (b^-_{q_p})^2 + 2 a^+_{q_p}
  a^-_{q_p}$ in Theorem 5.1.
* `Papers.«arxiv-2511.04784».bimodalPlateauMeasure`,
  `Papers.«arxiv-2511.04784».exists_continuousCdf_plateau_not_tendstoInDistribution_gaussian`:
  continuous-CDF quantile-plateau counterexample showing that asymptotic normality fails without
  right-uniqueness of the population quantile.

## Source correspondence

From `Ptail.tex` (`arXiv:2511.04784`, Section 5
`\label{sect: Asymp.Dist.Num}`, Theorem 5.1 `\label{thm: asymp.norm}`, lines 718–726):
* Formalizes the two explicit counterexamples documented in `README.md#formalization-notes`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2511_04784

/-! ### 1. Asymptotic Variance Discrepancy on `uniformMeasure 0 1` at `p = 1/2` -/

/-- `TauCeti.Probability.uniformMeasure 0 1` has no point masses. -/
theorem nullSingletonClass_uniformMeasure_zero_one :
    NullSingletonClass (TauCeti.Probability.uniformMeasure 0 1) where
  measure_singleton x := by
    rw [TauCeti.Probability.uniformMeasure_apply]
    have hsub : ({x} : Set ℝ) ∩ Set.Ioc 0 1 ⊆ {x} := Set.inter_subset_left
    have hvol : volume (({x} : Set ℝ) ∩ Set.Ioc 0 1) = 0 :=
      measure_mono_null hsub Real.volume_singleton
    simp [hvol]

/-- The identity function is square-integrable under `TauCeti.Probability.uniformMeasure 0 1`. -/
theorem memLp_id_two_uniformMeasure_zero_one :
    MemLp id 2 (TauCeti.Probability.uniformMeasure 0 1) := by
  refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 0) (b := 1)] with x hx
  rw [id_eq, Real.norm_eq_abs, abs_of_pos hx.1]
  exact hx.2

/-- The population median of `TauCeti.Probability.uniformMeasure 0 1` is `1 / 2`. -/
theorem quantile_uniformMeasure_zero_one_half :
    (TauCeti.Probability.uniformMeasure 0 1).quantile (1 / 2) = 1 / 2 := by
  rw [MeasureTheory.Measure.quantile_def]
  have hset : {x : ℝ | 1 / 2 ≤ ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 1) x} =
      Set.Ici (1 / 2) := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_Ici,
      TauCeti.Probability.cdf_uniformMeasure (a := 0) (b := 1) zero_lt_one]
    split_ifs with hx0 hx1 <;> constructor <;> intro h <;> linarith
  rw [hset, csInf_Ici]

/-- Right-uniqueness of the population median `1 / 2` for
`TauCeti.Probability.uniformMeasure 0 1`. -/
theorem rightUnique_cdf_uniformMeasure_zero_one_half :
    ∀ ε > 0, (1 / 2 : ℝ) <
      ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 1) (1 / 2 + ε) := by
  intro ε hε
  rw [TauCeti.Probability.cdf_uniformMeasure (a := 0) (b := 1) zero_lt_one]
  split_ifs with hx0 hx1 <;> linarith

private lemma intervalIntegral_indicator_Ici_half {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ x in (0 : ℝ)..1, (Set.Ici (1 / 2 : ℝ)).indicator g x) = ∫ x in (1 / 2 : ℝ)..1, g x := by
  have hae0 : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) (1 / 2) →
      (Set.Ici (1 / 2 : ℝ)).indicator g x = 0 := by
    have hne : ∀ᵐ x ∂volume, x ≠ (1 / 2 : ℝ) := by rw [ae_iff]; simp
    refine hne.mono fun x hx hmem ↦ ?_
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hmem
    have hlt : x < 1 / 2 := lt_of_le_of_ne hmem.2 hx
    exact indicator_of_notMem (fun hm ↦ not_lt_of_ge (Set.mem_Ici.mp hm) hlt) g
  have hae1 : ∀ᵐ x ∂volume, x ∈ Set.uIoc (1 / 2 : ℝ) 1 →
      (Set.Ici (1 / 2 : ℝ)).indicator g x = g x := by
    refine Eventually.of_forall fun x hx ↦ ?_
    rw [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
    exact indicator_of_mem (Set.mem_Ici.mpr hx.1.le) g
  have hint0 : IntervalIntegrable ((Set.Ici (1 / 2 : ℝ)).indicator g) volume 0 (1 / 2) := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    rw [EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    exact hae0.mono fun x hx hmem ↦ (hx hmem).symm
  have hint1 : IntervalIntegrable ((Set.Ici (1 / 2 : ℝ)).indicator g) volume (1 / 2) 1 := by
    refine (hg.intervalIntegrable _ _).congr_ae ?_
    rw [EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    exact hae1.mono fun x hx hmem ↦ (hx hmem).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hint0 hint1,
    intervalIntegral.integral_congr_ae hae0, intervalIntegral.integral_zero, zero_add,
    intervalIntegral.integral_congr_ae hae1]

/-- For $\mu = \mathrm{uniformMeasure}\; 0\; 1$, `tailMoment μ (1 / 2) = 3 / 8`. -/
theorem tailMoment_uniformMeasure_zero_one_half :
    tailMoment (TauCeti.Probability.uniformMeasure 0 1) (1 / 2) = 3 / 8 := by
  rw [tailMoment_apply, TauCeti.Probability.integral_uniformMeasure zero_le_one,
    intervalIntegral_indicator_Ici_half continuous_id]
  simp_rw [id_eq]
  rw [integral_id]
  norm_num

/-- For $\mu = \mathrm{uniformMeasure}\; 0\; 1$, `tailSecondMoment μ (1 / 2) = 7 / 24`. -/
theorem tailSecondMoment_uniformMeasure_zero_one_half :
    tailSecondMoment (TauCeti.Probability.uniformMeasure 0 1) (1 / 2) = 7 / 24 := by
  rw [tailSecondMoment_apply, TauCeti.Probability.integral_uniformMeasure zero_le_one,
    intervalIntegral_indicator_Ici_half (continuous_pow 2), integral_pow]
  norm_num

/-- For $\mu = \mathrm{uniformMeasure}\; 0\; 1$, `tailVariance μ (1 / 2) = 29 / 192`. -/
theorem tailVariance_uniformMeasure_zero_one_half :
    tailVariance (TauCeti.Probability.uniformMeasure 0 1) (1 / 2) = 29 / 192 := by
  rw [tailVariance_eq_tailSecondMoment_sub_sq memLp_id_two_uniformMeasure_zero_one (1 / 2),
    tailSecondMoment_uniformMeasure_zero_one_half, tailMoment_uniformMeasure_zero_one_half]
  norm_num

/-- For $\mu = \mathrm{uniformMeasure}\; 0\; 1$, the paper's asymptotic variance expression
$(b^+_{1/2})^2 + (b^-_{1/2})^2 + 2 a^+_{1/2} a^-_{1/2}$ evaluates to `29 / 192`. -/
theorem tailPosStd_sq_add_tailNegStd_sq_add_two_mul_uniformMeasure_zero_one_half :
    tailPosStd (TauCeti.Probability.uniformMeasure 0 1) (1 / 2) ^ 2 +
      tailNegStd (TauCeti.Probability.uniformMeasure 0 1) (1 / 2) ^ 2 +
      2 * tailPosMean (TauCeti.Probability.uniformMeasure 0 1) (1 / 2) *
        tailNegMean (TauCeti.Probability.uniformMeasure 0 1) (1 / 2) = 29 / 192 := by
  rw [tailPosStd_sq_add_tailNegStd_sq_add_two_mul memLp_id_two_uniformMeasure_zero_one (1 / 2),
    tailVariance_uniformMeasure_zero_one_half]

/-- For $\mu = \mathrm{uniformMeasure}\; 0\; 1$, `centeredTailVariance μ (1 / 2) = 5 / 192`. -/
theorem centeredTailVariance_uniformMeasure_zero_one_half :
    centeredTailVariance (TauCeti.Probability.uniformMeasure 0 1) (1 / 2) = 5 / 192 := by
  let μ := TauCeti.Probability.uniformMeasure 0 1
  let w : ℝ → ℝ := (Set.Ici (1 / 2 : ℝ)).indicator (fun t ↦ t - 1 / 2)
  have hw_lp : MemLp w 2 μ := by
    have heq : w = (Set.Ici (1 / 2 : ℝ)).indicator id -
        (Set.Ici (1 / 2 : ℝ)).indicator (fun _ ↦ (1 / 2 : ℝ)) := by
      ext x
      change (Set.Ici (1 / 2 : ℝ)).indicator (fun t : ℝ ↦ t - 1 / 2) x =
        (Set.Ici (1 / 2 : ℝ)).indicator id x -
          (Set.Ici (1 / 2 : ℝ)).indicator (fun _ ↦ (1 / 2 : ℝ)) x
      by_cases hx : (1 / 2 : ℝ) ≤ x
      · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hx), Set.indicator_of_mem (Set.mem_Ici.mpr hx),
          Set.indicator_of_mem (Set.mem_Ici.mpr hx), id_eq]
      · rw [Set.indicator_of_notMem (mt Set.mem_Ici.mp hx),
          Set.indicator_of_notMem (mt Set.mem_Ici.mp hx),
          Set.indicator_of_notMem (mt Set.mem_Ici.mp hx), sub_zero]
    rw [heq]
    exact (memLp_id_two_uniformMeasure_zero_one.indicator measurableSet_Ici.nullMeasurableSet).sub
      (MemLp.indicator measurableSet_Ici.nullMeasurableSet (memLp_const (1 / 2 : ℝ)))
  have hw_mean : (∫ x, w x ∂μ) = 1 / 8 := by
    dsimp [w, μ]
    have hc1 : Continuous (fun t : ℝ ↦ t - 1 / 2) := continuous_id.sub continuous_const
    rw [TauCeti.Probability.integral_uniformMeasure zero_le_one,
      intervalIntegral_indicator_Ici_half hc1]
    change (1 - 0 : ℝ)⁻¹ • ∫ x in (1 / 2 : ℝ)..1, (x - 1 / 2) = 1 / 8
    rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x) (1 / 2 : ℝ), integral_id]
    norm_num
  have hw_sq : (∫ x, (w ^ 2) x ∂μ) = 1 / 24 := by
    have hsq_eq : (w ^ 2) = (Set.Ici (1 / 2 : ℝ)).indicator (fun t : ℝ ↦ (t - 1 / 2) ^ 2) := by
      ext x
      change ((Set.Ici (1 / 2 : ℝ)).indicator (fun t : ℝ ↦ t - 1 / 2) x) ^ 2 =
        (Set.Ici (1 / 2 : ℝ)).indicator (fun t : ℝ ↦ (t - 1 / 2) ^ 2) x
      by_cases hx : (1 / 2 : ℝ) ≤ x
      · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hx), Set.indicator_of_mem (Set.mem_Ici.mpr hx)]
      · rw [Set.indicator_of_notMem (mt Set.mem_Ici.mp hx),
          Set.indicator_of_notMem (mt Set.mem_Ici.mp hx), sq, zero_mul]
    rw [hsq_eq]
    dsimp [μ]
    have hc2 : Continuous (fun t : ℝ ↦ (t - 1 / 2) ^ 2) :=
      (continuous_id.sub continuous_const).pow 2
    rw [TauCeti.Probability.integral_uniformMeasure zero_le_one,
      intervalIntegral_indicator_Ici_half hc2]
    change (1 - 0 : ℝ)⁻¹ • ∫ x in (1 / 2 : ℝ)..1, (x - 1 / 2) ^ 2 = 1 / 24
    rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ 2) (1 / 2 : ℝ), integral_pow]
    norm_num
  rw [centeredTailVariance_apply, ProbabilityTheory.variance_eq_sub hw_lp, hw_sq, hw_mean]
  norm_num

private lemma integral_gaussianPDFReal_Icc_ge {w : ℝ≥0} (hw : 0 < (w : ℝ))
    {a b c M : ℝ} (hab : a ≤ b)
    (hsq : ∀ x ∈ Set.Icc a b, x ^ 2 / (2 * (w : ℝ)) ≤ c)
    (hexp : Real.exp c ≤ M) :
    (b - a) / (√(2 * Real.pi * (w : ℝ)) * M) ≤
      (ProbabilityTheory.gaussianReal 0 w).real (Set.Icc a b) := by
  have hw_ne : w ≠ 0 := NNReal.coe_ne_zero.mp hw.ne'
  have hsqrt_pos : 0 < √(2 * Real.pi * (w : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hpt : ∀ x ∈ Set.Icc a b,
      (√(2 * Real.pi * (w : ℝ)) * M)⁻¹ ≤ ProbabilityTheory.gaussianPDFReal 0 w x := by
    intro x hx
    rw [ProbabilityTheory.gaussianPDFReal_def]
    simp only [sub_zero, neg_div]
    have hexp_ge : M⁻¹ ≤ Real.exp (-(x ^ 2 / (2 * (w : ℝ)))) := by
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) ((Real.exp_le_exp.mpr (hsq x hx)).trans hexp)
    calc (√(2 * Real.pi * (w : ℝ)) * M)⁻¹
        = (√(2 * Real.pi * (w : ℝ)))⁻¹ * M⁻¹ := mul_inv _ _
      _ ≤ (√(2 * Real.pi * (w : ℝ)))⁻¹ * Real.exp (-(x ^ 2 / (2 * (w : ℝ)))) :=
          mul_le_mul_of_nonneg_left hexp_ge (inv_nonneg.mpr hsqrt_pos.le)
  have hint_const :
      IntegrableOn (fun _ : ℝ ↦ (√(2 * Real.pi * (w : ℝ)) * M)⁻¹) (Set.Icc a b) volume :=
    integrableOn_const (by simp)
  have hint_pdf : IntegrableOn (ProbabilityTheory.gaussianPDFReal 0 w) (Set.Icc a b) volume :=
    (ProbabilityTheory.integrable_gaussianPDFReal 0 w).integrableOn
  have hle_int : (b - a) / (√(2 * Real.pi * (w : ℝ)) * M) ≤
      ∫ x in Set.Icc a b, ProbabilityTheory.gaussianPDFReal 0 w x := by
    have hc_int : (∫ _x in Set.Icc a b, (√(2 * Real.pi * (w : ℝ)) * M)⁻¹) =
        (b - a) / (√(2 * Real.pi * (w : ℝ)) * M) := by
      rw [integral_const, MeasureTheory.Measure.real_def, MeasureTheory.Measure.restrict_apply_univ,
        Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul, div_eq_mul_inv]
    rw [← hc_int]
    exact setIntegral_mono_on hint_const hint_pdf measurableSet_Icc hpt
  rw [MeasureTheory.Measure.real, ProbabilityTheory.gaussianReal_apply_eq_integral 0 hw_ne,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ ↦
      ProbabilityTheory.gaussianPDFReal_nonneg 0 w x)]
  exact hle_int

private lemma cdf_gaussianReal_div_sqrt (u : ℝ≥0) (hu : 0 < (u : ℝ)) (c : ℝ) :
    ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 u) c =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (c / √(u : ℝ)) := by
  have hlaw : ProbabilityTheory.HasLaw (fun x : ℝ ↦ √(u : ℝ) * x)
      (ProbabilityTheory.gaussianReal 0 u) (ProbabilityTheory.gaussianReal 0 1) := by
    have hmul := ProbabilityTheory.gaussianReal_const_mul
      (ProbabilityTheory.HasLaw.id (μ := ProbabilityTheory.gaussianReal 0 1)) (√(u : ℝ))
    have hv_eq : (⟨√(u : ℝ) ^ 2, sq_nonneg _⟩ : ℝ≥0) * 1 = u := by
      apply NNReal.coe_injective
      change √(u : ℝ) ^ 2 * 1 = (u : ℝ)
      rw [Real.sq_sqrt hu.le, mul_one]
    simpa [hv_eq] using hmul
  have hpre : (fun x : ℝ ↦ √(u : ℝ) * x) ⁻¹' Set.Iic c = Set.Iic (c / √(u : ℝ)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic]
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hu), mul_comm]
  rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real, ← hlaw.map_eq,
    MeasureTheory.Measure.real, MeasureTheory.Measure.real,
    MeasureTheory.Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic, hpre]

private lemma var_le_of_cdf_gaussianReal_one_ge {v w : ℝ≥0} (hw : 0 < (w : ℝ))
    (hcdf : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 w) 1 ≤
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 v) 1) :
    v ≤ w := by
  by_cases hv0 : v = 0
  · subst hv0; exact bot_le
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv0)
  by_contra hlt
  push Not at hlt
  have hlt_real : (w : ℝ) < (v : ℝ) := hlt
  have ha_lt_b : 1 / √(v : ℝ) < 1 / √(w : ℝ) :=
    one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hw) (Real.sqrt_lt_sqrt hw.le hlt_real)
  rw [cdf_gaussianReal_div_sqrt w hw 1, cdf_gaussianReal_div_sqrt v hv_pos 1] at hcdf
  let γ := ProbabilityTheory.gaussianReal 0 1
  have hIoc_pos : 0 < γ.real (Set.Ioc (1 / √(v : ℝ)) (1 / √(w : ℝ))) := by
    have hge := integral_gaussianPDFReal_Icc_ge (w := 1) zero_lt_one ha_lt_b.le
      (fun x hx ↦ by
        have hx0 : 0 ≤ x := le_trans (by positivity) hx.1
        have hx2 : x ^ 2 ≤ (1 / √(w : ℝ)) ^ 2 := sq_le_sq' (by linarith [hx.2]) hx.2
        change x ^ 2 / (2 * (1 : ℝ)) ≤ (1 / √(w : ℝ)) ^ 2 / (2 * (1 : ℝ))
        linarith)
      le_rfl
    let _ : NullSingletonClass γ := ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
    rw [← measureReal_congr Ioc_ae_eq_Icc] at hge
    simp only [NNReal.coe_one] at hge
    have hpos_lhs : 0 < (1 / √(w : ℝ) - 1 / √(v : ℝ)) /
        (√(2 * Real.pi * (1 : ℝ)) * Real.exp ((1 / √(w : ℝ)) ^ 2 / (2 * (1 : ℝ)))) :=
      div_pos (sub_pos.mpr ha_lt_b) (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _))
    dsimp [γ]
    linarith
  have hunion : Set.Iic (1 / √(v : ℝ)) ∪ Set.Ioc (1 / √(v : ℝ)) (1 / √(w : ℝ)) =
      Set.Iic (1 / √(w : ℝ)) :=
    Set.Iic_union_Ioc_eq_Iic ha_lt_b.le
  rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real, ← hunion,
    measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc] at hcdf
  dsimp [γ] at hIoc_pos
  linarith

private lemma tendsto_measureReal_le_of_tendstoInDistribution_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {v : ℝ≥0}
    (hZ : ProbabilityTheory.HasLaw Z (ProbabilityTheory.gaussianReal 0 v) P')
    (hconv : MeasureTheory.TendstoInDistribution Y Filter.atTop Z (fun _ ↦ P) P')
    {x : ℝ} (hx : x ≠ 0) :
    Filter.Tendsto (fun n ↦ P.real {ω | Y n ω ≤ x}) Filter.atTop
      (nhds (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 v) x)) := by
  have hcont : ContinuousAt (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 v)) x := by
    by_cases hv : v = 0
    · subst hv
      rw [ProbabilityTheory.gaussianReal_zero_var]
      have heq : ProbabilityTheory.cdf (Measure.dirac (0 : ℝ)) =
          fun y : ℝ ↦ if (0 : ℝ) ≤ y then (1 : ℝ) else 0 := by
        ext y; exact TauCeti.Probability.cdf_dirac 0 y
      rw [heq]
      refine ContinuousAt.congr (f := fun _ : ℝ ↦ if (0 : ℝ) ≤ x then (1 : ℝ) else 0)
        continuousAt_const ?_
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · filter_upwards [eventually_lt_nhds hlt] with y hy
        have hny : ¬ (0 : ℝ) ≤ y := not_le.mpr hy
        have hnx : ¬ (0 : ℝ) ≤ x := not_le.mpr hlt
        simp [hny, hnx]
      · filter_upwards [eventually_gt_nhds hgt] with y hy
        simp [hy.le, hgt.le]
    · let _ : NullSingletonClass (ProbabilityTheory.gaussianReal 0 v) :=
        ProbabilityTheory.nullSingletonClass_gaussianReal hv
      exact (MeasureTheory.Measure.continuous_cdf_of_noAtoms _).continuousAt
  have hcontZ : ContinuousAt (ProbabilityTheory.cdf (P'.map Z)) x := by
    rw [hZ.map_eq]; exact hcont
  have hlim := hconv.tendsto_cdf_of_continuousAt hcontZ
  rw [hZ.map_eq] at hlim
  refine hlim.congr fun n ↦ ?_
  exact MeasureTheory.Measure.cdf_map P (Y n) (hconv.forall_aemeasurable n) x

/-- Counterexample to the asymptotic variance formula in Theorem 5.1 (`\eqref{eq: UasympN}`) of
`arXiv:2511.04784`: for i.i.d. $\mathrm{uniformMeasure}\; 0\; 1$ observations at $p = 1/2$, all
hypotheses of Theorem 5.1 hold, yet $n \cdot \mathrm{Var}(U_n(1/2)) \to 5/192 \ne 29/192 =
(b^+_{1/2})^2 + (b^-_{1/2})^2 + 2 a^+_{1/2} a^-_{1/2}$ and $\sqrt{n}(U_n(1/2) - a_{1/2})$ does
not converge in distribution to $\mathcal{N}(0, 29/192)$. -/
theorem exists_uniform_orderStatTailMean_variance_limit_ne_formula :
    let μ := TauCeti.Probability.uniformMeasure 0 1
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
    IsProbabilityMeasure μ ∧
      NullSingletonClass μ ∧
      MemLp id 2 μ ∧
      Continuous (ProbabilityTheory.cdf μ) ∧
      μ.quantile (1 / 2) = 1 / 2 ∧
      (∀ ε > 0, (1 / 2 : ℝ) < ProbabilityTheory.cdf μ (1 / 2 + ε)) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.variance
          (fun ω : ℕ → ℝ ↦ orderStatTailMean (1 / 2) (fun i : Fin n ↦ ω i)) P)
        Filter.atTop (nhds (5 / 192)) ∧
      (5 / 192 : ℝ) ≠ tailPosStd μ (1 / 2) ^ 2 + tailNegStd μ (1 / 2) ^ 2 +
        2 * tailPosMean μ (1 / 2) * tailNegMean μ (1 / 2) ∧
      ¬ MeasureTheory.TendstoInDistribution
        (fun (n : ℕ) (ω : ℕ → ℝ) ↦ √(n : ℝ) *
          (orderStatTailMean (1 / 2) (fun i : Fin n ↦ ω i) - tailMoment μ (1 / 2)))
        Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P)
        (ProbabilityTheory.gaussianReal 0 (29 / 192 : ℝ).toNNReal) := by
  dsimp only
  let μ := TauCeti.Probability.uniformMeasure 0 1
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
  let _ : NullSingletonClass μ := nullSingletonClass_uniformMeasure_zero_one
  have h2 : MemLp id 2 μ := memLp_id_two_uniformMeasure_zero_one
  have hcdf_cont : Continuous (ProbabilityTheory.cdf μ) :=
    MeasureTheory.Measure.continuous_cdf_of_noAtoms μ
  have hq : μ.quantile (1 / 2) = 1 / 2 := quantile_uniformMeasure_zero_one_half
  have huniq : ∀ ε > 0, (1 / 2 : ℝ) < ProbabilityTheory.cdf μ (1 / 2 + ε) :=
    rightUnique_cdf_uniformMeasure_zero_one_half
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have hindep : ProbabilityTheory.iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hlaw : ∀ i : ℕ, ProbabilityTheory.HasLaw (fun ω : ℕ → ℝ ↦ ω i) μ P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable,
      MeasureTheory.Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) i⟩
  have hcont_at : ContinuousAt (ProbabilityTheory.cdf μ) (μ.quantile (1 / 2)) := by
    dsimp only [μ]; exact hcdf_cont.continuousAt
  have huniq_q : ∀ ε > 0, (1 / 2 : ℝ) < ProbabilityTheory.cdf μ (μ.quantile (1 / 2) + ε) := by
    rw [hq]; exact huniq
  refine ⟨inferInstance, nullSingletonClass_uniformMeasure_zero_one, h2, hcdf_cont, hq, huniq,
    ?_, ?_, ?_⟩
  · have hvar_lim :=
      tendsto_nat_mul_variance_orderStatTailMean hp h2 hcont_at huniq_q hindep hlaw
    rw [hq, centeredTailVariance_uniformMeasure_zero_one_half] at hvar_lim
    exact hvar_lim
  · rw [tailPosStd_sq_add_tailNegStd_sq_add_two_mul_uniformMeasure_zero_one_half]
    norm_num
  · intro hbad
    have hgood :=
      tendstoInDistribution_sqrt_mul_orderStatTailMean_sub hp h2 hcont_at huniq_q hindep hlaw
    have hbad' : MeasureTheory.TendstoInDistribution
        (fun (n : ℕ) (ω : ℕ → ℝ) ↦ √(n : ℝ) *
          (orderStatTailMean (1 / 2) (fun i : Fin n ↦ ω i) - tailMoment μ (μ.quantile (1 / 2))))
        Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P)
        (ProbabilityTheory.gaussianReal 0 (29 / 192 : ℝ).toNNReal) := by
      rw [hq]; exact hbad
    have hv_eq : (⟨centeredTailVariance μ (μ.quantile (1 / 2)),
        by rw [hq, centeredTailVariance_uniformMeasure_zero_one_half]; norm_num⟩ : ℝ≥0) =
        (5 / 192 : ℝ).toNNReal := by
      apply NNReal.coe_injective
      change centeredTailVariance μ (μ.quantile (1 / 2)) = ((5 / 192 : ℝ).toNNReal : ℝ)
      rw [hq, centeredTailVariance_uniformMeasure_zero_one_half, Real.coe_toNNReal _ (by norm_num)]
    have hgood' : MeasureTheory.TendstoInDistribution
        (fun (n : ℕ) (ω : ℕ → ℝ) ↦ √(n : ℝ) *
          (orderStatTailMean (1 / 2) (fun i : Fin n ↦ ω i) - tailMoment μ (μ.quantile (1 / 2))))
        Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P)
        (ProbabilityTheory.gaussianReal 0 (5 / 192 : ℝ).toNNReal) := by
      convert hgood using 1; exact congrArg (ProbabilityTheory.gaussianReal 0) hv_eq.symm
    have hlim1 := tendsto_measureReal_le_of_tendstoInDistribution_gaussianReal
      ProbabilityTheory.HasLaw.id hgood' one_ne_zero
    have hlim2 := tendsto_measureReal_le_of_tendstoInDistribution_gaussianReal
      ProbabilityTheory.HasLaw.id hbad' one_ne_zero
    have hcdf_eq :
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 (5 / 192 : ℝ).toNNReal) 1 =
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 (29 / 192 : ℝ).toNNReal) 1 :=
      tendsto_nhds_unique hlim1 hlim2
    have hv1_pos : 0 < ((5 / 192 : ℝ).toNNReal : ℝ) := by
      rw [Real.coe_toNNReal _ (by norm_num)]; norm_num
    have hle : ((29 / 192 : ℝ).toNNReal : ℝ) ≤ ((5 / 192 : ℝ).toNNReal : ℝ) :=
      var_le_of_cdf_gaussianReal_one_ge (v := (29 / 192 : ℝ).toNNReal)
        (w := (5 / 192 : ℝ).toNNReal) hv1_pos hcdf_eq.le
    rw [Real.coe_toNNReal _ (by norm_num), Real.coe_toNNReal _ (by norm_num)] at hle
    norm_num at hle

/-! ### 2. Non-Gaussian Limit on a Continuous-CDF Bimodal Plateau Law at `p = 1/2` -/

private def halfUnit : unitInterval := ⟨1 / 2, by norm_num⟩

private def bernHalf : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false halfUnit

private instance instIsProbabilityMeasureBernHalf : IsProbabilityMeasure bernHalf := by
  dsimp [bernHalf]; infer_instance

private lemma bernHalf_eq :
    bernHalf = (1 / 2 : ℝ≥0) • Measure.dirac true + (1 / 2 : ℝ≥0) • Measure.dirac false := by
  dsimp [bernHalf, halfUnit]
  rw [ProbabilityTheory.bernoulliMeasure_def]
  congr 2; apply NNReal.coe_injective; norm_num

private def plateauBaseLaw : Measure (Bool × ℝ) :=
  bernHalf.prod (TauCeti.Probability.uniformMeasure 0 1)

private instance instIsProbabilityMeasurePlateauBaseLaw :
    IsProbabilityMeasure plateauBaseLaw := by
  dsimp [plateauBaseLaw]; infer_instance

private def plateauMap (z : Bool × ℝ) : ℝ :=
  (if z.1 then (2 : ℝ) else 0) + z.2

private lemma measurable_plateauMap : Measurable plateauMap :=
  ((Measurable.ite (measurableSet_singleton true) measurable_const measurable_const).comp
    measurable_fst).add measurable_snd

private lemma ae_snd_mem_Ioc_plateauBaseLaw :
    ∀ᵐ z ∂plateauBaseLaw, z.2 ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [ae_iff]
  dsimp [plateauBaseLaw]
  have hset : {z : Bool × ℝ | z.2 ∉ Set.Ioc (0 : ℝ) 1} =
      Set.univ ×ˢ (Set.Ioc (0 : ℝ) 1)ᶜ := by ext z; simp
  rw [hset, MeasureTheory.Measure.prod_prod]
  have h0 : TauCeti.Probability.uniformMeasure 0 1 (Set.Ioc (0 : ℝ) 1)ᶜ = 0 :=
    ae_iff.mp TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  rw [h0, mul_zero]

private lemma integrable_plateauBaseLaw_indicator_mul {g : ℝ → ℝ}
    (hg_int : Integrable g (TauCeti.Probability.uniformMeasure 0 1)) :
    Integrable (fun z : Bool × ℝ ↦ (if z.1 then (1 : ℝ) else 0) * g z.2) plateauBaseLaw :=
  (Integrable.of_finite (f := fun b : Bool ↦ if b then (1 : ℝ) else 0) (μ := bernHalf)).mul_prod
    hg_int

private lemma integral_plateauBaseLaw_indicator_mul {g : ℝ → ℝ}
    (hg_int : Integrable g (TauCeti.Probability.uniformMeasure 0 1)) :
    (∫ z : Bool × ℝ, (if z.1 then (1 : ℝ) else 0) * g z.2 ∂plateauBaseLaw) =
      (1 / 2 : ℝ) * ∫ r : ℝ, g r ∂TauCeti.Probability.uniformMeasure 0 1 := by
  have hprod_int : Integrable (fun z : Bool × ℝ ↦ (if z.1 then (1 : ℝ) else 0) * g z.2)
      (bernHalf.prod (TauCeti.Probability.uniformMeasure 0 1)) :=
    integrable_plateauBaseLaw_indicator_mul hg_int
  dsimp [plateauBaseLaw]
  rw [integral_prod _ hprod_int, bernHalf_eq, integral_add_measure, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, integral_dirac, integral_dirac]
  · simp [NNReal.smul_def]
  · exact Integrable.of_finite
  · exact Integrable.of_finite

/-- Atomless bimodal uniform-mixture probability law on $\mathbb{R}$ supported on $(0, 1] \cup
(2, 3]$ with equal weights $1/2$, realized as the pushforward of
`bernHalf.prod (uniformMeasure 0 1)` along `z ↦ (if z.1 then 2 else 0) + z.2`. -/
def bimodalPlateauMeasure : Measure ℝ :=
  ((ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩).prod
    (TauCeti.Probability.uniformMeasure 0 1)).map
    fun z : Bool × ℝ ↦ (if z.1 then (2 : ℝ) else 0) + z.2

/-- Unfolding identity for `bimodalPlateauMeasure`. -/
theorem bimodalPlateauMeasure_def : bimodalPlateauMeasure =
    ((ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩).prod
      (TauCeti.Probability.uniformMeasure 0 1)).map
      fun z : Bool × ℝ ↦ (if z.1 then (2 : ℝ) else 0) + z.2 := (rfl)

/-- Evaluation of `bimodalPlateauMeasure` on measurable sets. -/
@[simp, grind =] theorem bimodalPlateauMeasure_apply {s : Set ℝ} (hs : MeasurableSet s) :
    bimodalPlateauMeasure s =
      (1 / 2 : ℝ≥0∞) * TauCeti.Probability.uniformMeasure 0 1 {r : ℝ | 2 + r ∈ s} +
        (1 / 2 : ℝ≥0∞) * TauCeti.Probability.uniformMeasure 0 1 s := by
  change MeasureTheory.Measure.map plateauMap plateauBaseLaw s = _
  rw [MeasureTheory.Measure.map_apply measurable_plateauMap hs]
  dsimp [plateauBaseLaw]
  rw [MeasureTheory.Measure.prod_apply (measurable_plateauMap hs), bernHalf_eq,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ Measurable.of_discrete, lintegral_dirac' _ Measurable.of_discrete]
  have hs_true : Prod.mk true ⁻¹' (plateauMap ⁻¹' s) = {r : ℝ | 2 + r ∈ s} := by
    ext r; simp [plateauMap]
  have hs_false : Prod.mk false ⁻¹' (plateauMap ⁻¹' s) = s := by
    ext r; simp [plateauMap]
  rw [hs_true, hs_false]
  simp [ENNReal.coe_ofNat, one_div]

/-- `bimodalPlateauMeasure` is a Borel probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_bimodalPlateauMeasure :
    IsProbabilityMeasure bimodalPlateauMeasure := by
  change IsProbabilityMeasure (MeasureTheory.Measure.map plateauMap plateauBaseLaw)
  infer_instance

/-- `bimodalPlateauMeasure` has no point masses. -/
theorem nullSingletonClass_bimodalPlateauMeasure : NullSingletonClass bimodalPlateauMeasure where
  measure_singleton x := by
    let _ : NullSingletonClass (TauCeti.Probability.uniformMeasure 0 1) :=
      nullSingletonClass_uniformMeasure_zero_one
    rw [bimodalPlateauMeasure_apply (measurableSet_singleton x)]
    have hshift : {r : ℝ | 2 + r ∈ ({x} : Set ℝ)} = {x - 2} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rw [hshift, measure_singleton, measure_singleton]
    simp

/-- `ProbabilityTheory.cdf bimodalPlateauMeasure` is continuous everywhere on $\mathbb{R}$. -/
theorem continuous_cdf_bimodalPlateauMeasure :
    Continuous (ProbabilityTheory.cdf bimodalPlateauMeasure) := by
  let _ : IsProbabilityMeasure bimodalPlateauMeasure := isProbabilityMeasure_bimodalPlateauMeasure
  let _ : NullSingletonClass bimodalPlateauMeasure := nullSingletonClass_bimodalPlateauMeasure
  exact MeasureTheory.Measure.continuous_cdf_of_noAtoms bimodalPlateauMeasure

/-- The identity function is square-integrable under `bimodalPlateauMeasure`. -/
theorem memLp_id_two_bimodalPlateauMeasure : MemLp id 2 bimodalPlateauMeasure := by
  change MemLp id 2 (MeasureTheory.Measure.map plateauMap plateauBaseLaw)
  rw [memLp_map_measure_iff aestronglyMeasurable_id measurable_plateauMap.aemeasurable]
  refine MemLp.of_bound measurable_plateauMap.aestronglyMeasurable 3 ?_
  filter_upwards [ae_snd_mem_Ioc_plateauBaseLaw] with z hz
  dsimp [Function.comp_apply, plateauMap]
  rw [abs_of_nonneg (by split_ifs <;> linarith [hz.1])]
  split_ifs <;> linarith [hz.2]

private lemma cdf_bimodalPlateauMeasure_eq (x : ℝ) :
    ProbabilityTheory.cdf bimodalPlateauMeasure x =
      (1 / 2 : ℝ) * ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 1) (x - 2) +
        (1 / 2 : ℝ) * ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 1) x := by
  let _ : IsProbabilityMeasure bimodalPlateauMeasure := isProbabilityMeasure_bimodalPlateauMeasure
  rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real,
    MeasureTheory.Measure.real, bimodalPlateauMeasure_apply measurableSet_Iic, ENNReal.toReal_add
      (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hshift : {r : ℝ | 2 + r ∈ Set.Iic x} = Set.Iic (x - 2) := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_Iic]; constructor <;> intro h <;> linarith
  rw [hshift]
  simp [MeasureTheory.Measure.real, ENNReal.toReal_inv]

/-- On the quantile plateau $[1, 2]$, `cdf bimodalPlateauMeasure` is identically $1/2$. -/
theorem cdf_bimodalPlateauMeasure_eq_half_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 1 2) :
    ProbabilityTheory.cdf bimodalPlateauMeasure x = 1 / 2 := by
  rw [cdf_bimodalPlateauMeasure_eq,
    TauCeti.Probability.cdf_uniformMeasure (a := 0) (b := 1) zero_lt_one,
    TauCeti.Probability.cdf_uniformMeasure (a := 0) (b := 1) zero_lt_one]
  split_ifs <;> linarith [hx.1, hx.2]

/-- The lower quantile `bimodalPlateauMeasure.quantile (1 / 2)` equals `1`. -/
theorem quantile_bimodalPlateauMeasure_half : bimodalPlateauMeasure.quantile (1 / 2) = 1 := by
  rw [MeasureTheory.Measure.quantile_def]
  have hset : {x : ℝ | 1 / 2 ≤ ProbabilityTheory.cdf bimodalPlateauMeasure x} = Set.Ici 1 := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_Ici, cdf_bimodalPlateauMeasure_eq,
      TauCeti.Probability.cdf_uniformMeasure (a := 0) (b := 1) zero_lt_one,
      TauCeti.Probability.cdf_uniformMeasure (a := 0) (b := 1) zero_lt_one]
    split_ifs <;> constructor <;> intro h <;> linarith
  rw [hset, csInf_Ici]

/-- At $q_{1/2} = 1$, `tailMoment bimodalPlateauMeasure 1 = 5 / 4`. -/
theorem tailMoment_bimodalPlateauMeasure_one : tailMoment bimodalPlateauMeasure 1 = 5 / 4 := by
  let _ : IsProbabilityMeasure bimodalPlateauMeasure := isProbabilityMeasure_bimodalPlateauMeasure
  rw [tailMoment_apply]
  change ∫ x, (Set.Ici (1 : ℝ)).indicator id x
    ∂(MeasureTheory.Measure.map plateauMap plateauBaseLaw) = 5 / 4
  have hint_meas : StronglyMeasurable ((Set.Ici (1 : ℝ)).indicator (id : ℝ → ℝ)) :=
    (measurable_id.indicator measurableSet_Ici).stronglyMeasurable
  rw [integral_map measurable_plateauMap.aemeasurable hint_meas.aestronglyMeasurable]
  dsimp [plateauBaseLaw]
  have hint_prod : Integrable (fun z : Bool × ℝ ↦ (Set.Ici (1 : ℝ)).indicator id (plateauMap z))
      (bernHalf.prod (TauCeti.Probability.uniformMeasure 0 1)) := by
    have h1 : Integrable ((Set.Ici (1 : ℝ)).indicator id) bimodalPlateauMeasure :=
      (memLp_id_two_bimodalPlateauMeasure.integrable one_le_two).indicator measurableSet_Ici
    change Integrable ((Set.Ici (1 : ℝ)).indicator id)
      (MeasureTheory.Measure.map plateauMap plateauBaseLaw) at h1
    exact (integrable_map_measure hint_meas.aestronglyMeasurable
      measurable_plateauMap.aemeasurable).mp h1
  rw [integral_prod _ hint_prod]
  have htrue : (∫ r, (Set.Ici (1 : ℝ)).indicator id (plateauMap (true, r))
      ∂TauCeti.Probability.uniformMeasure 0 1) = 5 / 2 := by
    have hcongr : (fun r : ℝ ↦ (Set.Ici (1 : ℝ)).indicator id (plateauMap (true, r))) =ᵐ[
        TauCeti.Probability.uniformMeasure 0 1] fun r ↦ 2 + r := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 0) (b := 1)] with r hr
      simp [plateauMap, indicator_of_mem (Set.mem_Ici.mpr (by linarith [hr.1] : (1 : ℝ) ≤ 2 + r))]
    rw [integral_congr_ae hcongr]
    have hid_int : Integrable (fun a : ℝ ↦ a) (TauCeti.Probability.uniformMeasure 0 1) :=
      memLp_id_two_uniformMeasure_zero_one.integrable one_le_two
    rw [integral_add (integrable_const (2 : ℝ)) hid_int,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hid_eq : (∫ a : ℝ, a ∂TauCeti.Probability.uniformMeasure 0 1) = 1 / 2 := by
      simpa using TauCeti.Probability.integral_id_uniformMeasure zero_lt_one
    linarith
  have hfalse : (∫ r, (Set.Ici (1 : ℝ)).indicator id (plateauMap (false, r))
      ∂TauCeti.Probability.uniformMeasure 0 1) = 0 := by
    let _ : NullSingletonClass (TauCeti.Probability.uniformMeasure 0 1) :=
      nullSingletonClass_uniformMeasure_zero_one
    have hne : ∀ᵐ r ∂TauCeti.Probability.uniformMeasure 0 1, r ≠ 1 := by rw [ae_iff]; simp
    have hcongr : (fun r : ℝ ↦ (Set.Ici (1 : ℝ)).indicator id (plateauMap (false, r))) =ᵐ[
        TauCeti.Probability.uniformMeasure 0 1] 0 := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 0) (b := 1), hne] with
        r hr hr1
      have hlt : r < 1 := lt_of_le_of_ne hr.2 hr1
      change (Set.Ici (1 : ℝ)).indicator id ((if false then (2 : ℝ) else 0) + r) = 0
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h Bool.false_ne_true), zero_add,
        indicator_of_notMem (fun hm ↦ not_lt_of_ge (Set.mem_Ici.mp hm) hlt)]
    rw [integral_congr_ae hcongr]
    exact integral_zero ℝ ℝ
  rw [bernHalf_eq, integral_add_measure, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_dirac, integral_dirac, htrue, hfalse]
  · simp [NNReal.smul_def]; norm_num
  · exact Integrable.of_finite
  · exact Integrable.of_finite

/-! ### 3. Deterministic Order-Statistic Bounds for Odd Sample Sizes `2m + 1` -/

private lemma ceil_odd_mul_half (m : ℕ) : ⌈((2 * m + 1 : ℕ) : ℝ) * (1 / 2)⌉₊ = m + 1 :=
  le_antisymm
    (Nat.ceil_le.mpr (by push_cast; linarith))
    (Nat.lt_ceil.mpr (by push_cast; linarith))

private def plateauTuple (m : ℕ) (z : Fin (2 * m + 1) → Bool × ℝ) (i : Fin (2 * m + 1)) : ℝ :=
  plateauMap (z i)

private lemma plateauTuple_lt_three_halves_iff {m : ℕ} {z : Fin (2 * m + 1) → Bool × ℝ}
    (hz : ∀ i, (z i).2 ∈ Set.Icc (0 : ℝ) 1) (i : Fin (2 * m + 1)) :
    plateauTuple m z i < 3 / 2 ↔ (z i).1 = false := by
  have h0 : (0 : ℝ) ≤ (z i).2 := (hz i).1
  have h1 : (z i).2 ≤ 1 := (hz i).2
  dsimp [plateauTuple, plateauMap]
  cases h : (z i).1 <;> simp <;> linarith

private lemma card_fin_le_val {n : ℕ} {a : ℕ} (ha : a ≤ n) :
    (Finset.univ.filter fun k : Fin n ↦ a ≤ (k : ℕ)).card = n - a := by
  have hlt : (Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < a).card = a := by
    have hbij := Finset.card_bij
      (s := Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < a) (t := Finset.range a)
      (fun k _ ↦ (k : ℕ))
      (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun r hr ↦ ⟨⟨r, (Finset.mem_range.mp hr).trans_le ha⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
    exact hbij.trans (Finset.card_range a)
  have hc : (Finset.univ.filter fun k : Fin n ↦ a ≤ (k : ℕ)) =
      (Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < a)ᶜ := by
    ext k; simp [not_lt]
  rw [hc, Finset.card_compl, Fintype.card_fin, hlt]

private lemma plateau_sum_bool_eq {m : ℕ} {z : Fin (2 * m + 1) → Bool × ℝ}
    (hz : ∀ i, (z i).2 ∈ Set.Icc (0 : ℝ) 1) :
    (∑ i : Fin (2 * m + 1), (if (z i).1 then (1 : ℝ) else 0)) =
      ((2 * m + 1 - tailCountLt (3 / 2) (plateauTuple m z) : ℕ) : ℝ) := by
  have hcard_true : (Finset.univ.filter fun i : Fin (2 * m + 1) ↦ (z i).1 = true).card =
      2 * m + 1 - tailCountLt (3 / 2) (plateauTuple m z) := by
    have hcompl : (Finset.univ.filter fun i : Fin (2 * m + 1) ↦ (z i).1 = true) =
        (Finset.univ.filter fun i : Fin (2 * m + 1) ↦ plateauTuple m z i < 3 / 2)ᶜ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
        plateauTuple_lt_three_halves_iff hz i]
      cases (z i).1 <;> simp
    rw [hcompl, Finset.card_compl, Fintype.card_fin, tailCountLt_def]
  rw [← hcard_true, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases (z i).1 <;> simp

private lemma plateau_sum_indicator_eq {m : ℕ} {z : Fin (2 * m + 1) → Bool × ℝ}
    (hz : ∀ i, (z i).2 ∈ Set.Icc (0 : ℝ) 1) :
    (∑ i : Fin (2 * m + 1), (Set.Ici (3 / 2 : ℝ)).indicator id (plateauTuple m z i)) =
      ∑ i : Fin (2 * m + 1), (if (z i).1 then (1 : ℝ) else 0) * (2 + (z i).2) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hiff := plateauTuple_lt_three_halves_iff hz i
  cases h : (z i).1
  · have hlt : (z i).2 < 3 / 2 := by simpa [plateauTuple, plateauMap, h] using hiff.mpr h
    dsimp [plateauTuple, plateauMap]
    rw [h, ite_eq_right_iff.mpr (fun hb ↦ absurd hb Bool.false_ne_true), zero_add,
      indicator_of_notMem (fun hm ↦ not_lt_of_ge (Set.mem_Ici.mp hm) hlt), zero_mul]
  · have hge : (3 / 2 : ℝ) ≤ 2 + (z i).2 := by linarith [(hz i).1]
    dsimp [plateauTuple, plateauMap]
    rw [h, ite_eq_left_iff.mpr (fun hb ↦ absurd rfl hb),
      indicator_of_mem (Set.mem_Ici.mpr hge), id_eq, one_mul]

private lemma plateau_orderStatTailSum_odd {m : ℕ} (z : Fin (2 * m + 1) → Bool × ℝ) :
    orderStatTailSum (1 / 2) (plateauTuple m z) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) ↦ m ≤ (k : ℕ)),
        TauCeti.orderStatistic k (plateauTuple m z) := by
  rw [orderStatTailSum_apply, ceil_odd_mul_half]
  congr 1

private lemma plateau_sum_S_m_bound {m : ℕ} {z : Fin (2 * m + 1) → Bool × ℝ}
    (hz : ∀ i, (z i).2 ∈ Set.Icc (0 : ℝ) 1) :
    let x := plateauTuple m z
    let N₀ := tailCountLt (3 / 2) x
    let S_m := Finset.univ.filter fun k : Fin (2 * m + 1) ↦ m ≤ (k : ℕ)
    let S_N := Finset.univ.filter fun k : Fin (2 * m + 1) ↦ N₀ ≤ (k : ℕ)
    (N₀ ≤ m → (∑ k ∈ S_m, TauCeti.orderStatistic k x) ≤
      (∑ k ∈ S_N, TauCeti.orderStatistic k x) - 2 * ((m : ℝ) - (N₀ : ℝ))) ∧
    (m < N₀ → (∑ k ∈ S_m, TauCeti.orderStatistic k x) ≤
      (∑ k ∈ S_N, TauCeti.orderStatistic k x) + ((N₀ : ℝ) - (m : ℝ))) := by
  dsimp only
  set x := plateauTuple m z
  set N₀ := tailCountLt (3 / 2) x
  set S_m := Finset.univ.filter fun k : Fin (2 * m + 1) ↦ m ≤ (k : ℕ)
  set S_N := Finset.univ.filter fun k : Fin (2 * m + 1) ↦ N₀ ≤ (k : ℕ)
  have hN₀_le : N₀ ≤ 2 * m + 1 := by
    simpa [N₀, tailCountLt_def] using
      Finset.card_le_univ (Finset.univ.filter fun i : Fin (2 * m + 1) ↦ x i < 3 / 2)
  refine ⟨fun hNm ↦ ?_, fun hmN ↦ ?_⟩
  · have hsub : S_m ⊆ S_N := fun k hk ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hNm.trans (Finset.mem_filter.mp hk).2⟩
    have hdiff_ge : 2 * (((S_N \ S_m).card : ℕ) : ℝ) ≤
        ∑ k ∈ S_N \ S_m, TauCeti.orderStatistic k x := by
      have hconst : 2 * (((S_N \ S_m).card : ℕ) : ℝ) = ∑ _k ∈ S_N \ S_m, (2 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hconst]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkN : N₀ ≤ (k : ℕ) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk).1).2
      have hge32 : (3 / 2 : ℝ) ≤ TauCeti.orderStatistic k x := by
        rw [← not_lt, TauCeti.orderStatistic_lt_iff]
        exact not_lt.mpr (by simpa only [N₀, tailCountLt_def] using hkN)
      rw [TauCeti.orderStatistic_def] at hge32 ⊢
      set j := Tuple.sort x k
      have hj_true : (z j).1 = true := by
        by_contra hf
        have hlt32 : x j < 3 / 2 :=
          (plateauTuple_lt_three_halves_iff hz j).mpr (Bool.eq_false_iff.mpr hf)
        linarith
      dsimp [x, plateauTuple, plateauMap]
      rw [hj_true, ite_eq_left_iff.mpr (fun hb ↦ absurd rfl hb)]
      linarith [(hz j).1]
    have hcard_diff : (S_N \ S_m).card = m - N₀ := by
      have hsum := Finset.card_sdiff_add_card_eq_card hsub
      rw [card_fin_le_val (by omega), card_fin_le_val hN₀_le] at hsum
      omega
    rw [hcard_diff, Nat.cast_sub hNm] at hdiff_ge
    have hsplit := Finset.sum_sdiff hsub (f := fun k ↦ TauCeti.orderStatistic k x)
    linarith
  · have hsub : S_N ⊆ S_m := fun k hk ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hmN.le.trans (Finset.mem_filter.mp hk).2⟩
    have hdiff_le : (∑ k ∈ S_m \ S_N, TauCeti.orderStatistic k x) ≤
        (((S_m \ S_N).card : ℕ) : ℝ) := by
      have hconst : (((S_m \ S_N).card : ℕ) : ℝ) = ∑ _k ∈ S_m \ S_N, (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hconst]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkN : (k : ℕ) < N₀ := not_le.mp fun h ↦
        (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
      have hlt32 : TauCeti.orderStatistic k x < 3 / 2 :=
        (TauCeti.orderStatistic_lt_iff k x (3 / 2)).mpr
          (by simpa only [N₀, tailCountLt_def] using hkN)
      rw [TauCeti.orderStatistic_def] at hlt32 ⊢
      set j := Tuple.sort x k
      have hj_false : (z j).1 = false := (plateauTuple_lt_three_halves_iff hz j).mp hlt32
      dsimp [x, plateauTuple, plateauMap]
      rw [hj_false, ite_eq_right_iff.mpr (fun hb ↦ absurd hb Bool.false_ne_true), zero_add]
      exact (hz j).2
    have hcard_diff : (S_m \ S_N).card = N₀ - m := by
      have hsum := Finset.card_sdiff_add_card_eq_card hsub
      rw [card_fin_le_val hN₀_le, card_fin_le_val (by omega)] at hsum
      omega
    rw [hcard_diff, Nat.cast_sub hmN.le] at hdiff_le
    have hsplit := Finset.sum_sdiff hsub (f := fun k ↦ TauCeti.orderStatistic k x)
    linarith

private lemma plateau_upper_sum_bound {m : ℕ} {z : Fin (2 * m + 1) → Bool × ℝ}
    (hz : ∀ i, (z i).2 ∈ Set.Icc (0 : ℝ) 1) :
    orderStatTailSum (1 / 2) (plateauTuple m z) - ((2 * m + 1 : ℕ) : ℝ) * (5 / 4) ≤
      1 + ∑ i : Fin (2 * m + 1), ((if (z i).1 then (1 : ℝ) else 0) * (z i).2 - 1 / 4) := by
  let x := plateauTuple m z
  let N₀ := tailCountLt (3 / 2) x
  let S_m := Finset.univ.filter fun k : Fin (2 * m + 1) ↦ m ≤ (k : ℕ)
  let S_N := Finset.univ.filter fun k : Fin (2 * m + 1) ↦ N₀ ≤ (k : ℕ)
  have hN₀_le : N₀ ≤ 2 * m + 1 := by
    simpa [N₀, tailCountLt_def] using
      Finset.card_le_univ (Finset.univ.filter fun i : Fin (2 * m + 1) ↦ x i < 3 / 2)
  have hsum_N : (∑ k ∈ S_N, TauCeti.orderStatistic k x) =
      2 * ((2 * m + 1 - N₀ : ℕ) : ℝ) +
        ∑ i : Fin (2 * m + 1), (if (z i).1 then (1 : ℝ) else 0) * (z i).2 := by
    rw [← sum_indicator_Ici_eq_sum_orderStatistic (3 / 2) x, plateau_sum_indicator_eq hz,
      ← plateau_sum_bool_eq hz, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  obtain ⟨hcase1, hcase2⟩ := plateau_sum_S_m_bound hz
  have hmain : (∑ k ∈ S_m, TauCeti.orderStatistic k x) ≤
      ((2 * m + 1 : ℕ) : ℝ) + 1 +
        ∑ i : Fin (2 * m + 1), (if (z i).1 then (1 : ℝ) else 0) * (z i).2 := by
    rcases le_or_gt N₀ m with hNm | hmN
    · have h1 := hcase1 hNm
      rw [hsum_N, Nat.cast_sub hN₀_le] at h1
      push_cast at h1 ⊢
      linarith
    · have h2 := hcase2 hmN
      rw [hsum_N, Nat.cast_sub hN₀_le] at h2
      have hm_le_N : (m : ℝ) + 1 ≤ (N₀ : ℝ) := by exact_mod_cast hmN
      push_cast at h2 ⊢
      linarith
  have hsum_quarter :
      (∑ i : Fin (2 * m + 1), ((if (z i).1 then (1 : ℝ) else 0) * (z i).2 - 1 / 4)) =
      (∑ i : Fin (2 * m + 1), (if (z i).1 then (1 : ℝ) else 0) * (z i).2) -
        ((2 * m + 1 : ℕ) : ℝ) * (1 / 4) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [plateau_orderStatTailSum_odd, hsum_quarter]
  change (∑ k ∈ S_m, TauCeti.orderStatistic k x) - ((2 * m + 1 : ℕ) : ℝ) * (5 / 4) ≤ _
  linarith

private lemma plateau_lower_sum_bound {m : ℕ} {z : Fin (2 * m + 1) → Bool × ℝ}
    (hz : ∀ i, (z i).2 ∈ Set.Icc (0 : ℝ) 1) :
    orderStatTailSum (1 / 2) (plateauTuple m z) - ((2 * m + 1 : ℕ) : ℝ) * (5 / 4) ≤
      (3 / 5) *
          (∑ i : Fin (2 * m + 1), ((if (z i).1 then (1 : ℝ) else 0) * (2 + (z i).2) - 5 / 4)) +
        (2 / 5) * (∑ i : Fin (2 * m + 1), (if (z i).1 then (1 : ℝ) else 0) * ((z i).2 - 1 / 2)) +
        1 / 2 := by
  let x := plateauTuple m z
  let N₀ := tailCountLt (3 / 2) x
  let S_m := Finset.univ.filter fun k : Fin (2 * m + 1) ↦ m ≤ (k : ℕ)
  let S_N := Finset.univ.filter fun k : Fin (2 * m + 1) ↦ N₀ ≤ (k : ℕ)
  have hN₀_le : N₀ ≤ 2 * m + 1 := by
    simpa [N₀, tailCountLt_def] using
      Finset.card_le_univ (Finset.univ.filter fun i : Fin (2 * m + 1) ↦ x i < 3 / 2)
  have hsum_N : (∑ k ∈ S_N, TauCeti.orderStatistic k x) =
      ∑ i : Fin (2 * m + 1), (if (z i).1 then (1 : ℝ) else 0) * (2 + (z i).2) := by
    rw [← sum_indicator_Ici_eq_sum_orderStatistic (3 / 2) x, plateau_sum_indicator_eq hz]
  have hident :
      (∑ i : Fin (2 * m + 1), ((if (z i).1 then (1 : ℝ) else 0) * (2 + (z i).2) - 5 / 4)) =
      (∑ i : Fin (2 * m + 1), (if (z i).1 then (1 : ℝ) else 0) * ((z i).2 - 1 / 2)) +
        (5 / 2) * (∑ i : Fin (2 * m + 1), (if (z i).1 then (1 : ℝ) else 0)) -
        ((2 * m + 1 : ℕ) : ℝ) * (5 / 4) := by
    have hpt (i : Fin (2 * m + 1)) :
        (if (z i).1 then (1 : ℝ) else 0) * (2 + (z i).2) - 5 / 4 =
          (if (z i).1 then (1 : ℝ) else 0) * ((z i).2 - 1 / 2) +
            (5 / 2) * (if (z i).1 then (1 : ℝ) else 0) - 5 / 4 := by ring
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [plateau_sum_bool_eq hz, Nat.cast_sub hN₀_le] at hident
  have hC_rewrite :
      (∑ i : Fin (2 * m + 1), ((if (z i).1 then (1 : ℝ) else 0) * (2 + (z i).2) - 5 / 4)) =
      (∑ i : Fin (2 * m + 1), (if (z i).1 then (1 : ℝ) else 0) * (2 + (z i).2)) -
        ((2 * m + 1 : ℕ) : ℝ) * (5 / 4) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨hcase1, hcase2⟩ := plateau_sum_S_m_bound hz
  rw [plateau_orderStatTailSum_odd]
  change (∑ k ∈ S_m, TauCeti.orderStatistic k x) - ((2 * m + 1 : ℕ) : ℝ) * (5 / 4) ≤ _
  push_cast at hC_rewrite hident ⊢
  rcases le_or_gt N₀ m with hNm | hmN
  · have h1 := hcase1 hNm
    have hN0 : (N₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hNm
    linarith
  · have h2 := hcase2 hmN
    linarith

/-! ### 4. Gaussian Tail Bounds and Non-Gaussian Subsequence Contradiction -/

private lemma sixty_div_1000_lt_cdf_gaussianReal_77_48_neg_nine_fifths :
    (60 / 1000 : ℝ) <
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 ⟨77 / 48, by norm_num⟩) (-9 / 5) := by
  let w : ℝ≥0 := ⟨77 / 48, by norm_num⟩
  have hw_val : (w : ℝ) = 77 / 48 := rfl
  change (60 / 1000 : ℝ) < ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 w) (-9 / 5)
  have hw : 0 < (w : ℝ) := by rw [hw_val]; norm_num
  have hpi : √(2 * Real.pi * (w : ℝ)) < 32 / 10 := by
    have hlt : 2 * Real.pi * (w : ℝ) < (32 / 10 : ℝ) ^ 2 := by
      have hpi2 : Real.pi < 315 / 100 := lt_of_lt_of_eq Real.pi_lt_d2 (by norm_num)
      rw [hw_val]; linarith
    calc √(2 * Real.pi * (w : ℝ)) < √((32 / 10 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hlt
      _ = 32 / 10 := Real.sqrt_sq (by norm_num)
  have hexp1 : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_nat (k : ℕ) : Real.exp (k : ℝ) ≤ (272 / 100 : ℝ) ^ k := by
    rw [show (k : ℝ) = (k : ℝ) * 1 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le hexp1.le k
  have hexp_rat {p : ℕ} {q : ℕ} (hq : 0 < q) {M : ℝ} (hM : 0 < M)
      (hpow : (272 / 100 : ℝ) ^ p ≤ M ^ q) : Real.exp ((p : ℝ) / (q : ℝ)) ≤ M := by
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have h1 : Real.exp ((p : ℝ) / (q : ℝ)) ^ q ≤ M ^ q := by
      rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hq_ne]
      exact (hexp_nat p).trans hpow
    exact le_of_pow_le_pow_left₀ hq.ne' hM.le h1
  have hexp54 : Real.exp (5 / 4 : ℝ) ≤ 35 / 10 :=
    hexp_rat (p := 5) (q := 4) (by norm_num) (by norm_num) (by norm_num)
  have hexp107 : Real.exp (10 / 7 : ℝ) ≤ 42 / 10 :=
    hexp_rat (p := 10) (q := 7) (by norm_num) (by norm_num) (by norm_num)
  have hexp85 : Real.exp (8 / 5 : ℝ) ≤ 5 :=
    hexp_rat (p := 8) (q := 5) (by norm_num) (by norm_num) (by norm_num)
  have hexp2 : Real.exp (2 : ℝ) ≤ 74 / 10 := by simpa using (hexp_nat 2).trans (by norm_num)
  have hexp125 : Real.exp (12 / 5 : ℝ) ≤ 45 / 4 :=
    hexp_rat (p := 12) (q := 5) (by norm_num) (by norm_num) (by norm_num)
  have hexp3 : Real.exp (3 : ℝ) ≤ 202 / 10 := by simpa using (hexp_nat 3).trans (by norm_num)
  have hexp4 : Real.exp (4 : ℝ) ≤ 55 := by simpa using (hexp_nat 4).trans (by norm_num)
  have hexp5 : Real.exp (5 : ℝ) ≤ 149 := by simpa using (hexp_nat 5).trans (by norm_num)
  have hstep {a b c M : ℝ} (hab : a ≤ b) (hM : 0 < M)
      (hsq : ∀ x ∈ Set.Icc a b, x ^ 2 / (2 * (w : ℝ)) ≤ c) (hexp : Real.exp c ≤ M) :
      (b - a) / ((32 / 10) * M) ≤ (ProbabilityTheory.gaussianReal 0 w).real (Set.Icc a b) :=
    le_trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (by positivity)
      (mul_le_mul_of_nonneg_right hpi.le hM.le))
      (integral_gaussianPDFReal_Icc_ge hw hab hsq hexp)
  have hbound {a b c : ℝ} (hs : ∀ x ∈ Set.Icc a b, x ^ 2 ≤ c * (2 * (77 / 48 : ℝ))) :
      ∀ x ∈ Set.Icc a b, x ^ 2 / (2 * (w : ℝ)) ≤ c := fun x hx ↦ by
    rw [hw_val, div_le_iff₀ (by norm_num)]; exact hs x hx
  have hI1 := hstep (a := -19 / 10) (b := -9 / 5) (by norm_num) (by norm_num)
    (hbound fun x hx ↦ by nlinarith [hx.1, hx.2]) hexp54
  have hI2 := hstep (a := -2) (b := -19 / 10) (by norm_num) (by norm_num)
    (hbound fun x hx ↦ by nlinarith [hx.1, hx.2]) hexp54
  have hI3 := hstep (a := -17 / 8) (b := -2) (by norm_num) (by norm_num)
    (hbound fun x hx ↦ by nlinarith [hx.1, hx.2]) hexp107
  have hI4 := hstep (a := -9 / 4) (b := -17 / 8) (by norm_num) (by norm_num)
    (hbound fun x hx ↦ by nlinarith [hx.1, hx.2]) hexp85
  have hI5 := hstep (a := -5 / 2) (b := -9 / 4) (by norm_num) (by norm_num)
    (hbound fun x hx ↦ by nlinarith [hx.1, hx.2]) hexp2
  have hI6 := hstep (a := -11 / 4) (b := -5 / 2) (by norm_num) (by norm_num)
    (hbound fun x hx ↦ by nlinarith [hx.1, hx.2]) hexp125
  have hI7 := hstep (a := -3) (b := -11 / 4) (by norm_num) (by norm_num)
    (hbound fun x hx ↦ by nlinarith [hx.1, hx.2]) hexp3
  have hI8 := hstep (a := -7 / 2) (b := -3) (by norm_num) (by norm_num)
    (hbound fun x hx ↦ by nlinarith [hx.1, hx.2]) hexp4
  have hI9 := hstep (a := -4) (b := -7 / 2) (by norm_num) (by norm_num)
    (hbound fun x hx ↦ by nlinarith [hx.1, hx.2]) hexp5
  let _ : NullSingletonClass (ProbabilityTheory.gaussianReal 0 w) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal (NNReal.coe_ne_zero.mp hw.ne')
  have hdisj8 : Disjoint (Set.Ico (-4 : ℝ) (-19 / 10)) (Set.Icc (-19 / 10) (-9 / 5)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  have hsum_le : (ProbabilityTheory.gaussianReal 0 w).real (Set.Icc (-4) (-7 / 2)) +
      (ProbabilityTheory.gaussianReal 0 w).real (Set.Icc (-7 / 2) (-3)) +
      (ProbabilityTheory.gaussianReal 0 w).real (Set.Icc (-3) (-11 / 4)) +
      (ProbabilityTheory.gaussianReal 0 w).real (Set.Icc (-11 / 4) (-5 / 2)) +
      (ProbabilityTheory.gaussianReal 0 w).real (Set.Icc (-5 / 2) (-9 / 4)) +
      (ProbabilityTheory.gaussianReal 0 w).real (Set.Icc (-9 / 4) (-17 / 8)) +
      (ProbabilityTheory.gaussianReal 0 w).real (Set.Icc (-17 / 8) (-2)) +
      (ProbabilityTheory.gaussianReal 0 w).real (Set.Icc (-2) (-19 / 10)) +
      (ProbabilityTheory.gaussianReal 0 w).real (Set.Icc (-19 / 10) (-9 / 5)) ≤
      (ProbabilityTheory.gaussianReal 0 w).real (Set.Iic (-9 / 5)) := by
    rw [← measureReal_congr Ico_ae_eq_Icc, ← measureReal_congr Ico_ae_eq_Icc,
      ← measureReal_congr Ico_ae_eq_Icc, ← measureReal_congr Ico_ae_eq_Icc,
      ← measureReal_congr Ico_ae_eq_Icc, ← measureReal_congr Ico_ae_eq_Icc,
      ← measureReal_congr Ico_ae_eq_Icc, ← measureReal_congr Ico_ae_eq_Icc,
      ← measureReal_union Set.Ico_disjoint_Ico_same measurableSet_Ico,
      Set.Ico_union_Ico_eq_Ico (by norm_num) (by norm_num),
      ← measureReal_union Set.Ico_disjoint_Ico_same measurableSet_Ico,
      Set.Ico_union_Ico_eq_Ico (by norm_num) (by norm_num),
      ← measureReal_union Set.Ico_disjoint_Ico_same measurableSet_Ico,
      Set.Ico_union_Ico_eq_Ico (by norm_num) (by norm_num),
      ← measureReal_union Set.Ico_disjoint_Ico_same measurableSet_Ico,
      Set.Ico_union_Ico_eq_Ico (by norm_num) (by norm_num),
      ← measureReal_union Set.Ico_disjoint_Ico_same measurableSet_Ico,
      Set.Ico_union_Ico_eq_Ico (by norm_num) (by norm_num),
      ← measureReal_union Set.Ico_disjoint_Ico_same measurableSet_Ico,
      Set.Ico_union_Ico_eq_Ico (by norm_num) (by norm_num),
      ← measureReal_union Set.Ico_disjoint_Ico_same measurableSet_Ico,
      Set.Ico_union_Ico_eq_Ico (by norm_num) (by norm_num),
      ← measureReal_union hdisj8 measurableSet_Icc,
      Set.Ico_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    exact measureReal_mono fun x hx ↦ hx.2
  have hnum : (60 / 1000 : ℝ) <
      (-7 / 2 - -4) / ((32 / 10) * 149) + (-3 - -7 / 2) / ((32 / 10) * 55) +
        (-11 / 4 - -3) / ((32 / 10) * (202 / 10)) + (-5 / 2 - -11 / 4) / ((32 / 10) * (45 / 4)) +
        (-9 / 4 - -5 / 2) / ((32 / 10) * (74 / 10)) + (-17 / 8 - -9 / 4) / ((32 / 10) * 5) +
        (-2 - -17 / 8) / ((32 / 10) * (42 / 10)) + (-19 / 10 - -2) / ((32 / 10) * (35 / 10)) +
        (-9 / 5 - -19 / 10) / ((32 / 10) * (35 / 10)) := by norm_num
  rw [ProbabilityTheory.cdf_eq_real]
  linarith

private lemma cdf_gaussianReal_le_mgf (v : ℝ≥0) (c t : ℝ) (ht : t ≤ 0) :
    ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 v) c ≤
      Real.exp ((v : ℝ) * t ^ 2 / 2 - t * c) := by
  rw [ProbabilityTheory.cdf_eq_real]
  have hsub : Set.Iic c ⊆ {x : ℝ | Real.exp (t * c) ≤ Real.exp (t * x)} := fun x hx ↦ by
    rw [Set.mem_Iic] at hx; rw [Set.mem_ofPred_eq, Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left hx ht
  have hint : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (ProbabilityTheory.gaussianReal 0 v) :=
    ProbabilityTheory.integrable_exp_mul_gaussianReal t
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun x : ℝ ↦ (Real.exp_pos (t * x)).le) hint (Real.exp (t * c))
  have hmgf : (∫ x : ℝ, Real.exp (t * x) ∂ProbabilityTheory.gaussianReal 0 v) =
      Real.exp ((v : ℝ) * t ^ 2 / 2) := by
    have h1 := ProbabilityTheory.mgf_gaussianReal
      (ProbabilityTheory.HasLaw.id (μ := ProbabilityTheory.gaussianReal 0 v)) t
    simpa [ProbabilityTheory.mgf] using h1
  have hle1 : (ProbabilityTheory.gaussianReal 0 v).real (Set.Iic c) ≤
      (ProbabilityTheory.gaussianReal 0 v).real {x : ℝ | Real.exp (t * c) ≤ Real.exp (t * x)} :=
    measureReal_mono hsub
  have hle2 : Real.exp (t * c) *
      (ProbabilityTheory.gaussianReal 0 v).real {x : ℝ | Real.exp (t * c) ≤ Real.exp (t * x)} ≤
      Real.exp ((v : ℝ) * t ^ 2 / 2) := by
    have hm' : Real.exp (t * c) *
        (ProbabilityTheory.gaussianReal 0 v).real {x : ℝ | Real.exp (t * c) ≤ Real.exp (t * x)} ≤
        ∫ x : ℝ, Real.exp (t * x) ∂ProbabilityTheory.gaussianReal 0 v := by
      simpa [MeasureTheory.Measure.real, ENNReal.toReal_ofReal (Real.exp_pos _).le] using hmarkov
    linarith [hm', hmgf]
  calc (ProbabilityTheory.gaussianReal 0 v).real (Set.Iic c)
      ≤ (ProbabilityTheory.gaussianReal 0 v).real
          {x : ℝ | Real.exp (t * c) ≤ Real.exp (t * x)} := hle1
    _ = Real.exp (-(t * c)) * (Real.exp (t * c) *
          (ProbabilityTheory.gaussianReal 0 v).real
            {x : ℝ | Real.exp (t * c) ≤ Real.exp (t * x)}) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(t * c)) * Real.exp ((v : ℝ) * t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hle2 (Real.exp_pos _).le
    _ = Real.exp ((v : ℝ) * t ^ 2 / 2 - t * c) := by
        rw [← Real.exp_add, add_comm, sub_eq_add_neg]

private lemma exp_neg_rat_le {p q : ℕ} (hq : 0 < q) {M : ℝ} (hM : 0 < M)
    (hpow : (1 : ℝ) ≤ M ^ q * (271 / 100 : ℝ) ^ p) : Real.exp (-((p : ℝ) / (q : ℝ))) ≤ M := by
  have hexp1 : (271 / 100 : ℝ) ≤ Real.exp 1 :=
    (by norm_num : (271 / 100 : ℝ) ≤ 2.7182818283).trans Real.exp_one_gt_d9.le
  have hexp_nat : (271 / 100 : ℝ) ^ p ≤ Real.exp (p : ℝ) := by
    rw [show (p : ℝ) = (p : ℝ) * 1 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) hexp1 p
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have h1 : Real.exp (-((p : ℝ) / (q : ℝ))) ^ q ≤ M ^ q := by
    rw [← Real.exp_nat_mul, mul_neg, mul_div_cancel₀ _ hq_ne, Real.exp_neg]
    calc (Real.exp (p : ℝ))⁻¹ ≤ ((271 / 100 : ℝ) ^ p)⁻¹ := inv_anti₀ (by positivity) hexp_nat
      _ ≤ M ^ q := by
          rw [inv_le_comm₀ (by positivity) (pow_pos hM q), inv_le_iff_one_le_mul₀ (pow_pos hM q)]
          linarith
  exact le_of_pow_le_pow_left₀ hq.ne' hM.le h1

private lemma cdf_gaussianReal_2_48_neg_11_20_le :
    ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 ⟨2 / 48, by norm_num⟩) (-11 / 20) ≤
      28 / 1000 := by
  refine (cdf_gaussianReal_le_mgf ⟨2 / 48, by norm_num⟩ (-11 / 20) (-14) (by norm_num)).trans ?_
  have hexp_le : Real.exp ((2 / 48 : ℝ) * (-14) ^ 2 / 2 - (-14) * (-11 / 20)) ≤
      Real.exp (-((18 : ℕ) / (5 : ℕ) : ℝ)) := Real.exp_le_exp.mpr (by norm_num)
  exact hexp_le.trans (exp_neg_rat_le (p := 18) (q := 5) (by norm_num) (by norm_num) (by norm_num))

private lemma cdf_gaussianReal_neg_859_1000_le {v : ℝ≥0}
    (hv : (v : ℝ) ≤ 5000000 / 47904048) :
    ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 v) (-859 / 1000) ≤ 31 / 1000 := by
  refine (cdf_gaussianReal_le_mgf v (-859 / 1000) (-8) (by norm_num)).trans ?_
  have hexp_le : Real.exp ((v : ℝ) * (-8) ^ 2 / 2 - (-8) * (-859 / 1000)) ≤
      Real.exp (-((7 : ℕ) / (2 : ℕ) : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  exact hexp_le.trans (exp_neg_rat_le (p := 7) (q := 2) (by norm_num) (by norm_num) (by norm_num))

/-- Counterexample showing that continuity of `cdf μ` at $q_p$ without right-uniqueness is
insufficient for Theorem 5.1 of `arXiv:2511.04784`: for the atomless square-integrable Borel
probability law `bimodalPlateauMeasure` at $p = 1/2$, `cdf bimodalPlateauMeasure` is continuous
everywhere, $\mu_{\mathrm{plat}}.\mathrm{quantile}(1/2) = 1$, and $a_1 = 5/4$, yet
$\sqrt{n}(U_n(1/2) - 5/4)$ does not converge in distribution to $\mathcal{N}(0, v)$ for any
$v \in \mathbb{R}_{\ge 0}$. -/
theorem exists_continuousCdf_plateau_not_tendstoInDistribution_gaussian :
    let μ := bimodalPlateauMeasure
    let P : Measure (ℕ → Bool × ℝ) := Measure.infinitePi fun _ : ℕ ↦
      (ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩).prod
        (TauCeti.Probability.uniformMeasure 0 1)
    let X : ℕ → (ℕ → Bool × ℝ) → ℝ := fun i ω ↦ (if (ω i).1 then (2 : ℝ) else 0) + (ω i).2
    IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧ MemLp id 2 μ ∧
      Continuous (ProbabilityTheory.cdf μ) ∧
      (∀ x ∈ Set.Icc (1 : ℝ) 2, ProbabilityTheory.cdf μ x = 1 / 2) ∧
      μ.quantile (1 / 2) = 1 ∧ tailMoment μ 1 = 5 / 4 ∧
      ProbabilityTheory.iIndepFun X P ∧ (∀ i, ProbabilityTheory.HasLaw (X i) μ P) ∧
      ∀ (v : ℝ≥0) (Ω' : Type*) [MeasurableSpace Ω'] (P' : Measure Ω')
        [IsProbabilityMeasure P'] (Z : Ω' → ℝ),
        ProbabilityTheory.HasLaw Z (ProbabilityTheory.gaussianReal 0 v) P' →
        ¬ MeasureTheory.TendstoInDistribution
          (fun (n : ℕ) ω ↦ √(n : ℝ) *
            (orderStatTailMean (1 / 2) (fun i : Fin n ↦ X i ω) - tailMoment μ (μ.quantile (1 / 2))))
          Filter.atTop Z (fun _ ↦ P) P' := by
  dsimp only
  let μ := bimodalPlateauMeasure
  let P : Measure (ℕ → Bool × ℝ) := Measure.infinitePi fun _ : ℕ ↦ plateauBaseLaw
  let X : ℕ → (ℕ → Bool × ℝ) → ℝ := fun i ω ↦ plateauMap (ω i)
  have hindep : ProbabilityTheory.iIndepFun X P :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ plateauBaseLaw)).comp
      (fun _ ↦ plateauMap) (fun _ ↦ measurable_plateauMap)
  have hlaw : ∀ i : ℕ, ProbabilityTheory.HasLaw (X i) μ P := fun i ↦ by
    refine ⟨(measurable_plateauMap.comp (measurable_pi_apply i)).aemeasurable, ?_⟩
    have heval : MeasureTheory.Measure.map (fun ω : ℕ → Bool × ℝ ↦ ω i) P = plateauBaseLaw :=
      MeasureTheory.Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ plateauBaseLaw) i
    change MeasureTheory.Measure.map (plateauMap ∘ fun ω : ℕ → Bool × ℝ ↦ ω i) P =
      MeasureTheory.Measure.map plateauMap plateauBaseLaw
    rw [← MeasureTheory.Measure.map_map measurable_plateauMap (measurable_pi_apply i), heval]
  refine ⟨isProbabilityMeasure_bimodalPlateauMeasure, nullSingletonClass_bimodalPlateauMeasure,
    memLp_id_two_bimodalPlateauMeasure, continuous_cdf_bimodalPlateauMeasure,
    fun _ hx ↦ cdf_bimodalPlateauMeasure_eq_half_of_mem_Icc hx,
    quantile_bimodalPlateauMeasure_half, tailMoment_bimodalPlateauMeasure_one, hindep, hlaw, ?_⟩
  rintro v Ω' _ P' _ Z hZ hconv
  rw [quantile_bimodalPlateauMeasure_half, tailMoment_bimodalPlateauMeasure_one] at hconv
  let fA : Bool × ℝ → ℝ := fun z ↦ (if z.1 then (1 : ℝ) else 0) * z.2 - 1 / 4
  let fC : Bool × ℝ → ℝ := fun z ↦ (if z.1 then (1 : ℝ) else 0) * (2 + z.2) - 5 / 4
  let fD : Bool × ℝ → ℝ := fun z ↦ (if z.1 then (1 : ℝ) else 0) * (z.2 - 1 / 2)
  have hfA_meas : Measurable fA :=
    (((Measurable.ite (measurableSet_singleton true) measurable_const measurable_const).comp
      measurable_fst).mul measurable_snd).sub measurable_const
  have hfC_meas : Measurable fC :=
    (((Measurable.ite (measurableSet_singleton true) measurable_const measurable_const).comp
      measurable_fst).mul (measurable_const.add measurable_snd)).sub measurable_const
  have hfD_meas : Measurable fD :=
    ((Measurable.ite (measurableSet_singleton true) measurable_const measurable_const).comp
      measurable_fst).mul (measurable_snd.sub measurable_const)
  have hfA_lp : MemLp fA 2 plateauBaseLaw := by
    refine MemLp.of_bound hfA_meas.aestronglyMeasurable 2 ?_
    filter_upwards [ae_snd_mem_Ioc_plateauBaseLaw] with z hz
    dsimp [fA]; rw [abs_le]; split_ifs <;> constructor <;> linarith [hz.1, hz.2]
  have hfC_lp : MemLp fC 2 plateauBaseLaw := by
    refine MemLp.of_bound hfC_meas.aestronglyMeasurable 3 ?_
    filter_upwards [ae_snd_mem_Ioc_plateauBaseLaw] with z hz
    dsimp [fC]; rw [abs_le]; split_ifs <;> constructor <;> linarith [hz.1, hz.2]
  have hfD_lp : MemLp fD 2 plateauBaseLaw := by
    refine MemLp.of_bound hfD_meas.aestronglyMeasurable 1 ?_
    filter_upwards [ae_snd_mem_Ioc_plateauBaseLaw] with z hz
    dsimp [fD]; rw [abs_le]; split_ifs <;> constructor <;> linarith [hz.1, hz.2]
  have hu_id : (∫ r : ℝ, r ∂TauCeti.Probability.uniformMeasure 0 1) = 1 / 2 := by
    rw [TauCeti.Probability.integral_id_uniformMeasure zero_lt_one]; norm_num
  have hu_sq : (∫ r : ℝ, r ^ 2 ∂TauCeti.Probability.uniformMeasure 0 1) = 1 / 3 := by
    rw [TauCeti.Probability.integral_uniformMeasure zero_le_one, integral_pow]; norm_num
  have hu_2r_sq : (∫ r : ℝ, (2 + r) ^ 2 ∂TauCeti.Probability.uniformMeasure 0 1) = 19 / 3 := by
    have hpoly : (fun r : ℝ ↦ (2 + r) ^ 2) = fun r : ℝ ↦ 4 + (4 * r + r ^ 2) := by ext r; ring
    have hint1 : Integrable (fun r : ℝ ↦ 4 * r) (TauCeti.Probability.uniformMeasure 0 1) :=
      (memLp_id_two_uniformMeasure_zero_one.integrable one_le_two).const_mul 4
    have hint2 : Integrable (fun r : ℝ ↦ r ^ 2) (TauCeti.Probability.uniformMeasure 0 1) := by
      simpa using memLp_id_two_uniformMeasure_zero_one.integrable_sq
    rw [hpoly, integral_add (f := fun _ ↦ (4 : ℝ)) (g := fun r ↦ 4 * r + r ^ 2)
        (integrable_const (4 : ℝ)) (hint1.add hint2),
      integral_add (f := fun r ↦ 4 * r) (g := fun r ↦ r ^ 2) hint1 hint2,
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul, hu_id, hu_sq]
    norm_num
  have hu_half_sq :
      (∫ r : ℝ, (r - 1 / 2) ^ 2 ∂TauCeti.Probability.uniformMeasure 0 1) = 1 / 12 := by
    have hv := TauCeti.Probability.variance_id_uniformMeasure (a := 0) (b := 1) zero_lt_one
    rw [ProbabilityTheory.variance_eq_integral
      (memLp_id_two_uniformMeasure_zero_one.aemeasurable)] at hv
    simp only [id_eq] at hv; rw [hu_id] at hv; linarith
  have hfA_mean : (∫ z : Bool × ℝ, fA z ∂plateauBaseLaw) = 0 := by
    dsimp [fA]
    have hid_int : Integrable (fun r : ℝ ↦ r) (TauCeti.Probability.uniformMeasure 0 1) :=
      memLp_id_two_uniformMeasure_zero_one.integrable one_le_two
    rw [integral_sub (integrable_plateauBaseLaw_indicator_mul hid_int) (integrable_const _),
      integral_plateauBaseLaw_indicator_mul hid_int, hu_id, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    norm_num
  have hfC_mean : (∫ z : Bool × ℝ, fC z ∂plateauBaseLaw) = 0 := by
    dsimp [fC]
    have hid_int : Integrable (fun r : ℝ ↦ r) (TauCeti.Probability.uniformMeasure 0 1) :=
      memLp_id_two_uniformMeasure_zero_one.integrable one_le_two
    have hg : Integrable (fun r : ℝ ↦ 2 + r) (TauCeti.Probability.uniformMeasure 0 1) :=
      (integrable_const 2).add hid_int
    rw [integral_sub (integrable_plateauBaseLaw_indicator_mul hg) (integrable_const _),
      integral_plateauBaseLaw_indicator_mul hg, integral_add (integrable_const 2) hid_int,
      integral_const, probReal_univ, smul_eq_mul, one_mul, hu_id,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    norm_num
  have hfD_mean : (∫ z : Bool × ℝ, fD z ∂plateauBaseLaw) = 0 := by
    dsimp [fD]
    have hid_int : Integrable (fun r : ℝ ↦ r) (TauCeti.Probability.uniformMeasure 0 1) :=
      memLp_id_two_uniformMeasure_zero_one.integrable one_le_two
    have hg : Integrable (fun r : ℝ ↦ r - 1 / 2) (TauCeti.Probability.uniformMeasure 0 1) :=
      hid_int.sub (integrable_const _)
    rw [integral_plateauBaseLaw_indicator_mul hg, integral_sub hid_int (integrable_const _),
      hu_id, integral_const, probReal_univ, smul_eq_mul, one_mul]
    norm_num
  have hfA_var : Var[fA; plateauBaseLaw] = 5 / 48 := by
    rw [ProbabilityTheory.variance_eq_integral hfA_lp.aemeasurable, hfA_mean]
    have hsq : (fun z : Bool × ℝ ↦ (fA z - 0) ^ 2) =
        fun z ↦ (if z.1 then (1 : ℝ) else 0) * z.2 ^ 2 -
          (1 / 2) * ((if z.1 then (1 : ℝ) else 0) * z.2) + 1 / 16 := by
      ext z; dsimp [fA]; split_ifs <;> ring
    rw [hsq]
    have hid_int : Integrable (fun r : ℝ ↦ r) (TauCeti.Probability.uniformMeasure 0 1) :=
      memLp_id_two_uniformMeasure_zero_one.integrable one_le_two
    have hsq_int : Integrable (fun r : ℝ ↦ r ^ 2) (TauCeti.Probability.uniformMeasure 0 1) := by
      simpa using memLp_id_two_uniformMeasure_zero_one.integrable_sq
    let g1 : Bool × ℝ → ℝ := fun z ↦ (if z.1 then (1 : ℝ) else 0) * z.2 ^ 2
    let g2 : Bool × ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * ((if z.1 then (1 : ℝ) else 0) * z.2)
    have h1 : Integrable g1 plateauBaseLaw := integrable_plateauBaseLaw_indicator_mul hsq_int
    have h2 : Integrable g2 plateauBaseLaw :=
      (integrable_plateauBaseLaw_indicator_mul hid_int).const_mul _
    rw [integral_add (f := fun z ↦ g1 z - g2 z) (g := fun _ ↦ (1 / 16 : ℝ))
        (h1.sub h2) (integrable_const _),
      integral_sub (f := g1) (g := g2) h1 h2]
    dsimp [g1, g2]
    rw [integral_const_mul, integral_plateauBaseLaw_indicator_mul hsq_int, hu_sq,
      integral_plateauBaseLaw_indicator_mul hid_int, hu_id, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    norm_num
  have hfC_var : Var[fC; plateauBaseLaw] = 77 / 48 := by
    rw [ProbabilityTheory.variance_eq_integral hfC_lp.aemeasurable, hfC_mean]
    have hsq : (fun z : Bool × ℝ ↦ (fC z - 0) ^ 2) =
        fun z ↦ (if z.1 then (1 : ℝ) else 0) * (2 + z.2) ^ 2 -
          (5 / 2) * ((if z.1 then (1 : ℝ) else 0) * (2 + z.2)) + 25 / 16 := by
      ext z; dsimp [fC]; split_ifs <;> ring
    rw [hsq]
    have hid_int : Integrable (fun r : ℝ ↦ r) (TauCeti.Probability.uniformMeasure 0 1) :=
      memLp_id_two_uniformMeasure_zero_one.integrable one_le_two
    have hg1 : Integrable (fun r : ℝ ↦ 2 + r) (TauCeti.Probability.uniformMeasure 0 1) :=
      (integrable_const 2).add hid_int
    have hg2 : Integrable (fun r : ℝ ↦ (2 + r) ^ 2) (TauCeti.Probability.uniformMeasure 0 1) :=
      ((memLp_const 2).add memLp_id_two_uniformMeasure_zero_one).integrable_sq
    let g1 : Bool × ℝ → ℝ := fun z ↦ (if z.1 then (1 : ℝ) else 0) * (2 + z.2) ^ 2
    let g2 : Bool × ℝ → ℝ := fun z ↦ (5 / 2 : ℝ) * ((if z.1 then (1 : ℝ) else 0) * (2 + z.2))
    have h1 : Integrable g1 plateauBaseLaw := integrable_plateauBaseLaw_indicator_mul hg2
    have h2 : Integrable g2 plateauBaseLaw :=
      (integrable_plateauBaseLaw_indicator_mul hg1).const_mul _
    rw [integral_add (f := fun z ↦ g1 z - g2 z) (g := fun _ ↦ (25 / 16 : ℝ))
        (h1.sub h2) (integrable_const _),
      integral_sub (f := g1) (g := g2) h1 h2]
    dsimp [g1, g2]
    rw [integral_const_mul, integral_plateauBaseLaw_indicator_mul hg2, hu_2r_sq,
      integral_plateauBaseLaw_indicator_mul hg1, integral_add (integrable_const 2) hid_int,
      integral_const, probReal_univ, smul_eq_mul, one_mul, hu_id,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    norm_num
  have hfD_var : Var[fD; plateauBaseLaw] = 2 / 48 := by
    rw [ProbabilityTheory.variance_eq_integral hfD_lp.aemeasurable, hfD_mean]
    have hsq : (fun z : Bool × ℝ ↦ (fD z - 0) ^ 2) =
        fun z ↦ (if z.1 then (1 : ℝ) else 0) * (z.2 - 1 / 2) ^ 2 := by
      ext z; dsimp [fD]; split_ifs <;> ring
    rw [hsq]
    have hg2 : Integrable (fun r : ℝ ↦ (r - 1 / 2) ^ 2) (TauCeti.Probability.uniformMeasure 0 1) :=
      (memLp_id_two_uniformMeasure_zero_one.sub (memLp_const _)).integrable_sq
    rw [integral_plateauBaseLaw_indicator_mul hg2, hu_half_sq]
    norm_num
  have hclt_odd (f : Bool × ℝ → ℝ) (hf_meas : Measurable f) (hf_lp : MemLp f 2 plateauBaseLaw)
      (hf_mean : (∫ z, f z ∂plateauBaseLaw) = 0) (w : ℝ≥0) (hw : Var[f; plateauBaseLaw] = w)
      (x : ℝ) (hx : x ≠ 0) :
      Filter.Tendsto
        (fun m : ℕ ↦ P.real {ω | (√((2 * m + 1 : ℕ) : ℝ))⁻¹ *
          ∑ i : Fin (2 * m + 1), f (ω i) ≤ x})
        Filter.atTop (nhds (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 w) x)) := by
    let W : ℕ → (ℕ → Bool × ℝ) → ℝ := fun i ω ↦ f (ω i)
    have hW_law (i : ℕ) :
        ProbabilityTheory.HasLaw (W i) (MeasureTheory.Measure.map f plateauBaseLaw) P := by
      refine ⟨(hf_meas.comp (measurable_pi_apply i)).aemeasurable, ?_⟩
      have heval : MeasureTheory.Measure.map (fun ω : ℕ → Bool × ℝ ↦ ω i) P = plateauBaseLaw :=
        MeasureTheory.Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ plateauBaseLaw) i
      change MeasureTheory.Measure.map (f ∘ fun ω : ℕ → Bool × ℝ ↦ ω i) P =
        MeasureTheory.Measure.map f plateauBaseLaw
      rw [← MeasureTheory.Measure.map_map hf_meas (measurable_pi_apply i), heval]
    have hW0_lp : MemLp (W 0) 2 P := by
      have heval0 : MeasureTheory.Measure.map (fun ω : ℕ → Bool × ℝ ↦ ω 0) P = plateauBaseLaw :=
        MeasureTheory.Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ plateauBaseLaw) 0
      have hf_map : MemLp f 2 (MeasureTheory.Measure.map (fun ω : ℕ → Bool × ℝ ↦ ω 0) P) := by
        rw [heval0]; exact hf_lp
      exact (memLp_map_measure_iff hf_map.aestronglyMeasurable
        (measurable_pi_apply 0).aemeasurable).mp hf_map
    have hW_indep : ProbabilityTheory.iIndepFun W P :=
      (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ plateauBaseLaw)).comp
        (fun _ ↦ f) (fun _ ↦ hf_meas)
    have hW_ident (i : ℕ) : ProbabilityTheory.IdentDistrib (W i) (W 0) P P :=
      (hW_law i).identDistrib (hW_law 0)
    have hW_mean : (∫ ω, W 0 ω ∂P) = 0 := by
      have hmap : MeasureTheory.Measure.map (fun ω : ℕ → Bool × ℝ ↦ ω 0) P = plateauBaseLaw :=
        MeasureTheory.Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ plateauBaseLaw) 0
      change (∫ ω, f (ω 0) ∂P) = 0
      rw [← integral_map (measurable_pi_apply 0).aemeasurable
        (hmap.symm ▸ hf_lp.aestronglyMeasurable), hmap, hf_mean]
    have hW_var : Var[W 0; P].toNNReal = w := by
      apply NNReal.coe_injective
      have hv0 : Var[W 0; P] = Var[f; plateauBaseLaw] := by
        have hmap : MeasureTheory.Measure.map (fun ω : ℕ → Bool × ℝ ↦ ω 0) P = plateauBaseLaw :=
          MeasureTheory.Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ plateauBaseLaw) 0
        have hvm := ProbabilityTheory.variance_map (μ := P)
          (Y := fun ω : ℕ → Bool × ℝ ↦ ω 0) (X := f)
          (hmap.symm ▸ hf_meas.aemeasurable) (measurable_pi_apply 0).aemeasurable
        rw [hmap] at hvm
        exact hvm.symm
      rw [hv0, hw, Real.coe_toNNReal _ w.coe_nonneg]
    have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub
      (P' := ProbabilityTheory.gaussianReal 0 w) (Y := id)
      (hW_var ▸ ProbabilityTheory.HasLaw.id) hW0_lp hW_indep hW_ident
    have hsub_tendsto : Filter.Tendsto (fun m : ℕ ↦ 2 * m + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun b ↦ ⟨b, by omega⟩
    have hclt_sub : MeasureTheory.TendstoInDistribution
        (fun m ω ↦ (√((2 * m + 1 : ℕ) : ℝ))⁻¹ *
          (∑ k ∈ Finset.range (2 * m + 1), W k ω -
            ((2 * m + 1 : ℕ) : ℝ) * ∫ x, W 0 x ∂P))
        Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P) (ProbabilityTheory.gaussianReal 0 w) :=
      ⟨fun m ↦ hclt.forall_aemeasurable (2 * m + 1), hclt.aemeasurable_limit,
        hclt.tendsto.comp hsub_tendsto⟩
    have hlim := tendsto_measureReal_le_of_tendstoInDistribution_gaussianReal
      ProbabilityTheory.HasLaw.id hclt_sub hx
    refine hlim.congr fun m ↦ ?_
    congr 1; ext ω
    simp only [Set.mem_ofPred_eq, hW_mean, mul_zero, sub_zero]
    rw [← Fin.sum_univ_eq_sum_range]
  have hae_all : ∀ᵐ ω ∂P, ∀ i : ℕ, (ω i).2 ∈ Set.Ioc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro i
    have hi : ∀ᵐ z ∂MeasureTheory.Measure.map (fun ω : ℕ → Bool × ℝ ↦ ω i) P,
        z.2 ∈ Set.Ioc (0 : ℝ) 1 := by
      rw [MeasureTheory.Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ plateauBaseLaw) i]
      exact ae_snd_mem_Ioc_plateauBaseLaw
    exact (ae_map_iff (measurable_pi_apply i).aemeasurable
      (measurableSet_Ioc.preimage measurable_snd)).mp hi
  let Y : ℕ → (ℕ → Bool × ℝ) → ℝ := fun n ω ↦
    √(n : ℝ) * (orderStatTailMean (1 / 2) (fun i : Fin n ↦ X i ω) - 5 / 4)
  have hsub_tendsto : Filter.Tendsto (fun m : ℕ ↦ 2 * m + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun b ↦ ⟨b, by omega⟩
  have hconv_odd : MeasureTheory.TendstoInDistribution
      (fun m : ℕ ↦ Y (2 * m + 1)) Filter.atTop Z (fun _ ↦ P) P' :=
    ⟨fun m ↦ hconv.forall_aemeasurable (2 * m + 1), hconv.aemeasurable_limit,
      hconv.tendsto.comp hsub_tendsto⟩
  have hY_odd_lim := fun (x : ℝ) (hx : x ≠ 0) ↦
    tendsto_measureReal_le_of_tendstoInDistribution_gaussianReal hZ hconv_odd hx
  have hY_eq (m : ℕ) (ω : ℕ → Bool × ℝ) : Y (2 * m + 1) ω = (√((2 * m + 1 : ℕ) : ℝ))⁻¹ *
      (orderStatTailSum (1 / 2) (plateauTuple m fun i : Fin (2 * m + 1) ↦ ω (i : ℕ)) -
        ((2 * m + 1 : ℕ) : ℝ) * (5 / 4)) := by
    dsimp [Y, X]
    rw [orderStatTailMean_apply]
    have htuple : (fun i : Fin (2 * m + 1) ↦ plateauMap (ω (i : ℕ))) =
        plateauTuple m fun i : Fin (2 * m + 1) ↦ ω (i : ℕ) := by
      ext i; dsimp [plateauTuple]
    rw [htuple]
    have hsqrt_pos : 0 < √((2 * m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hn_ne : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hsq : √((2 * m + 1 : ℕ) : ℝ) ^ 2 = ((2 * m + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
    field_simp [hn_ne, hsqrt_pos.ne']
    rw [hsq]
  -- Step 1: Upper tail at x = 999 / 1000 gives v ≤ (5 / 48) / (999 / 1000) ^ 2
  let w_upper : ℝ≥0 := ⟨(5 / 48) / (999 / 1000) ^ 2, by norm_num⟩
  have hw_upper_val : (w_upper : ℝ) = (5 / 48) / (999 / 1000) ^ 2 := rfl
  have hv_le : v ≤ w_upper := by
    refine var_le_of_cdf_gaussianReal_one_ge (w := w_upper)
      (by rw [hw_upper_val]; norm_num) ?_
    have hlimA :=
      hclt_odd fA hfA_meas hfA_lp hfA_mean ⟨5 / 48, by norm_num⟩ hfA_var (999 / 1000) (by norm_num)
    have hlimY := hY_odd_lim 1 one_ne_zero
    have hcdf_shift :
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 ⟨5 / 48, by norm_num⟩)
          (999 / 1000) = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 w_upper) 1 := by
      rw [cdf_gaussianReal_div_sqrt ⟨5 / 48, by norm_num⟩ (by change (0 : ℝ) < 5 / 48; norm_num)
          (999 / 1000),
        cdf_gaussianReal_div_sqrt w_upper (by rw [hw_upper_val]; norm_num) 1]
      congr 1
      rw [hw_upper_val, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
      have hsqrt_ne : √(5 / 48 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      change (999 / 1000 : ℝ) / √(5 / 48 : ℝ) = 1 / (√(5 / 48 : ℝ) / (999 / 1000 : ℝ))
      field_simp [hsqrt_ne]
    rw [← hcdf_shift]
    refine le_of_tendsto_of_tendsto hlimA hlimY
      (Filter.eventually_atTop.mpr ⟨500000, fun m hm ↦ ?_⟩)
    have hsqrt_ge : 1000 ≤ √((2 * m + 1 : ℕ) : ℝ) := by
      rw [show (1000 : ℝ) = √(1000 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      have hm' : (500000 : ℝ) ≤ m := Nat.cast_le.mpr hm
      exact Real.sqrt_le_sqrt (by push_cast; linarith)
    have hsqrt_pos : 0 < √((2 * m + 1 : ℕ) : ℝ) := by linarith
    let EA := {ω : ℕ → Bool × ℝ | (√((2 * m + 1 : ℕ) : ℝ))⁻¹ *
      ∑ i : Fin (2 * m + 1), fA (ω (i : ℕ)) ≤ 999 / 1000}
    let EY1 := {ω : ℕ → Bool × ℝ | Y (2 * m + 1) ω ≤ 1}
    have hae_sub : ∀ᵐ ω ∂P, ω ∈ EA → ω ∈ EY1 := by
      filter_upwards [hae_all] with ω hω hA
      simp only [EA, EY1, Set.mem_ofPred_eq] at hA ⊢
      by_contra hY_gt
      push Not at hY_gt
      have hub := plateau_upper_sum_bound (z := fun i : Fin (2 * m + 1) ↦ ω (i : ℕ))
        (fun i ↦ Set.Ioc_subset_Icc_self (hω (i : ℕ)))
      rw [hY_eq, lt_inv_mul_iff₀ hsqrt_pos] at hY_gt
      rw [inv_mul_le_iff₀ hsqrt_pos] at hA
      have hA_sum :
          (∑ i : Fin (2 * m + 1), fA (ω (i : ℕ))) ≤ (999 / 1000) * √((2 * m + 1 : ℕ) : ℝ) := by
        linarith
      dsimp [fA] at hA_sum
      linarith [hub, hY_gt, hA_sum, hsqrt_ge]
    have hnull : P (EA \ EY1) = 0 := by
      rw [ae_iff] at hae_sub
      convert hae_sub using 2
      ext ω
      simp [not_imp]
    calc P.real EA
        ≤ P.real (EY1 ∪ (EA \ EY1)) := measureReal_mono fun ω hω ↦ by
          by_cases h : ω ∈ EY1 <;> simp [hω, h]
      _ ≤ P.real EY1 + P.real (EA \ EY1) := measureReal_union_le _ _
      _ = P.real EY1 := by simp [MeasureTheory.Measure.real, hnull]
  -- Step 2: Lower tail at -859 / 1000 gives 60/1000 - 28/1000 ≤ 31/1000, contradiction
  have hfD_neg_mean : (∫ z : Bool × ℝ, (-fD z) ∂plateauBaseLaw) = 0 := by
    rw [integral_neg, hfD_mean, neg_zero]
  have hfD_neg_var : Var[fun z : Bool × ℝ ↦ -fD z; plateauBaseLaw] = 2 / 48 := by
    change Var[-fD; plateauBaseLaw] = 2 / 48
    rw [ProbabilityTheory.variance_neg, hfD_var]
  have hlimC :=
    hclt_odd fC hfC_meas hfC_lp hfC_mean ⟨77 / 48, by norm_num⟩ hfC_var (-9 / 5) (by norm_num)
  have hlimD := hclt_odd (fun z ↦ -fD z) hfD_meas.neg hfD_lp.neg hfD_neg_mean
    ⟨2 / 48, by norm_num⟩ hfD_neg_var (-11 / 20) (by norm_num)
  have hlimY_neg := hY_odd_lim (-859 / 1000) (by norm_num)
  have hcdf_ineq :
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 ⟨77 / 48, by norm_num⟩) (-9 / 5) -
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 ⟨2 / 48, by norm_num⟩)
          (-11 / 20) ≤
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 v) (-859 / 1000) := by
    refine le_of_tendsto_of_tendsto (hlimC.sub hlimD) hlimY_neg
      (Filter.eventually_atTop.mpr ⟨500000, fun m hm ↦ ?_⟩)
    have hsqrt_ge : 1000 ≤ √((2 * m + 1 : ℕ) : ℝ) := by
      rw [show (1000 : ℝ) = √(1000 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      have hm' : (500000 : ℝ) ≤ m := Nat.cast_le.mpr hm
      exact Real.sqrt_le_sqrt (by push_cast; linarith)
    have hsqrt_pos : 0 < √((2 * m + 1 : ℕ) : ℝ) := by linarith
    let EC := {ω : ℕ → Bool × ℝ | (√((2 * m + 1 : ℕ) : ℝ))⁻¹ *
      ∑ i : Fin (2 * m + 1), fC (ω (i : ℕ)) ≤ -9 / 5}
    let ED := {ω : ℕ → Bool × ℝ | (√((2 * m + 1 : ℕ) : ℝ))⁻¹ *
      ∑ i : Fin (2 * m + 1), (-fD (ω (i : ℕ))) ≤ -11 / 20}
    let EY := {ω : ℕ → Bool × ℝ | Y (2 * m + 1) ω ≤ -859 / 1000}
    have hae_sub : ∀ᵐ ω ∂P, ω ∈ EC \ ED → ω ∈ EY := by
      filter_upwards [hae_all] with ω hω ⟨hC_mem, hD_nmem⟩
      simp only [EC, ED, EY, Set.mem_ofPred_eq] at hC_mem hD_nmem ⊢
      rw [inv_mul_le_iff₀ hsqrt_pos] at hC_mem hD_nmem
      have hC_sum :
          (∑ i : Fin (2 * m + 1), fC (ω (i : ℕ))) ≤ (-9 / 5) * √((2 * m + 1 : ℕ) : ℝ) := by
        linarith
      have hD_sum :
          (∑ i : Fin (2 * m + 1), fD (ω (i : ℕ))) ≤ (11 / 20) * √((2 * m + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_neg_distrib] at hD_nmem
        linarith
      have hlb := plateau_lower_sum_bound (z := fun i : Fin (2 * m + 1) ↦ ω (i : ℕ))
        (fun i ↦ Set.Ioc_subset_Icc_self (hω (i : ℕ)))
      dsimp [fC, fD] at hC_sum hD_sum
      rw [hY_eq, inv_mul_le_iff₀ hsqrt_pos]
      linarith
    have hdiff_le : P.real EC - P.real ED ≤ P.real (EC \ ED) := by
      have h1 : P.real EC ≤ P.real (EC \ ED) + P.real ED := by
        calc P.real EC ≤ P.real ((EC \ ED) ∪ ED) :=
              measureReal_mono (Set.subset_union_left.trans Set.sdiff_union_self.superset)
          _ ≤ P.real (EC \ ED) + P.real ED := measureReal_union_le _ _
      linarith
    have hnull : P ((EC \ ED) \ EY) = 0 := by
      rw [ae_iff] at hae_sub
      convert hae_sub using 2
      ext ω
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_imp, and_assoc]
    have hmono : P.real (EC \ ED) ≤ P.real EY := by
      calc P.real (EC \ ED)
          ≤ P.real (EY ∪ ((EC \ ED) \ EY)) := measureReal_mono fun ω hω ↦ by
            by_cases h : ω ∈ EY <;> simp [hω, h]
        _ ≤ P.real EY + P.real ((EC \ ED) \ EY) := measureReal_union_le _ _
        _ = P.real EY := by simp [MeasureTheory.Measure.real, hnull]
    dsimp only [EC, ED, EY] at hdiff_le hmono
    linarith
  have h77 := sixty_div_1000_lt_cdf_gaussianReal_77_48_neg_nine_fifths
  have h2 := cdf_gaussianReal_2_48_neg_11_20_le
  have hv_real : (v : ℝ) ≤ 5000000 / 47904048 :=
    (NNReal.coe_le_coe.mpr hv_le).trans_eq (by rw [hw_upper_val]; norm_num)
  have hv_bound := cdf_gaussianReal_neg_859_1000_le hv_real
  linarith

end Papers.arxiv_2511_04784
