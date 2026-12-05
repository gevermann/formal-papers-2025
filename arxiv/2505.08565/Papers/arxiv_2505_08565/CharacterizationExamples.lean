module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganesh Vishnu Avhad, Ananya Lahiri,
   Sudheesh K. Kattumannil, "On testing the class of symmetry using entropy characterization and
   empirical likelihood approach", arXiv:2505.08565, https://arxiv.org/abs/2505.08565. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2505.08565/README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2505_08565.EntropyCharacterization
public import TauCeti.Probability.Distributions.Logistic.Basic
public import TauCeti.Probability.Distributions.StudentT.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Section 2.1 Examples for the Entropy Departure Measure

Formalization of the three concrete distribution examples in Section 2.1 (lines 205–272) of
Avhad, Lahiri, and Kattumannil (`arXiv:2505.08565`), "On testing the class of symmetry using
entropy characterization and empirical likelihood approach", together with a non-vacuity witness for
the restricted conditional converse of Theorem 1, proved under standard Lean axioms.

## Main declarations

- `departureDelta_uniformMeasure_neg_one_one`: exact values $\Delta_1 = 1 / 12$,
  $\Delta_2 = 1 / 12$, and $\Delta = 0$ for $\mathrm{Uniform}(-1, 1)$.
- `departureDelta_logisticMeasure_zero_one`: exact values $\Delta_1 = 1 / 4$,
  $\Delta_2 = 1 / 4$, and $\Delta = 0$ for $\mathrm{Logistic}(0, 1)$, correcting the paper's
  $3 / 4$ calculation.
- `departureDelta_expMeasure_one`: exact values $\Delta_1 = 1 / 6$, $\Delta_2 = 1 / 12$, and
  $\Delta = 1 / 12$ for $\mathrm{Exponential}(1)$, documenting the intermediate
  values $5 / 12$ and $1 / 3$ in the paper.
- `exists_isSymmetricMeasure_of_genCumulResidualEntropy_eq_witness`: non-vacuity witness for
  `isSymmetricMeasure_of_genCumulResidualEntropy_eq` using Student's $t(2)$ law with unit weight
  and median $u_0 = 0$.

## Source correspondence

- `departureDelta_uniformMeasure_neg_one_one`: Section 2.1 Example 1 (lines 205–224).
- `departureDelta_logisticMeasure_zero_one`: Section 2.1 Example 2 (lines 227–247).
- `departureDelta_expMeasure_one`: Section 2.1 Example 3 (lines 250–272).

## Formalization notes

- In Section 2.1 Example 2 (lines 236–246), the paper writes $3 / 4$ for the
  $\mathrm{Logistic}(0, 1)$ integrals (evaluating $\int_0^1 (1 - t)(-\log t)\, dt$ instead of
  $\int_0^1 t(-\log t)\, dt$); the exact value of both $\Delta_1$ and $\Delta_2$ is $1 / 4$
  (`departureDelta_logisticMeasure_zero_one`).
- In Section 2.1 Example 3 (lines 259–270), intermediate typographical discrepancies in the
  integrand give $5 / 12$ for $\Delta_1$ and $1 / 3$ for $\Delta_2$, whereas the exact values are
  $\Delta_1 = 1 / 6$ and $\Delta_2 = 1 / 12$, with difference
  $\Delta = \Delta_1 - \Delta_2 = 1 / 12$ agreeing (`departureDelta_expMeasure_one`).
  See `Papers/arxiv-2505.08565/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_08565

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### 1. Section 2.1 Example 1: Uniform$(-1, 1)$ -/

private lemma nullSingletonClass_uniformMeasure (a b : ℝ) :
    NullSingletonClass (TauCeti.Probability.uniformMeasure a b) := by
  refine ⟨fun x ↦ ?_⟩
  rw [TauCeti.Probability.uniformMeasure_apply]
  exact mul_eq_zero_of_right _ (measure_mono_null inter_subset_left Real.volume_singleton)

private lemma isSymmetricAbout_uniformMeasure_neg_one_one :
    IsSymmetricAbout (TauCeti.Probability.uniformMeasure (-1) 1) 0 := by
  have h11 : (-1 : ℝ) < 1 := by norm_num
  have hprob : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure h11
  have hna : NullSingletonClass (TauCeti.Probability.uniformMeasure (-1) 1) :=
    nullSingletonClass_uniformMeasure (-1) 1
  have hmeas : Measurable (fun x : ℝ ↦ 2 * (0 : ℝ) - x) := measurable_const.sub measurable_id
  have hprob_map : IsProbabilityMeasure
      ((TauCeti.Probability.uniformMeasure (-1) 1).map (fun x : ℝ ↦ 2 * (0 : ℝ) - x)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr hprob
  rw [isSymmetricAbout_iff, ← Measure.cdf_eq_iff]
  ext x
  have hpre : (fun z : ℝ ↦ 2 * (0 : ℝ) - z) ⁻¹' Iic x = Ici (-x) := by
    ext z; simp only [mem_preimage, mem_Iic, mem_Ici]; constructor <;> intro h <;> linarith
  have hcdf_map : cdf ((TauCeti.Probability.uniformMeasure (-1) 1).map
      (fun z : ℝ ↦ 2 * (0 : ℝ) - z)) x =
      survivalFun (TauCeti.Probability.uniformMeasure (-1) 1) (-x) := by
    rw [cdf_eq_real, measureReal_def, Measure.map_apply hmeas measurableSet_Iic, hpre,
      ← measureReal_def, ← measureReal_congr Ioi_ae_eq_Ici, survivalFun_eq_measureReal_Ioi]
  rw [hcdf_map, survivalFun_def, TauCeti.Probability.cdf_uniformMeasure h11 x,
    TauCeti.Probability.cdf_uniformMeasure h11 (-x)]
  by_cases hx1 : x ≤ -1
  · have hx2 : 1 ≤ -x := by linarith
    have hx3 : ¬(-x ≤ -1) := by linarith
    simp [hx1, hx2, hx3]
  · by_cases hx2 : 1 ≤ x
    · have hx3 : -x ≤ -1 := by linarith
      simp [hx1, hx2, hx3]
    · have hx3 : ¬(-x ≤ -1) := by linarith
      have hx4 : ¬(1 ≤ -x) := by linarith
      simp only [hx1, hx2, hx3, hx4, ↓reduceIte]; ring

private lemma uniform_neg_one_one_inner {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    ∫ x in Ici u, (x - u) ∂(TauCeti.Probability.uniformMeasure (-1) 1) = (1 - u) ^ 2 / 4 := by
  have h11 : (-1 : ℝ) < 1 := by norm_num
  rw [← integral_indicator measurableSet_Ici,
    TauCeti.Probability.integral_uniformMeasure h11.le, smul_eq_mul]
  have hset : Ioc (-1 : ℝ) 1 ∩ Ici u = Icc u 1 := by
    ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
    exact ⟨fun ⟨⟨_, hx1⟩, hux⟩ ↦ ⟨hux, hx1⟩, fun ⟨hux, hx1⟩ ↦ ⟨⟨hu.1.trans_le hux, hx1⟩, hux⟩⟩
  have hint_eq : ∫ x in (-1 : ℝ)..1, (Ici u).indicator (fun x : ℝ ↦ x - u) x =
      ∫ x in u..1, (x - u) := by
    rw [intervalIntegral.integral_of_le h11.le, intervalIntegral.integral_of_le hu.2.le,
      setIntegral_indicator measurableSet_Ici, hset, setIntegral_congr_set Ioc_ae_eq_Icc]
  have hftc : ∫ x in u..1, (x - u) = (1 - u) ^ 2 / 2 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ (x - u) ^ 2 / 2) (f' := fun x : ℝ ↦ x - u)
      (fun x _ ↦ by
        have hd : HasDerivAt (fun t : ℝ ↦ (t - u) ^ 2) (2 * (x - u)) x := by
          simpa [pow_one] using (((hasDerivAt_id x).sub_const u).fun_pow 2)
        convert hd.div_const 2 using 1; ring)
      ((continuous_id.sub continuous_const).intervalIntegrable u 1)
    simpa using h
  rw [hint_eq, hftc]; norm_num; ring

/-- Section 2.1 Example 1 (lines 205–224): for $X \sim \mathrm{Uniform}(-1, 1)$,
$\Delta_1 = 1 / 12$, $\Delta_2 = 1 / 12$, and $\Delta = 0$. -/
theorem departureDelta_uniformMeasure_neg_one_one :
    departureDelta1 (TauCeti.Probability.uniformMeasure (-1) 1) = 1 / 12 ∧
      departureDelta2 (TauCeti.Probability.uniformMeasure (-1) 1) = 1 / 12 ∧
      departureDelta (TauCeti.Probability.uniformMeasure (-1) 1) = 0 := by
  have h11 : (-1 : ℝ) < 1 := by norm_num
  have hprob : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure h11
  have hna : NullSingletonClass (TauCeti.Probability.uniformMeasure (-1) 1) :=
    nullSingletonClass_uniformMeasure (-1) 1
  have hint_id : Integrable id (TauCeti.Probability.uniformMeasure (-1) 1) :=
    TauCeti.Probability.integrable_uniformMeasure continuous_id.integrableOn_Ioc
  have hdelta1 : departureDelta1 (TauCeti.Probability.uniformMeasure (-1) 1) = 1 / 12 := by
    rw [departureDelta1_def, genCumulResidualEntropy_def]
    simp_rw [departureDelta1_integrand_eq (TauCeti.Probability.uniformMeasure (-1) 1)]
    rw [TauCeti.Probability.integral_uniformMeasure h11.le, smul_eq_mul,
      intervalIntegral.integral_of_le h11.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hcongr : Set.EqOn
        (fun u : ℝ ↦ cdf (TauCeti.Probability.uniformMeasure (-1) 1) u *
          ∫ x in Ici u, (x - u) ∂(TauCeti.Probability.uniformMeasure (-1) 1))
        (fun u : ℝ ↦ ((u + 1) / 2) * ((1 - u) ^ 2 / 4)) (Ioo (-1) 1) := by
      intro u hu
      dsimp only
      rw [TauCeti.Probability.cdf_uniformMeasure h11 u,
        ite_eq_right_iff.mpr fun h ↦ by linarith [hu.1],
        ite_eq_right_iff.mpr fun h ↦ by linarith [hu.2],
        uniform_neg_one_one_inner hu]
      norm_num
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le h11.le]
    have hftc : ∫ u in (-1 : ℝ)..1, ((u + 1) / 2) * ((1 - u) ^ 2 / 4) = 1 / 6 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ ↦ (u - u ^ 2 / 2 - u ^ 3 / 3 + u ^ 4 / 4) / 8)
        (f' := fun u : ℝ ↦ ((u + 1) / 2) * ((1 - u) ^ 2 / 4))
        (fun u _ ↦ by
          have hd1 : HasDerivAt (fun x : ℝ ↦ x) 1 u := hasDerivAt_id u
          have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
          have hd3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * u ^ 2) u := by
            simpa using hasDerivAt_pow 3 u
          have hd4 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * u ^ 3) u := by
            simpa using hasDerivAt_pow 4 u
          refine ((((hd1.fun_sub (hd2.div_const 2)).fun_sub
            (hd3.div_const 3)).fun_add (hd4.div_const 4)).div_const 8).congr_deriv ?_
          ring)
        ((by fun_prop : Continuous fun u : ℝ ↦ ((u + 1) / 2) * ((1 - u) ^ 2 / 4)).intervalIntegrable
          (-1) 1)
      rw [h]; norm_num
    rw [hftc]; norm_num
  have hsym := departureDelta_eq_zero_of_isSymmetricMeasure
    (isSymmetricMeasure_iff.mpr ⟨0, isSymmetricAbout_uniformMeasure_neg_one_one⟩) hint_id
  exact ⟨hdelta1, hsym.1.symm.trans hdelta1, hsym.2⟩

/-! ### 2. Section 2.1 Example 2: Logistic$(0, 1)$ -/

private lemma hasDerivAt_sigmoid_zero_one (x : ℝ) :
    HasDerivAt Real.sigmoid (TauCeti.Probability.logisticPDFReal 0 1 x) x := by
  simpa using TauCeti.Probability.hasDerivAt_sigmoid_logisticPDFReal zero_lt_one 0 x

private lemma one_sub_sigmoid_eq (x : ℝ) :
    1 - Real.sigmoid x = Real.exp (-x) / (1 + Real.exp (-x)) := by
  rw [Real.sigmoid_def]
  have hpos : 0 < 1 + Real.exp (-x) := by positivity
  field_simp; ring

private lemma logistic_zero_one_inner (u : ℝ) :
    ∫ x in Ici u, (x - u) ∂(TauCeti.Probability.logisticMeasure 0 1) =
      -Real.log (Real.sigmoid u) := by
  rw [← integral_indicator measurableSet_Ici,
    TauCeti.Probability.logisticMeasure_eq_withDensity 0 1,
    funext (TauCeti.Probability.logisticPDF_eq_ofReal 0 1),
    TauCeti.Probability.integral_withDensity_ofReal
      (TauCeti.Probability.measurable_logisticPDFReal 0 1).aemeasurable
      (ae_of_all _ (TauCeti.Probability.logisticPDFReal_nonneg 0 1))]
  have hind : (fun x : ℝ ↦ TauCeti.Probability.logisticPDFReal 0 1 x •
      (Ici u).indicator (fun t : ℝ ↦ t - u) x) =
      (Ici u).indicator (fun x : ℝ ↦ TauCeti.Probability.logisticPDFReal 0 1 x * (x - u)) := by
    ext x
    by_cases hx : x ∈ Ici u
    · simp [hx]
    · simp [hx]
  rw [hind, integral_indicator measurableSet_Ici, setIntegral_congr_set Ioi_ae_eq_Ici.symm]
  let G : ℝ → ℝ := fun x ↦ -(x - u) * (1 - Real.sigmoid x) - Real.log (1 + Real.exp (-x))
  have hG_deriv : ∀ x ∈ Ici u,
      HasDerivAt G (TauCeti.Probability.logisticPDFReal 0 1 x * (x - u)) x := by
    intro x _
    have hpos : 0 < 1 + Real.exp (-x) := by positivity
    have hd1 : HasDerivAt (fun t : ℝ ↦ -(t - u) * (1 - Real.sigmoid t))
        (-(1 - Real.sigmoid x) + -(x - u) * -TauCeti.Probability.logisticPDFReal 0 1 x) x := by
      simpa using (((hasDerivAt_id x).sub_const u).fun_neg).fun_mul
        ((hasDerivAt_const x 1).fun_sub (hasDerivAt_sigmoid_zero_one x))
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (-Real.exp (-x)) x := by
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
        refine ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).fun_neg).congr_deriv ?_
        simp
      simpa using (hasDerivAt_const x 1).fun_add hexp
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp (-t)))
        ((-Real.exp (-x)) / (1 + Real.exp (-x))) x := by
      refine ((Real.hasDerivAt_log hpos.ne').comp x hlin).congr_deriv ?_; ring
    refine (hd1.fun_sub hd2).congr_deriv ?_
    rw [one_sub_sigmoid_eq x]; ring
  have hG_tendsto : Tendsto G atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ (x - u) * (1 - Real.sigmoid x)) atTop (𝓝 0) := by
      have heq : (fun x : ℝ ↦ (x - u) * (1 - Real.sigmoid x)) =
          fun x : ℝ ↦ (x ^ 1 * Real.exp (-x) - u * Real.exp (-x)) / (1 + Real.exp (-x)) := by
        ext x; rw [one_sub_sigmoid_eq x, pow_one]; ring
      rw [heq]
      have hnum : Tendsto (fun x : ℝ ↦ x ^ 1 * Real.exp (-x) - u * Real.exp (-x)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).sub
          (tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero)
      have hden : Tendsto (fun x : ℝ ↦ 1 + Real.exp (-x)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add Real.tendsto_exp_neg_atTop_nhds_zero
      have hdiv : Tendsto (fun x : ℝ ↦
          (x ^ 1 * Real.exp (-x) - u * Real.exp (-x)) / (1 + Real.exp (-x))) atTop (𝓝 (0 / 1)) :=
        hnum.div hden one_ne_zero
      rwa [zero_div] at hdiv
    have h2 : Tendsto (fun x : ℝ ↦ Real.log (1 + Real.exp (-x))) atTop (𝓝 0) := by
      have hden : Tendsto (fun x : ℝ ↦ 1 + Real.exp (-x)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add Real.tendsto_exp_neg_atTop_nhds_zero
      have hcomp : Tendsto (fun x : ℝ ↦ Real.log (1 + Real.exp (-x))) atTop (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp hden
      rwa [Real.log_one] at hcomp
    have hsub := h1.neg.sub h2
    rw [neg_zero, sub_zero] at hsub
    simpa only [G, neg_mul] using hsub
  have hG_int : IntegrableOn (fun x : ℝ ↦ TauCeti.Probability.logisticPDFReal 0 1 x * (x - u))
      (Ioi u) :=
    integrableOn_Ioi_deriv_of_nonneg' hG_deriv
      (fun x hx ↦ mul_nonneg (TauCeti.Probability.logisticPDFReal_nonneg 0 1 x)
        (sub_nonneg.mpr (le_of_lt (mem_Ioi.mp hx)))) hG_tendsto
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hG_deriv hG_int hG_tendsto]
  simp only [G, sub_self, neg_zero, zero_mul, zero_sub, neg_neg]
  rw [Real.sigmoid_def, Real.log_inv, neg_neg]

private lemma isSymmetricAbout_logisticMeasure_zero_one :
    IsSymmetricAbout (TauCeti.Probability.logisticMeasure 0 1) 0 := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hprob : IsProbabilityMeasure (TauCeti.Probability.logisticMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_logisticMeasure h1 0
  have hna : NullSingletonClass (TauCeti.Probability.logisticMeasure 0 1) :=
    ⟨fun x ↦ (Measure.continuousAt_cdf_iff _ x).mp
      (TauCeti.Probability.continuous_cdf_logisticMeasure h1 0).continuousAt⟩
  have hmeas : Measurable (fun x : ℝ ↦ 2 * (0 : ℝ) - x) := measurable_const.sub measurable_id
  have hprob_map : IsProbabilityMeasure
      ((TauCeti.Probability.logisticMeasure 0 1).map (fun x : ℝ ↦ 2 * (0 : ℝ) - x)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr hprob
  rw [isSymmetricAbout_iff, ← Measure.cdf_eq_iff]
  ext x
  have hpre : (fun z : ℝ ↦ 2 * (0 : ℝ) - z) ⁻¹' Iic x = Ici (-x) := by
    ext z; simp only [mem_preimage, mem_Iic, mem_Ici]; constructor <;> intro h <;> linarith
  have hcdf_map : cdf ((TauCeti.Probability.logisticMeasure 0 1).map
      (fun z : ℝ ↦ 2 * (0 : ℝ) - z)) x =
      survivalFun (TauCeti.Probability.logisticMeasure 0 1) (-x) := by
    rw [cdf_eq_real, measureReal_def, Measure.map_apply hmeas measurableSet_Iic, hpre,
      ← measureReal_def, ← measureReal_congr Ioi_ae_eq_Ici, survivalFun_eq_measureReal_Ioi]
  rw [hcdf_map, survivalFun_def, TauCeti.Probability.cdf_logisticMeasure_eq h1 0 x,
    TauCeti.Probability.cdf_logisticMeasure_eq h1 0 (-x)]
  simp only [sub_zero, div_one, Real.sigmoid_neg]; ring

private lemma logistic_outer_ftc :
    Integrable (fun u : ℝ ↦
      TauCeti.Probability.logisticPDFReal 0 1 u *
        (Real.sigmoid u * -Real.log (Real.sigmoid u))) ∧
    ∫ u : ℝ,
      TauCeti.Probability.logisticPDFReal 0 1 u * (Real.sigmoid u * -Real.log (Real.sigmoid u)) =
        1 / 4 := by
  let H : ℝ → ℝ := fun u ↦
    -(Real.sigmoid u) ^ 2 / 2 * Real.log (Real.sigmoid u) + (Real.sigmoid u) ^ 2 / 4
  let h : ℝ → ℝ := fun u ↦
    TauCeti.Probability.logisticPDFReal 0 1 u * (Real.sigmoid u * -Real.log (Real.sigmoid u))
  have hH_deriv : ∀ u : ℝ, HasDerivAt H (h u) u := by
    intro u
    have hspos : 0 < Real.sigmoid u := Real.sigmoid_pos u
    have hs' := hasDerivAt_sigmoid_zero_one u
    have hd_sq : HasDerivAt (fun t : ℝ ↦ (Real.sigmoid t) ^ 2)
        (2 * Real.sigmoid u * TauCeti.Probability.logisticPDFReal 0 1 u) u := by
      simpa [pow_one] using hs'.fun_pow 2
    have hlog := (Real.hasDerivAt_log hspos.ne').comp u hs'
    have hd1 := (hd_sq.fun_neg.div_const 2).fun_mul hlog
    have hd2 := hd_sq.div_const 4
    refine (hd1.fun_add hd2).congr_deriv ?_
    dsimp only [h, Function.comp_apply]; field_simp [hspos.ne']; ring
  have hh_nonneg : ∀ u : ℝ, 0 ≤ h u := fun u ↦
    mul_nonneg (TauCeti.Probability.logisticPDFReal_nonneg 0 1 u)
      (mul_nonneg (Real.sigmoid_pos u).le
        (neg_nonneg.mpr (Real.log_nonpos (Real.sigmoid_pos u).le (Real.sigmoid_le_one u))))
  have hH_top : Tendsto H atTop (𝓝 (1 / 4)) := by
    have hlog : Tendsto (fun u : ℝ ↦ Real.log (Real.sigmoid u)) atTop (𝓝 0) := by
      have hcomp : Tendsto (Real.log ∘ Real.sigmoid) atTop (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp Real.tendsto_sigmoid_atTop
      simpa only [Real.log_one, Function.comp_def] using hcomp
    have hsq : Tendsto (fun u : ℝ ↦ (Real.sigmoid u) ^ 2) atTop (𝓝 1) := by
      simpa using Real.tendsto_sigmoid_atTop.pow 2
    simpa [H] using ((hsq.neg.div_const 2).mul hlog).add (hsq.div_const 4)
  have hH_bot : Tendsto H atBot (𝓝 0) := by
    have hmul : Continuous (fun t : ℝ ↦ -t / 2 * (t * Real.log t) + t ^ 2 / 4) :=
      ((continuous_id.neg.div_const 2).mul Real.continuous_mul_log).add
        ((continuous_id.pow 2).div_const 4)
    have hcomp : Tendsto (fun u : ℝ ↦
        -(Real.sigmoid u) / 2 * (Real.sigmoid u * Real.log (Real.sigmoid u)) +
          (Real.sigmoid u) ^ 2 / 4) atBot (𝓝 0) := by
      have h0 : -0 / 2 * (0 * Real.log 0) + (0 : ℝ) ^ 2 / 4 = 0 := by simp
      rw [← h0]
      exact hmul.continuousAt.tendsto.comp Real.tendsto_sigmoid_atBot
    refine hcomp.congr fun u ↦ ?_
    dsimp only [H]; ring
  have hh_int_ioi : IntegrableOn h (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun u _ ↦ hH_deriv u) (fun u _ ↦ hh_nonneg u) hH_top
  have hh_int_iic : IntegrableOn h (Iic 0) := by
    have hneg_deriv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ ↦ -H (-t)) (h (-u)) u := by
      intro u _
      have hd : HasDerivAt (fun t : ℝ ↦ -H (-t)) (-(h (-u) * -1)) u :=
        ((hH_deriv (-u)).comp u (hasDerivAt_id u).fun_neg).fun_neg
      simpa using hd
    have hneg_tendsto : Tendsto (fun t : ℝ ↦ -H (-t)) atTop (𝓝 0) := by
      simpa using (hH_bot.comp tendsto_neg_atTop_atBot).neg
    have hint_pos : IntegrableOn (h ∘ fun x : ℝ ↦ -x) (Ioi 0) :=
      integrableOn_Ioi_deriv_of_nonneg' hneg_deriv (fun u _ ↦ hh_nonneg (-u)) hneg_tendsto
    have hmp : MeasurePreserving (fun x : ℝ ↦ -x) volume volume :=
      Measure.measurePreserving_neg (volume : Measure ℝ)
    have hint_iio : IntegrableOn h (Iio 0) := by
      have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iio (0 : ℝ) = Ioi 0 := by ext x; simp
      rw [← hpre] at hint_pos
      exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mp
        hint_pos
    rwa [← integrableOn_congr_set_ae Iio_ae_eq_Iic]
  have hh_int : Integrable h := by
    rw [← integrableOn_univ, ← Iic_union_Ioi]
    exact hh_int_iic.union hh_int_ioi
  refine ⟨hh_int, ?_⟩
  rw [integral_of_hasDerivAt_of_tendsto hH_deriv hh_int hH_bot hH_top]; norm_num

/-- Section 2.1 Example 2 (lines 227–247): for $X \sim \mathrm{Logistic}(0, 1)$,
$\Delta_1 = 1 / 4$, $\Delta_2 = 1 / 4$, and $\Delta = 0$ (correcting the paper's typographical
$3 / 4$ obtained from integrating $(1 - t)(-\log t)$ in place of $t(-\log t)$). -/
theorem departureDelta_logisticMeasure_zero_one :
    departureDelta1 (TauCeti.Probability.logisticMeasure 0 1) = 1 / 4 ∧
      departureDelta2 (TauCeti.Probability.logisticMeasure 0 1) = 1 / 4 ∧
      departureDelta (TauCeti.Probability.logisticMeasure 0 1) = 0 := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hprob : IsProbabilityMeasure (TauCeti.Probability.logisticMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_logisticMeasure h1 0
  have hna : NullSingletonClass (TauCeti.Probability.logisticMeasure 0 1) :=
    ⟨fun x ↦ (Measure.continuousAt_cdf_iff _ x).mp
      (TauCeti.Probability.continuous_cdf_logisticMeasure h1 0).continuousAt⟩
  obtain ⟨hh_int, hh_val⟩ := logistic_outer_ftc
  have hdelta1 : departureDelta1 (TauCeti.Probability.logisticMeasure 0 1) = 1 / 4 := by
    rw [departureDelta1_def, genCumulResidualEntropy_def]
    simp_rw [departureDelta1_integrand_eq (TauCeti.Probability.logisticMeasure 0 1),
      TauCeti.Probability.cdf_logisticMeasure_eq h1 0, sub_zero, div_one, logistic_zero_one_inner]
    rw [TauCeti.Probability.logisticMeasure_eq_withDensity 0 1,
      funext (TauCeti.Probability.logisticPDF_eq_ofReal 0 1),
      TauCeti.Probability.integral_withDensity_ofReal
        (TauCeti.Probability.measurable_logisticPDFReal 0 1).aemeasurable
        (ae_of_all _ (TauCeti.Probability.logisticPDFReal_nonneg 0 1))]
    simpa [smul_eq_mul] using hh_val
  have hw : ∀ u : ℝ,
      (survivalFun (TauCeti.Probability.logisticMeasure 0 1) (2 * 0 - u) *
        cdf (TauCeti.Probability.logisticMeasure 0 1) (2 * 0 - u)) =
      survivalFun (TauCeti.Probability.logisticMeasure 0 1) u *
        cdf (TauCeti.Probability.logisticMeasure 0 1) u := by
    intro u
    rw [← cdf_eq_survivalFun_reflect isSymmetricAbout_logisticMeasure_zero_one u,
      ← survivalFun_eq_cdf_reflect isSymmetricAbout_logisticMeasure_zero_one u, mul_comm]
  have hint1 : Integrable (fun u ↦
      (survivalFun (TauCeti.Probability.logisticMeasure 0 1) u *
        cdf (TauCeti.Probability.logisticMeasure 0 1) u) *
        condUpperDiff (TauCeti.Probability.logisticMeasure 0 1) id u)
      (TauCeti.Probability.logisticMeasure 0 1) := by
    have heq : (fun u ↦
        (survivalFun (TauCeti.Probability.logisticMeasure 0 1) u *
          cdf (TauCeti.Probability.logisticMeasure 0 1) u) *
          condUpperDiff (TauCeti.Probability.logisticMeasure 0 1) id u) =
        fun u ↦ Real.sigmoid u * -Real.log (Real.sigmoid u) := by
      ext u
      rw [departureDelta1_integrand_eq (TauCeti.Probability.logisticMeasure 0 1) u,
        TauCeti.Probability.cdf_logisticMeasure_eq h1 0 u, sub_zero, div_one,
        logistic_zero_one_inner u]
    rw [heq, TauCeti.Probability.logisticMeasure_eq_withDensity 0 1,
      funext (TauCeti.Probability.logisticPDF_eq_ofReal 0 1),
      TauCeti.Probability.integrable_withDensity_ofReal_iff
        (TauCeti.Probability.measurable_logisticPDFReal 0 1).aemeasurable
        (ae_of_all _ (TauCeti.Probability.logisticPDFReal_nonneg 0 1))]
    simpa [smul_eq_mul] using hh_int
  have h12 : departureDelta1 (TauCeti.Probability.logisticMeasure 0 1) =
      departureDelta2 (TauCeti.Probability.logisticMeasure 0 1) := by
    rw [departureDelta1_def, departureDelta2_def]
    exact genCumulResidualEntropy_eq_genCumulEntropy_of_isSymmetricAbout
      isSymmetricAbout_logisticMeasure_zero_one hw (a := 1) (b := 0) (by ext x; simp) hint1
  exact ⟨hdelta1, h12.symm.trans hdelta1, by rw [departureDelta_def, h12, sub_self]⟩

/-! ### 3. Section 2.1 Example 3: Exponential$(1)$ -/

private lemma exp_one_inner_upper {u : ℝ} (hu : 0 ≤ u) :
    ∫ x in Ici u, (x - u) ∂(ProbabilityTheory.expMeasure 1) = Real.exp (-u) := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  rw [← integral_indicator measurableSet_Ici,
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi h1]
  simp_rw [one_mul, smul_eq_mul]
  have hcongr : EqOn
      (fun x : ℝ ↦ Real.exp (-x) * (Ici u).indicator (fun t : ℝ ↦ t - u) x)
      ((Ioi u).indicator fun x : ℝ ↦ (x - u) * Real.exp (-x)) (Ioi 0) := by
    intro x _; dsimp only
    by_cases hxu : u < x
    · rw [indicator_of_mem (mem_Ici.mpr hxu.le), indicator_of_mem (mem_Ioi.mpr hxu)]; ring
    · rw [indicator_of_notMem (mem_Ioi.not.mpr hxu)]
      rcases eq_or_lt_of_le (not_lt.mp hxu) with rfl | hlt
      · simp
      · rw [indicator_of_notMem (mem_Ici.not.mpr (not_le.mpr hlt)), mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hu]
  let F : ℝ → ℝ := fun x ↦ -(x - u + 1) * Real.exp (-x)
  have hF_deriv : ∀ x ∈ Ici u, HasDerivAt F ((x - u) * Real.exp (-x)) x := by
    intro x _
    have hd1 : HasDerivAt (fun t : ℝ ↦ -(t - u + 1)) (-1) x := by
      simpa using (((hasDerivAt_id x).sub_const u).add_const 1).fun_neg
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      refine ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).fun_neg).congr_deriv ?_; simp
    refine (hd1.fun_mul hd2).congr_deriv ?_; ring
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    have heq : F = fun x : ℝ ↦ -(x ^ 1 * Real.exp (-x)) + (u - 1) * Real.exp (-x) := by
      ext x; dsimp only [F]; rw [pow_one]; ring
    rw [heq]
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).neg.add
      (tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero)
  have hF_int : IntegrableOn (fun x : ℝ ↦ (x - u) * Real.exp (-x)) (Ioi u) :=
    integrableOn_Ioi_deriv_of_nonneg' hF_deriv
      (fun x hx ↦ mul_nonneg (sub_nonneg.mpr (le_of_lt (mem_Ioi.mp hx))) (Real.exp_nonneg _))
      hF_tendsto
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hF_int hF_tendsto]; simp [F]

private lemma exp_one_inner_lower {u : ℝ} (hu : 0 < u) :
    ∫ x in Iic u, (u - x) ∂(ProbabilityTheory.expMeasure 1) = u - 1 + Real.exp (-u) := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  rw [← integral_indicator measurableSet_Iic,
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi h1]
  simp_rw [one_mul, smul_eq_mul]
  have hcongr : EqOn
      (fun x : ℝ ↦ Real.exp (-x) * (Iic u).indicator (fun t : ℝ ↦ u - t) x)
      ((Ioc 0 u).indicator fun x : ℝ ↦ (u - x) * Real.exp (-x)) (Ioi 0) := by
    intro x hx; dsimp only
    by_cases hxu : x ≤ u
    · rw [indicator_of_mem (mem_Iic.mpr hxu),
        indicator_of_mem (mem_Ioc.mpr ⟨mem_Ioi.mp hx, hxu⟩)]; ring
    · rw [indicator_of_notMem (mem_Iic.mpr.mt hxu),
        indicator_of_notMem (fun h : x ∈ Ioc 0 u ↦ hxu h.2), mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le hu.le]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ ↦ (x - u + 1) * Real.exp (-x))
    (f' := fun x : ℝ ↦ (u - x) * Real.exp (-x))
    (fun x _ ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ t - u + 1) 1 x := by
        simpa using ((hasDerivAt_id x).sub_const u).add_const 1
      have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
        refine ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).fun_neg).congr_deriv ?_; simp
      refine (hd1.fun_mul hd2).congr_deriv ?_; ring)
    (((continuous_const.sub continuous_id).mul
      (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 u)
  rw [hftc]; simp; ring

private lemma integral_Ioi_exp_neg_mul (c : ℝ) (hc : 0 < c) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-c * u)) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), Real.exp (-c * u) = 1 / c := by
  let F : ℝ → ℝ := fun u ↦ -(1 / c) * Real.exp (-c * u)
  have hF_deriv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F (Real.exp (-c * u)) u := by
    intro u _
    have hd : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) u := by
      simpa using (hasDerivAt_id u).const_mul (-c)
    refine (((Real.hasDerivAt_exp (-c * u)).comp u hd).const_mul (-(1 / c))).congr_deriv ?_
    field_simp [hc.ne']
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-c * u)) atTop (𝓝 0) := by
      have heq : (fun u : ℝ ↦ Real.exp (-c * u)) = fun u ↦ Real.exp (-(c * u)) := by
        ext u; ring_nf
      rw [heq]; exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
    simpa [F] using hexp.const_mul (-(1 / c))
  have hF_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-c * u)) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hF_deriv (fun _ _ ↦ Real.exp_nonneg _) hF_tendsto
  refine ⟨hF_int, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hF_int hF_tendsto]; simp [F]

private lemma integral_Ioi_id_mul_exp_neg_two :
    IntegrableOn (fun u : ℝ ↦ u * Real.exp (-2 * u)) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), u * Real.exp (-2 * u) = 1 / 4 := by
  let F : ℝ → ℝ := fun u ↦ -(u / 2 + 1 / 4) * Real.exp (-2 * u)
  have hF_deriv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F (u * Real.exp (-2 * u)) u := by
    intro u _
    have hd1 : HasDerivAt (fun t : ℝ ↦ -(t / 2 + 1 / 4)) (-(1 / 2)) u := by
      simpa using (((hasDerivAt_id u).div_const 2).add_const (1 / 4)).fun_neg
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t)) (-2 * Real.exp (-2 * u)) u := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) u := by
        simpa using (hasDerivAt_id u).const_mul (-2)
      refine ((Real.hasDerivAt_exp (-2 * u)).comp u hlin).congr_deriv ?_; ring
    refine (hd1.fun_mul hd2).congr_deriv ?_; ring
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    have hmul : Tendsto (fun u : ℝ ↦ 2 * u) atTop atTop := tendsto_id.const_mul_atTop zero_lt_two
    have hbase : Tendsto (fun s : ℝ ↦ s * Real.exp (-s)) atTop (𝓝 0) := by
      simpa [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h1 : Tendsto (fun u : ℝ ↦ u * Real.exp (-2 * u)) atTop (𝓝 0) := by
      have heq : (fun u : ℝ ↦ u * Real.exp (-2 * u)) =
          fun u ↦ (1 / 2) * (2 * u * Real.exp (-(2 * u))) := by ext u; ring_nf
      rw [heq]
      have ht := (hbase.comp hmul).const_mul (1 / 2)
      rw [mul_zero] at ht; exact ht
    have h2 : Tendsto (fun u : ℝ ↦ Real.exp (-2 * u)) atTop (𝓝 0) := by
      have heq : (fun u : ℝ ↦ Real.exp (-2 * u)) = fun u ↦ Real.exp (-(2 * u)) := by
        ext u; ring_nf
      rw [heq]; exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
    have heqF : F = fun u ↦ -(1 / 2) * (u * Real.exp (-2 * u)) - (1 / 4) * Real.exp (-2 * u) := by
      ext u; dsimp only [F]; ring
    rw [heqF]
    have hsub := (h1.const_mul (-(1 / 2))).sub (h2.const_mul (1 / 4))
    convert hsub using 1; norm_num
  have hF_int : IntegrableOn (fun u : ℝ ↦ u * Real.exp (-2 * u)) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hF_deriv
      (fun u hu ↦ mul_nonneg (le_of_lt (mem_Ioi.mp hu)) (Real.exp_nonneg _)) hF_tendsto
  refine ⟨hF_int, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hF_int hF_tendsto]; simp [F]

/-- Section 2.1 Example 3 (lines 250–272): for $X \sim \mathrm{Exponential}(1)$,
$\Delta_1 = 1 / 6$, $\Delta_2 = 1 / 12$, and $\Delta = 1 / 12$ (documenting the exact values
whose difference $\Delta = 1 / 12$ agrees with the paper after correcting intermediate integrand
typos in lines 261 and 268). -/
theorem departureDelta_expMeasure_one :
    departureDelta1 (ProbabilityTheory.expMeasure 1) = 1 / 6 ∧
      departureDelta2 (ProbabilityTheory.expMeasure 1) = 1 / 12 ∧
      departureDelta (ProbabilityTheory.expMeasure 1) = 1 / 12 := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hprob : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure h1
  obtain ⟨hint2, hval2⟩ := integral_Ioi_exp_neg_mul 2 zero_lt_two
  obtain ⟨hint3, hval3⟩ := integral_Ioi_exp_neg_mul 3 (by norm_num)
  obtain ⟨hint_id2, hval_id2⟩ := integral_Ioi_id_mul_exp_neg_two
  have hdelta1 : departureDelta1 (ProbabilityTheory.expMeasure 1) = 1 / 6 := by
    rw [departureDelta1_def, genCumulResidualEntropy_def]
    simp_rw [departureDelta1_integrand_eq (ProbabilityTheory.expMeasure 1)]
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi h1]
    simp_rw [one_mul, smul_eq_mul]
    have hcongr : EqOn
        (fun u : ℝ ↦ Real.exp (-u) *
          (cdf (ProbabilityTheory.expMeasure 1) u *
            ∫ x in Ici u, (x - u) ∂(ProbabilityTheory.expMeasure 1)))
        (fun u : ℝ ↦ Real.exp (-2 * u) - Real.exp (-3 * u)) (Ioi 0) := by
      intro u hu
      dsimp only
      have hu0 : 0 ≤ u := le_of_lt (mem_Ioi.mp hu)
      rw [ProbabilityTheory.cdf_expMeasure_eq h1 u, ite_eq_left_iff.mpr (fun h ↦ absurd hu0 h),
        one_mul, exp_one_inner_upper hu0]
      have he2 : Real.exp (-2 * u) = Real.exp (-u) * Real.exp (-u) := by
        rw [← Real.exp_add]; ring_nf
      have he3 : Real.exp (-3 * u) = Real.exp (-u) * (Real.exp (-u) * Real.exp (-u)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      rw [he2, he3]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub hint2 hint3, hval2, hval3]
    norm_num
  have hdelta2 : departureDelta2 (ProbabilityTheory.expMeasure 1) = 1 / 12 := by
    rw [departureDelta2_def, genCumulEntropy_def]
    simp_rw [departureDelta2_integrand_eq (ProbabilityTheory.expMeasure 1)]
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi h1]
    simp_rw [one_mul, smul_eq_mul]
    have hcongr : EqOn
        (fun u : ℝ ↦ Real.exp (-u) *
          (survivalFun (ProbabilityTheory.expMeasure 1) u *
            ∫ x in Iic u, (u - x) ∂(ProbabilityTheory.expMeasure 1)))
        (fun u : ℝ ↦ u * Real.exp (-2 * u) - Real.exp (-2 * u) + Real.exp (-3 * u)) (Ioi 0) := by
      intro u hu
      dsimp only
      have hupos : 0 < u := mem_Ioi.mp hu
      rw [survivalFun_def, ProbabilityTheory.cdf_expMeasure_eq h1 u,
        ite_eq_left_iff.mpr (fun h ↦ absurd hupos.le h), one_mul,
        sub_sub_cancel, exp_one_inner_lower hupos]
      have he2 : Real.exp (-2 * u) = Real.exp (-u) * Real.exp (-u) := by
        rw [← Real.exp_add]; ring_nf
      have he3 : Real.exp (-3 * u) = Real.exp (-u) * (Real.exp (-u) * Real.exp (-u)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      rw [he2, he3]; ring
    have hint_sub : IntegrableOn (fun u : ℝ ↦ u * Real.exp (-2 * u) - Real.exp (-2 * u))
        (Ioi 0) := hint_id2.sub hint2
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_add hint_sub hint3, integral_sub hint_id2 hint2,
      hval_id2, hval2, hval3]
    norm_num
  exact ⟨hdelta1, hdelta2, by rw [departureDelta_def, hdelta1, hdelta2]; norm_num⟩

/-! ### 4. Non-Vacuity Witness for `isSymmetricMeasure_of_genCumulResidualEntropy_eq` -/

section
open TauCeti.Probability

private lemma studentTPDFReal_two (x : ℝ) :
    studentTPDFReal 2 x = 1 / ((2 + x ^ 2) * √(2 + x ^ 2)) := by
  have hrpow : ∀ a : ℝ, 0 < a → a ^ (-(3 / 2 : ℝ)) = 1 / (a * √a) := fun a ha ↦ by
    rw [Real.rpow_neg ha.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha,
      Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
  rw [studentTPDFReal_of_pos zero_lt_two,
    show (2 + 1 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one,
    Real.sqrt_mul zero_lt_two.le, show 1 + x ^ 2 / 2 = (2 + x ^ 2) / 2 by ring,
    show -(1 / 2 + 1 : ℝ) = -(3 / 2 : ℝ) by norm_num,
    Real.div_rpow (by positivity) zero_lt_two.le, hrpow (2 + x ^ 2) (by positivity),
    hrpow 2 zero_lt_two]
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

private lemma hasDerivAt_sqrt_two_add_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ √(2 + t ^ 2)) (x / √(2 + x ^ 2)) x := by
  refine ((Real.hasDerivAt_sqrt (by positivity)).comp x
    (by simpa using (hasDerivAt_pow 2 x).const_add 2)).congr_deriv ?_
  field_simp

private lemma tendsto_div_sqrt_two_add_sq_atTop :
    Tendsto (fun x : ℝ ↦ x / √(2 + x ^ 2)) atTop (𝓝 1) := by
  have hev : ∀ᶠ x in atTop, x / √(2 + x ^ 2) = (√(2 / x ^ 2 + 1))⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [show 2 + x ^ 2 = x ^ 2 * (2 / x ^ 2 + 1) by field_simp,
      Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]; field_simp
  have hzero : Tendsto (fun x : ℝ ↦ 2 / x ^ 2 + 1) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      (tendsto_pow_atTop two_ne_zero)).add (tendsto_const_nhds (x := (1 : ℝ)))
  have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hzero).inv₀ (by norm_num : √1 ≠ 0)
  rw [Real.sqrt_one, inv_one] at hsqrt; exact hsqrt.congr' (hev.mono fun _ hx ↦ hx.symm)

private lemma tendsto_inv_sqrt_two_add_sq_atTop :
    Tendsto (fun x : ℝ ↦ 1 / √(2 + x ^ 2)) atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ one_div_le_one_div_of_le hx
      ((Real.sqrt_sq hx.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith))))
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)

private lemma hasDerivAt_studentT_two_antideriv (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t / (2 * √(2 + t ^ 2)) - 1 / 2) (studentTPDFReal 2 x) x := by
  have hd := ((hasDerivAt_id x).div ((hasDerivAt_sqrt_two_add_sq x).const_mul 2)
    (by positivity)).sub_const (1 / 2)
  rw [studentTPDFReal_two]; refine hd.congr_deriv ?_
  have hsq : √(2 + x ^ 2) ^ 2 = 2 + x ^ 2 := Real.sq_sqrt (by positivity)
  simp only [id_eq]; field_simp; rw [hsq]; ring

private lemma survivalFun_studentT_two (u : ℝ) :
    survivalFun (studentTMeasure 2) u = (√(2 + u ^ 2) - u) / (2 * √(2 + u ^ 2)) := by
  have hprob := isProbabilityMeasure_studentTMeasure zero_lt_two
  rw [survivalFun_eq_measureReal_Ioi, measureReal_studentTMeasure]
  have hFt : Tendsto (fun x : ℝ ↦ x / (2 * √(2 + x ^ 2)) - 1 / 2) atTop (𝓝 0) := by
    have ht := (tendsto_div_sqrt_two_add_sq_atTop.div_const 2).sub_const (1 / 2)
    rw [show (1 : ℝ) / 2 - 1 / 2 = 0 by norm_num] at ht; exact ht.congr fun x ↦ by ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hasDerivAt_studentT_two_antideriv x)
    (integrable_studentTPDFReal 2).integrableOn hFt]
  field_simp; ring

private lemma studentT_two_inner (u : ℝ) :
    ∫ x in Ici u, (x - u) ∂(studentTMeasure 2) = (√(2 + u ^ 2) - u) / 2 := by
  rw [← integral_indicator measurableSet_Ici, integral_studentTMeasure_eq 2]
  have hind : (fun x : ℝ ↦ studentTPDFReal 2 x • (Ici u).indicator (fun t : ℝ ↦ t - u) x) =
      (Ioi u).indicator (fun x ↦ (x - u) * studentTPDFReal 2 x) := by
    ext x; rw [smul_eq_mul]; rcases lt_trichotomy u x with h | rfl | h
    · rw [indicator_of_mem h.le, indicator_of_mem h, mul_comm]
    · simp
    · rw [indicator_of_notMem (not_le.mpr h), indicator_of_notMem (not_lt.mpr h.le), mul_zero]
  rw [hind, integral_indicator measurableSet_Ioi]
  let G : ℝ → ℝ := fun x ↦ -1 / √(2 + x ^ 2) + u * (1 / 2 - x / (2 * √(2 + x ^ 2)))
  have hGd : ∀ x ∈ Ici u, HasDerivAt G ((x - u) * studentTPDFReal 2 x) x := by
    intro x _; have hsq : √(2 + x ^ 2) ^ 2 = 2 + x ^ 2 := Real.sq_sqrt (by positivity)
    have hd1 : HasDerivAt (fun t ↦ -1 / √(2 + t ^ 2)) (x / ((2 + x ^ 2) * √(2 + x ^ 2))) x := by
      refine ((hasDerivAt_const x (-1 : ℝ)).div (hasDerivAt_sqrt_two_add_sq x)
        (by positivity)).congr_deriv ?_; field_simp; rw [hsq]; ring
    have hd2 : HasDerivAt (fun t ↦ u * (1 / 2 - t / (2 * √(2 + t ^ 2))))
        (u * -studentTPDFReal 2 x) x :=
      ((hasDerivAt_studentT_two_antideriv x).neg.const_mul u).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by dsimp only; simp only [Pi.neg_apply]; ring)
    refine (hd1.add hd2).congr_deriv ?_; rw [studentTPDFReal_two]; field_simp; ring
  have hGt : Tendsto G atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ -1 / √(2 + x ^ 2)) atTop (𝓝 0) := by
      simpa [neg_div] using tendsto_inv_sqrt_two_add_sq_atTop.neg
    have h2 : Tendsto (fun x : ℝ ↦ u * (1 / 2 - x / (2 * √(2 + x ^ 2)))) atTop (𝓝 0) := by
      have ht := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
        (tendsto_div_sqrt_two_add_sq_atTop.div_const 2)).const_mul u
      rw [show u * (1 / 2 - 1 / 2) = 0 by ring] at ht; exact ht.congr fun x ↦ by ring
    simpa [G] using h1.add h2
  have hGi := integrableOn_Ioi_deriv_of_nonneg' hGd (fun x hx ↦ mul_nonneg
    (sub_nonneg.mpr (le_of_lt (mem_Ioi.mp hx))) (studentTPDFReal_nonneg 2 x)) hGt
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hGd hGi hGt]
  have hsq : √(2 + u ^ 2) ^ 2 = 2 + u ^ 2 := Real.sq_sqrt (by positivity)
  dsimp only [G]; field_simp
  rw [show 0 * 2 * √(2 + u ^ 2) - (-2 + u * (√(2 + u ^ 2) - u)) = 2 + u ^ 2 - u * √(2 + u ^ 2)
    by ring, show √(2 + u ^ 2) * (√(2 + u ^ 2) - u) = √(2 + u ^ 2) ^ 2 - u * √(2 + u ^ 2)
    by ring, hsq]

private lemma condUpperDiff_studentT_two (u : ℝ) :
    condUpperDiff (studentTMeasure 2) id u = √(2 + u ^ 2) := by
  rw [condUpperDiff_def, survivalFun_studentT_two u]; simp only [id_eq]; rw [studentT_two_inner u]
  have hsub : √(2 + u ^ 2) - u ≠ 0 := sub_ne_zero.mpr ((le_abs_self u).trans_lt
    ((Real.sqrt_sq_eq_abs u).symm ▸ Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith))).ne'
  field_simp

private lemma integrable_sqrt_two_add_sq_studentT_two :
    Integrable (fun u : ℝ ↦ √(2 + u ^ 2)) (studentTMeasure 2) := by
  rw [integrable_studentTMeasure_iff]
  have heq : (fun u : ℝ ↦ studentTPDFReal 2 u • √(2 + u ^ 2)) = fun u : ℝ ↦ (2 + u ^ 2)⁻¹ := by
    ext u; rw [smul_eq_mul, studentTPDFReal_two]; field_simp
  rw [heq]; refine integrable_inv_one_add_sq.mono' (by fun_prop) (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]; exact inv_anti₀ (by positivity) (by linarith)

private lemma mem_support_studentT_two_zero : (0 : ℝ) ∈ (studentTMeasure 2).support :=
  (Measure.mem_support_iff_forall 0).mpr fun U hU ↦ by
    obtain ⟨s, hsU, hs, h0s⟩ := mem_nhds_iff.mp hU
    refine lt_of_lt_of_le ?_ (measure_mono hsU); by_contra! hle
    have h0 : (studentTMeasure 2).real s = 0 := by
      rw [measureReal_def, le_antisymm hle bot_le, ENNReal.toReal_zero]
    rw [measureReal_studentTMeasure] at h0
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (studentTPDFReal_nonneg 2))
      (integrable_studentTPDFReal 2).integrableOn).mp h0
    have hsub : s ⊆ {z : ℝ | ¬(z ∈ s → studentTPDFReal 2 z = 0)} :=
      fun z hz hzs ↦ (studentTPDFReal_pos zero_lt_two z).ne' (hzs hz)
    exact (hs.measure_pos volume ⟨0, h0s⟩).ne'
      (measure_mono_null hsub (ae_iff.mp ((ae_restrict_iff' hs.measurableSet).mp hae)))

/-- Non-vacuity witness for `isSymmetricMeasure_of_genCumulResidualEntropy_eq`: the
Student-$t(2)$ law with unit weight $w \equiv 1$ and median $u_0 = 0$ satisfies all hypotheses
and conclusion of the restricted conditional converse of Theorem 1. -/
theorem exists_isSymmetricMeasure_of_genCumulResidualEntropy_eq_witness :
    ∃ (μ : Measure ℝ) (w : ℝ → ℝ) (u₀ : ℝ),
      IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧ Integrable id μ ∧
      (∀ u : ℝ, 0 < w u) ∧
      Integrable (fun u ↦ w u * condUpperDiff μ id u) μ ∧
      Integrable (fun u ↦ w u * condLowerDiff μ id u) μ ∧
      genCumulResidualEntropy μ w id = genCumulEntropy μ w id ∧
      (∀ u : ℝ, condLowerDiff μ id u ≤ condUpperDiff μ id u) ∧
      u₀ ∈ μ.support ∧ cdf μ u₀ = 1 / 2 ∧
      ((∀ y ∈ Set.Ici (0 : ℝ), 0 ≤ survivalFun μ (u₀ + y) - cdf μ (u₀ - y)) ∨
        (∀ y ∈ Set.Ici (0 : ℝ), survivalFun μ (u₀ + y) - cdf μ (u₀ - y) ≤ 0)) ∧
      IsSymmetricMeasure μ := by
  have hprob : IsProbabilityMeasure (studentTMeasure 2) :=
    isProbabilityMeasure_studentTMeasure zero_lt_two
  have hna : NullSingletonClass (studentTMeasure 2) :=
    ⟨fun _ ↦ studentTMeasure_absolutelyContinuous 2 Real.volume_singleton⟩
  have hsym0 : IsSymmetricAbout (studentTMeasure 2) 0 := by
    rw [isSymmetricAbout_iff]; simp only [mul_zero, zero_sub]; exact studentTMeasure_map_neg 2
  have hcl : ∀ u : ℝ, condLowerDiff (studentTMeasure 2) id u = √(2 + u ^ 2) := fun u ↦ by
    have h := condUpperDiff_eq_condLowerDiff_reflect (u := -u) hsym0 (a := 1) (b := 0)
      (φ := id) (by ext x; simp)
    rw [show 2 * (0 : ℝ) - (-u) = u by ring] at h
    rw [← h, condUpperDiff_studentT_two (-u), neg_sq]
  have hint_id : Integrable id (studentTMeasure 2) :=
    integrable_sqrt_two_add_sq_studentT_two.mono' aestronglyMeasurable_id
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, id_eq, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith))
  have hint_u : Integrable (fun u ↦ (1 : ℝ) * condUpperDiff (studentTMeasure 2) id u)
      (studentTMeasure 2) := by
    simp only [one_mul, condUpperDiff_studentT_two]; exact integrable_sqrt_two_add_sq_studentT_two
  have hint_l : Integrable (fun u ↦ (1 : ℝ) * condLowerDiff (studentTMeasure 2) id u)
      (studentTMeasure 2) := by
    simp only [one_mul, hcl]; exact integrable_sqrt_two_add_sq_studentT_two
  exact ⟨studentTMeasure 2, fun _ ↦ 1, 0, hprob, hna, hint_id, fun _ ↦ zero_lt_one, hint_u,
    hint_l, genCumulResidualEntropy_eq_genCumulEntropy_of_isSymmetricAbout hsym0 (fun _ ↦ rfl)
      (a := 1) (b := 0) (by ext x; simp) hint_u,
    fun u ↦ by rw [hcl u, condUpperDiff_studentT_two u], mem_support_studentT_two_zero,
    cdf_center_eq_half hsym0, Or.inl fun y _ ↦ by rw [survivalFun_add_eq_cdf_sub hsym0 y, sub_self],
    isSymmetricMeasure_iff.mpr ⟨0, hsym0⟩⟩

end

end Papers.arxiv_2505_08565
