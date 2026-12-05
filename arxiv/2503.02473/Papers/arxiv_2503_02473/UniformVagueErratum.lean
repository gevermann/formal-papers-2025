module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youri Davydov, Vladimir Rotar, "Point
   Process Approach to the Winner Problem", arXiv:2503.02473, https://arxiv.org/abs/2503.02473.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.02473/README.md.
-/

public import Papers.arxiv_2503_02473.Basic
public import Papers.arxiv_2503_02473.ErrataCounterexamples
public import Papers.arxiv_2503_02473.HazardCondition
public import Papers.arxiv_2503_02473.WinnerTheorem

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Density

/-!
# Counterexample: $\mathbf{H_1} \wedge \mathbf{H_3}$ Does Not Imply `\eqref{h2.2}`

In the proof of Theorem 5 (`main.tex:484-496`), the authors claim
that the uniform tail expansion `\eqref{h3.1}`–`\eqref{h3.2}` yields uniform vague convergence
`\eqref{h2.2}` (`uniformVagueError c P γ t ht → 0`), where the supremum is taken over all
$f \in C_c(\mathbb{R}_+, \mathbb{R})$ supported in $[t, \infty]$ (bounded by $1$) with no
equicontinuity or Lipschitz modulus restriction.

This module constructs an explicit counterexample
(`exists_conditionH1_conditionH3_not_tendsto_uniformVagueError`): an i.i.d. sequence $(X_j)$ with
strictly increasing continuous distribution $F_0$ satisfying $\mathbf{H_1}$ (unit weights,
Lebesgue limit on $[0, 1]$) and $\mathbf{H_3}$ with $r(x) = x^{-1}$ ($\alpha = 1$), yet failing
$\Delta_n(1) \to 0$ (`uniformVagueError`) and hence failing `ConditionH2`. Indeed, taking the
density $p_0(x) = x^{-2}(1 + \tfrac{1}{4}\cos x)$ on $[2, \infty)$, testing against localized
oscillatory functions $f_n(x) = \varphi(x)\cos(nx)$ supported in $[1, 2]$ yields
$\Delta_n(1) \ge \frac{1}{512}$ for all $n \ge 512$.

## Source correspondence

- `main.tex` (lines 246–251, 484–496):
  `exists_conditionH1_conditionH3_not_tendsto_uniformVagueError`.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped CompactlySupported ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2503_02473

section UniformVagueErratum

/-! ### 1. Probability density `exDens`, its CDF, and exact tail formulas -/

private def tailDens (x : ℝ) : ℝ :=
  x ^ (-2 : ℝ) * (1 + (4⁻¹ : ℝ) * Real.cos x)

private lemma tailDens_measurable : Measurable tailDens :=
  (measurable_id.pow_const (-2 : ℝ)).mul
    (measurable_const.add (measurable_const.mul Real.measurable_cos))

private lemma tailDens_bounds {x : ℝ} (hx : 0 < x) :
    (3 / 4 : ℝ) * x ^ (-2 : ℝ) ≤ tailDens x ∧ tailDens x ≤ (5 / 4 : ℝ) * x ^ (-2 : ℝ) := by
  have hcos : -1 ≤ Real.cos x ∧ Real.cos x ≤ 1 := ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩
  have hrpow : 0 ≤ x ^ (-2 : ℝ) := Real.rpow_nonneg hx.le _
  dsimp [tailDens]
  constructor <;> nlinarith

private lemma tailDens_integrableOn {a : ℝ} (ha : 0 < a) :
    IntegrableOn tailDens (Set.Ioi a) := by
  refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha).const_mul
    (5 / 4 : ℝ)).mono' tailDens_measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx_pos : 0 < x := lt_trans ha hx
  have hbd := tailDens_bounds hx_pos
  have hnn : 0 ≤ tailDens x :=
    (mul_nonneg (by norm_num) (Real.rpow_nonneg hx_pos.le _)).trans hbd.1
  rw [Real.norm_of_nonneg hnn]
  exact hbd.2

private lemma integral_Ioi_rpow_neg_two {x : ℝ} (hx : 0 < x) :
    ∫ t in Set.Ioi x, t ^ (-2 : ℝ) = x⁻¹ := by
  rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hx]
  have h1 : (-2 : ℝ) + 1 = -1 := by norm_num
  rw [h1, Real.rpow_neg_one]
  ring

private lemma integral_tailDens_bounds {x : ℝ} (hx : 0 < x) :
    (3 / 4 : ℝ) * x⁻¹ ≤ ∫ t in Set.Ioi x, tailDens t ∧
      ∫ t in Set.Ioi x, tailDens t ≤ (5 / 4 : ℝ) * x⁻¹ := by
  have hint_rpow := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hx
  have hint_t := tailDens_integrableOn hx
  have h_eq : ∫ t in Set.Ioi x, t ^ (-2 : ℝ) = x⁻¹ := integral_Ioi_rpow_neg_two hx
  constructor
  · calc (3 / 4 : ℝ) * x⁻¹
        = ∫ t in Set.Ioi x, (3 / 4 : ℝ) * t ^ (-2 : ℝ) := by
          rw [integral_const_mul, h_eq]
      _ ≤ ∫ t in Set.Ioi x, tailDens t := by
          refine setIntegral_mono_on (hint_rpow.const_mul _) hint_t measurableSet_Ioi
            fun t ht ↦ (tailDens_bounds (lt_trans hx ht)).1
  · calc ∫ t in Set.Ioi x, tailDens t
        ≤ ∫ t in Set.Ioi x, (5 / 4 : ℝ) * t ^ (-2 : ℝ) := by
          refine setIntegral_mono_on hint_t (hint_rpow.const_mul _) measurableSet_Ioi
            fun t ht ↦ (tailDens_bounds (lt_trans hx ht)).2
      _ = (5 / 4 : ℝ) * x⁻¹ := by
          rw [integral_const_mul, h_eq]

private def tailMass2 : ℝ := ∫ t in Set.Ioi (2 : ℝ), tailDens t

private lemma tailMass2_bounds : (3 / 8 : ℝ) ≤ tailMass2 ∧ tailMass2 ≤ (5 / 8 : ℝ) := by
  have h := integral_tailDens_bounds (by norm_num : (0 : ℝ) < 2)
  dsimp [tailMass2]
  constructor <;> linarith

private def scaleC0 : ℝ := -2 * Real.log (1 - tailMass2)

private lemma scaleC0_bounds : (3 / 4 : ℝ) ≤ scaleC0 ∧ scaleC0 ≤ (10 / 3 : ℝ) := by
  have hA := tailMass2_bounds
  have h1mA_pos : 0 < 1 - tailMass2 := by linarith
  have hlo : 1 - (1 - tailMass2)⁻¹ ≤ Real.log (1 - tailMass2) :=
    Real.one_sub_inv_le_log_of_pos h1mA_pos
  have hhi : Real.log (1 - tailMass2) ≤ (1 - tailMass2) - 1 :=
    Real.log_le_sub_one_of_pos h1mA_pos
  have hinv_le : (1 - tailMass2)⁻¹ ≤ (8 / 3 : ℝ) := by
    rw [inv_le_comm₀ h1mA_pos (by norm_num)]
    linarith
  dsimp [scaleC0]
  constructor <;> linarith

private lemma scaleC0_pos : 0 < scaleC0 :=
  lt_of_lt_of_le (by norm_num) scaleC0_bounds.1

private lemma exp_neg_scaleC0_half : Real.exp (-scaleC0 / 2) = 1 - tailMass2 := by
  have h1mA_pos : 0 < 1 - tailMass2 := by linarith [tailMass2_bounds]
  have harg : -scaleC0 / 2 = Real.log (1 - tailMass2) := by
    dsimp [scaleC0]; ring
  rw [harg, Real.exp_log h1mA_pos]

private def headDens (x : ℝ) : ℝ :=
  scaleC0 * x ^ (-2 : ℝ) * Real.exp (-scaleC0 / x)

private lemma headDens_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ headDens x :=
  mul_nonneg (mul_nonneg scaleC0_pos.le (Real.rpow_nonneg hx.le _)) (Real.exp_pos _).le

private lemma headDens_continuousOn : ContinuousOn headDens (Set.Ioi 0) :=
  (continuousOn_const.mul (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx))).mul
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.div continuousOn_id
      fun _ hx ↦ ne_of_gt hx))

private lemma hasDerivAt_exp_neg_div {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-scaleC0 / t)) (headDens x) x := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ -scaleC0 / t) (scaleC0 * x ^ (-2 : ℝ)) x := by
    have h1 := (hasDerivAt_inv hx.ne').const_mul (-scaleC0)
    have hfn : (fun t : ℝ ↦ -scaleC0 * t⁻¹) = fun t ↦ -scaleC0 / t := by
      ext t; rw [div_eq_mul_inv]
    rw [hfn] at h1
    have hrpow : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
      rw [Real.rpow_neg hx.le]; norm_num
    convert h1 using 1
    rw [hrpow]
    ring
  convert hdiv.exp using 1
  dsimp only [headDens]
  rw [mul_comm]

private lemma headDens_integrableOn_and_integral {x : ℝ} (hx : 0 < x) :
    IntegrableOn headDens (Set.Ioc 0 x) ∧
      ∫ t in Set.Ioc 0 x, headDens t = Real.exp (-scaleC0 / x) := by
  let a : ℕ → ℝ := fun n ↦ x / ((n : ℝ) + 2)
  have ha_pos (n : ℕ) : 0 < a n := by positivity
  have ha_le (n : ℕ) : a n ≤ x := div_le_self hx.le (by linarith)
  have ha_tend : Tendsto a atTop (𝓝 0) := by
    have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [a] using (tendsto_const_nhds (x := x)).div_atTop hadd
  have hφ : AECover (volume.restrict (Set.Ioc 0 x)) atTop (fun n : ℕ ↦ Set.Ioc (a n) x) :=
    aecover_Ioc_of_Ioc ha_tend tendsto_const_nhds
  have hcont_n (n : ℕ) : ContinuousOn headDens (Set.Icc (a n) x) :=
    headDens_continuousOn.mono fun _ ht ↦ lt_of_lt_of_le (ha_pos n) ht.1
  have hfi (n : ℕ) :
      IntegrableOn headDens (Set.Ioc (a n) x) (volume.restrict (Set.Ioc 0 x)) := by
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_left (ha_pos n).le)]
    exact (hcont_n n).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_eq (n : ℕ) :
      ∫ t in Set.Ioc (a n) x, headDens t ∂(volume.restrict (Set.Ioc 0 x)) =
        Real.exp (-scaleC0 / x) - Real.exp (-scaleC0 / a n) := by
    rw [Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_left (ha_pos n).le),
      ← intervalIntegral.integral_of_le (ha_le n)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hasDerivAt_exp_neg_div
        (lt_of_lt_of_le (ha_pos n) (Set.uIcc_of_le (ha_le n) ▸ ht).1))
      ((hcont_n n).intervalIntegrable_of_Icc (ha_le n))
  have hexp_zero : Tendsto (fun n : ℕ ↦ Real.exp (-scaleC0 / a n)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ -(scaleC0 / x) * ((n : ℝ) + 2)) atTop atBot := by
      have hpos_top : Tendsto (fun n : ℕ ↦ (scaleC0 / x) * ((n : ℝ) + 2)) atTop atTop :=
        Tendsto.const_mul_atTop (div_pos scaleC0_pos hx)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact (tendsto_neg_atTop_atBot.comp hpos_top).congr fun n ↦ by simp [neg_mul]
    have hcongr : (fun n : ℕ ↦ Real.exp (-scaleC0 / a n)) =
        fun n : ℕ ↦ Real.exp (-(scaleC0 / x) * ((n : ℝ) + 2)) := by
      ext n; dsimp [a]; congr 1; field_simp [hx.ne']
    rw [hcongr]
    exact Real.tendsto_exp_atBot.comp hdiv
  have htend :
      Tendsto (fun n ↦ ∫ t in Set.Ioc (a n) x, headDens t ∂(volume.restrict (Set.Ioc 0 x)))
        atTop (𝓝 (Real.exp (-scaleC0 / x))) := by
    have hsub := tendsto_const_nhds (x := Real.exp (-scaleC0 / x)) |>.sub hexp_zero
    rw [sub_zero] at hsub
    exact hsub.congr fun n ↦ (hint_eq n).symm
  have hnng : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 x)] headDens := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact headDens_nonneg ht.1
  have hint_on : IntegrableOn headDens (Set.Ioc 0 x) :=
    hφ.integrable_of_integral_tendsto_of_nonneg_ae (Real.exp (-scaleC0 / x)) hfi hnng htend
  have hint_val : ∫ t in Set.Ioc 0 x, headDens t = Real.exp (-scaleC0 / x) :=
    hφ.integral_eq_of_tendsto (Real.exp (-scaleC0 / x)) hint_on htend
  exact ⟨hint_on, hint_val⟩

private def exDens (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x < 2 then headDens x else tailDens x

private lemma exDens_nonneg (x : ℝ) : 0 ≤ exDens x := by
  dsimp [exDens]
  split_ifs with hx0 hx2
  · exact le_rfl
  · exact headDens_nonneg (not_le.mp hx0)
  · have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) (not_lt.mp hx2)
    exact (mul_nonneg (by norm_num) (Real.rpow_nonneg hx_pos.le _)).trans
      (tailDens_bounds hx_pos).1

private lemma exDens_measurable : Measurable exDens :=
  measurable_const.ite measurableSet_Iic
    (((measurable_const.mul (measurable_id.pow_const (-2 : ℝ))).mul
      (Real.measurable_exp.comp (measurable_const.div measurable_id))).ite
      measurableSet_Iio tailDens_measurable)

private lemma exDens_eq_headDens_on_Ioo {x : ℝ} (hx2 : x ≤ 2) :
    Set.EqOn exDens headDens (Set.Ioo 0 x) := by
  intro t ht
  dsimp [exDens]
  rw [ite_eq_right (not_le.mpr ht.1), ite_eq_left (lt_of_lt_of_le ht.2 hx2)]

private lemma exDens_integrableOn_Ioc_le_two {x : ℝ} (hx : 0 < x) (hx2 : x ≤ 2) :
    IntegrableOn exDens (Set.Ioc 0 x) ∧
      ∫ t in Set.Ioc 0 x, exDens t = Real.exp (-scaleC0 / x) := by
  obtain ⟨hint_h, hval_h⟩ := headDens_integrableOn_and_integral hx
  have hae : exDens =ᵐ[volume.restrict (Set.Ioc 0 x)] headDens := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_of_forall_mem measurableSet_Ioo (exDens_eq_headDens_on_Ioo hx2)
  have hint_e : IntegrableOn exDens (Set.Ioc 0 x) :=
    hint_h.congr_fun_ae hae.symm
  have hval_e : ∫ t in Set.Ioc 0 x, exDens t = ∫ t in Set.Ioc 0 x, headDens t :=
    integral_congr_ae hae
  exact ⟨hint_e, hval_e.trans hval_h⟩

private lemma exDens_integrable : Integrable exDens volume ∧ ∫ t, exDens t = 1 := by
  have hint0 : IntegrableOn exDens (Set.Iic 0) := by
    have hae : (fun _ : ℝ ↦ (0 : ℝ)) =ᵐ[volume.restrict (Set.Iic 0)] exDens :=
      ae_restrict_of_forall_mem measurableSet_Iic fun t ht ↦ by
        dsimp only [exDens]; rw [ite_eq_left (show t ≤ 0 from ht)]
    exact (integrableOn_zero).congr_fun_ae hae
  have hval0 : ∫ t in Set.Iic (0 : ℝ), exDens t = 0 := by
    have hae : exDens =ᵐ[volume.restrict (Set.Iic 0)] (fun _ ↦ (0 : ℝ)) :=
      ae_restrict_of_forall_mem measurableSet_Iic fun t ht ↦ by
        dsimp only [exDens]; rw [ite_eq_left (show t ≤ 0 from ht)]
    rw [integral_congr_ae hae, integral_zero]
  obtain ⟨hint1, hval1⟩ := exDens_integrableOn_Ioc_le_two (by norm_num : (0 : ℝ) < 2) le_rfl
  have hint2 : IntegrableOn exDens (Set.Ioi 2) := by
    have hae : tailDens =ᵐ[volume.restrict (Set.Ioi 2)] exDens :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        dsimp [exDens]
        rw [ite_eq_right (not_le.mpr (lt_trans (by norm_num) ht)), ite_eq_right (not_lt.mpr ht.le)]
    exact (tailDens_integrableOn (by norm_num : (0 : ℝ) < 2)).congr_fun_ae hae
  have hval2 : ∫ t in Set.Ioi (2 : ℝ), exDens t = tailMass2 := by
    have hae : exDens =ᵐ[volume.restrict (Set.Ioi 2)] tailDens :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        dsimp [exDens]
        rw [ite_eq_right (not_le.mpr (lt_trans (by norm_num) ht)), ite_eq_right (not_lt.mpr ht.le)]
    exact integral_congr_ae hae
  have hIic2 : Set.Iic (0 : ℝ) ∪ Set.Ioc 0 2 = Set.Iic 2 := Set.Iic_union_Ioc_eq_Iic (by norm_num)
  have huniv : Set.Iic (2 : ℝ) ∪ Set.Ioi 2 = Set.univ := Set.Iic_union_Ioi
  have hint12 : IntegrableOn exDens (Set.Iic 2) := by
    rw [← hIic2]; exact hint0.union hint1
  have hval12 : ∫ t in Set.Iic (2 : ℝ), exDens t = 1 - tailMass2 := by
    rw [← hIic2,
      setIntegral_union (Set.Iic_disjoint_Ioc (by norm_num)) measurableSet_Ioc hint0 hint1,
      hval0, hval1, zero_add, exp_neg_scaleC0_half]
  have hint_all : Integrable exDens volume := by
    rw [← integrableOn_univ, ← huniv]; exact hint12.union hint2
  have hval_all : ∫ t, exDens t = 1 := by
    rw [← setIntegral_univ, ← huniv,
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint12 hint2,
      hval12, hval2]
    ring
  exact ⟨hint_all, hval_all⟩

private def exMeasure : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (exDens x)

private lemma exMeasure_prob : IsProbabilityMeasure exMeasure := by
  constructor
  rw [exMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal exDens_integrable.1 (ae_of_all _ exDens_nonneg),
    exDens_integrable.2, ENNReal.ofReal_one]

private abbrev exSpace : Type := ℕ → ℝ

private def exProdMeasure : Measure exSpace :=
  Measure.infinitePi fun _ : ℕ ↦ exMeasure

private lemma exProdMeasure_prob : IsProbabilityMeasure exProdMeasure := by
  have : IsProbabilityMeasure exMeasure := exMeasure_prob
  change IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ exMeasure)
  infer_instance

private def exVar (k : ℕ) (ω : exSpace) : ℝ := ω k

private lemma exVar_measurable (k : ℕ) : Measurable (exVar k) :=
  measurable_pi_apply k

private lemma exVar_indep : iIndepFun exVar exProdMeasure := by
  have : IsProbabilityMeasure exMeasure := exMeasure_prob
  exact iIndepFun_infinitePi fun _ ↦ measurable_id

private lemma exVar_map (k : ℕ) : exProdMeasure.map (exVar k) = exMeasure := by
  have : IsProbabilityMeasure exMeasure := exMeasure_prob
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ exMeasure) k).map_eq

private lemma exVar_cdf_eq_integral (k : ℕ) (x : ℝ) :
    cdfSeq exProdMeasure exVar k x = ∫ t in Set.Iic x, exDens t := by
  rw [cdfSeq_apply, measureReal_def,
    show { ω : exSpace | exVar k ω ≤ x } = exVar k ⁻¹' Set.Iic x from rfl,
    ← Measure.map_apply (exVar_measurable k) measurableSet_Iic, exVar_map k,
    exMeasure, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal exDens_integrable.1.integrableOn
      (ae_of_all _ exDens_nonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun t _ ↦ exDens_nonneg t)]

private lemma exVar_cdf_lt_two {k : ℕ} {x : ℝ} (hx : 0 < x) (hx2 : x ≤ 2) :
    cdfSeq exProdMeasure exVar k x = Real.exp (-scaleC0 / x) := by
  rw [exVar_cdf_eq_integral]
  have hIic : Set.Iic (0 : ℝ) ∪ Set.Ioc 0 x = Set.Iic x := Set.Iic_union_Ioc_eq_Iic hx.le
  have hint0 : IntegrableOn exDens (Set.Iic 0) := exDens_integrable.1.integrableOn
  have hval0 : ∫ t in Set.Iic (0 : ℝ), exDens t = 0 := by
    have hae : exDens =ᵐ[volume.restrict (Set.Iic 0)] (fun _ ↦ (0 : ℝ)) :=
      ae_restrict_of_forall_mem measurableSet_Iic fun t ht ↦ by
        dsimp only [exDens]; rw [ite_eq_left (show t ≤ 0 from ht)]
    rw [integral_congr_ae hae, integral_zero]
  obtain ⟨hint1, hval1⟩ := exDens_integrableOn_Ioc_le_two hx hx2
  rw [← hIic, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hint0 hint1,
    hval0, hval1, zero_add]

private lemma exVar_cdf_ge_two {k : ℕ} {x : ℝ} (hx2 : 2 ≤ x) :
    cdfSeq exProdMeasure exVar k x = 1 - ∫ t in Set.Ioi x, tailDens t := by
  rw [exVar_cdf_eq_integral]
  have huniv : Set.Iic x ∪ Set.Ioi x = Set.univ := Set.Iic_union_Ioi
  have hint1 : IntegrableOn exDens (Set.Iic x) := exDens_integrable.1.integrableOn
  have hint2 : IntegrableOn exDens (Set.Ioi x) := exDens_integrable.1.integrableOn
  have hsum : (∫ t in Set.Iic x, exDens t) + ∫ t in Set.Ioi x, exDens t = 1 := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint1 hint2, huniv,
      setIntegral_univ, exDens_integrable.2]
  have h_eq : ∫ t in Set.Ioi x, exDens t = ∫ t in Set.Ioi x, tailDens t := by
    refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
    have ht2 : 2 < t := lt_of_le_of_lt hx2 ht
    dsimp [exDens]
    rw [ite_eq_right (not_le.mpr (lt_trans (by norm_num) ht2)), ite_eq_right (not_lt.mpr ht2.le)]
  linarith

private lemma exVar_cdf_strictMono (k : ℕ) :
    StrictMonoOn (cdfSeq exProdMeasure exVar k) (Set.Ici 0) := by
  intro a ha b hb hab
  rw [exVar_cdf_eq_integral, exVar_cdf_eq_integral]
  have hIic : Set.Iic a ∪ Set.Ioc a b = Set.Iic b := Set.Iic_union_Ioc_eq_Iic hab.le
  rw [← hIic, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
    exDens_integrable.1.integrableOn exDens_integrable.1.integrableOn]
  suffices hpos : 0 < ∫ t in Set.Ioc a b, exDens t by linarith
  let m : ℝ := (a + b) / 2
  have ha0 : 0 ≤ a := ha
  have hm_pos : 0 < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  have ham : a < m := by dsimp [m]; linarith
  let c₁ : ℝ := scaleC0 * (max 2 b) ^ (-2 : ℝ) * Real.exp (-scaleC0 / m)
  let c₂ : ℝ := (3 / 4 : ℝ) * b ^ (-2 : ℝ)
  let c₀ : ℝ := min c₁ c₂
  have hc₀_pos : 0 < c₀ := by
    have hb_pos : 0 < b := lt_of_le_of_lt ha0 hab
    have h1 : 0 < c₁ :=
      mul_pos (mul_pos scaleC0_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num)
        (le_max_left 2 b)) _)) (Real.exp_pos _)
    have h2 : 0 < c₂ := mul_pos (by norm_num) (Real.rpow_pos_of_pos hb_pos _)
    exact lt_min h1 h2
  have hsub : Set.Ioc m b ⊆ Set.Ioc a b := Set.Ioc_subset_Ioc_left ham.le
  have hlow (t : ℝ) (ht : t ∈ Set.Ioc m b) : c₀ ≤ exDens t := by
    have ht_pos : 0 < t := lt_trans hm_pos ht.1
    dsimp [exDens]
    rw [ite_eq_right (not_le.mpr ht_pos)]
    split_ifs with ht2
    · refine (min_le_left c₁ c₂).trans ?_
      have hrpow : (max 2 b) ^ (-2 : ℝ) ≤ t ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos ht_pos (ht2.le.trans (le_max_left 2 b)) (by norm_num)
      have hexp : Real.exp (-scaleC0 / m) ≤ Real.exp (-scaleC0 / t) := by
        refine Real.exp_le_exp.mpr ?_
        have hdiv : scaleC0 / t ≤ scaleC0 / m :=
          div_le_div_of_nonneg_left scaleC0_pos.le hm_pos ht.1.le
        rw [neg_div, neg_div]
        exact neg_le_neg hdiv
      exact mul_le_mul (mul_le_mul_of_nonneg_left hrpow scaleC0_pos.le) hexp
        (Real.exp_pos _).le (mul_nonneg scaleC0_pos.le (Real.rpow_nonneg ht_pos.le _))
    · refine (min_le_right c₁ c₂).trans ?_
      have h1 : c₂ ≤ (3 / 4 : ℝ) * t ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos ht_pos ht.2 (by norm_num)) (by norm_num)
      exact h1.trans (tailDens_bounds ht_pos).1
  have hpos_int : 0 < ∫ _ in Set.Ioc m b, c₀ := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hmb.le]
    exact mul_pos (sub_pos.mpr hmb) hc₀_pos
  have hint_c : IntegrableOn (fun _ : ℝ ↦ c₀) (Set.Ioc m b) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  calc 0 < ∫ _ in Set.Ioc m b, c₀ := hpos_int
    _ ≤ ∫ t in Set.Ioc m b, exDens t :=
        setIntegral_mono_on hint_c exDens_integrable.1.integrableOn measurableSet_Ioc hlow
    _ ≤ ∫ t in Set.Ioc a b, exDens t :=
        setIntegral_mono_set exDens_integrable.1.integrableOn
          (ae_of_all _ exDens_nonneg) hsub.eventuallySubset

private lemma exVar_cdf_continuous (k : ℕ) : Continuous (cdfSeq exProdMeasure exVar k) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have h_eq : cdfSeq exProdMeasure exVar k = fun x ↦ ∫ t, (Set.Iic x).indicator exDens t := by
    ext x; rw [exVar_cdf_eq_integral, integral_indicator measurableSet_Iic]
  rw [h_eq]
  refine tendsto_integral_filter_of_dominated_convergence (l := 𝓝 x₀) exDens
    (Eventually.of_forall fun x ↦
      exDens_measurable.aestronglyMeasurable.indicator measurableSet_Iic)
    (Eventually.of_forall fun x ↦ ae_of_all _ fun t ↦ by
      by_cases h : t ∈ Set.Iic x
      · rw [Set.indicator_of_mem h, Real.norm_of_nonneg (exDens_nonneg t)]
      · rw [Set.indicator_of_notMem h, norm_zero]; exact exDens_nonneg t)
    exDens_integrable.1 ?_
  have hae : ∀ᵐ t ∂volume, t ≠ x₀ := by
    rw [ae_iff]; simp
  filter_upwards [hae] with t ht
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · have hev : ∀ᶠ x in 𝓝 x₀, (Set.Iic x).indicator exDens t = (Set.Iic x₀).indicator exDens t := by
      filter_upwards [Ioi_mem_nhds hlt] with x (hx : t < x)
      rw [Set.indicator_of_mem hx.le, Set.indicator_of_mem hlt.le]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  · have hev : ∀ᶠ x in 𝓝 x₀, (Set.Iic x).indicator exDens t = (Set.Iic x₀).indicator exDens t := by
      filter_upwards [Iio_mem_nhds hgt] with x (hx : x < t)
      rw [Set.indicator_of_notMem (not_le.mpr hx), Set.indicator_of_notMem (not_le.mpr hgt)]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-! ### 2. Verifying `ConditionH3` via improper integration by parts -/

private def exDelta (k : ℕ) (x : ℝ) : ℝ :=
  x * negLogCdf exProdMeasure exVar k x - 1

private lemma exVar_cdf_pos_lt_one (k : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < cdfSeq exProdMeasure exVar k x ∧ cdfSeq exProdMeasure exVar k x < 1 := by
  by_cases hx2 : x < 2
  · rw [exVar_cdf_lt_two hx hx2.le]
    refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr scaleC0_pos) hx
  · have hx_ge : 2 ≤ x := not_lt.mp hx2
    rw [exVar_cdf_ge_two hx_ge]
    have hbd := integral_tailDens_bounds hx
    have hx_inv : x⁻¹ ≤ (1 / 2 : ℝ) := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hx_ge
    constructor <;> linarith [inv_pos.mpr hx]

private lemma exDelta_bounds (k : ℕ) {x : ℝ} (hx : 0 < x) :
    -(1 / 4 : ℝ) ≤ exDelta k x ∧ exDelta k x ≤ (7 / 3 : ℝ) := by
  dsimp only [exDelta]
  by_cases hx2 : x < 2
  · rw [negLogCdf_apply, exVar_cdf_lt_two hx hx2.le, Real.log_exp]
    have hmul : x * -(-scaleC0 / x) = scaleC0 := by field_simp [hx.ne']
    rw [hmul]
    have hC := scaleC0_bounds
    constructor <;> linarith
  · have hx_ge : 2 ≤ x := not_lt.mp hx2
    have hF_pos : (3 / 8 : ℝ) ≤ cdfSeq exProdMeasure exVar k x := by
      rw [exVar_cdf_ge_two hx_ge]
      have hbd := integral_tailDens_bounds hx
      have hx_inv : x⁻¹ ≤ (1 / 2 : ℝ) := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hx_ge
      linarith
    have hbd := integral_tailDens_bounds hx
    rw [negLogCdf_apply, exVar_cdf_ge_two hx_ge]
    have hF_pos' : 0 < 1 - ∫ t in Set.Ioi x, tailDens t := by
      rw [← exVar_cdf_ge_two hx_ge]; linarith
    have hlo : 1 - (1 - ∫ t in Set.Ioi x, tailDens t)⁻¹ ≤
        Real.log (1 - ∫ t in Set.Ioi x, tailDens t) :=
      Real.one_sub_inv_le_log_of_pos hF_pos'
    have hhi : Real.log (1 - ∫ t in Set.Ioi x, tailDens t) ≤
        (1 - ∫ t in Set.Ioi x, tailDens t) - 1 :=
      Real.log_le_sub_one_of_pos hF_pos'
    have hlo_neg : (3 / 4 : ℝ) * x⁻¹ ≤ -Real.log (1 - ∫ t in Set.Ioi x, tailDens t) := by linarith
    have hhi_neg : -Real.log (1 - ∫ t in Set.Ioi x, tailDens t) ≤ (10 / 3 : ℝ) * x⁻¹ := by
      have hF_ge : (3 / 8 : ℝ) ≤ 1 - ∫ t in Set.Ioi x, tailDens t := by
        rw [← exVar_cdf_ge_two hx_ge]; exact hF_pos
      have h1 : (1 - ∫ t in Set.Ioi x, tailDens t)⁻¹ - 1 =
          (∫ t in Set.Ioi x, tailDens t) / (1 - ∫ t in Set.Ioi x, tailDens t) := by
        field_simp [hF_pos'.ne']; ring
      have h2 : (∫ t in Set.Ioi x, tailDens t) / (1 - ∫ t in Set.Ioi x, tailDens t) ≤
          ((5 / 4 : ℝ) * x⁻¹) / (3 / 8 : ℝ) :=
        div_le_div₀ (by positivity) hbd.2 (by norm_num) hF_ge
      linarith
    have hxm1 := mul_le_mul_of_nonneg_left hlo_neg hx.le
    have hxm2 := mul_le_mul_of_nonneg_left hhi_neg hx.le
    have hx_cancel : x * (x⁻¹) = 1 := mul_inv_cancel₀ hx.ne'
    have h1 : x * ((3 / 4 : ℝ) * x⁻¹) = 3 / 4 := by
      rw [mul_left_comm, hx_cancel, mul_one]
    have h2 : x * ((10 / 3 : ℝ) * x⁻¹) = 10 / 3 := by
      rw [mul_left_comm, hx_cancel, mul_one]
    constructor <;> linarith

private lemma abs_integral_Ioi_rpow_neg_two_mul_cos {x : ℝ} (hx : 0 < x) :
    |∫ t in Set.Ioi x, t ^ (-2 : ℝ) * Real.cos t| ≤ 2 * x ^ (-2 : ℝ) := by
  let u : ℝ → ℝ := fun t ↦ t ^ (-2 : ℝ)
  let u' : ℝ → ℝ := fun t ↦ -2 * t ^ (-3 : ℝ)
  let v : ℝ → ℝ := Real.sin
  let v' : ℝ → ℝ := Real.cos
  have hu : ∀ t ∈ Set.Ioi x, HasDerivAt u (u' t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_trans hx ht
    have hd := Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne') (p := (-2 : ℝ))
    convert hd using 1
    dsimp [u']; ring_nf
  have hv : ∀ t ∈ Set.Ioi x, HasDerivAt v (v' t) t := fun t _ ↦ Real.hasDerivAt_sin t
  have huv' : IntegrableOn (u * v') (Set.Ioi x) := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hx).mono'
      ((measurable_id.pow_const (-2 : ℝ)).mul Real.measurable_cos).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := lt_trans hx ht
    change ‖t ^ (-2 : ℝ) * Real.cos t‖ ≤ t ^ (-2 : ℝ)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht_pos.le _) (Real.abs_cos_le_one t)
  have hu'v : IntegrableOn (u' * v) (Set.Ioi x) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hx).const_mul
      (2 : ℝ)).mono'
      ((measurable_const.mul (measurable_id.pow_const (-3 : ℝ))).mul
        Real.measurable_sin).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := lt_trans hx ht
    change ‖-2 * t ^ (-3 : ℝ) * Real.sin t‖ ≤ 2 * t ^ (-3 : ℝ)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_two,
      abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one t)
  have h_zero : Tendsto (u * v) (𝓝[>] x) (𝓝 (x ^ (-2 : ℝ) * Real.sin x)) := by
    have hcont : ContinuousAt (u * v) x :=
      (Real.continuousAt_rpow_const x (-2 : ℝ) (Or.inl hx.ne')).mul
        Real.continuous_sin.continuousAt
    exact hcont.continuousWithinAt
  have h_infty : Tendsto (u * v) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [u, v]
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.le _)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht.le _) (Real.abs_sin_le_one t)
  have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h_zero h_infty
  have h_bound_rem : |∫ t in Set.Ioi x, u' t * v t| ≤ x ^ (-2 : ℝ) := by
    have h_int3 : ∫ t in Set.Ioi x, 2 * t ^ (-3 : ℝ) = x ^ (-2 : ℝ) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hx]
      have h3 : (-3 : ℝ) + 1 = -2 := by norm_num
      rw [h3]
      ring
    calc |∫ t in Set.Ioi x, u' t * v t|
        = ‖∫ t in Set.Ioi x, u' t * v t‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Set.Ioi x, ‖u' t * v t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi x, 2 * t ^ (-3 : ℝ) := by
          refine setIntegral_mono_on hu'v.norm
            ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hx).const_mul 2)
            measurableSet_Ioi fun t ht ↦ ?_
          have ht_pos : 0 < t := lt_trans hx ht
          change ‖-2 * t ^ (-3 : ℝ) * Real.sin t‖ ≤ 2 * t ^ (-3 : ℝ)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_two,
            abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one t)
      _ = x ^ (-2 : ℝ) := h_int3
  have h_eq : ∫ t in Set.Ioi x, t ^ (-2 : ℝ) * Real.cos t =
      0 - x ^ (-2 : ℝ) * Real.sin x - ∫ t in Set.Ioi x, u' t * v t := hibp
  rw [h_eq]
  have h_b1 : |x ^ (-2 : ℝ) * Real.sin x| ≤ x ^ (-2 : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx.le _)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hx.le _) (Real.abs_sin_le_one x)
  calc |0 - x ^ (-2 : ℝ) * Real.sin x - ∫ t in Set.Ioi x, u' t * v t|
      ≤ |0 - x ^ (-2 : ℝ) * Real.sin x| + |∫ t in Set.Ioi x, u' t * v t| := abs_sub _ _
    _ ≤ x ^ (-2 : ℝ) + x ^ (-2 : ℝ) := by simpa using add_le_add h_b1 h_bound_rem
    _ = 2 * x ^ (-2 : ℝ) := by ring

private lemma exDelta_abs_le (k : ℕ) {x : ℝ} (hx2 : 2 ≤ x) : |exDelta k x| ≤ 5 * x⁻¹ := by
  have hx : 0 < x := lt_of_lt_of_le (by norm_num) hx2
  let tail : ℝ := ∫ t in Set.Ioi x, tailDens t
  have htail_eq : tail = x⁻¹ + 4⁻¹ * ∫ t in Set.Ioi x, t ^ (-2 : ℝ) * Real.cos t := by
    have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Set.Ioi x) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hx
    have hint2 : IntegrableOn (fun t : ℝ ↦ 4⁻¹ * (t ^ (-2 : ℝ) * Real.cos t)) (Set.Ioi x) := by
      refine (hint1.const_mul (4⁻¹ : ℝ)).mono'
        ((measurable_const.mul ((measurable_id.pow_const (-2 : ℝ)).mul
          Real.measurable_cos)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := lt_trans hx ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4⁻¹),
        abs_mul, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (Real.rpow_nonneg ht_pos.le _) (Real.abs_cos_le_one t))
        (by norm_num)
    have hfun : (fun t : ℝ ↦ t ^ (-2 : ℝ) + 4⁻¹ * (t ^ (-2 : ℝ) * Real.cos t)) = tailDens := by
      ext t; dsimp [tailDens]; ring
    dsimp [tail]
    rw [← hfun, integral_add hint1 hint2, integral_Ioi_rpow_neg_two hx, integral_const_mul]
  have hbd := integral_tailDens_bounds hx
  have hF_ge : (3 / 8 : ℝ) ≤ 1 - tail := by
    have hx_inv : x⁻¹ ≤ (1 / 2 : ℝ) := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hx2
    dsimp [tail]; linarith
  have hF_pos : 0 < 1 - tail := by linarith
  have hterm1 : |x * (-Real.log (1 - tail)) - x * tail| ≤ (25 / 6 : ℝ) * x⁻¹ := by
    have hlo : tail ≤ -Real.log (1 - tail) := by
      linarith [Real.log_le_sub_one_of_pos hF_pos]
    have hhi : -Real.log (1 - tail) ≤ tail / (1 - tail) := by
      have h1 := Real.one_sub_inv_le_log_of_pos hF_pos
      have h2 : (1 - tail)⁻¹ - 1 = tail / (1 - tail) := by field_simp [hF_pos.ne']; ring
      linarith
    have h_diff_nn : 0 ≤ x * (-Real.log (1 - tail)) - x * tail := by
      rw [← mul_sub]; exact mul_nonneg hx.le (sub_nonneg.mpr hlo)
    have h_diff_le : x * (-Real.log (1 - tail)) - x * tail ≤ x * (tail ^ 2 / (1 - tail)) := by
      have hsub : -Real.log (1 - tail) - tail ≤ tail ^ 2 / (1 - tail) := by
        have h1 : tail / (1 - tail) - tail = tail ^ 2 / (1 - tail) := by
          field_simp [hF_pos.ne']; ring
        linarith
      rw [← mul_sub]; exact mul_le_mul_of_nonneg_left hsub hx.le
    have htail_nn : 0 ≤ tail := (mul_nonneg (by norm_num) (inv_nonneg.mpr hx.le)).trans hbd.1
    have hsq_le : tail ^ 2 ≤ ((5 / 4 : ℝ) * x⁻¹) ^ 2 := by nlinarith [hbd.2]
    have hfrac_le : x * (tail ^ 2 / (1 - tail)) ≤ x * (((5 / 4 : ℝ) * x⁻¹) ^ 2 / (3 / 8 : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hsq_le (by norm_num) hF_ge) hx.le
    have hsimp : x * (((5 / 4 : ℝ) * x⁻¹) ^ 2 / (3 / 8 : ℝ)) = (25 / 6 : ℝ) * x⁻¹ := by
      field_simp [hx.ne']; ring
    rw [abs_of_nonneg h_diff_nn]
    exact h_diff_le.trans (hfrac_le.trans_eq hsimp)
  have hterm2 : |x * tail - 1| ≤ (1 / 2 : ℝ) * x⁻¹ := by
    have h1 : x * tail - 1 = x * (4⁻¹ * ∫ t in Set.Ioi x, t ^ (-2 : ℝ) * Real.cos t) := by
      rw [htail_eq, mul_add, mul_inv_cancel₀ hx.ne']; ring
    rw [h1, abs_mul, abs_mul, abs_of_pos hx, abs_of_pos (by norm_num : (0 : ℝ) < 4⁻¹)]
    have h2 : x * (4⁻¹ * |∫ t in Set.Ioi x, t ^ (-2 : ℝ) * Real.cos t|) ≤
        x * (4⁻¹ * (2 * x ^ (-2 : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (abs_integral_Ioi_rpow_neg_two_mul_cos hx) (by norm_num)) hx.le
    have h3 : x * (4⁻¹ * (2 * x ^ (-2 : ℝ))) = (1 / 2 : ℝ) * x⁻¹ := by
      have hr : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by rw [Real.rpow_neg hx.le]; norm_num
      rw [hr]; field_simp [hx.ne']; ring
    exact h2.trans_eq h3
  have hdelta_eq : exDelta k x = x * (-Real.log (1 - tail)) - 1 := by
    dsimp only [exDelta, tail]
    rw [negLogCdf_apply, exVar_cdf_ge_two hx2]
  rw [hdelta_eq]
  have htri : |x * (-Real.log (1 - tail)) - 1| ≤
      |x * (-Real.log (1 - tail)) - x * tail| + |x * tail - 1| := by
    linarith [abs_sub_le (x * (-Real.log (1 - tail))) (x * tail) 1]
  calc |x * (-Real.log (1 - tail)) - 1|
      ≤ (25 / 6 : ℝ) * x⁻¹ + (1 / 2 : ℝ) * x⁻¹ := htri.trans (add_le_add hterm1 hterm2)
    _ ≤ 5 * x⁻¹ := by
        have hx_inv_nn : 0 ≤ x⁻¹ := inv_nonneg.mpr hx.le
        linarith

private lemma exVar_conditionH3 :
    ConditionH3 exProdMeasure exVar (fun _ ↦ 1) (fun x ↦ x ^ (-1 : ℝ)) exDelta := by
  have hr_eq : (fun x : ℝ ↦ x ^ (-1 : ℝ)) = fun x : ℝ ↦ x⁻¹ := funext Real.rpow_neg_one
  refine ⟨fun _ ↦ zero_lt_one, ?_, ?_, ?_, ?_, ?_, ?_, 1 / 4, 7 / 3,
    by norm_num, by norm_num, ?_, ?_⟩
  · rw [hr_eq]; exact fun a (ha : 0 < a) b _ hab ↦ inv_strictAnti₀ ha hab
  · rw [hr_eq]; exact continuousOn_inv₀.mono fun _ hx ↦ ne_of_gt hx
  · rw [hr_eq]; exact tendsto_inv_nhdsGT_zero
  · rw [hr_eq]; exact tendsto_inv_atTop_zero
  · intro j
    have hF_cont : ContinuousOn (fun x ↦ cdfSeq exProdMeasure exVar j x) (Set.Ioi 0) :=
      (exVar_cdf_continuous j).continuousOn
    have hlog_cont :
        ContinuousOn (fun x ↦ -Real.log (cdfSeq exProdMeasure exVar j x)) (Set.Ioi 0) :=
      (hF_cont.log fun x hx ↦ (exVar_cdf_pos_lt_one j hx).1.ne').neg
    exact (continuousOn_id.mul hlog_cont).sub continuousOn_const
  · have hlim : Tendsto (fun M : ℝ ↦ 5 * M⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (5 : ℝ)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with M hM2
    have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) hM2
    have hub_j (j : ℕ) (x : ℝ) : (⨆ (_ : M ≤ x), |exDelta j x|) ≤ 5 * M⁻¹ := by
      by_cases hx : M ≤ x
      · have : Nonempty (M ≤ x) := ⟨hx⟩
        rw [ciSup_const]
        exact (exDelta_abs_le j (hM2.trans hx)).trans
          (mul_le_mul_of_nonneg_left (inv_anti₀ hM_pos hx) (by norm_num))
      · have : IsEmpty (M ≤ x) := ⟨hx⟩
        rw [Real.iSup_of_isEmpty]
        positivity
    have hnn : 0 ≤ ⨆ (j : ℕ) (x : ℝ) (_ : M ≤ x), |exDelta j x| := by
      refine Real.iSup_nonneg fun j ↦ Real.iSup_nonneg fun x ↦ ?_
      by_cases hx : M ≤ x
      · exact Real.iSup_nonneg fun _ ↦ abs_nonneg _
      · have : IsEmpty (M ≤ x) := ⟨hx⟩; rw [Real.iSup_of_isEmpty]
    rw [Real.norm_of_nonneg hnn]
    refine ciSup_le fun j ↦ ciSup_le fun x ↦ hub_j j x
  · intro j x hx; exact exDelta_bounds j hx
  · intro j x hx
    rw [one_mul]
    change negLogCdf exProdMeasure exVar j x =
      x ^ (-1 : ℝ) * (1 + (x * negLogCdf exProdMeasure exVar j x - 1))
    rw [Real.rpow_neg_one]
    field_simp [hx.ne']
    ring

/-! ### 3. Failure of `uniformVagueError` via oscillatory test functions -/

private def bumpTest (x : ℝ) : ℝ :=
  max 0 (4 * (x - 1) * (2 - x))

private lemma bumpTest_nonneg (x : ℝ) : 0 ≤ bumpTest x :=
  le_max_left _ _

private lemma bumpTest_le_one (x : ℝ) : bumpTest x ≤ 1 := by
  dsimp [bumpTest]
  refine max_le zero_le_one ?_
  nlinarith [sq_nonneg (2 * x - 3)]

private lemma bumpTest_eq_zero_of_notMem {x : ℝ} (hx : x ∉ Set.Icc (1 : ℝ) 2) :
    bumpTest x = 0 := by
  dsimp [bumpTest]
  refine max_eq_left ?_
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with hx1 | hx2 <;> nlinarith

private lemma bumpTest_eq_on_Icc {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 2) :
    bumpTest x = 4 * (x - 1) * (2 - x) := by
  dsimp [bumpTest]
  exact max_eq_right (by nlinarith [hx.1, hx.2])

private lemma bumpTest_continuous : Continuous bumpTest :=
  continuous_const.max ((continuous_const.mul (continuous_id.sub continuous_const)).mul
    (continuous_const.sub continuous_id))

private def oscTestFun (n : ℕ) : C_c(RPlus, ℝ) where
  toFun y :=
    let u := (RPlus.invToReal y : ℝ)
    let x := (max u (4⁻¹ : ℝ))⁻¹
    bumpTest x * Real.cos ((n : ℝ) * x)
  continuous_toFun := by
    have hu : Continuous fun y : RPlus ↦ (RPlus.invToReal y : ℝ) :=
      continuous_subtype_val.comp RPlus.invToRealEquiv.continuous
    have hx : Continuous fun y : RPlus ↦ (max (RPlus.invToReal y : ℝ) (4⁻¹ : ℝ))⁻¹ :=
      (hu.max continuous_const).inv₀ fun y ↦ (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'
    exact (bumpTest_continuous.comp hx).mul (Real.continuous_cos.comp (continuous_const.mul hx))
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact (RPlus.isCompact_tailSet zero_lt_one) ?_
    intro y hy
    by_contra hnot
    have hval_lt : (y.val : ℝ≥0∞) < 1 := by
      rw [RPlus.mem_tailSet, ENNReal.ofReal_one] at hnot
      exact lt_of_not_ge hnot
    have hinv_gt : 1 < (RPlus.invToReal y : ℝ) := by
      have hne_top : y.val⁻¹ ≠ ⊤ := (ENNReal.inv_lt_top.mpr y.pos).ne
      have h_inv : 1 < y.val⁻¹ := (ENNReal.one_lt_inv).mpr hval_lt
      change 1 < y.val⁻¹.toReal
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hne_top).mpr h_inv
    have hmax : max (RPlus.invToReal y : ℝ) (4⁻¹ : ℝ) = (RPlus.invToReal y : ℝ) :=
      max_eq_left (by linarith)
    have hx_lt : (max (RPlus.invToReal y : ℝ) (4⁻¹ : ℝ))⁻¹ < 1 := by
      rw [hmax]; exact inv_lt_one_of_one_lt₀ hinv_gt
    have hb0 : bumpTest (max (RPlus.invToReal y : ℝ) (4⁻¹ : ℝ))⁻¹ = 0 :=
      bumpTest_eq_zero_of_notMem fun hm ↦ not_lt_of_ge hm.1 hx_lt
    exact hy (by simp [hb0])

private lemma oscTestFun_tsupport (n : ℕ) :
    tsupport (oscTestFun n) ⊆ RPlus.tailSet 1 zero_lt_one := by
  refine (RPlus.isClosed_tailSet zero_lt_one).closure_subset_iff.mpr ?_
  intro y hy
  by_contra hnot
  have hval_lt : (y.val : ℝ≥0∞) < 1 := by
    rw [RPlus.mem_tailSet, ENNReal.ofReal_one] at hnot
    exact lt_of_not_ge hnot
  have hinv_gt : 1 < (RPlus.invToReal y : ℝ) := by
    have hne_top : y.val⁻¹ ≠ ⊤ := (ENNReal.inv_lt_top.mpr y.pos).ne
    have h_inv : 1 < y.val⁻¹ := (ENNReal.one_lt_inv).mpr hval_lt
    change 1 < y.val⁻¹.toReal
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hne_top).mpr h_inv
  have hmax : max (RPlus.invToReal y : ℝ) (4⁻¹ : ℝ) = (RPlus.invToReal y : ℝ) :=
    max_eq_left (by linarith)
  have hx_lt : (max (RPlus.invToReal y : ℝ) (4⁻¹ : ℝ))⁻¹ < 1 := by
    rw [hmax]; exact inv_lt_one_of_one_lt₀ hinv_gt
  have hb0 : bumpTest (max (RPlus.invToReal y : ℝ) (4⁻¹ : ℝ))⁻¹ = 0 :=
    bumpTest_eq_zero_of_notMem fun hm ↦ not_lt_of_ge hm.1 hx_lt
  exact hy (by simp [oscTestFun, hb0])

private lemma oscTestFun_bound (n : ℕ) (y : RPlus) : |oscTestFun n y| ≤ 1 := by
  change |bumpTest _ * Real.cos _| ≤ 1
  rw [abs_mul, abs_of_nonneg (bumpTest_nonneg _)]
  exact (mul_le_mul (bumpTest_le_one _) (Real.abs_cos_le_one _)
    (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

private lemma oscTestFun_toRPlus (n : ℕ) (x : ℝ) :
    oscTestFun n (toRPlus x) = bumpTest x * Real.cos ((n : ℝ) * x) := by
  change bumpTest (max (RPlus.invToReal (toRPlus x) : ℝ) (4⁻¹ : ℝ))⁻¹ *
      Real.cos ((n : ℝ) * (max (RPlus.invToReal (toRPlus x) : ℝ) (4⁻¹ : ℝ))⁻¹) =
    bumpTest x * Real.cos ((n : ℝ) * x)
  by_cases hx0 : 0 < x
  · rw [toRPlus_of_pos hx0, RPlus.invToReal_ofReal]
    by_cases hx_mem : x ∈ Set.Icc (1 : ℝ) 2
    · have hinv_ge : (4⁻¹ : ℝ) ≤ x⁻¹ := by
        have h1 : x⁻¹ ≥ (2 : ℝ)⁻¹ := inv_anti₀ hx0 hx_mem.2
        linarith
      rw [max_eq_left hinv_ge, inv_inv]
    · have hx_not : (max x⁻¹ (4⁻¹ : ℝ))⁻¹ ∉ Set.Icc (1 : ℝ) 2 := by
        intro hm
        have hm_pos : 0 < (max x⁻¹ (4⁻¹ : ℝ))⁻¹ := lt_of_lt_of_le zero_lt_one hm.1
        have hm_inv : (2⁻¹ : ℝ) ≤ max x⁻¹ (4⁻¹ : ℝ) ∧ max x⁻¹ (4⁻¹ : ℝ) ≤ 1 := by
          constructor
          · simpa using inv_anti₀ hm_pos hm.2
          · simpa using inv_anti₀ zero_lt_one hm.1
        have hmax_eq : max x⁻¹ (4⁻¹ : ℝ) = x⁻¹ := by
          by_contra hne
          have h1 : x⁻¹ < (4⁻¹ : ℝ) := lt_of_not_ge fun h ↦ hne (max_eq_left h)
          rw [max_eq_right h1.le] at hm_inv
          linarith
        rw [hmax_eq, inv_inv] at hm
        exact hx_mem hm
      rw [bumpTest_eq_zero_of_notMem hx_not, bumpTest_eq_zero_of_notMem hx_mem, zero_mul, zero_mul]
  · rw [toRPlus_of_nonpos (not_lt.mp hx0), RPlus.invToReal_top]
    have hzero : ((⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) : ℝ) = 0 := rfl
    rw [hzero]
    have h_eq4 : (max (0 : ℝ) (4⁻¹ : ℝ))⁻¹ = 4 := by norm_num
    have hnot1 : (4 : ℝ) ∉ Set.Icc (1 : ℝ) 2 := by norm_num
    have hnot2 : x ∉ Set.Icc (1 : ℝ) 2 := fun h ↦ hx0 (lt_of_lt_of_le zero_lt_one h.1)
    rw [h_eq4, bumpTest_eq_zero_of_notMem hnot1, bumpTest_eq_zero_of_notMem hnot2, zero_mul,
      zero_mul]

private lemma ex_scaled_integral (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) * ∫ y, oscTestFun n y ∂(rescaledSeq exProdMeasure exVar (fun _ ↦ 1) 1 n ⟨0, by omega⟩) =
      ∫ y in (1 : ℝ)..2,
        y ^ (-2 : ℝ) * (1 + (4⁻¹ : ℝ) * Real.cos ((n : ℝ) * y)) *
          bumpTest y * Real.cos ((n : ℝ) * y) := by
  have hn_pos : 0 < n := by omega
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hrpow : (rowSum (arrayWeights (fun _ : ℕ ↦ (1 : ℝ))) n) ^ (-(1 / (1 : ℝ))) =
      (n : ℝ)⁻¹ := by
    rw [rowSum_ones, div_one, Real.rpow_neg_one]
  have hmeas_mul : Measurable fun x : ℝ ↦ toRPlus ((n : ℝ)⁻¹ * x) :=
    measurable_toRPlus.comp (measurable_const.mul measurable_id)
  have hmap_eq : rescaledSeq exProdMeasure exVar (fun _ ↦ 1) 1 n ⟨0, hn_pos⟩ =
      exMeasure.map (fun x : ℝ ↦ toRPlus ((n : ℝ)⁻¹ * x)) := by
    rw [rescaledSeq_apply]
    have hfn : rescaledRPlusSeq exVar (fun _ ↦ 1) 1 n ⟨0, hn_pos⟩ =
        (fun x : ℝ ↦ toRPlus ((n : ℝ)⁻¹ * x)) ∘ exVar 0 := by
      ext ω
      simp only [rescaledRPlusSeq_apply, Function.comp_apply, exVar]
      rw [hrpow]
    rw [hfn, ← Measure.map_map hmeas_mul (exVar_measurable 0), exVar_map 0]
  rw [hmap_eq, integral_map hmeas_mul.aemeasurable
    (f := fun y : RPlus ↦ oscTestFun n y) (oscTestFun n).continuous.aestronglyMeasurable]
  rw [exMeasure, TauCeti.Probability.integral_withDensity_ofReal
    exDens_measurable.aemeasurable (ae_of_all _ exDens_nonneg)]
  have h_id (x : ℝ) :
      exDens x * oscTestFun n (toRPlus ((n : ℝ)⁻¹ * x)) =
        exDens x * (bumpTest (x / (n : ℝ)) * Real.cos x) := by
    rw [oscTestFun_toRPlus]
    have hdiv : (n : ℝ)⁻¹ * x = x / (n : ℝ) := by ring
    have hmul : (n : ℝ) * (x / (n : ℝ)) = x := mul_div_cancel₀ x hn_posR.ne'
    rw [hdiv, hmul]
  have h_eq_integrand :
      (fun x : ℝ ↦ exDens x • oscTestFun n (toRPlus ((n : ℝ)⁻¹ * x))) =
        fun x : ℝ ↦ exDens x * (bumpTest (x / (n : ℝ)) * Real.cos x) := by
    ext x; simp only [smul_eq_mul]; exact h_id x
  rw [h_eq_integrand]
  let g : ℝ → ℝ := fun x ↦ exDens x * (bumpTest (x / (n : ℝ)) * Real.cos x)
  have hcomp := MeasureTheory.Measure.integral_comp_mul_left g (n : ℝ)
  rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hn_posR)] at hcomp
  have hg_scale : ∫ x : ℝ, g x = (n : ℝ) * ∫ y : ℝ, g ((n : ℝ) * y) := by
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hn_posR.ne', one_mul]
  have h_prod : (n : ℝ) * ∫ x : ℝ, g x =
      ∫ y : ℝ, (n : ℝ) ^ 2 * exDens ((n : ℝ) * y) * (bumpTest y * Real.cos ((n : ℝ) * y)) := by
    rw [hg_scale, ← mul_assoc, ← sq, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp [g]
    rw [mul_div_cancel_left₀ y hn_posR.ne']
    ring
  change (n : ℝ) * ∫ x : ℝ, g x = _
  rw [h_prod]
  have h_compl_zero : ∀ y ∉ Set.Icc (1 : ℝ) 2,
      (n : ℝ) ^ 2 * exDens ((n : ℝ) * y) * (bumpTest y * Real.cos ((n : ℝ) * y)) = 0 := by
    intro y hy
    rw [bumpTest_eq_zero_of_notMem hy, zero_mul, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h_compl_zero, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hy
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
  have hny_ge2 : 2 ≤ (n : ℝ) * y := by
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [hy.1]
  have hex_eq : exDens ((n : ℝ) * y) = tailDens ((n : ℝ) * y) := by
    dsimp [exDens]
    rw [ite_eq_right (not_le.mpr (lt_of_lt_of_le (by norm_num) hny_ge2)),
      ite_eq_right (not_lt.mpr hny_ge2)]
  rw [hex_eq]
  dsimp [tailDens]
  have hrpow_mul : ((n : ℝ) * y) ^ (-2 : ℝ) = (n : ℝ) ^ (-2 : ℝ) * y ^ (-2 : ℝ) :=
    Real.mul_rpow hn_posR.le hy_pos.le
  have hrpow_cancel : (n : ℝ) ^ 2 * (n : ℝ) ^ (-2 : ℝ) = 1 := by
    rw [Real.rpow_neg hn_posR.le]
    have h2 : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 := Real.rpow_two (n : ℝ)
    rw [h2]
    exact mul_inv_cancel₀ (pow_ne_zero 2 hn_posR.ne')
  calc (n : ℝ) ^ 2 * (((n : ℝ) * y) ^ (-2 : ℝ) * (1 + 4⁻¹ * Real.cos ((n : ℝ) * y))) *
        (bumpTest y * Real.cos ((n : ℝ) * y))
      = ((n : ℝ) ^ 2 * (n : ℝ) ^ (-2 : ℝ)) * y ^ (-2 : ℝ) *
          (1 + 4⁻¹ * Real.cos ((n : ℝ) * y)) * (bumpTest y * Real.cos ((n : ℝ) * y)) := by
        rw [hrpow_mul]; ring
    _ = y ^ (-2 : ℝ) * (1 + 4⁻¹ * Real.cos ((n : ℝ) * y)) *
          bumpTest y * Real.cos ((n : ℝ) * y) := by
        rw [hrpow_cancel]; ring

private lemma pareto_test_integral (n : ℕ) :
    ∫ y, oscTestFun n y ∂(paretoIntensityMeasure 1 zero_lt_one : Measure RPlus) =
      ∫ y in (1 : ℝ)..2, y ^ (-2 : ℝ) * bumpTest y * Real.cos ((n : ℝ) * y) := by
  change ∫ y : RPlus, oscTestFun n y ∂((paretoBaseMeasure 1).map toRPlus) = _
  rw [integral_map measurable_toRPlus.aemeasurable
    (f := fun y : RPlus ↦ oscTestFun n y) (oscTestFun n).continuous.aestronglyMeasurable]
  change ∫ x, oscTestFun n (toRPlus x) ∂(volume.withDensity (paretoDensity 1)) = _
  let pd : ℝ → ℝ := fun x ↦ if 0 < x then x ^ (-2 : ℝ) else 0
  have hpd_eq : paretoDensity 1 = fun x ↦ ENNReal.ofReal (pd x) := by
    ext x
    change (Set.Ioi (0 : ℝ)).indicator (fun y ↦ ENNReal.ofReal (1 * y ^ (-(1 : ℝ) - 1))) x = _
    by_cases hx : 0 < x
    · simp only [Set.mem_Ioi, hx, indicator_of_mem, one_mul, pd, ↓reduceIte]
      norm_num
    · simp only [Set.mem_Ioi, hx, not_false_eq_true, indicator_of_notMem, pd, ↓reduceIte,
        ENNReal.ofReal_zero]
  have hpd_meas : Measurable pd :=
    (measurable_id.pow_const (-2 : ℝ)).ite measurableSet_Ioi measurable_const
  have hpd_nn : ∀ x, 0 ≤ pd x := fun x ↦ by
    dsimp [pd]; split_ifs with hx
    · exact Real.rpow_nonneg hx.le _
    · exact le_rfl
  rw [hpd_eq, TauCeti.Probability.integral_withDensity_ofReal
    hpd_meas.aemeasurable (ae_of_all _ hpd_nn)]
  have hcongr : (fun x : ℝ ↦ pd x • oscTestFun n (toRPlus x)) =
      fun x : ℝ ↦ pd x * (bumpTest x * Real.cos ((n : ℝ) * x)) := by
    ext x; rw [smul_eq_mul, oscTestFun_toRPlus]
  rw [hcongr]
  have h_compl_zero : ∀ x ∉ Set.Icc (1 : ℝ) 2,
      pd x * (bumpTest x * Real.cos ((n : ℝ) * x)) = 0 := by
    intro x hx
    rw [bumpTest_eq_zero_of_notMem hx, zero_mul, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h_compl_zero, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hy
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
  dsimp [pd]
  rw [ite_eq_left hy_pos]
  ring

private lemma abs_scaled_sub_pareto_ge {n : ℕ} (hn : 512 ≤ n) :
    (1 / 512 : ℝ) ≤
      |(rowSum (arrayWeights (fun _ : ℕ ↦ (1 : ℝ))) n / 1) *
        ∫ y, oscTestFun n y ∂(rescaledSeq exProdMeasure exVar (fun _ ↦ 1) 1 n ⟨0, by omega⟩) -
        ∫ y, oscTestFun n y ∂(paretoIntensityMeasure 1 zero_lt_one : Measure RPlus)| := by
  have hn2 : 2 ≤ n := by omega
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [rowSum_ones, div_one, ex_scaled_integral n hn2, pareto_test_integral n]
  let f₁ : ℝ → ℝ := fun y ↦ y ^ (-2 : ℝ) * bumpTest y * Real.cos ((n : ℝ) * y)
  let f₂ : ℝ → ℝ := fun y ↦ (4⁻¹ : ℝ) * (y ^ (-2 : ℝ) * bumpTest y * (Real.cos ((n : ℝ) * y)) ^ 2)
  have hf₁_cont : ContinuousOn f₁ (Set.uIcc (1 : ℝ) 2) := by
    have hr : ContinuousOn (fun y : ℝ ↦ y ^ (-2 : ℝ)) (Set.Icc 1 2) :=
      continuousOn_id.rpow_const fun y hy ↦ Or.inl (lt_of_lt_of_le zero_lt_one hy.1).ne'
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    exact (hr.mul bumpTest_continuous.continuousOn).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  have hf₂_cont : ContinuousOn f₂ (Set.uIcc (1 : ℝ) 2) := by
    have hr : ContinuousOn (fun y : ℝ ↦ y ^ (-2 : ℝ)) (Set.Icc 1 2) :=
      continuousOn_id.rpow_const fun y hy ↦ Or.inl (lt_of_lt_of_le zero_lt_one hy.1).ne'
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    exact continuousOn_const.mul ((hr.mul bumpTest_continuous.continuousOn).mul
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).continuousOn)
  have hf₁_int : IntervalIntegrable f₁ volume 1 2 := hf₁_cont.intervalIntegrable
  have hf₂_int : IntervalIntegrable f₂ volume 1 2 := hf₂_cont.intervalIntegrable
  have hsum_fn : (fun y : ℝ ↦
      y ^ (-2 : ℝ) * (1 + (4⁻¹ : ℝ) * Real.cos ((n : ℝ) * y)) *
        bumpTest y * Real.cos ((n : ℝ) * y)) =
      fun y ↦ f₁ y + f₂ y := by
    ext y; dsimp [f₁, f₂]; ring
  rw [hsum_fn, intervalIntegral.integral_add hf₁_int hf₂_int, add_sub_cancel_left]
  let g : ℝ → ℝ := fun y ↦ -4 + 12 * y ^ (-1 : ℝ) - 8 * y ^ (-2 : ℝ)
  have hg_eq : ∀ y ∈ Set.Icc (1 : ℝ) 2, y ^ (-2 : ℝ) * bumpTest y = g y := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
    rw [bumpTest_eq_on_Icc hy]
    dsimp [g]
    have hr1 : y ^ (-1 : ℝ) = y⁻¹ := Real.rpow_neg_one y
    have hr2 : y ^ (-2 : ℝ) = (y ^ 2)⁻¹ := by rw [Real.rpow_neg hy_pos.le]; norm_num
    rw [hr1, hr2]
    field_simp [hy_pos.ne']
    ring
  have hcos_sq (θ : ℝ) : (Real.cos θ) ^ 2 = 2⁻¹ + 2⁻¹ * Real.cos (2 * θ) := by
    have h1 := Real.cos_sq_add_sin_sq (x := θ)
    have h2 : Real.cos (2 * θ) = Real.cos θ * Real.cos θ - Real.sin θ * Real.sin θ := by
      rw [two_mul, Real.cos_add]
    linarith
  let g₁ : ℝ → ℝ := fun y ↦ (8⁻¹ : ℝ) * g y
  let g₂ : ℝ → ℝ := fun y ↦ (8⁻¹ : ℝ) * (g y * Real.cos (2 * (n : ℝ) * y))
  have hg_cont : ContinuousOn g (Set.Icc (1 : ℝ) 2) := by
    have hr1 : ContinuousOn (fun y : ℝ ↦ y ^ (-1 : ℝ)) (Set.Icc 1 2) :=
      continuousOn_id.rpow_const fun y hy ↦ Or.inl (lt_of_lt_of_le zero_lt_one hy.1).ne'
    have hr2 : ContinuousOn (fun y : ℝ ↦ y ^ (-2 : ℝ)) (Set.Icc 1 2) :=
      continuousOn_id.rpow_const fun y hy ↦ Or.inl (lt_of_lt_of_le zero_lt_one hy.1).ne'
    exact (continuousOn_const.add (continuousOn_const.mul hr1)).sub (continuousOn_const.mul hr2)
  have hg₁_int : IntervalIntegrable g₁ volume 1 2 :=
    (continuousOn_const.mul hg_cont).intervalIntegrable_of_Icc (by norm_num)
  have hg₂_int : IntervalIntegrable g₂ volume 1 2 :=
    (continuousOn_const.mul (hg_cont.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).continuousOn)).intervalIntegrable_of_Icc (by norm_num)
  have hf₂_eq : ∫ y in (1 : ℝ)..2, f₂ y = ∫ y in (1 : ℝ)..2, (g₁ y + g₂ y) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hy
    dsimp [f₂, g₁, g₂]
    rw [← hg_eq y hy, hcos_sq ((n : ℝ) * y)]
    have h2n : 2 * ((n : ℝ) * y) = 2 * (n : ℝ) * y := by ring
    rw [h2n]
    ring
  rw [hf₂_eq, intervalIntegral.integral_add hg₁_int hg₂_int]
  have hg₁_ge : (1 / 256 : ℝ) ≤ ∫ y in (1 : ℝ)..2, g₁ y := by
    have hnn_g₁ : 0 ≤ᵐ[volume.restrict (Set.Ioc (1 : ℝ) 2)] g₁ := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
      dsimp [g₁]
      rw [← hg_eq y (Set.Ioc_subset_Icc_self hy)]
      exact mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg
        (lt_of_lt_of_le zero_lt_one hy.1.le).le _) (bumpTest_nonneg y))
    have hsub_mono : ∫ y in (5 / 4 : ℝ)..(7 / 4), g₁ y ≤ ∫ y in (1 : ℝ)..2, g₁ y :=
      intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
        hnn_g₁ hg₁_int
    have hlow : ∫ y in (5 / 4 : ℝ)..(7 / 4), (1 / 128 : ℝ) ≤ ∫ y in (5 / 4 : ℝ)..(7 / 4), g₁ y := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        intervalIntegrable_const (hg₁_int.mono_set (Set.uIcc_subset_uIcc
          (by norm_num) (by norm_num))) fun y hy ↦ ?_
      have hy12 : y ∈ Set.Icc (1 : ℝ) 2 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      dsimp [g₁]
      rw [← hg_eq y hy12, bumpTest_eq_on_Icc hy12]
      have hy_pos : 0 < y := by linarith [hy.1]
      have hy_rpow : (1 / 4 : ℝ) ≤ y ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hy_pos.le, Real.rpow_two]
        have hsq : y ^ 2 ≤ 4 := by nlinarith [hy.2]
        have h1 : (4 : ℝ)⁻¹ ≤ (y ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hy_pos) hsq
        linarith
      have hbump : (1 / 4 : ℝ) ≤ 4 * (y - 1) * (2 - y) := by nlinarith [hy.1, hy.2]
      nlinarith [hy_rpow, hbump]
    have hconst : ∫ y in (5 / 4 : ℝ)..(7 / 4), (1 / 128 : ℝ) = 1 / 256 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    linarith
  have hg₂_abs : |∫ y in (1 : ℝ)..2, g₂ y| ≤ 1 / (n : ℝ) := by
    let g' : ℝ → ℝ := fun y ↦ -12 * y ^ (-2 : ℝ) + 16 * y ^ (-3 : ℝ)
    let v : ℝ → ℝ := fun y ↦ (2 * (n : ℝ))⁻¹ * Real.sin (2 * (n : ℝ) * y)
    let v' : ℝ → ℝ := fun y ↦ Real.cos (2 * (n : ℝ) * y)
    have hu : ∀ y ∈ Set.uIcc (1 : ℝ) 2, HasDerivAt g (g' y) y := by
      intro y hy
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hy
      have hy_ne : y ≠ 0 := (lt_of_lt_of_le zero_lt_one hy.1).ne'
      have hd1 := (Real.hasDerivAt_rpow_const (Or.inl hy_ne) (p := (-1 : ℝ))).const_mul 12
      have hd2 := (Real.hasDerivAt_rpow_const (Or.inl hy_ne) (p := (-2 : ℝ))).const_mul 8
      have hd := ((hasDerivAt_const y (-4 : ℝ)).add hd1).sub hd2
      convert hd using 1
      dsimp [g']; ring_nf
    have hv : ∀ y ∈ Set.uIcc (1 : ℝ) 2, HasDerivAt v (v' y) y := by
      intro y _
      have hd := (Real.hasDerivAt_sin (2 * (n : ℝ) * y)).comp y
        ((hasDerivAt_id y).const_mul (2 * (n : ℝ)))
      have hd' := hd.const_mul (2 * (n : ℝ))⁻¹
      convert hd' using 1
      · rfl
      · dsimp only [v']
        field_simp [hn_posR.ne']
    have hu'_int : IntervalIntegrable g' volume 1 2 := by
      have hc2 : ContinuousOn (fun y : ℝ ↦ y ^ (-2 : ℝ)) (Set.Icc 1 2) :=
        continuousOn_id.rpow_const fun y hy ↦ Or.inl (lt_of_lt_of_le zero_lt_one hy.1).ne'
      have hc3 : ContinuousOn (fun y : ℝ ↦ y ^ (-3 : ℝ)) (Set.Icc 1 2) :=
        continuousOn_id.rpow_const fun y hy ↦ Or.inl (lt_of_lt_of_le zero_lt_one hy.1).ne'
      exact ((continuousOn_const.mul hc2).add (continuousOn_const.mul hc3))
        |>.intervalIntegrable_of_Icc (by norm_num)
    have hv'_int : IntervalIntegrable v' volume 1 2 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 1 2
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
    have hg1_zero : g 1 = 0 := by dsimp [g]; norm_num
    have hg2_zero : g 2 = 0 := by
      dsimp [g]
      have hr1 : (2 : ℝ) ^ (-1 : ℝ) = 2⁻¹ := Real.rpow_neg_one 2
      have hr2 : (2 : ℝ) ^ (-2 : ℝ) = 4⁻¹ := by rw [Real.rpow_neg (by norm_num)]; norm_num
      rw [hr1, hr2]; norm_num
    have h_eq_rem : ∫ y in (1 : ℝ)..2, g y * Real.cos (2 * (n : ℝ) * y) =
        -∫ y in (1 : ℝ)..2, g' y * v y := by
      change ∫ y in (1 : ℝ)..2, g y * v' y = _
      rw [hibp, hg2_zero, hg1_zero, zero_mul, zero_mul, sub_zero, zero_sub]
    have hg₂_eq : ∫ y in (1 : ℝ)..2, g₂ y =
        (8⁻¹ : ℝ) * ∫ y in (1 : ℝ)..2, g y * Real.cos (2 * (n : ℝ) * y) := by
      dsimp [g₂]; rw [← intervalIntegral.integral_const_mul]
    rw [hg₂_eq, h_eq_rem, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8⁻¹)]
    have hrem_le : |∫ y in (1 : ℝ)..2, g' y * v y| ≤ 8 / (n : ℝ) := by
      have hbd_on : ∀ y ∈ Set.Icc (1 : ℝ) 2, ‖g' y * v y‖ ≤ 8 / (n : ℝ) := by
        intro y hy
        have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
        have h2 : y ^ (-2 : ℝ) ≤ 1 := by
          rw [Real.rpow_neg hy_pos.le, Real.rpow_two]
          exact inv_le_one_of_one_le₀ (by nlinarith [hy.1])
        have h3 : y ^ (-3 : ℝ) ≤ 1 := by
          rw [Real.rpow_neg hy_pos.le]
          refine inv_le_one_of_one_le₀ ?_
          exact_mod_cast (by
            have h1 : (1 : ℝ) ≤ y ^ (3 : ℕ) := one_le_pow₀ hy.1
            simpa [Real.rpow_natCast] using h1)
        have h2_nn : 0 ≤ y ^ (-2 : ℝ) := Real.rpow_nonneg hy_pos.le _
        have h3_nn : 0 ≤ y ^ (-3 : ℝ) := Real.rpow_nonneg hy_pos.le _
        have hg'_abs : |g' y| ≤ 16 := by
          dsimp [g']
          rw [abs_le]
          constructor <;> linarith
        have hv_abs : |v y| ≤ (2 * (n : ℝ))⁻¹ := by
          dsimp [v]
          rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
        rw [Real.norm_eq_abs, abs_mul]
        calc |g' y| * |v y| ≤ 16 * (2 * (n : ℝ))⁻¹ :=
              mul_le_mul hg'_abs hv_abs (abs_nonneg _) (by norm_num)
          _ = 8 / (n : ℝ) := by field_simp [hn_posR.ne']; ring
      have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 : ℝ)) (b := 2)
        (C := 8 / (n : ℝ)) (fun y hy ↦ by
          rw [Set.uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hy
          exact hbd_on y (Set.Ioc_subset_Icc_self hy))
      rw [Real.norm_eq_abs, show |(2 : ℝ) - 1| = 1 from by norm_num, mul_one] at hnorm_le
      exact hnorm_le
    calc (8⁻¹ : ℝ) * |∫ y in (1 : ℝ)..2, g' y * v y|
        ≤ (8⁻¹ : ℝ) * (8 / (n : ℝ)) := mul_le_mul_of_nonneg_left hrem_le (by norm_num)
      _ = 1 / (n : ℝ) := by field_simp [hn_posR.ne']
  have hn_inv : 1 / (n : ℝ) ≤ 1 / 512 := by
    refine one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  have hpos_sum : 1 / 512 ≤ (∫ y in (1 : ℝ)..2, g₁ y) + ∫ y in (1 : ℝ)..2, g₂ y := by
    have h1 := (abs_le.mp hg₂_abs).1
    linarith
  exact hpos_sum.trans (le_abs_self _)

private lemma osc_uniformVagueError_ge {n : ℕ} (hn : 512 ≤ n) :
    (1 / 512 : ℝ) ≤
      uniformVagueError (arrayWeights (fun _ ↦ 1)) (rescaledSeq exProdMeasure exVar (fun _ ↦ 1) 1)
        (paretoIntensityMeasure 1 zero_lt_one) 1 zero_lt_one n := by
  have hn_pos : 0 < n := by omega
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let c : (m : ℕ) → Fin m → ℝ := arrayWeights (fun _ ↦ 1)
  let P : (m : ℕ) → Fin m → Measure RPlus := rescaledSeq exProdMeasure exVar (fun _ ↦ 1) 1
  let γ := paretoIntensityMeasure 1 zero_lt_one
  let err (f : C_c(RPlus, ℝ)) (hf : tsupport f ⊆ RPlus.tailSet 1 zero_lt_one ∧ ∀ x, |f x| ≤ 1)
      (j : Fin n) : ℝ :=
    |(rowSum c n / c n j) * ∫ x, f x ∂(P n j) - ∫ x, f x ∂(γ : Measure RPlus)|
  have herr_ub (f : C_c(RPlus, ℝ))
      (hf : tsupport f ⊆ RPlus.tailSet 1 zero_lt_one ∧ ∀ x, |f x| ≤ 1) (j : Fin n) :
      err f hf j ≤ (n : ℝ) + 1 := by
    dsimp only [err, c, P, γ]
    have : IsProbabilityMeasure (rescaledSeq exProdMeasure exVar (fun _ ↦ 1) 1 n j) :=
      @isProbabilityMeasure_rescaledSeq _ _ exProdMeasure exProdMeasure_prob exVar
        exVar_measurable (fun _ ↦ 1) 1 n j
    have h_ratio :
        rowSum (arrayWeights (fun _ ↦ 1)) n / arrayWeights (fun _ ↦ 1) n j = (n : ℝ) := by
      rw [rowSum_ones, arrayWeights_apply, div_one]
    have hf_int_P : |∫ x, f x ∂(rescaledSeq exProdMeasure exVar (fun _ ↦ 1) 1 n j)| ≤ 1 := by
      have hf_int : Integrable f (rescaledSeq exProdMeasure exVar (fun _ ↦ 1) 1 n j) :=
        f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
      calc |∫ x, f x ∂(rescaledSeq exProdMeasure exVar (fun _ ↦ 1) 1 n j)|
          ≤ ∫ x, |f x| ∂(rescaledSeq exProdMeasure exVar (fun _ ↦ 1) 1 n j) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ : RPlus, (1 : ℝ) ∂(rescaledSeq exProdMeasure exVar (fun _ ↦ 1) 1 n j) :=
            integral_mono hf_int.abs (integrable_const _) hf.2
        _ = 1 :=
            (integral_const (1 : ℝ)).trans
              (by rw [smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one])
    have hf_int_γ : |∫ x, f x ∂(paretoIntensityMeasure 1 zero_lt_one : Measure RPlus)| ≤ 1 := by
      have : IsLocallyFiniteMeasure (paretoIntensityMeasure 1 zero_lt_one : Measure RPlus) :=
        (paretoIntensityMeasure 1 zero_lt_one).prop
      have hf_int : Integrable f (paretoIntensityMeasure 1 zero_lt_one : Measure RPlus) :=
        f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
      have hind_int : Integrable ((RPlus.tailSet 1 zero_lt_one).indicator (fun _ ↦ (1 : ℝ)))
          (paretoIntensityMeasure 1 zero_lt_one : Measure RPlus) :=
        (integrable_indicator_iff (RPlus.measurableSet_tailSet zero_lt_one)).mpr
          (integrableOn_const (hs := (RPlus.isCompact_tailSet zero_lt_one).measure_lt_top.ne))
      have h_le : ∀ x, |f x| ≤ (RPlus.tailSet 1 zero_lt_one).indicator (fun _ ↦ (1 : ℝ)) x := by
        intro x
        by_cases hx : x ∈ RPlus.tailSet 1 zero_lt_one
        · rw [Set.indicator_of_mem hx]; exact hf.2 x
        · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hf.1 hm),
            abs_zero]
      calc |∫ x, f x ∂(paretoIntensityMeasure 1 zero_lt_one : Measure RPlus)|
          ≤ ∫ x, |f x| ∂(paretoIntensityMeasure 1 zero_lt_one : Measure RPlus) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x, (RPlus.tailSet 1 zero_lt_one).indicator (fun _ ↦ (1 : ℝ)) x
              ∂(paretoIntensityMeasure 1 zero_lt_one : Measure RPlus) :=
            integral_mono hf_int.abs hind_int h_le
        _ = (paretoIntensityMeasure 1 zero_lt_one : Measure RPlus).real
              (RPlus.tailSet 1 zero_lt_one) := by
            rw [integral_indicator_const (1 : ℝ) (RPlus.measurableSet_tailSet zero_lt_one),
              smul_eq_mul, mul_one]
        _ = 1 := by
            rw [paretoIntensityMeasure_real_tailSet zero_lt_one zero_lt_one, Real.one_rpow]
    rw [h_ratio]
    have htri : |(n : ℝ) * ∫ x, f x ∂(rescaledSeq exProdMeasure exVar (fun _ ↦ 1) 1 n j) -
        ∫ x, f x ∂(paretoIntensityMeasure 1 zero_lt_one : Measure RPlus)| ≤
        |(n : ℝ) * ∫ x, f x ∂(rescaledSeq exProdMeasure exVar (fun _ ↦ 1) 1 n j)| +
        |∫ x, f x ∂(paretoIntensityMeasure 1 zero_lt_one : Measure RPlus)| :=
      abs_sub _ _
    have h1 :
        |(n : ℝ) * ∫ x, f x ∂(rescaledSeq exProdMeasure exVar (fun _ ↦ 1) 1 n j)| ≤ (n : ℝ) := by
      rw [abs_mul, abs_of_pos hn_posR]
      exact mul_le_of_le_one_right (Nat.cast_nonneg n) hf_int_P
    linarith [h1, hf_int_γ]
  have houter_ub (f : C_c(RPlus, ℝ)) :
      (⨆ (hf : tsupport f ⊆ RPlus.tailSet 1 zero_lt_one ∧ ∀ x, |f x| ≤ 1),
        ⨆ j : Fin n, err f hf j) ≤ (n : ℝ) + 1 := by
    by_cases hf : tsupport f ⊆ RPlus.tailSet 1 zero_lt_one ∧ ∀ x, |f x| ≤ 1
    · have : Nonempty (tsupport f ⊆ RPlus.tailSet 1 zero_lt_one ∧ ∀ x, |f x| ≤ 1) := ⟨hf⟩
      have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
      exact ciSup_le fun h ↦ ciSup_le fun j ↦ herr_ub f h j
    · have : IsEmpty (tsupport f ⊆ RPlus.tailSet 1 zero_lt_one ∧ ∀ x, |f x| ≤ 1) := ⟨hf⟩
      rw [Real.iSup_of_isEmpty]; positivity
  have hbdd_outer : BddAbove (Set.range fun f : C_c(RPlus, ℝ) ↦
      ⨆ (hf : tsupport f ⊆ RPlus.tailSet 1 zero_lt_one ∧ ∀ x, |f x| ≤ 1),
        ⨆ j : Fin n, err f hf j) :=
    ⟨(n : ℝ) + 1, fun _ ⟨f, hf⟩ ↦ hf ▸ houter_ub f⟩
  have h_test_cond : tsupport (oscTestFun n) ⊆ RPlus.tailSet 1 zero_lt_one ∧
      ∀ x, |oscTestFun n x| ≤ 1 :=
    ⟨oscTestFun_tsupport n, oscTestFun_bound n⟩
  have h_diff := abs_scaled_sub_pareto_ge hn
  have heq_j0 : |(rowSum c n / 1) * ∫ y, oscTestFun n y ∂(P n ⟨0, hn_pos⟩) -
      ∫ y, oscTestFun n y ∂(γ : Measure RPlus)| =
      err (oscTestFun n) h_test_cond ⟨0, hn_pos⟩ := by
    dsimp only [err, c]
    rw [arrayWeights_apply]
  have h_j0_le : err (oscTestFun n) h_test_cond ⟨0, hn_pos⟩ ≤
      ⨆ j : Fin n, err (oscTestFun n) h_test_cond j :=
    le_ciSup (Finite.bddAbove_range (fun j : Fin n ↦ err (oscTestFun n) h_test_cond j))
      ⟨0, hn_pos⟩
  have h_prop_le : (⨆ j : Fin n, err (oscTestFun n) h_test_cond j) ≤
      ⨆ (hf : tsupport (oscTestFun n) ⊆ RPlus.tailSet 1 zero_lt_one ∧ ∀ x, |oscTestFun n x| ≤ 1),
        ⨆ j : Fin n, err (oscTestFun n) hf j := by
    have : Nonempty (tsupport (oscTestFun n) ⊆ RPlus.tailSet 1 zero_lt_one ∧
        ∀ x, |oscTestFun n x| ≤ 1) := ⟨h_test_cond⟩
    exact le_ciSup
      (Finite.bddAbove_range fun hf ↦ ⨆ j : Fin n, err (oscTestFun n) hf j)
      h_test_cond
  have h_outer_le : (⨆ (hf : tsupport (oscTestFun n) ⊆ RPlus.tailSet 1 zero_lt_one ∧
      ∀ x, |oscTestFun n x| ≤ 1), ⨆ j : Fin n, err (oscTestFun n) hf j) ≤
      uniformVagueError (arrayWeights (fun _ ↦ 1)) (rescaledSeq exProdMeasure exVar (fun _ ↦ 1) 1)
        (paretoIntensityMeasure 1 zero_lt_one) 1 zero_lt_one n :=
    le_ciSup hbdd_outer (oscTestFun n)
  exact h_diff.trans (heq_j0.le.trans (h_j0_le.trans (h_prop_le.trans h_outer_le)))

/-- **Counterexample showing $\mathbf{H_1} \wedge \mathbf{H_3}$ does not imply `\eqref{h2.2}`**
(`main.tex:246-251, 484-496`): taking unit weights $c_j = 1$,
limit measure `lebesgueUnit` on `[0, 1]`, and i.i.d. random variables $(X_j)$ with strictly
increasing continuous distribution having density
$p_0(x) = x^{-2}(1 + \frac{1}{4}\cos x)$ on $[2, \infty)$, both $\mathbf{H_1}$ and
$\mathbf{H_3}$ (with $r(x) = x^{-1}$, $\alpha = 1$) hold, yet $\Delta_n(1) \ge \frac{1}{512}$
for all $n \ge 512$, so `\eqref{h2.2}` (`Tendsto (uniformVagueError ... 1 zero_lt_one) atTop
(𝓝 0)`) and `ConditionH2` both fail. -/
theorem exists_conditionH1_conditionH3_not_tendsto_uniformVagueError :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ) (_ : ∀ k, Measurable (X k)) (_ : iIndepFun X P)
      (c : ℕ → ℝ) (hc : ∀ k, 0 < c k) (μ : ProbabilityMeasure I) (δ : ℕ → ℝ → ℝ),
      NullSingletonClass (μ : Measure I) ∧
      ConditionH1 (arrayWeights c) (arrayWeights_pos hc) μ ∧
      (∀ k, StrictMonoOn (cdfSeq P X k) (Set.Ici 0)) ∧
      (∀ k, ContinuousOn (cdfSeq P X k) (Set.Ioi 0)) ∧
      ConditionH3 P X c (fun x ↦ x ^ (-1 : ℝ)) δ ∧
      ¬ Tendsto (uniformVagueError (arrayWeights c) (rescaledSeq P X c 1)
        (paretoIntensityMeasure 1 zero_lt_one) 1 zero_lt_one) atTop (𝓝 0) ∧
      ¬ @ConditionH2 (arrayWeights c) (rescaledSeq P X c 1)
        (fun n j ↦ by
          have : IsProbabilityMeasure (rescaledSeq P X c 1 n j) :=
            isProbabilityMeasure_rescaledSeq P ‹∀ k, Measurable (X k)› c 1 n j
          infer_instance)
        (paretoIntensityMeasure 1 zero_lt_one) := by
  have : IsProbabilityMeasure exProdMeasure := exProdMeasure_prob
  refine ⟨exSpace, inferInstance, exProdMeasure, exProdMeasure_prob, exVar, exVar_measurable,
    exVar_indep, (fun _ ↦ 1), (fun _ ↦ zero_lt_one), lebesgueUnit, exDelta,
    lebesgueUnit_nullSingleton, conditionH1_ones, exVar_cdf_strictMono,
    fun k ↦ (exVar_cdf_continuous k).continuousOn, exVar_conditionH3, ?_, ?_⟩
  · intro htend
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (htend.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 512))
    have hge := osc_uniformVagueError_ge (n := max N 512) (le_max_right N 512)
    have hlt := hN (max N 512) (le_max_left N 512)
    linarith
  · intro hH2
    obtain ⟨_, _, _, hunif⟩ := hH2
    have htend := hunif 1 zero_lt_one
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (htend.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 512))
    have hge := osc_uniformVagueError_ge (n := max N 512) (le_max_right N 512)
    have hlt := hN (max N 512) (le_max_left N 512)
    linarith

end UniformVagueErratum

end Papers.arxiv_2503_02473

end

end

