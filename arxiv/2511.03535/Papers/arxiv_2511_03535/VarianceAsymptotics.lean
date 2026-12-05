module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "Asymptotics of the maximum
   likelihood estimator of the location parameter of Pearson Type VII distribution",
   arXiv:2511.03535, https://arxiv.org/abs/2511.03535v2, DOI:
   https://doi.org/10.1007/s13171-026-00438-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03535.AsymptoticNormality
public import Papers.arxiv_2511_03535.Integrability

import PaperLib.Probability.LargeDeviations.PetrovBoundedTail
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Variance Asymptotics of the Pearson Type VII Location MLE

Formalizes Section 7 and Theorem 1.6 of Okamura's paper
on the location maximum likelihood estimator of the Pearson Type VII distribution: the truncated
quadratic CLT and Gaussian second-moment limit (`eq:AE-1st`), the layer-cake tail integral
identity (`eq:integral-AE-diff`), the quantitative Bahadur tail bound (`eq:BH-quantitative`), the
three-regime tail estimates (`eq:1st-integral-estimate`, `eq:2nd-integral-estimate`,
`eq:3rd-integral-estimate`), and convergence of `n * E[(θhat_n - θ)^2]` to `(m + 1) / (m (2m - 1))`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2511_03535

/-! ### 1. Truncated Quadratic Function, CLT Limit, and Gaussian Second Moment -/

section TruncatedQuadratic

/-- Truncated quadratic function `min(x^2, M^2)`. -/
def truncSq (M x : ℝ) : ℝ := min (x ^ 2) (M ^ 2)

theorem truncSq_def (M : ℝ) : truncSq M = fun x ↦ min (x ^ 2) (M ^ 2) := by rfl

@[simp]
theorem truncSq_apply (M x : ℝ) : truncSq M x = min (x ^ 2) (M ^ 2) := by rfl

private lemma truncSq_nonneg (M x : ℝ) : 0 ≤ truncSq M x := by
  rw [truncSq_apply]
  exact le_min (sq_nonneg x) (sq_nonneg M)

private lemma truncSq_le_sq (M x : ℝ) : truncSq M x ≤ x ^ 2 := by
  rw [truncSq_apply]
  exact min_le_left _ _

private lemma truncSq_le_bound_sq (M x : ℝ) : truncSq M x ≤ M ^ 2 := by
  rw [truncSq_apply]
  exact min_le_right _ _

/-- Convergence of the truncated quadratic moment `E[min(n (θhat_n - θ)^2, M^2)]` to the
corresponding truncated Gaussian moment via asymptotic normality. -/
theorem tendsto_integral_truncSq_mle
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m θ : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hMLE : IsLocationMLEFamily m θhat)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m θ 1) (M : ℝ) :
    Tendsto
      (fun n : ℕ ↦ ∫ ω, truncSq M (Real.sqrt (n : ℝ) * (mleEval θhat X n ω - θ)) ∂P)
      atTop
      (𝓝 (∫ x, truncSq M x ∂gaussianReal 0 ⟨asympVar m, (asympVar_pos hm).le⟩)) := by
  have hclt := mle_asymptotic_normality hm hMLE hX hInd hlaw
  let fCont : C(ℝ, ℝ) :=
    ⟨truncSq M, by
      change Continuous (fun x : ℝ ↦ min (x ^ 2) (M ^ 2))
      exact (continuous_pow 2).min continuous_const⟩
  let φ : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound fCont (M ^ 2) fun x y ↦ by
      rw [Real.dist_eq, abs_le]
      have hx0 : 0 ≤ fCont x := truncSq_nonneg M x
      have hy0 : 0 ≤ fCont y := truncSq_nonneg M y
      have hxM : fCont x ≤ M ^ 2 := truncSq_le_bound_sq M x
      have hyM : fCont y ≤ M ^ 2 := truncSq_le_bound_sq M y
      exact ⟨by linarith, by linarith⟩
  have htend := ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hclt.forall_aemeasurable hclt.aemeasurable_limit).mp hclt) φ
  change Tendsto
      (fun n : ℕ ↦ ∫ ω, φ (Real.sqrt (n : ℝ) * (mleEval θhat X n ω - θ)) ∂P)
      atTop (𝓝 (∫ x, φ (id x) ∂gaussianReal 0 ⟨asympVar m, (asympVar_pos hm).le⟩))
  exact htend

/-- Exact second moment of the centered Gaussian distribution with variance `asympVar m`. -/
theorem integral_sq_gaussianReal_asympVar {m : ℝ} (hm : 1 / 2 < m) :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 ⟨asympVar m, (asympVar_pos hm).le⟩ = asympVar m := by
  let v : ℝ≥0 := ⟨asympVar m, (asympVar_pos hm).le⟩
  have hvar := variance_id_gaussianReal (μ := 0) (v := v)
  have hsub := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := v) 2)
  have hmean : ∫ x : ℝ, id x ∂gaussianReal 0 v = 0 := integral_id_gaussianReal
  rw [hvar, hmean, zero_pow two_ne_zero, sub_zero] at hsub
  change (v : ℝ) = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v at hsub
  exact hsub.symm

/-- Convergence of the truncated Gaussian moment `∫ min(x^2, M^2) dN(0, asympVar m)` to
`asympVar m` as `M → ∞`. -/
theorem tendsto_integral_truncSq_gaussian {m : ℝ} (hm : 1 / 2 < m) :
    Tendsto
      (fun M : ℝ ↦ ∫ x, truncSq M x ∂gaussianReal 0 ⟨asympVar m, (asympVar_pos hm).le⟩)
      atTop (𝓝 (asympVar m)) := by
  let v : ℝ≥0 := ⟨asympVar m, (asympVar_pos hm).le⟩
  let μ : Measure ℝ := gaussianReal 0 v
  have hbound_int : Integrable (fun x : ℝ ↦ x ^ 2) μ := by
    simpa using (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := fun M x ↦ truncSq M x) (f := fun x ↦ x ^ 2) (bound := fun x ↦ x ^ 2)
    (Eventually.of_forall fun M ↦ by
      have hcont : Continuous (truncSq M) := by
        change Continuous (fun x : ℝ ↦ min (x ^ 2) (M ^ 2))
        exact (continuous_pow 2).min continuous_const
      exact hcont.aestronglyMeasurable)
    (Eventually.of_forall fun M ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (truncSq_nonneg M x)]
      exact truncSq_le_sq M x)
    hbound_int
    (Eventually.of_forall fun x ↦ by
      have hev : ∀ᶠ M : ℝ in atTop, truncSq M x = x ^ 2 := by
        filter_upwards [eventually_ge_atTop |x|] with M hM
        rw [truncSq_apply, min_eq_left]
        rw [← sq_abs x]
        exact pow_le_pow_left₀ (abs_nonneg x) hM 2
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have heq : ∫ x : ℝ, x ^ 2 ∂μ = asympVar m := integral_sq_gaussianReal_asympVar hm
  rwa [heq] at hlim

end TruncatedQuadratic

/-! ### 2. Layer-Cake Representation for Excess Quadratic Tail Moments -/

section LayerCakeTail

private lemma layercake_excess_sq_unit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) (hY_sq : Integrable (fun ω ↦ (Y ω) ^ 2) P)
    {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ ↦ s * P.real {ω | s < |Y ω|}) (Ioi a) ∧
      ∫ ω, ((Y ω) ^ 2 - truncSq a (Y ω)) ∂P =
        2 * ∫ s in Ioi a, s * P.real {ω | s < |Y ω|} := by
  let g : ℝ → ℝ := Set.indicator (Ioi a) (fun s ↦ 2 * s)
  have hg_meas : Measurable g :=
    (continuous_const.mul continuous_id).measurable.indicator measurableSet_Ioi
  have hg_nn : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ g t :=
    Eventually.of_forall fun t ↦
      Set.indicator_nonneg (fun s hs ↦ by linarith [mem_Ioi.mp hs]) t
  have hg_int : ∀ t > 0, IntervalIntegrable g volume 0 t := by
    intro t ht
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t)) :=
      isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    refine Integrable.of_bound hg_meas.aestronglyMeasurable (2 * t) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs]
    dsimp only [g]
    by_cases hmem : s ∈ Ioi a
    · rw [Set.indicator_of_mem hmem, abs_of_pos (by linarith [mem_Ioi.mp hmem])]
      linarith [hs.2]
    · rw [Set.indicator_of_notMem hmem, abs_zero]
      linarith
  have hpt : ∀ ω, ∫ s in (0 : ℝ)..|Y ω|, g s = (Y ω) ^ 2 - truncSq a (Y ω) := by
    intro ω
    by_cases hle : |Y ω| ≤ a
    · have hzero : ∫ s in (0 : ℝ)..|Y ω|, g s = 0 := by
        rw [intervalIntegral.integral_of_le (abs_nonneg _)]
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        have hnot : s ∉ Ioi a := not_lt.mpr (hs.2.trans hle)
        exact Set.indicator_of_notMem hnot _
      have hsq : (Y ω) ^ 2 ≤ a ^ 2 := by
        rw [← sq_abs (Y ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      rw [hzero, truncSq_apply, min_eq_left hsq, sub_self]
    · push Not at hle
      have hsplit : ∫ s in (0 : ℝ)..|Y ω|, g s =
          (∫ s in (0 : ℝ)..a, g s) + (∫ s in a..|Y ω|, g s) := by
        have h_au : IntervalIntegrable g volume a |Y ω| :=
          (hg_int a ha).symm.trans (hg_int |Y ω| (ha.trans hle))
        exact (intervalIntegral.integral_add_adjacent_intervals (hg_int a ha) h_au).symm
      have hzero : ∫ s in (0 : ℝ)..a, g s = 0 := by
        rw [intervalIntegral.integral_of_le ha.le]
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        exact Set.indicator_of_notMem (not_lt.mpr hs.2) _
      have hpos : ∫ s in a..|Y ω|, g s = (Y ω) ^ 2 - a ^ 2 := by
        have heq : ∫ s in a..|Y ω|, g s = ∫ s in a..|Y ω|, 2 * s := by
          rw [intervalIntegral.integral_of_le hle.le, intervalIntegral.integral_of_le hle.le]
          exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ Set.indicator_of_mem hs.1 _
        rw [heq]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := |Y ω|)
          (f := fun s : ℝ ↦ s ^ 2) (f' := fun s : ℝ ↦ 2 * s)
          (fun s _ ↦ by simpa [pow_one] using hasDerivAt_pow 2 s)
          ((continuous_const.mul continuous_id).intervalIntegrable a |Y ω|)
        rw [hftc, sq_abs]
      have hsq : a ^ 2 ≤ (Y ω) ^ 2 := by
        rw [← sq_abs (Y ω)]
        exact pow_le_pow_left₀ ha.le hle.le 2
      rw [hsplit, hzero, zero_add, hpos, truncSq_apply, min_eq_right hsq]
  have hlc := lintegral_comp_eq_lintegral_meas_lt_mul P
    (Eventually.of_forall fun ω ↦ abs_nonneg (Y ω))
    (continuous_abs.measurable.comp hY).aemeasurable hg_int hg_nn
  simp_rw [hpt] at hlc
  have htrunc_int : Integrable (fun ω ↦ truncSq a (Y ω)) P := by
    have hcont : Continuous (truncSq a) := by
      change Continuous (fun x : ℝ ↦ min (x ^ 2) (a ^ 2))
      exact (continuous_pow 2).min continuous_const
    refine hY_sq.mono' (hcont.measurable.comp hY).aestronglyMeasurable ?_
    refine Eventually.of_forall fun ω ↦ ?_
    simp only [Real.norm_eq_abs, abs_of_nonneg (truncSq_nonneg a (Y ω))]
    exact truncSq_le_sq a (Y ω)
  have hdiff_int : Integrable (fun ω ↦ (Y ω) ^ 2 - truncSq a (Y ω)) P :=
    hY_sq.sub htrunc_int
  have hdiff_nn : 0 ≤ᵐ[P] (fun ω ↦ (Y ω) ^ 2 - truncSq a (Y ω)) :=
    Eventually.of_forall fun ω ↦ sub_nonneg.mpr (truncSq_le_sq a (Y ω))
  have hlhs : ENNReal.ofReal (∫ ω, ((Y ω) ^ 2 - truncSq a (Y ω)) ∂P) =
      ∫⁻ ω, ENNReal.ofReal ((Y ω) ^ 2 - truncSq a (Y ω)) ∂P :=
    ofReal_integral_eq_lintegral_ofReal hdiff_int hdiff_nn
  have hsplit_roi : Ioi (0 : ℝ) = Ioc (0 : ℝ) a ∪ Ioi a := (Ioc_union_Ioi_eq_Ioi ha.le).symm
  have hrhs_eq :
      ∫⁻ s in Ioi (0 : ℝ), P {ω | s < |Y ω|} * ENNReal.ofReal (g s) =
        ∫⁻ s in Ioi a, ENNReal.ofReal (2 * (s * P.real {ω | s < |Y ω|})) := by
    rw [hsplit_roi, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    have hzero_piece :
        ∫⁻ s in Ioc (0 : ℝ) a, P {ω | s < |Y ω|} * ENNReal.ofReal (g s) = 0 := by
      have hcon : ∀ s ∈ Ioc (0 : ℝ) a, P {ω | s < |Y ω|} * ENNReal.ofReal (g s) = 0 := by
        intro s hs
        dsimp only [g]
        rw [Set.indicator_of_notMem (not_lt.mpr hs.2), ENNReal.ofReal_zero, mul_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioc hcon, lintegral_zero]
    rw [hzero_piece, zero_add]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs_pos : 0 < s := ha.trans hs
    dsimp only [g]
    rw [Set.indicator_of_mem hs, ← ENNReal.ofReal_toReal (measure_ne_top P _),
      ← Measure.real_def, ← ENNReal.ofReal_mul measureReal_nonneg]
    congr 1
    ring
  have hanti : Antitone (fun s : ℝ ↦ P.real {ω | s < |Y ω|}) := by
    intro s₁ s₂ h12
    exact measureReal_mono fun ω hω ↦ lt_of_le_of_lt h12 hω
  have hmeas_tail : Measurable (fun s : ℝ ↦ s * P.real {ω | s < |Y ω|}) :=
    measurable_id.mul hanti.measurable
  have h_fin_2 : ∫⁻ s in Ioi a, ENNReal.ofReal (2 * (s * P.real {ω | s < |Y ω|})) < ⊤ := by
    rw [← hrhs_eq, ← hlc, ← hlhs]
    exact ENNReal.ofReal_lt_top
  have h_nn_2 : 0 ≤ᵐ[volume.restrict (Ioi a)]
      (fun s : ℝ ↦ 2 * (s * P.real {ω | s < |Y ω|})) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg (by positivity) (mul_nonneg (ha.trans hs).le measureReal_nonneg)
  have hint_2 : IntegrableOn (fun s : ℝ ↦ 2 * (s * P.real {ω | s < |Y ω|})) (Ioi a) :=
    ⟨(measurable_const.mul hmeas_tail).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal h_nn_2).mpr h_fin_2⟩
  have hint_1 : IntegrableOn (fun s : ℝ ↦ s * P.real {ω | s < |Y ω|}) (Ioi a) :=
    (hint_2.const_mul (2 : ℝ)⁻¹).congr (Eventually.of_forall fun s ↦ by ring)
  have heq_ofReal :
      ENNReal.ofReal (∫ ω, ((Y ω) ^ 2 - truncSq a (Y ω)) ∂P) =
        ENNReal.ofReal (∫ s in Ioi a, 2 * (s * P.real {ω | s < |Y ω|})) := by
    rw [hlhs, hlc, hrhs_eq, ← ofReal_integral_eq_lintegral_ofReal hint_2 h_nn_2]
  have heq_val :
      ∫ ω, ((Y ω) ^ 2 - truncSq a (Y ω)) ∂P =
        ∫ s in Ioi a, 2 * (s * P.real {ω | s < |Y ω|}) :=
    (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun ω ↦ sub_nonneg.mpr (truncSq_le_sq a (Y ω)))
      (setIntegral_nonneg measurableSet_Ioi fun s hs ↦
        mul_nonneg (by positivity) (mul_nonneg (ha.trans hs).le measureReal_nonneg))).mp
      heq_ofReal
  refine ⟨hint_1, ?_⟩
  rwa [integral_const_mul] at heq_val

/-- Integrability of `s ↦ s * P(|Y| > s)` on `(a, ∞)` whenever `Y ∈ L^2(P)` and `a > 0`. -/
theorem integrableOn_mul_measureReal_gt_abs
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) (hY_sq : Integrable (fun ω ↦ (Y ω) ^ 2) P)
    {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ ↦ s * P.real {ω | s < |Y ω|}) (Ioi a) :=
  (layercake_excess_sq_unit hY hY_sq ha).1

/-- Layer-cake tail representation for `E[(√n Y)^2 - truncSq M (√n Y)]`. -/
theorem integral_sq_sub_truncSq_eq_tail_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) (hY_sq : Integrable (fun ω ↦ (Y ω) ^ 2) P)
    {M : ℝ} (hM : 0 < M) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, ((Real.sqrt (n : ℝ) * Y ω) ^ 2 - truncSq M (Real.sqrt (n : ℝ) * Y ω)) ∂P =
      2 * (n : ℝ) * ∫ s in Ioi (M / Real.sqrt (n : ℝ)), s * P.real {ω | s < |Y ω|} := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  have ha : 0 < M / Real.sqrt (n : ℝ) := div_pos hM hsq
  have hunit := (layercake_excess_sq_unit hY hY_sq ha).2
  have hscale : ∀ ω,
      (Real.sqrt (n : ℝ) * Y ω) ^ 2 - truncSq M (Real.sqrt (n : ℝ) * Y ω) =
        (n : ℝ) * ((Y ω) ^ 2 - truncSq (M / Real.sqrt (n : ℝ)) (Y ω)) := by
    intro ω
    have hn_sq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn0.le
    have hM_eq : M ^ 2 = (n : ℝ) * (M / Real.sqrt (n : ℝ)) ^ 2 := by
      rw [div_pow, hn_sq, mul_div_cancel₀ _ hn0.ne']
    have hY_eq : (Real.sqrt (n : ℝ) * Y ω) ^ 2 = (n : ℝ) * (Y ω) ^ 2 := by
      rw [mul_pow, hn_sq]
    rw [truncSq_apply, truncSq_apply, hY_eq, hM_eq, ← mul_min_of_nonneg _ _ hn0.le, mul_sub]
  simp_rw [hscale]
  rw [integral_const_mul, hunit]
  ring

end LayerCakeTail

/-! ### 3. Quantitative Bahadur Upper Bound and Three-Regime Tail Estimates -/

section TailEstimates

private lemma continuous_scoreKernel_x' (t : ℝ) : Continuous (fun x ↦ scoreKernel x t) := by
  simp_rw [scoreKernel_apply]
  exact (continuous_id.sub continuous_const).div (by fun_prop) fun x ↦ by positivity

private lemma abs_expectedScore_le_half {m : ℝ} (hm : 1 / 2 < m) (t : ℝ) :
    |expectedScore m t| ≤ 1 / 2 := by
  have : IsProbabilityMeasure (pearsonVIIMeasure m 0 1) :=
    isProbabilityMeasure_pearsonVIIMeasure hm zero_lt_one
  rw [expectedScore_apply]
  have hbd := norm_integral_le_of_norm_le_const (μ := pearsonVIIMeasure m 0 1) (C := 1 / 2)
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_scoreKernel_le x t)
  rwa [Real.norm_eq_abs, Measure.real_def, measure_univ, ENNReal.toReal_one, mul_one] at hbd

private def negEstimator' (θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  -θhat n (fun i ↦ -x i)

private lemma isLocationMLE_neg' {m : ℝ} (hm : 1 / 2 < m) {n : ℕ} {θhat : (Fin n → ℝ) → ℝ}
    (h : IsLocationMLE m n θhat) :
    IsLocationMLE m n (fun x ↦ -θhat (fun i ↦ -x i)) := by
  rw [isLocationMLE_iff]
  have hneg : Measurable (fun (x : Fin n → ℝ) (i : Fin n) ↦ -x i) :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply i : Measurable fun x : Fin n → ℝ ↦ x i).neg
  refine ⟨(h.measurable.comp hneg).neg, fun x t ↦ ?_⟩
  have hmax := h.max_likelihood (fun i ↦ -x i) (-t)
  have hL : ∏ i : Fin n, pearsonVIIPDFReal m 0 1 (x i - t) =
      ∏ i : Fin n, pearsonVIIPDFReal m 0 1 (-x i - -t) :=
    Finset.prod_congr rfl fun i _ ↦ by
      simp only [pearsonVIIPDFReal_of_pos hm zero_lt_one, sub_zero, div_one]
      rw [show (-x i - -t) ^ 2 = (x i - t) ^ 2 by ring]
  have hR : ∏ i : Fin n, pearsonVIIPDFReal m 0 1 (-x i - θhat (fun i ↦ -x i)) =
      ∏ i : Fin n, pearsonVIIPDFReal m 0 1 (x i - -θhat (fun i ↦ -x i)) :=
    Finset.prod_congr rfl fun i _ ↦ by
      simp only [pearsonVIIPDFReal_of_pos hm zero_lt_one, sub_zero, div_one]
      rw [show (-x i - θhat (fun i ↦ -x i)) ^ 2 = (x i - -θhat (fun i ↦ -x i)) ^ 2 by ring]
  rw [hL, ← hR]
  exact hmax

private lemma isLocationMLEFamily_neg' {m : ℝ} (hm : 1 / 2 < m)
    {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (h : IsLocationMLEFamily m θhat) :
    IsLocationMLEFamily m (negEstimator' θhat) :=
  isLocationMLEFamily_iff.mpr fun n hn ↦ isLocationMLE_neg' hm (isLocationMLEFamily_iff.mp h n hn)

private lemma mleEval_negEstimator' {Ω : Type*} (θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ)
    (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    mleEval (negEstimator' θhat) (fun i ω ↦ -X i ω) n ω = -mleEval θhat X n ω := by
  simp only [mleEval_apply, negEstimator', neg_neg]

private lemma map_neg_pearsonVIIMeasure' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℝ} {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) (i : ℕ) :
    P.map (fun ω ↦ -X i ω) = pearsonVIIMeasure m 0 1 := by
  change P.map (Neg.neg ∘ X i) = pearsonVIIMeasure m 0 1
  rw [← Measure.map_map measurable_neg (hX i), hlaw i, pearsonVIIMeasure_map_neg]

/-- Quantitative Bahadur-type upper tail bound at the origin: there exist constants
`ε₃ ∈ (0, rBound)` and `c₁₄, c₁₅ > 0` depending only on `m` (and `rBound`) such that for all
`s ∈ (0, 2 ε₃)` and `n ≥ 1`,
`P(θhat_n > s) ≤ exp(-(I_m / 4) s^2 n) + c₁₄ exp(-c₁₅ n)`. -/
theorem mle_upper_tail_quantitative_zero.{u} {m : ℝ} (hm : 1 / 2 < m)
    {rBound : ℝ} (hrBound : 0 < rBound) :
    ∃ ε₃ > 0, ε₃ < rBound ∧ ∃ c₁₄ > 0, ∃ c₁₅ > 0,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℝ} {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ},
        IsLocationMLEFamily m θhat → (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) →
        ∀ s ∈ Ioo (0 : ℝ) (2 * ε₃), ∀ n : ℕ, 1 ≤ n →
          P.real {ω | s < mleEval θhat X n ω} ≤
            Real.exp (-(fisherInfo m / 4) * s ^ 2 * (n : ℝ)) +
              c₁₄ * Real.exp (-c₁₅ * (n : ℝ)) := by
  have hI_pos : 0 < fisherInfo m := by
    rw [fisherInfo_apply]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hr_pos : 0 < rM2 m := rM2_pos hm
  have hH0_pos : 0 < scoreVariance m 0 := scoreVariance_zero_pos hm
  have hev_ratio : ∀ᶠ s : ℝ in 𝓝[>] 0,
      fisherInfo m / 2 <
        (expectedScore m s ^ 2 / scoreVariance m s) *
          (1 + expectedScore m s / (2 * scoreVariance m s)) / s ^ 2 :=
    (score_ratio_asymptotic_zero hm).eventually (Ioi_mem_nhds (by linarith))
  have hev_G_small : ∀ᶠ s : ℝ in 𝓝[>] 0, -expectedScore m s < scoreVariance m 0 / 2 := by
    have hneg : Tendsto (fun s ↦ -expectedScore m s) (𝓝[>] 0) (𝓝 0) := by
      simpa only [neg_zero] using (tendsto_expectedScore_zero hm).neg
    exact hneg.eventually (Iio_mem_nhds (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_ratio hev_G_small
  obtain ⟨δ₁, hδ₁, hball₁⟩ := hev_ratio
  obtain ⟨δ₂, hδ₂, hball₂⟩ := hev_G_small
  let aLin : ℝ := (2 * m - 1) / (2 * (m + 1))
  have haLin_pos : 0 < aLin := div_pos (by linarith) (by linarith)
  let δ : ℝ :=
    min (min δ₁ δ₂) (min (min (rM2 m) rBound) (min (scoreVariance m 0 / 3) (aLin / 4)))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min hδ₁ hδ₂)
      (lt_min (lt_min hr_pos hrBound) (lt_min (by positivity) (by positivity)))
  let ε₃ : ℝ := δ / 2
  have hε₃_pos : 0 < ε₃ := by positivity
  have hε₃_lt_r : ε₃ < rBound := by
    have hle : δ ≤ rBound := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    dsimp [ε₃]; linarith
  obtain ⟨c₉, hc₉, c₁₀, hc₁₀, hcomp⟩ := abs_prob_mle_gt_sub_score_gt_exp_le hm
  refine ⟨ε₃, hε₃_pos, hε₃_lt_r, 2 * c₉, by positivity, c₁₀, hc₁₀,
    fun {Ω} _ {P} _ {X} {θhat} hMLE hX hInd hlaw s hs n hn ↦ ?_⟩
  have hs_pos : 0 < s := hs.1
  have hs_lt_δ : s < δ := by dsimp [ε₃] at hs; linarith [hs.2]
  have hs_δ₁ : s < δ₁ := hs_lt_δ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hs_δ₂ : s < δ₂ := hs_lt_δ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hs_rM2 : s ≤ rM2 m :=
    hs_lt_δ.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hs_H0 : s ≤ scoreVariance m 0 / 3 :=
    hs_lt_δ.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hs_aLin : s < aLin / 4 :=
    hs_lt_δ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hs_Icc : s ∈ Icc (-rM2 m) (rM2 m) := ⟨by linarith, hs_rM2⟩
  have hcomp_s := hcomp hMLE hX hInd hlaw s hs_Icc n hn
  have hmle_le_score : P.real {ω | s < mleEval θhat X n ω} ≤
      P.real {ω | 0 < empScore X n s ω} + 2 * c₉ * Real.exp (-c₁₀ * (n : ℝ)) := by
    linarith [(abs_sub_le_iff.mp hcomp_s).1]
  have hG_neg : expectedScore m s < 0 := by
    have hlin := expectedScore_sub_linear_bound hm s
    have haLin_eq : -(2 * m - 1) / (2 * (m + 1)) = -aLin := by dsimp [aLin]; ring
    rw [haLin_eq, abs_le] at hlin
    have h1 : expectedScore m s ≤ -aLin * s + 3 * s ^ 2 := by linarith [hlin.2]
    have h2 : 3 * s < aLin := by linarith
    nlinarith
  have hH_ge : scoreVariance m 0 / 2 ≤ scoreVariance m s := by
    have hbd := abs_scoreVariance_sub_le hm s
    rw [← scoreVariance_zero hm] at hbd
    have h1 := (abs_sub_le_iff.mp hbd).2
    rw [abs_of_pos hs_pos] at h1
    linarith
  have hH_pos : 0 < scoreVariance m s := by linarith
  have hG_small : -expectedScore m s < scoreVariance m 0 / 2 :=
    hball₂ (by rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]; exact hs_δ₂) hs_pos
  have hxM : -expectedScore m s ≤ scoreVariance m s / 1 := by
    rw [div_one]; exact hG_small.le.trans hH_ge
  have hratio : (fisherInfo m / 2) * s ^ 2 ≤
      (expectedScore m s ^ 2 / scoreVariance m s) *
        (1 + expectedScore m s / (2 * scoreVariance m s)) := by
    have hlt := hball₁ (by rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]; exact hs_δ₁) hs_pos
    exact ((lt_div_iff₀ (sq_pos_of_pos hs_pos)).mp hlt).le
  let Z : ℕ → Ω → ℝ := fun i ω ↦ scoreKernel (X i ω) s - expectedScore m s
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦
    ((continuous_scoreKernel_x' s).measurable.sub_const _).comp (hX i)
  have hZ_ind : iIndepFun Z P :=
    hInd.comp (fun _ x ↦ scoreKernel x s - expectedScore m s)
      (fun _ ↦ (continuous_scoreKernel_x' s).measurable.sub_const _)
  have hZ_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P := fun i ↦
    (identDistrib_of_map_eq hX hlaw i 0).comp
      ((continuous_scoreKernel_x' s).measurable.sub_const _)
  have hZ_bdd : ∀ᵐ ω ∂P, |Z 0 ω| ≤ (1 : ℝ) := Eventually.of_forall fun ω ↦ by
    dsimp [Z]
    have h1 := abs_scoreKernel_le (X 0 ω) s
    have h2 := abs_expectedScore_le_half hm s
    exact (abs_sub _ _).trans (by linarith)
  have hZ_mean : ∫ ω, Z 0 ω ∂P = 0 := by
    have hmap := integral_map (μ := P) (hX 0).aemeasurable
      ((continuous_scoreKernel_x' s).aestronglyMeasurable)
    rw [hlaw 0, ← expectedScore_apply] at hmap
    have hint_k0 : Integrable (fun ω ↦ scoreKernel (X 0 ω) s) P :=
      Integrable.of_bound ((continuous_scoreKernel_x' s).measurable.comp
        (hX 0)).aestronglyMeasurable (1 / 2) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact abs_scoreKernel_le _ _)
    rw [integral_sub hint_k0 (integrable_const _), integral_const, probReal_univ, one_smul,
      ← hmap, sub_self]
  have hZ_var : variance (Z 0) P = scoreVariance m s := by
    have hmeas0 : Measurable (fun ω ↦ scoreKernel (X 0 ω) s) :=
      (continuous_scoreKernel_x' s).measurable.comp (hX 0)
    have hmemLp0 : MemLp (fun ω ↦ scoreKernel (X 0 ω) s) 2 P :=
      MemLp.of_bound hmeas0.aestronglyMeasurable (1 / 2)
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_scoreKernel_le _ _)
    have hsub_eq : Z 0 = fun ω ↦ scoreKernel (X 0 ω) s - expectedScore m s := rfl
    rw [hsub_eq, variance_sub_const hmeas0.aestronglyMeasurable, variance_eq_sub hmemLp0]
    have hmap1 := integral_map (μ := P) (hX 0).aemeasurable
      (continuous_scoreKernel_x' s).aestronglyMeasurable
    have hmap2 := integral_map (μ := P) (hX 0).aemeasurable
      ((continuous_scoreKernel_x' s).pow 2).aestronglyMeasurable
    rw [hlaw 0] at hmap1 hmap2
    rw [scoreVariance_apply, expectedScore_apply]
    simp only [Pi.pow_apply] at hmap2 ⊢
    rw [← hmap1, ← hmap2]
  have hpetrov := petrov_upper_tail_bounded_iid_strict hZ_meas hZ_ind hZ_ident zero_lt_one
    hZ_bdd hZ_mean (by rwa [hZ_var]) n (x := -expectedScore m s)
    (by linarith) (by rwa [hZ_var])
  have hset_eq : {ω | 0 < empScore X n s ω} =
      {ω | (n : ℝ) * (-expectedScore m s) < ∑ i ∈ Finset.range n, Z i ω} := by
    ext ω
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    simp only [mem_ofPred_eq, empScore_apply, Z, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    rw [mul_pos_iff_of_pos_left (inv_pos.mpr hn0)]
    constructor <;> intro h <;> linarith
  have hexp_le :
      -((n : ℝ) * (-expectedScore m s) ^ 2 / (2 * variance (Z 0) P)) *
          (1 - 1 * (-expectedScore m s) / (2 * variance (Z 0) P)) ≤
        -(fisherInfo m / 4) * s ^ 2 * (n : ℝ) := by
    rw [hZ_var]
    have halg : -((n : ℝ) * (-expectedScore m s) ^ 2 / (2 * scoreVariance m s)) *
        (1 - 1 * (-expectedScore m s) / (2 * scoreVariance m s)) =
        -((n : ℝ) / 2) * ((expectedScore m s ^ 2 / scoreVariance m s) *
          (1 + expectedScore m s / (2 * scoreVariance m s))) := by ring
    rw [halg]
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hscore_le : P.real {ω | 0 < empScore X n s ω} ≤
      Real.exp (-(fisherInfo m / 4) * s ^ 2 * (n : ℝ)) := by
    rw [hset_eq]
    exact hpetrov.trans (Real.exp_le_exp.mpr hexp_le)
  linarith

/-- Two-sided quantitative Bahadur-type upper tail bound for arbitrary location `θ : ℝ`:
for `s ∈ (0, 2 ε₃)` and `n ≥ 1`,
`P(|θhat_n - θ| > s) ≤ 2 exp(-(I_m / 4) s^2 n) + c₁₄ exp(-c₁₅ n)`. -/
theorem mle_abs_tail_quantitative.{u} {m : ℝ} (hm : 1 / 2 < m)
    {rBound : ℝ} (hrBound : 0 < rBound) :
    ∃ ε₃ > 0, ε₃ < rBound ∧ ∃ c₁₄ > 0, ∃ c₁₅ > 0,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (θ : ℝ) {X : ℕ → Ω → ℝ} {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ},
        IsLocationMLEFamily m θhat → (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i, P.map (X i) = pearsonVIIMeasure m θ 1) →
        ∀ s ∈ Ioo (0 : ℝ) (2 * ε₃), ∀ n : ℕ, 1 ≤ n →
          P.real {ω | s < |mleEval θhat X n ω - θ|} ≤
            2 * Real.exp (-(fisherInfo m / 4) * s ^ 2 * (n : ℝ)) +
              c₁₄ * Real.exp (-c₁₅ * (n : ℝ)) := by
  obtain ⟨ε₃, hε₃, hε₃_lt, c₁₄, hc₁₄, c₁₅, hc₁₅, hpos⟩ :=
    mle_upper_tail_quantitative_zero.{u} hm hrBound
  refine ⟨ε₃, hε₃, hε₃_lt, 2 * c₁₄, by positivity, c₁₅, hc₁₅,
    fun {Ω} _ {P} _ θ {X} {θhat} hMLE hX hInd hlaw s hs n hn ↦ ?_⟩
  let Y : ℕ → Ω → ℝ := fun i ω ↦ X i ω - θ
  let θhat' : ∀ n : ℕ, (Fin n → ℝ) → ℝ := shiftEstimator θ θhat
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ (hX i).sub_const θ
  have hY_ind : iIndepFun Y P := iIndepFun_sub_const hInd θ
  have hY_law : ∀ i, P.map (Y i) = pearsonVIIMeasure m 0 1 :=
    hasLaw_sub_of_pearsonVIIMeasure hX hlaw
  have hMLE' : IsLocationMLEFamily m θhat' := isLocationMLEFamily_shift hMLE
  have hsub : {ω | s < |mleEval θhat X n ω - θ|} ⊆
      {ω | s < mleEval θhat' Y n ω} ∪
        {ω | s < mleEval (negEstimator' θhat') (fun i ω ↦ -Y i ω) n ω} := by
    intro ω hω
    change s < |mleEval θhat X n ω - θ| at hω
    rw [← mleEval_shiftEstimator θ θhat X n ω] at hω
    rcases lt_abs.mp hω with hlt | hlt
    · exact Or.inl hlt
    · refine Or.inr ?_
      change s < mleEval (negEstimator' θhat') (fun i ω ↦ -Y i ω) n ω
      rw [mleEval_negEstimator']
      exact hlt
  have h1 := hpos hMLE' hY_meas hY_ind hY_law s hs n hn
  have h2 := hpos (X := fun i ω ↦ -Y i ω) (isLocationMLEFamily_neg' hm hMLE')
    (fun i ↦ (hY_meas i).neg)
    (hY_ind.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg))
    (map_neg_pearsonVIIMeasure' hY_meas hY_law) s hs n hn
  have hu : P.real {ω | s < |mleEval θhat X n ω - θ|} ≤
      P.real {ω | s < mleEval θhat' Y n ω} +
        P.real {ω | s < mleEval (negEstimator' θhat') (fun i ω ↦ -Y i ω) n ω} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  linarith

private lemma tendsto_natCast_mul_exp_neg_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-c * (n : ℝ))) atTop (𝓝 0) := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have h1 : Tendsto (fun n : ℕ ↦ c⁻¹ * ((c * (n : ℝ)) ^ 1 * Real.exp (-(c * (n : ℝ)))))
      atTop (𝓝 (c⁻¹ * 0)) := h.const_mul c⁻¹
  rw [mul_zero] at h1
  refine h1.congr fun n ↦ ?_
  simp only [pow_one]
  rw [neg_mul]
  field_simp [hc.ne']

/-- Small-to-moderate tail integral estimate on `(M / √n, ε₃]`:
`2 n ∫_{M/√n}^{ε₃} s P(|Y| > s) ds ≤ (8 / I_m) exp(-(I_m / 4) M^2) + 2 c₁₄ ε₃^2 n exp(-c₁₅ n)`.
-/
theorem regime1_integral_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℝ} (hm : 1 / 2 < m) {Y : Ω → ℝ}
    {ε₃ c₁₄ c₁₅ M : ℝ} (hε₃ : 0 < ε₃) (hM : 0 < M) (hc₁₄ : 0 < c₁₄)
    {n : ℕ} (hn : 1 ≤ n) (ha_lt : M / Real.sqrt (n : ℝ) < ε₃)
    (hint : IntegrableOn (fun s : ℝ ↦ s * P.real {ω | s < |Y ω|})
      (Ioc (M / Real.sqrt (n : ℝ)) ε₃))
    (hbd : ∀ s ∈ Ioo (0 : ℝ) (2 * ε₃),
      P.real {ω | s < |Y ω|} ≤
        2 * Real.exp (-(fisherInfo m / 4) * s ^ 2 * (n : ℝ)) +
          c₁₄ * Real.exp (-c₁₅ * (n : ℝ))) :
    2 * (n : ℝ) * ∫ s in Ioc (M / Real.sqrt (n : ℝ)) ε₃, s * P.real {ω | s < |Y ω|} ≤
      (8 / fisherInfo m) * Real.exp (-(fisherInfo m / 4) * M ^ 2) +
        (2 * c₁₄ * ε₃ ^ 2) * ((n : ℝ) * Real.exp (-c₁₅ * (n : ℝ))) := by
  let a : ℝ := M / Real.sqrt (n : ℝ)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  have ha_pos : 0 < a := div_pos hM hsq
  have hI_pos : 0 < fisherInfo m := by
    rw [fisherInfo_apply]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  let fexp : ℝ → ℝ := fun s ↦ 2 * s * Real.exp (-(fisherInfo m / 4) * (n : ℝ) * s ^ 2)
  have hfexp_cont : Continuous fexp :=
    (continuous_const.mul continuous_id).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  let g : ℝ → ℝ := fun s ↦ fexp s + c₁₄ * Real.exp (-c₁₅ * (n : ℝ)) * ε₃
  have hg_int : IntegrableOn g (Ioc a ε₃) :=
    ((hfexp_cont.add continuous_const).continuousOn.integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hmono : ∫ s in Ioc a ε₃, s * P.real {ω | s < |Y ω|} ≤ ∫ s in Ioc a ε₃, g s := by
    refine setIntegral_mono_on hint hg_int measurableSet_Ioc fun s hs ↦ ?_
    have hs_pos : 0 < s := ha_pos.trans hs.1
    have hs_Ioo : s ∈ Ioo (0 : ℝ) (2 * ε₃) := ⟨hs_pos, by linarith [hs.2]⟩
    have hpt := hbd s hs_Ioo
    have h1 : s * P.real {ω | s < |Y ω|} ≤
        s * (2 * Real.exp (-(fisherInfo m / 4) * s ^ 2 * (n : ℝ)) +
          c₁₄ * Real.exp (-c₁₅ * (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hpt hs_pos.le
    have h2 : s * (c₁₄ * Real.exp (-c₁₅ * (n : ℝ))) ≤
        c₁₄ * Real.exp (-c₁₅ * (n : ℝ)) * ε₃ := by
      rw [mul_comm s _]
      exact mul_le_mul_of_nonneg_left hs.2 (by positivity)
    dsimp [g, fexp]
    linarith [show s * (2 * Real.exp (-(fisherInfo m / 4) * s ^ 2 * (n : ℝ))) =
      2 * s * Real.exp (-(fisherInfo m / 4) * (n : ℝ) * s ^ 2) by ring_nf]
  have h_exp_int : ∫ s in Ioc a ε₃, fexp s =
      (4 / (fisherInfo m * (n : ℝ))) * Real.exp (-(fisherInfo m / 4) * M ^ 2) -
        (4 / (fisherInfo m * (n : ℝ))) * Real.exp (-(fisherInfo m / 4) * (n : ℝ) * ε₃ ^ 2) := by
    rw [← intervalIntegral.integral_of_le ha_lt.le]
    let F : ℝ → ℝ := fun s ↦
      -(4 / (fisherInfo m * (n : ℝ))) * Real.exp (-(fisherInfo m / 4) * (n : ℝ) * s ^ 2)
    have hF_deriv : ∀ s ∈ uIcc a ε₃, HasDerivAt F (fexp s) s := fun s _ ↦ by
      have harg : HasDerivAt (fun x : ℝ ↦ -(fisherInfo m / 4) * (n : ℝ) * x ^ 2)
          (-(fisherInfo m / 4) * (n : ℝ) * (2 * s)) s := by
        simpa [pow_one] using (hasDerivAt_pow 2 s).const_mul (-(fisherInfo m / 4) * (n : ℝ))
      have hexp := (Real.hasDerivAt_exp _).comp s harg
      refine (hexp.const_mul (-(4 / (fisherInfo m * (n : ℝ))))).congr_deriv ?_
      dsimp [fexp]
      field_simp [hI_pos.ne', hn0.ne']
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (hfexp_cont.intervalIntegrable a ε₃)
    rw [hftc]
    have ha_sq : (n : ℝ) * a ^ 2 = M ^ 2 := by
      dsimp [a]
      rw [div_pow, Real.sq_sqrt hn0.le, mul_div_cancel₀ _ hn0.ne']
    dsimp [F]
    rw [show -(fisherInfo m / 4) * (n : ℝ) * a ^ 2 = -(fisherInfo m / 4) * M ^ 2 by
      rw [← ha_sq]; ring]
    ring
  have hg_eval : ∫ s in Ioc a ε₃, g s =
      (∫ s in Ioc a ε₃, fexp s) + (ε₃ - a) * (c₁₄ * Real.exp (-c₁₅ * (n : ℝ)) * ε₃) := by
    have h1 : IntegrableOn fexp (Ioc a ε₃) :=
      (hfexp_cont.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have h2 : IntegrableOn (fun _ : ℝ ↦ c₁₄ * Real.exp (-c₁₅ * (n : ℝ)) * ε₃) (Ioc a ε₃) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    change ∫ s in Ioc a ε₃, (fexp s + c₁₄ * Real.exp (-c₁₅ * (n : ℝ)) * ε₃) = _
    rw [integral_add h1 h2, setIntegral_const, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ ε₃ - a), smul_eq_mul]
  have hg_le : ∫ s in Ioc a ε₃, g s ≤
      (4 / (fisherInfo m * (n : ℝ))) * Real.exp (-(fisherInfo m / 4) * M ^ 2) +
        c₁₄ * ε₃ ^ 2 * Real.exp (-c₁₅ * (n : ℝ)) := by
    rw [hg_eval, h_exp_int]
    have hsub_nn : 0 ≤ (4 / (fisherInfo m * (n : ℝ))) *
        Real.exp (-(fisherInfo m / 4) * (n : ℝ) * ε₃ ^ 2) := by positivity
    have hlen : (ε₃ - a) * (c₁₄ * Real.exp (-c₁₅ * (n : ℝ)) * ε₃) ≤
        ε₃ * (c₁₄ * Real.exp (-c₁₅ * (n : ℝ)) * ε₃) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [show ε₃ * (c₁₄ * Real.exp (-c₁₅ * (n : ℝ)) * ε₃) =
      c₁₄ * ε₃ ^ 2 * Real.exp (-c₁₅ * (n : ℝ)) by ring]
  have hmul := mul_le_mul_of_nonneg_left (hmono.trans hg_le) (by positivity : 0 ≤ 2 * (n : ℝ))
  refine hmul.trans_eq ?_
  field_simp [hI_pos.ne', hn0.ne']
  ring

/-- Intermediate-regime tail integral convergence:
`2 n ∫_{ε₃}^{r_m + 1} s P(|θhat_n - θ| > s) ds → 0` as `n → ∞`. -/
theorem tendsto_regime2_integral_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m θ : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hMLE : IsLocationMLEFamily m θhat)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m θ 1)
    {ε₃ rₘ c₁₄ c₁₅ : ℝ} (hε₃ : 0 < ε₃) (hrₘ : 0 < rₘ) (hε_lt : ε₃ < rₘ + 1)
    (hc₁₅ : 0 < c₁₅)
    (hbd_eps : ∀ n ≥ 1, P.real {ω | ε₃ < |mleEval θhat X n ω - θ|} ≤
      2 * Real.exp (-(fisherInfo m / 4) * ε₃ ^ 2 * (n : ℝ)) + c₁₄ * Real.exp (-c₁₅ * (n : ℝ))) :
    Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) *
        ∫ s in Ioc ε₃ (rₘ + 1), s * P.real {ω | s < |mleEval θhat X n ω - θ|})
      atTop (𝓝 0) := by
  have hI_pos : 0 < fisherInfo m := by
    rw [fisherInfo_apply]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  let α : ℝ := (fisherInfo m / 4) * ε₃ ^ 2
  have hα_pos : 0 < α := by positivity
  let U : ℕ → ℝ := fun n ↦ 2 * (rₘ + 1) ^ 2 * (n : ℝ) *
    (2 * Real.exp (-α * (n : ℝ)) + c₁₄ * Real.exp (-c₁₅ * (n : ℝ)))
  have hU_lim : Tendsto U atTop (𝓝 0) := by
    have h1 := (tendsto_natCast_mul_exp_neg_zero hα_pos).const_mul (4 * (rₘ + 1) ^ 2)
    have h2 := (tendsto_natCast_mul_exp_neg_zero hc₁₅).const_mul (2 * (rₘ + 1) ^ 2 * c₁₄)
    have hsum := h1.add h2
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr fun n ↦ ?_
    dsimp [U]
    ring
  refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) ?_ hU_lim
  · refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_)
    exact mul_nonneg (hε₃.trans hs.1).le measureReal_nonneg
  · obtain ⟨N_sq, _, hsq_int⟩ := mle_integrable_sq_eventually hm
    filter_upwards [eventually_ge_atTop (max N_sq 1)] with n hn
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hY_meas : Measurable (fun ω ↦ mleEval θhat X n ω - θ) :=
      (measurable_mleEval ((isLocationMLEFamily_iff.mp hMLE) n hn1).measurable hX).sub_const θ
    have hY_sq : Integrable (fun ω ↦ (mleEval θhat X n ω - θ) ^ 2) P :=
      hsq_int θ hMLE hX hInd hlaw n ((le_max_left _ _).trans hn)
    have hint_Ioc : IntegrableOn (fun s : ℝ ↦
        s * P.real {ω | s < |mleEval θhat X n ω - θ|}) (Ioc ε₃ (rₘ + 1)) :=
      (integrableOn_mul_measureReal_gt_abs hY_meas hY_sq hε₃).mono_set Ioc_subset_Ioi_self
    have hint_const : IntegrableOn (fun _ : ℝ ↦
        (rₘ + 1) * P.real {ω | ε₃ < |mleEval θhat X n ω - θ|}) (Ioc ε₃ (rₘ + 1)) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hmono : ∫ s in Ioc ε₃ (rₘ + 1), s * P.real {ω | s < |mleEval θhat X n ω - θ|} ≤
        (rₘ + 1) ^ 2 * P.real {ω | ε₃ < |mleEval θhat X n ω - θ|} := by
      have h1 : ∫ s in Ioc ε₃ (rₘ + 1), s * P.real {ω | s < |mleEval θhat X n ω - θ|} ≤
          ∫ _s in Ioc ε₃ (rₘ + 1), (rₘ + 1) * P.real {ω | ε₃ < |mleEval θhat X n ω - θ|} := by
        refine setIntegral_mono_on hint_Ioc hint_const measurableSet_Ioc fun s hs ↦ ?_
        have hP : P.real {ω | s < |mleEval θhat X n ω - θ|} ≤
            P.real {ω | ε₃ < |mleEval θhat X n ω - θ|} :=
          measureReal_mono fun ω hω ↦ hs.1.trans hω
        exact mul_le_mul hs.2 hP measureReal_nonneg (by linarith)
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ rₘ + 1 - ε₃), smul_eq_mul] at h1
      have hlen : (rₘ + 1 - ε₃) * ((rₘ + 1) * P.real {ω | ε₃ < |mleEval θhat X n ω - θ|}) ≤
          (rₘ + 1) * ((rₘ + 1) * P.real {ω | ε₃ < |mleEval θhat X n ω - θ|}) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) measureReal_nonneg)
      linarith [show (rₘ + 1) * ((rₘ + 1) * P.real {ω | ε₃ < |mleEval θhat X n ω - θ|}) =
        (rₘ + 1) ^ 2 * P.real {ω | ε₃ < |mleEval θhat X n ω - θ|} by ring]
    have h2 : 2 * (n : ℝ) * ∫ s in Ioc ε₃ (rₘ + 1),
        s * P.real {ω | s < |mleEval θhat X n ω - θ|} ≤
        2 * (rₘ + 1) ^ 2 * (n : ℝ) * P.real {ω | ε₃ < |mleEval θhat X n ω - θ|} := by
      have := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 2 * (n : ℝ))
      linarith [show 2 * (n : ℝ) * ((rₘ + 1) ^ 2 * P.real {ω | ε₃ < |mleEval θhat X n ω - θ|}) =
        2 * (rₘ + 1) ^ 2 * (n : ℝ) * P.real {ω | ε₃ < |mleEval θhat X n ω - θ|} by ring]
    exact h2.trans (mul_le_mul_of_nonneg_left (by simpa [α] using hbd_eps n hn1) (by positivity))

/-- Far-tail integral convergence:
`2 n ∫_{r_m + 1}^∞ s P(|θhat_n - θ| > s) ds → 0` as `n → ∞`. -/
theorem tendsto_regime3_integral_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m θ : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hMLE : IsLocationMLEFamily m θhat)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m θ 1)
    {rₘ : ℝ} (hrₘ : 0 < rₘ) {Nₘ : ℕ}
    (htail : ∀ r ≥ rₘ, ∀ n ≥ Nₘ,
      P.real {ω | r < |mleEval θhat X n ω - θ|} ≤ r ^ (-(cMPrime m * (n : ℝ)))) :
    Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) *
        ∫ s in Ioi (rₘ + 1), s * P.real {ω | s < |mleEval θhat X n ω - θ|})
      atTop (𝓝 0) := by
  have hc'_pos : 0 < cMPrime m := by
    have h1 : 0 < lambdaMPrime m := by
      rw [lambdaMPrime_apply]; exact lt_min zero_lt_one (by linarith)
    have h2 : lambdaMPrime m ≤ 1 := by
      rw [lambdaMPrime_apply]; exact min_le_left _ _
    rw [cMPrime_apply]; nlinarith
  let c : ℝ := rₘ + 1
  have hc1 : 1 < c := by dsimp [c]; linarith
  have hc0 : 0 < c := by linarith
  let U : ℕ → ℝ := fun n ↦
    (2 * (n : ℝ) / (cMPrime m * (n : ℝ) - 2)) * c ^ (2 - cMPrime m * (n : ℝ))
  have hU_lim : Tendsto U atTop (𝓝 0) := by
    have hcoeff : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) / (cMPrime m * (n : ℝ) - 2))
        atTop (𝓝 (2 / cMPrime m)) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (cMPrime m - 2 / (n : ℝ)))
          atTop (𝓝 (2 / (cMPrime m - 0))) := by
        refine tendsto_const_nhds.div ?_ (by linarith)
        exact tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    have hpow : Tendsto (fun n : ℕ ↦ c ^ (2 - cMPrime m * (n : ℝ))) atTop (𝓝 0) := by
      have hbase_lt : c ^ (-cMPrime m) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hc1 (by linarith)
      have hbase_nn : 0 ≤ c ^ (-cMPrime m) := Real.rpow_nonneg hc0.le _
      have hgeo : Tendsto (fun n : ℕ ↦ c ^ (2 : ℝ) * (c ^ (-cMPrime m)) ^ n)
          atTop (𝓝 (c ^ (2 : ℝ) * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nn hbase_lt).const_mul (c ^ (2 : ℝ))
      rw [mul_zero] at hgeo
      refine hgeo.congr fun n ↦ ?_
      rw [← Real.rpow_natCast (c ^ (-cMPrime m)) n, ← Real.rpow_mul hc0.le,
        ← Real.rpow_add hc0]
      congr 1
      ring
    simpa only [mul_zero] using hcoeff.mul hpow
  refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) ?_ hU_lim
  · refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun s hs ↦ ?_)
    exact mul_nonneg (hc0.trans hs).le measureReal_nonneg
  · obtain ⟨N_sq, _, hsq_int⟩ := mle_integrable_sq_eventually hm
    let N₀ : ℕ := max (max Nₘ N_sq) (Nat.ceil (3 / cMPrime m))
    filter_upwards [eventually_ge_atTop N₀] with n hn
    have hn_Nm : Nₘ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn_sq : N_sq ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn1 : 1 ≤ n := by
      have : 3 / cMPrime m ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
      have hpos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) this
      exact Nat.pos_of_ne_zero (by exact_mod_cast hpos.ne')
    have hcn_ge3 : 3 ≤ cMPrime m * (n : ℝ) := by
      have hceil : 3 / cMPrime m ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
      exact (div_le_iff₀' hc'_pos).mp hceil
    have hexp_lt : 1 - cMPrime m * (n : ℝ) < -1 := by linarith
    have hY_meas : Measurable (fun ω ↦ mleEval θhat X n ω - θ) :=
      (measurable_mleEval ((isLocationMLEFamily_iff.mp hMLE) n hn1).measurable hX).sub_const θ
    have hY_sq : Integrable (fun ω ↦ (mleEval θhat X n ω - θ) ^ 2) P :=
      hsq_int θ hMLE hX hInd hlaw n hn_sq
    have hint_Ioi : IntegrableOn (fun s : ℝ ↦
        s * P.real {ω | s < |mleEval θhat X n ω - θ|}) (Ioi c) :=
      integrableOn_mul_measureReal_gt_abs hY_meas hY_sq hc0
    have hrpow_int : IntegrableOn (fun s : ℝ ↦ s ^ (1 - cMPrime m * (n : ℝ))) (Ioi c) :=
      integrableOn_Ioi_rpow_of_lt hexp_lt hc0
    have hmono : ∫ s in Ioi c, s * P.real {ω | s < |mleEval θhat X n ω - θ|} ≤
        ∫ s in Ioi c, s ^ (1 - cMPrime m * (n : ℝ)) := by
      refine setIntegral_mono_on hint_Ioi hrpow_int measurableSet_Ioi fun s hs ↦ ?_
      have hs_pos : 0 < s := hc0.trans hs
      have hs_ge : rₘ ≤ s := by dsimp [c] at hs; linarith [mem_Ioi.mp hs]
      have hpt := htail s hs_ge n hn_Nm
      calc s * P.real {ω | s < |mleEval θhat X n ω - θ|}
          ≤ s * s ^ (-(cMPrime m * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hpt hs_pos.le
        _ = s ^ (1 : ℝ) * s ^ (-(cMPrime m * (n : ℝ))) := by rw [Real.rpow_one]
        _ = s ^ (1 - cMPrime m * (n : ℝ)) := by
            rw [← Real.rpow_add hs_pos, sub_eq_add_neg]
    have heval : ∫ s in Ioi c, s ^ (1 - cMPrime m * (n : ℝ)) =
        c ^ (2 - cMPrime m * (n : ℝ)) / (cMPrime m * (n : ℝ) - 2) := by
      rw [integral_Ioi_rpow_of_lt hexp_lt hc0,
        show 1 - cMPrime m * (n : ℝ) + 1 = 2 - cMPrime m * (n : ℝ) by ring]
      have hne : cMPrime m * (n : ℝ) - 2 ≠ 0 := by linarith
      have hne' : 2 - cMPrime m * (n : ℝ) ≠ 0 := by linarith
      field_simp [hne, hne']
      ring
    have hle := hmono.trans_eq heval
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * (n : ℝ))
    refine hmul.trans_eq ?_
    dsimp [U]
    ring

end TailEstimates

/-! ### 4. Main Theorem 1.6 (`thm:AE`): Asymptotic Variance of the Location MLE -/

section VarianceAsymptotics

/-- Uniform-integrability tail bound: for every `M > 0`, the excess second moment beyond `M`
satisfies `∫ ((√n (θhat_n - θ))^2 - min(n (θhat_n - θ)^2, M^2)) dP ≤ (8 / I_m) exp(-I_m M^2 / 4)
+ ε` for all sufficiently large `n`. -/
theorem eventually_integral_sq_sub_truncSq_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m θ : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hMLE : IsLocationMLEFamily m θhat)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m θ 1)
    {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ∫ ω, ((Real.sqrt (n : ℝ) * (mleEval θhat X n ω - θ)) ^ 2 -
        truncSq M (Real.sqrt (n : ℝ) * (mleEval θhat X n ω - θ))) ∂P ≤
        (8 / fisherInfo m) * Real.exp (-(fisherInfo m / 4) * M ^ 2) + ε := by
  obtain ⟨rₘ, hrₘ, Nₘ, _, _, hint_fam⟩ := mle_integrability hm
  have htail := (hint_fam θ hMLE hX hInd hlaw).1
  obtain ⟨ε₃, hε₃, hε₃_lt, c₁₄, hc₁₄, c₁₅, hc₁₅, hbahadur⟩ :=
    mle_abs_tail_quantitative hm hrₘ
  have hε_lt_c : ε₃ < rₘ + 1 := by linarith
  obtain ⟨N_sq, _, hsq_int⟩ := mle_integrable_sq_eventually hm
  have hR2 := tendsto_regime2_integral_zero hm hMLE hX hInd hlaw hε₃ hrₘ hε_lt_c hc₁₅
    fun n hn ↦ hbahadur θ hMLE hX hInd hlaw ε₃ ⟨hε₃, by linarith⟩ n hn
  have hR3 := tendsto_regime3_integral_zero hm hMLE hX hInd hlaw hrₘ htail
  have hrem1 :
      Tendsto (fun n : ℕ ↦ (2 * c₁₄ * ε₃ ^ 2) * ((n : ℝ) * Real.exp (-c₁₅ * (n : ℝ))))
        atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_natCast_mul_exp_neg_zero hc₁₅).const_mul (2 * c₁₄ * ε₃ ^ 2)
  have hdiv_sqrt : Tendsto (fun n : ℕ ↦ M / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (max (max Nₘ N_sq) 1),
    hdiv_sqrt.eventually (Iio_mem_nhds hε₃),
    hrem1.eventually (Iio_mem_nhds (by positivity : 0 < ε / 3)),
    hR2.eventually (Iio_mem_nhds (by positivity : 0 < ε / 3)),
    hR3.eventually (Iio_mem_nhds (by positivity : 0 < ε / 3))]
    with n hn ha_lt hrem1_lt hR2_lt hR3_lt
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn_sq : N_sq ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hY_meas : Measurable (fun ω ↦ mleEval θhat X n ω - θ) :=
    (measurable_mleEval ((isLocationMLEFamily_iff.mp hMLE) n hn1).measurable hX).sub_const θ
  have hY_sq : Integrable (fun ω ↦ (mleEval θhat X n ω - θ) ^ 2) P :=
    hsq_int θ hMLE hX hInd hlaw n hn_sq
  have h0 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
  have ha_pos : 0 < M / Real.sqrt (n : ℝ) := div_pos hM h0
  have hI_int := integrableOn_mul_measureReal_gt_abs hY_meas hY_sq ha_pos
  have hlc := integral_sq_sub_truncSq_eq_tail_integral hY_meas hY_sq hM hn1
  let f : ℝ → ℝ := fun s ↦ s * P.real {ω | s < |mleEval θhat X n ω - θ|}
  have hsplit : ∫ s in Ioi (M / Real.sqrt (n : ℝ)), f s =
      (∫ s in Ioc (M / Real.sqrt (n : ℝ)) ε₃, f s) +
        (∫ s in Ioc ε₃ (rₘ + 1), f s) +
        (∫ s in Ioi (rₘ + 1), f s) := by
    have h1 : Ioi (M / Real.sqrt (n : ℝ)) =
        Ioc (M / Real.sqrt (n : ℝ)) (rₘ + 1) ∪ Ioi (rₘ + 1) :=
      (Ioc_union_Ioi_eq_Ioi (ha_lt.le.trans hε_lt_c.le)).symm
    have h2 : Ioc (M / Real.sqrt (n : ℝ)) (rₘ + 1) =
        Ioc (M / Real.sqrt (n : ℝ)) ε₃ ∪ Ioc ε₃ (rₘ + 1) :=
      (Ioc_union_Ioc_eq_Ioc ha_lt.le hε_lt_c.le).symm
    have hIoc12 : IntegrableOn f (Ioc (M / Real.sqrt (n : ℝ)) (rₘ + 1)) :=
      hI_int.mono_set Ioc_subset_Ioi_self
    have hIoi3 : IntegrableOn f (Ioi (rₘ + 1)) :=
      hI_int.mono_set (Ioi_subset_Ioi (ha_lt.le.trans hε_lt_c.le))
    have hIoc1 : IntegrableOn f (Ioc (M / Real.sqrt (n : ℝ)) ε₃) :=
      hIoc12.mono_set (Ioc_subset_Ioc_right hε_lt_c.le)
    have hIoc2 : IntegrableOn f (Ioc ε₃ (rₘ + 1)) :=
      hIoc12.mono_set (Ioc_subset_Ioc_left ha_lt.le)
    rw [h1, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hIoc12 hIoi3,
      h2, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hIoc1 hIoc2]
  have hR1_bd := regime1_integral_bound hm hε₃ hM hc₁₄ hn1 ha_lt
    (hI_int.mono_set Ioc_subset_Ioi_self)
    (fun s hs ↦ hbahadur θ hMLE hX hInd hlaw s hs n hn1)
  rw [hlc, hsplit, mul_add, mul_add]
  linarith

/-- Variance asymptotics for the location MLE: for `m > 1 / 2` and any location `θ : ℝ`,
`n E[(θhat_n - θ)^2] → asympVar m` as `n → ∞`. -/
theorem mle_variance_asymptotics {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m θ : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hMLE : IsLocationMLEFamily m θhat)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m θ 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ∫ ω, (mleEval θhat X n ω - θ) ^ 2 ∂P)
      atTop (𝓝 (asympVar m)) := by
  have hI_pos : 0 < fisherInfo m := by
    rw [fisherInfo_apply]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hG_lim := tendsto_integral_truncSq_gaussian hm
  have hM_exp : Tendsto (fun M : ℝ ↦ (8 / fisherInfo m) * Real.exp (-(fisherInfo m / 4) * M ^ 2))
      atTop (𝓝 0) := by
    have hsq : Tendsto (fun M : ℝ ↦ -(fisherInfo m / 4) * M ^ 2) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa only [mul_zero, Function.comp_def] using (Real.tendsto_exp_atBot.comp hsq).const_mul _
  obtain ⟨M, hM_gt, hM_G, hM_exp_lt⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and
      ((hG_lim.eventually (Metric.ball_mem_nhds (asympVar m) (by positivity : 0 < ε / 3))).and
      (hM_exp.eventually (Iio_mem_nhds (by positivity : 0 < ε / 6))))).exists
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_gt
  have hCLT := tendsto_integral_truncSq_mle hm hMLE hX hInd hlaw M
  have hTail := eventually_integral_sq_sub_truncSq_le hm hMLE hX hInd hlaw hM_pos
    (by positivity : 0 < ε / 6)
  obtain ⟨N_sq, _, hsq_int⟩ := mle_integrable_sq_eventually hm
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (max N_sq 1)).and
      ((hCLT.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 3))).and hTail))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn_ge, hclt_n, htail_n⟩ := hN n hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn_ge
  have hn_sq : N_sq ≤ n := (le_max_left _ _).trans hn_ge
  have hY_meas : Measurable (fun ω ↦ mleEval θhat X n ω - θ) :=
    (measurable_mleEval ((isLocationMLEFamily_iff.mp hMLE) n hn1).measurable hX).sub_const θ
  have hY_sq : Integrable (fun ω ↦ (mleEval θhat X n ω - θ) ^ 2) P :=
    hsq_int θ hMLE hX hInd hlaw n hn_sq
  have hscaled_sq : Integrable (fun ω ↦ (Real.sqrt (n : ℝ) * (mleEval θhat X n ω - θ)) ^ 2) P := by
    have : (fun ω ↦ (Real.sqrt (n : ℝ) * (mleEval θhat X n ω - θ)) ^ 2) =
        fun ω ↦ (n : ℝ) * (mleEval θhat X n ω - θ) ^ 2 := by
      ext ω
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [this]
    exact hY_sq.const_mul (n : ℝ)
  have htrunc_int : Integrable (fun ω ↦ truncSq M (Real.sqrt (n : ℝ) * (mleEval θhat X n ω - θ)))
      P := by
    have hcont : Continuous (truncSq M) := by
      change Continuous (fun x : ℝ ↦ min (x ^ 2) (M ^ 2))
      exact (continuous_pow 2).min continuous_const
    refine hscaled_sq.mono'
      ((hcont.measurable.comp (measurable_const.mul hY_meas)).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg (truncSq_nonneg M _)]
    exact truncSq_le_sq M _
  have hdecomp : (n : ℝ) * ∫ ω, (mleEval θhat X n ω - θ) ^ 2 ∂P =
      ∫ ω, truncSq M (Real.sqrt (n : ℝ) * (mleEval θhat X n ω - θ)) ∂P +
        ∫ ω, ((Real.sqrt (n : ℝ) * (mleEval θhat X n ω - θ)) ^ 2 -
          truncSq M (Real.sqrt (n : ℝ) * (mleEval θhat X n ω - θ))) ∂P := by
    rw [← integral_const_mul]
    have h1 : (fun ω ↦ (n : ℝ) * (mleEval θhat X n ω - θ) ^ 2) =
        fun ω ↦ (Real.sqrt (n : ℝ) * (mleEval θhat X n ω - θ)) ^ 2 := by
      ext ω
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hadd_fn : (fun ω ↦ (Real.sqrt (n : ℝ) * (mleEval θhat X n ω - θ)) ^ 2) =
        fun ω ↦ truncSq M (Real.sqrt (n : ℝ) * (mleEval θhat X n ω - θ)) +
          ((Real.sqrt (n : ℝ) * (mleEval θhat X n ω - θ)) ^ 2 -
            truncSq M (Real.sqrt (n : ℝ) * (mleEval θhat X n ω - θ))) := by
      ext ω
      ring
    have hdiff_int : Integrable (fun ω ↦
        (Real.sqrt (n : ℝ) * (mleEval θhat X n ω - θ)) ^ 2 -
          truncSq M (Real.sqrt (n : ℝ) * (mleEval θhat X n ω - θ))) P :=
      hscaled_sq.sub htrunc_int
    rw [h1, hadd_fn, integral_add htrunc_int hdiff_int]
  have htail_nn : 0 ≤ ∫ ω, ((Real.sqrt (n : ℝ) * (mleEval θhat X n ω - θ)) ^ 2 -
      truncSq M (Real.sqrt (n : ℝ) * (mleEval θhat X n ω - θ))) ∂P :=
    integral_nonneg fun ω ↦ sub_nonneg.mpr (truncSq_le_sq M _)
  rw [Real.dist_eq] at hM_G hclt_n
  rw [Real.dist_eq, hdecomp]
  have htail_lt : ∫ ω, ((Real.sqrt (n : ℝ) * (mleEval θhat X n ω - θ)) ^ 2 -
      truncSq M (Real.sqrt (n : ℝ) * (mleEval θhat X n ω - θ))) ∂P < ε / 3 := by
    linarith
  rw [abs_lt] at hM_G hclt_n ⊢
  constructor <;> linarith

/-- Explicit-fraction version of variance asymptotics:
`n E[(θhat_n - θ)^2] → (m + 1) / (m (2m - 1))` as `n → ∞`. -/
theorem mle_variance_asymptotics_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m θ : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hMLE : IsLocationMLEFamily m θhat)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m θ 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ∫ ω, (mleEval θhat X n ω - θ) ^ 2 ∂P)
      atTop (𝓝 ((m + 1) / (m * (2 * m - 1)))) := by
  simpa only [asympVar_apply] using mle_variance_asymptotics hm hMLE hX hInd hlaw

end VarianceAsymptotics

end Papers.arxiv_2511_03535

end
