module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosto V. Mitov, Nikolay M. Yanev, "Markov
   branching process with infinite variance and non-homogeneous immigration with infinite mean",
   arXiv:2501.03270, https://arxiv.org/abs/2501.03270v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.CDF
public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.MarkovBranching.LimitDistributions

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperLib.Analysis.Asymptotics.LaplaceRegularVariation
import PaperLib.Analysis.Asymptotics.Tauberian.KaramataFeller
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Feller Tauberian Tail-Decay Helpers (Section 5)

Provides reusable Feller Tauberian tail-decay and dominated convergence integral helpers used in
Comments 5.1-(ii), 5.3, and 5.5-(i)–(ii) of Mitov and Yanev (arXiv:2501.03270v1, Section 5).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2501_03270

/-- Feller's Tauberian theorem (Vol. 2, Ch. XIII, eq. `(5.20)`): if a probability measure $M$
supported on $[0, \infty)$ satisfies $(1 - \int e^{-\lambda x}\,dM(x)) / \lambda^\alpha \to C > 0$
as $\lambda \downarrow 0$ with $\alpha \in (0, 1)$, then
$1 - \mathrm{cdf}\,M\,x \sim C x^{-\alpha} / \Gamma(1 - \alpha)$ as $x \to \infty$. -/
theorem feller_tauberian_tail_of_div_tendsto {M : Measure ℝ} [IsProbabilityMeasure M]
    (hM_supp : M (Iio 0) = 0) {α C : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hC : 0 < C)
    (hlim : Tendsto (fun lam : ℝ ↦ (1 - ∫ x, Real.exp (-(lam * x)) ∂M) / lam ^ α)
      (𝓝[>] 0) (𝓝 C)) :
    (fun x : ℝ ↦ 1 - cdf M x) ~[atTop] (fun x ↦ C * x ^ (-α) / Real.Gamma (1 - α)) := by
  let w : ℝ → ℝ := fun t ↦ 1 - cdf M t
  have hw_eq : ∀ t : ℝ, w t = M.real {x | t < x} := fun t ↦ by
    have hc : (Iic t)ᶜ = {x | t < x} := by ext x; simp
    dsimp only [w]
    rw [cdf_eq_real, ← hc, measureReal_compl measurableSet_Iic, probReal_univ]
  have hw_mono : MonotoneOn w (Ioi 0) ∨ AntitoneOn w (Ioi 0) :=
    Or.inr fun a _ b _ hab ↦ sub_le_sub_left ((monotone_cdf M) hab) 1
  have hw_lap : ∀ s > 0, IntegrableOn (fun t ↦ Real.exp (-s * t) * w t) (Ioi 0) volume := by
    intro s hs
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mono' ?_ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
        (measurable_const.sub (monotone_cdf M).measurable)).aestronglyMeasurable
    · filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (sub_nonneg.mpr (cdf_le_one M t)))]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (sub_le_self 1 (cdf_nonneg M t))
  have hM_nn : ∀ᵐ x ∂M, 0 ≤ x := by
    rw [ae_iff]; convert hM_supp using 2; ext x; simp
  have hL₂ : IsSlowlyVarying (fun _ : ℝ ↦ C) :=
    ⟨Eventually.of_forall fun _ ↦ hC, fun _ _ ↦ by simp [hC.ne']⟩
  have hlap_eq : (fun s : ℝ ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * w t) ~[𝓝[>] (0 : ℝ)]
      (fun s ↦ s ^ (-(1 - α)) * C) := by
    rw [isEquivalent_iff_tendsto_one]
    · have hdiv := hlim.div_const C
      rw [div_self hC.ne'] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      have hid := one_sub_integral_exp_neg_mul_eq_integral_tail measurable_id hM_nn hs
      simp only [id_eq] at hid
      have h_int : ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * w t =
          (1 - ∫ x, Real.exp (-(s * x)) ∂M) / s := by
        have h_exp : ∫ x, Real.exp (-s * x) ∂M = ∫ x, Real.exp (-(s * x)) ∂M :=
          integral_congr_ae (ae_of_all _ fun x ↦ congrArg Real.exp (neg_mul s x))
        have h_tail : ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * w t =
            ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * M.real {x | t < x} :=
          setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [hw_eq t]
        rw [h_tail, ← h_exp, hid, mul_div_cancel_left₀ _ hs.ne']
      have h_pow : s ^ (-(1 - α)) = s ^ α / s := by
        rw [show -(1 - α) = α - 1 by ring, Real.rpow_sub hs, Real.rpow_one]
      dsimp only [Pi.div_apply]
      rw [h_int, h_pow]
      field_simp [hs.ne', hC.ne', (Real.rpow_pos_of_pos hs α).ne']
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      exact mul_ne_zero (Real.rpow_pos_of_pos hs _).ne' hC.ne'
  have h_kf := (karamata_feller_nhdsGT_zero_iff_atTop (sub_pos.mpr hα.2) hL₂
    hw_mono hw_lap).mp hlap_eq
  refine h_kf.congr_right (Eventually.of_forall fun x ↦ ?_)
  rw [show (1 - α) - 1 = -α by ring]
  ring

/-- Dominated convergence limit $\int_0^1 (1 - u)^{-\theta} (u \lambda^\gamma + 1)^p\,du \to
(1 - \theta)^{-1}$ as $\lambda \downarrow 0$ for $\theta < 1$, $\gamma > 0$, and $p \le 0$. -/
theorem tendsto_integral_one_sub_rpow_mul_add_one {θ γ : ℝ} (hθ : θ < 1) (hγ : 0 < γ)
    {p : ℝ} (hp : p ≤ 0) :
    Tendsto (fun lam : ℝ ↦ ∫ u in (0 : ℝ)..1, (1 - u) ^ (-θ) * (u * lam ^ γ + 1) ^ p)
      (𝓝[>] 0) (𝓝 (1 / (1 - θ))) := by
  have hint_lim : ∫ u in (0 : ℝ)..1, (1 - u) ^ (-θ) = 1 / (1 - θ) := by
    rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-θ)) 1, sub_self, sub_zero,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -θ)),
      Real.one_rpow, Real.zero_rpow (by linarith : -θ + 1 ≠ 0), sub_zero]
    ring
  rw [← hint_lim]
  have hint_dom : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ (-θ)) volume 0 1 := by
    have h1 := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := (1 : ℝ))
      (by linarith : (-1 : ℝ) < -θ)).comp_sub_left 1
    rw [sub_zero, sub_self] at h1
    exact h1.symm
  simp only [intervalIntegral.integral_of_le zero_le_one]
  refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ (1 - u) ^ (-θ))
    ?_ ?_ (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one |>.mp hint_dom) ?_
  · filter_upwards [self_mem_nhdsWithin] with lam _
    exact (by fun_prop : Measurable fun u : ℝ ↦
      (1 - u) ^ (-θ) * (u * lam ^ γ + 1) ^ p).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    refine (ae_restrict_mem measurableSet_Ioc).mono fun u (hu : u ∈ Ioc (0 : ℝ) 1) ↦ ?_
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
    have hbase : 1 ≤ u * lam ^ γ + 1 :=
      le_add_of_nonneg_left (mul_nonneg hu.1.le (Real.rpow_nonneg hlam.le γ))
    have hpow_le : (u * lam ^ γ + 1) ^ p ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hbase hp
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg h1u _)
      (Real.rpow_nonneg (by positivity) _))]
    exact mul_le_of_le_one_right (Real.rpow_nonneg h1u _) hpow_le
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun u _ ↦ ?_
    have hp0 : Tendsto (fun lam : ℝ ↦ lam ^ γ) (𝓝[>] 0) (𝓝 0) := by
      have h := ((continuousAt_id (x := (0 : ℝ))).rpow_const (Or.inr hγ.le)).tendsto
      rw [id, Real.zero_rpow hγ.ne'] at h
      exact h.mono_left nhdsWithin_le_nhds
    have h_inner : Tendsto (fun lam : ℝ ↦ u * lam ^ γ + 1) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds.mul hp0).add tendsto_const_nhds
    have h_rpow : Tendsto (fun lam : ℝ ↦ (u * lam ^ γ + 1) ^ p) (𝓝[>] 0) (𝓝 1) := by
      simpa using (h_inner.rpow_const (Or.inl one_ne_zero))
    simpa using tendsto_const_nhds.mul h_rpow

/-- Feller Tauberian tail decay for $D_1(\theta, \alpha, \gamma)$ (Comment 5.5-(i)). -/
theorem tail_branchingBetaPowerLimitMeasure {θ α γ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioc (0 : ℝ) 1) (hγ : γ ∈ Ioc (0 : ℝ) 1)
    (hαγ : α / γ < 1) :
    (fun x : ℝ ↦ 1 - cdf (branchingBetaPowerLimitMeasure θ α γ) x) ~[atTop]
      (fun x ↦ x ^ (-α) / (Real.Gamma (1 - α) * (1 - θ) *
        ProbabilityTheory.beta (1 - θ) (1 - α / γ))) := by
  have hα1 : α < 1 := ((div_lt_one hγ.1).mp hαγ).trans_le hγ.2
  have _ := isProbabilityMeasure_branchingBetaPowerLimitMeasure hθ hα hγ hαγ
  have hB : 0 < ProbabilityTheory.beta (1 - θ) (1 - α / γ) :=
    ProbabilityTheory.beta_pos (sub_pos.mpr hθ.2) (sub_pos.mpr hαγ)
  have hC : 0 < 1 / ((1 - θ) * ProbabilityTheory.beta (1 - θ) (1 - α / γ)) :=
    div_pos one_pos (mul_pos (sub_pos.mpr hθ.2) hB)
  have h_lim : Tendsto (fun lam : ℝ ↦
      (1 - ∫ x, Real.exp (-(lam * x)) ∂branchingBetaPowerLimitMeasure θ α γ) / lam ^ α)
      (𝓝[>] 0) (𝓝 (1 / ((1 - θ) * ProbabilityTheory.beta (1 - θ) (1 - α / γ)))) := by
    have h_int := (tendsto_integral_one_sub_rpow_mul_add_one hθ.2 hγ.1
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.1.le) hγ.1.le)).div_const
      (ProbabilityTheory.beta (1 - θ) (1 - α / γ))
    rw [div_div] at h_int
    refine h_int.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    rw [integral_exp_neg_mul_branchingBetaPowerLimitMeasure hθ hα hγ hαγ hlam.le]
    set I := ∫ u in (0 : ℝ)..1, (1 - u) ^ (-θ) * (u * lam ^ γ + 1) ^ (-α / γ)
    have hlamα : lam ^ α ≠ 0 := (Real.rpow_pos_of_pos hlam α).ne'
    calc I / ProbabilityTheory.beta (1 - θ) (1 - α / γ)
        = (lam ^ α / ProbabilityTheory.beta (1 - θ) (1 - α / γ) * I) / lam ^ α := by
            field_simp [hlamα, hB.ne']
      _ = (1 - (1 - lam ^ α / ProbabilityTheory.beta (1 - θ) (1 - α / γ) * I)) / lam ^ α := by
            ring
  refine (feller_tauberian_tail_of_div_tendsto
    (branchingBetaPowerLimitMeasure_Iio_zero hθ hα hγ hαγ)
    ⟨hα.1, hα1⟩ hC h_lim).congr_right (Eventually.of_forall fun x ↦ ?_)
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Feller Tauberian tail decay for $D_2(\theta, \alpha, \gamma)$ (Comment 5.5-(ii)). -/
theorem tail_branchingCompoundLimitMeasure {K θ α γ : ℝ} (hK : 0 < K)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioc (0 : ℝ) 1) (hγ : γ ∈ Ioc (0 : ℝ) 1)
    (hsum : θ + α / γ = 1) :
    (fun x : ℝ ↦ 1 - cdf (branchingCompoundLimitMeasure K θ α γ) x) ~[atTop]
      (fun x ↦ K * x ^ (-α) / (Real.Gamma (1 - α) * (1 - θ) *
        (1 - Real.exp (-(K * ProbabilityTheory.beta θ (1 - θ)))))) := by
  have hαγ : α / γ < 1 := by linarith [hθ.1]
  have hα1 : α < 1 := ((div_lt_one hγ.1).mp hαγ).trans_le hγ.2
  have _ := isProbabilityMeasure_branchingCompoundLimitMeasure hK hθ hα hγ hαγ
  have hB : 0 < ProbabilityTheory.beta θ (1 - θ) :=
    ProbabilityTheory.beta_pos hθ.1 (sub_pos.mpr hθ.2)
  have hden : 0 < 1 - Real.exp (-(K * ProbabilityTheory.beta θ (1 - θ))) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  let C : ℝ := K / ((1 - θ) * (1 - Real.exp (-(K * ProbabilityTheory.beta θ (1 - θ)))))
  have hC : 0 < C := div_pos hK (mul_pos (sub_pos.mpr hθ.2) hden)
  let J : ℝ → ℝ := fun lam ↦
    K * lam ^ α * ∫ u in (0 : ℝ)..1, (1 - u) ^ (-θ) * (u * lam ^ γ + 1) ^ (θ - 1)
  have h_int := tendsto_integral_one_sub_rpow_mul_add_one hθ.2 hγ.1 (sub_nonpos.mpr hθ.2.le)
  have hJ_div : Tendsto (fun lam : ℝ ↦ J lam / lam ^ α) (𝓝[>] 0) (𝓝 (K / (1 - θ))) := by
    have hmul := (tendsto_const_nhds (x := K)).mul h_int
    rw [show K * (1 / (1 - θ)) = K / (1 - θ) by ring] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    dsimp only [J]
    set I := ∫ u in (0 : ℝ)..1, (1 - u) ^ (-θ) * (u * lam ^ γ + 1) ^ (θ - 1)
    field_simp [(Real.rpow_pos_of_pos hlam α).ne']
  have hα0 : Tendsto (fun lam : ℝ ↦ lam ^ α) (𝓝[>] 0) (𝓝 0) := by
    have h0 := ((continuousAt_id (x := (0 : ℝ))).rpow_const (Or.inr hα.1.le)).tendsto
    rw [id, Real.zero_rpow hα.1.ne'] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hJ0 : Tendsto J (𝓝[>] 0) (𝓝 0) := by
    have h1 := ((tendsto_const_nhds (x := K)).mul hα0).mul h_int
    rw [mul_zero, zero_mul] at h1
    exact h1
  have h_exp_div : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x)) / x) (𝓝[>] 0) (𝓝 1) := by
    have hd : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) 1 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub
        ((Real.hasDerivAt_exp (-(0 : ℝ))).comp 0 (hasDerivAt_neg 0))
    refine (hd.tendsto_slope_zero.mono_left (nhdsWithin_mono _ fun _ hx ↦ ne_of_gt hx)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    simp [div_eq_mul_inv, mul_comm]
  have hJ_pos : ∀ᶠ lam in 𝓝[>] (0 : ℝ), J lam ∈ Ioi (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    have h_dom : IntervalIntegrable
        (fun u : ℝ ↦ (1 - u) ^ (-θ) * (u * lam ^ γ + 1) ^ (θ - 1)) volume 0 1 := by
      have h1 := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := (1 : ℝ))
        (by linarith [hθ.2] : (-1 : ℝ) < -θ)).comp_sub_left 1
      rw [sub_zero, sub_self] at h1
      refine h1.symm.mono_fun (by fun_prop : Measurable _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      rw [uIoc_of_le zero_le_one] at hu
      have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
      have hbase : 1 ≤ u * lam ^ γ + 1 :=
        le_add_of_nonneg_left (mul_nonneg hu.1.le (Real.rpow_nonneg hlam.le γ))
      have hle : (u * lam ^ γ + 1) ^ (θ - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hbase (sub_nonpos.mpr hθ.2.le)
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg h1u _) (Real.rpow_nonneg (by positivity) _)),
        abs_of_nonneg (Real.rpow_nonneg h1u _)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg h1u _) hle
    have h_half_pos : 0 < ∫ u in (0 : ℝ)..(1 / 2),
        (1 - u) ^ (-θ) * (u * lam ^ γ + 1) ^ (θ - 1) := by
      refine intervalIntegral.integral_pos (by norm_num) (ContinuousOn.mul ?_ ?_) ?_
        ⟨1 / 4, by norm_num, ?_⟩
      · exact (continuousOn_const.sub continuousOn_id).rpow_const
          fun u hu ↦ Or.inl (by linarith [hu.2] : 1 - u ≠ 0)
      · exact ((continuousOn_id.mul continuousOn_const).add continuousOn_const).rpow_const
          fun u hu ↦ Or.inl (by
            have : 0 ≤ u * lam ^ γ := mul_nonneg hu.1 (Real.rpow_pos_of_pos hlam γ).le
            linarith : u * lam ^ γ + 1 ≠ 0)
      · intro u hu
        exact mul_nonneg (Real.rpow_nonneg (by linarith [hu.2]) _)
          (Real.rpow_nonneg (by
            have : 0 ≤ u * lam ^ γ := mul_nonneg hu.1.le (Real.rpow_pos_of_pos hlam γ).le
            linarith) _)
      · refine mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos ?_ _)
        have : 0 < (1 / 4 : ℝ) * lam ^ γ := mul_pos (by norm_num) (Real.rpow_pos_of_pos hlam γ)
        linarith
    have h_le : ∫ u in (0 : ℝ)..(1 / 2), (1 - u) ^ (-θ) * (u * lam ^ γ + 1) ^ (θ - 1) ≤
        ∫ u in (0 : ℝ)..1, (1 - u) ^ (-θ) * (u * lam ^ γ + 1) ^ (θ - 1) := by
      refine intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
        ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_) h_dom
      exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _)
        (Real.rpow_nonneg (add_nonneg (mul_nonneg hu.1.le (Real.rpow_nonneg hlam.le γ))
          zero_le_one) _)
    exact mul_pos (mul_pos hK (Real.rpow_pos_of_pos hlam α)) (h_half_pos.trans_le h_le)
  have h_lim : Tendsto (fun lam : ℝ ↦
      (1 - ∫ x, Real.exp (-(lam * x)) ∂branchingCompoundLimitMeasure K θ α γ) / lam ^ α)
      (𝓝[>] 0) (𝓝 C) := by
    have h_prod :=
      ((h_exp_div.comp (tendsto_nhdsWithin_iff.mpr ⟨hJ0, hJ_pos⟩)).mul hJ_div).div_const
        (1 - Real.exp (-(K * ProbabilityTheory.beta θ (1 - θ))))
    rw [one_mul, div_div] at h_prod
    refine h_prod.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hJ_pos] with lam (hlam : 0 < lam) (hJp : 0 < J lam)
    rw [integral_exp_neg_mul_branchingCompoundLimitMeasure_of_add_eq_one
      hK hθ hα hγ hsum hlam.le]
    dsimp only [Function.comp_apply, J]
    set I := ∫ u in (0 : ℝ)..1, (1 - u) ^ (-θ) * (u * lam ^ γ + 1) ^ (θ - 1)
    have heq : -K * lam ^ α * I = -(J lam) := by dsimp only [J, I]; ring
    rw [heq]
    have hlamα : lam ^ α ≠ 0 := (Real.rpow_pos_of_pos hlam α).ne'
    calc (1 - Real.exp (-(J lam))) / J lam * (J lam / lam ^ α) /
          (1 - Real.exp (-(K * ProbabilityTheory.beta θ (1 - θ))))
        = (1 - Real.exp (-(J lam))) / (1 - Real.exp (-(K * ProbabilityTheory.beta θ (1 - θ)))) /
            lam ^ α := by field_simp [hJp.ne', hden.ne', hlamα]
      _ = (1 - (1 - (1 - Real.exp (-(J lam))) /
            (1 - Real.exp (-K * ProbabilityTheory.beta θ (1 - θ))))) / lam ^ α := by
            rw [neg_mul]; ring
  refine (feller_tauberian_tail_of_div_tendsto
    (branchingCompoundLimitMeasure_Iio_zero hθ hα hγ hαγ)
    ⟨hα.1, hα1⟩ hC h_lim).congr_right (Eventually.of_forall fun x ↦ ?_)
  dsimp only [C]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- If `Y t ω : ℕ`, `a t → ∞`, and `P {ω | 0 < Y t ω} → 0`, then the normalized law
`(P.map (fun ω ↦ (Y t ω : ℝ) / a t))` converges in `cdf` at every `x : ℝ` to `δ₀`. -/
theorem tendsto_cdf_div_dirac_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℝ → Ω → ℕ} {a : ℝ → ℝ}
    (hY : ∀ t, Measurable (Y t)) (ha : Tendsto a atTop atTop)
    (hP : Tendsto (fun t ↦ P.real {ω | 0 < Y t ω}) atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun t ↦ cdf (P.map (fun ω ↦ (Y t ω : ℝ) / a t)) x)
      atTop (𝓝 (cdf (Measure.dirac 0) x)) := by
  have hmeas : ∀ t : ℝ, Measurable (fun ω ↦ (Y t ω : ℝ) / a t) :=
    fun t ↦ (measurable_from_top.comp (hY t)).div_const (a t)
  by_cases hx : x < 0
  · rw [cdf_eq_real, Measure.real_def, Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_of_notMem (not_le.mpr hx), ENNReal.toReal_zero]
    refine tendsto_const_nhds.congr' ((ha.eventually (eventually_gt_atTop 0)).mono
      fun t hat ↦ ?_)
    dsimp only; rw [cdf_eq_real, Measure.real_def, Measure.map_apply (hmeas t) measurableSet_Iic,
      show (fun ω ↦ (Y t ω : ℝ) / a t) ⁻¹' Iic x = ∅ from
        eq_empty_of_forall_notMem fun ω hω ↦
          not_lt.mpr (div_nonneg (Nat.cast_nonneg _) hat.le) (lt_of_le_of_lt hω hx),
      measure_empty, ENNReal.toReal_zero]
  · have hx0 : 0 ≤ x := not_lt.mp hx
    rw [cdf_eq_real, Measure.real_def, Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_of_mem hx0, Pi.one_apply, ENNReal.toReal_one]
    have h_low : Tendsto (fun t ↦ 1 - P.real {ω | 0 < Y t ω}) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hP
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low tendsto_const_nhds ?_
      (Eventually.of_forall fun t ↦ by
        have _ : IsProbabilityMeasure (P.map (fun ω ↦ (Y t ω : ℝ) / a t)) :=
          (Measure.isProbabilityMeasure_map_iff (hmeas t).aemeasurable).mpr inferInstance
        exact cdf_le_one _ x)
    filter_upwards [ha.eventually (eventually_gt_atTop 0)] with t hat
    have hm : MeasurableSet {ω | 0 < Y t ω} := (hY t) measurableSet_Ioi
    have h_compl : P.real {ω | Y t ω = 0} = 1 - P.real {ω | 0 < Y t ω} := by
      rw [show {ω | Y t ω = 0} = {ω | 0 < Y t ω}ᶜ by ext ω; simp [Nat.pos_iff_ne_zero],
        measureReal_compl hm, probReal_univ]
    rw [← h_compl, cdf_eq_real, Measure.real_def, Measure.real_def,
      Measure.map_apply (hmeas t) measurableSet_Iic]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω (hω : _ = 0) ↦ ?_)
    change (Y t ω : ℝ) / a t ≤ x
    rw [hω, Nat.cast_zero, zero_div]; exact hx0

end Papers.arxiv_2501_03270
