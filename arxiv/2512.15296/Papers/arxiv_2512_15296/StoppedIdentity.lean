module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Ceci, Luca Semerari, "Explicit
   Solution to a government debt reduction problem: a stochastic control approach",
   arXiv:2512.15296 (v1), https://arxiv.org/abs/2512.15296. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15296.ItoRepresentation

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.BrownianMotion.ExponentialMartingale
import TauCeti.Probability.BrownianMotion.RunningMaximum
import TauCeti.Probability.Process.TimeMeasure

/-!
# Stopped Finite-Horizon Itô Identity and Localization Bounds

This module provides the finite-horizon stochastic calculus infrastructure supporting the HJB
Verification Theorem (Theorem 3.1) of Ceci and Semerari (`arXiv:2512.15296v1`):

1. **Deterministic integration by parts (`exp_neg_mul_integral_ibp`)** and **running-maximum
   envelopes (`integrable_iSup_exponentialMartingale`, `debtRatio_rpow_le_runningMax`,
   `abs_w_debtRatio_le_runningMax`)** for `w(X_t^{u, x})` under `|w(x)| ≤ C₁ (1 + x^m)`.
2. **Simultaneous localization (`locallyBrownianIntegrable_markovGenerator`,
   `exists_simultaneous_localization`)**: constructing a single monotone localizing sequence `τ_n`
   rendering both `w'(X_t) X_t σ` and `\mathcal{L}^{u_t} w(X_t)` globally `BrownianIntegrable`.
3. **Finite-horizon stopped identity (`finite_horizon_stopped_identity`)**: exact expectation
   identity for `e^{-λ T} w(X_{T ∧ τ}) - w(x)` via Fubini's theorem and martingale vanishing.

## Main declarations

* `Papers.arxiv_2512_15296.integrable_iSup_exponentialMartingale`
* `Papers.arxiv_2512_15296.debtRatio_rpow_le_runningMax`
* `Papers.arxiv_2512_15296.abs_w_debtRatio_le_runningMax`
* `Papers.arxiv_2512_15296.locallyBrownianIntegrable_markovGenerator`
* `Papers.arxiv_2512_15296.exists_simultaneous_localization`
* `Papers.arxiv_2512_15296.finite_horizon_stopped_identity`

## Source correspondence

* `main.tex` (`arXiv:2512.15296v1`):
  * Theorem 3.1 (`\label{VT}`, lines 509–527) localization and Dynkin-type expectation step.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2512_15296

/-! ### 1. Deterministic integration by parts and running-maximum envelopes -/

private lemma exp_neg_mul_integral_ibp {lam w₀ : ℝ} {T : ℝ≥0} {a : ℝ → ℝ}
    (ha : IntegrableOn a (Ioc (0 : ℝ) (T : ℝ)) volume) :
    Real.exp (-lam * (T : ℝ)) * (w₀ + ∫ s in Ioc (0 : ℝ) (T : ℝ), a s) - w₀ =
      ∫ t in Ioc (0 : ℝ) (T : ℝ),
        Real.exp (-lam * t) * (a t - lam * (w₀ + ∫ s in Ioc (0 : ℝ) t, a s)) := by
  let μT : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
  have : IsFiniteMeasure μT :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let F : ℝ → ℝ → ℝ := fun t s ↦ if s ≤ t then lam * Real.exp (-lam * t) * a s else 0
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μT.prod μT) := by
    have hm_set : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      measurableSet_le measurable_snd measurable_fst
    have hm_fn : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ lam * Real.exp (-lam * p.1) * a p.2)
        (μT.prod μT) :=
      ((Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_fst)).const_mul lam).aestronglyMeasurable.mul
        ha.aestronglyMeasurable.comp_snd
    exact hm_fn.indicator hm_set |>.congr (.of_forall fun p ↦ by
      simp only [Function.uncurry, F, indicator_apply, mem_ofPred_eq])
  have hF_int : Integrable (Function.uncurry F) (μT.prod μT) := by
    let B : ℝ := |lam| * Real.exp (|lam| * (T : ℝ))
    have hB : 0 ≤ B := by positivity
    have hdom : Integrable (fun p : ℝ × ℝ ↦ B * ‖a p.2‖) (μT.prod μT) :=
      (ha.norm.const_mul B).comp_snd μT
    refine hdom.mono' hF_meas ?_
    have hprod : μT.prod μT =
        (volume.prod volume).restrict (Ioc (0 : ℝ) (T : ℝ) ×ˢ Ioc (0 : ℝ) (T : ℝ)) :=
      Measure.prod_restrict _ _
    rw [hprod]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p ⟨ht, hs⟩
    dsimp [Function.uncurry, F]
    by_cases hst : p.2 ≤ p.1
    · simp only [hst, ↓reduceIte, abs_mul, Real.abs_exp]
      have hle1 : -lam * p.1 ≤ |lam| * (T : ℝ) := by
        calc -lam * p.1 ≤ |lam| * p.1 := mul_le_mul_of_nonneg_right (neg_le_abs lam) ht.1.le
          _ ≤ |lam| * (T : ℝ) := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg lam)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle1) (abs_nonneg lam)) (abs_nonneg _)
    · simp only [hst, ↓reduceIte, abs_zero]
      exact mul_nonneg hB (abs_nonneg (a p.2))
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have hleft (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) (T : ℝ)) :
      (∫ s, F t s ∂μT) = lam * Real.exp (-lam * t) * (∫ s in Ioc (0 : ℝ) t, a s) := by
    have hset : Iic t ∩ Ioc (0 : ℝ) (T : ℝ) = Ioc (0 : ℝ) t := by
      ext s
      simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun ⟨hst, hs0, _⟩ ↦ ⟨hs0, hst⟩, fun ⟨hs0, hst⟩ ↦ ⟨hst, hs0, hst.trans ht.2⟩⟩
    have hind : (fun s ↦ F t s) = (Iic t).indicator (fun s ↦ lam * Real.exp (-lam * t) * a s) := by
      ext s
      simp only [F, indicator_apply, mem_Iic]
    rw [hind, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      hset, integral_const_mul]
  have hright (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (T : ℝ)) :
      (∫ t, F t s ∂μT) = a s * (Real.exp (-lam * s) - Real.exp (-lam * (T : ℝ))) := by
    have hset : Ici s ∩ Ioc (0 : ℝ) (T : ℝ) = Icc s (T : ℝ) := by
      ext t
      simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
      exact ⟨fun ⟨hst, _, htT⟩ ↦ ⟨hst, htT⟩,
        fun ⟨hst, htT⟩ ↦ ⟨hst, hs.1.trans_le hst, htT⟩⟩
    have hind : (fun t ↦ F t s) = (Ici s).indicator (fun t ↦ lam * Real.exp (-lam * t) * a s) := by
      ext t
      simp only [F, indicator_apply, mem_Ici]
    rw [hind, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      hset, integral_Icc_eq_integral_Ioc]
    have hftc : (∫ t in s..(T : ℝ), lam * Real.exp (-lam * t) * a s) =
        a s * (Real.exp (-lam * s) - Real.exp (-lam * (T : ℝ))) := by
      have hderiv : ∀ t ∈ uIcc s (T : ℝ),
          HasDerivAt (fun r : ℝ ↦ -Real.exp (-lam * r) * a s)
            (lam * Real.exp (-lam * t) * a s) t := by
        intro t _
        have hd1 : HasDerivAt (fun r : ℝ ↦ -lam * r) (-lam) t := by
          simpa [neg_mul] using (hasDerivAt_id t).const_mul (-lam)
        have hd2 : HasDerivAt (fun r : ℝ ↦ -Real.exp (-lam * r) * a s)
            (-(Real.exp (-lam * t) * (-lam)) * a s) t :=
          ((Real.hasDerivAt_exp _).comp t hd1).neg.mul_const (a s)
        exact hd2.congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul lam |>.mul_const
          _).intervalIntegrable _ _)]
      ring
    rw [← intervalIntegral.integral_of_le hs.2, hftc]
  have hfubini_eq :
      (∫ t in Ioc (0 : ℝ) (T : ℝ), lam * Real.exp (-lam * t) * (∫ s in Ioc (0 : ℝ) t, a s)) =
        (∫ s in Ioc (0 : ℝ) (T : ℝ), Real.exp (-lam * s) * a s) -
          Real.exp (-lam * (T : ℝ)) * (∫ s in Ioc (0 : ℝ) (T : ℝ), a s) := by
    have hl : (∫ t, ∫ s, F t s ∂μT ∂μT) =
        ∫ t in Ioc (0 : ℝ) (T : ℝ), lam * Real.exp (-lam * t) * (∫ s in Ioc (0 : ℝ) t, a s) :=
      setIntegral_congr_fun measurableSet_Ioc hleft
    have hr : (∫ s, ∫ t, F t s ∂μT ∂μT) =
        ∫ s in Ioc (0 : ℝ) (T : ℝ), a s * (Real.exp (-lam * s) - Real.exp (-lam * (T : ℝ))) :=
      setIntegral_congr_fun measurableSet_Ioc hright
    rw [hl, hr] at hswap
    have hi1 : IntegrableOn (fun s ↦ Real.exp (-lam * s) * a s) (Ioc (0 : ℝ) (T : ℝ)) volume := by
      refine (ha.norm.const_mul (Real.exp (|lam| * (T : ℝ)))).mono'
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
          ha.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
      calc -lam * s ≤ |lam| * s := mul_le_mul_of_nonneg_right (neg_le_abs lam) hs.1.le
        _ ≤ |lam| * (T : ℝ) := mul_le_mul_of_nonneg_left hs.2 (abs_nonneg lam)
    have hi2 : IntegrableOn (fun s ↦ Real.exp (-lam * (T : ℝ)) * a s)
        (Ioc (0 : ℝ) (T : ℝ)) volume := ha.const_mul _
    have heq_rhs :
        (∫ s in Ioc (0 : ℝ) (T : ℝ), a s * (Real.exp (-lam * s) - Real.exp (-lam * (T : ℝ)))) =
          (∫ s in Ioc (0 : ℝ) (T : ℝ), Real.exp (-lam * s) * a s) -
            Real.exp (-lam * (T : ℝ)) * (∫ s in Ioc (0 : ℝ) (T : ℝ), a s) := by
      rw [← integral_const_mul, ← integral_sub hi1 hi2]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      ring
    rw [hswap, heq_rhs]
  have hw₀_eq : Real.exp (-lam * (T : ℝ)) * w₀ - w₀ =
      ∫ t in Ioc (0 : ℝ) (T : ℝ), Real.exp (-lam * t) * (-lam * w₀) := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) (T : ℝ),
        HasDerivAt (fun r : ℝ ↦ Real.exp (-lam * r) * w₀)
          (Real.exp (-lam * t) * (-lam * w₀)) t := by
      intro t _
      have hd1 : HasDerivAt (fun r : ℝ ↦ -lam * r) (-lam) t := by
        simpa [neg_mul] using (hasDerivAt_id t).const_mul (-lam)
      have hd2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-lam * r) * w₀)
          ((Real.exp (-lam * t) * (-lam)) * w₀) t :=
        ((Real.hasDerivAt_exp _).comp t hd1).mul_const w₀
      exact hd2.congr_deriv (by ring)
    rw [← intervalIntegral.integral_of_le T.coe_nonneg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul_const
          _).intervalIntegrable _ _)]
    simp
  have hsum_int1 : IntegrableOn (fun t ↦ Real.exp (-lam * t) * a t)
      (Ioc (0 : ℝ) (T : ℝ)) volume := by
    refine (ha.norm.const_mul (Real.exp (|lam| * (T : ℝ)))).mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        ha.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    calc -lam * t ≤ |lam| * t := mul_le_mul_of_nonneg_right (neg_le_abs lam) ht.1.le
      _ ≤ |lam| * (T : ℝ) := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg lam)
  have hsum_int2 : IntegrableOn
      (fun t ↦ Real.exp (-lam * t) * (lam * (w₀ + ∫ s in Ioc (0 : ℝ) t, a s)))
      (Ioc (0 : ℝ) (T : ℝ)) volume := by
    have ha_icc : IntegrableOn a (Icc (0 : ℝ) (T : ℝ)) volume := by
      rw [IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      exact ha
    have hcontA : ContinuousOn (fun t : ℝ ↦ ∫ s in Ioc (0 : ℝ) t, a s) (Icc (0 : ℝ) (T : ℝ)) :=
      (intervalIntegral.continuousOn_primitive_Icc ha_icc).congr fun t _ ↦
        integral_Icc_eq_integral_Ioc.symm
    have hcont_all : ContinuousOn
        (fun t : ℝ ↦ Real.exp (-lam * t) * (lam * (w₀ + ∫ s in Ioc (0 : ℝ) t, a s)))
        (Icc (0 : ℝ) (T : ℝ)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (continuousOn_const.mul (continuousOn_const.add hcontA))
    exact hcont_all.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsum_int3 : IntegrableOn (fun t ↦ Real.exp (-lam * t) * (-lam * w₀))
      (Ioc (0 : ℝ) (T : ℝ)) volume :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul_const
      _).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsum_int4 : IntegrableOn
      (fun t ↦ lam * Real.exp (-lam * t) * (∫ s in Ioc (0 : ℝ) t, a s))
      (Ioc (0 : ℝ) (T : ℝ)) volume := by
    have heq : (fun t ↦ lam * Real.exp (-lam * t) * (∫ s in Ioc (0 : ℝ) t, a s)) =
        fun t ↦ Real.exp (-lam * t) * (lam * (w₀ + ∫ s in Ioc (0 : ℝ) t, a s)) +
          Real.exp (-lam * t) * (-lam * w₀) := by
      ext t
      ring
    rw [heq]
    exact hsum_int2.add hsum_int3
  have h43 :
      (∫ t in Ioc (0 : ℝ) (T : ℝ), lam * Real.exp (-lam * t) * (∫ s in Ioc (0 : ℝ) t, a s)) -
        (∫ t in Ioc (0 : ℝ) (T : ℝ), Real.exp (-lam * t) * (-lam * w₀)) =
      ∫ t in Ioc (0 : ℝ) (T : ℝ),
        Real.exp (-lam * t) * (lam * (w₀ + ∫ s in Ioc (0 : ℝ) t, a s)) := by
    rw [← integral_sub hsum_int4 hsum_int3]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    ring
  have h12 :
      (∫ t in Ioc (0 : ℝ) (T : ℝ), Real.exp (-lam * t) * a t) -
        (∫ t in Ioc (0 : ℝ) (T : ℝ),
          Real.exp (-lam * t) * (lam * (w₀ + ∫ s in Ioc (0 : ℝ) t, a s))) =
      ∫ t in Ioc (0 : ℝ) (T : ℝ),
        Real.exp (-lam * t) * (a t - lam * (w₀ + ∫ s in Ioc (0 : ℝ) t, a s)) := by
    rw [← integral_sub hsum_int1 hsum_int2]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    ring
  have hexp : Real.exp (-lam * (T : ℝ)) * (w₀ + ∫ s in Ioc (0 : ℝ) (T : ℝ), a s) =
      Real.exp (-lam * (T : ℝ)) * w₀ +
        Real.exp (-lam * (T : ℝ)) * ∫ s in Ioc (0 : ℝ) (T : ℝ), a s :=
    mul_add _ _ _
  linarith [hw₀_eq, hfubini_eq, h43, h12, hexp]

private lemma iSup_le_ofReal_eq_rat {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) :
    (⨆ (t : ℝ≥0) (_ : t ≤ T), ENNReal.ofReal (f t)) =
      ⨆ (q : ℚ) (_ : (q : ℝ).toNNReal ≤ T), ENNReal.ofReal (f (q : ℝ).toNNReal) := by
  refine le_antisymm ?_ ?_
  · have hfin_sup :
        (⨆ (r : ℚ) (_ : (r : ℝ).toNNReal ≤ T), ENNReal.ofReal (f (r : ℝ).toNNReal)) ≠ ∞ := by
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).bddAbove_image hf.continuousOn
      refine ne_of_lt (lt_of_le_of_lt (iSup₂_le fun r hr ↦ ?_) (ENNReal.ofReal_lt_top (r := M)))
      exact ENNReal.ofReal_le_ofReal (hM ⟨(r : ℝ).toNNReal, ⟨bot_le, hr⟩, rfl⟩)
    refine iSup₂_le fun t ht ↦ ?_
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from bot_le) with h0 | ht0
    · rw [← h0]
      exact le_iSup₂_of_le (0 : ℚ) (by simp) (by simp)
    · rw [ENNReal.ofReal_le_iff_le_toReal hfin_sup]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := t)) ε hε
      let lo : ℝ := max 0 ((t : ℝ) - δ / 2)
      have hlo_lt : lo < (t : ℝ) := max_lt (NNReal.coe_pos.mpr ht0) (by linarith)
      obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hlo_lt
      have hq0 : (0 : ℝ) ≤ q := (le_max_left 0 _).trans hq_lo.le
      have hq_nn_le : (q : ℝ).toNNReal ≤ t := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]
        exact hq_hi.le
      have hq_dist : dist (q : ℝ).toNNReal t < δ := by
        rw [NNReal.dist_eq, Real.coe_toNNReal _ hq0, abs_of_nonpos (sub_nonpos.mpr hq_hi.le),
          neg_sub]
        have h1 : (t : ℝ) - δ / 2 ≤ lo := le_max_right _ _
        linarith
      have hfq : f t ≤ f (q : ℝ).toNNReal + ε := by
        have h1 := (abs_lt.mp (by simpa [Real.dist_eq] using hdist hq_dist)).1
        linarith
      have hle_sup : ENNReal.ofReal (f (q : ℝ).toNNReal) ≤
          ⨆ (r : ℚ) (_ : (r : ℝ).toNNReal ≤ T), ENNReal.ofReal (f (r : ℝ).toNNReal) :=
        le_iSup₂ (f := fun (r : ℚ) (_ : (r : ℝ).toNNReal ≤ T) ↦ ENNReal.ofReal (f (r : ℝ).toNNReal))
          q (hq_nn_le.trans ht)
      have htoReal_le : f (q : ℝ).toNNReal ≤
          (⨆ (r : ℚ) (_ : (r : ℝ).toNNReal ≤ T), ENNReal.ofReal (f (r : ℝ).toNNReal)).toReal := by
        rw [← ENNReal.ofReal_le_iff_le_toReal hfin_sup]
        exact hle_sup
      linarith
  · exact iSup₂_le fun q hq ↦ le_iSup₂ (f := fun (t : ℝ≥0) (_ : t ≤ T) ↦ ENNReal.ofReal (f t))
      (q : ℝ).toNNReal hq

/-- Integrability of the running supremum of `exponentialMartingale θ W` on `[0, T]`. -/
theorem integrable_iSup_exponentialMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (θ : ℝ) (T : ℝ≥0) :
    Integrable (fun ω ↦
      (⨆ (t : ℝ≥0) (_ : t ≤ T), ENNReal.ofReal (exponentialMartingale θ W t ω)).toReal) P := by
  have hlt : (∫⁻ ω, ⨆ (t : ℝ≥0) (_ : t ≤ T),
      ENNReal.ofReal (exponentialMartingale θ W t ω) ∂P) < ∞ :=
    hW.lintegral_iSup_exponentialMartingale_lt_top
      (hcW.mono fun _ hc t _ ↦ hc.continuousAt.continuousWithinAt) θ
  have hmeas_q : Measurable (fun ω ↦ ⨆ (q : ℚ) (_ : (q : ℝ).toNNReal ≤ T),
      ENNReal.ofReal (exponentialMartingale θ W (q : ℝ).toNNReal ω)) := by
    refine Measurable.iSup fun q ↦ Measurable.iSup fun _ ↦ ?_
    have hWq : Measurable (fun ω ↦ W (q : ℝ).toNNReal ω) :=
      (hW.adapted (q : ℝ).toNNReal).mono (ℱ.le (q : ℝ).toNNReal) le_rfl
    have hZq : Measurable (fun ω ↦ exponentialMartingale θ W (q : ℝ).toNNReal ω) := by
      simp_rw [exponentialMartingale_def]
      exact Real.measurable_exp.comp ((measurable_const.mul hWq).sub measurable_const)
    exact ENNReal.measurable_ofReal.comp hZq
  have hae_eq :
      (fun ω ↦ ⨆ (t : ℝ≥0) (_ : t ≤ T), ENNReal.ofReal (exponentialMartingale θ W t ω)) =ᵐ[P]
      fun ω ↦ ⨆ (q : ℚ) (_ : (q : ℝ).toNNReal ≤ T),
        ENNReal.ofReal (exponentialMartingale θ W (q : ℝ).toNNReal ω) := by
    filter_upwards [hcW] with ω hcWω
    have hcontZ : Continuous (fun t : ℝ≥0 ↦ exponentialMartingale θ W t ω) := by
      simp_rw [exponentialMartingale_def]
      exact Real.continuous_exp.comp
        ((continuous_const.mul hcWω).sub
          ((continuous_const.mul NNReal.continuous_coe).div_const 2))
    exact iSup_le_ofReal_eq_rat hcontZ T
  have haem : AEStronglyMeasurable
      (fun ω ↦ ⨆ (t : ℝ≥0) (_ : t ≤ T), ENNReal.ofReal (exponentialMartingale θ W t ω)) P :=
    hmeas_q.aestronglyMeasurable.congr hae_eq.symm
  exact integrable_toReal_of_lintegral_ne_top haem.aemeasurable hlt.ne

/-- Running-maximum envelope for `(debtRatio W r σ g x u s ω)^m` over `s ≤ T`. -/
theorem debtRatio_rpow_le_runningMax {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (W : ℝ≥0 → Ω → ℝ) (r σ : ℝ) {U₁ U₂ : ℝ} (hr : 0 ≤ r)
    {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ} (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂)
    {x : ℝ} (hx : 0 < x) {u : ℝ≥0 → Ω → ℝ} (hu : IsAdmissiblePolicy ℱ U₁ U₂ u)
    {m : ℝ} (hm : 0 < m) {s T : ℝ≥0} (hsT : s ≤ T) {ω : Ω}
    (hcWω : Continuous (fun t ↦ W t ω)) :
    (debtRatio W r σ g x u s ω) ^ m ≤
      x ^ m * Real.exp (max (growthRateUpperBound r σ U₁ gBar₁ m) 0 * (T : ℝ)) *
        (⨆ (t : ℝ≥0) (_ : t ≤ T),
          ENNReal.ofReal (exponentialMartingale (m * σ) W t ω)).toReal := by
  have h2 := (debtRatio_rpow_le W hr hg hx hu hm s ω).trans_eq
    (upper_envelope_eq_exp_mul_exponentialMartingale W r σ U₁ gBar₁ x m s ω)
  have hexp_le : Real.exp (growthRateUpperBound r σ U₁ gBar₁ m * (s : ℝ)) ≤
      Real.exp (max (growthRateUpperBound r σ U₁ gBar₁ m) 0 * (T : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    calc growthRateUpperBound r σ U₁ gBar₁ m * (s : ℝ)
        ≤ max (growthRateUpperBound r σ U₁ gBar₁ m) 0 * (s : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) s.coe_nonneg
      _ ≤ max (growthRateUpperBound r σ U₁ gBar₁ m) 0 * (T : ℝ) :=
          mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hsT) (le_max_right _ _)
  have hZ_le_sup : ENNReal.ofReal (exponentialMartingale (m * σ) W s ω) ≤
      ⨆ (t : ℝ≥0) (_ : t ≤ T), ENNReal.ofReal (exponentialMartingale (m * σ) W t ω) :=
    le_iSup₂ (f := fun (t : ℝ≥0) (_ : t ≤ T) ↦ ENNReal.ofReal (exponentialMartingale (m * σ) W t ω))
      s hsT
  have hfin_sup : (⨆ (t : ℝ≥0) (_ : t ≤ T),
      ENNReal.ofReal (exponentialMartingale (m * σ) W t ω)) ≠ ∞ := by
    let f : ℝ≥0 → ℝ := fun t ↦ exponentialMartingale (m * σ) W t ω
    have hcont : Continuous f := by
      simp_rw [f, exponentialMartingale_def]
      exact Real.continuous_exp.comp
        ((continuous_const.mul hcWω).sub
          ((continuous_const.mul NNReal.continuous_coe).div_const 2))
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).bddAbove_image hcont.continuousOn
    refine ne_of_lt (lt_of_le_of_lt (iSup₂_le fun t ht ↦ ?_) (ENNReal.ofReal_lt_top (r := M)))
    exact ENNReal.ofReal_le_ofReal (hM ⟨t, ⟨bot_le, ht⟩, rfl⟩)
  have hZ_toReal : exponentialMartingale (m * σ) W s ω ≤
      (⨆ (t : ℝ≥0) (_ : t ≤ T),
        ENNReal.ofReal (exponentialMartingale (m * σ) W t ω)).toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin_sup]
    exact hZ_le_sup
  have hZ_nonneg : 0 ≤ exponentialMartingale (m * σ) W s ω :=
    (exponentialMartingale_pos (m * σ) W s ω).le
  calc (debtRatio W r σ g x u s ω) ^ m
      ≤ x ^ m * Real.exp (growthRateUpperBound r σ U₁ gBar₁ m * (s : ℝ)) *
          exponentialMartingale (m * σ) W s ω := h2
    _ ≤ x ^ m * Real.exp (max (growthRateUpperBound r σ U₁ gBar₁ m) 0 * (T : ℝ)) *
          exponentialMartingale (m * σ) W s ω := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hx.le m)) hZ_nonneg
    _ ≤ x ^ m * Real.exp (max (growthRateUpperBound r σ U₁ gBar₁ m) 0 * (T : ℝ)) *
          (⨆ (t : ℝ≥0) (_ : t ≤ T),
            ENNReal.ofReal (exponentialMartingale (m * σ) W t ω)).toReal := by
        exact mul_le_mul_of_nonneg_left hZ_toReal (by positivity)

/-- Running-maximum envelope for `|w (debtRatio W r σ g x u s ω)|` under polynomial growth. -/
theorem abs_w_debtRatio_le_runningMax {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (W : ℝ≥0 → Ω → ℝ) (r σ : ℝ) {U₁ U₂ : ℝ} (hr : 0 ≤ r)
    {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ} (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂)
    {x : ℝ} (hx : 0 < x) {u : ℝ≥0 → Ω → ℝ} (hu : IsAdmissiblePolicy ℱ U₁ U₂ u)
    {m C₁ : ℝ} (hm : 0 < m) (hC₁ : 0 < C₁) {w : ℝ → ℝ}
    (hw_bound : ∀ y : ℝ, 0 < y → |w y| ≤ C₁ * (1 + y ^ m))
    {s T : ℝ≥0} (hsT : s ≤ T) {ω : Ω} (hcWω : Continuous (fun t ↦ W t ω)) :
    |w (debtRatio W r σ g x u s ω)| ≤
      C₁ * (1 + x ^ m * Real.exp (max (growthRateUpperBound r σ U₁ gBar₁ m) 0 * (T : ℝ)) *
        (⨆ (t : ℝ≥0) (_ : t ≤ T),
          ENNReal.ofReal (exponentialMartingale (m * σ) W t ω)).toReal) := by
  have h1 := hw_bound _ (debtRatio_pos W r σ g hx u s ω)
  have h2 := debtRatio_rpow_le_runningMax W r σ hr hg hx hu hm hsT hcWω
  nlinarith

/-! ### 2. Simultaneous localization and finite-horizon stopped identity -/

/-- The Markov generator drift process `\mathcal{L}^{u_t} w(X_t^{u, x})` is
`LocallyBrownianIntegrable` for every `w ∈ C^2((0, ∞))`. -/
theorem locallyBrownianIntegrable_markovGenerator {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    (r σ : ℝ) {U₁ U₂ : ℝ} {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ}
    (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂)
    {x : ℝ} (hx : 0 < x) {u : ℝ≥0 → Ω → ℝ} (hu : IsAdmissiblePolicy ℱ U₁ U₂ u)
    {w : ℝ → ℝ} (hw_c2 : ContDiffOn ℝ 2 w (Ioi 0)) (hw_meas : Measurable w) :
    LocallyBrownianIntegrable ℱ P
      (fun t ω ↦ markovGenerator r σ g (u t ω) w (debtRatio W r σ g x u t ω)) := by
  let X := debtRatio W r σ g x u
  let driftW : ℝ≥0 → Ω → ℝ := fun t ω ↦ markovGenerator r σ g (u t ω) w (X t ω)
  have hX := isItoProcess_debtRatio hW hcW hWp r σ hg hx hu
  have hW_ito := isItoProcess_comp_debtRatio hW hcW hWp r σ hg hx hu hw_c2 hw_meas
  refine ⟨hW_ito.stronglyPredictable_drift, ?_⟩
  filter_upwards [hX.ae_continuous_X] with ω hcXω T
  have hne : (Icc (0 : ℝ≥0) T).Nonempty := ⟨0, left_mem_Icc.mpr bot_le⟩
  obtain ⟨t_min, ht_min_mem, ht_min⟩ := isCompact_Icc.exists_isMinOn hne hcXω.continuousOn
  obtain ⟨t_max, ht_max_mem, ht_max⟩ := isCompact_Icc.exists_isMaxOn hne hcXω.continuousOn
  let lo : ℝ := X t_min ω
  let hi : ℝ := X t_max ω
  have hlo : 0 < lo := debtRatio_pos W r σ g hx u t_min ω
  have hlohi : lo ≤ hi := ht_min ht_max_mem
  have hsub_ioi : Icc lo hi ⊆ Ioi (0 : ℝ) := fun y hy ↦ hlo.trans_le hy.1
  have hw1_cont : ContinuousOn (deriv w) (Icc lo hi) :=
    (hw_c2.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono hsub_ioi
  have hw2_cont : ContinuousOn (deriv (deriv w)) (Icc lo hi) := by
    have hderiv1 : ContDiffOn ℝ 1 (deriv w) (Ioi 0) := by
      have h2 : (2 : WithTop ℕ∞) = 1 + 1 := rfl
      rw [h2, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at hw_c2
      exact hw_c2.2.2
    exact (hderiv1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono hsub_ioi
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.bddAbove_image (f := fun y ↦ |deriv w y|) hw1_cont.norm
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.bddAbove_image (f := fun y ↦ |deriv (deriv w) y|)
    hw2_cont.norm
  let B_u : ℝ := |r| + max |gBar₁| |gBar₂| + max |(-U₁)| |U₂|
  let B_ω : ℝ := hi * B_u * M₁ + (1 / 2) * σ ^ 2 * hi ^ 2 * M₂
  have : IsFiniteMeasure ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) :=
    ⟨by rw [NNReal.comap_volume_restrict_Ioc_univ]; exact ENNReal.coe_lt_top⟩
  have hmeas_t : AEStronglyMeasurable (fun t : ℝ≥0 ↦ driftW t ω)
      ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) :=
    ((hW_ito.stronglyPredictable_drift.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  refine (memLp_const B_ω).mono hmeas_t ?_
  rw [NNReal.comap_volume_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have htT : t ∈ Icc (0 : ℝ≥0) T := ⟨bot_le, ht.2⟩
  have hmem : X t ω ∈ Icc lo hi := ⟨ht_min htT, ht_max htT⟩
  have hy_pos : 0 < X t ω := hlo.trans_le hmem.1
  have hw1_le : |deriv w (X t ω)| ≤ M₁ := hM₁ ⟨_, hmem, rfl⟩
  have hw2_le : |deriv (deriv w) (X t ω)| ≤ M₂ := hM₂ ⟨_, hmem, rfl⟩
  have hut := hu.2 t ω
  have hgt := hg.2.2.2 _ hut
  have habs_g : |g (u t ω)| ≤ max |gBar₁| |gBar₂| := by
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le gBar₁, hgt.1, le_max_left |gBar₁| |gBar₂|],
      hgt.2.trans ((le_abs_self gBar₂).trans (le_max_right _ _))⟩
  have habs_u : |u t ω| ≤ max |(-U₁)| |U₂| := by
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (-U₁), hut.1, le_max_left |(-U₁)| |U₂|],
      hut.2.trans ((le_abs_self U₂).trans (le_max_right _ _))⟩
  have hdr_le : |r - g (u t ω) - u t ω| ≤ B_u := by
    calc |r - g (u t ω) - u t ω|
        ≤ |r - g (u t ω)| + |u t ω| := abs_sub _ _
      _ ≤ |r| + |g (u t ω)| + |u t ω| := by linarith [abs_sub r (g (u t ω))]
      _ ≤ B_u := by dsimp [B_u]; linarith
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ ⟨lo, ⟨le_rfl, hlohi⟩, rfl⟩)
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ ⟨lo, ⟨le_rfl, hlohi⟩, rfl⟩)
  have hhi_nn : 0 ≤ hi := hlo.le.trans hlohi
  have hBu_nn : 0 ≤ B_u := by positivity
  have hBω_nn : 0 ≤ B_ω := by positivity
  have hdrift_le : |driftW t ω| ≤ B_ω := by
    dsimp [driftW]
    rw [markovGenerator_def]
    calc |X t ω * (r - g (u t ω) - u t ω) * deriv w (X t ω) +
          1 / 2 * σ ^ 2 * X t ω ^ 2 * deriv (deriv w) (X t ω)|
        ≤ |X t ω * (r - g (u t ω) - u t ω) * deriv w (X t ω)| +
          |1 / 2 * σ ^ 2 * X t ω ^ 2 * deriv (deriv w) (X t ω)| := abs_add_le _ _
      _ = X t ω * |r - g (u t ω) - u t ω| * |deriv w (X t ω)| +
          (1 / 2 * σ ^ 2 * X t ω ^ 2) * |deriv (deriv w) (X t ω)| := by
          rw [abs_mul, abs_mul, abs_of_pos hy_pos, abs_mul,
            abs_of_nonneg (by positivity : 0 ≤ 1 / 2 * σ ^ 2 * X t ω ^ 2)]
      _ ≤ hi * B_u * M₁ + (1 / 2 * σ ^ 2 * hi ^ 2) * M₂ := by
          have ht1 : X t ω * |r - g (u t ω) - u t ω| * |deriv w (X t ω)| ≤ hi * B_u * M₁ :=
            mul_le_mul (mul_le_mul hmem.2 hdr_le (abs_nonneg _) hhi_nn) hw1_le (abs_nonneg _)
              (mul_nonneg hhi_nn hBu_nn)
          have hsq : X t ω ^ 2 ≤ hi ^ 2 := sq_le_sq' (by linarith [hy_pos, hmem.2]) hmem.2
          have ht2 : (1 / 2 * σ ^ 2 * X t ω ^ 2) * |deriv (deriv w) (X t ω)| ≤
              (1 / 2 * σ ^ 2 * hi ^ 2) * M₂ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity)) hw2_le (abs_nonneg _)
              (by positivity)
          linarith
      _ = B_ω := rfl
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hBω_nn]
  exact hdrift_le

/-- Simultaneous localization of two `LocallyBrownianIntegrable` processes by a single monotone
strictly positive localizing sequence. -/
theorem exists_simultaneous_localization {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {H₁ H₂ : ℝ≥0 → Ω → ℝ} (hH₁ : LocallyBrownianIntegrable ℱ P H₁)
    (hH₂ : LocallyBrownianIntegrable ℱ P H₂) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence ℱ τ P ∧ Monotone τ ∧
      (∀ n ω, (0 : WithTop ℝ≥0) < τ n ω) ∧
      (∀ n, BrownianIntegrable ℱ P (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then H₁ t ω else 0)) ∧
      (∀ n, BrownianIntegrable ℱ P
        (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then H₂ t ω else 0)) := by
  have habs_loc {H : ℝ≥0 → Ω → ℝ} (hH : LocallyBrownianIntegrable ℱ P H) :
      LocallyBrownianIntegrable ℱ P (fun t ω ↦ |H t ω|) := by
    refine ⟨continuous_abs.comp_stronglyMeasurable hH.isStronglyPredictable, ?_⟩
    filter_upwards [hH.ae_memLp] with ω hω T
    simpa [Real.norm_eq_abs] using (hω T).norm
  let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ |H₁ t ω| + |H₂ t ω|
  have hZ : LocallyBrownianIntegrable ℱ P Z := (habs_loc hH₁).add (habs_loc hH₂)
  obtain ⟨τ, hτ_loc, hτ_mono, hτ_pos, hZτ⟩ := hZ.exists_isLocalizingSequence_brownianIntegrable
  refine ⟨τ, hτ_loc, hτ_mono, hτ_pos, fun n ↦ ?_, fun n ↦ ?_⟩
  · have hpred₁ := (hH₁.ite_le (hτ_loc.isStoppingTime n)).isStronglyPredictable
    refine ⟨hpred₁, fun T ↦ ?_⟩
    refine ((hZτ n).memLp T).mono ((hpred₁.mono ℱ.predictable_le_prod).aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun ⟨t, ω⟩ ↦ ?_
    change |if (t : WithTop ℝ≥0) ≤ τ n ω then H₁ t ω else 0| ≤
      |if (t : WithTop ℝ≥0) ≤ τ n ω then |H₁ t ω| + |H₂ t ω| else 0|
    by_cases hle : (t : WithTop ℝ≥0) ≤ τ n ω
    · simp only [hle, ↓reduceIte]
      rw [abs_of_nonneg (add_nonneg (abs_nonneg (H₁ t ω)) (abs_nonneg (H₂ t ω)))]
      exact le_add_of_nonneg_right (abs_nonneg _)
    · simp only [hle, ↓reduceIte, abs_zero, le_rfl]
  · have hpred₂ := (hH₂.ite_le (hτ_loc.isStoppingTime n)).isStronglyPredictable
    refine ⟨hpred₂, fun T ↦ ?_⟩
    refine ((hZτ n).memLp T).mono ((hpred₂.mono ℱ.predictable_le_prod).aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun ⟨t, ω⟩ ↦ ?_
    change |if (t : WithTop ℝ≥0) ≤ τ n ω then H₂ t ω else 0| ≤
      |if (t : WithTop ℝ≥0) ≤ τ n ω then |H₁ t ω| + |H₂ t ω| else 0|
    by_cases hle : (t : WithTop ℝ≥0) ≤ τ n ω
    · simp only [hle, ↓reduceIte]
      rw [abs_of_nonneg (add_nonneg (abs_nonneg (H₁ t ω)) (abs_nonneg (H₂ t ω)))]
      exact le_add_of_nonneg_left (abs_nonneg _)
    · simp only [hle, ↓reduceIte, abs_zero, le_rfl]

/-- Finite-horizon stopped expectation identity for discounted `w(X_{t ∧ τ})`. -/
theorem finite_horizon_stopped_identity {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    {r σ U₁ U₂ : ℝ} (hr : 0 ≤ r) {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ}
    (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂)
    {m C₁ : ℝ} (hm : 0 < m) (hC₁ : 0 < C₁)
    {x : ℝ} (hx : 0 < x) {u : ℝ≥0 → Ω → ℝ} (hu : IsAdmissiblePolicy ℱ U₁ U₂ u)
    {w : ℝ → ℝ} (hw_c2 : ContDiffOn ℝ 2 w (Ioi 0)) (hw_meas : Measurable w)
    (hw_bound : ∀ y : ℝ, 0 < y → |w y| ≤ C₁ * (1 + y ^ m))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hHτ : BrownianIntegrable ℱ P (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
      deriv w (debtRatio W r σ g x u t ω) * (debtRatio W r σ g x u t ω * σ) else 0))
    (haτ : BrownianIntegrable ℱ P (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
      markovGenerator r σ g (u t ω) w (debtRatio W r σ g x u t ω) else 0))
    (lam : ℝ) (T : ℝ≥0) :
    Real.exp (-lam * (T : ℝ)) *
        (∫ ω, stoppedProcess (fun t ω' ↦ w (debtRatio W r σ g x u t ω')) τ T ω ∂P) - w x =
      ∫ t in Ioc (0 : ℝ) (T : ℝ), Real.exp (-lam * t) *
        ∫ ω, ((if (t.toNNReal : WithTop ℝ≥0) ≤ τ ω then
          markovGenerator r σ g (u t.toNNReal ω) w (debtRatio W r σ g x u t.toNNReal ω) else 0) -
          lam * stoppedProcess (fun s ω' ↦ w (debtRatio W r σ g x u s ω')) τ t.toNNReal ω) ∂P := by
  let X := debtRatio W r σ g x u
  let Wproc : ℝ≥0 → Ω → ℝ := fun t ω ↦ w (X t ω)
  let driftW : ℝ≥0 → Ω → ℝ := fun t ω ↦ markovGenerator r σ g (u t ω) w (X t ω)
  let diffW : ℝ≥0 → Ω → ℝ := fun t ω ↦ deriv w (X t ω) * (X t ω * σ)
  let a_full : ℝ≥0 → Ω → ℝ := fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then driftW t ω else 0
  have hW_ito : IsItoProcess ℱ W P Wproc driftW diffW :=
    isItoProcess_comp_debtRatio hW hcW hWp r σ hg hx hu hw_c2 hw_meas
  have hstop_ito := hW_ito.stoppedProcess hτ
  let Mτ : ℝ≥0 → Ω → ℝ :=
    hW.itoIntegral (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then diffW s ω else 0)
  have hM_eq :
      hW.localItoIntegral (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then diffW s ω else 0) ≡ᵐ[P]
        Mτ :=
    hW.localItoIntegral_eq_itoIntegral_indist hcW hHτ
  let G_T : Ω → ℝ := fun ω ↦ C₁ * (1 + x ^ m *
    Real.exp (max (growthRateUpperBound r σ U₁ gBar₁ m) 0 * (T : ℝ)) *
      (⨆ (s : ℝ≥0) (_ : s ≤ T),
        ENNReal.ofReal (exponentialMartingale (m * σ) W s ω)).toReal)
  have hGT_int : Integrable G_T P :=
    ((integrable_const (1 : ℝ)).add
      ((integrable_iSup_exponentialMartingale hW hcW (m * σ) T).const_mul _)).const_mul C₁
  have hstop_dom (s : ℝ≥0) (hsT : s ≤ T) :
      ∀ᵐ ω ∂P, |stoppedProcess Wproc τ s ω| ≤ G_T ω := by
    filter_upwards [hcW] with ω hcWω
    by_cases hle : (s : WithTop ℝ≥0) ≤ τ ω
    · rw [stoppedProcess_eq_of_le hle]
      exact abs_w_debtRatio_le_runningMax W r σ hr hg hx hu hm hC₁ hw_bound hsT hcWω
    · have hlt := lt_of_not_ge hle
      cases hτw : τ ω with
      | top => exact absurd (hτw ▸ le_top) hle
      | coe u₀ =>
        rw [stoppedProcess_eq_of_ge hlt.le, show (τ ω).untopA = u₀ by rw [hτw]; rfl]
        have hu₀s : u₀ ≤ s := WithTop.coe_le_coe.mp (hτw ▸ hlt.le)
        exact abs_w_debtRatio_le_runningMax W r σ hr hg hx hu hm hC₁ hw_bound (hu₀s.trans hsT)
          hcWω
  have hstop_int (s : ℝ≥0) (hsT : s ≤ T) : Integrable (stoppedProcess Wproc τ s) P := by
    refine hGT_int.mono'
      ((hstop_ito.isStronglyPredictable_X.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    exact (hstop_dom s hsT).mono fun ω hω ↦ (Real.norm_eq_abs _).trans_le hω
  let νT : Measure ℝ≥0 := (volume.restrict (Ioc (0 : ℝ) (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)
  have hνT_eq : νT = nnvolume.restrict (Ioc (0 : ℝ≥0) T) := by
    dsimp [νT]
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have : IsFiniteMeasure νT :=
    ⟨by dsimp [νT]; rw [NNReal.comap_volume_restrict_Ioc_univ]; exact ENNReal.coe_lt_top⟩
  have ha_int_prod : Integrable (Function.uncurry a_full) (νT.prod P) :=
    (haτ.memLp T).integrable one_le_two
  let a_bar_nn : ℝ≥0 → ℝ := fun s ↦ ∫ ω, a_full s ω ∂P
  let a_bar : ℝ → ℝ := fun t ↦ a_bar_nn t.toNNReal
  have ha_bar_nn_int : Integrable a_bar_nn νT := ha_int_prod.integral_prod_left
  have ha_bar_real_int : IntegrableOn a_bar (Ioc (0 : ℝ) (T : ℝ)) volume := by
    rw [IntegrableOn, ← map_coe_nnvolume_Ioc_zero, ← hνT_eq,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff]
    exact ha_bar_nn_int.congr (.of_forall fun s ↦ by simp [a_bar, Real.toNNReal_coe])
  have ha_int_prod_sub (s : ℝ≥0) (hsT : s ≤ T) :
      Integrable (Function.uncurry a_full) ((nnvolume.restrict (Ioc (0 : ℝ≥0) s)).prod P) := by
    refine ha_int_prod.mono_measure (Measure.prod_mono ?_ le_rfl)
    rw [hνT_eq]
    exact Measure.restrict_mono (Ioc_subset_Ioc_right hsT) le_rfl
  have hA_expect_eq (s : ℝ≥0) (hsT : s ≤ T) :
      w x + ∫ r in Ioc (0 : ℝ) (s : ℝ), a_bar r =
        ∫ ω, stoppedProcess Wproc τ s ω ∂P := by
    have hswap := MeasureTheory.integral_integral_swap (ha_int_prod_sub s hsT)
    have hbar_s : ∫ r in Ioc (0 : ℝ) (s : ℝ), a_bar r =
        ∫ ω, (∫ r in Ioc (0 : ℝ≥0) s, a_full r ω ∂nnvolume) ∂P := by
      rw [← integral_Ioc_nnvolume_eq_real a_bar_nn s]
      exact hswap.trans (integral_congr_ae (.of_forall fun _ ↦ rfl))
    have ha_int_ω : Integrable (fun ω ↦ ∫ r in Ioc (0 : ℝ≥0) s, a_full r ω ∂nnvolume) P :=
      (ha_int_prod_sub s hsT).integral_prod_right
    have hdecomp_s : (fun ω ↦ w x + ∫ r in Ioc (0 : ℝ≥0) s, a_full r ω ∂nnvolume) =ᵐ[P]
        fun ω ↦ stoppedProcess Wproc τ s ω - Mτ s ω := by
      filter_upwards [hstop_ito.eq_indist, hM_eq, hW.eval_zero_ae_eq_zero] with ω h1 h2 hW0
      have h0 : stoppedProcess Wproc τ 0 ω = w x := by
        rw [stoppedProcess_eq_of_le (show ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω from
          WithTop.coe_zero (α := ℝ≥0) ▸ bot_le)]
        change w (debtRatio W r σ g x u 0 ω) = w x
        rw [debtRatio_zero_time hW0]
      have hs1 := h1 s
      rw [h0, h2 s] at hs1
      change stoppedProcess Wproc τ s ω =
        w x + (∫ r in Ioc 0 s, a_full r ω ∂nnvolume) + Mτ s ω at hs1
      linarith
    calc w x + ∫ r in Ioc (0 : ℝ) (s : ℝ), a_bar r
        = ∫ ω, (w x + ∫ r in Ioc (0 : ℝ≥0) s, a_full r ω ∂nnvolume) ∂P := by
          rw [integral_add (integrable_const _) ha_int_ω,
            integral_const, probReal_univ, one_smul, hbar_s]
      _ = ∫ ω, (stoppedProcess Wproc τ s ω - Mτ s ω) ∂P := integral_congr_ae hdecomp_s
      _ = (∫ ω, stoppedProcess Wproc τ s ω ∂P) - ∫ ω, Mτ s ω ∂P :=
          integral_sub (hstop_int s hsT) ((hW.martingale_itoIntegral hcW hHτ).integrable s)
      _ = ∫ ω, stoppedProcess Wproc τ s ω ∂P := by
          rw [hW.integral_itoIntegral_eq_zero hcW hHτ s, sub_zero]
  have hibp := exp_neg_mul_integral_ibp (lam := lam) (w₀ := w x) ha_bar_real_int
  rw [hA_expect_eq T le_rfl] at hibp
  rw [hibp]
  have ha_slice_nn : ∀ᵐ s ∂νT, Integrable (fun ω ↦ a_full s ω) P :=
    (integrable_prod_iff ha_int_prod.aestronglyMeasurable).mp ha_int_prod |>.1
  have ha_slice_real :
      ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) (T : ℝ))),
        Integrable (fun ω ↦ a_full t.toNNReal ω) P := by
    rw [← map_coe_nnvolume_Ioc_zero,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.ae_map_iff]
    have h1 : ∀ᵐ s ∂(nnvolume.restrict (Ioc (0 : ℝ≥0) T)), Integrable (fun ω ↦ a_full s ω) P :=
      hνT_eq ▸ ha_slice_nn
    filter_upwards [h1] with s hs
    simpa [Real.toNNReal_coe] using hs
  have ha_slice_ae :
      ∀ᵐ t : ℝ, t ∈ Ioc (0 : ℝ) (T : ℝ) → Integrable (fun ω ↦ a_full t.toNNReal ω) P :=
    (ae_restrict_iff' measurableSet_Ioc).mp ha_slice_real
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [ha_slice_ae] with t ha_t_imp ht
  have ha_t := ha_t_imp ht
  have ht_nn : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1.le
  have htT : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr ht.2
  have hA_t := hA_expect_eq t.toNNReal htT
  rw [ht_nn] at hA_t
  rw [hA_t]
  have heq_sub : a_bar t - lam * ∫ ω, stoppedProcess Wproc τ t.toNNReal ω ∂P =
      ∫ ω, (a_full t.toNNReal ω - lam * stoppedProcess Wproc τ t.toNNReal ω) ∂P := by
    dsimp [a_bar, a_bar_nn]
    rw [← integral_const_mul, ← integral_sub ha_t ((hstop_int t.toNNReal htT).const_mul lam)]
  rw [heq_sub]

end Papers.arxiv_2512_15296
