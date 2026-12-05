module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Zheng, Andrew Lamperski,
   "Non-Asymptotic Analysis of Classical Spectrum Estimators for $L$-mixing Time-series Data
   with Estimated Means", arXiv:2504.00217 (v2), https://arxiv.org/abs/2504.00217. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00217.ContinuousLMixing
public import Papers.arxiv_2504_00217.WeightedSumHelpers

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Calculus, Moment, and Correlation Helpers for Continuous-Time $L$-Mixing Integrals

Internal analytic helper lemmas supporting `lemma_integral` in
`Papers.arxiv_2504_00217.ContinuousLMixingIntegral`, covering radial-power chain rules,
absolute continuity of Bochner interval integrals, $L^{2q}$-domination on $[0, T]$, and
conjugate-$L^{q'}$ correlation estimates via `lemma_innerProd`.
-/

public section

namespace Papers.arxiv_2504_00217.ContinuousLMixingInternal

open MeasureTheory ProbabilityTheory Filter WeightedSumInternal
open scoped ENNReal NNReal BigOperators Topology

section CalculusAndACHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma reInner_lipschitz (v : E) : LipschitzWith ‖v‖₊ (fun x : E ↦ reInner x v) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, ← reInner_sub_left, coe_nnNorm, mul_comm]
  exact (abs_reInner_le (x - y) v).trans_eq (by rw [dist_eq_norm])

private lemma norm_polyG_eq (q : ℝ≥0) (hq : 1 ≤ q) (x : E) :
    ‖polyG q x‖ = ‖x‖ ^ (2 * (q : ℝ) - 1) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  by_cases hqle : q ≤ 1
  · obtain rfl : q = 1 := le_antisymm hqle hq
    norm_num [polyG_def]
  · have hqgt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast lt_of_not_ge hqle
    simp only [polyG_def, hqle, ↓reduceIte, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
    rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hxpos
    · rw [← hx0, zero_pow two_ne_zero, Real.zero_rpow (by linarith), zero_mul,
        Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_two ‖x‖, ← Real.rpow_mul hxpos.le]; nth_rw 2 [← Real.rpow_one ‖x‖]
      rw [← Real.rpow_add hxpos, show 2 * ((q : ℝ) - 1) + 1 = 2 * (q : ℝ) - 1 by ring]

private lemma hasDerivAt_norm_sq_comp {g : ℝ → E} {g' : E} {s : ℝ} (hg : HasDerivAt g g' s) :
    HasDerivAt (fun u ↦ ‖g u‖ ^ 2) (2 * reInner (g s) g') s := by
  have hinner := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hg.inner ℂ hg)
  rw [show (Complex.reCLM ∘ fun u ↦ inner ℂ (g u) (g u)) = fun u ↦ ‖g u‖ ^ 2 from
    funext fun u ↦ by simp only [Function.comp_apply, Complex.reCLM_apply,
      inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re]]
    at hinner
  refine hinner.congr_deriv ?_
  change (inner ℂ (g s) g' + inner ℂ g' (g s)).re = 2 * reInner (g s) g'
  rw [Complex.add_re, ← reInner_def, ← reInner_def, reInner_symm g' (g s)]; ring

private lemma tendsto_inv_norm_mul_of_hasDerivAt_zero {g : ℝ → E} {g' : E} {s : ℝ}
    (hg : HasDerivAt g g' s) (hg0 : g s = 0) {p : ℝ} (hp1 : 1 < p) :
    HasDerivAt (fun u ↦ ‖g u‖ ^ p) 0 s := by
  have h0 : ‖g s‖ ^ p = 0 := by rw [hg0, norm_zero, Real.zero_rpow (by linarith)]
  rw [hasDerivAt_iff_tendsto, h0]
  have hbound : ∀ᶠ u in 𝓝 s, ‖u - s‖⁻¹ * ‖g u‖ ≤ 1 + ‖g'‖ := by
    filter_upwards [(hasDerivAt_iff_tendsto.mp hg).eventually (Metric.ball_mem_nhds 0 one_pos)] with
      u hu
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity), hg0, sub_zero] at hu
    have htri : ‖g u‖ ≤ ‖g u - (u - s) • g'‖ + ‖(u - s) • g'‖ := by
      simpa using norm_add_le (g u - (u - s) • g') ((u - s) • g')
    have h2 : ‖u - s‖⁻¹ * ‖(u - s) • g'‖ ≤ ‖g'‖ := by
      rw [norm_smul, ← mul_assoc]
      by_cases hus : u = s
      · subst hus; simp
      · rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hus)), one_mul]
    calc ‖u - s‖⁻¹ * ‖g u‖ ≤ ‖u - s‖⁻¹ * (‖g u - (u - s) • g'‖ + ‖(u - s) • g'‖) :=
          mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (norm_nonneg _))
      _ ≤ 1 + ‖g'‖ := by rw [mul_add]; linarith
  have hmaj : ∀ᶠ u in 𝓝 s,
      ‖u - s‖⁻¹ * ‖‖g u‖ ^ p - 0 - (u - s) • (0 : ℝ)‖ ≤ ‖u - s‖ ^ (p - 1) * (1 + ‖g'‖) ^ p := by
    filter_upwards [hbound] with u hu
    rw [smul_zero, sub_zero, sub_zero, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    by_cases hus : u = s
    · subst hus
      rw [sub_self, norm_zero, inv_zero, zero_mul]; positivity
    · have hpos : 0 < ‖u - s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hus)
      have hgu : ‖g u‖ ≤ ‖u - s‖ * (1 + ‖g'‖) :=
        (mul_le_mul_of_nonneg_left hu hpos.le).trans_eq'
          (by rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul])
      calc ‖u - s‖⁻¹ * ‖g u‖ ^ p ≤ ‖u - s‖⁻¹ * (‖u - s‖ * (1 + ‖g'‖)) ^ p :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hgu (by linarith))
              (inv_nonneg.mpr hpos.le)
        _ = (‖u - s‖⁻¹ * ‖u - s‖ ^ p) * (1 + ‖g'‖) ^ p := by
            rw [Real.mul_rpow hpos.le (by positivity)]; ring
        _ = ‖u - s‖ ^ (p - 1) * (1 + ‖g'‖) ^ p := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hpos, neg_add_eq_sub]
  have hc : Continuous (fun u : ℝ ↦ ‖u - s‖ ^ (p - 1) * (1 + ‖g'‖) ^ p) :=
    (((continuous_id.sub continuous_const).norm).rpow_const fun _ ↦ Or.inr (by linarith)).mul
      continuous_const
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) hmaj
    (by simpa only [sub_self, norm_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0), zero_mul] using
      hc.tendsto s)

private lemma hasDerivAt_norm_rpow_two_mul_comp {g : ℝ → E} {g' : E} {q : ℝ≥0}
    (hq : 1 ≤ q) {s : ℝ} (hg : HasDerivAt g g' s) :
    HasDerivAt (fun u ↦ ‖g u‖ ^ (2 * (q : ℝ))) (2 * (q : ℝ) * reInner (polyG q (g s)) g') s := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  by_cases hgs : g s = 0
  · have hpoly0 : polyG q (g s) = 0 := by by_cases hqle : q ≤ 1 <;> simp [polyG_def, hqle, hgs]
    rw [hpoly0, reInner_def, inner_zero_left, Complex.zero_re, mul_zero]
    exact tendsto_inv_norm_mul_of_hasDerivAt_zero hg hgs (by linarith)
  · rw [show (fun u ↦ ‖g u‖ ^ (2 * (q : ℝ))) = fun u ↦ (‖g u‖ ^ 2) ^ (q : ℝ) from
      funext fun u ↦ by rw [← Real.rpow_two ‖g u‖, ← Real.rpow_mul (norm_nonneg _)]]
    have hd := (Real.hasDerivAt_rpow_const (p := (q : ℝ))
      (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr hgs)))).comp s (hasDerivAt_norm_sq_comp hg)
    refine hd.congr_deriv ?_
    by_cases hqle : q ≤ 1
    · obtain rfl : q = 1 := le_antisymm hqle hq
      simp [polyG_def]
    · simp only [polyG_def, hqle, ↓reduceIte, reInner_smul_real_left]; ring

private lemma hasDerivAt_polyG_comp {g : ℝ → E} {g' : E} {q : ℝ≥0} (hq : 1 ≤ q) {s : ℝ}
    (hg : HasDerivAt g g' s) :
    HasDerivAt (fun u ↦ polyG q (g u)) (polyGDeriv q (g s) g') s := by
  classical
  by_cases hqle : q ≤ 1
  · simpa only [polyG_def, polyGDeriv_def, hqle, ↓reduceIte] using hg
  · have hqgt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast lt_of_not_ge hqle
    by_cases hgs : g s = 0
    · have hd0 : polyGDeriv q (g s) g' = 0 := by
        simp only [polyGDeriv_def, hqle, ↓reduceIte, hgs, norm_zero, zero_pow two_ne_zero,
          Real.zero_rpow (by linarith : (q : ℝ) - 1 ≠ 0), zero_smul, smul_zero, add_zero]
      have hp0 : polyG q (g s) = 0 := by simp [polyG_def, hqle, hgs]
      rw [hd0, hasDerivAt_iff_tendsto]
      simp_rw [show ∀ u, ‖u - s‖⁻¹ * ‖polyG q (g u) - polyG q (g s) - (u - s) • (0 : E)‖ =
          ‖u - s‖⁻¹ * ‖‖g u‖ ^ (2 * (q : ℝ) - 1) - 0 - (u - s) • (0 : ℝ)‖ from fun u ↦ by
        rw [hp0, smul_zero, sub_zero, sub_zero, smul_zero, sub_zero, sub_zero,
          norm_polyG_eq q hq, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]]
      have ht := tendsto_inv_norm_mul_of_hasDerivAt_zero hg hgs (by linarith : 1 < 2 * (q : ℝ) - 1)
      have h0 : ‖g s‖ ^ (2 * (q : ℝ) - 1) = 0 := by
        rw [hgs, norm_zero, Real.zero_rpow (by linarith)]
      rwa [hasDerivAt_iff_tendsto, h0] at ht
    · have hpow := (Real.hasDerivAt_rpow_const (p := (q : ℝ) - 1)
        (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr hgs)))).comp s (hasDerivAt_norm_sq_comp hg)
      simp only [polyG_def, polyGDeriv_def, hqle, ↓reduceIte]
      refine (hpow.smul hg).congr_deriv ?_
      simp only [Function.comp_apply]
      rw [show (q : ℝ) - 1 - 1 = (q : ℝ) - 2 by ring]; module

private lemma norm_line_le_of_closedBall {x y : E} {R : ℝ}
    (hx : x ∈ Metric.closedBall (0 : E) R) (hy : y ∈ Metric.closedBall (0 : E) R)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖x + t • (y - x)‖ ≤ R := by
  rw [show x + t • (y - x) = (1 - t) • x + t • y by module]
  have hx' : ‖x‖ ≤ R := by simpa [dist_zero_right] using hx
  have hy' : ‖y‖ ≤ R := by simpa [dist_zero_right] using hy
  calc ‖(1 - t) • x + t • y‖ ≤ ‖(1 - t) • x‖ + ‖t • y‖ := norm_add_le _ _
    _ = (1 - t) * ‖x‖ + t * ‖y‖ := by simp only [norm_smul, Real.norm_of_nonneg,
        sub_nonneg.mpr ht.2, ht.1]
    _ ≤ (1 - t) * R + t * R := by gcongr; exacts [sub_nonneg.mpr ht.2, ht.1]
    _ = R := by ring

private lemma lipschitzOnWith_norm_rpow_two_mul {q : ℝ≥0} (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith ⟨2 * (q : ℝ) * R ^ (2 * (q : ℝ) - 1),
        mul_nonneg (by positivity) (Real.rpow_nonneg hR _)⟩
      (fun x : E ↦ ‖x‖ ^ (2 * (q : ℝ))) (Metric.closedBall (0 : E) R) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hγ : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦
    ((hasDerivAt_id' t).smul_const (y - x)).const_add x |>.congr_deriv (one_smul _ _)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t ↦ ‖γ t‖ ^ (2 * (q : ℝ)))
    (f' := fun t ↦ 2 * (q : ℝ) * reInner (polyG q (γ t)) (y - x))
    (a := 0) (b := 1) (C := 2 * (q : ℝ) * R ^ (2 * (q : ℝ) - 1) * ‖y - x‖)
    (fun t _ ↦ (hasDerivAt_norm_rpow_two_mul_comp hq (hγ t)).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (q : ℝ))]
      calc 2 * (q : ℝ) * |reInner (polyG q (γ t)) (y - x)|
          ≤ 2 * (q : ℝ) * (‖polyG q (γ t)‖ * ‖y - x‖) :=
            mul_le_mul_of_nonneg_left (abs_reInner_le _ _) (by positivity)
        _ = 2 * (q : ℝ) * (‖γ t‖ ^ (2 * (q : ℝ) - 1) * ‖y - x‖) := by rw [norm_polyG_eq q hq]
        _ ≤ 2 * (q : ℝ) * (R ^ (2 * (q : ℝ) - 1) * ‖y - x‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (norm_nonneg _) (norm_line_le_of_closedBall hx hy ⟨ht.1, ht.2.le⟩)
                (by linarith)) (norm_nonneg _)) (by positivity)
        _ = 2 * (q : ℝ) * R ^ (2 * (q : ℝ) - 1) * ‖y - x‖ := by ring)
    1 ⟨zero_le_one, le_rfl⟩
  rw [show γ 1 = y by simp [γ], show γ 0 = x by simp [γ], sub_zero, mul_one, ← dist_eq_norm,
    dist_comm, ← dist_eq_norm, dist_comm y x] at hmvt
  exact hmvt

private lemma lipschitzOnWith_polyG {q : ℝ≥0} (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith ⟨(2 * (q : ℝ) - 1) * R ^ (2 * (q : ℝ) - 2),
        mul_nonneg (by have hq1 : (1 : ℝ) ≤ q := by { exact_mod_cast hq }; linarith)
          (Real.rpow_nonneg hR _)⟩
      (polyG q) (Metric.closedBall (0 : E) R) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hγ : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦
    ((hasDerivAt_id' t).smul_const (y - x)).const_add x |>.congr_deriv (one_smul _ _)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t ↦ polyG q (γ t)) (f' := fun t ↦ polyGDeriv q (γ t) (y - x))
    (a := 0) (b := 1) (C := (2 * (q : ℝ) - 1) * R ^ (2 * (q : ℝ) - 2) * ‖y - x‖)
    (fun t _ ↦ (hasDerivAt_polyG_comp hq (hγ t)).hasDerivWithinAt)
    (fun t ht ↦ (norm_polyGDeriv_le q hq (γ t) (y - x)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (norm_line_le_of_closedBall hx hy ⟨ht.1, ht.2.le⟩)
          (by linarith)) (by linarith)) (norm_nonneg _)))
    1 ⟨zero_le_one, le_rfl⟩
  rw [show γ 1 = y by simp [γ], show γ 0 = x by simp [γ], sub_zero, mul_one, ← dist_eq_norm,
    dist_comm, ← dist_eq_norm, dist_comm y x] at hmvt
  exact hmvt

private lemma ac_intervalIntegral_vec {φ : ℝ → E} {T : ℝ}
    (hφ : IntervalIntegrable φ volume 0 T) :
    AbsolutelyContinuousOnInterval (fun s ↦ ∫ t in (0 : ℝ)..s, φ t) 0 T := by
  have hF := hφ.norm.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc
  unfold AbsolutelyContinuousOnInterval at hF ⊢
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
    ?_ hF
  rw [Filter.eventually_inf_principal]
  filter_upwards with p hp
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hint_a : IntervalIntegrable φ volume 0 (p.2 i).1 :=
    hφ.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (hp.1 i hi).1)
  have hint_b : IntervalIntegrable φ volume 0 (p.2 i).2 :=
    hφ.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (hp.1 i hi).2)
  rw [dist_eq_norm, intervalIntegral.integral_interval_sub_left hint_a hint_b, Real.dist_eq,
    intervalIntegral.integral_interval_sub_left hint_a.norm hint_b.norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

/-- Pathwise fundamental theorem of calculus identity (`eq:xT2m`) for `‖∫_0^t φ‖^{2q}`. -/
lemma pathwise_ftc_identity [CompleteSpace E] {φ : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hφ : IntegrableOn φ (Set.Icc 0 T) volume) {q : ℝ≥0} (hq : 1 ≤ q) :
    let x : ℝ → E := fun s ↦ ∫ t in (0 : ℝ)..s, φ t
    ∀ t ∈ Set.Icc 0 T,
      ‖x t‖ ^ (2 * (q : ℝ)) = 2 * (q : ℝ) *
        ∫ u in (0 : ℝ)..t, ∫ s in (0 : ℝ)..u, reInner (polyGDeriv q (x s) (φ s)) (φ u) := by
  intro x t ht
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hφ_int : IntervalIntegrable φ volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hφ
  have hx_ac : AbsolutelyContinuousOnInterval x 0 T := ac_intervalIntegral_vec hφ_int
  have hcont : ContinuousOn x (Set.Icc 0 T) := by
    simpa [Set.uIcc_of_le hT] using hx_ac.continuousOn
  obtain ⟨R0, hR0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set R := max R0 0
  have hR_nn : 0 ≤ R := le_max_right R0 0
  have hx_ball : ∀ s ∈ Set.Icc 0 T, x s ∈ Metric.closedBall (0 : E) R := fun s hs ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact (hR0 s hs).trans (le_max_left R0 0)
  have hx_deriv : ∀ᵐ s, s ∈ Set.Icc 0 T → HasDerivAt x (φ s) s := by
    have h1 := (IntervalIntegrable.ae_hasDerivAt_integral hφ_int).mono
      fun s hs hs_mem ↦ hs hs_mem 0 Set.left_mem_uIcc
    simpa [Set.uIcc_of_le hT] using h1
  have hinner_eq : ∀ u ∈ Set.Icc 0 T, reInner (polyG q (x u)) (φ u) =
      ∫ s in (0 : ℝ)..u, reInner (polyGDeriv q (x s) (φ s)) (φ u) := fun u hu ↦ by
    let Lv : E →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ (φ u)).restrictScalars ℝ)
    have hLv : ∀ z : E, Lv z = reInner z (φ u) := fun z ↦ by
      change (inner ℂ (φ u) z).re = reInner z (φ u); rw [reInner_symm, reInner_def]
    let ψ : ℝ → ℝ := fun s ↦ reInner (polyG q (x s)) (φ u)
    have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 u := by
      have hcomp : ψ = (fun z ↦ reInner z (φ u)) ∘ (polyG q) ∘ x := funext fun _ ↦ rfl
      rw [hcomp]
      exact (reInner_lipschitz (φ u)).comp_absolutelyContinuousOnInterval
        ((lipschitzOnWith_polyG hq hR_nn).comp_absolutelyContinuousOnInterval
          (fun s hs ↦ hx_ball s (by rw [Set.uIcc_of_le hu.1] at hs; exact ⟨hs.1, hs.2.trans hu.2⟩))
          (hx_ac.mono (by rw [Set.uIcc_of_le hT, Set.uIcc_of_le hu.1]
                          exact Set.Icc_subset_Icc_right hu.2)))
    have hψ_deriv : ∀ᵐ s, s ∈ Set.uIoc 0 u →
        deriv ψ s = reInner (polyGDeriv q (x s) (φ s)) (φ u) := by
      filter_upwards [hx_deriv] with s hs hsu
      have hsIcc : s ∈ Set.Icc 0 T := ⟨(Set.uIoc_of_le hu.1 ▸ hsu).1.le,
        ((Set.uIoc_of_le hu.1 ▸ hsu).2).trans hu.2⟩
      have hd := (Lv.hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_polyG_comp hq (hs hsIcc))).congr_deriv (hLv _)
      rw [show (Lv ∘ fun s ↦ polyG q (x s)) = ψ from funext fun _ ↦ hLv _] at hd
      exact hd.deriv
    have hψ0 : ψ 0 = 0 := by
      have hx0 : x 0 = 0 := by simp [x]
      have hp0 : polyG q (0 : E) = 0 := by by_cases hqle : q ≤ 1 <;> simp [polyG_def, hqle]
      simp [ψ, hx0, hp0, reInner_def]
    calc reInner (polyG q (x u)) (φ u) = ψ u - ψ 0 := by rw [hψ0, sub_zero]
      _ = ∫ s in (0 : ℝ)..u, deriv ψ s := hψ_ac.integral_deriv_eq_sub.symm
      _ = ∫ s in (0 : ℝ)..u, reInner (polyGDeriv q (x s) (φ s)) (φ u) :=
          intervalIntegral.integral_congr_ae hψ_deriv
  let η : ℝ → ℝ := fun u ↦ ‖x u‖ ^ (2 * (q : ℝ))
  have hη_ac : AbsolutelyContinuousOnInterval η 0 t :=
    (lipschitzOnWith_norm_rpow_two_mul hq hR_nn).comp_absolutelyContinuousOnInterval
      (fun u hu ↦ hx_ball u (by rw [Set.uIcc_of_le ht.1] at hu; exact ⟨hu.1, hu.2.trans ht.2⟩))
      (hx_ac.mono (by rw [Set.uIcc_of_le hT, Set.uIcc_of_le ht.1]
                      exact Set.Icc_subset_Icc_right ht.2))
  have hη_deriv : ∀ᵐ u, u ∈ Set.uIoc 0 t →
      deriv η u = 2 * (q : ℝ) *
        ∫ s in (0 : ℝ)..u, reInner (polyGDeriv q (x s) (φ s)) (φ u) := by
    filter_upwards [hx_deriv] with u hu hut
    have huIcc : u ∈ Set.Icc 0 T := ⟨(Set.uIoc_of_le ht.1 ▸ hut).1.le,
      ((Set.uIoc_of_le ht.1 ▸ hut).2).trans ht.2⟩
    rw [(hasDerivAt_norm_rpow_two_mul_comp hq (hu huIcc)).deriv, hinner_eq u huIcc]
  have hη0 : η 0 = 0 := by
    have hx0 : x 0 = 0 := by simp [x]
    simp [η, hx0, Real.zero_rpow (by linarith : 2 * (q : ℝ) ≠ 0)]
  calc ‖x t‖ ^ (2 * (q : ℝ)) = η t - η 0 := by rw [hη0, sub_zero]
    _ = ∫ u in (0 : ℝ)..t, deriv η u := hη_ac.integral_deriv_eq_sub.symm
    _ = ∫ u in (0 : ℝ)..t,
          2 * (q : ℝ) * ∫ s in (0 : ℝ)..u, reInner (polyGDeriv q (x s) (φ s)) (φ u) :=
        intervalIntegral.integral_congr_ae hη_deriv
    _ = 2 * (q : ℝ) *
          ∫ u in (0 : ℝ)..t, ∫ s in (0 : ℝ)..u, reInner (polyGDeriv q (x s) (φ s)) (φ u) :=
        intervalIntegral.integral_const_mul _ _

end CalculusAndACHelpers

section MomentAndCorrelationHelpers

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E]

private lemma nnreal_holderConjugate_two_mul {q : ℝ≥0} (hq : 1 ≤ q) :
    (2 * q).HolderConjugate ((2 * q) / (2 * q - 1)) := by
  rw [NNReal.holderConjugate_iff]
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  refine ⟨by exact_mod_cast (by linarith : (1 : ℝ) < 2 * (q : ℝ)), ?_⟩
  rw [inv_div]; ext; push_cast [NNReal.coe_sub (one_le_two_mul_nnreal hq)]
  field_simp [show (2 : ℝ) * (q : ℝ) ≠ 0 by linarith]; ring

/-- Uniform $L^{2q}$-moment bound for the $L^2([0, T])$ path norm of a progressively strongly
measurable continuous-time $L$-mixing process. -/
lemma lintegral_sq_pow_lt_top {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℝ → MeasurableSpace Ω} {U : ℝ → Ω → E} [NormedSpace ℝ E]
    (hU : IsContinuousLMixing μ ℱ 𝒢 U) {T : ℝ} (hT : 0 < T)
    (hUT : @StronglyMeasurable (ℝ × Ω) E _ (@Prod.instMeasurableSpace ℝ Ω inferInstance (ℱ T))
      (fun p : ℝ × Ω ↦ if p.1 ∈ Set.Icc 0 T then U p.1 p.2 else 0))
    {q : ℝ≥0} (hq : 1 ≤ q) :
    ∫⁻ ω, (∫⁻ t in Set.Icc 0 T, ‖U t ω‖ₑ ^ (2 : ℝ) ∂volume) ^ (q : ℝ) ∂μ < ⊤ := by
  have h2q : (1 : ℝ≥0) ≤ 2 * q := one_le_two_mul_nnreal hq
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  let H₀ : ℝ × Ω → E := fun p ↦ if p.1 ∈ Set.Icc 0 T then U p.1 p.2 else 0
  have hH₀_sm : StronglyMeasurable H₀ :=
    hUT.mono (MeasurableSpace.prod_mono le_rfl (hU.pastFuture.past_le hT.le))
  have hH₀_meas : AEMeasurable (fun p : ℝ × Ω ↦ ‖H₀ p‖ₑ ^ (2 * (q : ℝ)))
      ((volume.restrict (Set.Icc 0 T)).prod μ) :=
    (hH₀_sm.eNorm.pow_const _).aemeasurable
  have hL : ∫⁻ t in Set.Icc 0 T, ∫⁻ ω, ‖H₀ (t, ω)‖ₑ ^ (2 * (q : ℝ)) ∂μ ∂volume =
      ∫⁻ ω, ∫⁻ t in Set.Icc 0 T, ‖U t ω‖ₑ ^ (2 * (q : ℝ)) ∂volume ∂μ := by
    rw [← lintegral_prod _ hH₀_meas, lintegral_prod_symm _ hH₀_meas]
    exact lintegral_congr_ae (Eventually.of_forall fun ω ↦ setLIntegral_congr_fun measurableSet_Icc
      fun t ht ↦ by dsimp only [H₀]; rw [ite_eq_left ht])
  have hpoint : ∀ t ∈ Set.Icc 0 T, ∫⁻ ω, ‖H₀ (t, ω)‖ₑ ^ (2 * (q : ℝ)) ∂μ ≤
      ENNReal.ofReal (contMomentBound μ U (2 * q)) ^ (2 * (q : ℝ)) := fun t ht ↦ by
    have hmem := hU.memLp h2q ht.1
    rw [show ∫⁻ ω, ‖H₀ (t, ω)‖ₑ ^ (2 * (q : ℝ)) ∂μ =
        eLpNorm (U t) ((2 * q : ℝ≥0) : ℝ≥0∞) μ ^ (2 * (q : ℝ)) by
      simp_rw [show ∀ ω, H₀ (t, ω) = U t ω from fun ω ↦ by dsimp only [H₀]; exact ite_eq_left ht]
      rw [eLpNorm_nnreal_eq_eLpNorm' (mul_ne_zero two_ne_zero (by positivity))
        hmem.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm, ← ENNReal.rpow_mul, NNReal.coe_mul,
        NNReal.coe_ofNat, one_div_mul_cancel (by linarith), ENNReal.rpow_one]]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal (hU.eLpNorm_le_contMomentBound h2q ht.1)
  have hbound : ∫⁻ ω, ∫⁻ t in Set.Icc 0 T, ‖U t ω‖ₑ ^ (2 * (q : ℝ)) ∂volume ∂μ < ⊤ := by
    rw [← hL]
    calc ∫⁻ t in Set.Icc 0 T, ∫⁻ ω, ‖H₀ (t, ω)‖ₑ ^ (2 * (q : ℝ)) ∂μ ∂volume
        ≤ ∫⁻ _ in Set.Icc 0 T,
            ENNReal.ofReal (contMomentBound μ U (2 * q)) ^ (2 * (q : ℝ)) ∂volume :=
          setLIntegral_mono' measurableSet_Icc hpoint
      _ = ENNReal.ofReal (contMomentBound μ U (2 * q)) ^ (2 * (q : ℝ)) * ENNReal.ofReal T := by
          rw [setLIntegral_const, Real.volume_Icc, sub_zero]
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
          ENNReal.ofReal_lt_top
  let c : ℝ≥0∞ := (ENNReal.ofReal T)⁻¹
  have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have hc_top : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hT).ne'
  let ν : Measure ℝ := c • volume.restrict (Set.Icc 0 T)
  let _ : IsProbabilityMeasure ν := ⟨by
    simp only [ν, smul_apply, smul_eq_mul, MeasurableSet.univ, Measure.restrict_apply,
      Set.univ_inter, Real.volume_Icc, sub_zero, c]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hT).ne' ENNReal.ofReal_ne_top⟩
  have hsq : ∀ ω, (∫⁻ t in Set.Icc 0 T, ‖U t ω‖ₑ ^ (2 : ℝ) ∂volume) ^ (q : ℝ) ≤
      ENNReal.ofReal T ^ ((q : ℝ) - 1) *
        ∫⁻ t in Set.Icc 0 T, ‖U t ω‖ₑ ^ (2 * (q : ℝ)) ∂volume := fun ω ↦ by
    have hUω_ae : AEStronglyMeasurable (fun t ↦ U t ω) (volume.restrict (Set.Icc 0 T)) :=
      (hH₀_sm.comp_measurable (measurable_id.prodMk (measurable_const (a := ω))))
        |>.aestronglyMeasurable.congr ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by
          dsimp only [H₀]; exact ite_eq_left ht)
    have hpow := ENNReal.rpow_le_rpow (eLpNorm_le_eLpNorm_of_exponent_le (μ := ν)
      (f := fun t ↦ U t ω) (show (2 : ℝ≥0∞) ≤ ((2 * q : ℝ≥0) : ℝ≥0∞) from by
        exact_mod_cast (by linarith : (2 : ℝ) ≤ 2 * (q : ℝ))))
      (by positivity : (0 : ℝ) ≤ 2 * (q : ℝ))
    have hL2 : eLpNorm (fun t ↦ U t ω) 2 ν ^ (2 * (q : ℝ)) =
        c ^ (q : ℝ) * (∫⁻ t in Set.Icc 0 T, ‖U t ω‖ₑ ^ (2 : ℝ) ∂volume) ^ (q : ℝ) := by
      rw [eLpNorm_smul_measure_of_ne_top (by norm_num) _ c hUω_ae, smul_eq_mul,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        show ((1 / (2 : ℝ≥0∞)).toReal) * (2 * (q : ℝ)) = (q : ℝ) by norm_num; ring,
        eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hUω_ae, eLpNorm'_eq_lintegral_eNorm,
        ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
        show 1 / (2 : ℝ) * (2 * (q : ℝ)) = (q : ℝ) by ring]
    have hR2 : eLpNorm (fun t ↦ U t ω) ((2 * q : ℝ≥0) : ℝ≥0∞) ν ^ (2 * (q : ℝ)) =
        c * ∫⁻ t in Set.Icc 0 T, ‖U t ω‖ₑ ^ (2 * (q : ℝ)) ∂volume := by
      rw [eLpNorm_smul_measure_of_ne_top ENNReal.coe_ne_top _ c hUω_ae, smul_eq_mul,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        eLpNorm_nnreal_eq_eLpNorm' (mul_ne_zero two_ne_zero (by positivity)) hUω_ae,
        eLpNorm'_eq_lintegral_eNorm, ← ENNReal.rpow_mul, NNReal.coe_mul, NNReal.coe_ofNat,
        one_div_mul_cancel (by linarith), ENNReal.rpow_one,
        show (1 / ((2 * q : ℝ≥0) : ℝ≥0∞)).toReal * (2 * (q : ℝ)) = 1 by
          rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.coe_toReal, NNReal.coe_mul,
            NNReal.coe_ofNat, one_div_mul_cancel (by linarith)], ENNReal.rpow_one]
    rw [hL2, hR2] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (zero_le : 0 ≤ c ^ (-(q : ℝ)))
    rw [← mul_assoc, ← ENNReal.rpow_add _ _ hc0 hc_top, neg_add_cancel, ENNReal.rpow_zero,
      one_mul, ← mul_assoc] at hmul
    nth_rw 2 [← ENNReal.rpow_one c] at hmul
    rwa [← ENNReal.rpow_add _ _ hc0 hc_top, show -(q : ℝ) + 1 = -((q : ℝ) - 1) by ring,
      show c = (ENNReal.ofReal T)⁻¹ from rfl, ENNReal.inv_rpow, ← ENNReal.rpow_neg,
      neg_neg] at hmul
  calc ∫⁻ ω, (∫⁻ t in Set.Icc 0 T, ‖U t ω‖ₑ ^ (2 : ℝ) ∂volume) ^ (q : ℝ) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal T ^ ((q : ℝ) - 1) *
          ∫⁻ t in Set.Icc 0 T, ‖U t ω‖ₑ ^ (2 * (q : ℝ)) ∂volume ∂μ := lintegral_mono hsq
    _ = ENNReal.ofReal T ^ ((q : ℝ) - 1) *
          ∫⁻ ω, ∫⁻ t in Set.Icc 0 T, ‖U t ω‖ₑ ^ (2 * (q : ℝ)) ∂volume ∂μ :=
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
    _ < ⊤ := ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top) hbound

private lemma memLp_pow_mul_le {μ : Measure Ω} {X Y : Ω → E} {q : ℝ≥0} (hq : 1 ≤ q)
    (hX : MemLp X ((2 * q : ℝ≥0) : ℝ≥0∞) μ) (hY : MemLp Y ((2 * q : ℝ≥0) : ℝ≥0∞) μ)
    {φ : Ω → E} (hφ_m : AEStronglyMeasurable φ μ) {C : ℝ} (hC : 0 ≤ C)
    (hφ_le : ∀ ω, ‖φ ω‖ ≤ C * (‖X ω‖ ^ (2 * (q : ℝ) - 2) * ‖Y ω‖)) :
    let q' : ℝ≥0 := (2 * q) / (2 * q - 1)
    MemLp φ q' μ ∧
      (eLpNorm φ q' μ).toReal ≤
        C * (∫ ω, ‖X ω‖ ^ (2 * (q : ℝ)) ∂μ) ^ (1 - 1 / (q : ℝ)) *
          (eLpNorm Y ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal := by
  intro q'
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hconj := nnreal_holderConjugate_two_mul hq
  have hq'_pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hconj.symm.pos
  have hq'_ne : q' ≠ 0 := by exact_mod_cast hq'_pos.ne'
  by_cases hqle : q ≤ 1
  · obtain rfl : q = 1 := le_antisymm hqle hq
    have hq'2 : q' = 2 := by dsimp [q']; ext; norm_num
    rw [hq'2]
    have hφ_le' : ∀ ω, ‖φ ω‖ ≤ C * ‖Y ω‖ := fun ω ↦ by simpa using hφ_le ω
    have hY2 : MemLp Y ((2 : ℝ≥0) : ℝ≥0∞) μ := by
      simpa only [show ((2 * 1 : ℝ≥0) : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by norm_num] using hY
    refine ⟨hY2.of_le_mul hφ_m (Eventually.of_forall hφ_le'), ?_⟩
    have he1 : eLpNorm φ ((2 : ℝ≥0) : ℝ≥0∞) μ ≤
        ENNReal.ofReal C * eLpNorm Y ((2 * 1 : ℝ≥0) : ℝ≥0∞) μ := by
      refine (eLpNorm_mono_real hφ_m hφ_le').trans_eq ?_
      change eLpNorm (C • fun ω ↦ ‖Y ω‖) ((2 : ℝ≥0) : ℝ≥0∞) μ = _
      rw [eLpNorm_const_smul, eLpNorm_norm _ hY.aestronglyMeasurable, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg hC]
      congr 2; norm_num
    have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hY.eLpNorm_ne_top) he1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at hle
    simpa [one_div_one, sub_self, Real.rpow_zero, mul_one] using hle
  · have hqgt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast lt_of_not_ge hqle
    have hq'_val : (q' : ℝ) = (2 * (q : ℝ)) / (2 * (q : ℝ) - 1) := by
      dsimp [q']; push_cast [NNReal.coe_sub (one_le_two_mul_nnreal hq)]; rfl
    set α : ℝ := (2 * (q : ℝ) - 1) / (2 * (q : ℝ) - 2)
    set β : ℝ := 2 * (q : ℝ) - 1
    have hαβ : α.HolderConjugate β := by
      rw [Real.holderConjugate_iff]
      refine ⟨by dsimp [α]; rw [one_lt_div (by linarith)]; linarith, ?_⟩
      dsimp [α, β]; rw [inv_div]; field_simp [show 2 * (q : ℝ) - 1 ≠ 0 by linarith]; ring
    have hhold : ∫⁻ ω, ‖X ω‖ₑ ^ ((2 * (q : ℝ) - 2) * (q' : ℝ)) * ‖Y ω‖ₑ ^ (q' : ℝ) ∂μ ≤
        (∫⁻ ω, ‖X ω‖ₑ ^ (2 * (q : ℝ)) ∂μ) ^ (1 / α) *
          (∫⁻ ω, ‖Y ω‖ₑ ^ (2 * (q : ℝ)) ∂μ) ^ (1 / β) := by
      have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hαβ
        (f := fun ω ↦ ‖X ω‖ₑ ^ ((2 * (q : ℝ) - 2) * (q' : ℝ)))
        (g := fun ω ↦ ‖Y ω‖ₑ ^ (q' : ℝ))
        (hX.aestronglyMeasurable.eNorm.pow_const _) (hY.aestronglyMeasurable.eNorm.pow_const _)
      refine h1.trans_eq ?_
      have hexp1 : ((2 * (q : ℝ) - 2) * (q' : ℝ)) * α = 2 * (q : ℝ) := by
        rw [hq'_val]; dsimp [α, β]; field_simp [show (2 : ℝ) * q - 1 ≠ 0 by linarith,
          show (2 : ℝ) * q - 2 ≠ 0 by linarith]
      have hexp2 : (q' : ℝ) * β = 2 * (q : ℝ) := by
        rw [hq'_val]; dsimp [β]; field_simp [show (2 : ℝ) * q - 1 ≠ 0 by linarith]
      simp_rw [← ENNReal.rpow_mul, hexp1, hexp2]
    have hφ_e : ∫⁻ ω, ‖φ ω‖ₑ ^ (q' : ℝ) ∂μ ≤ ENNReal.ofReal C ^ (q' : ℝ) *
        ((∫⁻ ω, ‖X ω‖ₑ ^ (2 * (q : ℝ)) ∂μ) ^ (1 / α) *
          (∫⁻ ω, ‖Y ω‖ₑ ^ (2 * (q : ℝ)) ∂μ) ^ (1 / β)) := by
      calc ∫⁻ ω, ‖φ ω‖ₑ ^ (q' : ℝ) ∂μ
          ≤ ∫⁻ ω, ENNReal.ofReal C ^ (q' : ℝ) *
              (‖X ω‖ₑ ^ ((2 * (q : ℝ) - 2) * (q' : ℝ)) * ‖Y ω‖ₑ ^ (q' : ℝ)) ∂μ := by
            refine lintegral_mono fun ω ↦ ?_
            have hle_e : ‖φ ω‖ₑ ≤ ENNReal.ofReal C * (‖X ω‖ₑ ^ (2 * (q : ℝ) - 2) * ‖Y ω‖ₑ) := by
              rw [← ofReal_norm (φ ω), ← ofReal_norm (X ω), ← ofReal_norm (Y ω),
                ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
                ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _), ← ENNReal.ofReal_mul hC]
              exact ENNReal.ofReal_le_ofReal (hφ_le ω)
            refine (ENNReal.rpow_le_rpow hle_e hq'_pos.le).trans_eq ?_
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq'_pos.le,
              ENNReal.mul_rpow_of_nonneg _ _ hq'_pos.le, ← ENNReal.rpow_mul]
        _ = ENNReal.ofReal C ^ (q' : ℝ) *
              ∫⁻ ω, ‖X ω‖ₑ ^ ((2 * (q : ℝ) - 2) * (q' : ℝ)) * ‖Y ω‖ₑ ^ (q' : ℝ) ∂μ :=
            lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg hq'_pos.le ENNReal.ofReal_ne_top)
        _ ≤ _ := mul_le_mul_of_nonneg_left hhold (zero_le : 0 ≤ ENNReal.ofReal C ^ (q' : ℝ))
    have hX_lt : ∫⁻ ω, ‖X ω‖ₑ ^ (2 * (q : ℝ)) ∂μ < ⊤ := by
      have hi := (integrable_norm_rpow_two_mul hq hX).hasFiniteIntegral
      rw [hasFiniteIntegral_iff_eNorm] at hi
      refine lt_of_eq_of_lt (lintegral_congr fun ω ↦ ?_) hi
      rw [← ofReal_norm (X ω), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
      exact ((Real.eNorm_eq_ofReal_abs _).trans (by
        rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])).symm
    have heLp_le : eLpNorm φ q' μ ≤
        ENNReal.ofReal C * ((∫⁻ ω, ‖X ω‖ₑ ^ (2 * (q : ℝ)) ∂μ) ^ (1 - 1 / (q : ℝ)) *
          eLpNorm Y ((2 * q : ℝ≥0) : ℝ≥0∞) μ) := by
      rw [eLpNorm_nnreal_eq_eLpNorm' hq'_ne hφ_m, eLpNorm'_eq_lintegral_eNorm,
        eLpNorm_nnreal_eq_eLpNorm' (mul_ne_zero two_ne_zero (by positivity))
          hY.aestronglyMeasurable,
        eLpNorm'_eq_lintegral_eNorm, NNReal.coe_mul, NNReal.coe_ofNat]
      refine (ENNReal.rpow_le_rpow hφ_e (by positivity)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hq'_pos.ne', ENNReal.rpow_one]
      congr 2
      · congr 1; rw [hq'_val]; dsimp [α, β]; field_simp [show (q : ℝ) ≠ 0 by linarith,
          show (2 : ℝ) * q - 1 ≠ 0 by linarith, show (2 : ℝ) * q - 2 ≠ 0 by linarith]
      · congr 1; rw [hq'_val]; dsimp [β]; field_simp [show (2 : ℝ) * q - 1 ≠ 0 by linarith]
    have h1q : 0 ≤ 1 - 1 / (q : ℝ) := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hq1)
    have hrhs_lt : ENNReal.ofReal C * ((∫⁻ ω, ‖X ω‖ₑ ^ (2 * (q : ℝ)) ∂μ) ^ (1 - 1 / (q : ℝ)) *
        eLpNorm Y ((2 * q : ℝ≥0) : ℝ≥0∞) μ) < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg h1q hX_lt.ne) hY.eLpNorm_lt_top)
    refine ⟨heLp_le.trans_lt hrhs_lt, ?_⟩
    have htr := ENNReal.toReal_mono hrhs_lt.ne heLp_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ← ENNReal.toReal_rpow,
      ← mul_assoc] at htr
    have hX_real : (∫⁻ ω, ‖X ω‖ₑ ^ (2 * (q : ℝ)) ∂μ).toReal = ∫ ω, ‖X ω‖ ^ (2 * (q : ℝ)) ∂μ := by
      have hintX := integrable_norm_rpow_two_mul hq hX
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω ↦
          Real.rpow_nonneg (norm_nonneg _) _) hintX.aestronglyMeasurable]
      congr 1; refine lintegral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [← ofReal_norm (X ω), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
    rwa [hX_real] at htr

/-- Correlation estimate for `reInner (polyGDeriv q (xs ω) (fs • U s ω)) (fu • U u ω)`
via `lemma_innerProd` and conjugate-$L^{q'}$ Hölder bounds. -/
lemma integral_reInner_polyGDeriv_le [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ 𝒢 : ℝ → MeasurableSpace Ω}
    {U : ℝ → Ω → E} (hU : IsContinuousLMixing μ ℱ 𝒢 U)
    (hzero : ∀ t : ℝ, 0 ≤ t → ∫ ω, U t ω ∂μ = 0)
    {q : ℝ≥0} (hq : 1 ≤ q) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) {xs : Ω → E}
    (hxs_m : StronglyMeasurable[ℱ s] xs) (hxs_mem : MemLp xs ((2 * q : ℝ≥0) : ℝ≥0∞) μ)
    (fs fu : ℂ) :
    ∫ ω, reInner (polyGDeriv q (xs ω) (fs • U s ω)) (fu • U u ω) ∂μ ≤
      2 * (2 * (q : ℝ) - 1) * contMomentBound μ U (2 * q) *
        contMixingCoeff μ 𝒢 U (2 * q) (u - s) * ‖fu‖ * ‖fs‖ *
        (∫ ω, ‖xs ω‖ ^ (2 * (q : ℝ)) ∂μ) ^ (1 - 1 / (q : ℝ)) := by
  have := FiniteDimensional.completeSpace ℂ E
  have h2q : (1 : ℝ≥0) ≤ 2 * q := one_le_two_mul_nnreal hq
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hU_mem : MemLp (U s) ((2 * q : ℝ≥0) : ℝ≥0∞) μ := hU.memLp h2q hs
  have hUu_mem : MemLp (U u) ((2 * q : ℝ≥0) : ℝ≥0∞) μ := hU.memLp h2q (hs.trans hsu)
  have hconj := nnreal_holderConjugate_two_mul hq
  let q' : ℝ≥0 := (2 * q) / (2 * q - 1)
  have : ENNReal.HolderConjugate ((2 * q : ℝ≥0) : ℝ≥0∞) (q' : ℝ≥0∞) := hconj.coe_ennreal
  have hint_re : ∀ {Z : Ω → E}, MemLp Z q' μ →
      Integrable (fun ω ↦ inner ℂ (fu • U u ω) (Z ω)) μ ∧
      Integrable (fun ω ↦ reInner (Z ω) (fu • U u ω)) μ := fun {Z} hZmem ↦ by
    have hm := (hUu_mem.const_smul fu).norm.integrable_mul hZmem.norm
    have hi : Integrable (fun ω ↦ inner ℂ (fu • U u ω) (Z ω)) μ :=
      hm.mono' (continuous_inner.comp_aestronglyMeasurable₂
        (hUu_mem.const_smul fu).aestronglyMeasurable hZmem.aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ norm_inner_le_norm _ _)
    refine ⟨hi, hm.mono'
      ((Complex.continuous_re.comp_aestronglyMeasurable hi.aestronglyMeasurable).congr
        (Eventually.of_forall fun ω ↦ by dsimp only; rw [reInner_symm, reInner_def]))
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (abs_reInner_le _ _).trans_eq (mul_comm _ _))⟩
  have hbound_smul : ∀ {Z : Ω → E} (_ : StronglyMeasurable[ℱ s] Z) (_ : MemLp Z q' μ),
      ∫ ω, reInner (Z ω) (fu • U u ω) ∂μ ≤
        2 * contMixingCoeff μ 𝒢 U (2 * q) (u - s) * ‖fu‖ * (eLpNorm Z q' μ).toReal :=
    fun {Z} hZm hZmem ↦ by
      have hre : ∫ ω, reInner (Z ω) (fu • U u ω) ∂μ =
          (∫ ω, inner ℂ (fu • U u ω) (Z ω) ∂μ).re := by
        simp_rw [reInner_symm (Z _) (fu • U u _), reInner_def, ← Complex.reCLM_apply]
        exact Complex.reCLM.integral_comp_comm (hint_re hZmem).1
      have hpull : ∫ ω, inner ℂ (fu • U u ω) (Z ω) ∂μ =
          star fu * ∫ ω, inner ℂ (U u ω) (Z ω) ∂μ := by
        simp_rw [inner_smul_left]; exact integral_const_mul _ _
      have hip := lemma_innerProd (𝕜 := ℂ) hU hzero hs hsu hZm hconj hZmem
      calc ∫ ω, reInner (Z ω) (fu • U u ω) ∂μ
          ≤ ‖∫ ω, inner ℂ (fu • U u ω) (Z ω) ∂μ‖ :=
            hre ▸ (le_abs_self _).trans (Complex.abs_re_le_norm _)
        _ = ‖fu‖ * ‖∫ ω, inner ℂ (U u ω) (Z ω) ∂μ‖ := by rw [hpull, norm_mul, norm_star]
        _ ≤ ‖fu‖ * (2 * contMixingCoeff μ 𝒢 U (2 * q) (u - s) * (eLpNorm Z q' μ).toReal) :=
            mul_le_mul_of_nonneg_left hip (norm_nonneg _)
        _ = 2 * contMixingCoeff μ 𝒢 U (2 * q) (u - s) * ‖fu‖ * (eLpNorm Z q' μ).toReal := by ring
  by_cases hqle : q ≤ 1
  · obtain rfl : q = 1 := le_antisymm hqle hq
    have hq'2 : q' = 2 := by dsimp [q']; ext; norm_num
    have hZ_m : StronglyMeasurable[ℱ s] (fun ω ↦ fs • U s ω) :=
      (hU.stronglyMeasurable hs).const_smul fs
    have hZ_mem : MemLp (fun ω ↦ fs • U s ω) q' μ := by
      rw [hq'2]
      exact (hU_mem.const_smul fs).ae_eq (Eventually.of_forall fun _ ↦ rfl) |>.mono_exponent
        (by norm_num)
    have heLp :
        (eLpNorm (fun ω ↦ fs • U s ω) q' μ).toReal ≤ ‖fs‖ * contMomentBound μ U (2 * 1) := by
      change (eLpNorm (fs • U s) q' μ).toReal ≤ _
      rw [hq'2, eLpNorm_const_smul, ENNReal.toReal_mul, ← ofReal_norm fs,
        ENNReal.toReal_ofReal (norm_nonneg _),
        show ((2 : ℝ≥0) : ℝ≥0∞) = ((2 * 1 : ℝ≥0) : ℝ≥0∞) by norm_num]
      exact mul_le_mul_of_nonneg_left (hU.eLpNorm_le_contMomentBound h2q hs) (norm_nonneg _)
    have hle1 := mul_le_mul_of_nonneg_left heLp (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (contMixingCoeff_nonneg μ 𝒢 U (2 * 1) (u - s))) (norm_nonneg fu))
    have hfin := (hbound_smul hZ_m hZ_mem).trans hle1
    simp only [polyGDeriv_def, hqle, ↓reduceIte, NNReal.coe_one, mul_one, sub_self, one_div_one,
      Real.rpow_zero] at hfin ⊢
    exact hfin.trans_eq (by ring)
  · have hqgt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast lt_of_not_ge hqle
    let Z₁ : Ω → E := fun ω ↦ (‖xs ω‖ ^ 2) ^ ((q : ℝ) - 1) • (fs • U s ω)
    let Z₂ : Ω → E := fun ω ↦
      (2 * ((q : ℝ) - 1) * (‖xs ω‖ ^ 2) ^ ((q : ℝ) - 2) * reInner (xs ω) (fs • U s ω)) • xs ω
    have hZ₁_m : StronglyMeasurable[ℱ s] Z₁ :=
      (((hxs_m.norm.pow 2).measurable.pow_const ((q : ℝ) - 1)).stronglyMeasurable).smul
        ((hU.stronglyMeasurable hs).const_smul fs)
    have hZ₂_m : StronglyMeasurable[ℱ s] Z₂ := by
      dsimp only [Z₂]; simp_rw [reInner_def]
      exact (((stronglyMeasurable_const.mul ((hxs_m.norm.pow 2).measurable.pow_const
        ((q : ℝ) - 2)).stronglyMeasurable).mul (Complex.continuous_re.comp_stronglyMeasurable
          (hxs_m.inner ((hU.stronglyMeasurable hs).const_smul fs)))).smul hxs_m)
    have hZ₁_le : ∀ ω, ‖Z₁ ω‖ ≤ ‖fs‖ * (‖xs ω‖ ^ (2 * (q : ℝ) - 2) * ‖U s ω‖) := fun ω ↦ by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
      rcases eq_or_lt_of_le (norm_nonneg (xs ω)) with hx0 | hxpos
      · rw [← hx0, zero_pow two_ne_zero, Real.zero_rpow (by linarith), zero_mul]; positivity
      · rw [← Real.rpow_two ‖xs ω‖, ← Real.rpow_mul hxpos.le,
          show 2 * ((q : ℝ) - 1) = 2 * (q : ℝ) - 2 by ring]; exact le_of_eq (by ring)
    have hZ₂_le : ∀ ω, ‖Z₂ ω‖ ≤
        (2 * ((q : ℝ) - 1) * ‖fs‖) * (‖xs ω‖ ^ (2 * (q : ℝ) - 2) * ‖U s ω‖) := fun ω ↦ by
      dsimp only [Z₂]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ (q : ℝ) - 1),
        abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
      rcases eq_or_lt_of_le (norm_nonneg (xs ω)) with hx0 | hxpos
      · rw [← hx0, mul_zero]; positivity
      · calc 2 * ((q : ℝ) - 1) * (‖xs ω‖ ^ 2) ^ ((q : ℝ) - 2) *
              |reInner (xs ω) (fs • U s ω)| * ‖xs ω‖
            ≤ 2 * ((q : ℝ) - 1) * (‖xs ω‖ ^ 2) ^ ((q : ℝ) - 2) *
                (‖xs ω‖ * ‖fs • U s ω‖) * ‖xs ω‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_reInner_le _ _)
                (mul_nonneg (by linarith) (Real.rpow_nonneg (sq_nonneg _) _))) hxpos.le
          _ = (2 * ((q : ℝ) - 1) * ‖fs‖) * (‖xs ω‖ ^ (2 * (q : ℝ) - 2) * ‖U s ω‖) := by
              rw [norm_smul, ← Real.rpow_two ‖xs ω‖, ← Real.rpow_mul hxpos.le,
                show 2 * ((q : ℝ) - 1) * ‖xs ω‖ ^ (2 * ((q : ℝ) - 2)) *
                    (‖xs ω‖ * (‖fs‖ * ‖U s ω‖)) * ‖xs ω‖ =
                  (2 * ((q : ℝ) - 1) * ‖fs‖) *
                    ((‖xs ω‖ ^ (2 * ((q : ℝ) - 2)) * ‖xs ω‖ ^ (2 : ℝ)) * ‖U s ω‖) by
                  rw [Real.rpow_two]; ring,
                ← Real.rpow_add hxpos, show 2 * ((q : ℝ) - 2) + 2 = 2 * (q : ℝ) - 2 by ring]
    have hc2_nn : 0 ≤ 2 * ((q : ℝ) - 1) * ‖fs‖ := mul_nonneg (by linarith) (norm_nonneg _)
    obtain ⟨hZ₁_mem, hZ₁_e⟩ := memLp_pow_mul_le hq hxs_mem hU_mem
      (hZ₁_m.mono (hU.pastFuture.past_le hs)).aestronglyMeasurable (norm_nonneg fs) hZ₁_le
    obtain ⟨hZ₂_mem, hZ₂_e⟩ := memLp_pow_mul_le hq hxs_mem hU_mem
      (hZ₂_m.mono (hU.pastFuture.past_le hs)).aestronglyMeasurable hc2_nn hZ₂_le
    have hsplit : ∫ ω, reInner (polyGDeriv q (xs ω) (fs • U s ω)) (fu • U u ω) ∂μ =
        ∫ ω, reInner (Z₁ ω) (fu • U u ω) ∂μ + ∫ ω, reInner (Z₂ ω) (fu • U u ω) ∂μ := by
      rw [← integral_add (hint_re hZ₁_mem).2 (hint_re hZ₂_mem).2]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
        simp only [polyGDeriv_def, hqle, ↓reduceIte, reInner_add_left]; rfl)
    have hM := hU.eLpNorm_le_contMomentBound h2q hs
    have hnn_g : 0 ≤ (∫ ω, ‖xs ω‖ ^ (2 * (q : ℝ)) ∂μ) ^ (1 - 1 / (q : ℝ)) :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
    have hfac_nn : 0 ≤ 2 * contMixingCoeff μ 𝒢 U (2 * q) (u - s) * ‖fu‖ :=
      mul_nonneg (mul_nonneg (by positivity) (contMixingCoeff_nonneg μ 𝒢 U _ _)) (norm_nonneg _)
    have h1 := (hbound_smul hZ₁_m hZ₁_mem).trans (mul_le_mul_of_nonneg_left
      (hZ₁_e.trans (mul_le_mul_of_nonneg_left hM (mul_nonneg (norm_nonneg _) hnn_g))) hfac_nn)
    have h2 := (hbound_smul hZ₂_m hZ₂_mem).trans (mul_le_mul_of_nonneg_left
      (hZ₂_e.trans (mul_le_mul_of_nonneg_left hM (mul_nonneg hc2_nn hnn_g))) hfac_nn)
    rw [hsplit]; linarith

end MomentAndCorrelationHelpers

end Papers.arxiv_2504_00217.ContinuousLMixingInternal
