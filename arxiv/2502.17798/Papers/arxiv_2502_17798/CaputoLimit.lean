/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indranil Ghosh, Hammed Olawale Fatoyinbo,
   "Fractional order induced bifurcations in Caputo-type denatured Morris-Lecar neurons",
   arXiv:2502.17798, https://arxiv.org/abs/2502.17798. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.CaputoAutonomous

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Integer-Order Recovery (`β → 1⁻`) for Local Caputo Fractional Solutions

Extracts the generic `β → 1⁻` Riemann–Liouville kernel convergence and integer-order ODE
recovery machinery used in Section 2 (`\eqref{eq:dML}`, `\eqref{eq:Caputo2}`) of
`arXiv:2502.17798`, proved on standard Lean axioms.

## Main results

- `exists_pos_le_gamma_Icc`: positive lower bound for `Real.Gamma` on `[a, b]` when `0 < a`.
- `tendsto_integral_abs_rpow_sub_one_div_gamma_sub_one`: `L¹(0, T)` kernel convergence
  `∫ u in Ioo 0 T, |u ^ (β - 1) / Real.Gamma β - 1| → 0` as `β → 1⁻`.
- `norm_rl_sub_interval_le`: uniform norm bound comparing the Riemann–Liouville integral
  `riemannLiouvilleIntegral β 0 g t` to `∫ s in 0..t, g s`.
- `hasDerivAt_of_tendstoUniformlyOn_isCaputoLocalSol`: uniform convergence on `[0, T]` as
  `β → 1⁻` of a `β`-indexed family of `ODE.IsCaputoLocalSol` trajectories implies the Volterra
  integral equation on `[0, T]` and `HasDerivAt X₁ (f (X₁ t)) t` on `(0, T)`.

## Source correspondence

* `main.tex` (`arXiv:2502.17798`):
  - Section 2 (`\eqref{eq:dML}`, `\eqref{eq:Caputo2}`, `β → 1` limit).
-/

public section

namespace Papers.arxiv_2502_17798

open Filter MeasureTheory Set
open scoped Topology

/-- Positive lower bound for `Real.Gamma` on a compact interval `[a, b]` with `0 < a`. -/
theorem exists_pos_le_gamma_Icc {a b : ℝ} (ha : 0 < a) :
    ∃ c > 0, ∀ x ∈ Icc a b, c ≤ Real.Gamma x :=
  isCompact_Icc.exists_forall_le'
    (Real.differentiableOn_Gamma_Ioi.continuousOn.mono fun _ hx ↦ ha.trans_le hx.1)
    fun _ hx ↦ Real.Gamma_pos_of_pos (ha.trans_le hx.1)

private lemma integrableOn_abs_rpow_sub_one_div_gamma_sub_one {T β : ℝ} (hT : 0 ≤ T)
    (hβ : β ∈ Ioo (1 / 2 : ℝ) 1) :
    IntegrableOn (fun u : ℝ ↦ |u ^ (β - 1) / Real.Gamma β - 1|) (Ioo 0 T) := by
  have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (β - 1)) (Ioo 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith [hβ.1] : -1 < β - 1))
  have h2 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo 0 T) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  change Integrable _ _
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((h1.div_const (Real.Gamma β)).sub h2).norm

/-- `L¹(0, T)` convergence of the Riemann–Liouville kernel deviation
`u ↦ |u ^ (β - 1) / Real.Gamma β - 1|` to `0` as `β → 1⁻`. -/
theorem tendsto_integral_abs_rpow_sub_one_div_gamma_sub_one {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun β : ℝ ↦ ∫ u in Ioo 0 T, |u ^ (β - 1) / Real.Gamma β - 1|)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  obtain ⟨cG, hcG_pos, hcG⟩ :=
    exists_pos_le_gamma_Icc (a := (1 / 2 : ℝ)) (b := 1) (by norm_num)
  have hrpow := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))
  have hone : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo 0 T) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have hmem : ∀ᶠ β in 𝓝[<] (1 : ℝ), β ∈ Ioo (1 / 2 : ℝ) 1 :=
    Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)
  conv_rhs =>
    rw [← (integral_zero (G := ℝ) (μ := volume.restrict (Ioo 0 T)) :
      (∫ _ in Ioo 0 T, (0 : ℝ)) = 0)]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence _
    (hmem.mono fun β hβ ↦ (integrableOn_abs_rpow_sub_one_div_gamma_sub_one hT hβ).1)
    ?_ (((hone.add hrpow).const_mul (1 / cG)).add hone) ?_
  · filter_upwards [hmem] with β hβ
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hG_pos : 0 < Real.Gamma β := Real.Gamma_pos_of_pos (by linarith [hβ.1])
    have hpow : u ^ (β - 1) ≤ 1 + u ^ (-(1 / 2 : ℝ)) := by
      rcases le_or_gt 1 u with hu1 | hu1
      · have hle : u ^ (β - 1) ≤ 1 := by
          simpa [Real.rpow_zero] using
            Real.rpow_le_rpow_of_exponent_le hu1 (by linarith [hβ.2] : β - 1 ≤ 0)
        exact hle.trans (le_add_of_nonneg_right (Real.rpow_nonneg hu.1.le _))
      · exact (Real.rpow_le_rpow_of_exponent_ge hu.1 hu1.le (by linarith [hβ.1])).trans
          (le_add_of_nonneg_left zero_le_one)
    have hnn : 0 ≤ 1 + u ^ (-(1 / 2 : ℝ)) :=
      add_nonneg zero_le_one (Real.rpow_nonneg hu.1.le _)
    have hdiv : u ^ (β - 1) / Real.Gamma β ≤ 1 / cG * (1 + u ^ (-(1 / 2 : ℝ))) :=
      ((div_le_div_of_nonneg_right hpow hG_pos.le).trans
        (div_le_div_of_nonneg_left hnn hcG_pos (hcG β ⟨hβ.1.le, hβ.2.le⟩))).trans_eq (by ring)
    have htri : |u ^ (β - 1) / Real.Gamma β - 1| ≤ u ^ (β - 1) / Real.Gamma β + 1 :=
      abs_le.mpr ⟨by linarith [div_nonneg (Real.rpow_nonneg hu.1.le (β - 1)) hG_pos.le],
        by linarith⟩
    change ‖|u ^ (β - 1) / Real.Gamma β - 1|‖ ≤ 1 / cG * (1 + u ^ (-(1 / 2 : ℝ))) + 1
    rw [Real.norm_eq_abs, abs_abs]; linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hG : ContinuousAt Real.Gamma 1 :=
      (Real.differentiableAt_Gamma fun m h ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
    have hG1 : Real.Gamma 1 ≠ 0 := by rw [Real.Gamma_one]; exact one_ne_zero
    have hc : ContinuousAt (fun β : ℝ ↦ u ^ (β - 1) / Real.Gamma β) 1 :=
      (ContinuousAt.rpow continuousAt_const
        (continuousAt_id.sub (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) 1))
        (Or.inl hu.1.ne')).div hG hG1
    have hlim' : Tendsto (fun β : ℝ ↦ u ^ (β - 1) / Real.Gamma β) (𝓝[<] 1) (𝓝 1) := by
      simpa [sub_self, Real.rpow_zero, Real.Gamma_one] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
    have hsub : Tendsto (fun β : ℝ ↦ u ^ (β - 1) / Real.Gamma β - 1) (𝓝[<] 1) (𝓝 0) := by
      simpa using hlim'.sub_const (1 : ℝ)
    simpa using hsub.abs

/-- Norm bound on the difference between the Riemann–Liouville fractional integral of order
`β ∈ (1 / 2, 1)` and the classical Riemann integral on `[0, t]` in terms of the `L¹(0, T)` kernel
deviation. -/
theorem norm_rl_sub_interval_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {T t β M : ℝ} (hT : 0 ≤ T) (ht0 : 0 < t) (htT : t ≤ T)
    (hβ : β ∈ Ioo (1 / 2 : ℝ) 1) (hg : ContinuousOn g (Icc 0 T))
    (hM : ∀ s ∈ Ioo 0 t, ‖g s‖ ≤ M) :
    ‖riemannLiouvilleIntegral β 0 g t - ∫ s in (0 : ℝ)..t, g s‖ ≤
      M * ∫ u in Ioo 0 T, |u ^ (β - 1) / Real.Gamma β - 1| := by
  have hβ0 : 0 < β := by linarith [hβ.1]
  have hM_nn : 0 ≤ M :=
    (norm_nonneg (g (t / 2))).trans (hM (t / 2) ⟨by linarith, by linarith⟩)
  rw [riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le ht0.le,
    integral_Ioc_eq_integral_Ioo, ← integral_sub
      (riemannLiouvilleIntegrable_iff.mp
        (ContinuousOn.riemannLiouvilleIntegrable hβ0 (hg.mono (Icc_subset_Icc_right htT))))
      (hg.integrableOn_Icc.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right htT)))]
  have hker := integrableOn_abs_rpow_sub_one_div_gamma_sub_one hT hβ
  have hii := ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht0.le).mpr
    (hker.mono_set (Ioo_subset_Ioo_right htT))).comp_sub_left t |>.symm
  rw [sub_self, sub_zero] at hii
  calc ‖∫ s in Ioo 0 t, (((t - s) ^ (β - 1) / Real.Gamma β) • g s - g s)‖
      ≤ ∫ s in Ioo 0 t, M * |(t - s) ^ (β - 1) / Real.Gamma β - 1| := by
        refine norm_integral_le_of_norm_le
          (((intervalIntegrable_iff_integrableOn_Ioo_of_le ht0.le).mp hii).const_mul M) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [show ((t - s) ^ (β - 1) / Real.Gamma β) • g s - g s =
            ((t - s) ^ (β - 1) / Real.Gamma β - 1) • g s by rw [sub_smul, one_smul],
          norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM s hs) (abs_nonneg _)
    _ = M * ∫ u in Ioo 0 t, |u ^ (β - 1) / Real.Gamma β - 1| := by
        rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le ht0.le, ← intervalIntegral.integral_of_le ht0.le,
          intervalIntegral.integral_comp_sub_left (fun u ↦ |u ^ (β - 1) / Real.Gamma β - 1|) t,
          sub_self, sub_zero]
    _ ≤ M * ∫ u in Ioo 0 T, |u ^ (β - 1) / Real.Gamma β - 1| := mul_le_mul_of_nonneg_left
        (integral_mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right htT) le_rfl)
          (ae_of_all _ fun _ ↦ abs_nonneg _) hker) hM_nn

/-- Integer-order ODE recovery (`β → 1⁻`) for a uniformly convergent family of local Caputo
solutions on `[0, T]` with continuous autonomous vector field `f`: the limit trajectory `X₁`
is continuous on `[0, T]`, solves the Volterra integral equation on `[0, T]`, and satisfies
`HasDerivAt X₁ (f (X₁ t)) t` and `deriv X₁ t = f (X₁ t)` on `(0, T)`. -/
theorem hasDerivAt_of_tendstoUniformlyOn_isCaputoLocalSol
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    {f : E → E} (hf_cont : Continuous f) {T : ℝ} (hT : 0 < T) {X : ℝ → ℝ → E} {X₁ : ℝ → E}
    (hsol : ∀ᶠ β in 𝓝[<] (1 : ℝ), ODE.IsCaputoLocalSol β f T (X β))
    (hlim : TendstoUniformlyOn X X₁ (𝓝[<] (1 : ℝ)) (Icc 0 T)) :
    ContinuousOn X₁ (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, X₁ t = X₁ 0 + ∫ s in (0 : ℝ)..t, f (X₁ s)) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt X₁ (f (X₁ t)) t ∧ deriv X₁ t = f (X₁ t)) := by
  have hX₁_cont := hlim.continuousOn (hsol.frequently.mono fun _ hβ ↦ hβ.continuousOn)
  have h_pt : ∀ t ∈ Icc 0 T, Tendsto (fun β ↦ X β t) (𝓝[<] (1 : ℝ)) (𝓝 (X₁ t)) := fun t ht ↦
    Metric.tendsto_nhds.mpr fun ε hε ↦ (Metric.tendstoUniformlyOn_iff.mp hlim ε hε).mono
      fun _ hβ ↦ by simpa [dist_comm] using hβ t ht
  obtain ⟨cG1, hcG1_pos, hcG1⟩ :=
    exists_pos_le_gamma_Icc (a := (3 / 2 : ℝ)) (b := 2) (by norm_num)
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hX₁_cont
  have hunif : UniformContinuousOn f (Metric.closedBall 0 (max R 0 + 1)) :=
    (isCompact_closedBall (0 : E) _).uniformContinuousOn_of_continuous hf_cont.continuousOn
  have hfX₁_cont : ContinuousOn (fun s ↦ f (X₁ s)) (Icc 0 T) :=
    hf_cont.comp_continuousOn hX₁_cont
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hfX₁_cont
  have hmem : ∀ᶠ β in 𝓝[<] (1 : ℝ), β ∈ Ioo (1 / 2 : ℝ) 1 :=
    Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)
  have hmem01 : ∀ᶠ β in 𝓝[<] (1 : ℝ), β ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT zero_lt_one
  have h_int_eq : ∀ t ∈ Icc 0 T, X₁ t = X₁ 0 + ∫ s in (0 : ℝ)..t, f (X₁ s) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [intervalIntegral.integral_same]
    · have hdiff : Tendsto (fun β ↦ riemannLiouvilleIntegral β 0 (fun s ↦ f (X β s)) t -
          riemannLiouvilleIntegral β 0 (fun s ↦ f (X₁ s)) t) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        rw [Metric.tendsto_nhds]; intro ε hε
        have hM1 : 0 < max T 1 := lt_max_of_lt_right zero_lt_one
        let η : ℝ := (ε / 2) * cG1 / max T 1; have hη_pos : 0 < η := by positivity
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif η hη_pos
        filter_upwards
          [Metric.tendstoUniformlyOn_iff.mp hlim (min 1 δ) (lt_min zero_lt_one hδ_pos),
            hsol, hmem] with
          β hβ_unif hβ_sol hβ_ioo
        have hβ0 : 0 < β := by linarith [hβ_ioo.1]
        have hfXβ_cont : ContinuousOn (fun s ↦ f (X β s)) (Icc 0 T) :=
          hf_cont.comp_continuousOn hβ_sol.continuousOn
        rw [dist_zero_right, ← riemannLiouvilleIntegral_sub
          (ContinuousOn.riemannLiouvilleIntegrable hβ0
            (hfXβ_cont.mono (Icc_subset_Icc_right ht.2)))
          (ContinuousOn.riemannLiouvilleIntegrable hβ0
            (hfX₁_cont.mono (Icc_subset_Icc_right ht.2)))]
        have hbd := norm_riemannLiouvilleIntegral_le hβ0 ht0.le (M := η)
          (f := fun s ↦ f (X β s) - f (X₁ s)) fun s hs ↦ by
            have hs_icc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
            have h1 : ‖X β s - X₁ s‖ ≤ 1 := by
              rw [← dist_eq_norm, dist_comm]
              exact (hβ_unif s hs_icc).le.trans (min_le_left _ _)
            rw [← dist_eq_norm]; refine (hδ (X β s) ?_ (X₁ s) ?_ ?_).le
            · rw [Metric.mem_closedBall, dist_zero_right,
                show X β s = (X β s - X₁ s) + X₁ s by abel]
              exact (norm_add_le _ _).trans (by linarith [h1, hR s hs_icc, le_max_left R 0])
            · rw [Metric.mem_closedBall, dist_zero_right]
              exact (hR s hs_icc).trans ((le_max_left R 0).trans (by linarith))
            · rw [dist_comm]; exact (hβ_unif s hs_icc).trans_le (min_le_right _ _)
        change ‖riemannLiouvilleIntegral β 0 ((fun s ↦ f (X β s)) - fun s ↦ f (X₁ s)) t‖ ≤
          η * (t - 0) ^ β / Real.Gamma (β + 1) at hbd
        have ht_pow : t ^ β ≤ max T 1 := by
          rcases le_or_gt t 1 with ht1 | ht1
          · exact (Real.rpow_le_one ht0.le ht1 hβ0.le).trans (le_max_right _ _)
          · exact ((Real.rpow_le_rpow_of_exponent_le ht1.le hβ_ioo.2.le).trans_eq
              (Real.rpow_one t)).trans (ht.2.trans (le_max_left _ _))
        have hdiv_le : η * t ^ β / Real.Gamma (β + 1) ≤ η * max T 1 / cG1 :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht_pow hη_pos.le)
            (Real.Gamma_pos_of_pos (by linarith)).le).trans
            (div_le_div_of_nonneg_left (by positivity) hcG1_pos
              (hcG1 (β + 1) ⟨by linarith [hβ_ioo.1], by linarith [hβ_ioo.2]⟩))
        have heq : η * max T 1 / cG1 = ε / 2 := by
          dsimp [η]; field_simp [hcG1_pos.ne', hM1.ne']
        rw [sub_zero] at hbd; linarith [hbd, hdiv_le, heq]
      have hmain : Tendsto (fun β ↦ riemannLiouvilleIntegral β 0 (fun s ↦ f (X₁ s)) t)
          (𝓝[<] (1 : ℝ)) (𝓝 (∫ s in (0 : ℝ)..t, f (X₁ s))) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hmem.mono fun β hβ ↦
            norm_rl_sub_interval_le hT.le ht0 ht.2 hβ hfX₁_cont
              fun s hs ↦ hM s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
          (by simpa using
            (tendsto_integral_abs_rpow_sub_one_div_gamma_sub_one hT.le).const_mul M)
      exact tendsto_nhds_unique (h_pt t ht) (((h_pt 0 ⟨le_rfl, hT.le⟩).add
        (by simpa only [sub_add_cancel, zero_add] using hdiff.add hmain)).congr'
        ((hsol.and hmem01).mono fun _ ⟨hβ, hβ_ioo⟩ ↦
          (hβ.eq_add_riemannLiouvilleIntegral hβ_ioo.1 hβ_ioo.2 ht).symm))
  refine ⟨hX₁_cont, h_int_eq, fun t ht ↦ ?_⟩
  have hdX₁ : HasDerivAt X₁ (f (X₁ t)) t := by
    simpa using ((hasDerivAt_const t (X₁ 0)).add (intervalIntegral.integral_hasDerivAt_right
      ((hfX₁_cont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
        (hfX₁_cont.mono Ioo_subset_Icc_self) t ht)
      (hf_cont.continuousAt.comp ((hX₁_cont t (Ioo_subset_Icc_self ht)).continuousAt
        (Icc_mem_nhds ht.1 ht.2))))).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Icc 0 T, Icc_mem_nhds ht.1 ht.2, h_int_eq⟩)
  exact ⟨hdX₁, hdX₁.deriv⟩

end Papers.arxiv_2502_17798
