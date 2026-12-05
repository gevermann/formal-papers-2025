/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo M. de Carvalho-Neto, Cícero L.
   Frota, Pedro G. P. Torelli, "A General Version of Carathéodory's Existence and Uniqueness
   Theorem", arXiv:2505.24516 (v1), https://arxiv.org/abs/2505.24516v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24516.FractionalCalculus

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Critical-Exponent Blowup and Nonexistence Theorem

Constructs under standard Lean axioms an explicit Hardy–Littlewood critical-exponent blowup kernel
$\sigma \in L^p(0, T)$ whose Riemann–Liouville fractional integral of order $1 / p$ diverges as
$t \to (T / 2)^-$, and proves Theorem `\ref{202505021500}` of `arXiv:2505.24516v1`: when some
fractional differentiation order satisfies $\alpha_{j_0} = 1 / p$ (`p > 1`), the multi-order Caputo
fractional Cauchy problem may fail to admit any solution even for $L^\infty$-Lipschitz
$L^p$-Carathéodory vector fields.

## Main declarations

- `Papers.arxiv_2505_24516.exists_memLp_unbounded_riemannLiouvilleIntegral_inv`: constructive
  Hardy–Littlewood blowup kernel $\sigma \in L^p(0, T)$ whose Riemann–Liouville integral of order
  $1 / p$ diverges to $+\infty$ as $t \to (T / 2)^-$.
- `Papers.arxiv_2505_24516.exists_isLpCaratheodory_no_fractionalCauchySolution_of_eq_inv`,
  `Papers.arxiv_2505_24516.exists_caratheodory_growth_no_fractionalCauchySolution_of_eq_inv`:
  nonexistence of solutions to the multi-order Caputo fractional Cauchy problem when some order
  satisfies $\alpha_{j_0} = 1 / p$.

## Source correspondence

- `Fract_Carath10.tex` (`arXiv:2505.24516v1`):
  - Section 3 Theorem `\ref{202505021500}` and proof (L577–595):
    `exists_memLp_unbounded_riemannLiouvilleIntegral_inv`,
    `exists_isLpCaratheodory_no_fractionalCauchySolution_of_eq_inv`,
    `exists_caratheodory_growth_no_fractionalCauchySolution_of_eq_inv`.

## Formalization Notes

None in Theorem `\ref{202505021500}`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2505_24516

/-! ### Hardy–Littlewood Critical-Exponent Blowup Kernel -/

section BlowupKernel

private lemma memLp_of_integrable_norm_rpow {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} {f : ℝ → E} {q : ℝ} (hq : 0 < q) (hf_meas : AEStronglyMeasurable f μ)
    (hf_int : Integrable (fun s ↦ ‖f s‖ ^ q) μ) :
    MemLp f (ENNReal.ofReal q) μ := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hnn : 0 ≤ ∫ s, ‖f s‖ ^ q ∂μ := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hlint : ∫⁻ s, ‖f s‖ₑ ^ q ∂μ = ENNReal.ofReal (∫ s, ‖f s‖ ^ q ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact lintegral_congr fun _ ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le, ofReal_norm]
  have hel : eLpNorm f (ENNReal.ofReal q) μ =
      ENNReal.ofReal ((∫ s, ‖f s‖ ^ q ∂μ) ^ (1 / q)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hf_meas,
      ENNReal.toReal_ofReal hq.le, hlint, ENNReal.ofReal_rpow_of_nonneg hnn (by positivity)]
  exact memLp_iff.mpr (hel ▸ ENNReal.ofReal_lt_top)

/-- Constructive Hardy–Littlewood blowup witness: for every `T > 0` and `p > 1`, there exists
`σ ∈ L^p(0, T)` which is Riemann–Liouville integrable of critical order `1 / p` at every
`t ∈ (0, T / 2)` and whose Riemann–Liouville fractional integral of order `1 / p` diverges to
`+∞` as `t` approaches `T / 2` from the left. -/
theorem exists_memLp_unbounded_riemannLiouvilleIntegral_inv {T p : ℝ}
    (hT : 0 < T) (hp : 1 < p) :
    ∃ σ : ℝ → ℝ, MemLp σ (ENNReal.ofReal p) (volume.restrict (Ioo 0 T)) ∧
      (∀ t ∈ Ioo 0 (T / 2), RiemannLiouvilleIntegrable (1 / p) 0 σ t) ∧
      ∀ B : ℝ, ∃ δ > 0, δ < T / 2 ∧
        ∀ t ∈ Ioo (T / 2 - δ) (T / 2), B < riemannLiouvilleIntegral (1 / p) 0 σ t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let α : ℝ := 1 / p
  have hα0 : 0 < α := one_div_pos.mpr hp0
  have hα1 : α < 1 := (div_lt_one hp0).mpr hp
  let β : ℝ := (α + 1) / 2
  have h1β : 0 < 1 - β := by dsimp [β]; linarith
  have hpβ : 1 < p * β := by
    have : p * α = 1 := mul_one_div_cancel hp0.ne'
    dsimp [β]; nlinarith
  have h1pβ : 1 - p * β < 0 := by linarith
  let L : ℝ → ℝ := fun s ↦ -Real.log ((T / 2 - s) / T)
  have hL_pos : ∀ {s : ℝ}, 0 ≤ s → s < T / 2 → 0 < L s := fun {_} _ hsT ↦
    neg_pos.mpr (Real.log_neg (div_pos (by linarith) hT) ((div_lt_one hT).mpr (by linarith)))
  have hL_deriv : ∀ {s : ℝ}, s < T / 2 → HasDerivAt L ((T / 2 - s)⁻¹) s := by
    intro s hsT
    have hd_inner : HasDerivAt (fun r ↦ (T / 2 - r) / T) ((0 - 1) / T) s :=
      ((hasDerivAt_const s (T / 2)).sub (hasDerivAt_id s)).div_const T
    refine ((hd_inner.log (div_pos (by linarith) hT).ne').neg).congr_deriv ?_
    have hsub : T / 2 - s ≠ 0 := by linarith
    field_simp [hT.ne', hsub]; ring
  have hL_pow_deriv : ∀ {γ s : ℝ}, γ ≠ 0 → 0 ≤ s → s < T / 2 →
      HasDerivAt (fun r ↦ γ⁻¹ * (L r) ^ γ) ((T / 2 - s)⁻¹ * (L s) ^ (γ - 1)) s := by
    intro γ s hγ hs0 hsT
    refine (((hL_deriv hsT).rpow_const
      (Or.inl (hL_pos hs0 hsT).ne')).const_mul γ⁻¹).congr_deriv ?_
    field_simp [hγ]
  have hL_tendsto : Tendsto L (𝓝[<] (T / 2)) atTop := by
    have hratio : Tendsto (fun s ↦ (T / 2 - s) / T) (𝓝[<] (T / 2)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous fun s ↦ (T / 2 - s) / T := by fun_prop
        simpa [sub_self] using (hc.continuousWithinAt (s := Iio (T / 2)) (x := T / 2)).tendsto
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact div_pos (sub_pos.mpr hs) hT
    exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hratio)
  let σ₀ : ℝ → ℝ := fun s ↦ (T / 2 - s) ^ (-α) * (L s) ^ (-β)
  let σ : ℝ → ℝ := (Ioo 0 (T / 2)).indicator σ₀
  have hσ0_cont_on : ∀ {t : ℝ}, t < T / 2 → ContinuousOn σ₀ (Icc 0 t) := by
    intro t ht2
    have hL_cont_t : ContinuousOn L (Icc 0 t) := fun s hs ↦
      (hL_deriv (hs.2.trans_lt ht2)).continuousAt.continuousWithinAt
    have hsub_cont : ContinuousOn (fun s ↦ T / 2 - s) (Icc 0 t) :=
      continuousOn_const.sub continuousOn_id
    have hL_pow_cont : ContinuousOn (fun s ↦ (L s) ^ (-β)) (Icc 0 t) :=
      hL_cont_t.rpow_const fun s hs ↦ Or.inl (hL_pos hs.1 (hs.2.trans_lt ht2)).ne'
    exact (hsub_cont.rpow_const fun s hs ↦
      Or.inl (sub_pos.mpr (hs.2.trans_lt ht2)).ne').mul hL_pow_cont
  refine ⟨σ, ?_, ?_, ?_⟩
  · let G : ℝ → ℝ := fun s ↦ if s < T / 2 then (1 - p * β)⁻¹ * (L s) ^ (1 - p * β) else 0
    have hG_cont : ContinuousOn G (Icc 0 (T / 2)) := by
      intro s₀ hs₀
      rcases lt_or_eq_of_le hs₀.2 with hs_lt | rfl
      · have hc_at : ContinuousAt (fun s ↦ (1 - p * β)⁻¹ * (L s) ^ (1 - p * β)) s₀ :=
          (hL_pow_deriv h1pβ.ne hs₀.1 hs_lt).continuousAt
        have hev_eq : (fun s ↦ (1 - p * β)⁻¹ * (L s) ^ (1 - p * β)) =ᶠ[𝓝 s₀] G := by
          filter_upwards [Iio_mem_nhds hs_lt] with s (hs : s < T / 2); simp [G, hs]
        exact (hc_at.congr hev_eq).continuousWithinAt
      · rw [Metric.continuousWithinAt_iff]
        simp only [G, lt_irrefl, ↓reduceIte]
        have hpow_lim : Tendsto (fun s ↦ (L s) ^ (1 - p * β)) (𝓝[<] (T / 2)) (𝓝 0) := by
          have hneg : 0 < -(1 - p * β) := by linarith
          simpa [Function.comp_def, neg_neg] using (tendsto_rpow_neg_atTop hneg).comp hL_tendsto
        have hlim : Tendsto (fun s ↦ (1 - p * β)⁻¹ * (L s) ^ (1 - p * β))
            (𝓝[<] (T / 2)) (𝓝 0) := by
          simpa [mul_zero] using hpow_lim.const_mul (1 - p * β)⁻¹
        rw [Metric.tendsto_nhdsWithin_nhds] at hlim
        intro ε hε
        obtain ⟨δ, hδ, hball⟩ := hlim ε hε
        refine ⟨δ, hδ, fun s hs hd ↦ ?_⟩
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · simpa using hε
        · simpa [hlt] using hball hlt hd
    have hG_deriv : ∀ s ∈ Ioo 0 (T / 2),
        HasDerivAt G ((T / 2 - s)⁻¹ * (L s) ^ (-p * β)) s := by
      intro s hs
      have hd := hL_pow_deriv h1pβ.ne hs.1.le hs.2
      rw [show 1 - p * β - 1 = -p * β by ring] at hd
      exact hd.congr_of_eventuallyEq (by
        filter_upwards [Iio_mem_nhds hs.2] with r (hr : r < T / 2); simp [G, hr])
    have hint_half : IntegrableOn (fun s ↦ (T / 2 - s)⁻¹ * (L s) ^ (-p * β))
        (Ioo 0 (T / 2)) :=
      (intervalIntegral.integrableOn_deriv_of_nonneg hG_cont hG_deriv fun s hs ↦
        mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hs.2).le)
          (Real.rpow_nonneg (hL_pos hs.1.le hs.2).le _)).mono_set Ioo_subset_Ioc_self
    have hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ioo 0 T)) :=
      ((((measurable_const.sub measurable_id).pow_const (-α)).mul
        ((((measurable_const.sub measurable_id).div_const T).log).neg.pow_const
          (-β))).indicator measurableSet_Ioo).aestronglyMeasurable
    have hσ_int : Integrable (fun s ↦ ‖σ s‖ ^ p) (volume.restrict (Ioo 0 T)) := by
      have hind : Integrable ((Ioo 0 (T / 2)).indicator
          fun s ↦ (T / 2 - s)⁻¹ * (L s) ^ (-p * β)) (volume.restrict (Ioo 0 T)) := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right (by linarith))]
        exact hint_half
      refine hind.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
      by_cases hs : s ∈ Ioo 0 (T / 2)
      · have hsub_pos : 0 < T / 2 - s := sub_pos.mpr hs.2
        have hLs : 0 < L s := hL_pos hs.1.le hs.2
        have hσ_pos : 0 < σ₀ s :=
          mul_pos (Real.rpow_pos_of_pos hsub_pos _) (Real.rpow_pos_of_pos hLs _)
        simp only [σ, indicator_of_mem hs, Real.norm_eq_abs, abs_of_pos hσ_pos]
        dsimp [σ₀]
        rw [Real.mul_rpow (Real.rpow_nonneg hsub_pos.le _) (Real.rpow_nonneg hLs.le _),
          ← Real.rpow_mul hsub_pos.le, ← Real.rpow_mul hLs.le,
          show -α * p = -1 by dsimp [α]; field_simp [hp0.ne'],
          Real.rpow_neg_one, show -β * p = -p * β by ring]
      · simp [σ, indicator_of_notMem hs, Real.zero_rpow hp0.ne']
    exact memLp_of_integrable_norm_rpow hp0 hσ_meas hσ_int
  · intro t ht
    have hrl0 : RiemannLiouvilleIntegrable α 0 σ₀ t :=
      (hσ0_cont_on ht.2).riemannLiouvilleIntegrable hα0
    change RiemannLiouvilleIntegrable α 0 σ t
    rw [riemannLiouvilleIntegrable_iff] at hrl0 ⊢
    refine hrl0.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
    have hs_mem : s ∈ Ioo 0 (T / 2) := ⟨hs.1, hs.2.trans ht.2⟩
    dsimp [σ]
    rw [indicator_of_mem hs_mem]
  · have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
    let F : ℝ → ℝ := fun s ↦ (1 - β)⁻¹ * (L s) ^ (1 - β)
    have hRL_ge : ∀ t ∈ Ioo 0 (T / 2),
        (Real.Gamma α)⁻¹ * (F t - F 0) ≤ riemannLiouvilleIntegral α 0 σ t := by
      intro t ht
      rw [riemannLiouvilleIntegral_congr fun s hs ↦
        indicator_of_mem (⟨hs.1, hs.2.trans ht.2⟩ : s ∈ Ioo 0 (T / 2)) σ₀]
      have hL_cont_t : ContinuousOn L (Icc 0 t) := fun s hs ↦
        (hL_deriv (hs.2.trans_lt ht.2)).continuousAt.continuousWithinAt
      have hsub_cont : ContinuousOn (fun s ↦ T / 2 - s) (Icc 0 t) :=
        continuousOn_const.sub continuousOn_id
      have hL_pow_cont : ContinuousOn (fun s ↦ (L s) ^ (-β)) (Icc 0 t) :=
        hL_cont_t.rpow_const fun s hs ↦ Or.inl (hL_pos hs.1 (hs.2.trans_lt ht.2)).ne'
      have hσ0_cont : ContinuousOn σ₀ (Icc 0 t) := hσ0_cont_on ht.2
      let g_lo : ℝ → ℝ := fun s ↦ (T / 2 - s)⁻¹ * (L s) ^ (-β)
      have hg_lo_cont : ContinuousOn g_lo (Icc 0 t) :=
        (hsub_cont.inv₀ fun s hs ↦ (sub_pos.mpr (hs.2.trans_lt ht.2)).ne').mul hL_pow_cont
      have hF_cont : ContinuousOn F (Icc 0 t) :=
        continuousOn_const.mul (hL_cont_t.rpow_const fun _ _ ↦ Or.inr h1β.le)
      have hF_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt F (g_lo s) s := by
        intro s hs
        simpa [g_lo, show 1 - β - 1 = -β by ring] using
          hL_pow_deriv h1β.ne' hs.1.le (hs.2.trans ht.2)
      have hftc : (∫ s in Ioo 0 t, g_lo s) = F t - F 0 := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le hF_cont hF_deriv
          (hg_lo_cont.intervalIntegrable_of_Icc ht.1.le)
      rw [← hftc, ← integral_const_mul, riemannLiouvilleIntegral_def]
      refine setIntegral_mono_on ((hg_lo_cont.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self).const_mul _) (hσ0_cont.riemannLiouvilleIntegrable hα0)
        measurableSet_Ioo fun s hs ↦ ?_
      have hts : 0 < t - s := sub_pos.mpr hs.2
      have hsT : 0 < T / 2 - s := sub_pos.mpr (hs.2.trans ht.2)
      have hLs : 0 < L s := hL_pos hs.1.le (hs.2.trans ht.2)
      have hrpow_ge : (T / 2 - s) ^ (α - 1) ≤ (t - s) ^ (α - 1) :=
        Real.rpow_le_rpow_of_nonpos hts (by linarith [ht.2]) (by linarith)
      rw [smul_eq_mul]
      calc (Real.Gamma α)⁻¹ * g_lo s
          = (Real.Gamma α)⁻¹ * ((T / 2 - s) ^ (α - 1) * σ₀ s) := by
            dsimp [g_lo, σ₀]
            rw [← mul_assoc ((T / 2 - s) ^ (α - 1)), ← Real.rpow_add hsT,
              show α - 1 + -α = -1 by ring, Real.rpow_neg_one]
        _ ≤ (Real.Gamma α)⁻¹ * ((t - s) ^ (α - 1) * σ₀ s) := by
            have : 0 ≤ σ₀ s := mul_nonneg (Real.rpow_nonneg hsT.le _) (Real.rpow_nonneg hLs.le _)
            gcongr
        _ = (t - s) ^ (α - 1) / Real.Gamma α * σ₀ s := by ring
    have hF_atTop : Tendsto (fun t ↦ (Real.Gamma α)⁻¹ * (F t - F 0)) (𝓝[<] (T / 2)) atTop :=
      Tendsto.const_mul_atTop (inv_pos.mpr hGα) (tendsto_atTop_add_const_right _ (-F 0)
        (Tendsto.const_mul_atTop (inv_pos.mpr h1β) ((tendsto_rpow_atTop h1β).comp hL_tendsto)))
    intro B
    have hev : {t : ℝ | B + 1 ≤ (Real.Gamma α)⁻¹ * (F t - F 0)} ∈ 𝓝[<] (T / 2) :=
      hF_atTop.eventually (eventually_ge_atTop (B + 1))
    rw [Metric.mem_nhdsWithin_iff] at hev
    obtain ⟨r, hr_pos, hr_sub⟩ := hev
    let δ : ℝ := min r (T / 4)
    refine ⟨δ, lt_min hr_pos (by linarith), (min_le_right _ _).trans_lt (by linarith),
      fun t ht ↦ ?_⟩
    have ht_ball : t ∈ Metric.ball (T / 2) r ∩ Iio (T / 2) := by
      refine ⟨?_, ht.2⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr ht.2)]
      linarith [ht.1, min_le_left r (T / 4)]
    have ht_Ioo_0 : t ∈ Ioo 0 (T / 2) := ⟨by linarith [ht.1, min_le_right r (T / 4)], ht.2⟩
    have hB1 : B + 1 ≤ (Real.Gamma α)⁻¹ * (F t - F 0) := hr_sub ht_ball
    have hge := hRL_ge t ht_Ioo_0
    dsimp [α] at hge
    linarith

end BlowupKernel

/-! ### Critical-Exponent Nonexistence When $\alpha_{j_0} = 1 / p$ -/

section CriticalExponentNonexistence

private noncomputable def singleCLM {n : ℕ} (j₀ : Fin n) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single j₀ 1)

private lemma singleCLM_apply {n : ℕ} (j₀ : Fin n) (r : ℝ) :
    singleCLM j₀ r = EuclideanSpace.single j₀ r := by
  ext k
  simp only [singleCLM, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
    PiLp.smul_apply, smul_eq_mul, PiLp.ofLp_single]
  by_cases h : k = j₀ <;> simp [h]

/-- Critical-exponent nonexistence for multi-order fractional Cauchy problems: for every `n : ℕ`,
`T > 0`, `p > 1`, order tuple `α : Fin n → ℝ`, and index `j₀ : Fin n` with `α j₀ = 1 / p`, there
exists an $L^\infty$-Lipschitz $L^p$-Carathéodory vector field `f` on `ℝ^n × [0, T]` such that the
fractional Cauchy problem admits no solution for any initial value `ξ ∈ ℝ^n`. -/
theorem exists_isLpCaratheodory_no_fractionalCauchySolution_of_eq_inv {n : ℕ} {T p : ℝ}
    {α : Fin n → ℝ} (hT : 0 < T) (hp : 1 < p) {j₀ : Fin n} (hj₀ : α j₀ = 1 / p) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n),
      IsLpCaratheodory (ENNReal.ofReal p) T f ∧
      SatisfiesLipschitzLp ⊤ T f ∧
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        ¬ ∃ φ : ℝ → EuclideanSpace ℝ (Fin n),
          IsFractionalCauchySolution T α (ENNReal.ofReal p) f ξ φ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1p0 : 0 < 1 / p := one_div_pos.mpr hp0
  have h1p1 : 1 / p < 1 := (div_lt_one hp0).mpr hp
  obtain ⟨σ, hσ_lp, hσ_rl, hσ_unb⟩ := exists_memLp_unbounded_riemannLiouvilleIntegral_inv hT hp
  let f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) :=
    fun x t ↦ x + EuclideanSpace.single j₀ (σ t)
  have hcar : IsCaratheodory T f := by
    rw [isCaratheodory_iff]
    refine ⟨Filter.Eventually.of_forall fun _ ↦ continuous_id.add continuous_const, fun x ↦ ?_⟩
    have hsingle : (fun t ↦ EuclideanSpace.single j₀ (σ t)) = fun t ↦ singleCLM j₀ (σ t) :=
      funext fun t ↦ (singleCLM_apply j₀ (σ t)).symm
    exact aestronglyMeasurable_const.add
      (hsingle ▸ (singleCLM j₀).continuous.comp_aestronglyMeasurable hσ_lp.aestronglyMeasurable)
  have hgr : SatisfiesGrowthLp (ENNReal.ofReal p) T f := by
    rw [satisfiesGrowthLp_iff]
    refine ⟨fun t ↦ ‖σ t‖, hσ_lp.norm, 1, zero_lt_one,
      fun x ↦ Filter.Eventually.of_forall fun t ↦ ?_⟩
    simpa [f, PiLp.norm_single] using norm_add_le x (EuclideanSpace.single j₀ (σ t))
  have hlip_top : SatisfiesLipschitzLp ⊤ T f := by
    rw [satisfiesLipschitzLp_iff]
    exact ⟨fun _ ↦ 1, memLp_const (1 : ℝ),
      fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp [f]⟩
  have hlip_one : SatisfiesLipschitzLp 1 T f := by
    rw [satisfiesLipschitzLp_iff]
    exact ⟨fun _ ↦ 1, memLp_const (1 : ℝ),
      fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp [f]⟩
  refine ⟨f, (isLpCaratheodory_iff _ _ _).mpr ⟨hcar, hgr, hlip_one⟩, hlip_top, ?_⟩
  rintro ξ ⟨φ, hsol⟩
  rw [isFractionalCauchySolution_iff] at hsol
  obtain ⟨hφ_cont, _, g, _, hg_cap, hg_ae⟩ := hsol
  let φ₀ : ℝ → ℝ := fun t ↦ φ t j₀
  let g₀ : ℝ → ℝ := fun t ↦ g t j₀
  have hφ₀_cont : ContinuousOn φ₀ (Icc 0 T) :=
    (EuclideanSpace.proj j₀).continuous.comp_continuousOn hφ_cont
  have hcap₀ : HasWeakCaputoDeriv (1 / p) T φ₀ g₀ := by simpa [hj₀] using hg_cap j₀
  have hae_rl : riemannLiouvilleIntegral (1 / p) 0 g₀ =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ φ₀ t - φ₀ 0 :=
    riemannLiouvilleIntegral_hasWeakCaputoDeriv_ae_eq ⟨h1p0, h1p1⟩ hT.le hφ₀_cont hcap₀
  have hg₀_ae : g₀ =ᵐ[volume.restrict (Ioo 0 T)] fun s ↦ φ₀ s + σ s := by
    filter_upwards [hg_ae] with s hs
    simpa [g₀, φ₀, f] using congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j₀) hs
  have hrl_congr := riemannLiouvilleIntegral_congr_ae (α := 1 / p) hg₀_ae
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφ₀_cont.sub continuousOn_const)
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_riemannLiouvilleIntegral h1p0 hT.le hφ₀_cont)
  obtain ⟨δ, hδ_pos, hδ_lt, hB⟩ := hσ_unb (M₁ + M₂ + 1)
  let I : Set ℝ := Ioo (T / 2 - δ) (T / 2)
  have hI_sub_half : I ⊆ Ioo 0 (T / 2) := fun _ ht ↦ ⟨by linarith [ht.1], ht.2⟩
  have hI_sub : I ⊆ Ioo 0 T := fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hvol_pos : 0 < volume I := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
  have hae_I : ∀ᵐ t ∂volume.restrict I,
      riemannLiouvilleIntegral (1 / p) 0 g₀ t = φ₀ t - φ₀ 0 :=
    ae_restrict_of_ae_restrict_of_subset hI_sub hae_rl
  have hne : (ae (volume.restrict I)).NeBot :=
    ae_neBot.mpr (by simpa [Measure.restrict_eq_zero] using hvol_pos.ne')
  obtain ⟨t, ht_eq, ht_I⟩ := (hae_I.and (ae_restrict_mem measurableSet_Ioo)).exists
  have ht_Icc : t ∈ Icc 0 T := Ioo_subset_Icc_self (hI_sub ht_I)
  have hφ₀_rl : RiemannLiouvilleIntegrable (1 / p) 0 φ₀ t :=
    (hφ₀_cont.mono (Icc_subset_Icc_right ht_Icc.2)).riemannLiouvilleIntegrable h1p0
  have hsplit : riemannLiouvilleIntegral (1 / p) 0 g₀ t =
      riemannLiouvilleIntegral (1 / p) 0 φ₀ t + riemannLiouvilleIntegral (1 / p) 0 σ t := by
    rw [hrl_congr t ht_Icc]
    exact riemannLiouvilleIntegral_add hφ₀_rl (hσ_rl t (hI_sub_half ht_I))
  have h1 : φ₀ t - φ₀ 0 ≤ M₁ :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM₁ t ht_Icc)
  have h2 : -riemannLiouvilleIntegral (1 / p) 0 φ₀ t ≤ M₂ :=
    (neg_le_abs _).trans (by simpa [Real.norm_eq_abs] using hM₂ t ht_Icc)
  have h3 : M₁ + M₂ + 1 < riemannLiouvilleIntegral (1 / p) 0 σ t := hB t ht_I
  linarith

/-- Nonexistence of fractional Cauchy solutions at the critical exponent `α j₀ = 1 / p` under
Carathéodory regularity and `SatisfiesGrowthLp (ENNReal.ofReal p) T` alone. -/
theorem exists_caratheodory_growth_no_fractionalCauchySolution_of_eq_inv {n : ℕ} {T p : ℝ}
    {α : Fin n → ℝ} (hT : 0 < T) (hp : 1 < p) {j₀ : Fin n} (hj₀ : α j₀ = 1 / p) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n),
      IsCaratheodory T f ∧
      SatisfiesGrowthLp (ENNReal.ofReal p) T f ∧
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        ¬ ∃ φ : ℝ → EuclideanSpace ℝ (Fin n),
          IsFractionalCauchySolution T α (ENNReal.ofReal p) f ξ φ := by
  obtain ⟨f, hlp, _, hno⟩ :=
    exists_isLpCaratheodory_no_fractionalCauchySolution_of_eq_inv hT hp hj₀
  exact ⟨f, ((isLpCaratheodory_iff _ _ _).mp hlp).1,
    ((isLpCaratheodory_iff _ _ _).mp hlp).2.1, hno⟩

end CriticalExponentNonexistence

end Papers.arxiv_2505_24516
