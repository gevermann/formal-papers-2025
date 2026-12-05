module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elías Moreno, J. J. Serrano-Pérez, F.
   Torres-Ruiz, "Consistency of Bayes factors for linear models", arXiv:2505.11705 (v1),
   https://arxiv.org/abs/2505.11705, DOI: https://doi.org/10.1007/s13398-024-01685-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2505_11705.ProportionalLaplaceCore

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv


/-!
# Proportional-Regime Deterministic Asymptotics: `IP`, `Bayarri`, and `ZS`

Deterministic asymptotic limits (zero or $+\infty$) for `bayesFactorIP`, `bayesFactorBayarri`, and
`bayesFactorZS` across their exact inconsistency and consistency regions in the proportional regime
$n_k / p_k \to r > 1$, $p_k \to \infty$, proved under standard Lean axioms for `arXiv:2505.11705v1`
(Theorem 2 `\label{asymptoticb1}` parts i, iii, v; Section 6 `\label{conc}`; Appendix A.3
`\label{secA3}`).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti
open scoped Topology

namespace Papers.arxiv_2505_11705


/-! ### Section 3: Shared Kernel Ratio Limit and `bayesFactorIP` Proportional Limits -/

section IPLimits

private lemma integrableOn_bayesFactorIP_gPriorKernel {n p : ℕ} {b : ℝ} (hn : 1 ≤ n)
    (hb : 0 < b) :
    IntegrableOn
      (fun φ : ℝ ↦ gPriorKernel n p b ((n : ℝ) / ((p : ℝ) + 2) / Real.sin φ ^ 2))
      (Set.Ioc 0 (Real.pi / 2)) := by
  have horig := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp
    (intervalIntegrable_bayesFactorIP (p := p) hn hb)).const_mul
    (((p : ℝ) + 2) ^ ((p : ℝ) / 2))
  exact IntegrableOn.congr_fun horig (fun φ hφ ↦ bayesFactorIP_integrand_eq_gPriorKernel hb.le
    (Real.sin_pos_of_pos_of_lt_pi hφ.1 (lt_of_le_of_lt hφ.2 (by linarith [Real.pi_pos]))))
    measurableSet_Ioc

private lemma boundaryIP_lt_one {r : ℝ} (hr : 1 < r) : boundaryIP r < 1 := by
  let m : ℝ := (1 + r) / 2
  have hm1 : 1 < m := by dsimp [m]; linarith only [hr]
  have hlt_m : boundaryIP r < boundaryIP m :=
    strictAntiOn_boundaryIP hm1 hr (by dsimp [m]; linarith only [hr])
  have hle_lim : boundaryIP m ≤ 1 / Real.log 2 - 1 :=
    ge_of_tendsto tendsto_boundaryIP_nhdsGT_one (Filter.eventually_of_mem (Ioo_mem_nhdsGT hm1)
      fun s hs ↦ (strictAntiOn_boundaryIP hs.1 hm1 hs.2).le)
  linarith only [hlt_m, hle_lim, one_div_log_two_sub_one_mem_Ioo.2]

/-- Proportional limit `bayesFactorIP (n_k) (p_k) (b_k) → 0` when `0 ≤ δ < boundaryIP r` and
`b_k → (r - 1) / (r * (1 + δ))`. -/
theorem tendsto_bayesFactorIP_proportional_zero {nSeq pSeq : ℕ → ℕ} {bSeq : ℕ → ℝ}
    {r δ : ℝ} (hp_top : Tendsto pSeq atTop atTop) (hr : 1 < r) (hδ0 : 0 ≤ δ)
    (hδ : δ < boundaryIP r) (hnp : Tendsto (fun k ↦ (nSeq k : ℝ) / (pSeq k : ℝ)) atTop (𝓝 r))
    (hb : Tendsto bSeq atTop (𝓝 ((r - 1) / (r * (1 + δ))))) :
    Tendsto (fun k ↦ bayesFactorIP (nSeq k) (pSeq k) (bSeq k)) atTop (𝓝 0) := by
  let b₀ : ℝ := (r - 1) / (r * (1 + δ))
  let bStar : ℝ := (r - 1) / (r * (1 + boundaryIP r))
  have hr0 : 0 < r := by linarith only [hr]
  have hb₀ : 0 < b₀ := div_pos (by linarith) (mul_pos hr0 (by linarith))
  have hStar_pos : 0 < boundaryIP r := boundaryIP_pos hr
  have hb_lt : bStar < b₀ := div_lt_div_of_pos_left (by linarith)
    (mul_pos hr0 (by linarith)) (by nlinarith)
  have hδ1 : δ < 1 := hδ.trans (boundaryIP_lt_one hr)
  have hcrit_lim : (r - 1) - r * b₀ - b₀ * r < 0 := by
    have hrew : (r - 1) - 2 * r * b₀ = (r - 1) * ((δ - 1) / (1 + δ)) := by
      dsimp [b₀]; field_simp [hr0.ne', (by linarith : 1 + δ ≠ 0)]; ring
    have hneg : (r - 1) - 2 * r * b₀ < 0 := by
      rw [hrew]; exact mul_neg_of_pos_of_neg (by linarith)
        (div_neg_of_neg_of_pos (by linarith) (by linarith))
    linarith only [hneg]
  let u₀ : ℕ → ℝ := fun k ↦ (nSeq k : ℝ) / ((pSeq k : ℝ) + 2)
  have hu₀_lim : Tendsto u₀ atTop (𝓝 r) := by
    simpa [u₀] using tendsto_div_add_const (a := 1) (c₁ := 0) (c₂ := 2) hp_top hnp
  have hcrit_ev := eventually_gPriorKernel_antitone_crit hp_top hnp hb hu₀_lim hcrit_lim
  have hle_ker : ∀ᶠ k in atTop,
      bayesFactorIP (nSeq k) (pSeq k) (bSeq k) ≤
        gPriorKernel (nSeq k) (pSeq k) (bSeq k) (u₀ k) := by
    filter_upwards [hp_top.eventually (eventually_ge_atTop 1), hnp.eventually (Ioi_mem_nhds hr),
      hb.eventually (Ioi_mem_nhds hb₀), hcrit_ev] with k hpk hnk hbk hcrit
    have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1 : 1 ≤ nSeq k :=
      le_trans hpk ((Nat.cast_le (α := ℝ)).mp (by linarith only [(lt_div_iff₀ hp_pos).mp hnk]))
    have hu₀_nn : 0 ≤ u₀ k := by dsimp [u₀]; positivity
    have hanti := gPriorKernel_antitoneOn_of_le (n := nSeq k) (p := pSeq k) hbk hu₀_nn hcrit
    have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
    rw [bayesFactorIP_eq_integral_gPriorKernel (nSeq k) (pSeq k) hbk.le,
      intervalIntegral.integral_of_le hpi]
    have hbd_int := setIntegral_Ioc_le_const hpi
      (integrableOn_bayesFactorIP_gPriorKernel (p := pSeq k) hn1 hbk) fun φ hφ ↦ by
      have hsin_pos : 0 < Real.sin φ :=
        Real.sin_pos_of_pos_of_lt_pi hφ.1 (lt_of_le_of_lt hφ.2 (by linarith [Real.pi_pos]))
      have hle_u : u₀ k ≤ u₀ k / Real.sin φ ^ 2 :=
        le_div_self hu₀_nn (sq_pos_of_pos hsin_pos) (Real.sin_sq_le_one φ)
      exact hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hle_u) hle_u
    rw [sub_zero] at hbd_int
    calc (Real.pi / 2)⁻¹ * ∫ φ in Ioc 0 (Real.pi / 2),
            gPriorKernel (nSeq k) (pSeq k) (bSeq k) (u₀ k / Real.sin φ ^ 2)
        ≤ (Real.pi / 2)⁻¹ * (Real.pi / 2 * gPriorKernel (nSeq k) (pSeq k) (bSeq k) (u₀ k)) :=
          mul_le_mul_of_nonneg_left hbd_int (by positivity)
      _ = gPriorKernel (nSeq k) (pSeq k) (bSeq k) (u₀ k) := by field_simp [Real.pi_ne_zero]
  have hmem : (r, boundaryIP r) ∈ paperInconsistencySetIP :=
    (mem_paperInconsistencySetIP_iff_le_boundaryIP _).mpr ⟨hr, hStar_pos.le, le_rfl⟩
  rw [mem_paperInconsistencySetIP_iff] at hmem
  have h1Star : 0 < 1 + r * bStar := by positivity
  have h1b₀ : 0 < 1 + r * b₀ := by positivity
  have hStar_le : (r - 1) * Real.log (1 + r) - r * Real.log (1 + r * bStar) ≤ 0 := by
    have hlog := Real.log_le_log (by positivity) hmem.2.2
    rw [Real.log_one, Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne'
      (Real.rpow_pos_of_pos (by positivity) _).ne', Real.log_rpow (by positivity),
      Real.log_rpow (by positivity),
      show 1 + (r - 1) / (1 + boundaryIP r) = 1 + r * bStar by
        dsimp [bStar]; field_simp [hr0.ne', (by linarith : 1 + boundaryIP r ≠ 0)]] at hlog
    linarith
  have hL_neg : ((r - 1) * Real.log (1 + r) - r * Real.log (1 + r * b₀)) / 2 < 0 := by
    have hlog_lt : Real.log (1 + r * bStar) < Real.log (1 + r * b₀) :=
      Real.log_lt_log h1Star (by nlinarith)
    nlinarith
  have hlog_ker : Tendsto (fun k ↦ (pSeq k : ℝ)⁻¹ *
      Real.log (gPriorKernel (nSeq k) (pSeq k) (bSeq k) (u₀ k))) atTop
      (𝓝 (((r - 1) * Real.log (1 + r) - r * Real.log (1 + r * b₀)) / 2)) :=
    (tendsto_inv_mul_log_kernel_ratio_one (x := fun k ↦ 1 + u₀ k)
      (y := fun k ↦ 1 + u₀ k * bSeq k) hp_top hr hnp
      (tendsto_const_nhds.add hu₀_lim) (by linarith)
      (tendsto_const_nhds.add (hu₀_lim.mul hb)) h1b₀).congr fun k ↦ by rw [gPriorKernel_def]
  have hker_pos : ∀ᶠ k in atTop, 0 < gPriorKernel (nSeq k) (pSeq k) (bSeq k) (u₀ k) :=
    (hb.eventually (Ioi_mem_nhds hb₀)).mono fun k hbk ↦
      gPriorKernel_pos hbk (by dsimp [u₀]; positivity)
  have hker_zero := tendsto_zero_of_inv_mul_log_tendsto hp_top hker_pos hlog_ker hL_neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hker_zero ?_ hle_ker
  filter_upwards [hp_top.eventually (eventually_ge_atTop 1), hnp.eventually (Ioi_mem_nhds hr),
    hb.eventually (Ioi_mem_nhds hb₀)] with k hpk hnk hbk
  have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : 1 ≤ nSeq k :=
    le_trans hpk ((Nat.cast_le (α := ℝ)).mp (by linarith only [(lt_div_iff₀ hp_pos).mp hnk]))
  exact (bayesFactorIP_pos hn1 hbk).le

/-- Proportional divergence `bayesFactorIP (n_k) (p_k) (b_k) → ∞` when `boundaryIP r < δ` and
`b_k → (r - 1) / (r * (1 + δ))`. -/
theorem tendsto_bayesFactorIP_proportional_atTop {nSeq pSeq : ℕ → ℕ} {bSeq : ℕ → ℝ}
    {r δ : ℝ} (hp_top : Tendsto pSeq atTop atTop) (hr : 1 < r)
    (hδ : boundaryIP r < δ) (hnp : Tendsto (fun k ↦ (nSeq k : ℝ) / (pSeq k : ℝ)) atTop (𝓝 r))
    (hb : Tendsto bSeq atTop (𝓝 ((r - 1) / (r * (1 + δ))))) :
    Tendsto (fun k ↦ bayesFactorIP (nSeq k) (pSeq k) (bSeq k)) atTop atTop := by
  let b₀ : ℝ := (r - 1) / (r * (1 + δ))
  have hr0 : 0 < r := by linarith only [hr]
  have hδ0 : 0 ≤ δ := (boundaryIP_pos hr).le.trans hδ.le
  have hb₀ : 0 < b₀ := div_pos (by linarith) (mul_pos hr0 (by linarith))
  have hnot : (r, δ) ∉ paperInconsistencySetIP := fun h ↦ by
    rw [mem_paperInconsistencySetIP_iff_le_boundaryIP] at h; linarith [h.2.2]
  rw [mem_paperInconsistencySetIP_iff] at hnot
  push Not at hnot
  have hgt1 : 1 < (1 + r) ^ (r - 1) * (1 + (r - 1) / (1 + δ)) ^ (-r) := hnot hr hδ0
  have hlog : 0 < (r - 1) * Real.log (1 + r) - r * Real.log (1 + r * b₀) := by
    have h1 := Real.log_lt_log zero_lt_one hgt1
    rw [Real.log_one, Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne'
      (Real.rpow_pos_of_pos (by positivity) _).ne', Real.log_rpow (by positivity),
      Real.log_rpow (by positivity),
      show 1 + (r - 1) / (1 + δ) = 1 + r * b₀ by
        dsimp [b₀]; field_simp [hr0.ne', (by linarith : 1 + δ ≠ 0)]] at h1
    linarith
  let Φ : ℝ → ℝ := fun η ↦
    ((r - 1) * Real.log (1 + r) - r * Real.log (1 + r * b₀ / Real.cos η ^ 2)) / 2
  have hΦ_cont : ContinuousAt Φ 0 := by
    have hden : Real.cos 0 ^ 2 ≠ 0 := by simp
    have harg : 1 + r * b₀ / Real.cos 0 ^ 2 ≠ 0 := by
      rw [Real.cos_zero, one_pow, div_one]; positivity
    have hcos : ContinuousAt (fun x : ℝ ↦ 1 + r * b₀ / Real.cos x ^ 2) 0 :=
      continuousAt_const.add
        ((continuousAt_const (y := r * b₀)).div (Real.continuous_cos.continuousAt.pow 2) hden)
    exact (continuousAt_const.sub (continuousAt_const.mul (hcos.log harg))).div_const 2
  have hΦ0 : 0 < Φ 0 := by simp only [Φ, Real.cos_zero, one_pow, div_one]; linarith
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.mem_nhds_iff.mp (hΦ_cont.tendsto (Ioi_mem_nhds hΦ0))
  set η : ℝ := min (Real.pi / 4) (δ₀ / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (half_pos hδ₀_pos)
  have hη_pi4 : η ≤ Real.pi / 4 := min_le_left _ _
  have hΦη : 0 < Φ η := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ₀_pos)
  have hcos_pos : 0 < Real.cos η := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  let u₀ : ℕ → ℝ := fun k ↦ (nSeq k : ℝ) / ((pSeq k : ℝ) + 2)
  have hu₀_lim : Tendsto u₀ atTop (𝓝 r) := by
    simpa [u₀] using tendsto_div_add_const (a := 1) (c₁ := 0) (c₂ := 2) hp_top hnp
  let L : ℕ → ℝ := fun k ↦ (Real.pi / 2)⁻¹ * η *
    ((1 + u₀ k) ^ (((nSeq k : ℝ) - (pSeq k : ℝ) - 1) / 2) /
      (1 + u₀ k / Real.cos η ^ 2 * bSeq k) ^ (((nSeq k : ℝ) - 1) / 2))
  have hL_pos : ∀ᶠ k in atTop, 0 < L k := by
    filter_upwards [hb.eventually (Ioi_mem_nhds hb₀)] with k hbk
    dsimp [L, u₀]; positivity
  have hinvp : Tendsto (fun k ↦ (pSeq k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hp_top)
  have hA_log : Tendsto (fun k ↦ (pSeq k : ℝ)⁻¹ * Real.log ((Real.pi / 2)⁻¹ * η))
      atTop (𝓝 0) := by
    simpa only [zero_mul] using hinvp.mul_const (Real.log ((Real.pi / 2)⁻¹ * η))
  have hlog_L := tendsto_inv_mul_log_kernel_ratio (A := fun _ ↦ (Real.pi / 2)⁻¹ * η)
    (x := fun k ↦ 1 + u₀ k) (y := fun k ↦ 1 + u₀ k / Real.cos η ^ 2 * bSeq k)
    hp_top hr hnp (Eventually.of_forall fun _ ↦ by positivity) hA_log
    (tendsto_const_nhds.add hu₀_lim) (by linarith)
    (tendsto_const_nhds.add ((hu₀_lim.div_const _).mul hb)) (by positivity)
  rw [zero_add] at hlog_L
  have hΦη' : 0 < ((r - 1) * Real.log (1 + r) -
      r * Real.log (1 + r / Real.cos η ^ 2 * ((r - 1) / (r * (1 + δ))))) / 2 := by
    simpa only [Φ, b₀, mul_div_right_comm] using hΦη
  have hL_top := tendsto_atTop_of_inv_mul_log_tendsto hp_top hL_pos hlog_L hΦη'
  have hle_bf : ∀ᶠ k in atTop, L k ≤ bayesFactorIP (nSeq k) (pSeq k) (bSeq k) := by
    filter_upwards [hp_top.eventually (eventually_ge_atTop 1),
      eventually_p_add_one_le_n hp_top hr hnp,
      hb.eventually (Ioi_mem_nhds hb₀)] with k hpk hnk_gt hbk
    have hn1 : 1 ≤ nSeq k := by
      have hp1 : (1 : ℝ) ≤ (pSeq k : ℝ) := Nat.one_le_cast.mpr hpk
      exact_mod_cast (by linarith only [hp1, hnk_gt] : (1 : ℝ) ≤ (nSeq k : ℝ))
    have hsub : Ioc (Real.pi / 2 - η) (Real.pi / 2) ⊆ Ioc 0 (Real.pi / 2) :=
      Ioc_subset_Ioc (by linarith only [hη_pi4, Real.pi_pos]) le_rfl
    have hint_full := integrableOn_bayesFactorIP_gPriorKernel (p := pSeq k) hn1 hbk
    set M_ker : ℝ := (1 + u₀ k) ^ (((nSeq k : ℝ) - (pSeq k : ℝ) - 1) / 2) /
      (1 + u₀ k / Real.cos η ^ 2 * bSeq k) ^ (((nSeq k : ℝ) - 1) / 2)
    have hsub_int := setIntegral_Ioc_ge_const
      (by linarith only [hη_pos] : Real.pi / 2 - η ≤ Real.pi / 2)
      (hint_full.mono_set hsub) fun φ hφ ↦ by
      have hsin_ge : Real.cos η ≤ Real.sin φ := by
        rw [← Real.sin_pi_div_two_sub]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith only [hη_pi4, Real.pi_pos]) hφ.2 hφ.1.le
      have hsin_sq_ge : Real.cos η ^ 2 ≤ Real.sin φ ^ 2 :=
        pow_le_pow_left₀ hcos_pos.le hsin_ge 2
      have hsin_sq_pos : 0 < Real.sin φ ^ 2 :=
        lt_of_lt_of_le (sq_pos_of_pos hcos_pos) hsin_sq_ge
      have hu₀_nn : 0 ≤ u₀ k := by dsimp [u₀]; positivity
      have hnum_le : (1 + u₀ k) ^ (((nSeq k : ℝ) - (pSeq k : ℝ) - 1) / 2) ≤
          (1 + u₀ k / Real.sin φ ^ 2) ^ (((nSeq k : ℝ) - (pSeq k : ℝ) - 1) / 2) :=
        Real.rpow_le_rpow (by positivity)
          (by linarith [le_div_self hu₀_nn hsin_sq_pos (Real.sin_sq_le_one φ)])
          (by linarith only [hnk_gt])
      have hden_le : (1 + u₀ k / Real.sin φ ^ 2 * bSeq k) ^ (((nSeq k : ℝ) - 1) / 2) ≤
          (1 + u₀ k / Real.cos η ^ 2 * bSeq k) ^ (((nSeq k : ℝ) - 1) / 2) := by
        refine Real.rpow_le_rpow (by positivity) ?_
          (by linarith [Nat.one_le_cast (α := ℝ).mpr hn1])
        have hdiv : u₀ k / Real.sin φ ^ 2 ≤ u₀ k / Real.cos η ^ 2 :=
          div_le_div_of_nonneg_left hu₀_nn (sq_pos_of_pos hcos_pos) hsin_sq_ge
        nlinarith [hbk]
      rw [gPriorKernel_def]
      exact div_le_div₀ (by positivity) hnum_le (by positivity) hden_le
    have hfull_ge : ∫ φ in Ioc (Real.pi / 2 - η) (Real.pi / 2),
          gPriorKernel (nSeq k) (pSeq k) (bSeq k) (u₀ k / Real.sin φ ^ 2) ≤
        ∫ φ in Ioc 0 (Real.pi / 2),
          gPriorKernel (nSeq k) (pSeq k) (bSeq k) (u₀ k / Real.sin φ ^ 2) := by
      refine setIntegral_mono_set hint_full ?_ hsub.eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ _
      exact (gPriorKernel_pos hbk (div_nonneg (by dsimp [u₀]; positivity) (sq_nonneg _))).le
    rw [bayesFactorIP_eq_integral_gPriorKernel (nSeq k) (pSeq k) hbk.le,
      intervalIntegral.integral_of_le (by positivity)]
    have heq_L : L k = (Real.pi / 2)⁻¹ * ((Real.pi / 2 - (Real.pi / 2 - η)) * M_ker) := by
      dsimp [L, M_ker]; ring
    rw [heq_L]
    exact mul_le_mul_of_nonneg_left (hsub_int.trans hfull_ge) (by positivity)
  exact tendsto_atTop_mono' atTop hle_bf hL_top

end IPLimits

/-! ### Section 4: `bayesFactorBayarri` Proportional Limits -/

section BayarriLimits

private lemma bayarri_boundary_identity {r : ℝ} (hr : 1 < r) :
    (r - 1) * Real.log r -
      r * Real.log (1 + (r - 1) * ((r - 1) / (r * (1 + trueBoundaryBayarri r)))) = 0 := by
  have hr0 : 0 < r := by linarith only [hr]
  have hden : 0 < r ^ ((r - 1) / r) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow hr (div_pos (by linarith) hr0))
  have h1B : 1 + trueBoundaryBayarri r = (r - 1) ^ 2 / (r * (r ^ ((r - 1) / r) - 1)) := by
    rw [trueBoundaryBayarri_def]; ring
  have harg : 1 + (r - 1) * ((r - 1) / (r * (1 + trueBoundaryBayarri r))) = r ^ ((r - 1) / r) := by
    rw [h1B]; field_simp [hr0.ne', (by linarith : r - 1 ≠ 0), hden.ne']; ring
  rw [harg, Real.log_rpow hr0]
  field_simp [hr0.ne']; ring

/-- Proportional limit `bayesFactorBayarri (n_k) (p_k) (b_k) → 0` when
`0 ≤ δ < trueBoundaryBayarri r` and `b_k → (r - 1) / (r * (1 + δ))`. -/
theorem tendsto_bayesFactorBayarri_proportional_zero {nSeq pSeq : ℕ → ℕ} {bSeq : ℕ → ℝ}
    {r δ : ℝ} (hp_top : Tendsto pSeq atTop atTop) (hr : 1 < r) (hδ0 : 0 ≤ δ)
    (hδ : δ < trueBoundaryBayarri r)
    (hnp : Tendsto (fun k ↦ (nSeq k : ℝ) / (pSeq k : ℝ)) atTop (𝓝 r))
    (hb : Tendsto bSeq atTop (𝓝 ((r - 1) / (r * (1 + δ))))) :
    Tendsto (fun k ↦ bayesFactorBayarri (nSeq k) (pSeq k) (bSeq k)) atTop (𝓝 0) := by
  let b₀ : ℝ := (r - 1) / (r * (1 + δ))
  let bStar : ℝ := (r - 1) / (r * (1 + trueBoundaryBayarri r))
  have hr0 : 0 < r := by linarith only [hr]
  have hb₀ : 0 < b₀ := div_pos (by linarith) (mul_pos hr0 (by linarith))
  have hStar_pos : 0 < trueBoundaryBayarri r := trueBoundaryBayarri_pos hr
  have hb_lt : bStar < b₀ := div_lt_div_of_pos_left (by linarith)
    (mul_pos hr0 (by linarith)) (by nlinarith)
  have hδ_lt_div : δ < (r - 1) / r := hδ.trans (trueBoundaryBayarri_lt_sub_one_div hr)
  have hcrit_lim : (r - 1) - (2 * r - 1) * b₀ < 0 := by
    have hrδ : r * δ < r - 1 := (lt_div_iff₀' hr0).mp hδ_lt_div
    have hrew : (r - 1) - (2 * r - 1) * b₀ = (r - 1) * ((r * δ - (r - 1)) / (r * (1 + δ))) := by
      dsimp [b₀]; field_simp [hr0.ne', (by linarith : 1 + δ ≠ 0)]; ring
    rw [hrew]
    exact mul_neg_of_pos_of_neg (by linarith) (div_neg_of_neg_of_pos (by linarith) (by positivity))
  let a₀ : ℕ → ℝ := fun k ↦ (1 + (nSeq k : ℝ)) / (1 + (pSeq k : ℝ))
  have ha₀_lim : Tendsto a₀ atTop (𝓝 r) := by
    simpa [a₀, add_comm (1 : ℝ)] using
      tendsto_div_add_const (a := 1) (c₁ := 1) (c₂ := 1) hp_top hnp
  let uSeq : ℕ → ℝ := fun k ↦ a₀ k - 1
  have hu_lim : Tendsto uSeq atTop (𝓝 (r - 1)) := ha₀_lim.sub tendsto_const_nhds
  have hcrit_ev := eventually_gPriorKernel_antitone_crit hp_top hnp hb hu_lim (by linarith)
  have hle_ker : ∀ᶠ k in atTop,
      bayesFactorBayarri (nSeq k) (pSeq k) (bSeq k) ≤
        gPriorKernel (nSeq k) (pSeq k) (bSeq k) (a₀ k - 1) := by
    filter_upwards [hp_top.eventually (eventually_ge_atTop 1), hnp.eventually (Ioi_mem_nhds hr),
      hb.eventually (Ioi_mem_nhds hb₀), hcrit_ev] with k hpk hnk hbk hcrit
    have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp_le : pSeq k ≤ nSeq k :=
      (Nat.cast_le (α := ℝ)).mp (by linarith only [(lt_div_iff₀ hp_pos).mp hnk])
    have hn1 : 1 ≤ nSeq k := le_trans hpk hp_le
    have ha₀_ge : 1 ≤ a₀ k := (one_le_div (by positivity)).mpr
      (by exact_mod_cast Nat.add_le_add_left hp_le 1)
    have ha₀_sub_nn : 0 ≤ a₀ k - 1 := sub_nonneg.mpr ha₀_ge
    have hanti := gPriorKernel_antitoneOn_of_le (n := nSeq k) (p := pSeq k) hbk ha₀_sub_nn hcrit
    have hint_one : (1 / 2 : ℝ) * a₀ k ^ (1 / 2 : ℝ) *
        ∫ g in Set.Ioi (a₀ k - 1), (1 + g) ^ (-3 / 2 : ℝ) = 1 := by
      rw [integral_Ioi_one_add_rpow (by linarith : -1 < a₀ k - 1) (by norm_num),
        show 1 + (a₀ k - 1) = a₀ k by ring, show (-3 / 2 + 1 : ℝ) = -1 / 2 by norm_num,
        show (1 / 2 : ℝ) * a₀ k ^ (1 / 2 : ℝ) * (-a₀ k ^ (-1 / 2 : ℝ) / (-1 / 2)) =
          a₀ k ^ (1 / 2 : ℝ) * a₀ k ^ (-1 / 2 : ℝ) by ring,
        ← Real.rpow_add (by linarith), show (1 / 2 : ℝ) + (-1 / 2) = 0 by norm_num, Real.rpow_zero]
    set M : ℝ := gPriorKernel (nSeq k) (pSeq k) (bSeq k) (a₀ k - 1)
    have hmono : ∫ g in Set.Ioi (a₀ k - 1),
          gPriorKernel (nSeq k) (pSeq k) (bSeq k) g * (1 + g) ^ (-3 / 2 : ℝ) ≤
        M * ∫ g in Set.Ioi (a₀ k - 1), (1 + g) ^ (-3 / 2 : ℝ) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (integrableOn_bayesFactorBayarri hn1 hp_le hbk)
        ((integrableOn_one_add_rpow_neg_three_halves (by linarith)).const_mul M)
        measurableSet_Ioi fun g hg ↦ ?_
      have hg_ge : a₀ k - 1 ≤ g := (mem_Ioi.mp hg).le
      exact mul_le_mul_of_nonneg_right (hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hg_ge) hg_ge)
        (Real.rpow_nonneg (by linarith) _)
    rw [bayesFactorBayarri_def]
    change (1 / 2 : ℝ) * a₀ k ^ (1 / 2 : ℝ) * ∫ g in Set.Ioi (a₀ k - 1), _ ≤ M
    calc (1 / 2 : ℝ) * a₀ k ^ (1 / 2 : ℝ) * ∫ g in Set.Ioi (a₀ k - 1), _
        ≤ M * ((1 / 2 : ℝ) * a₀ k ^ (1 / 2 : ℝ) *
            ∫ g in Set.Ioi (a₀ k - 1), (1 + g) ^ (-3 / 2 : ℝ)) := by
          have h := mul_le_mul_of_nonneg_left hmono
            (by positivity : 0 ≤ (1 / 2 : ℝ) * a₀ k ^ (1 / 2 : ℝ))
          linarith only [h]
      _ = M := by rw [hint_one, mul_one]
  have hL_neg : ((r - 1) * Real.log r - r * Real.log (1 + (r - 1) * b₀)) / 2 < 0 := by
    have h1 : 1 + (r - 1) * bStar < 1 + (r - 1) * b₀ := by nlinarith
    have hlog := Real.log_lt_log (by positivity : 0 < 1 + (r - 1) * bStar) h1
    dsimp [bStar] at hlog
    linarith only [mul_lt_mul_of_pos_left hlog hr0, bayarri_boundary_identity hr]
  have hlog_ker : Tendsto (fun k ↦ (pSeq k : ℝ)⁻¹ *
      Real.log (gPriorKernel (nSeq k) (pSeq k) (bSeq k) (a₀ k - 1))) atTop
      (𝓝 (((r - 1) * Real.log r - r * Real.log (1 + (r - 1) * b₀)) / 2)) :=
    (tendsto_inv_mul_log_kernel_ratio_one (x := a₀)
      (y := fun k ↦ 1 + (a₀ k - 1) * bSeq k) hp_top hr hnp
      ha₀_lim hr0 (tendsto_const_nhds.add ((ha₀_lim.sub tendsto_const_nhds).mul hb))
      (by positivity)).congr fun k ↦ by
        rw [gPriorKernel_def, show 1 + (a₀ k - 1) = a₀ k by ring]
  have hker_pos : ∀ᶠ k in atTop, 0 < gPriorKernel (nSeq k) (pSeq k) (bSeq k) (a₀ k - 1) := by
    filter_upwards [hp_top.eventually (eventually_ge_atTop 1), hnp.eventually (Ioi_mem_nhds hr),
      hb.eventually (Ioi_mem_nhds hb₀)] with k hpk hnk hbk
    have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp_le : pSeq k ≤ nSeq k :=
      (Nat.cast_le (α := ℝ)).mp (by linarith only [(lt_div_iff₀ hp_pos).mp hnk])
    have ha₀_ge : 1 ≤ a₀ k := (one_le_div (by positivity)).mpr
      (by exact_mod_cast Nat.add_le_add_left hp_le 1)
    exact gPriorKernel_pos hbk (sub_nonneg.mpr ha₀_ge)
  have hker_zero := tendsto_zero_of_inv_mul_log_tendsto hp_top hker_pos hlog_ker hL_neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hker_zero ?_ hle_ker
  filter_upwards [hp_top.eventually (eventually_ge_atTop 1), hnp.eventually (Ioi_mem_nhds hr),
    hb.eventually (Ioi_mem_nhds hb₀)] with k hpk hnk hbk
  have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_le : pSeq k ≤ nSeq k :=
    (Nat.cast_le (α := ℝ)).mp (by linarith only [(lt_div_iff₀ hp_pos).mp hnk])
  exact (bayesFactorBayarri_pos (le_trans hpk hp_le) hp_le hbk).le

/-- Proportional divergence `bayesFactorBayarri (n_k) (p_k) (b_k) → ∞` when
`trueBoundaryBayarri r < δ` and `b_k → (r - 1) / (r * (1 + δ))`. -/
theorem tendsto_bayesFactorBayarri_proportional_atTop {nSeq pSeq : ℕ → ℕ} {bSeq : ℕ → ℝ}
    {r δ : ℝ} (hp_top : Tendsto pSeq atTop atTop) (hr : 1 < r)
    (hδ : trueBoundaryBayarri r < δ)
    (hnp : Tendsto (fun k ↦ (nSeq k : ℝ) / (pSeq k : ℝ)) atTop (𝓝 r))
    (hb : Tendsto bSeq atTop (𝓝 ((r - 1) / (r * (1 + δ))))) :
    Tendsto (fun k ↦ bayesFactorBayarri (nSeq k) (pSeq k) (bSeq k)) atTop atTop := by
  let b₀ : ℝ := (r - 1) / (r * (1 + δ))
  let bStar : ℝ := (r - 1) / (r * (1 + trueBoundaryBayarri r))
  have hr0 : 0 < r := by linarith only [hr]
  have hStar_pos : 0 < trueBoundaryBayarri r := trueBoundaryBayarri_pos hr
  have hδ0 : 0 < δ := hStar_pos.trans hδ
  have hb₀ : 0 < b₀ := div_pos (by linarith) (mul_pos hr0 (by linarith))
  have hb_lt : b₀ < bStar := div_lt_div_of_pos_left (by linarith)
    (mul_pos hr0 (by linarith)) (by nlinarith)
  have hL_pos : 0 < ((r - 1) * Real.log r - r * Real.log (1 + (r - 1) * b₀)) / 2 := by
    have h1 : 1 + (r - 1) * b₀ < 1 + (r - 1) * bStar := by nlinarith
    have hlog := Real.log_lt_log (by positivity : 0 < 1 + (r - 1) * b₀) h1
    dsimp [bStar] at hlog
    linarith only [mul_lt_mul_of_pos_left hlog hr0, bayarri_boundary_identity hr]
  let Φ : ℝ → ℝ := fun η ↦
    ((r - 1) * Real.log r - r * Real.log (1 + (r - 1 + 2 * η) * b₀)) / 2
  have hΦ_cont : ContinuousAt Φ 0 := by
    have harg : 1 + (r - 1 + 2 * (0 : ℝ)) * b₀ ≠ 0 := by
      rw [mul_zero, add_zero]; positivity
    have hlin : ContinuousAt (fun x : ℝ ↦ 1 + (r - 1 + 2 * x) * b₀) 0 :=
      continuousAt_const.add
        ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).mul continuousAt_const)
    exact (continuousAt_const.sub (continuousAt_const.mul (hlin.log harg))).div_const 2
  have hΦ0 : 0 < Φ 0 := by simp only [Φ, mul_zero, add_zero]; exact hL_pos
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.mem_nhds_iff.mp (hΦ_cont.tendsto (Ioi_mem_nhds hΦ0))
  set η : ℝ := min 1 (δ₀ / 2)
  have hη_pos : 0 < η := lt_min one_pos (half_pos hδ₀_pos)
  have hΦη : 0 < Φ η := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ₀_pos)
  let a₀ : ℕ → ℝ := fun k ↦ (1 + (nSeq k : ℝ)) / (1 + (pSeq k : ℝ))
  have ha₀_lim : Tendsto a₀ atTop (𝓝 r) := by
    simpa [a₀, add_comm (1 : ℝ)] using
      tendsto_div_add_const (a := 1) (c₁ := 1) (c₂ := 1) hp_top hnp
  let A : ℕ → ℝ := fun k ↦
    (1 / 2 : ℝ) * a₀ k ^ (1 / 2 : ℝ) * η * (r + 2 * η) ^ (-3 / 2 : ℝ)
  have hA_lim : Tendsto A atTop
      (𝓝 ((1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) * η * (r + 2 * η) ^ (-3 / 2 : ℝ))) :=
    ((((tendsto_const_nhds.mul (ha₀_lim.rpow_const (Or.inl hr0.ne'))).mul_const η)).mul_const _)
  have hA_pos_lim : 0 < (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) * η * (r + 2 * η) ^ (-3 / 2 : ℝ) := by
    positivity
  have hA_pos : ∀ᶠ k in atTop, 0 < A k :=
    (ha₀_lim.eventually (Ioi_mem_nhds hr0)).mono fun k hk ↦ by dsimp [A]; positivity
  have hinvp : Tendsto (fun k ↦ (pSeq k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hp_top)
  have hA_log : Tendsto (fun k ↦ (pSeq k : ℝ)⁻¹ * Real.log (A k)) atTop (𝓝 0) := by
    have hlogA := (Real.continuousAt_log hA_pos_lim.ne').tendsto.comp hA_lim
    simpa only [zero_mul, Function.comp_apply] using hinvp.mul hlogA
  let L : ℕ → ℝ := fun k ↦ A k * (r ^ (((nSeq k : ℝ) - (pSeq k : ℝ) - 1) / 2) /
    (1 + (r - 1 + 2 * η) * bSeq k) ^ (((nSeq k : ℝ) - 1) / 2))
  have hL_pos : ∀ᶠ k in atTop, 0 < L k := by
    filter_upwards [hA_pos, hb.eventually (Ioi_mem_nhds hb₀)] with k hAk hbk
    dsimp [L]; positivity
  have hlog_L := tendsto_inv_mul_log_kernel_ratio (A := A) (x := fun _ ↦ r)
    (y := fun k ↦ 1 + (r - 1 + 2 * η) * bSeq k) hp_top hr hnp hA_pos hA_log
    tendsto_const_nhds hr0 (tendsto_const_nhds.add (tendsto_const_nhds.mul hb)) (by positivity)
  rw [zero_add] at hlog_L
  have hL_top := tendsto_atTop_of_inv_mul_log_tendsto hp_top hL_pos hlog_L hΦη
  have hle_bf : ∀ᶠ k in atTop, L k ≤ bayesFactorBayarri (nSeq k) (pSeq k) (bSeq k) := by
    filter_upwards [hp_top.eventually (eventually_ge_atTop 1),
      eventually_p_add_one_le_n hp_top hr hnp,
      ha₀_lim.eventually (Ioo_mem_nhds (by linarith : 1 / 2 < r) (by linarith : r < r + η)),
      hb.eventually (Ioi_mem_nhds hb₀)] with k hpk hnk_gt ha₀k hbk
    have hp_le : pSeq k ≤ nSeq k := (Nat.cast_le (α := ℝ)).mp (by linarith only [hnk_gt])
    have hn1 : 1 ≤ nSeq k := le_trans hpk hp_le
    have hsub : Ioc (r - 1 + η) (r - 1 + 2 * η) ⊆ Ioi (a₀ k - 1) := fun g hg ↦ by
      rw [mem_Ioi]; linarith only [ha₀k.2, hg.1]
    have hint_full := integrableOn_bayesFactorBayarri hn1 hp_le hbk
    set M_ker : ℝ := (r ^ (((nSeq k : ℝ) - (pSeq k : ℝ) - 1) / 2) /
      (1 + (r - 1 + 2 * η) * bSeq k) ^ (((nSeq k : ℝ) - 1) / 2)) * (r + 2 * η) ^ (-3 / 2 : ℝ)
    have hsub_int := setIntegral_Ioc_ge_const (by linarith only [hη_pos] :
        r - 1 + η ≤ r - 1 + 2 * η)
      (hint_full.mono_set hsub) fun g hg ↦ by
      have hg_pos : 0 < 1 + g := by linarith only [hr, hη_pos, hg.1]
      have hnum_le : r ^ (((nSeq k : ℝ) - (pSeq k : ℝ) - 1) / 2) ≤
          (1 + g) ^ (((nSeq k : ℝ) - (pSeq k : ℝ) - 1) / 2) :=
        Real.rpow_le_rpow hr0.le (by linarith only [hg.1, hη_pos]) (by linarith only [hnk_gt])
      have hden_le : (1 + g * bSeq k) ^ (((nSeq k : ℝ) - 1) / 2) ≤
          (1 + (r - 1 + 2 * η) * bSeq k) ^ (((nSeq k : ℝ) - 1) / 2) :=
        Real.rpow_le_rpow (by nlinarith [hg.1, hr, hη_pos])
          (by nlinarith [hg.2, hbk]) (by linarith [Nat.one_le_cast (α := ℝ).mpr hn1])
      have hker_le : r ^ (((nSeq k : ℝ) - (pSeq k : ℝ) - 1) / 2) /
            (1 + (r - 1 + 2 * η) * bSeq k) ^ (((nSeq k : ℝ) - 1) / 2) ≤
          gPriorKernel (nSeq k) (pSeq k) (bSeq k) g := by
        rw [gPriorKernel_def]
        exact div_le_div₀ (by positivity) hnum_le
          (Real.rpow_pos_of_pos (by nlinarith [hg.1, hr, hη_pos, hbk]) _) hden_le
      have hwt_le : (r + 2 * η) ^ (-3 / 2 : ℝ) ≤ (1 + g) ^ (-3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hg_pos (by linarith only [hg.2]) (by norm_num)
      exact mul_le_mul hker_le hwt_le (by positivity)
        (gPriorKernel_pos hbk (by linarith only [hr, hη_pos, hg.1])).le
    have hfull_ge : ∫ g in Ioc (r - 1 + η) (r - 1 + 2 * η),
          gPriorKernel (nSeq k) (pSeq k) (bSeq k) g * (1 + g) ^ (-3 / 2 : ℝ) ≤
        ∫ g in Ioi (a₀ k - 1),
          gPriorKernel (nSeq k) (pSeq k) (bSeq k) g * (1 + g) ^ (-3 / 2 : ℝ) := by
      refine setIntegral_mono_set hint_full ?_ hsub.eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with g hg
      have ha₀1 : 1 ≤ a₀ k := (one_le_div (by positivity)).mpr
        (by exact_mod_cast Nat.add_le_add_left hp_le 1)
      have hg0 : 0 ≤ g := by linarith only [ha₀1, mem_Ioi.mp hg]
      exact mul_nonneg (gPriorKernel_pos hbk hg0).le (by positivity)
    rw [bayesFactorBayarri_def]
    change (1 / 2 : ℝ) * a₀ k ^ (1 / 2 : ℝ) * ∫ g in Ioi (a₀ k - 1), _ ≥ L k
    calc L k = (1 / 2 : ℝ) * a₀ k ^ (1 / 2 : ℝ) * ((r - 1 + 2 * η - (r - 1 + η)) * M_ker) := by
          dsimp [L, A, M_ker]; ring
      _ ≤ (1 / 2 : ℝ) * a₀ k ^ (1 / 2 : ℝ) * ∫ g in Ioi (a₀ k - 1), _ :=
          mul_le_mul_of_nonneg_left (hsub_int.trans hfull_ge)
            (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith only [ha₀k.1]) _))
  exact tendsto_atTop_mono' atTop hle_bf hL_top

end BayarriLimits

/-! ### Section 5: `bayesFactorZS` Proportional Limits -/

section ZSLimits

private lemma zs_unit_integral {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) / 2) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) *
      ∫ g in Set.Ioi (0 : ℝ), g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * g)) = 1 := by
  have heq : EqOn (gPriorZS n) (fun g : ℝ ↦ ((n : ℝ) / 2) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) *
      (g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * g)))) (Set.Ioi 0) := fun g hg ↦ by
    rw [gPriorZS_def, ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ioi.mp hg) h]; ring
  rw [← integral_const_mul, ← setIntegral_congr_fun measurableSet_Ioi heq]
  exact integral_gPriorZS hn

private lemma zs_half_integral {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) / 2) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) *
      ∫ g in Set.Ioi (0 : ℝ), g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (4 * g)) = Real.sqrt 2 := by
  have hcomp := integral_comp_mul_left_Ioi
    (fun g : ℝ ↦ g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (4 * g))) 0 (by norm_num : (0 : ℝ) < 1 / 2)
  rw [mul_zero, smul_eq_mul] at hcomp
  have heq : ∫ x in Set.Ioi (0 : ℝ),
        ((1 / 2 : ℝ) * x) ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (4 * ((1 / 2 : ℝ) * x))) =
      (1 / 2 : ℝ) ^ (-3 / 2 : ℝ) *
        ∫ x in Set.Ioi (0 : ℝ), x ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * x)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [Real.mul_rpow (by positivity) (mem_Ioi.mp hx).le, mul_assoc,
        show 4 * ((1 / 2 : ℝ) * x) = 2 * x by ring]
  have hinv : ∫ g in Set.Ioi (0 : ℝ), g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (4 * g)) =
      (1 / 2 : ℝ) ^ (-1 / 2 : ℝ) *
        ∫ x in Set.Ioi (0 : ℝ), x ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * x)) := by
    rw [show ∫ g in Set.Ioi (0 : ℝ), g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (4 * g)) =
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (-3 / 2 : ℝ) *
        ∫ x in Set.Ioi (0 : ℝ), x ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * x))) by
      rw [← heq, hcomp]; ring, ← mul_assoc]
    congr 1; conv_lhs => lhs; rw [← Real.rpow_one (1 / 2 : ℝ)]
    rw [← Real.rpow_add (by norm_num)]; norm_num
  rw [hinv, mul_left_comm, zs_unit_integral hn, mul_one,
    show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
    one_div, Real.inv_rpow (by norm_num), inv_inv, Real.sqrt_eq_rpow]
  norm_num

private lemma integrableOn_zsWeight {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (fun g : ℝ ↦ g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * g))) (Set.Ioi 0) :=
  (integrableOn_bayesFactorZS (n := n) (p := 0) hn zero_lt_one).congr_fun (fun g hg ↦ by
    dsimp only; rw [gPriorKernel_def, Nat.cast_zero, sub_zero, mul_one,
      div_self (Real.rpow_pos_of_pos (by linarith [mem_Ioi.mp hg]) _).ne', one_mul])
    measurableSet_Ioi

private lemma integrableOn_zsWeight_half {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (fun g : ℝ ↦ g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (4 * g))) (Set.Ioi 0) := by
  have hscaled : IntegrableOn (fun x : ℝ ↦ ((1 / 2 : ℝ) * x) ^ (-3 / 2 : ℝ) *
      Real.exp (-(n : ℝ) / (4 * ((1 / 2 : ℝ) * x)))) (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_zsWeight hn).const_mul ((1 / 2 : ℝ) ^ (-3 / 2 : ℝ)))
      (fun x hx ↦ by rw [Real.mul_rpow (by positivity) (mem_Ioi.mp hx).le, mul_assoc,
        show 4 * ((1 / 2 : ℝ) * x) = 2 * x by ring]) measurableSet_Ioi
  simpa [mul_zero] using (integrableOn_Ioi_comp_mul_left_iff
    (fun g : ℝ ↦ g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (4 * g))) 0
    (by norm_num : (0 : ℝ) < 1 / 2)).mp hscaled

private lemma tendsto_inv_pSeq {pSeq : ℕ → ℕ} (hp_top : Tendsto pSeq atTop atTop) :
    Tendsto (fun k ↦ (pSeq k : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hp_top)

private lemma eventually_dims_proportional {nSeq pSeq : ℕ → ℕ} {r : ℝ}
    (hp_top : Tendsto pSeq atTop atTop) (hr : 1 < r)
    (hnp : Tendsto (fun k ↦ (nSeq k : ℝ) / (pSeq k : ℝ)) atTop (𝓝 r)) :
    ∀ᶠ k in atTop,
      1 ≤ pSeq k ∧ pSeq k ≤ nSeq k ∧ 1 ≤ nSeq k ∧ (pSeq k : ℝ) + 1 ≤ (nSeq k : ℝ) := by
  filter_upwards [hp_top.eventually (eventually_ge_atTop 1),
    eventually_p_add_one_le_n hp_top hr hnp] with k hpk hp1n
  have hp_le : pSeq k ≤ nSeq k := (Nat.cast_le (α := ℝ)).mp (by linarith only [hp1n])
  exact ⟨hpk, hp_le, le_trans hpk hp_le, hp1n⟩

private lemma gPriorKernel_log {n p : ℕ} {b g : ℝ} (hb : 0 < b) (hg : 0 ≤ g) :
    Real.log (gPriorKernel n p b g) =
      (((n : ℝ) - (p : ℝ) - 1) / 2) * Real.log (1 + g) -
        (((n : ℝ) - 1) / 2) * Real.log (1 + g * b) := by
  have hg1 : 0 < 1 + g := by linarith
  have hgb1 : 0 < 1 + g * b := by nlinarith
  rw [gPriorKernel_def, Real.log_div (Real.rpow_pos_of_pos hg1 _).ne'
    (Real.rpow_pos_of_pos hgb1 _).ne', Real.log_rpow hg1, Real.log_rpow hgb1]

private lemma tendsto_inv_mul_log_n {nSeq pSeq : ℕ → ℕ} {r : ℝ}
    (hp_top : Tendsto pSeq atTop atTop) (hr : 1 < r)
    (hnp : Tendsto (fun k ↦ (nSeq k : ℝ) / (pSeq k : ℝ)) atTop (𝓝 r)) :
    Tendsto (fun k ↦ (pSeq k : ℝ)⁻¹ * Real.log (nSeq k : ℝ)) atTop (𝓝 0) := by
  have hnp_log : Tendsto (fun k ↦ (pSeq k : ℝ)⁻¹ * Real.log ((nSeq k : ℝ) / (pSeq k : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      (tendsto_inv_pSeq hp_top).mul ((Real.continuousAt_log (by linarith : r ≠ 0)).tendsto.comp hnp)
  have hsum : Tendsto (fun k ↦ (pSeq k : ℝ)⁻¹ * Real.log ((nSeq k : ℝ) / (pSeq k : ℝ)) +
      (pSeq k : ℝ)⁻¹ * Real.log (pSeq k : ℝ)) atTop (𝓝 0) := by
    simpa only [add_zero] using hnp_log.add (tendsto_inv_mul_log_natCast hp_top)
  refine hsum.congr' ((eventually_dims_proportional hp_top hr hnp).mono fun k hk ↦ ?_)
  have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := Nat.cast_pos.mpr hk.1
  have hn_pos : (0 : ℝ) < (nSeq k : ℝ) := Nat.cast_pos.mpr hk.2.2.1
  rw [Real.log_div hn_pos.ne' hp_pos.ne']; ring

/-- Proportional limit `bayesFactorZS (n_k) (p_k) (b_k) → 0` when `0 ≤ δ < trueBoundaryZS r` and
`b_k → (r - 1) / (r * (1 + δ))`. -/
theorem tendsto_bayesFactorZS_proportional_zero {nSeq pSeq : ℕ → ℕ} {bSeq : ℕ → ℝ}
    {r δ : ℝ} (hp_top : Tendsto pSeq atTop atTop) (hr : 1 < r) (hδ0 : 0 ≤ δ)
    (hδ : δ < trueBoundaryZS r)
    (hnp : Tendsto (fun k ↦ (nSeq k : ℝ) / (pSeq k : ℝ)) atTop (𝓝 r))
    (hb : Tendsto bSeq atTop (𝓝 ((r - 1) / (r * (1 + δ))))) :
    Tendsto (fun k ↦ bayesFactorZS (nSeq k) (pSeq k) (bSeq k)) atTop (𝓝 0) := by
  let b₀ : ℝ := (r - 1) / (r * (1 + δ))
  have hr0 : 0 < r := by linarith only [hr]
  have hb₀ : 0 < b₀ := div_pos (by linarith) (mul_pos hr0 (by linarith))
  obtain ⟨c, hc0, hc⟩ := exists_neg_bound_laplaceExpZS_of_lt_trueBoundaryZS hr hδ0 hδ
  set G : ℝ := max 1 (max (2 * r / (-c)) (4 * r / b₀))
  have hG1 : 1 ≤ G := le_max_left 1 _
  have hG18 : 0 < G - 1 / 8 := by linarith only [hG1]
  have hG_c : 2 * r / (-c) ≤ G := (le_max_left _ _).trans (le_max_right 1 _)
  have hG_b : 4 * r / b₀ ≤ G := (le_max_right _ _).trans (le_max_right 1 _)
  have hdims := eventually_dims_proportional hp_top hr hnp
  have hn_top : Tendsto nSeq atTop atTop :=
    tendsto_atTop_mono' atTop (hdims.mono fun _ h ↦ h.2.1) hp_top
  have hinvp := tendsto_inv_pSeq hp_top
  let leftBd : ℕ → ℝ := fun k ↦ Real.sqrt 2 * Real.exp (-(nSeq k : ℝ))
  let C_mid : ℝ := (G - 1 / 8) * (1 / 8 : ℝ) ^ (-3 / 2 : ℝ) / (Real.sqrt 2 * Real.Gamma (1 / 2))
  have hGamma_pos : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hC_mid : 0 < C_mid := by dsimp [C_mid]; positivity
  let midBd : ℕ → ℝ := fun k ↦ ((nSeq k : ℝ) / 2) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) *
    (G - 1 / 8) * (1 / 8 : ℝ) ^ (-3 / 2 : ℝ) * Real.exp ((pSeq k : ℝ) * (c / 4))
  let rightBd : ℕ → ℝ := fun k ↦ gPriorKernel (nSeq k) (pSeq k) (bSeq k) G
  have hleft_zero : Tendsto leftBd atTop (𝓝 0) := by
    simpa [leftBd] using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atBot_iff.mpr (tendsto_natCast_atTop_atTop.comp hn_top))).const_mul (Real.sqrt 2)
  have hmid_zero : Tendsto midBd atTop (𝓝 0) := by
    have hmid_pos : ∀ᶠ k in atTop, 0 < midBd k :=
      (hn_top.eventually (eventually_ge_atTop 1)).mono fun k hnk ↦ by
        have : (0 : ℝ) < (nSeq k : ℝ) := Nat.cast_pos.mpr (by omega)
        dsimp [midBd]; positivity
    have hlog_mid : Tendsto (fun k ↦ (pSeq k : ℝ)⁻¹ * Real.log (midBd k)) atTop (𝓝 (c / 4)) := by
      have h1 : Tendsto (fun k ↦ (pSeq k : ℝ)⁻¹ * Real.log C_mid +
          (1 / 2 : ℝ) * ((pSeq k : ℝ)⁻¹ * Real.log (nSeq k : ℝ)) + c / 4) atTop (𝓝 (c / 4)) := by
        simpa only [zero_mul, mul_zero, zero_add] using ((hinvp.mul_const (Real.log C_mid)).add
          ((tendsto_inv_mul_log_n hp_top hr hnp).const_mul (1 / 2 : ℝ))).add
          (tendsto_const_nhds (x := c / 4))
      refine h1.congr' (hdims.mono fun k hk ↦ ?_)
      have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := Nat.cast_pos.mpr hk.1
      have hn_pos : (0 : ℝ) < (nSeq k : ℝ) := Nat.cast_pos.mpr hk.2.2.1
      have hmid_eq : midBd k = C_mid * (nSeq k : ℝ) ^ (1 / 2 : ℝ) * Real.exp ((pSeq k : ℝ) *
          (c / 4)) := by
        dsimp [midBd, C_mid]; rw [Real.div_rpow hn_pos.le (by norm_num), Real.sqrt_eq_rpow]
        field_simp [hGamma_pos.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)
          (1 / 2 : ℝ)).ne']
      dsimp only
      rw [hmid_eq, Real.log_mul (mul_pos hC_mid (Real.rpow_pos_of_pos hn_pos _)).ne'
        (Real.exp_pos _).ne', Real.log_mul hC_mid.ne' (Real.rpow_pos_of_pos hn_pos _).ne',
        Real.log_rpow hn_pos, Real.log_exp]
      field_simp [hp_pos.ne']
    exact tendsto_zero_of_inv_mul_log_tendsto hp_top hmid_pos hlog_mid (by linarith only [hc0])
  have hright_zero : Tendsto rightBd atTop (𝓝 0) := by
    have hL_neg : ((r - 1) * Real.log (1 + G) - r * Real.log (1 + G * b₀)) / 2 < 0 := by
      have hlap := hc G (by linarith only [hG1]); rw [laplaceExpZS_def] at hlap
      have hrG : r / G ≤ -c / 2 := by
        rw [div_le_iff₀ (by linarith only [hG1])]
        linarith only [(div_le_iff₀ (by linarith only [hc0] : 0 < -c)).mp hG_c]
      dsimp [b₀]; linarith only [hlap, hrG, hc0]
    have hlog_R : Tendsto (fun k ↦ (pSeq k : ℝ)⁻¹ * Real.log (rightBd k)) atTop
        (𝓝 (((r - 1) * Real.log (1 + G) - r * Real.log (1 + G * b₀)) / 2)) :=
      (tendsto_inv_mul_log_kernel_ratio_one (x := fun _ ↦ 1 + G)
        (y := fun k ↦ 1 + G * bSeq k) hp_top hr hnp tendsto_const_nhds (by linarith only [hG1])
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hb)) (by positivity)).congr
        fun k ↦ by dsimp only [rightBd]; rw [gPriorKernel_def]
    exact tendsto_zero_of_inv_mul_log_tendsto hp_top ((hb.eventually (Ioi_mem_nhds hb₀)).mono
      fun k hbk ↦ gPriorKernel_pos hbk (by linarith only [hG1])) hlog_R hL_neg
  have hsum_zero : Tendsto (fun k ↦ leftBd k + midBd k + rightBd k) atTop (𝓝 0) := by
    simpa only [add_zero] using (hleft_zero.add hmid_zero).add hright_zero
  have hev_le : ∀ᶠ k in atTop,
      bayesFactorZS (nSeq k) (pSeq k) (bSeq k) ≤ leftBd k + midBd k + rightBd k := by
    have hnm1_p : Tendsto (fun k ↦ ((nSeq k : ℝ) - 1) / (pSeq k : ℝ)) atTop (𝓝 r) :=
      (by simpa only [sub_zero] using hnp.sub hinvp :
        Tendsto (fun k ↦ (nSeq k : ℝ) / (pSeq k : ℝ) - (pSeq k : ℝ)⁻¹) atTop (𝓝 r)).congr'
        (hdims.mono fun k hk ↦ by
          have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := Nat.cast_pos.mpr hk.1
          field_simp [hp_pos.ne'])
    have herr1 : Tendsto (fun k ↦
        |((nSeq k : ℝ) - (pSeq k : ℝ) - 1) / (pSeq k : ℝ) - (r - 1)| * Real.log (1 + G))
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun k ↦ ((nSeq k : ℝ) - (pSeq k : ℝ) - 1) / (pSeq k : ℝ) - (r - 1))
          atTop (𝓝 0) := by
        have hsub0 : Tendsto (fun k ↦ (((nSeq k : ℝ) - 1) / (pSeq k : ℝ) - 1) - (r - 1))
            atTop (𝓝 0) := by
          simpa only [sub_self] using
            (hnm1_p.sub (tendsto_const_nhds (x := (1 : ℝ)))).sub (tendsto_const_nhds (x := r - 1))
        refine hsub0.congr' (hdims.mono fun k hk ↦ ?_)
        have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := Nat.cast_pos.mpr hk.1
        field_simp [hp_pos.ne']; ring
      simpa only [abs_zero, zero_mul] using hsub.abs.mul_const (Real.log (1 + G))
    have herr2 : Tendsto (fun k ↦
        |r - ((nSeq k : ℝ) - 1) / (pSeq k : ℝ)| * Real.log (1 + G * (b₀ + 1))) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero, zero_mul] using
        ((tendsto_const_nhds (x := r)).sub hnm1_p).abs.mul_const (Real.log (1 + G * (b₀ + 1)))
    have herr3 : Tendsto (fun k ↦ r * G * |b₀ - bSeq k|) atTop (𝓝 0) := by
      simpa only [b₀, sub_self, abs_zero, mul_zero] using
        ((tendsto_const_nhds (x := b₀)).sub hb).abs.const_mul (r * G)
    have herr4 : Tendsto (fun k ↦ 8 * |r - (nSeq k : ℝ) / (pSeq k : ℝ)|) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero, mul_zero] using
        ((tendsto_const_nhds (x := r)).sub hnp).abs.const_mul 8
    have hcrit_G : (r - 1) - r * b₀ - b₀ * G < 0 := by
      linarith only [(div_le_iff₀ hb₀).mp hG_b, hr0, mul_pos hr0 hb₀]
    filter_upwards [hdims,
      hb.eventually (Ioo_mem_nhds (by linarith only [hb₀] : b₀ / 2 < b₀)
        (by linarith only [hb₀] : b₀ < b₀ + 1)),
      eventually_gPriorKernel_antitone_crit hp_top hnp hb tendsto_const_nhds hcrit_G,
      herr1.eventually (Iic_mem_nhds (by linarith only [hc0] : 0 < (-c) / 16)),
      herr2.eventually (Iic_mem_nhds (by linarith only [hc0] : 0 < (-c) / 16)),
      herr3.eventually (Iic_mem_nhds (by linarith only [hc0] : 0 < (-c) / 16)),
      herr4.eventually (Iic_mem_nhds (by linarith only [hc0] : 0 < (-c) / 16))] with
      k ⟨hp1, _, hn1, hp1_le_n⟩ hbk hcrit he1 he2 he3 he4
    have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := Nat.cast_pos.mpr hp1
    have hbk_pos : 0 < bSeq k := (by linarith only [hb₀] : 0 < b₀ / 2).trans hbk.1
    have hint_full := integrableOn_bayesFactorZS (p := pSeq k) hn1 hbk_pos
    have hsub1 : Ioc (0 : ℝ) (1 / 8) ⊆ Ioi 0 := Ioc_subset_Ioi_self
    have hsub2 : Ioc (1 / 8 : ℝ) G ⊆ Ioi 0 := fun _ hg ↦ lt_trans (by norm_num) hg.1
    have hsplit : ∫ g in Ioi (0 : ℝ), gPriorKernel (nSeq k) (pSeq k) (bSeq k) g *
          g ^ (-3 / 2 : ℝ) * Real.exp (-(nSeq k : ℝ) / (2 * g)) =
        (∫ g in Ioc 0 (1 / 8), gPriorKernel (nSeq k) (pSeq k) (bSeq k) g * g ^ (-3 / 2 : ℝ) *
          Real.exp (-(nSeq k : ℝ) / (2 * g))) +
        (∫ g in Ioc (1 / 8) G, gPriorKernel (nSeq k) (pSeq k) (bSeq k) g * g ^ (-3 / 2 : ℝ) *
          Real.exp (-(nSeq k : ℝ) / (2 * g))) +
        (∫ g in Ioi G, gPriorKernel (nSeq k) (pSeq k) (bSeq k) g * g ^ (-3 / 2 : ℝ) *
          Real.exp (-(nSeq k : ℝ) / (2 * g))) := by
      rw [← Ioc_union_Ioi_eq_Ioi (by linarith only [hG1] : (0 : ℝ) ≤ G),
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint_full.mono_set Ioc_subset_Ioi_self)
          (hint_full.mono_set (Ioi_subset_Ioi (by positivity))),
        ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 8) (by linarith only [hG1]),
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hint_full.mono_set hsub1) (hint_full.mono_set hsub2)]
    set cZS : ℝ := ((nSeq k : ℝ) / 2) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2)
    have hcZS : 0 ≤ cZS := by dsimp [cZS]; positivity
    have hleft_le : cZS * ∫ g in Ioc (0 : ℝ) (1 / 8), gPriorKernel (nSeq k) (pSeq k) (bSeq k) g *
          g ^ (-3 / 2 : ℝ) * Real.exp (-(nSeq k : ℝ) / (2 * g)) ≤ leftBd k := by
      have hdom := integrableOn_zsWeight_half hn1
      have hmono : ∫ g in Ioc (0 : ℝ) (1 / 8), gPriorKernel (nSeq k) (pSeq k) (bSeq k) g *
            g ^ (-3 / 2 : ℝ) * Real.exp (-(nSeq k : ℝ) / (2 * g)) ≤
          Real.exp (-(nSeq k : ℝ)) *
            ∫ g in Ioc (0 : ℝ) (1 / 8), g ^ (-3 / 2 : ℝ) * Real.exp (-(nSeq k : ℝ) / (4 * g)) := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (hint_full.mono_set hsub1)
          ((hdom.mono_set hsub1).const_mul _) measurableSet_Ioc fun g hg ↦ ?_
        have hg0 : 0 < g := hg.1
        have hk_pos := gPriorKernel_pos (n := nSeq k) (p := pSeq k) hbk_pos hg0.le
        have hker_le : gPriorKernel (nSeq k) (p := pSeq k) (bSeq k) g *
            Real.exp (-(nSeq k : ℝ) / (4 * g)) ≤ Real.exp (-(nSeq k : ℝ)) := by
          rw [← Real.log_le_iff_le_exp (mul_pos hk_pos (Real.exp_pos _)),
            Real.log_mul hk_pos.ne' (Real.exp_pos _).ne', gPriorKernel_log hbk_pos hg0.le,
            Real.log_exp]
          have h1 : (((nSeq k : ℝ) - (pSeq k : ℝ) - 1) / 2) * Real.log (1 + g) ≤
              (nSeq k : ℝ) / 16 := by
            have hle_n : (((nSeq k : ℝ) - (pSeq k : ℝ) - 1) / 2) ≤ (nSeq k : ℝ) / 2 := by
              linarith only [Nat.cast_nonneg (α := ℝ) (pSeq k)]
            have hlog_g : Real.log (1 + g) ≤ 1 / 8 :=
              (Real.log_le_sub_one_of_pos (by linarith only [hg0])).trans (by linarith only [hg.2])
            calc (((nSeq k : ℝ) - (pSeq k : ℝ) - 1) / 2) * Real.log (1 + g)
                ≤ ((nSeq k : ℝ) / 2) * (1 / 8) := mul_le_mul hle_n hlog_g
                    (Real.log_nonneg (by linarith only [hg0])) (by positivity)
              _ = (nSeq k : ℝ) / 16 := by ring
          have h2 : 0 ≤ (((nSeq k : ℝ) - 1) / 2) * Real.log (1 + g * bSeq k) :=
            mul_nonneg (by linarith only [Nat.one_le_cast (α := ℝ).mpr hn1])
              (Real.log_nonneg (by linarith only [mul_pos hg0 hbk_pos]))
          have h3 : -(nSeq k : ℝ) / (4 * g) ≤ -(2 * (nSeq k : ℝ)) := by
            have hle : 2 * (nSeq k : ℝ) ≤ (nSeq k : ℝ) / (4 * g) := by
              rw [le_div_iff₀ (by positivity)]
              nlinarith only [Nat.cast_nonneg (α := ℝ) (nSeq k), hg.2]
            rw [neg_div]; linarith only [hle]
          linarith only [h1, h2, h3, show (0 : ℝ) ≤ (nSeq k : ℝ) by positivity]
        have hexp_eq : Real.exp (-(nSeq k : ℝ) / (2 * g)) =
            Real.exp (-(nSeq k : ℝ) / (4 * g)) * Real.exp (-(nSeq k : ℝ) / (4 * g)) := by
          rw [← Real.exp_add]; congr 1; field_simp [hg0.ne']; ring
        calc gPriorKernel (nSeq k) (pSeq k) (bSeq k) g * g ^ (-3 / 2 : ℝ) *
              Real.exp (-(nSeq k : ℝ) / (2 * g))
            = (gPriorKernel (nSeq k) (pSeq k) (bSeq k) g * Real.exp (-(nSeq k : ℝ) / (4 * g))) *
                (g ^ (-3 / 2 : ℝ) * Real.exp (-(nSeq k : ℝ) / (4 * g))) := by
              rw [hexp_eq]; ring
          _ ≤ Real.exp (-(nSeq k : ℝ)) *
                (g ^ (-3 / 2 : ℝ) * Real.exp (-(nSeq k : ℝ) / (4 * g))) :=
              mul_le_mul_of_nonneg_right hker_le (by positivity)
      have hsub_tot := setIntegral_mono_set hdom
        ((ae_restrict_mem measurableSet_Ioi).mono fun g hg ↦ by
          have hg0 : 0 < g := mem_Ioi.mp hg; positivity)
        hsub1.eventuallySubset
      calc cZS * ∫ g in Ioc (0 : ℝ) (1 / 8), gPriorKernel (nSeq k) (pSeq k) (bSeq k) g *
              g ^ (-3 / 2 : ℝ) * Real.exp (-(nSeq k : ℝ) / (2 * g))
          ≤ (cZS * ∫ g in Ioi (0 : ℝ), g ^ (-3 / 2 : ℝ) * Real.exp (-(nSeq k : ℝ) / (4 * g))) *
              Real.exp (-(nSeq k : ℝ)) := by
            have := mul_le_mul_of_nonneg_left
              (hmono.trans (mul_le_mul_of_nonneg_left hsub_tot (Real.exp_pos _).le)) hcZS
            linarith only [this]
        _ = leftBd k := by rw [zs_half_integral hn1]
    have hmid_le : cZS * ∫ g in Ioc (1 / 8 : ℝ) G, gPriorKernel (nSeq k) (pSeq k) (bSeq k) g *
          g ^ (-3 / 2 : ℝ) * Real.exp (-(nSeq k : ℝ) / (2 * g)) ≤ midBd k := by
      have hbd_int := setIntegral_Ioc_le_const (by linarith only [hG1] : (1 / 8 : ℝ) ≤ G)
        (hint_full.mono_set hsub2) fun g hg ↦ by
        have hg0 : 0 < g := lt_trans (by norm_num) hg.1
        have hker_pos := gPriorKernel_pos (n := nSeq k) (p := pSeq k) hbk_pos hg0.le
        have hwt_le : g ^ (-3 / 2 : ℝ) ≤ (1 / 8 : ℝ) ^ (-3 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hg.1.le (by norm_num)
        have hexp_le : gPriorKernel (nSeq k) (pSeq k) (bSeq k) g *
            Real.exp (-(nSeq k : ℝ) / (2 * g)) ≤ Real.exp ((pSeq k : ℝ) * (c / 4)) := by
          rw [← Real.log_le_iff_le_exp (mul_pos hker_pos (Real.exp_pos _)),
            Real.log_mul hker_pos.ne' (Real.exp_pos _).ne', gPriorKernel_log hbk_pos hg0.le,
            Real.log_exp]
          have hlog1 : Real.log (1 + g) ≤ Real.log (1 + G) :=
            Real.log_le_log (by linarith only [hg0]) (by linarith only [hg.2])
          have hlog2 : Real.log (1 + g * bSeq k) ≤ Real.log (1 + G * (b₀ + 1)) :=
            Real.log_le_log (by positivity) (by nlinarith only [hg.1, hg.2, hbk.2, hbk_pos])
          have hlog3 : |Real.log (1 + g * b₀) - Real.log (1 + g * bSeq k)| ≤ G * |b₀ - bSeq k| := by
            refine (abs_log_one_add_sub_le (by positivity) (by positivity)).trans ?_
            rw [show g * b₀ - g * bSeq k = g * (b₀ - bSeq k) by ring, abs_mul, abs_of_pos hg0]
            exact mul_le_mul_of_nonneg_right hg.2 (abs_nonneg _)
          have ht1 : |(((nSeq k : ℝ) - (pSeq k : ℝ) - 1) / (pSeq k : ℝ) - (r - 1)) / 2 *
              Real.log (1 + g)| ≤ (-c) / 16 := by
            have hlg_nn : 0 ≤ Real.log (1 + g) := Real.log_nonneg (by linarith only [hg0])
            rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hlg_nn]
            exact (mul_le_mul (div_le_self (abs_nonneg _) (by norm_num)) hlog1
              hlg_nn (abs_nonneg _)).trans he1
          have ht2 : |(r - ((nSeq k : ℝ) - 1) / (pSeq k : ℝ)) / 2 *
              Real.log (1 + g * bSeq k)| ≤ (-c) / 16 := by
            have hlgb_nn : 0 ≤ Real.log (1 + g * bSeq k) :=
              Real.log_nonneg (by nlinarith only [hg0, hbk_pos])
            rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hlgb_nn]
            exact (mul_le_mul (div_le_self (abs_nonneg _) (by norm_num)) hlog2
              hlgb_nn (abs_nonneg _)).trans he2
          have ht3 : |r / 2 * (Real.log (1 + g * b₀) - Real.log (1 + g * bSeq k))| ≤ (-c) / 16 := by
            rw [abs_mul, abs_of_pos (by positivity : 0 < r / 2)]
            exact (mul_le_mul (by linarith only [hr0]) hlog3 (abs_nonneg _) hr0.le).trans
              (by linarith only [he3, show r * (G * |b₀ - bSeq k|) = r * G * |b₀ - bSeq k| by ring])
          have ht4 : |(r - (nSeq k : ℝ) / (pSeq k : ℝ)) / (2 * g)| ≤ (-c) / 16 := by
            rw [abs_div, abs_of_pos (by positivity : 0 < 2 * g)]
            have h2g : (2 * g)⁻¹ ≤ 8 := by
              rw [← one_div, div_le_iff₀ (by positivity)]; linarith only [hg.1]
            rw [div_eq_mul_inv, mul_comm]
            exact (mul_le_mul_of_nonneg_right h2g (abs_nonneg _)).trans he4
          have hlap_g := hc g hg0; rw [laplaceExpZS_def] at hlap_g
          have hid : (((nSeq k : ℝ) - (pSeq k : ℝ) - 1) / (2 * (pSeq k : ℝ)) * Real.log (1 + g) -
              ((nSeq k : ℝ) - 1) / (2 * (pSeq k : ℝ)) * Real.log (1 + g * bSeq k) -
              (nSeq k : ℝ) / (pSeq k : ℝ) / (2 * g)) -
              ((r - 1) * Real.log (1 + g) - r * Real.log (1 + g * b₀) - r / g) / 2 =
              (((nSeq k : ℝ) - (pSeq k : ℝ) - 1) / (pSeq k : ℝ) - (r - 1)) / 2 * Real.log (1 + g) +
              (r - ((nSeq k : ℝ) - 1) / (pSeq k : ℝ)) / 2 * Real.log (1 + g * bSeq k) +
              r / 2 * (Real.log (1 + g * b₀) - Real.log (1 + g * bSeq k)) +
              (r - (nSeq k : ℝ) / (pSeq k : ℝ)) / (2 * g) := by
            field_simp [hp_pos.ne', hg0.ne']; ring
          have hscaled : (((nSeq k : ℝ) - (pSeq k : ℝ) - 1) / (2 * (pSeq k : ℝ)) *
              Real.log (1 + g) -
              ((nSeq k : ℝ) - 1) / (2 * (pSeq k : ℝ)) * Real.log (1 + g * bSeq k) -
              (nSeq k : ℝ) / (pSeq k : ℝ) / (2 * g)) ≤ c / 4 := by
            have hb₀_rw : (r - 1) / (r * (1 + δ)) = b₀ := rfl
            rw [hb₀_rw] at hlap_g
            linarith only [hid, hlap_g, (abs_le.mp ht1).2, (abs_le.mp ht2).2,
              (abs_le.mp ht3).2, (abs_le.mp ht4).2]
          have hmul_p := mul_le_mul_of_nonneg_left hscaled hp_pos.le
          have hid2 : (pSeq k : ℝ) * (((nSeq k : ℝ) - (pSeq k : ℝ) - 1) / (2 * (pSeq k : ℝ)) *
                Real.log (1 + g) - ((nSeq k : ℝ) - 1) / (2 * (pSeq k : ℝ)) *
                Real.log (1 + g * bSeq k) - (nSeq k : ℝ) / (pSeq k : ℝ) / (2 * g)) =
              ((nSeq k : ℝ) - (pSeq k : ℝ) - 1) / 2 * Real.log (1 + g) -
              ((nSeq k : ℝ) - 1) / 2 * Real.log (1 + g * bSeq k) + -(nSeq k : ℝ) / (2 * g) := by
            field_simp [hp_pos.ne', hg0.ne']; ring
          rwa [← hid2]
        calc gPriorKernel (nSeq k) (pSeq k) (bSeq k) g * g ^ (-3 / 2 : ℝ) *
              Real.exp (-(nSeq k : ℝ) / (2 * g))
            = (gPriorKernel (nSeq k) (pSeq k) (bSeq k) g * Real.exp (-(nSeq k : ℝ) / (2 * g))) *
                g ^ (-3 / 2 : ℝ) := by ring
          _ ≤ Real.exp ((pSeq k : ℝ) * (c / 4)) * (1 / 8 : ℝ) ^ (-3 / 2 : ℝ) :=
              mul_le_mul hexp_le hwt_le (by positivity) (Real.exp_pos _).le
      calc cZS * ∫ g in Ioc (1 / 8 : ℝ) G, gPriorKernel (nSeq k) (pSeq k) (bSeq k) g *
              g ^ (-3 / 2 : ℝ) * Real.exp (-(nSeq k : ℝ) / (2 * g))
          ≤ cZS * ((G - 1 / 8) * (Real.exp ((pSeq k : ℝ) * (c / 4)) *
              (1 / 8 : ℝ) ^ (-3 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hbd_int hcZS
        _ = midBd k := by dsimp [midBd, cZS]; ring
    have hright_le : cZS * ∫ g in Ioi G, gPriorKernel (nSeq k) (pSeq k) (bSeq k) g *
          g ^ (-3 / 2 : ℝ) * Real.exp (-(nSeq k : ℝ) / (2 * g)) ≤ rightBd k := by
      have hanti := gPriorKernel_antitoneOn_of_le hbk_pos (by linarith only [hG1]) hcrit
      have hdom := integrableOn_zsWeight hn1
      have hG0 : (0 : ℝ) ≤ G := by linarith only [hG1]
      have hmono : ∫ g in Ioi G, gPriorKernel (nSeq k) (pSeq k) (bSeq k) g * g ^ (-3 / 2 : ℝ) *
              Real.exp (-(nSeq k : ℝ) / (2 * g)) ≤
          rightBd k * ∫ g in Ioi G, g ^ (-3 / 2 : ℝ) * Real.exp (-(nSeq k : ℝ) / (2 * g)) := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (hint_full.mono_set (Ioi_subset_Ioi hG0))
          ((hdom.mono_set (Ioi_subset_Ioi hG0)).const_mul _) measurableSet_Ioi
          fun g hg ↦ by
            have hg0 : 0 < g := by linarith only [hG1, mem_Ioi.mp hg]
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right
              (hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr (mem_Ioi.mp hg).le) (mem_Ioi.mp hg).le)
              (by positivity)
      have hsub_tot : ∫ g in Ioi G, g ^ (-3 / 2 : ℝ) * Real.exp (-(nSeq k : ℝ) / (2 * g)) ≤
          ∫ g in Ioi (0 : ℝ), g ^ (-3 / 2 : ℝ) * Real.exp (-(nSeq k : ℝ) / (2 * g)) :=
        setIntegral_mono_set hdom
          ((ae_restrict_mem measurableSet_Ioi).mono fun g hg ↦ by
            have hg0 : 0 < g := mem_Ioi.mp hg; positivity)
          (Ioi_subset_Ioi hG0).eventuallySubset
      have hr_nn : 0 ≤ rightBd k := (gPriorKernel_pos hbk_pos hG0).le
      calc cZS * ∫ g in Ioi G, gPriorKernel (nSeq k) (pSeq k) (bSeq k) g * g ^ (-3 / 2 : ℝ) *
              Real.exp (-(nSeq k : ℝ) / (2 * g))
          ≤ rightBd k * (cZS * ∫ g in Ioi (0 : ℝ),
              g ^ (-3 / 2 : ℝ) * Real.exp (-(nSeq k : ℝ) / (2 * g))) := by
            have := mul_le_mul_of_nonneg_left
              (hmono.trans (mul_le_mul_of_nonneg_left hsub_tot hr_nn)) hcZS
            linarith only [this]
        _ = rightBd k := by rw [zs_unit_integral hn1, mul_one]
    rw [bayesFactorZS_def]; change cZS * ∫ g in Ioi (0 : ℝ), _ ≤ leftBd k + midBd k + rightBd k
    rw [hsplit, mul_add, mul_add]; linarith only [hleft_le, hmid_le, hright_le]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero ?_ hev_le
  exact (hdims.and (hb.eventually (Ioi_mem_nhds hb₀))).mono fun k ⟨hk, hbk⟩ ↦
    (bayesFactorZS_pos hk.2.2.1 hbk).le

/-- Proportional divergence `bayesFactorZS (n_k) (p_k) (b_k) → ∞` when
`trueBoundaryZS r < δ` and `b_k → (r - 1) / (r * (1 + δ))`. -/
theorem tendsto_bayesFactorZS_proportional_atTop {nSeq pSeq : ℕ → ℕ} {bSeq : ℕ → ℝ}
    {r δ : ℝ} (hp_top : Tendsto pSeq atTop atTop) (hr : 1 < r)
    (hδ : trueBoundaryZS r < δ)
    (hnp : Tendsto (fun k ↦ (nSeq k : ℝ) / (pSeq k : ℝ)) atTop (𝓝 r))
    (hb : Tendsto bSeq atTop (𝓝 ((r - 1) / (r * (1 + δ))))) :
    Tendsto (fun k ↦ bayesFactorZS (nSeq k) (pSeq k) (bSeq k)) atTop atTop := by
  let b₀ : ℝ := (r - 1) / (r * (1 + δ))
  have hr0 : 0 < r := by linarith only [hr]
  have hδ0 : 0 < δ := (trueBoundaryZS_pos hr).trans hδ
  have hb₀ : 0 < b₀ := div_pos (by linarith) (mul_pos hr0 (by linarith))
  obtain ⟨g₀, hg₀, hlap_pos⟩ := exists_pos_laplaceExpZS_of_trueBoundaryZS_lt hr hδ
  let Φ : ℝ → ℝ := fun η ↦ ((r - 1) * Real.log (1 + (g₀ - η)) -
    r * Real.log (1 + (g₀ + η) * b₀) - r / (g₀ - η)) / 2
  have hΦ_cont : ContinuousAt Φ 0 := by
    have h1 : ContinuousAt (fun x : ℝ ↦ 1 + (g₀ - x)) 0 :=
      continuousAt_const.add (continuousAt_const.sub continuousAt_id)
    have h2 : ContinuousAt (fun x : ℝ ↦ 1 + (g₀ + x) * b₀) 0 :=
      continuousAt_const.add ((continuousAt_const.add continuousAt_id).mul continuousAt_const)
    have h3 : ContinuousAt (fun x : ℝ ↦ g₀ - x) 0 := continuousAt_const.sub continuousAt_id
    have hc1 : (1 : ℝ) + (g₀ - 0) ≠ 0 := by linarith only [hg₀]
    have hc2 : 1 + (g₀ + (0 : ℝ)) * b₀ ≠ 0 := by positivity
    have hc3 : g₀ - (0 : ℝ) ≠ 0 := by linarith only [hg₀]
    exact (((continuousAt_const.mul (h1.log hc1)).sub
      (continuousAt_const.mul (h2.log hc2))).sub (continuousAt_const.div h3 hc3)).div_const 2
  have hΦ0 : 0 < Φ 0 := by
    simpa only [Φ, sub_zero, add_zero, b₀, ← laplaceExpZS_def] using half_pos hlap_pos
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.mem_nhds_iff.mp (hΦ_cont.tendsto (Ioi_mem_nhds hΦ0))
  set η : ℝ := min (g₀ / 2) (δ₀ / 2)
  have hη_pos : 0 < η := lt_min (half_pos hg₀) (half_pos hδ₀_pos)
  have hg₀_sub : 0 < g₀ - η := by linarith only [hg₀, min_le_left (g₀ / 2) (δ₀ / 2)]
  have hg₀_add : 0 < g₀ + η := by linarith only [hg₀, hη_pos]
  have hΦη : 0 < Φ η := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ₀_pos)
  let C_A : ℝ := (1 / 2 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) * (2 * η) * (g₀ + η) ^ (-3 / 2 : ℝ)
  have hGamma_pos : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hC_A : 0 < C_A := by dsimp [C_A]; positivity
  let A : ℕ → ℝ := fun k ↦ C_A * (nSeq k : ℝ) ^ (1 / 2 : ℝ) *
    Real.exp (-(nSeq k : ℝ) / (2 * (g₀ - η)))
  have hdims := eventually_dims_proportional hp_top hr hnp
  have hA_pos : ∀ᶠ k in atTop, 0 < A k := hdims.mono fun k hk ↦ by
    have hn_pos : (0 : ℝ) < (nSeq k : ℝ) := Nat.cast_pos.mpr hk.2.2.1
    dsimp [A]; positivity
  have hA_log : Tendsto (fun k ↦ (pSeq k : ℝ)⁻¹ * Real.log (A k)) atTop
      (𝓝 (-(r / (2 * (g₀ - η))))) := by
    have hlim : Tendsto (fun k ↦ (pSeq k : ℝ)⁻¹ * Real.log C_A +
        (1 / 2 : ℝ) * ((pSeq k : ℝ)⁻¹ * Real.log (nSeq k : ℝ)) -
        ((nSeq k : ℝ) / (pSeq k : ℝ)) / (2 * (g₀ - η))) atTop (𝓝 (-(r / (2 * (g₀ - η))))) := by
      simpa only [zero_mul, mul_zero, add_zero, zero_sub] using
        (((tendsto_inv_pSeq hp_top).mul_const (Real.log C_A)).add
          ((tendsto_inv_mul_log_n hp_top hr hnp).const_mul (1 / 2 : ℝ))).sub
          (hnp.div_const (2 * (g₀ - η)))
    refine hlim.congr' (hdims.mono fun k hk ↦ ?_)
    have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := Nat.cast_pos.mpr hk.1
    have hn_pos : (0 : ℝ) < (nSeq k : ℝ) := Nat.cast_pos.mpr hk.2.2.1
    dsimp [A]
    rw [Real.log_mul (mul_pos hC_A (Real.rpow_pos_of_pos hn_pos _)).ne' (Real.exp_pos _).ne',
      Real.log_mul hC_A.ne' (Real.rpow_pos_of_pos hn_pos _).ne', Real.log_rpow hn_pos, Real.log_exp]
    field_simp [hp_pos.ne', hg₀_sub.ne']; ring
  let L : ℕ → ℝ := fun k ↦ A k *
    ((1 + (g₀ - η)) ^ (((nSeq k : ℝ) - (pSeq k : ℝ) - 1) / 2) /
      (1 + (g₀ + η) * bSeq k) ^ (((nSeq k : ℝ) - 1) / 2))
  have hL_pos : ∀ᶠ k in atTop, 0 < L k :=
    (hA_pos.and (hb.eventually (Ioi_mem_nhds hb₀))).mono fun k ⟨hAk, hbk⟩ ↦ by dsimp [L]; positivity
  have hlog_L := tendsto_inv_mul_log_kernel_ratio (A := A) (x := fun _ ↦ 1 + (g₀ - η))
    (y := fun k ↦ 1 + (g₀ + η) * bSeq k) hp_top hr hnp hA_pos hA_log
    tendsto_const_nhds (by linarith only [hg₀_sub])
    (tendsto_const_nhds.add (tendsto_const_nhds.mul hb)) (by positivity)
  have hΦ_eq : -(r / (2 * (g₀ - η))) + ((r - 1) * Real.log (1 + (g₀ - η)) -
      r * Real.log (1 + (g₀ + η) * b₀)) / 2 = Φ η := by
    dsimp [Φ]; field_simp [hg₀_sub.ne']; ring
  rw [hΦ_eq] at hlog_L
  have hL_top := tendsto_atTop_of_inv_mul_log_tendsto hp_top hL_pos hlog_L hΦη
  have hle_bf : ∀ᶠ k in atTop, L k ≤ bayesFactorZS (nSeq k) (pSeq k) (bSeq k) := by
    filter_upwards [hdims, hb.eventually (Ioi_mem_nhds hb₀)] with k ⟨_, _, hn1, hp1_le_n⟩ hbk
    have hn_pos : (0 : ℝ) < (nSeq k : ℝ) := Nat.cast_pos.mpr hn1
    have hsub : Ioc (g₀ - η) (g₀ + η) ⊆ Ioi 0 := fun _ hg ↦ lt_trans hg₀_sub hg.1
    have hint_full := integrableOn_bayesFactorZS (p := pSeq k) hn1 hbk
    set M_ker : ℝ := ((1 + (g₀ - η)) ^ (((nSeq k : ℝ) - (pSeq k : ℝ) - 1) / 2) /
      (1 + (g₀ + η) * bSeq k) ^ (((nSeq k : ℝ) - 1) / 2)) *
      (g₀ + η) ^ (-3 / 2 : ℝ) * Real.exp (-(nSeq k : ℝ) / (2 * (g₀ - η)))
    have hsub_int := setIntegral_Ioc_ge_const (by linarith only [hη_pos] : g₀ - η ≤ g₀ + η)
      (hint_full.mono_set hsub) fun g hg ↦ by
      have hg_pos : 0 < g := lt_trans hg₀_sub hg.1
      have hker_le : (1 + (g₀ - η)) ^ (((nSeq k : ℝ) - (pSeq k : ℝ) - 1) / 2) /
            (1 + (g₀ + η) * bSeq k) ^ (((nSeq k : ℝ) - 1) / 2) ≤
          gPriorKernel (nSeq k) (pSeq k) (bSeq k) g := by
        rw [gPriorKernel_def]
        exact div_le_div₀ (by positivity)
          (Real.rpow_le_rpow (by linarith only [hg₀_sub]) (by linarith only [hg.1])
            (by linarith only [hp1_le_n] : 0 ≤ ((nSeq k : ℝ) - (pSeq k : ℝ) - 1) / 2))
          (by positivity) (Real.rpow_le_rpow (by positivity : 0 ≤ 1 + g * bSeq k)
            (by nlinarith [hg.2, hbk]) (by linarith [Nat.one_le_cast (α := ℝ).mpr hn1]))
      have hwt_le : (g₀ + η) ^ (-3 / 2 : ℝ) ≤ g ^ (-3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hg_pos hg.2 (by norm_num)
      have hexp_le : Real.exp (-(nSeq k : ℝ) / (2 * (g₀ - η))) ≤
          Real.exp (-(nSeq k : ℝ) / (2 * g)) := by
        rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left hn_pos.le (by positivity) (by linarith only [hg.1])
      exact mul_le_mul (mul_le_mul hker_le hwt_le (by positivity)
        (gPriorKernel_pos hbk hg_pos.le).le) hexp_le (Real.exp_pos _).le
        (mul_nonneg (gPriorKernel_pos hbk hg_pos.le).le (by positivity))
    have hfull_ge := setIntegral_mono_set hint_full
      ((ae_restrict_mem measurableSet_Ioi).mono fun g hg ↦ by
        have hg0 : 0 < g := mem_Ioi.mp hg
        exact mul_nonneg (mul_nonneg (gPriorKernel_pos hbk hg0.le).le (by positivity))
          (Real.exp_pos _).le) hsub.eventuallySubset
    rw [bayesFactorZS_def]
    change L k ≤ ((nSeq k : ℝ) / 2) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) * ∫ g in Ioi (0 : ℝ), _
    have hL_eq : L k = ((nSeq k : ℝ) / 2) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) *
        ((g₀ + η - (g₀ - η)) * M_ker) := by
      dsimp [L, A, C_A, M_ker]
      rw [Real.div_rpow hn_pos.le (by norm_num), one_div, Real.inv_rpow (by norm_num)]; ring
    rw [hL_eq]; exact mul_le_mul_of_nonneg_left (hsub_int.trans hfull_ge) (by positivity)
  exact tendsto_atTop_mono' atTop hle_bf hL_top

end ZSLimits

end Papers.arxiv_2505_11705

end
