module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Palmowski, Paweł Stępniak,
   "Pricing American Options Time-Capped by a Drawdown Event", arXiv:2509.00999 (v1),
   https://arxiv.org/abs/2509.00999v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00999.HJBVerificationBound
public import PaperLib.Probability.BrownianMotion.LevyCiesielski

/-!
# Verification Theorem, Optimal Stopping Region, and Comparative Statics (`arXiv:2509.00999v1`)

Main pricing and optimal stopping results for Zbigniew Palmowski and Paweł Stępniak,
*"Pricing American Options Time-Capped by a Drawdown Event"* (`arXiv:2509.00999v1`):

* `hjb_verification_bound` (`Lemma \ref{HJB}`): HJB upper bound
  $V(x, \overline{x}) \le \hat{V}(x, \overline{x})$ on the active continuation domain.
* `expectation_optimalStoppingTime_eq_candidateValue` (`\eqref{V_div2}`, `\eqref{V_div3}`):
  the downward barrier stopping time $\tau^* = \inf\{t \ge 0 : X_t \le a^*\}$ achieves the
  candidate value $\hat{V}(x, \overline{x})$.
* `main_pricing_theorem` (`Theorem \ref{thm2}`): on the entire continuation domain
  $\mathcal{D} = \{(x, \overline{x}) : x \le \overline{x}\}$,
  $V(x, \overline{x}) = \hat{V}(x, \overline{x})$, attained at $\tau^*$.
* `stoppingRegion_inter_continuationDomain` (`Proposition \ref{thm1}`): exact characterization
  $D \cap \mathcal{D} = \{(x, \overline{x}) \in \mathcal{D} : x \le a_0(\overline{x})\}$.
* `valueFunction_eq_zero_of_log_add_lt_xbar`, `valueFunction_anti_xbar`,
  `valueFunction_mono_strike`, `valueFunction_lipschitz_strike`, `optimalBarrier_mono_strike`,
  `valueFunction_benchmark_strict_continuation`: upper drawdown vanishing, monotonicity, strike
  Lipschitz regularity, and benchmark continuation verification (Section 3).
* `exists_wiener_space_drawdown_option_witness`: non-vacuous instantiation on canonical Wiener
  space (`ProbabilityTheory.exists_standard_brownian_motion`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2509_00999

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Real Topology

/-! ### 1. HJB Verification Upper Bound (`Lemma \ref{HJB}`) -/

section VerificationAndMain

/-- HJB verification upper bound (`Lemma \ref{HJB}` of `arXiv:2509.00999v1`):
$V(x, \overline{x}) \le \hat{V}(x, \overline{x})$ for all $(x, \overline{x}) \in \mathcal{D}$
with $\overline{x} - c \le x \le \overline{x} \le \log K + c$. -/
theorem hjb_verification_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x xbar : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hxx : x ≤ xbar) (hxc : xbar - c ≤ x) (hxk : xbar ≤ Real.log K + c) :
    valueFunction ℱ B P r σ K c x xbar ≤ candidateValue r σ K c x xbar := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  refine valueFunction_le_of_forall ℱ B P hr hK σ c x xbar (candidateValue r σ K c x xbar) ?_
  intro τ hτ
  let τD : Ω → WithTop ℝ≥0 := drawdownTime x xbar r σ c B
  let τU : Ω → WithTop ℝ≥0 := upperHitTime (driftWiener r σ B) x (Real.log K + c)
  let ρ : Ω → WithTop ℝ≥0 := fun ω ↦ min (min (τ ω) (τD ω)) (τU ω)
  have hτD : IsStoppingTime ℱ τD := isStoppingTime_drawdownTime x xbar r σ c hB.adapted hcont
  have hτU : IsStoppingTime ℱ τU :=
    isStoppingTime_upperHitTime (adapted_driftWiener r σ hB.adapted)
      (fun ω ↦ continuous_driftWiener r σ (hcont ω)) x (Real.log K + c)
  have hρ : IsStoppingTime ℱ ρ := (hτ.min hτD).min hτU
  have hρ_le : ∀ ω, ρ ω ≤ min (τD ω) (τU ω) := fun ω ↦ min_le_min_right _ (min_le_right _ _)
  let F0 : ℝ≥0 → Ω → ℝ := fun t ω ↦
    Real.exp (-r * (t : ℝ)) *
      smoothPasteGlobal r σ K c (logPrice x r σ B t ω) (runningMaxLogPrice x xbar r σ B t ω)
  obtain ⟨hbound, _, hint_F0⟩ :=
    integral_stopped_exp_neg_mul_smoothPasteGlobal_bounds
      hB hcont hr hσ hK hc hxx hxc hxk hρ hρ_le
  rw [smoothPasteGlobal_eq_candidateValue hr hσ hK hc hxc hxx hxk] at hbound
  have hae_fin := ae_min_drawdownTime_upperHitTime_lt_top
    (c := c) (r := r) hB hcont hσ hxx hxk
  have hae_le : stoppedPutPayoff x xbar r σ K c B τ ≤ᵐ[P] stoppedValueReal F0 ρ := by
    filter_upwards [hB.eval_zero_ae_eq_zero, hae_fin] with ω hB0 hfin
    have hW0 : driftWiener r σ B 0 ω = 0 := by simp [driftWiener_apply, hB0]
    let σ₁ : WithTop ℝ≥0 := min (τ ω) (τD ω)
    rcases le_or_gt σ₁ (τU ω) with hle | hgt
    · have hρ_eq : ρ ω = σ₁ := min_eq_left hle
      have hσ₁_fin : σ₁ < ⊤ := by
        rcases min_lt_iff.mp hfin with hD_fin | hU_fin
        · exact lt_of_le_of_lt (min_le_right _ _) hD_fin
        · exact lt_of_le_of_lt hle hU_fin
      cases hσ₁ : σ₁ with
      | top => exact absurd (hσ₁ ▸ hσ₁_fin) (lt_irrefl _)
      | coe u =>
        have hρ_u : ρ ω = (u : WithTop ℝ≥0) := hρ_eq.trans hσ₁
        rw [stoppedPutPayoff_def,
          stoppedValueReal_coe _ (fun ω' ↦ min (τ ω') (τD ω')) hσ₁,
          stoppedValueReal_coe F0 _ hρ_u]
        dsimp only [discountedPutPayoff_apply, assetPrice_apply, F0]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hu_dd : (u : WithTop ℝ≥0) ≤ τD ω := hσ₁ ▸ min_le_right _ _
        have hu_U : (u : WithTop ℝ≥0) ≤ τU ω := hσ₁ ▸ hle
        have h1 : runningMaxLogPrice x xbar r σ B u ω - c ≤ logPrice x r σ B u ω :=
          le_logPrice_of_le_drawdownTime x xbar r σ c (hcont ω) hB0 hxx hxc hu_dd
        have h2 : logPrice x r σ B u ω ≤ runningMaxLogPrice x xbar r σ B u ω :=
          le_max_of_le_right (le_processRunningMax_of_mem_Icc (continuous_logPrice x r σ (hcont ω))
            ⟨(zero_le : (0 : ℝ≥0) ≤ u), le_rfl⟩)
        have h3 : runningMaxLogPrice x xbar r σ B u ω ≤ Real.log K + c := by
          rw [runningMaxLogPrice_apply, max_le_iff]
          refine ⟨hxk, ?_⟩
          obtain ⟨v, hv, hv_eq⟩ :=
            exists_mem_Icc_eq_processRunningMax (continuous_logPrice x r σ (hcont ω)) u
          rw [← hv_eq, logPrice_eq_add_driftWiener]
          exact add_le_of_le_upperHitTime (continuous_driftWiener r σ (hcont ω)) hW0
            (hxx.trans hxk) ((WithTop.coe_le_coe.mpr hv.2).trans hu_U)
        rw [smoothPasteGlobal_eq_candidateValue hr hσ hK hc h1 h2 h3]
        exact payoff_le_candidateValue hr hσ hK hc h2
    · have hρ_eq : ρ ω = τU ω := min_eq_right hgt.le
      have hU_fin : τU ω < ⊤ := hgt.trans_le le_top
      cases hU : τU ω with
      | top => exact absurd (hU ▸ hU_fin) (lt_irrefl _)
      | coe u =>
        have hρ_u : ρ ω = (u : WithTop ℝ≥0) := hρ_eq.trans hU
        have hspec := (upperHitTime_spec_of_lt_top (continuous_driftWiener r σ (hcont ω))
          hW0 (hxx.trans hxk) hU_fin).1
        have huntop : (τU ω).untopD 0 = u := by rw [hU]; rfl
        rw [huntop] at hspec
        have hXu : logPrice x r σ B u ω = Real.log K + c := by
          rw [logPrice_eq_add_driftWiener, hspec]
        have hMu : runningMaxLogPrice x xbar r σ B u ω = Real.log K + c := by
          apply le_antisymm
          · rw [runningMaxLogPrice_apply, max_le_iff]
            refine ⟨hxk, ?_⟩
            obtain ⟨v, hv, hv_eq⟩ :=
              exists_mem_Icc_eq_processRunningMax (continuous_logPrice x r σ (hcont ω)) u
            have hv_le_U : (v : WithTop ℝ≥0) ≤ τU ω := by
              rw [hU]; exact WithTop.coe_le_coe.mpr hv.2
            rw [← hv_eq, logPrice_eq_add_driftWiener]
            exact add_le_of_le_upperHitTime (continuous_driftWiener r σ (hcont ω)) hW0
              (hxx.trans hxk) hv_le_U
          · exact le_max_of_le_right (hXu ▸ le_processRunningMax_of_mem_Icc
              (continuous_logPrice x r σ (hcont ω)) ⟨(zero_le : (0 : ℝ≥0) ≤ u), le_rfl⟩)
        have hcand_log : candidateValue r σ K c (Real.log K + c) (Real.log K + c) = 0 := by
          rw [candidateValue_def]
          split_ifs with h1 h2 h3 h4 <;>
            first | exact max_eq_right (sub_nonpos.mpr (by
                    rw [Real.exp_add, Real.exp_log hK]; nlinarith [Real.add_one_le_exp c]))
                  | linarith [optimalBarrier_lt_log hr hσ hK hc]
        have hF0_zero : stoppedValueReal F0 ρ ω = 0 := by
          rw [stoppedValueReal_coe F0 _ hρ_u]
          dsimp only [F0]; rw [hXu, hMu,
            smoothPasteGlobal_eq_candidateValue hr hσ hK hc (by linarith) le_rfl le_rfl,
            hcand_log, mul_zero]
        have hpay_zero : stoppedPutPayoff x xbar r σ K c B τ ω = 0 := by
          rw [stoppedPutPayoff_def]
          cases hσ₁ : σ₁ with
          | top =>
            exact stoppedValueReal_top _
              (fun ω' ↦ min (τ ω') (τD ω')) hσ₁
          | coe s =>
            rw [stoppedValueReal_coe _
              (fun ω' ↦ min (τ ω') (τD ω')) hσ₁]
            dsimp only [discountedPutPayoff_apply, assetPrice_apply]
            have hus : u ≤ s := WithTop.coe_le_coe.mp ((hU ▸ hgt.trans_eq hσ₁).le)
            have hs_dd : (s : WithTop ℝ≥0) ≤ τD ω := hσ₁ ▸ min_le_right _ _
            have h1 := le_logPrice_of_le_drawdownTime x xbar r σ c (hcont ω) hB0 hxx hxc hs_dd
            have hM_mono : runningMaxLogPrice x xbar r σ B u ω ≤
                runningMaxLogPrice x xbar r σ B s ω := by
              rw [runningMaxLogPrice_apply, runningMaxLogPrice_apply]
              refine max_le_max_left xbar ?_
              obtain ⟨v, hv, hv_eq⟩ :=
                exists_mem_Icc_eq_processRunningMax (continuous_logPrice x r σ (hcont ω)) u
              rw [← hv_eq]
              exact le_processRunningMax_of_mem_Icc (continuous_logPrice x r σ (hcont ω))
                ⟨hv.1, hv.2.trans hus⟩
            have hK_le : K ≤ Real.exp (logPrice x r σ B s ω) := by
              rw [← Real.exp_log hK, Real.exp_le_exp]; linarith
            rw [max_eq_right (sub_nonpos.mpr hK_le), mul_zero]
        rw [hF0_zero, hpay_zero]
  have hint_pay : Integrable (stoppedPutPayoff x xbar r σ K c B τ) P :=
    integrable_stoppedPutPayoff x xbar hr hK σ c (fun t ↦ (hB.adapted t).mono (ℱ.le t) le_rfl)
      hcont hτ.measurable'
  exact (integral_mono_ae hint_pay hint_F0 hae_le).trans hbound

/-! ### 2. Optimality of $\tau^*$ and Main Pricing Theorem (`Theorem \ref{thm2}`) -/

/-- The downward barrier stopping time $\tau^* = \inf\{t \ge 0 : X_t \le a^*\}$ achieves the
candidate value $\hat{V}(x, \overline{x})$ on $\mathcal{D}$
(Section 2.3, `\eqref{V_div2}`, `\eqref{V_div3}`). -/
theorem expectation_optimalStoppingTime_eq_candidateValue {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x xbar : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hxx : x ≤ xbar) :
    ∫ ω, stoppedPutPayoff x xbar r σ K c B
      (optimalStoppingTime x r σ (optimalBarrier r σ K c) B) ω ∂P =
      candidateValue r σ K c x xbar := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let a : ℝ := optimalBarrier r σ K c
  have haL : a < Real.log K := optimalBarrier_lt_log hr hσ hK hc
  let τStar : Ω → WithTop ℝ≥0 := optimalStoppingTime x r σ a B
  let τD : Ω → WithTop ℝ≥0 := drawdownTime x xbar r σ c B
  by_cases hstop : x ≤ optimalBoundaryFn r σ K c xbar
  · have hcand : candidateValue r σ K c x xbar = max (K - Real.exp x) 0 :=
      (candidateValue_eq_payoff_iff hr hσ hK hc hxx).mpr hstop
    rw [hcand]
    have hae : stoppedPutPayoff x xbar r σ K c B τStar =ᵐ[P]
        fun _ ↦ max (K - Real.exp x) 0 := by
      filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
      have hW0 : driftWiener r σ B 0 ω = 0 := by simp [driftWiener_apply, hB0]
      rcases le_or_gt x a with hxa | hax
      · have hτ0 : τStar ω = 0 := by
          dsimp only [τStar]; rw [optimalStoppingTime_eq_lowerHitTime]
          exact lowerHitTime_of_le hW0 hxa
        have hmin0 : min (τStar ω) (τD ω) = 0 := by rw [hτ0]; exact min_eq_left bot_le
        rw [stoppedPutPayoff_def,
          stoppedValueReal_coe _ (fun ω' ↦ min (τStar ω') (τD ω')) hmin0]
        simp [discountedPutPayoff_apply, assetPrice_apply, logPrice_apply, hB0]
      · rcases le_or_gt x (xbar - c) with hxc_le | hxc_gt
        · have hD0 : τD ω = 0 := drawdownTime_of_le x xbar r σ c hB0 hxx hxc_le
          have hmin0 : min (τStar ω) (τD ω) = 0 := by rw [hD0]; exact min_eq_right bot_le
          rw [stoppedPutPayoff_def,
            stoppedValueReal_coe _ (fun ω' ↦ min (τStar ω') (τD ω')) hmin0]
          simp [discountedPutPayoff_apply, assetPrice_apply, logPrice_apply, hB0]
        · have hxbar_ge : Real.log K + c ≤ xbar := by
            by_contra hlt
            push Not at hlt
            rw [optimalBoundaryFn_def] at hstop
            split_ifs at hstop
            · rcases le_max_iff.mp hstop with h1 | h2 <;> linarith
            · linarith
          have hKx : K ≤ Real.exp x := by
            rw [← Real.exp_log hK, Real.exp_le_exp]; linarith
          have hpay0 : max (K - Real.exp x) 0 = 0 := max_eq_right (sub_nonpos.mpr hKx)
          rw [hpay0, stoppedPutPayoff_def]
          cases hσ₁ : min (τStar ω) (τD ω) with
          | top =>
            exact stoppedValueReal_top _
              (fun ω' ↦ min (τStar ω') (τD ω')) hσ₁
          | coe u =>
            rw [stoppedValueReal_coe _
              (fun ω' ↦ min (τStar ω') (τD ω')) hσ₁]
            dsimp only [discountedPutPayoff_apply, assetPrice_apply]
            have hu_dd : (u : WithTop ℝ≥0) ≤ τD ω := hσ₁ ▸ min_le_right _ _
            have h1 := le_logPrice_of_le_drawdownTime x xbar r σ c (hcont ω) hB0 hxx hxc_gt.le hu_dd
            have hM_ge : xbar ≤ runningMaxLogPrice x xbar r σ B u ω := le_max_left _ _
            have hKu : K ≤ Real.exp (logPrice x r σ B u ω) := by
              rw [← Real.exp_log hK, Real.exp_le_exp]; linarith
            rw [max_eq_right (sub_nonpos.mpr hKu), mul_zero]
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
  · push Not at hstop
    have hxbar_lt : xbar < Real.log K + c := by
      by_contra hge
      push Not at hge
      rw [optimalBoundaryFn_def] at hstop
      split_ifs at hstop <;> linarith
    have hax : a < x := by
      rw [optimalBoundaryFn_def] at hstop
      split_ifs at hstop; linarith [le_max_left a (xbar - c)]
    have hxc_lt : xbar - c < x := by
      rw [optimalBoundaryFn_def] at hstop
      split_ifs at hstop; exact lt_of_le_of_lt (le_max_right a (xbar - c)) hstop
    have hxc : xbar - c ≤ x := hxc_lt.le
    let τU : Ω → WithTop ℝ≥0 := upperHitTime (driftWiener r σ B) x (Real.log K + c)
    let ρ : Ω → WithTop ℝ≥0 := fun ω ↦ min (min (τStar ω) (τD ω)) (τU ω)
    have hτStar_st : IsStoppingTime ℱ τStar :=
      isStoppingTime_optimalStoppingTime x r σ a hB.adapted hcont
    have hτD_st : IsStoppingTime ℱ τD := isStoppingTime_drawdownTime x xbar r σ c hB.adapted hcont
    have hτU_st : IsStoppingTime ℱ τU :=
      isStoppingTime_upperHitTime (adapted_driftWiener r σ hB.adapted)
        (fun ω ↦ continuous_driftWiener r σ (hcont ω)) x (Real.log K + c)
    have hρ_st : IsStoppingTime ℱ ρ := (hτStar_st.min hτD_st).min hτU_st
    have hρ_le : ∀ ω, ρ ω ≤ min (τD ω) (τU ω) := fun ω ↦ min_le_min_right _ (min_le_right _ _)
    let F0 : ℝ≥0 → Ω → ℝ := fun t ω ↦
      Real.exp (-r * (t : ℝ)) *
        smoothPasteGlobal r σ K c (logPrice x r σ B t ω) (runningMaxLogPrice x xbar r σ B t ω)
    obtain ⟨hup, hlo, hint_F0⟩ :=
      integral_stopped_exp_neg_mul_smoothPasteGlobal_bounds
        hB hcont hr hσ hK hc hxx hxc hxbar_lt.le hρ_st hρ_le
    have hge_a : ∀ {ω : Ω}, B 0 ω = 0 → ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ ρ ω →
        a ≤ logPrice x r σ B t ω := by
      intro ω hB0 t ht
      have hW0 : driftWiener r σ B 0 ω = 0 := by simp [driftWiener_apply, hB0]
      have ht_star : (t : WithTop ℝ≥0) ≤ lowerHitTime (driftWiener r σ B) x a ω := by
        rw [← optimalStoppingTime_eq_lowerHitTime]
        exact (ht.trans (min_le_left _ _)).trans (min_le_left _ _)
      rw [logPrice_eq_add_driftWiener]
      exact le_add_of_le_lowerHitTime (continuous_driftWiener r σ (hcont ω)) hW0 hax.le ht_star
    have hF0_eq : ∫ ω, stoppedValueReal F0 ρ ω ∂P = candidateValue r σ K c x xbar := by
      rw [← smoothPasteGlobal_eq_candidateValue hr hσ hK hc hxc hxx hxbar_lt.le]
      exact le_antisymm hup (hlo hge_a)
    have hae_fin := ae_min_drawdownTime_upperHitTime_lt_top
      (c := c) (r := r) hB hcont hσ hxx hxbar_lt.le
    have hae_eq : stoppedPutPayoff x xbar r σ K c B τStar =ᵐ[P] stoppedValueReal F0 ρ := by
      filter_upwards [hB.eval_zero_ae_eq_zero, hae_fin] with ω hB0 hfin
      have hW0 : driftWiener r σ B 0 ω = 0 := by simp [driftWiener_apply, hB0]
      let σ₁ : WithTop ℝ≥0 := min (τStar ω) (τD ω)
      rcases le_or_gt σ₁ (τU ω) with hle | hgt
      · have hρ_eq : ρ ω = σ₁ := min_eq_left hle
        have hσ₁_fin : σ₁ < ⊤ := by
          rcases min_lt_iff.mp hfin with hD_fin | hU_fin
          · exact lt_of_le_of_lt (min_le_right _ _) hD_fin
          · exact lt_of_le_of_lt hle hU_fin
        cases hσ₁ : σ₁ with
        | top => exact absurd (hσ₁ ▸ hσ₁_fin) (lt_irrefl _)
        | coe u =>
          have hρ_u : ρ ω = (u : WithTop ℝ≥0) := hρ_eq.trans hσ₁
          rw [stoppedPutPayoff_def,
            stoppedValueReal_coe _ (fun ω' ↦ min (τStar ω') (τD ω')) hσ₁,
            stoppedValueReal_coe F0 _ hρ_u]
          dsimp only [discountedPutPayoff_apply, assetPrice_apply, F0]
          congr 1
          have hu_dd : (u : WithTop ℝ≥0) ≤ τD ω := hσ₁ ▸ min_le_right _ _
          have hu_U : (u : WithTop ℝ≥0) ≤ τU ω := hσ₁ ▸ hle
          have h1 : runningMaxLogPrice x xbar r σ B u ω - c ≤ logPrice x r σ B u ω :=
            le_logPrice_of_le_drawdownTime x xbar r σ c (hcont ω) hB0 hxx hxc hu_dd
          have h2 : logPrice x r σ B u ω ≤ runningMaxLogPrice x xbar r σ B u ω :=
            le_max_of_le_right (le_processRunningMax_of_mem_Icc
              (continuous_logPrice x r σ (hcont ω)) ⟨(zero_le : (0 : ℝ≥0) ≤ u), le_rfl⟩)
          have h3 : runningMaxLogPrice x xbar r σ B u ω ≤ Real.log K + c := by
            rw [runningMaxLogPrice_apply, max_le_iff]
            refine ⟨hxbar_lt.le, ?_⟩
            obtain ⟨v, hv, hv_eq⟩ :=
              exists_mem_Icc_eq_processRunningMax (continuous_logPrice x r σ (hcont ω)) u
            rw [← hv_eq, logPrice_eq_add_driftWiener]
            exact add_le_of_le_upperHitTime (continuous_driftWiener r σ (hcont ω)) hW0
              (hxx.trans hxbar_lt.le) ((WithTop.coe_le_coe.mpr hv.2).trans hu_U)
          have h3_lt : runningMaxLogPrice x xbar r σ B u ω < Real.log K + c :=
            lt_of_le_of_ne h3 fun heq ↦ ?_
          · rw [smoothPasteGlobal_eq_candidateValue hr hσ hK hc h1 h2 h3, eq_comm,
              candidateValue_eq_payoff_iff hr hσ hK hc h2, optimalBoundaryFn_def]
            split_ifs
            have hmin_eq : min (τStar ω) (τD ω) = (u : WithTop ℝ≥0) := hσ₁
            rcases min_cases (τStar ω) (τD ω) with ⟨hstar_u, _⟩ | ⟨hD_u, _⟩
            · have hstar_eq : τStar ω = (u : WithTop ℝ≥0) := hstar_u.symm.trans hmin_eq
              dsimp only [τStar] at hstar_eq
              have hspec := (lowerHitTime_spec_of_lt_top (continuous_driftWiener r σ (hcont ω))
                hW0 hax.le (by rw [← optimalStoppingTime_eq_lowerHitTime]; exact hstar_eq ▸
                  WithTop.coe_lt_top u)).1
              have huntop : (lowerHitTime (driftWiener r σ B) x a ω).untopD 0 = u := by
                rw [← optimalStoppingTime_eq_lowerHitTime, hstar_eq]; rfl
              rw [huntop] at hspec
              have hXu : logPrice x r σ B u ω = a := by rw [logPrice_eq_add_driftWiener, hspec]
              rw [hXu]; exact le_max_left a _
            · have hD_eq : τD ω = (u : WithTop ℝ≥0) := hD_u.symm.trans hmin_eq
              dsimp only [τD] at hD_eq
              have hspec := (drawdownTime_spec_of_lt_top x xbar r σ c (hcont ω) hB0 hxx
                hxc_lt (hD_eq ▸ WithTop.coe_lt_top u)).1
              have huntop : (drawdownTime x xbar r σ c B ω).untopD 0 = u := by rw [hD_eq]; rfl
              rw [huntop] at hspec
              exact le_max_of_le_right (by linarith)
          · obtain ⟨v, hv, hv_eq⟩ :=
              exists_mem_Icc_eq_processRunningMax (continuous_logPrice x r σ (hcont ω)) u
            have hv_le_U : (v : WithTop ℝ≥0) ≤ τU ω := (WithTop.coe_le_coe.mpr hv.2).trans hu_U
            have hU_le_v : τU ω ≤ (v : WithTop ℝ≥0) := by
              dsimp only [τU]; rw [upperHitTime_def]
              refine hittingAfter_le_of_mem zero_le ?_
              simp only [mem_Ici]
              have hXv_eq : x + driftWiener r σ B v ω = Real.log K + c := by
                rw [← logPrice_eq_add_driftWiener, hv_eq]
                rw [runningMaxLogPrice_apply] at heq
                rcases max_cases xbar (processRunningMax (logPrice x r σ B) u ω) with
                  ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> linarith
              exact sub_le_iff_le_add'.mpr hXv_eq.ge
            have hv_eq_U : (v : WithTop ℝ≥0) = τU ω := le_antisymm hv_le_U hU_le_v
            have hu_eq_U : (u : WithTop ℝ≥0) = τU ω :=
              le_antisymm hu_U (hv_eq_U ▸ WithTop.coe_le_coe.mpr hv.2)
            have hU_fin : τU ω < ⊤ := hu_eq_U ▸ WithTop.coe_lt_top u
            have hspecU := (upperHitTime_spec_of_lt_top (continuous_driftWiener r σ (hcont ω))
              hW0 (hxx.trans hxbar_lt.le) hU_fin).1
            have huntopU : (τU ω).untopD 0 = u := by rw [← hu_eq_U]; rfl
            rw [huntopU] at hspecU
            have hXu_U : logPrice x r σ B u ω = Real.log K + c := by
              rw [logPrice_eq_add_driftWiener, hspecU]
            have hmin_eq : min (τStar ω) (τD ω) = (u : WithTop ℝ≥0) := hσ₁
            rcases min_cases (τStar ω) (τD ω) with ⟨hstar_u, _⟩ | ⟨hD_u, _⟩
            · have hstar_eq : τStar ω = (u : WithTop ℝ≥0) := hstar_u.symm.trans hmin_eq
              dsimp only [τStar] at hstar_eq
              have hspec := (lowerHitTime_spec_of_lt_top (continuous_driftWiener r σ (hcont ω))
                hW0 hax.le (by rw [← optimalStoppingTime_eq_lowerHitTime]; exact hstar_eq ▸
                  WithTop.coe_lt_top u)).1
              have huntop : (lowerHitTime (driftWiener r σ B) x a ω).untopD 0 = u := by
                rw [← optimalStoppingTime_eq_lowerHitTime, hstar_eq]; rfl
              rw [huntop] at hspec
              linarith [logPrice_eq_add_driftWiener x r σ B u ω]
            · have hD_eq : τD ω = (u : WithTop ℝ≥0) := hD_u.symm.trans hmin_eq
              dsimp only [τD] at hD_eq
              have hspec := (drawdownTime_spec_of_lt_top x xbar r σ c (hcont ω) hB0 hxx
                hxc_lt (hD_eq ▸ WithTop.coe_lt_top u)).1
              have huntop : (drawdownTime x xbar r σ c B ω).untopD 0 = u := by rw [hD_eq]; rfl
              rw [huntop] at hspec
              linarith
      · have hρ_eq : ρ ω = τU ω := min_eq_right hgt.le
        have hU_fin : τU ω < ⊤ := hgt.trans_le le_top
        cases hU : τU ω with
        | top => exact absurd (hU ▸ hU_fin) (lt_irrefl _)
        | coe u =>
          have hρ_u : ρ ω = (u : WithTop ℝ≥0) := hρ_eq.trans hU
          have hspec := (upperHitTime_spec_of_lt_top (continuous_driftWiener r σ (hcont ω))
            hW0 (hxx.trans hxbar_lt.le) hU_fin).1
          have huntop : (τU ω).untopD 0 = u := by rw [hU]; rfl
          rw [huntop] at hspec
          have hXu : logPrice x r σ B u ω = Real.log K + c := by
            rw [logPrice_eq_add_driftWiener, hspec]
          have hMu : runningMaxLogPrice x xbar r σ B u ω = Real.log K + c := by
            apply le_antisymm
            · rw [runningMaxLogPrice_apply, max_le_iff]
              refine ⟨hxbar_lt.le, ?_⟩
              obtain ⟨v, hv, hv_eq⟩ :=
                exists_mem_Icc_eq_processRunningMax (continuous_logPrice x r σ (hcont ω)) u
              have hv_le_U : (v : WithTop ℝ≥0) ≤ τU ω := by
                rw [hU]; exact WithTop.coe_le_coe.mpr hv.2
              rw [← hv_eq, logPrice_eq_add_driftWiener]
              exact add_le_of_le_upperHitTime (continuous_driftWiener r σ (hcont ω)) hW0
                (hxx.trans hxbar_lt.le) hv_le_U
            · exact le_max_of_le_right (hXu ▸ le_processRunningMax_of_mem_Icc
                (continuous_logPrice x r σ (hcont ω)) ⟨(zero_le : (0 : ℝ≥0) ≤ u), le_rfl⟩)
          have hcand_log : candidateValue r σ K c (Real.log K + c) (Real.log K + c) = 0 := by
            rw [candidateValue_def]
            split_ifs with h1 h2 h3 h4 <;>
              first | exact max_eq_right (sub_nonpos.mpr (by
                      rw [Real.exp_add, Real.exp_log hK]; nlinarith [Real.add_one_le_exp c]))
                    | linarith [optimalBarrier_lt_log hr hσ hK hc]
          have hF0_zero : stoppedValueReal F0 ρ ω = 0 := by
            rw [stoppedValueReal_coe F0 _ hρ_u]
            dsimp only [F0]; rw [hXu, hMu,
              smoothPasteGlobal_eq_candidateValue hr hσ hK hc (by linarith) le_rfl le_rfl,
              hcand_log, mul_zero]
          have hpay_zero : stoppedPutPayoff x xbar r σ K c B τStar ω = 0 := by
            rw [stoppedPutPayoff_def]
            cases hσ₁ : σ₁ with
            | top =>
              exact stoppedValueReal_top _
                (fun ω' ↦ min (τStar ω') (τD ω')) hσ₁
            | coe s =>
              rw [stoppedValueReal_coe _
                (fun ω' ↦ min (τStar ω') (τD ω')) hσ₁]
              dsimp only [discountedPutPayoff_apply, assetPrice_apply]
              have hus : u ≤ s := WithTop.coe_le_coe.mp ((hU ▸ hgt.trans_eq hσ₁).le)
              have hs_dd : (s : WithTop ℝ≥0) ≤ τD ω := hσ₁ ▸ min_le_right _ _
              have h1 := le_logPrice_of_le_drawdownTime x xbar r σ c (hcont ω) hB0 hxx hxc hs_dd
              have hM_mono : runningMaxLogPrice x xbar r σ B u ω ≤
                  runningMaxLogPrice x xbar r σ B s ω := by
                rw [runningMaxLogPrice_apply, runningMaxLogPrice_apply]
                refine max_le_max_left xbar ?_
                obtain ⟨v, hv, hv_eq⟩ :=
                  exists_mem_Icc_eq_processRunningMax (continuous_logPrice x r σ (hcont ω)) u
                rw [← hv_eq]
                exact le_processRunningMax_of_mem_Icc (continuous_logPrice x r σ (hcont ω))
                  ⟨hv.1, hv.2.trans hus⟩
              have hK_le : K ≤ Real.exp (logPrice x r σ B s ω) := by
                rw [← Real.exp_log hK, Real.exp_le_exp]; linarith
              rw [max_eq_right (sub_nonpos.mpr hK_le), mul_zero]
          rw [hF0_zero, hpay_zero]
    rw [integral_congr_ae hae_eq, hF0_eq]

/-- Main pricing and optimal stopping theorem (`Theorem \ref{thm2}` of `arXiv:2509.00999v1`):
for every $(x, \overline{x}) \in \mathcal{D} = \{(x, \overline{x}) : x \le \overline{x}\}$,
the value function equals the closed-form candidate value $\hat{V}(x, \overline{x})$ and is
attained at the downward barrier stopping time $\tau^* = \inf\{t \ge 0 : X_t \le a^*\}$. -/
theorem main_pricing_theorem {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x xbar : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hxx : x ≤ xbar) :
    valueFunction ℱ B P r σ K c x xbar = candidateValue r σ K c x xbar ∧
    valueFunction ℱ B P r σ K c x xbar =
      ∫ ω, stoppedPutPayoff x xbar r σ K c B
        (optimalStoppingTime x r σ (optimalBarrier r σ K c) B) ω ∂P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let a : ℝ := optimalBarrier r σ K c
  have hτStar_st : IsStoppingTime ℱ (optimalStoppingTime x r σ a B) :=
    isStoppingTime_optimalStoppingTime x r σ a hB.adapted hcont
  have hge : candidateValue r σ K c x xbar ≤ valueFunction ℱ B P r σ K c x xbar := by
    rw [← expectation_optimalStoppingTime_eq_candidateValue hB hcont hr hσ hK hc hxx]
    exact valueFunction_ge_expectation ℱ B P hr hK σ c x xbar hτStar_st
  have hle : valueFunction ℱ B P r σ K c x xbar ≤ candidateValue r σ K c x xbar := by
    rcases lt_or_ge x (xbar - c) with hlt_sub | hge_sub
    · have hcand : candidateValue r σ K c x xbar = max (K - Real.exp x) 0 := by
        rw [candidateValue_def]
        split_ifs with h1 h2 h3 h4 <;>
          first | rfl | linarith [optimalBarrier_lt_log hr hσ hK hc]
      rw [hcand]
      refine valueFunction_le_of_forall ℱ B P hr hK σ c x xbar (max (K - Real.exp x) 0) ?_
      intro τ _
      have hae : stoppedPutPayoff x xbar r σ K c B τ =ᵐ[P] fun _ ↦ max (K - Real.exp x) 0 := by
        filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
        have hD0 : drawdownTime x xbar r σ c B ω = 0 :=
          drawdownTime_of_le x xbar r σ c hB0 hxx hlt_sub.le
        have hmin0 : min (τ ω) (drawdownTime x xbar r σ c B ω) = 0 := by
          rw [hD0]; exact min_eq_right bot_le
        rw [stoppedPutPayoff_def,
          stoppedValueReal_coe _ (fun ω' ↦ min (τ ω') (drawdownTime x xbar r σ c B ω')) hmin0]
        simp [discountedPutPayoff_apply, assetPrice_apply, logPrice_apply, hB0]
      rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
    · rcases le_or_gt xbar (Real.log K + c) with hxk | hxk_gt
      · exact hjb_verification_bound hB hcont hr hσ hK hc hxx hge_sub hxk
      · have hKx : K ≤ Real.exp x := by
          rw [← Real.exp_log hK, Real.exp_le_exp]; linarith
        have hcand : candidateValue r σ K c x xbar = 0 := by
          rw [candidateValue_def]
          split_ifs with h1 h2 h3 h4 <;>
            first | exact max_eq_right (sub_nonpos.mpr hKx)
                  | linarith [optimalBarrier_lt_log hr hσ hK hc]
        rw [hcand]
        refine valueFunction_le_of_forall ℱ B P hr hK σ c x xbar 0 fun τ _ ↦ ?_
        have hae : stoppedPutPayoff x xbar r σ K c B τ =ᵐ[P] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
          rw [stoppedPutPayoff_def]
          cases hσ₁ : min (τ ω) (drawdownTime x xbar r σ c B ω) with
          | top =>
            exact stoppedValueReal_top _
              (fun ω' ↦ min (τ ω') (drawdownTime x xbar r σ c B ω')) hσ₁
          | coe u =>
            rw [stoppedValueReal_coe _
              (fun ω' ↦ min (τ ω') (drawdownTime x xbar r σ c B ω')) hσ₁]
            dsimp only [discountedPutPayoff_apply, assetPrice_apply]
            have hu_dd : (u : WithTop ℝ≥0) ≤ drawdownTime x xbar r σ c B ω :=
              hσ₁ ▸ min_le_right _ _
            have h1 := le_logPrice_of_le_drawdownTime x xbar r σ c (hcont ω) hB0 hxx hge_sub hu_dd
            have hM_ge : xbar ≤ runningMaxLogPrice x xbar r σ B u ω := le_max_left _ _
            have hKu : K ≤ Real.exp (logPrice x r σ B u ω) := by
              rw [← Real.exp_log hK, Real.exp_le_exp]; linarith
            rw [max_eq_right (sub_nonpos.mpr hKu), mul_zero]
        rw [integral_congr_ae hae, integral_zero]
  have heq : valueFunction ℱ B P r σ K c x xbar = candidateValue r σ K c x xbar :=
    le_antisymm hle hge
  exact ⟨heq, heq.trans
    (expectation_optimalStoppingTime_eq_candidateValue hB hcont hr hσ hK hc hxx).symm⟩

/-- Branch-specialized pricing formula in Case 1 ($a^* < x \le \overline{x} < a^* + c$,
`Theorem \ref{thm2}` case 1). -/
theorem main_pricing_theorem_case1 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x xbar : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hax : optimalBarrier r σ K c < x) (hxx : x ≤ xbar)
    (hxbar : xbar < optimalBarrier r σ K c + c) :
    valueFunction ℱ B P r σ K c x xbar = valueCase1 r σ K c x xbar := by
  rw [(main_pricing_theorem hB hcont hr hσ hK hc hxx).1, candidateValue_def]
  split_ifs <;> linarith

/-- Branch-specialized pricing formula in Case 2 ($a^* + c \le \overline{x} < \log K + c$ and
$\overline{x} - c < x \le \overline{x}$, `Theorem \ref{thm2}` case 2). -/
theorem main_pricing_theorem_case2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x xbar : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (ha : optimalBarrier r σ K c + c ≤ xbar) (hk : xbar < Real.log K + c)
    (hxc : xbar - c < x) (hxx : x ≤ xbar) :
    valueFunction ℱ B P r σ K c x xbar = valueCase2 r σ K c x xbar := by
  rw [(main_pricing_theorem hB hcont hr hσ hK hc hxx).1, candidateValue_def]
  split_ifs <;> linarith

/-! ### 3. Immediate Stopping Region (`Proposition \ref{thm1}`) and Comparative Statics -/

/-- Characterization of the immediate stopping region on $\mathcal{D}$ (`Proposition \ref{thm1}` of
`arXiv:2509.00999v1`):
$D \cap \mathcal{D} = \{(x, \overline{x}) \in \mathcal{D} : x \le a_0(\overline{x})\}$. -/
theorem stoppingRegion_inter_continuationDomain {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c) :
    stoppingRegion ℱ B P r σ K c ∩ continuationDomain =
      {p ∈ continuationDomain | p.1 ≤ optimalBoundaryFn r σ K c p.2} := by
  ext ⟨x, xbar⟩
  simp only [mem_inter_iff, mem_stoppingRegion, mem_continuationDomain, mem_ofPred_eq]
  refine ⟨fun ⟨hv, hxx⟩ ↦ ⟨hxx, ?_⟩, fun ⟨hxx, hle⟩ ↦ ⟨?_, hxx⟩⟩
  · rw [(main_pricing_theorem hB hcont hr hσ hK hc hxx).1] at hv
    exact (candidateValue_eq_payoff_iff hr hσ hK hc hxx).mp hv
  · rw [(main_pricing_theorem hB hcont hr hσ hK hc hxx).1]
    exact (candidateValue_eq_payoff_iff hr hσ hK hc hxx).mpr hle

/-- Diagonal states $(x, x)$ with $x < \log K + c$ and $a^* < x$ lie strictly outside the
immediate stopping region (`Proposition \ref{thm1}` diagonal continuation property). -/
theorem not_mem_stoppingRegion_diag_of_lt_log_add {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hax : optimalBarrier r σ K c < x) (hxk : x < Real.log K + c) :
    (x, x) ∉ stoppingRegion ℱ B P r σ K c := by
  intro hmem
  have hsub : (x, x) ∈ stoppingRegion ℱ B P r σ K c ∩ continuationDomain :=
    ⟨hmem, mem_continuationDomain.mpr le_rfl⟩
  rw [stoppingRegion_inter_continuationDomain hB hcont hr hσ hK hc] at hsub
  have hle : x ≤ optimalBoundaryFn r σ K c x := hsub.2
  rw [optimalBoundaryFn_def] at hle
  split_ifs at hle
  rcases le_max_iff.mp hle with h1 | h2 <;> linarith

/-- Worthlessness above the upper drawdown threshold (Section 3, p. 17):
when $\overline{x} > \log K + c$ and $\log K \le x \le \overline{x}$, the option value vanishes
($V(x, \overline{x}) = 0$) because the drawdown event triggers before the asset price can
reach the strike $K$. -/
theorem valueFunction_eq_zero_of_log_add_lt_xbar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x xbar : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hxbar : Real.log K + c < xbar) (hxk : Real.log K ≤ x) (hxx : x ≤ xbar) :
    valueFunction ℱ B P r σ K c x xbar = 0 := by
  rw [(main_pricing_theorem hB hcont hr hσ hK hc hxx).1, candidateValue_def]
  have hKx : K ≤ Real.exp x := by
    rw [← Real.exp_log hK, Real.exp_le_exp]; exact hxk
  split_ifs with h1 h2 h3 h4 <;>
    first | exact max_eq_right (sub_nonpos.mpr hKx)
          | linarith [optimalBarrier_lt_log hr hσ hK hc]

/-- Monotonicity of the value function in the running maximum $\overline{x}$ (Section 3):
a higher historical peak tightens the drawdown cap, so
$\overline{x}_1 \le \overline{x}_2 \implies V(x, \overline{x}_2) \le V(x, \overline{x}_1)$. -/
theorem valueFunction_anti_xbar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x xbar₁ xbar₂ : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hxbar : xbar₁ ≤ xbar₂) :
    valueFunction ℱ B P r σ K c x xbar₂ ≤ valueFunction ℱ B P r σ K c x xbar₁ := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  refine valueFunction_le_of_forall ℱ B P hr hK σ c x xbar₂
    (valueFunction ℱ B P r σ K c x xbar₁) fun τ hτ ↦ ?_
  let τ' : Ω → WithTop ℝ≥0 := fun ω ↦ min (τ ω) (drawdownTime x xbar₂ r σ c B ω)
  have hτ' : IsStoppingTime ℱ τ' :=
    hτ.min (isStoppingTime_drawdownTime x xbar₂ r σ c hB.adapted hcont)
  have heq : stoppedPutPayoff x xbar₂ r σ K c B τ = stoppedPutPayoff x xbar₁ r σ K c B τ' := by
    ext ω
    have hD_le : drawdownTime x xbar₂ r σ c B ω ≤ drawdownTime x xbar₁ r σ c B ω := by
      rw [drawdownTime_eq_hittingAfter_sub x xbar₂ r σ c hcont,
        drawdownTime_eq_hittingAfter_sub x xbar₁ r σ c hcont,
        hittingAfter_def, hittingAfter_def]
      dsimp only
      by_cases h1 : ∃ j ≥ 0,
          runningMaxLogPrice x xbar₂ r σ B j ω - logPrice x r σ B j ω ∈ Ici c
      · by_cases h2 : ∃ j ≥ 0,
            runningMaxLogPrice x xbar₁ r σ B j ω - logPrice x r σ B j ω ∈ Ici c
        · simp only [h1, h2, ite_true, WithTop.coe_le_coe]
          refine le_csInf h2 fun j hj ↦ csInf_le ⟨0, fun _ h ↦ h.1⟩ ?_
          simp only [mem_Ici, mem_ofPred_eq, runningMaxLogPrice_apply] at hj ⊢
          have hmax := max_le_max_right (processRunningMax (logPrice x r σ B) j ω) hxbar
          exact ⟨hj.1, by linarith⟩
        · simp only [h1, h2, ite_true, ite_false]; exact le_top
      · by_cases h2 : ∃ j ≥ 0,
            runningMaxLogPrice x xbar₁ r σ B j ω - logPrice x r σ B j ω ∈ Ici c
        · exfalso
          obtain ⟨j, hj0, hj⟩ := h2
          simp only [mem_Ici, runningMaxLogPrice_apply] at hj
          have hmax := max_le_max_right (processRunningMax (logPrice x r σ B) j ω) hxbar
          exact h1 ⟨j, hj0, by simp only [mem_Ici, runningMaxLogPrice_apply]; linarith⟩
        · simp only [h1, h2, ite_false, le_rfl]
    have hmin_eq : min (τ ω) (drawdownTime x xbar₂ r σ c B ω) =
        min (τ' ω) (drawdownTime x xbar₁ r σ c B ω) := by
      dsimp only [τ']
      rw [min_assoc, min_eq_left hD_le]
    rw [stoppedPutPayoff_def, stoppedPutPayoff_def,
      stoppedValueReal_def, stoppedValueReal_def, hmin_eq]
  rw [heq]
  exact valueFunction_ge_expectation ℱ B P hr hK σ c x xbar₁ hτ'

/-- Monotonicity of the value function in the strike price $K$ (Section 3):
$K_1 \le K_2 \implies V(x, \overline{x}; K_1) \le V(x, \overline{x}; K_2)$. -/
theorem valueFunction_mono_strike {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K₁ K₂ c x xbar : ℝ} (hr : 0 < r) (hK₁ : 0 < K₁) (hK : K₁ ≤ K₂) :
    valueFunction ℱ B P r σ K₁ c x xbar ≤ valueFunction ℱ B P r σ K₂ c x xbar := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  refine valueFunction_le_of_forall ℱ B P hr hK₁ σ c x xbar
    (valueFunction ℱ B P r σ K₂ c x xbar) fun τ hτ ↦ ?_
  have hle : ∀ ω,
      stoppedPutPayoff x xbar r σ K₁ c B τ ω ≤ stoppedPutPayoff x xbar r σ K₂ c B τ ω := by
    intro ω
    rw [stoppedPutPayoff_def, stoppedPutPayoff_def]
    cases h : min (τ ω) (drawdownTime x xbar r σ c B ω) with
    | top =>
      rw [stoppedValueReal_top _ (fun ω' ↦ min (τ ω') (drawdownTime x xbar r σ c B ω')) h,
        stoppedValueReal_top _ (fun ω' ↦ min (τ ω') (drawdownTime x xbar r σ c B ω')) h]
    | coe u =>
      rw [stoppedValueReal_coe _ (fun ω' ↦ min (τ ω') (drawdownTime x xbar r σ c B ω')) h,
        stoppedValueReal_coe _ (fun ω' ↦ min (τ ω') (drawdownTime x xbar r σ c B ω')) h]
      dsimp only [discountedPutPayoff_apply]
      exact mul_le_mul_of_nonneg_left
        (max_le_max_right 0 (sub_le_sub_right hK _)) (Real.exp_pos _).le
  have hint₁ := integrable_stoppedPutPayoff (P := P) x xbar hr hK₁ σ c
    (fun t ↦ (hB.adapted t).mono (ℱ.le t) le_rfl) hcont hτ.measurable'
  have hint₂ := integrable_stoppedPutPayoff (P := P) x xbar hr (hK₁.trans_le hK) σ c
    (fun t ↦ (hB.adapted t).mono (ℱ.le t) le_rfl) hcont hτ.measurable'
  exact (integral_mono hint₁ hint₂ hle).trans
    (valueFunction_ge_expectation ℱ B P hr (hK₁.trans_le hK) σ c x xbar hτ)

/-- Monotonicity of the optimal downward barrier $a^*$ in the strike price $K$:
$K_1 \le K_2 \implies a^*(K_1) \le a^*(K_2)$. -/
theorem optimalBarrier_mono_strike {r σ K₁ K₂ c : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hK₁ : 0 < K₁) (hc : 0 < c) (hK : K₁ ≤ K₂) :
    optimalBarrier r σ K₁ c ≤ optimalBarrier r σ K₂ c := by
  have h1 : 0 < Real.exp (optimalBarrier r σ K₁ c) := Real.exp_pos _
  have h2 : 0 < Real.exp (optimalBarrier r σ K₂ c) := Real.exp_pos _
  refine Real.exp_le_exp.mp ?_
  rw [exp_optimalBarrier_eq hr hσ hK₁ hc, exp_optimalBarrier_eq hr hσ (hK₁.trans_le hK) hc]
  exact mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (by
    have hnum : scaleGamma r σ * (Real.exp (scaleGamma r σ * c) - Real.exp c) > 0 :=
      mul_pos_of_neg_of_neg (scaleGamma_neg hr hσ)
        (sub_neg.mpr (Real.exp_lt_exp.mpr (by nlinarith [scaleGamma_neg hr hσ])))
    have hden : (1 - scaleGamma r σ) * Real.exp c > 0 :=
      mul_pos (one_sub_scaleGamma_pos hr hσ) (Real.exp_pos c)
    exact (div_pos hnum hden).le) _)

/-- Lipschitz continuity of the value function with respect to the strike price $K$:
$|V(x, \overline{x}; K_1) - V(x, \overline{x}; K_2)| \le |K_1 - K_2|$. -/
theorem valueFunction_lipschitz_strike {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K₁ K₂ c x xbar : ℝ} (hr : 0 < r) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    |valueFunction ℱ B P r σ K₁ c x xbar - valueFunction ℱ B P r σ K₂ c x xbar| ≤
      |K₁ - K₂| := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hstep : ∀ {A₁ A₂ : ℝ}, 0 < A₁ → A₁ ≤ A₂ →
      valueFunction ℱ B P r σ A₂ c x xbar ≤
        valueFunction ℱ B P r σ A₁ c x xbar + (A₂ - A₁) := by
    intro A₁ A₂ hA₁ hA
    refine valueFunction_le_of_forall ℱ B P hr (hA₁.trans_le hA) σ c x xbar
      (valueFunction ℱ B P r σ A₁ c x xbar + (A₂ - A₁)) fun τ hτ ↦ ?_
    have hpt : ∀ ω, stoppedPutPayoff x xbar r σ A₂ c B τ ω ≤
        stoppedPutPayoff x xbar r σ A₁ c B τ ω + (A₂ - A₁) := by
      intro ω
      rw [stoppedPutPayoff_def, stoppedPutPayoff_def]
      cases h : min (τ ω) (drawdownTime x xbar r σ c B ω) with
      | top =>
        rw [stoppedValueReal_top _ (fun ω' ↦ min (τ ω') (drawdownTime x xbar r σ c B ω')) h,
          stoppedValueReal_top _ (fun ω' ↦ min (τ ω') (drawdownTime x xbar r σ c B ω')) h]
        linarith
      | coe u =>
        rw [stoppedValueReal_coe _ (fun ω' ↦ min (τ ω') (drawdownTime x xbar r σ c B ω')) h,
          stoppedValueReal_coe _ (fun ω' ↦ min (τ ω') (drawdownTime x xbar r σ c B ω')) h]
        dsimp only [discountedPutPayoff_apply]
        have hexp_le : Real.exp (-r * (u : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [u.coe_nonneg])
        have hmax : max (A₂ - assetPrice x r σ B u ω) 0 ≤
            max (A₁ - assetPrice x r σ B u ω) 0 + (A₂ - A₁) :=
          max_le (by linarith [le_max_left (A₁ - assetPrice x r σ B u ω) 0])
            (by linarith [le_max_right (A₁ - assetPrice x r σ B u ω) 0])
        calc Real.exp (-r * (u : ℝ)) * max (A₂ - assetPrice x r σ B u ω) 0
            ≤ Real.exp (-r * (u : ℝ)) * (max (A₁ - assetPrice x r σ B u ω) 0 + (A₂ - A₁)) :=
              mul_le_mul_of_nonneg_left hmax (Real.exp_pos _).le
          _ = Real.exp (-r * (u : ℝ)) * max (A₁ - assetPrice x r σ B u ω) 0 +
                Real.exp (-r * (u : ℝ)) * (A₂ - A₁) := by ring
          _ ≤ Real.exp (-r * (u : ℝ)) * max (A₁ - assetPrice x r σ B u ω) 0 +
                1 * (A₂ - A₁) := by gcongr
          _ = Real.exp (-r * (u : ℝ)) * max (A₁ - assetPrice x r σ B u ω) 0 + (A₂ - A₁) := by ring
    have hint₁ := integrable_stoppedPutPayoff (P := P) x xbar hr hA₁ σ c
      (fun t ↦ (hB.adapted t).mono (ℱ.le t) le_rfl) hcont hτ.measurable'
    have hint₂ := integrable_stoppedPutPayoff (P := P) x xbar hr (hA₁.trans_le hA) σ c
      (fun t ↦ (hB.adapted t).mono (ℱ.le t) le_rfl) hcont hτ.measurable'
    calc ∫ ω, stoppedPutPayoff x xbar r σ A₂ c B τ ω ∂P
        ≤ ∫ ω, (stoppedPutPayoff x xbar r σ A₁ c B τ ω + (A₂ - A₁)) ∂P :=
          integral_mono hint₂ (hint₁.add (integrable_const _)) hpt
      _ = (∫ ω, stoppedPutPayoff x xbar r σ A₁ c B τ ω ∂P) + (A₂ - A₁) := by
          rw [integral_add hint₁ (integrable_const _), integral_const, probReal_univ,
            smul_eq_mul, one_mul]
      _ ≤ valueFunction ℱ B P r σ A₁ c x xbar + (A₂ - A₁) := by
          linarith [valueFunction_ge_expectation ℱ B P hr hA₁ σ c x xbar hτ]
  rcases le_total K₁ K₂ with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr (valueFunction_mono_strike hB hcont hr hK₁ hle)),
      abs_of_nonpos (sub_nonpos.mpr hle)]
    linarith [hstep hK₁ hle]
  · rw [abs_of_nonneg (sub_nonneg.mpr (valueFunction_mono_strike hB hcont hr hK₂ hle)),
      abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith [hstep hK₂ hle]

/-- Strict continuation at the Section 3 benchmark parameters
($r = 0.1, \sigma = 0.2, K = 100, c = \log(6/5), x = \log 95, \overline{x} = \log 100$). -/
theorem valueFunction_benchmark_strict_continuation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω)) :
    (Real.log 95, Real.log 100) ∉
      stoppingRegion ℱ B P (1 / 10) (1 / 5) 100 (Real.log (6 / 5)) ∧
    max (100 - Real.exp (Real.log 95)) 0 <
      valueFunction ℱ B P (1 / 10) (1 / 5) 100 (Real.log (6 / 5)) (Real.log 95) (Real.log 100) := by
  have hnot_mem : (Real.log 95, Real.log 100) ∉
      stoppingRegion ℱ B P (1 / 10) (1 / 5) 100 (Real.log (6 / 5)) := by
    intro hmem
    have hsub : (Real.log 95, Real.log 100) ∈
        stoppingRegion ℱ B P (1 / 10) (1 / 5) 100 (Real.log (6 / 5)) ∩ continuationDomain :=
      ⟨hmem, benchmark_log_95_le_log_100⟩
    rw [stoppingRegion_inter_continuationDomain hB hcont (by norm_num) (by norm_num) (by norm_num)
      (Real.log_pos (by norm_num))] at hsub
    have hle : Real.log 95 ≤
        optimalBoundaryFn (1 / 10) (1 / 5) 100 (Real.log (6 / 5)) (Real.log 100) := hsub.2
    rw [optimalBoundaryFn_def] at hle
    split_ifs at hle
    · rcases le_max_iff.mp hle with h1 | h2
      · linarith [benchmark_optimalBarrier_lt_log_95]
      · have : Real.log 95 + Real.log (6 / 5) ≤ Real.log 100 := by linarith
        rw [← Real.log_mul (by norm_num) (by norm_num),
          Real.log_le_log_iff (by norm_num) (by norm_num)] at this
        norm_num at this
    · linarith [Real.log_pos (show (1 : ℝ) < 6 / 5 by norm_num)]
  refine ⟨hnot_mem, lt_of_le_of_ne
    (valueFunction_ge_payoff ℱ hB (by norm_num) (by norm_num) _ _ _ _) ?_⟩
  intro heq
  exact hnot_mem heq.symm

/-! ### 4. Non-Vacuous Canonical Wiener-Space Instantiation -/

/-- Non-vacuous existence of a filtered probability space with continuous standard Brownian motion
on which `main_pricing_theorem` (`Theorem \ref{thm2}`) and strict benchmark continuation hold. -/
theorem exists_wiener_space_drawdown_option_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω),
      IsFilteredPreBrownianReal ℱ B P ∧
      (∀ ω, Continuous (B · ω)) ∧
      (∀ {r σ K c x xbar : ℝ}, 0 < r → 0 < σ → 0 < K → 0 < c → x ≤ xbar →
        valueFunction ℱ B P r σ K c x xbar = candidateValue r σ K c x xbar) ∧
      max (100 - Real.exp (Real.log 95)) 0 <
        valueFunction ℱ B P (1 / 10) (1 / 5) 100 (Real.log (6 / 5))
          (Real.log 95) (Real.log 100) := by
  let hB_meas : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let hB :=
    isPreBrownianReal_gluedWienerProcess_levyCiesielski.isFilteredPreBrownianReal_natural
      hB_meas
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance,
    Filtration.natural gluedWienerProcess hB_meas,
    gluedWienerProcess, levyCiesielskiStdMeasure, hB, continuous_gluedWienerProcess,
    fun hr hσ hK hc hxx ↦ (main_pricing_theorem hB continuous_gluedWienerProcess hr hσ hK hc hxx).1,
    (valueFunction_benchmark_strict_continuation hB continuous_gluedWienerProcess).2⟩

end VerificationAndMain

end Papers.arxiv_2509_00999
