module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. Felipe, M. Jaenada, P. Miranda, L. Pardo, "Robust tests for log-logistic models based on
minimum density power divergence estimators", arXiv:2503.14447 (v1),
https://arxiv.org/abs/2503.14447. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2503_14447.MDPDEEstimators
public import Papers.arxiv_2503_14447.RegularityEnvelopes

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.Distributions.LogLogistic.Moments

/-!
# Uniform Strong Law and Strong Consistency of MDPDEs and Restricted MDPDEs

This module establishes compact-set continuity of `llPopulationDPDObjective`, the almost-sure
uniform strong law of large numbers for `llEmpiricalDPDObjective`, and strong + in-probability
consistency of unconstrained joint MDPDEs, univariate scale/shape MDPDEs, and composite-null
restricted MDPDEs under general log-logistic data-generating distributions (covering both null and
fixed alternative hypotheses in Sections 2, 3, and 4.2 of
`TestWaldLL.tex`).

## Main declarations

- **Uniform SLLN & population continuity**: `continuousOn_llPopulationDPDObjective`,
  `ae_uniform_tendsto_llEmpiricalDPDObjective`, `ae_all_pos_of_hasLaw_logLogistic`.
- **Strong & in-probability consistency**: `ae_tendsto_mdpdeJoint_of_isEmpiricalMaximizerOn`,
  `ae_tendsto_mdpdeJointOn`, `tendsto_measureReal_norm_sub_ge_of_ae_tendsto`,
  `ae_tendsto_rmdpde_of_isEmpiricalMaximizerOn`, `ae_tendsto_rmdpdeOn`,
  `ae_tendsto_mdpdeAlpha_of_isEmpiricalMaximizerOn`, `ae_tendsto_mdpdeAlphaOn`,
  `ae_tendsto_mdpdeBeta_of_isEmpiricalMaximizerOn`, `ae_tendsto_mdpdeBetaOn`.

## Source correspondence

* `TestWaldLL.tex` (`arXiv:2503.14447v1`, Section 2, lines 153–215;
  Section 3, lines 444–531; Section 4.2, lines 902–915): strong and in-probability consistency of
  $\hat{\theta}_{n,\tau}$, $\hat{\alpha}_{n,\tau}$, $\hat{\beta}_{n,\tau}$, and
  $\tilde{\theta}_{n,\tau}$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_14447

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-- Almost surely all observations from a sequence of log-logistic random variables are strictly
positive. -/
theorem ae_all_pos_of_hasLaw_logLogistic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β : ℝ} {X : ℕ → Ω → ℝ}
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α β) P) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, 0 < X k ω :=
  ae_all_iff.mpr fun k ↦ by
    have hmap := ae_map_iff (p := fun x : ℝ ↦ 0 < x) (hX k).aemeasurable
      (measurableSet_lt measurable_const measurable_id)
    exact hmap.mp ((hX k).map_eq ▸ TauCeti.Probability.ae_mem_Ioi_logLogisticMeasure α β)

private lemma continuousOn_gamma_Ioi' : ContinuousOn Real.Gamma (Set.Ioi 0) :=
  fun x hx ↦ (Real.differentiableAt_Gamma fun m ↦ by
    linarith [mem_Ioi.mp hx, Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt

private lemma exists_enclosing_box_lip {αStar βStar τ : ℝ} (hαS : 0 < αStar) (hβS : 0 < βStar)
    (hτ : 0 ≤ τ) {K : Set (EuclideanSpace ℝ (Fin 2))} (hKne : K.Nonempty) (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < βStar + τ * (θ 1 - 1)) :
    ∃ env : ℝ → ℝ, Measurable env ∧ (∀ x, 0 ≤ env x) ∧
      Integrable env (TauCeti.Probability.logLogisticMeasure αStar βStar) ∧
      (0 < τ → ∀ x, ∀ θ₁ ∈ K, ∀ θ₂ ∈ K,
        |(if 0 < x then (TauCeti.Probability.logLogisticPDFReal (θ₁ 0) (θ₁ 1) x) ^ τ else 0) -
          (if 0 < x then (TauCeti.Probability.logLogisticPDFReal (θ₂ 0) (θ₂ 1) x) ^ τ else 0)| ≤
            env x * dist θ₁ θ₂) ∧
      (τ = 0 → ∀ x, ∀ θ₁ ∈ K, ∀ θ₂ ∈ K,
        |(if 0 < x then
            Real.log (TauCeti.Probability.logLogisticPDFReal (θ₁ 0) (θ₁ 1) x) else 0) -
          (if 0 < x then
            Real.log (TauCeti.Probability.logLogisticPDFReal (θ₂ 0) (θ₂ 1) x) else 0)| ≤
            env x * dist θ₁ θ₂) := by
  have := TauCeti.Probability.isProbabilityMeasure_logLogisticMeasure hαS hβS
  obtain ⟨p_a1, hp_a1K, ha1_min⟩ :=
    hK.exists_isMinOn hKne (PiLp.continuous_apply 2 _ 0).continuousOn
  obtain ⟨p_a2, hp_a2K, ha2_max⟩ :=
    hK.exists_isMaxOn hKne (PiLp.continuous_apply 2 _ 0).continuousOn
  obtain ⟨p_b1, hp_b1K, hb1_min⟩ :=
    hK.exists_isMinOn hKne (PiLp.continuous_apply 2 _ 1).continuousOn
  obtain ⟨p_b2, hp_b2K, hb2_max⟩ :=
    hK.exists_isMaxOn hKne (PiLp.continuous_apply 2 _ 1).continuousOn
  let a₁ := p_a1 0; let a₂ := p_a2 0; let b₁ := p_b1 1; let b₂ := p_b2 1
  have ha₁ : 0 < a₁ := (hKdom p_a1 hp_a1K).1
  have hb₁ : 0 < b₁ := (hKdom p_b1 hp_b1K).2.1
  have ha12 : a₁ ≤ a₂ := ha1_min hp_a2K
  have hb12 : b₁ ≤ b₂ := hb1_min hp_b2K
  have hcross1 : 0 < βStar + τ * (b₁ - 1) := (hKdom p_b1 hp_b1K).2.2.2
  let Box : Set (EuclideanSpace ℝ (Fin 2)) :=
    {θ | a₁ ≤ θ 0 ∧ θ 0 ≤ a₂ ∧ b₁ ≤ θ 1 ∧ θ 1 ≤ b₂}
  have hK_sub : K ⊆ Box := fun θ hθ ↦ ⟨ha1_min hθ, ha2_max hθ, hb1_min hθ, hb2_max hθ⟩
  have hBox_conv : Convex ℝ Box := by
    intro θ₁ h₁ θ₂ h₂ u v hu hv huv
    simp only [Box, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h₁ h₂ ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc a₁ = (u + v) * a₁ := by rw [huv, one_mul]
        _ ≤ u * θ₁ 0 + v * θ₂ 0 := by nlinarith [h₁.1, h₂.1]
    · calc u * θ₁ 0 + v * θ₂ 0 ≤ (u + v) * a₂ := by nlinarith [h₁.2.1, h₂.2.1]
        _ = a₂ := by rw [huv, one_mul]
    · calc b₁ = (u + v) * b₁ := by rw [huv, one_mul]
        _ ≤ u * θ₁ 1 + v * θ₂ 1 := by nlinarith [h₁.2.2.1, h₂.2.2.1]
    · calc u * θ₁ 1 + v * θ₂ 1 ≤ (u + v) * b₂ := by nlinarith [h₁.2.2.2, h₂.2.2.2]
        _ = b₂ := by rw [huv, one_mul]
  obtain ⟨C_u, hC_u, _, _, _, hlip_bd, _⟩ :=
    rawScoreDerivMat_box_lip (B := Box) ha₁ ha12 hb₁ hb12 hτ hBox_conv (fun _ h ↦ h)
  let C₁ := b₂ / min 1 a₁ ^ b₂; let C₂ := b₂ * max 1 a₂ ^ b₂; let q := τ * min 0 (b₁ - 1)
  let Mf : ℝ → ℝ := fun x ↦ C₁ ^ τ * x ^ q + C₂ ^ τ
  have hC₁_nn : 0 ≤ C₁ := div_nonneg (hb₁.trans_le hb12).le
    (Real.rpow_nonneg (lt_min one_pos ha₁).le _)
  have hC₂_nn : 0 ≤ C₂ := mul_nonneg (hb₁.trans_le hb12).le
    (Real.rpow_nonneg (lt_max_of_lt_left one_pos).le _)
  have hMf_nn : ∀ x > 0, 0 ≤ Mf x := fun x hx ↦
    add_nonneg (mul_nonneg (Real.rpow_nonneg hC₁_nn τ) (Real.rpow_nonneg hx.le q))
      (Real.rpow_nonneg hC₂_nn τ)
  have hq_abs : |q| < βStar := by
    change |τ * min 0 (b₁ - 1)| < βStar
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hτ (min_le_left _ _))]
    rcases le_or_gt 0 (b₁ - 1) with h1 | h1
    · rw [min_eq_left h1]; linarith
    · rw [min_eq_right h1.le]; linarith
  have h1_int := (TauCeti.Probability.integrable_rpow_logLogisticMeasure_iff hαS hβS q).mpr hq_abs
  have hlog1 := integrable_abs_log_pow_mul_rpow_logLogisticMeasure hαS hβS hq_abs 1
  have hlog0 := integrable_abs_log_pow_mul_rpow_logLogisticMeasure hαS hβS
    (q := 0) (by simpa using hβS) 1
  let c₀ := max (2 * C_u) (2 * τ * C_u)
  have hc₀ : 0 ≤ c₀ := le_trans (by positivity) (le_max_left _ _)
  let env : ℝ → ℝ := fun x ↦ if 0 < x then c₀ * (1 + |Real.log x|) * (Mf x + 1) else 0
  have henv_meas : Measurable env :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) measurable_const
  have henv_nn : ∀ x, 0 ≤ env x := fun x ↦ by
    dsimp only [env]; split_ifs with hx
    · have := hMf_nn x hx; positivity
    · exact le_rfl
  have henv_int : Integrable env (TauCeti.Probability.logLogisticMeasure αStar βStar) := by
    have hbase : Integrable (fun x : ℝ ↦
        c₀ * (C₁ ^ τ * x ^ q + C₁ ^ τ * (|Real.log x| ^ 1 * x ^ q) +
          (C₂ ^ τ + 1) + (C₂ ^ τ + 1) * (|Real.log x| ^ 1 * x ^ (0 : ℝ))))
        (TauCeti.Probability.logLogisticMeasure αStar βStar) :=
      (((h1_int.const_mul (C₁ ^ τ)).add (hlog1.const_mul (C₁ ^ τ))).add (integrable_const _) |>.add
        (hlog0.const_mul (C₂ ^ τ + 1))).const_mul c₀
    refine hbase.congr ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioi_logLogisticMeasure αStar βStar] with x hx
    have hx0 : 0 < x := hx
    dsimp only [env, Mf]; rw [ite_eq_left hx0, pow_one, Real.rpow_zero]; ring
  refine ⟨env, henv_meas, henv_nn, henv_int, fun _ x θ₁ h₁ θ₂ h₂ ↦ ?_, fun _ x θ₁ h₁ θ₂ h₂ ↦ ?_⟩
  · by_cases hx : 0 < x
    · dsimp only [env]; rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hx]
      have hle : 2 * τ * C_u * (1 + |Real.log x|) * Mf x ≤
          c₀ * (1 + |Real.log x|) * (Mf x + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
          (le_add_of_nonneg_right zero_le_one) (hMf_nn x hx) (by positivity)
      exact (hlip_bd x hx θ₁ (hK_sub h₁) θ₂ (hK_sub h₂)).2.trans
        (mul_le_mul_of_nonneg_right hle dist_nonneg)
    · rw [ite_eq_right hx, ite_eq_right hx, sub_self, abs_zero]
      exact mul_nonneg (henv_nn x) dist_nonneg
  · by_cases hx : 0 < x
    · dsimp only [env]; rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hx]
      have hle : 2 * C_u * (1 + |Real.log x|) ≤ c₀ * (1 + |Real.log x|) * (Mf x + 1) :=
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
          (le_mul_of_one_le_right (by positivity) (by linarith [hMf_nn x hx]))
      exact (hlip_bd x hx θ₁ (hK_sub h₁) θ₂ (hK_sub h₂)).1.trans
        (mul_le_mul_of_nonneg_right hle dist_nonneg)
    · rw [ite_eq_right hx, ite_eq_right hx, sub_self, abs_zero]
      exact mul_nonneg (henv_nn x) dist_nonneg

/-- Continuity of `θ ↦ llPopulationDPDObjective τ αStar βStar (θ 0) (θ 1)` on any compact subset `K`
satisfying the standing positivity and cross-moment conditions. -/
theorem continuousOn_llPopulationDPDObjective {αStar βStar τ : ℝ} (hαS : 0 < αStar)
    (hβS : 0 < βStar) (hτ : 0 ≤ τ) {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < βStar + τ * (θ 1 - 1)) :
    ContinuousOn
      (fun θ : EuclideanSpace ℝ (Fin 2) ↦
        llPopulationDPDObjective τ αStar βStar (θ 0) (θ 1)) K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact continuousOn_empty _
  obtain ⟨env, _, henv_nn, henv_int, hlip_pos, hlip_zero⟩ :=
    exists_enclosing_box_lip hαS hβS hτ hKne hK hKdom
  let μS := TauCeti.Probability.logLogisticMeasure αStar βStar
  let L_env : ℝ := ∫ x, env x ∂μS
  have hL_nn : 0 ≤ L_env := integral_nonneg henv_nn
  rcases hτ.eq_or_lt with rfl | hτpos
  · rw [Metric.continuousOn_iff]; intro θ₁ h₁ ε hε
    refine ⟨ε / (L_env + 1), div_pos hε (by linarith), fun θ₂ h₂ hdist ↦ ?_⟩
    have hint1 := integrable_log_logLogisticPDFReal_logLogisticMeasure hαS hβS
      (hKdom θ₁ h₁).1 (hKdom θ₁ h₁).2.1
    have hint2 := integrable_log_logLogisticPDFReal_logLogisticMeasure hαS hβS
      (hKdom θ₂ h₂).1 (hKdom θ₂ h₂).2.1
    rw [Real.dist_eq, llPopulationDPDObjective_zero_eq_integral,
      llPopulationDPDObjective_zero_eq_integral, ← integral_sub hint2 hint1]
    have hbd : |∫ x, (Real.log (TauCeti.Probability.logLogisticPDFReal (θ₂ 0) (θ₂ 1) x) -
        Real.log (TauCeti.Probability.logLogisticPDFReal (θ₁ 0) (θ₁ 1) x)) ∂μS| ≤
        L_env * dist θ₂ θ₁ := by
      refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
        ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (henv_int.mul_const _) ?_
          |>.trans_eq (integral_mul_const _ _)))
      filter_upwards [TauCeti.Probability.ae_mem_Ioi_logLogisticMeasure αStar βStar] with x hx
      have hx0 : 0 < x := hx
      have h := hlip_zero rfl x θ₂ h₂ θ₁ h₁
      rwa [ite_eq_left hx0, ite_eq_left hx0, ← Real.norm_eq_abs] at h
    calc _ ≤ L_env * dist θ₂ θ₁ := hbd
      _ ≤ (L_env + 1) * dist θ₂ θ₁ := by gcongr; linarith
      _ < (L_env + 1) * (ε / (L_env + 1)) := by gcongr
      _ = ε := mul_div_cancel₀ ε (by linarith)
  · have hint_cont : ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 2) ↦
        ∫ x, (TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x) ^ τ ∂μS) K := by
      rw [Metric.continuousOn_iff]; intro θ₁ h₁ ε hε
      refine ⟨ε / (L_env + 1), div_pos hε (by linarith), fun θ₂ h₂ hdist ↦ ?_⟩
      have hint1 := integrable_logLogisticPDFReal_rpow_logLogisticMeasure hαS hβS
        (hKdom θ₁ h₁).1 (hKdom θ₁ h₁).2.1 hτpos.le (hKdom θ₁ h₁).2.2.2
      have hint2 := integrable_logLogisticPDFReal_rpow_logLogisticMeasure hαS hβS
        (hKdom θ₂ h₂).1 (hKdom θ₂ h₂).2.1 hτpos.le (hKdom θ₂ h₂).2.2.2
      rw [Real.dist_eq, ← integral_sub hint2 hint1]
      have hbd : |∫ x, ((TauCeti.Probability.logLogisticPDFReal (θ₂ 0) (θ₂ 1) x) ^ τ -
          (TauCeti.Probability.logLogisticPDFReal (θ₁ 0) (θ₁ 1) x) ^ τ) ∂μS| ≤
          L_env * dist θ₂ θ₁ := by
        refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
          ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (henv_int.mul_const _) ?_
            |>.trans_eq (integral_mul_const _ _)))
        filter_upwards [TauCeti.Probability.ae_mem_Ioi_logLogisticMeasure αStar βStar] with x hx
        have hx0 : 0 < x := hx
        have h := hlip_pos hτpos x θ₂ h₂ θ₁ h₁
        rwa [ite_eq_left hx0, ite_eq_left hx0, ← Real.norm_eq_abs] at h
      calc _ ≤ L_env * dist θ₂ θ₁ := hbd
        _ ≤ (L_env + 1) * dist θ₂ θ₁ := by gcongr; linarith
        _ < (L_env + 1) * (ε / (L_env + 1)) := by gcongr
        _ = ε := mul_div_cancel₀ ε (by linarith)
    have hc0 : ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) K :=
      (PiLp.continuous_apply 2 _ 0).continuousOn
    have hc1 : ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1) K :=
      (PiLp.continuous_apply 2 _ 1).continuousOn
    have hP : ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 2) ↦ llBetaP (θ 1) τ) K := by
      simp only [llBetaP_def]
      exact (((hc1.mul continuousOn_const).add continuousOn_const).add hc1).div hc1
        fun θ hθ ↦ (hKdom θ hθ).2.1.ne'
    have hQ : ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 2) ↦ llBetaQ (θ 1) τ) K := by
      simp only [llBetaQ_def]
      exact (((hc1.mul continuousOn_const).sub continuousOn_const).add hc1).div hc1
        fun θ hθ ↦ (hKdom θ hθ).2.1.ne'
    have hbeta : ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 2) ↦
        ProbabilityTheory.beta (llBetaP (θ 1) τ) (llBetaQ (θ 1) τ)) K := by
      have hdiv : ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 2) ↦
          Real.Gamma (llBetaP (θ 1) τ) * Real.Gamma (llBetaQ (θ 1) τ) /
            Real.Gamma (llBetaP (θ 1) τ + llBetaQ (θ 1) τ)) K :=
        ((continuousOn_gamma_Ioi'.comp hP fun θ hθ ↦ llBetaP_pos (hKdom θ hθ).2.1 hτpos.le).mul
          (continuousOn_gamma_Ioi'.comp hQ fun θ hθ ↦ llBetaQ_pos (hKdom θ hθ).2.1
            (hKdom θ hθ).2.2.1)).div
          (continuousOn_gamma_Ioi'.comp (hP.add hQ) fun θ hθ ↦
            add_pos (llBetaP_pos (hKdom θ hθ).2.1 hτpos.le)
              (llBetaQ_pos (hKdom θ hθ).2.1 (hKdom θ hθ).2.2.1))
          fun θ hθ ↦ (Real.Gamma_pos_of_pos
            (add_pos (llBetaP_pos (hKdom θ hθ).2.1 hτpos.le)
              (llBetaQ_pos (hKdom θ hθ).2.1 (hKdom θ hθ).2.2.1))).ne'
      simpa [ProbabilityTheory.beta] using hdiv
    have hpen : ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 2) ↦
        (θ 1 / θ 0) ^ τ * ProbabilityTheory.beta (llBetaP (θ 1) τ) (llBetaQ (θ 1) τ)) K :=
      ((hc1.div hc0 fun θ hθ ↦ (hKdom θ hθ).1.ne').rpow_const fun θ hθ ↦
        Or.inl (div_pos (hKdom θ hθ).2.1 (hKdom θ hθ).1).ne').mul hbeta
    exact (((continuousOn_const.mul hint_cont).sub hpen).sub continuousOn_const).congr
      fun θ hθ ↦ llPopulationDPDObjective_eq_integral αStar βStar
        (hKdom θ hθ).1 (hKdom θ hθ).2.1 hτpos (hKdom θ hθ).2.2.1

/-- **Almost-Sure Uniform Strong Law of Large Numbers for `llEmpiricalDPDObjective`**:
for i.i.d. observations `X k ~ logLogisticMeasure αStar βStar` and any compact parameter set `K`
satisfying the positivity and cross-moment conditions, `llEmpiricalDPDObjective` converges almost
surely uniformly on `K` to `llPopulationDPDObjective`. -/
theorem ae_uniform_tendsto_llEmpiricalDPDObjective {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {αStar βStar τ : ℝ}
    (hαS : 0 < αStar) (hβS : 0 < βStar) (hτ : 0 ≤ τ)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < βStar + τ * (θ 1 - 1))
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure αStar βStar) P) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ θ ∈ K,
      |llEmpiricalDPDObjective τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω) -
        llPopulationDPDObjective τ αStar βStar (θ 0) (θ 1)| < ε := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact Eventually.of_forall fun _ _ _ ↦ Eventually.of_forall fun _ θ hθ ↦ False.elim hθ
  obtain ⟨env, henv_meas, henv_nn, henv_int, hlip_pos, hlip_zero⟩ :=
    exists_enclosing_box_lip hαS hβS hτ hKne hK hKdom
  have hae_pos := ae_all_pos_of_hasLaw_logLogistic hX
  have hpair : Pairwise fun i j ↦ IndepFun (X i) (X j) P :=
    fun i j hij ↦ hindep.indepFun hij
  have hident : ∀ k, IdentDistrib (X k) (X 0) P P := fun k ↦ (hX k).identDistrib (hX 0)
  have henv_P : Integrable (fun ω ↦ env (X 0 ω)) P := (hX 0).integrable_comp henv_int
  rcases hτ.eq_or_lt with rfl | hτpos
  · let f0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun x θ ↦
      if 0 < x then Real.log (TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x) else 0
    have hf0_meas : ∀ θ ∈ K, Measurable (fun x ↦ f0 x θ) := fun θ _ ↦
      Measurable.ite (measurableSet_lt measurable_const measurable_id)
        (TauCeti.Probability.measurable_logLogisticPDFReal (θ 0) (θ 1)).log measurable_const
    have hf0_int : ∀ θ ∈ K, Integrable (fun ω ↦ f0 (X 0 ω) θ) P := fun θ hθ ↦ by
      have hm := integrable_log_logLogisticPDFReal_logLogisticMeasure hαS hβS
        (hKdom θ hθ).1 (hKdom θ hθ).2.1
      have hm' : Integrable (fun x ↦ f0 x θ)
          (TauCeti.Probability.logLogisticMeasure αStar βStar) := by
        refine hm.congr ?_
        filter_upwards [TauCeti.Probability.ae_mem_Ioi_logLogisticMeasure αStar βStar] with x hx
        have hx0 : 0 < x := hx; simp [f0, hx0]
      exact (hX 0).integrable_comp hm'
    have hslln := ae_uniform_tendsto_sampleAvgCriterion_of_iid hK hpair hident henv_nn
      (hlip_zero rfl) hf0_meas henv_meas hf0_int henv_P
    filter_upwards [hslln, hae_pos] with ω hω hpos ε hε
    filter_upwards [hω ε hε, eventually_gt_atTop 0] with n hn hn_pos θ hθ
    have hexp : ∫ ω', f0 (X 0 ω') θ ∂P = llPopulationDPDObjective 0 αStar βStar (θ 0) (θ 1) := by
      rw [← Function.comp_def (fun x ↦ f0 x θ) (X 0),
        (hX 0).integral_comp (hf0_meas θ hθ).aestronglyMeasurable,
        llPopulationDPDObjective_zero_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.Probability.ae_mem_Ioi_logLogisticMeasure αStar βStar] with x hx
      have hx0 : 0 < x := hx; simp [f0, hx0]
    have havg : sampleAvgCriterion (fun k ω' p ↦ f0 (X k ω') p) n ω θ =
        llEmpiricalDPDObjective 0 (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω) := by
      rw [llEmpiricalDPDObjective_zero_eq_empiricalDPDObjective (hKdom θ hθ).1 (hKdom θ hθ).2.1
        (fun i ↦ hpos i), empiricalDPDObjective_zero, sampleAvgCriterion_def, one_div,
        ← Fin.sum_univ_eq_sum_range]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [f0, hpos i]
    simpa only [← havg, ← hexp] using hn θ hθ
  · let fτ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun x θ ↦
      if 0 < x then (TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x) ^ τ else 0
    have hfτ_meas : ∀ θ ∈ K, Measurable (fun x ↦ fτ x θ) := fun θ _ ↦
      Measurable.ite (measurableSet_lt measurable_const measurable_id)
        ((TauCeti.Probability.measurable_logLogisticPDFReal (θ 0) (θ 1)).pow_const τ)
        measurable_const
    have hfτ_int : ∀ θ ∈ K, Integrable (fun ω ↦ fτ (X 0 ω) θ) P := fun θ hθ ↦ by
      have hm := integrable_logLogisticPDFReal_rpow_logLogisticMeasure hαS hβS
        (hKdom θ hθ).1 (hKdom θ hθ).2.1 hτpos.le (hKdom θ hθ).2.2.2
      have hm' : Integrable (fun x ↦ fτ x θ)
          (TauCeti.Probability.logLogisticMeasure αStar βStar) := by
        refine hm.congr ?_
        filter_upwards [TauCeti.Probability.ae_mem_Ioi_logLogisticMeasure αStar βStar] with x hx
        have hx0 : 0 < x := hx; simp [fτ, hx0]
      exact (hX 0).integrable_comp hm'
    have hslln := ae_uniform_tendsto_sampleAvgCriterion_of_iid hK hpair hident henv_nn
      (hlip_pos hτpos) hfτ_meas henv_meas hfτ_int henv_P
    have hc_pos : 0 < 1 + 1 / τ := by positivity
    filter_upwards [hslln, hae_pos] with ω hω hpos ε hε
    filter_upwards [hω (ε / (1 + 1 / τ)) (div_pos hε hc_pos), eventually_gt_atTop 0]
      with n hn hn_pos θ hθ
    have hexp : ∫ ω', fτ (X 0 ω') θ ∂P =
        ∫ x, (TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x) ^ τ
          ∂(TauCeti.Probability.logLogisticMeasure αStar βStar) := by
      rw [← Function.comp_def (fun x ↦ fτ x θ) (X 0),
        (hX 0).integral_comp (hfτ_meas θ hθ).aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.Probability.ae_mem_Ioi_logLogisticMeasure αStar βStar] with x hx
      have hx0 : 0 < x := hx; simp [fτ, hx0]
    have hdiff : llEmpiricalDPDObjective τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω) -
        llPopulationDPDObjective τ αStar βStar (θ 0) (θ 1) =
        (1 + 1 / τ) * (sampleAvgCriterion (fun k ω' p ↦ fτ (X k ω') p) n ω θ -
          ∫ ω', fτ (X 0 ω') θ ∂P) := by
      rw [llEmpiricalDPDObjective_eq_empiricalDPDObjective hn_pos (hKdom θ hθ).1 (hKdom θ hθ).2.1
        hτpos (hKdom θ hθ).2.2.1 (fun i ↦ hpos i),
        empiricalDPDObjective_pos _ _ hτpos,
        integral_logLogisticPDFReal_rpow_one_add (hKdom θ hθ).1 (hKdom θ hθ).2.1 hτpos.le
          (hKdom θ hθ).2.2.1,
        llPopulationDPDObjective_eq_integral αStar βStar (hKdom θ hθ).1 (hKdom θ hθ).2.1 hτpos
          (hKdom θ hθ).2.2.1,
        hexp, sampleAvgCriterion_def, one_div, ← Fin.sum_univ_eq_sum_range]
      have hsum : (∑ i : Fin n, fτ (X (i : ℕ) ω) θ) =
          ∑ i : Fin n, (TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) (X (i : ℕ) ω)) ^ τ :=
        Finset.sum_congr rfl fun i _ ↦ by simp [fτ, hpos i]
      rw [hsum]; ring
    rw [hdiff, abs_mul, abs_of_pos hc_pos]
    calc (1 + 1 / τ) * |sampleAvgCriterion (fun k ω' p ↦ fτ (X k ω') p) n ω θ -
          ∫ ω', fτ (X 0 ω') θ ∂P|
        < (1 + 1 / τ) * (ε / (1 + 1 / τ)) := mul_lt_mul_of_pos_left (hn θ hθ) hc_pos
      _ = ε := mul_div_cancel₀ ε hc_pos.ne'

/-- **Strong consistency of any compact-domain joint MDPDE** under true log-logistic parameter
`(αStar, βStar)` with `!₂[αStar, βStar] ∈ K`. -/
theorem ae_tendsto_mdpdeJoint_of_isEmpiricalMaximizerOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {αStar βStar τ : ℝ}
    (hαS : 0 < αStar) (hβS : 0 < βStar) (hτ : 0 ≤ τ)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < βStar + τ * (θ 1 - 1))
    (hmemS : (!₂[αStar, βStar] : EuclideanSpace ℝ (Fin 2)) ∈ K)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure αStar βStar) P)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn K
        (fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
        (θ_hat n ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ θ_hat n ω) atTop (𝓝 !₂[αStar, βStar]) := by
  have hQ_cont := continuousOn_llPopulationDPDObjective hαS hβS hτ hK hKdom
  have hmomS : dpdMomentCondition βStar τ := by simpa using (hKdom _ hmemS).2.2.1
  have hident : IsKLIdentifiableOn K
      (fun θ : EuclideanSpace ℝ (Fin 2) ↦ llPopulationDPDObjective τ αStar βStar (θ 0) (θ 1))
      !₂[αStar, βStar] := by
    refine ⟨hmemS, fun θ hθ hne ↦ ?_⟩
    have hne_pair : (θ 0, θ 1) ≠ (αStar, βStar) := fun hp ↦ hne (by
      ext i; fin_cases i
      · exact (Prod.mk.inj hp).1
      · exact (Prod.mk.inj hp).2)
    simpa using llPopulationDPDObjective_lt_self hαS hβS (hKdom θ hθ).1 (hKdom θ hθ).2.1 hτ hmomS
      (hKdom θ hθ).2.2.1 (hKdom θ hθ).2.2.2 hne_pair
  exact ae_tendsto_of_ae_uniform_tendsto_of_isEmpiricalMaximizerOn hK hQ_cont hident
    (ae_uniform_tendsto_llEmpiricalDPDObjective hαS hβS hτ hK hKdom hindep hX) hmax

/-- **Strong consistency of the concrete Borel-measurable joint MDPDE `mdpdeJointOn`**. -/
theorem ae_tendsto_mdpdeJointOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {αStar βStar τ : ℝ}
    (hαS : 0 < αStar) (hβS : 0 < βStar) (hτ : 0 ≤ τ)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < βStar + τ * (θ 1 - 1))
    (hmemS : (!₂[αStar, βStar] : EuclideanSpace ℝ (Fin 2)) ∈ K)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure αStar βStar) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ mdpdeJointOn τ K (fun i : Fin n ↦ X (i : ℕ) ω))
      atTop (𝓝 !₂[αStar, βStar]) := by
  refine ae_tendsto_mdpdeJoint_of_isEmpiricalMaximizerOn hαS hβS hτ hK hKdom hmemS hindep hX ?_
  filter_upwards [ae_all_pos_of_hasLaw_logLogistic hX] with ω hpos
  exact Eventually.of_forall fun n ↦ isEmpiricalMaximizerOn_mdpdeJointOn hτ ⟨_, hmemS⟩ hK
    (fun θ hθ ↦ ⟨(hKdom θ hθ).1, (hKdom θ hθ).2.1, (hKdom θ hθ).2.2.1⟩) (fun i ↦ hpos i)

/-- Bridge from almost-sure convergence of a.e.-measurable normed-space estimators to convergence
in `P.real`-probability. -/
theorem tendsto_measureReal_norm_sub_ge_of_ae_tendsto {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [SeminormedAddCommGroup E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {θ_hat : ℕ → Ω → E} {θStar : E} (hmeas : ∀ n, AEMeasurable (θ_hat n) P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ θ_hat n ω) atTop (𝓝 θStar))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ε ≤ ‖θ_hat n ω - θStar‖}) atTop (𝓝 0) :=
  tendstoInMeasure_iff_measureReal_norm.mp
    (tendstoInMeasure_of_tendsto_ae (fun n ↦ (hmeas n).aestronglyMeasurable) hae) ε hε

/-- **Strong consistency of any composite-null restricted MDPDE** on `K ∩ {θ | m θ = 0}` under the
null hypothesis `m !₂[α₀, β₀] = 0`. -/
theorem ae_tendsto_rmdpde_of_isEmpiricalMaximizerOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α₀ β₀ τ : ℝ} {r : ℕ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)} (hm_cont : ContinuousOn m K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hmem₀ : (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) ∈ K)
    (hnull : m !₂[α₀, β₀] = 0)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {θ_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn (K ∩ {θ | m θ = 0})
        (fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
        (θ_tilde n ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ θ_tilde n ω) atTop (𝓝 !₂[α₀, β₀]) :=
  ae_tendsto_mdpdeJoint_of_isEmpiricalMaximizerOn hα₀ hβ₀ hτ
    (isCompact_inter_eq_on_compact hK hm_cont 0) (fun θ hθ ↦ hKdom θ hθ.1) ⟨hmem₀, hnull⟩
    hindep hX hmax

/-- **Strong consistency of the concrete Borel-measurable RMDPDE `rmdpdeOn`** under `m θ₀ = 0`. -/
theorem ae_tendsto_rmdpdeOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α₀ β₀ τ : ℝ} {r : ℕ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)} (hm_cont : ContinuousOn m K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hmem₀ : (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) ∈ K) (hnull : m !₂[α₀, β₀] = 0)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ rmdpdeOn τ K m (fun i : Fin n ↦ X (i : ℕ) ω))
      atTop (𝓝 !₂[α₀, β₀]) := by
  refine ae_tendsto_rmdpde_of_isEmpiricalMaximizerOn hα₀ hβ₀ hτ hK hm_cont hKdom hmem₀ hnull
    hindep hX ?_
  filter_upwards [ae_all_pos_of_hasLaw_logLogistic hX] with ω hpos
  exact Eventually.of_forall fun n ↦ isEmpiricalMaximizerOn_rmdpdeOn hτ ⟨_, hmem₀, hnull⟩ hK
    hm_cont (fun θ hθ ↦ ⟨(hKdom θ hθ).1, (hKdom θ hθ).2.1, (hKdom θ hθ).2.2.1⟩) (fun i ↦ hpos i)

/-- **Strong consistency of any 1D scale MDPDE** (with known shape `β₀`) under true log-logistic
parameter `(αStar, β₀)` with `αStar ∈ Kα`. -/
theorem ae_tendsto_mdpdeAlpha_of_isEmpiricalMaximizerOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {αStar β₀ τ : ℝ}
    (hαS : 0 < αStar) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ τ)
    {Kα : Set ℝ} (hK : IsCompact Kα) (hKpos : Kα ⊆ Set.Ioi 0) (hmemS : αStar ∈ Kα)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure αStar β₀) P)
    {α_hat : ℕ → Ω → ℝ}
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn Kα
        (fun α ↦ llEmpiricalDPDObjective τ α β₀ (fun i : Fin n ↦ X (i : ℕ) ω))
        (α_hat n ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ α_hat n ω) atTop (𝓝 αStar) := by
  let emb : ℝ → EuclideanSpace ℝ (Fin 2) := fun α ↦ !₂[α, β₀]
  have hemb_cont : Continuous emb := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i; exacts [continuous_id, continuous_const])
  have hcross : 0 < β₀ + τ * (β₀ - 1) := by
    have : β₀ * (1 + τ - τ / β₀) = β₀ + τ * (β₀ - 1) := by field_simp [hβ₀.ne']; ring
    linarith [mul_pos hβ₀ ((dpdMomentCondition_iff β₀ τ).mp hmom)]
  have h2 := ae_tendsto_mdpdeJoint_of_isEmpiricalMaximizerOn (K := emb '' Kα)
    (θ_hat := fun n ω ↦ emb (α_hat n ω)) hαS hβ₀ hτ (hK.image hemb_cont)
    (fun _ ⟨α, hα, h⟩ ↦ by subst h; exact ⟨hKpos hα, hβ₀, hmom, hcross⟩)
    (mem_image_of_mem emb hmemS) hindep hX (by
      filter_upwards [hmax] with ω hω
      refine hω.mono fun n hn ↦ ⟨mem_image_of_mem emb hn.1, ?_⟩
      rintro _ ⟨α, hα, rfl⟩; exact hn.2 α hα)
  filter_upwards [h2] with ω hω
  simpa [emb, Function.comp_def] using
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).tendsto !₂[αStar, β₀]).comp hω

/-- **Strong consistency of the concrete 1D scale MDPDE `mdpdeAlphaOn`**. -/
theorem ae_tendsto_mdpdeAlphaOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {αStar β₀ τ : ℝ}
    (hαS : 0 < αStar) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ τ)
    {Kα : Set ℝ} (hK : IsCompact Kα) (hKpos : Kα ⊆ Set.Ioi 0) (hmemS : αStar ∈ Kα)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure αStar β₀) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ mdpdeAlphaOn τ β₀ Kα (fun i : Fin n ↦ X (i : ℕ) ω))
      atTop (𝓝 αStar) := by
  refine ae_tendsto_mdpdeAlpha_of_isEmpiricalMaximizerOn hαS hβ₀ hτ hmom hK hKpos hmemS hindep hX ?_
  filter_upwards [ae_all_pos_of_hasLaw_logLogistic hX] with ω hpos
  exact Eventually.of_forall fun n ↦
    isEmpiricalMaximizerOn_mdpdeAlphaOn hβ₀ hτ hmom ⟨_, hmemS⟩ hK hKpos (fun i ↦ hpos i)

/-- **Strong consistency of any 1D shape MDPDE** (with known scale `α₀`) under true log-logistic
parameter `(α₀, βStar)` with `βStar ∈ Kβ`. -/
theorem ae_tendsto_mdpdeBeta_of_isEmpiricalMaximizerOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α₀ βStar τ : ℝ}
    (hα₀ : 0 < α₀) (hβS : 0 < βStar) (hτ : 0 ≤ τ)
    {Kβ : Set ℝ} (hK : IsCompact Kβ)
    (hKdom : ∀ β ∈ Kβ, 0 < β ∧ dpdMomentCondition β τ ∧ 0 < βStar + τ * (β - 1))
    (hmemS : βStar ∈ Kβ)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ βStar) P)
    {β_hat : ℕ → Ω → ℝ}
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn Kβ
        (fun β ↦ llEmpiricalDPDObjective τ α₀ β (fun i : Fin n ↦ X (i : ℕ) ω))
        (β_hat n ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ β_hat n ω) atTop (𝓝 βStar) := by
  let emb : ℝ → EuclideanSpace ℝ (Fin 2) := fun β ↦ !₂[α₀, β]
  have hemb_cont : Continuous emb := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i; exacts [continuous_const, continuous_id])
  have h2 := ae_tendsto_mdpdeJoint_of_isEmpiricalMaximizerOn (K := emb '' Kβ)
    (θ_hat := fun n ω ↦ emb (β_hat n ω)) hα₀ hβS hτ (hK.image hemb_cont)
    (fun _ ⟨β, hβ, h⟩ ↦ by
      subst h; exact ⟨hα₀, (hKdom β hβ).1, (hKdom β hβ).2.1, (hKdom β hβ).2.2⟩)
    (mem_image_of_mem emb hmemS) hindep hX (by
      filter_upwards [hmax] with ω hω
      refine hω.mono fun n hn ↦ ⟨mem_image_of_mem emb hn.1, ?_⟩
      rintro _ ⟨β, hβ, rfl⟩; exact hn.2 β hβ)
  filter_upwards [h2] with ω hω
  simpa [emb, Function.comp_def] using
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).tendsto !₂[α₀, βStar]).comp hω

/-- **Strong consistency of the concrete 1D shape MDPDE `mdpdeBetaOn`**. -/
theorem ae_tendsto_mdpdeBetaOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α₀ βStar τ : ℝ}
    (hα₀ : 0 < α₀) (hβS : 0 < βStar) (hτ : 0 ≤ τ)
    {Kβ : Set ℝ} (hK : IsCompact Kβ)
    (hKdom : ∀ β ∈ Kβ, 0 < β ∧ dpdMomentCondition β τ ∧ 0 < βStar + τ * (β - 1))
    (hmemS : βStar ∈ Kβ)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ βStar) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ mdpdeBetaOn τ α₀ Kβ (fun i : Fin n ↦ X (i : ℕ) ω))
      atTop (𝓝 βStar) := by
  refine ae_tendsto_mdpdeBeta_of_isEmpiricalMaximizerOn hα₀ hβS hτ hK hKdom hmemS hindep hX ?_
  filter_upwards [ae_all_pos_of_hasLaw_logLogistic hX] with ω hpos
  exact Eventually.of_forall fun n ↦ isEmpiricalMaximizerOn_mdpdeBetaOn hα₀ hτ ⟨_, hmemS⟩ hK
    (fun β hβ ↦ ⟨(hKdom β hβ).1, (hKdom β hβ).2.1⟩) (fun i ↦ hpos i)

end Papers.arxiv_2503_14447

end
