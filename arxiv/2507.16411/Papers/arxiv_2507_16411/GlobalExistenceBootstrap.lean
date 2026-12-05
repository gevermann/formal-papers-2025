module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zineb Sabbagh, Ahmad Z. Fino, Mokhtar
   Kirane, "The Fujita exponent for a heat equation with mixed local and nonlocal nonlinearities
   on the Heisenberg group", arXiv:2507.16411, https://arxiv.org/abs/2507.16411. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_16411/README.md.
-/

public import Papers.arxiv_2507_16411.KatoBootstrap

import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Balanced Global Small-Data Existence and Kato-Bootstrap Integration

Combines the weighted Kato contraction (`KatoOperator`), local maximal solution persistence
(`LocalExistence`), and the regularity bootstrap `exists_c0_mildSolution_of_kato_bound`
(`KatoBootstrap`) to prove global-in-time existence, uniqueness, and $L^{q_{\mathrm{sc}}}$ /
weighted-$L^q$ persistence on the balanced line $p_2 = \tilde{p}_2(\gamma, p_1)$ requiring only
smallness of $\|u_0\|_{L^{q_{\mathrm{sc}}}}$ (`arXiv:2507.16411`, Section 3 `\label{sec3}` and
Remark 1.1(a), (c)).

## Main declarations

* `Papers.arxiv_2507_16411.global_existence_balanced_kato_general`: global balanced existence and
  weighted $L^q$ / $L^{q_{\mathrm{sc}}}$ bounds given `kp : KatoParams n γ p₁` and `δ ≤ δ_max`.
* `Papers.arxiv_2507_16411.global_existence_balanced_general`: Remark 1.1(a) & (c) balanced-line
  global existence with smallness solely on $\|u_0\|_{L^{q_{\mathrm{sc}}}}$.
* `Papers.arxiv_2507_16411.global_existence_balanced`: pure-power specialization on
  $p_2 = \tilde{p}_2(\gamma, p_1)$.

## Source correspondence

Source file: `FK22072025.tex` (`arXiv:2507.16411`):
* Section 3 (`\label{sec3}`, lines 505–570) and Remark 1.1(a), (c) (lines 225, 228).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ZeroAtInfty

namespace Papers.arxiv_2507_16411

open HeisenbergGroupN HeisenbergMixedHeat

section BalancedBootstrapHelpers

variable {n : ℕ}

private instance instSigmaFiniteBoot (n : ℕ) :
    SigmaFinite (volume : Measure (HeisenbergGroupN n)) :=
  haarMeasure_eq_volume (n := n) ▸ inferInstance

private lemma kato_duhamel_integrable_pieces_of_bound (hn : 1 ≤ n) {c₁ c₂ γ p₁ : ℝ}
    {f g : ℝ → ℝ} (hf : IsPowerLipschitz c₁ p₁ f) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ (p2Tilde γ p₁) g) (hg₀ : g 0 = 0)
    (hγ₁ : γ < 1) (kp : KatoParams n γ p₁)
    [Fact (1 ≤ ENNReal.ofReal kp.q)]
    [Fact (1 ≤ ENNReal.ofReal (kp.q / p₁))]
    [Fact (1 ≤ ENNReal.ofReal (kp.q / p2Tilde γ p₁))]
    {T M : ℝ} (hM : 0 ≤ M)
    {uQ : ℝ → Lp ℝ (ENNReal.ofReal kp.q) (volume : Measure (HeisenbergGroupN n))}
    (huQ_m : AEStronglyMeasurable uQ (volume.restrict (Ioo 0 T)))
    (huQ_b : ∀ s ∈ Ioo 0 T, ‖uQ s‖ ≤ M) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    IntegrableOn
      (fun s ↦ heisenbergHeatSemigroupToLp hn kp.hq₁_div kp.hq₁ (t - s)
        (katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ uQ s)) (Ioo 0 t) ∧
    IntegrableOn
      (fun s ↦ heisenbergHeatSemigroupToLp hn kp.hq₂_div kp.hq₂ (t - s)
        (nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ (uQ s))) (Ioo 0 t) := by
  let p₂ := p2Tilde γ p₁
  let bq₁ : ℝ := ((homDimNat n : ℝ) / 2) * (1 / (kp.q / p₁) - 1 / kp.q)
  let bq₂ : ℝ := ((homDimNat n : ℝ) / 2) * (1 / (kp.q / p₂) - 1 / kp.q)
  let D := katoDispConst n hn
  have hD : 0 < D := katoDispConst_pos n hn
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hp₁₀ : 0 < p₁ := zero_lt_one.trans kp.hp₁_one
  have hp₂₀ : 0 < p₂ := zero_lt_one.trans kp.hp₂_one
  have hnl_m := aestronglyMeasurable_katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ
    Ioo_subset_Ioi_self (fun _ hs ↦ Ioo_subset_Ioo_right hs.2.le) measurableSet_Ioo huQ_m
  have hloc_m := (continuous_nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le
    hg₀).comp_aestronglyMeasurable huQ_m
  let Cnl : ℝ := D * (c₁ * (T ^ (1 - γ) / (1 - γ)) * M ^ p₁)
  let Cloc : ℝ := D * (c₂ * M ^ p₂)
  have hdom1 : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-bq₁) * Cnl) (Ioo 0 t) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le]
    exact integrableOn_Ioc_sub_rpow_const kp.hbq₁_lt ht.1.le
  have hdom2 : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-bq₂) * Cloc) (Ioo 0 t) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le]
    exact integrableOn_Ioc_sub_rpow_const kp.hbq₂_lt ht.1.le
  refine ⟨hdom1.mono'
    (aestronglyMeasurable_heisenbergHeatSemigroupToLp_comp hn kp.hq₁_div kp.hq₁
      (Ioo_subset_Ioo_right ht.2.le) hnl_m)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_),
    hdom2.mono'
      (aestronglyMeasurable_heisenbergHeatSemigroupToLp_comp hn kp.hq₂_div kp.hq₂
        (Ioo_subset_Ioo_right ht.2.le) hloc_m)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)⟩
  · have hts : 0 < t - s := sub_pos.mpr hs.2
    have hsub_s : Ioo 0 s ⊆ Ioo 0 T := Ioo_subset_Ioo_right (hs.2.trans ht.2).le
    have hsrc_le : ‖katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ uQ s‖ ≤
        c₁ * (T ^ (1 - γ) / (1 - γ)) * M ^ p₁ := by
      rw [katoNonlocalSrcGeneral_eq]
      have hdom_τ : IntegrableOn (fun τ : ℝ ↦ (s - τ) ^ (-γ) * (c₁ * M ^ p₁)) (Ioo 0 s) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1.le]
        exact integrableOn_Ioc_sub_rpow_const hγ₁ hs.1.le
      have hpt_τ : ∀ᵐ τ ∂(volume.restrict (Ioo 0 s)),
          ‖((s - τ) ^ (-γ)) • nemytskiiLpGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ (uQ τ)‖ ≤
            (s - τ) ^ (-γ) * (c₁ * M ^ p₁) :=
        ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hτ.2).le _)]
          refine mul_le_mul_of_nonneg_left
            ((norm_nemytskiiLpGeneral_le hf kp.hp₁_one kp.hp₁_le_q hf₀ _).trans ?_)
            (Real.rpow_nonneg (sub_pos.mpr hτ.2).le _)
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) (huQ_b τ (hsub_s hτ)) hp₁₀.le) hf.1
      calc ‖∫ τ in Ioo 0 s,
            ((s - τ) ^ (-γ)) • nemytskiiLpGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ (uQ τ)‖
          ≤ ∫ τ in Ioo 0 s, (s - τ) ^ (-γ) * (c₁ * M ^ p₁) :=
            norm_integral_le_of_norm_le hdom_τ hpt_τ
        _ = (c₁ * M ^ p₁) * (s ^ (1 - γ) / (1 - γ)) := by
            rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.1.le,
              intervalIntegral_sub_rpow_const_of_le hγ₁ hs.1.le, sub_zero]
        _ ≤ c₁ * (T ^ (1 - γ) / (1 - γ)) * M ^ p₁ := by
            have hsT : s ^ (1 - γ) ≤ T ^ (1 - γ) :=
              Real.rpow_le_rpow hs.1.le (hs.2.trans ht.2).le h1γ.le
            have := hf.1; have : 0 ≤ M ^ p₁ := Real.rpow_nonneg hM _
            calc (c₁ * M ^ p₁) * (s ^ (1 - γ) / (1 - γ))
                = c₁ * (s ^ (1 - γ) / (1 - γ)) * M ^ p₁ := by ring
              _ ≤ c₁ * (T ^ (1 - γ) / (1 - γ)) * M ^ p₁ := by gcongr
    have h1 := norm_heisenbergHeatSemigroupToLp_le hn kp.hq₁_div kp.hq₁ hts
      (katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ uQ s)
    have hpow_nn : 0 ≤ (t - s) ^ (-bq₁) := Real.rpow_nonneg hts.le _
    dsimp only [D, Cnl, bq₁] at hpow_nn ⊢; rw [neg_mul] at h1
    calc ‖heisenbergHeatSemigroupToLp hn kp.hq₁_div kp.hq₁ (t - s) _‖
        ≤ katoDispConst n hn * (t - s) ^ (-(↑(homDimNat n) / 2 * (1 / (kp.q / p₁) - 1 / kp.q))) *
            ‖katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ uQ s‖ := h1
      _ ≤ katoDispConst n hn * (t - s) ^ (-(↑(homDimNat n) / 2 * (1 / (kp.q / p₁) - 1 / kp.q))) *
            (c₁ * (T ^ (1 - γ) / (1 - γ)) * M ^ p₁) := by gcongr
      _ = _ := by ring
  · have hts : 0 < t - s := sub_pos.mpr hs.2
    have hsrc_le : ‖nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ (uQ s)‖ ≤ c₂ * M ^ p₂ :=
      (norm_nemytskiiLpGeneral_le hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ (uQ s)).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (huQ_b s ⟨hs.1, hs.2.trans ht.2⟩) hp₂₀.le) hg.1)
    have h2 := norm_heisenbergHeatSemigroupToLp_le hn kp.hq₂_div kp.hq₂ hts
      (nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ (uQ s))
    have hpow_nn : 0 ≤ (t - s) ^ (-bq₂) := Real.rpow_nonneg hts.le _
    dsimp only [D, Cloc, bq₂] at hpow_nn ⊢; rw [neg_mul] at h2
    calc ‖heisenbergHeatSemigroupToLp hn kp.hq₂_div kp.hq₂ (t - s) _‖
        ≤ katoDispConst n hn *
            (t - s) ^ (-(↑(homDimNat n) / 2 * (1 / (kp.q / p₂) - 1 / kp.q))) *
            ‖nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ (uQ s)‖ := h2
      _ ≤ katoDispConst n hn *
            (t - s) ^ (-(↑(homDimNat n) / 2 * (1 / (kp.q / p₂) - 1 / kp.q))) *
            (c₂ * M ^ p₂) := by gcongr
      _ = _ := by ring

private lemma eq_katoFixedPoint_of_local_solution (hn : 1 ≤ n) {c₁ c₂ γ p₁ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ (p2Tilde γ p₁) g) (hg₀ : g 0 = 0)
    (hγ₁ : γ < 1) (kp : KatoParams n γ p₁)
    [Fact (1 ≤ ENNReal.ofReal kp.q)]
    [Fact (1 ≤ ENNReal.ofReal (qScaled n γ p₁ (p2Tilde γ p₁)))]
    (u₀ : C₀(HeisenbergGroupN n, ℝ))
    (hu₀_qsc : MemLp (u₀ : HeisenbergGroupN n → ℝ)
      (ENNReal.ofReal (qScaled n γ p₁ (p2Tilde γ p₁))) volume)
    {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 4)
    (hsmall : katoOpConstGeneral hn (c₁ := c₁) (c₂ := c₂) kp *
      (δ ^ (p₁ - 1) + δ ^ (p2Tilde γ p₁ - 1)) ≤ 1 / 4)
    (hη_small : katoDispConst n hn * ‖hu₀_qsc.toLp u₀‖ + (1 / 4) * δ ≤ δ)
    {T₀ M_loc : ℝ} (hM_loc : 0 ≤ M_loc)
    {uLocQ : ℝ → Lp ℝ (ENNReal.ofReal kp.q) (volume : Measure (HeisenbergGroupN n))}
    {uLocQsc : ℝ → Lp ℝ (ENNReal.ofReal (qScaled n γ p₁ (p2Tilde γ p₁)))
      (volume : Measure (HeisenbergGroupN n))}
    (huLocQ_m : AEStronglyMeasurable uLocQ (volume.restrict (Ioo 0 T₀)))
    (huLocQsc_m : AEStronglyMeasurable uLocQsc (volume.restrict (Ioo 0 T₀)))
    (huLocQ_b : ∀ s ∈ Ioo 0 T₀, ‖uLocQ s‖ ≤ M_loc)
    (huLocQ_w : ∀ s ∈ Ioo 0 T₀, s ^ kp.β * ‖uLocQ s‖ ≤ δ)
    (huLocQsc_b : ∀ s ∈ Ioo 0 T₀, ‖uLocQsc s‖ ≤ katoDispConst n hn * ‖hu₀_qsc.toLp u₀‖ + 1)
    {w : ℝ → C₀(HeisenbergGroupN n, ℝ)}
    (hw_sol : IsGeneralMildSolutionOn hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀ γ u₀ T₀ w)
    (hw_ae_q : ∀ s ∈ Ioo 0 T₀, (w s : HeisenbergGroupN n → ℝ) =ᵐ[volume] uLocQ s)
    (hw_ae_qsc : ∀ s ∈ Ioo 0 T₀, (w s : HeisenbergGroupN n → ℝ) =ᵐ[volume] uLocQsc s)
    {u_kato : KatoSpaceOn (Ioi (0 : ℝ)) n kp.q (qScaled n γ p₁ (p2Tilde γ p₁)) kp.β}
    (hu_kato_mem : u_kato ∈ KatoSpaceOn.katoBallOn (S := Ioi (0 : ℝ)) (n := n) (q := kp.q)
      (qsc := qScaled n γ p₁ (p2Tilde γ p₁)) (β := kp.β) δ
      (katoDispConst n hn * ‖hu₀_qsc.toLp u₀‖))
    (hu_kato_fix : katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp Subset.rfl
      (fun _ _ ↦ Ioo_subset_Ioi_self) measurableSet_Ioi (hu₀_qsc.toLp u₀) u_kato = u_kato) :
    ∀ (t : ℝ) (ht : t ∈ Ioo 0 T₀), uLocQ t = (u_kato.toFun ⟨t, ht.1⟩).toLpQ := by
  classical
  let p₂ := p2Tilde γ p₁
  let qsc := qScaled n γ p₁ p₂
  let u₀_qsc := hu₀_qsc.toLp u₀
  let S₀ : Set ℝ := Ioo 0 T₀
  have : Fact (S₀ ⊆ Ioi 0) := ⟨Ioo_subset_Ioi_self⟩
  have hq_one : 1 ≤ kp.q := kp.hqsc_one.le.trans kp.hqsc_lt_q.le
  have : Fact (1 ≤ ENNReal.ofReal (kp.q / p₁)) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal kp.hq₁_div⟩
  have : Fact (1 ≤ ENNReal.ofReal (kp.q / p₂)) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal kp.hq₂_div⟩
  have hS₀_ioo : ∀ t ∈ S₀, Ioo 0 t ⊆ S₀ := fun _ ht ↦ Ioo_subset_Ioo_right ht.2.le
  have hm_fiber : AEStronglyMeasurable
      (fun t : ℝ ↦ if ht : t ∈ S₀ then
        (KatoFiber.mk (uLocQ t) (uLocQsc t) ((hw_ae_q t ht).symm.trans (hw_ae_qsc t ht)) :
          KatoFiber n kp.q qsc)
      else 0) (volume.restrict S₀) := by
    refine (Topology.IsEmbedding.subtypeVal
      (p := fun x ↦ x ∈ katoFiberSubmodule n kp.q qsc)).aestronglyMeasurable_comp_iff.mp ?_
    have heq : (fun t : ℝ ↦ (if ht : t ∈ S₀ then
          (KatoFiber.mk (uLocQ t) (uLocQsc t) ((hw_ae_q t ht).symm.trans (hw_ae_qsc t ht)) :
            KatoFiber n kp.q qsc)
        else 0).1) =ᵐ[volume.restrict S₀] fun t : ℝ ↦ (uLocQ t, uLocQsc t) :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ by
        dsimp only; split_ifs with h
        · rfl
        · exact (h ht).elim
    exact (huLocQ_m.prodMk huLocQsc_m).congr heq.symm
  let uLocKato : KatoSpaceOn S₀ n kp.q qsc kp.β :=
    { toFun := fun t ↦ KatoFiber.mk (uLocQ t.1) (uLocQsc t.1)
        ((hw_ae_q t.1 t.2).symm.trans (hw_ae_qsc t.1 t.2))
      aestronglyMeasurable' := hm_fiber.congr
        (ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ ↦ by
          dsimp only; split_ifs <;> rfl)
      bdd_q := ⟨δ, hδ.le, fun t ↦ by simpa [KatoFiber.toLpQ_mk] using huLocQ_w t.1 t.2⟩
      bdd_qsc := ⟨katoDispConst n hn * ‖u₀_qsc‖ + 1,
        by have := katoDispConst_pos n hn; positivity,
        fun t ↦ by
          simpa [KatoFiber.toLpQsc_mk] using
            (show ‖uLocQsc t.1‖ ≤ katoDispConst n hn * ‖u₀_qsc‖ + 1 from huLocQsc_b t.1 t.2)⟩ }
  have hm_res : AEStronglyMeasurable
      (fun t : ℝ ↦ if ht : t ∈ S₀ then u_kato.toFun ⟨t, ht.1⟩ else 0)
      (volume.restrict S₀) := by
    refine (u_kato.aestronglyMeasurable'.mono_measure
      (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)).congr ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ by
      have ht' : t ∈ Ioo 0 T₀ := ht
      dsimp only
      have h1 : (if h : t ∈ Ioi (0 : ℝ) then u_kato.toFun ⟨t, h⟩ else 0) =
          u_kato.toFun ⟨t, ht'.1⟩ := by
        split_ifs with h
        · rfl
        · exact absurd ht'.1 h
      have h2 : (if h : t ∈ S₀ then u_kato.toFun ⟨t, h.1⟩ else 0) =
          u_kato.toFun ⟨t, ht'.1⟩ := by
        split_ifs with h
        · rfl
        · exact absurd ht' h
      exact h1.trans h2.symm
  let uRes : KatoSpaceOn S₀ n kp.q qsc kp.β :=
    { toFun := fun t ↦ u_kato.toFun ⟨t.1, t.2.1⟩
      aestronglyMeasurable' := hm_res.congr
        (ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ ↦ by
          dsimp only; split_ifs <;> rfl)
      bdd_q := ⟨δ, hδ.le, fun t ↦ hu_kato_mem.1 ⟨t.1, t.2.1⟩⟩
      bdd_qsc := ⟨katoDispConst n hn * ‖u₀_qsc‖ + 1,
        by have := katoDispConst_pos n hn; positivity,
        fun t ↦ hu_kato_mem.2 ⟨t.1, t.2.1⟩⟩ }
  have huLocKato_mem : uLocKato ∈ KatoSpaceOn.katoBallOn (S := S₀) (n := n) (q := kp.q)
      (qsc := qsc) (β := kp.β) δ (katoDispConst n hn * ‖u₀_qsc‖) := by
    rw [KatoSpaceOn.mem_katoBallOn_iff]
    exact ⟨fun t ↦ by simpa [uLocKato] using huLocQ_w t.1 t.2,
      fun t ↦ by
        simpa [uLocKato] using
          (show ‖uLocQsc t.1‖ ≤ katoDispConst n hn * ‖u₀_qsc‖ + 1 from huLocQsc_b t.1 t.2)⟩
  have huRes_mem : uRes ∈ KatoSpaceOn.katoBallOn (S := S₀) (n := n) (q := kp.q)
      (qsc := qsc) (β := kp.β) δ (katoDispConst n hn * ‖u₀_qsc‖) := by
    rw [KatoSpaceOn.mem_katoBallOn_iff]
    exact ⟨fun t ↦ hu_kato_mem.1 ⟨t.1, t.2.1⟩, fun t ↦ hu_kato_mem.2 ⟨t.1, t.2.1⟩⟩
  have huRes_fix :
      katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp Ioo_subset_Ioi_self hS₀_ioo measurableSet_Ioo
        u₀_qsc uRes = uRes := by
    refine KatoSpaceOn.ext _ _ fun t ↦ ?_
    have hpt := congrArg (fun z : KatoSpaceOn (Ioi (0 : ℝ)) n kp.q qsc kp.β ↦
      z.toFun ⟨t.1, t.2.1⟩) hu_kato_fix
    rw [katoDuhamelMapGeneral_toFun] at hpt ⊢
    refine Eq.trans ?_ hpt
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs₀ : s ∈ S₀ := ⟨hs.1, hs.2.trans t.2.2⟩
    have hk_eq : katoToQExt uRes s = katoToQExt u_kato s := by
      rw [katoToQExt_of_mem uRes hs₀, katoToQExt_of_mem u_kato hs.1]
    have hsub_eq : Ioo 0 s ⊆ Ioo 0 t.1 := Ioo_subset_Ioo_right hs.2.le
    have hnl_eq : katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ (katoToQExt uRes) s =
        katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ (katoToQExt u_kato) s := by
      rw [katoNonlocalSrcGeneral_eq, katoNonlocalSrcGeneral_eq]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      have hτ₀ : τ ∈ S₀ := ⟨hτ.1, (hτ.2.trans hs.2).trans t.2.2⟩
      rw [katoToQExt_of_mem uRes hτ₀, katoToQExt_of_mem u_kato hτ.1]
    apply KatoFiber.ext <;>
      simp only [katoDuhamelIntegrandGeneral_toLpQ, katoDuhamelIntegrandGeneral_toLpQsc,
        hk_eq, hnl_eq]
  have huLocKato_fix :
      katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp Ioo_subset_Ioi_self hS₀_ioo measurableSet_Ioo
        u₀_qsc uLocKato = uLocKato := by
    refine KatoSpaceOn.ext _ _ fun t ↦ ?_
    have ht := t.2
    have hext_eq : ∀ s ∈ S₀, katoToQExt uLocKato s = uLocQ s := fun s hs ↦ by
      rw [katoToQExt_of_mem uLocKato hs]; rfl
    have hext_m : AEStronglyMeasurable (katoToQExt uLocKato) (volume.restrict (Ioo 0 t.1)) :=
      (katoToQExt_aestronglyMeasurable measurableSet_Ioo uLocKato).mono_measure
        (Measure.restrict_mono (hS₀_ioo t.1 ht) le_rfl)
    obtain ⟨hi_loc, -, -, -⟩ := katoDuhamelGeneral_integrand_and_bounds hn hf hf₀ hg hg₀ hγ₁ kp
      hδ.le hδ.le ht.1 hext_m (vQ := 0) aestronglyMeasurable_const
      (fun s hs ↦ by rw [hext_eq s (hS₀_ioo t.1 ht hs)]; exact huLocQ_w s (hS₀_ioo t.1 ht hs))
      (fun _ _ ↦ by simp [hδ.le])
      (fun s hs ↦ by simpa [hext_eq s (hS₀_ioo t.1 ht hs)] using huLocQ_w s (hS₀_ioo t.1 ht hs))
    obtain ⟨hi1, hi2⟩ := kato_duhamel_integrable_pieces_of_bound hn hf hf₀ hg hg₀ hγ₁ kp hM_loc
      huLocQ_m huLocQ_b ht
    have hq_id : ((katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp Ioo_subset_Ioi_self hS₀_ioo
        measurableSet_Ioo u₀_qsc uLocKato).toFun t).toLpQ = (uLocKato.toFun t).toLpQ := by
      apply Lp.ext
      rw [katoDuhamelMapGeneral_toFun]
      change ((freeHeatKatoFiber hn kp.hqsc_one.le kp.hqsc_lt_q.le u₀_qsc t.1 +
          ∫ s in Ioo 0 t.1, katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp
            (katoToQExt uLocKato) t.1 s).toLpQ : HeisenbergGroupN n → ℝ) =ᵐ[volume] uLocQ t.1
      have hproj_q : (∫ s in Ioo 0 t.1, katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp
          (katoToQExt uLocKato) t.1 s).toLpQ =
          (∫ s in Ioo 0 t.1, heisenbergHeatSemigroupToLp hn kp.hq₁_div kp.hq₁ (t.1 - s)
            (katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ (katoToQExt uLocKato) s)) +
          (∫ s in Ioo 0 t.1, heisenbergHeatSemigroupToLp hn kp.hq₂_div kp.hq₂ (t.1 - s)
            (nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ (katoToQExt uLocKato s))) := by
        rw [← KatoFiber.projQ_apply n kp.q qsc,
          ← (KatoFiber.projQ n kp.q qsc).integral_comp_comm hi_loc]
        have heq_f : ∀ s ∈ Ioo 0 t.1, (KatoFiber.projQ n kp.q qsc)
            (katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp (katoToQExt uLocKato) t.1 s) =
            heisenbergHeatSemigroupToLp hn kp.hq₁_div kp.hq₁ (t.1 - s)
              (katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ (katoToQExt uLocKato) s) +
            heisenbergHeatSemigroupToLp hn kp.hq₂_div kp.hq₂ (t.1 - s)
              (nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ (katoToQExt uLocKato s)) :=
          fun _ _ ↦ by simp only [KatoFiber.projQ_apply, katoDuhamelIntegrandGeneral_toLpQ]
        have hi1' : IntegrableOn (fun s ↦ heisenbergHeatSemigroupToLp hn kp.hq₁_div kp.hq₁ (t.1 - s)
            (katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ (katoToQExt uLocKato) s))
            (Ioo 0 t.1) :=
          hi1.congr_fun (fun s hs ↦ by
            have hsub : Ioo 0 s ⊆ Ioo 0 T₀ := Ioo_subset_Ioo_right (hs.2.trans ht.2).le
            exact congrArg (heisenbergHeatSemigroupToLp hn kp.hq₁_div kp.hq₁ (t.1 - s))
              (by rw [katoNonlocalSrcGeneral_eq, katoNonlocalSrcGeneral_eq]
                  exact setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
                    rw [hext_eq τ (hsub hτ)])) measurableSet_Ioo
        have hi2' : IntegrableOn (fun s ↦ heisenbergHeatSemigroupToLp hn kp.hq₂_div kp.hq₂ (t.1 - s)
            (nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ (katoToQExt uLocKato s)))
            (Ioo 0 t.1) :=
          hi2.congr_fun (fun s hs ↦ by rw [hext_eq s (hS₀_ioo t.1 ht hs)]) measurableSet_Ioo
        rw [setIntegral_congr_fun measurableSet_Ioo heq_f, integral_add hi1' hi2']
      have hw_split : w t.1 = heisenbergHeatSemigroupZeroAtInfty n hn t.1 u₀ +
          (∫ s in (0 : ℝ)..t.1, heisenbergHeatSemigroupZeroAtInfty n hn (t.1 - s)
            (memoryTerm hf kp.hp₁_one hf₀ γ w s)) +
          (∫ s in (0 : ℝ)..t.1, heisenbergHeatSemigroupZeroAtInfty n hn (t.1 - s)
            (hg.compZeroAtInfty kp.hp₂_one hg₀ (w s))) := by
        rw [hw_sol.2 t.1 ⟨ht.1.le, ht.2.le⟩, duhamelOperator_def]
      have hae0 : (heisenbergHeatSemigroupToLp hn kp.hqsc_one.le kp.hqsc_lt_q.le t.1 u₀_qsc :
          HeisenbergGroupN n → ℝ) =ᵐ[volume]
          (heisenbergHeatSemigroupZeroAtInfty n hn t.1 u₀ : HeisenbergGroupN n → ℝ) := by
        filter_upwards [coeFn_heisenbergHeatSemigroupToLp_of_pos hn kp.hqsc_one.le kp.hqsc_lt_q.le
          ht.1 u₀_qsc, heisenbergHeatSemigroup_congr_ae t.1 hu₀_qsc.coeFn_toLp] with η h1 h2
        rw [h1, h2, heisenbergHeatSemigroupZeroAtInfty_apply]
      have hae_nem : ∀ {p_e c_e : ℝ} {fn : ℝ → ℝ} (hfn : IsPowerLipschitz c_e p_e fn)
          (hp_e : 1 < p_e) (hfn₀ : fn 0 = 0) (hq_pe : p_e ≤ kp.q) {s : ℝ} (hs : s ∈ Ioo 0 T₀),
          ((hfn.compZeroAtInfty hp_e hfn₀ (w s) : C₀(HeisenbergGroupN n, ℝ)) :
            HeisenbergGroupN n → ℝ) =ᵐ[volume]
            (nemytskiiLpGeneral hfn hp_e hq_pe hfn₀ (uLocQ s) : HeisenbergGroupN n → ℝ) := by
        intro p_e c_e fn hfn hp_e hfn₀ hq_pe s hs
        filter_upwards [coeFn_nemytskiiLpGeneral hfn hp_e hq_pe hfn₀ (uLocQ s), hw_ae_q s hs]
          with η h1 h2
        change fn (w s η) = _; rw [h1, h2]
      have hd1_int : IntervalIntegrable (fun s ↦ heisenbergHeatSemigroupZeroAtInfty n hn (t.1 - s)
          (memoryTerm hf kp.hp₁_one hf₀ γ w s)) volume 0 t.1 :=
        intervalIntegrable_heisenbergHeatSemigroupZeroAtInfty hn ht.1.le ht.2.le
          (continuousOn_memoryTerm hf kp.hp₁_one hf₀ hγ₁ hw_sol.1)
      have hd2_int : IntervalIntegrable (fun s ↦ heisenbergHeatSemigroupZeroAtInfty n hn (t.1 - s)
          (hg.compZeroAtInfty kp.hp₂_one hg₀ (w s))) volume 0 t.1 :=
        intervalIntegrable_heisenbergHeatSemigroupZeroAtInfty hn ht.1.le ht.2.le
          ((continuous_compZeroAtInfty' hg kp.hp₂_one hg₀).comp_continuousOn hw_sol.1)
      have hae1 : ((∫ s in Ioo 0 t.1, heisenbergHeatSemigroupToLp hn kp.hq₁_div kp.hq₁ (t.1 - s)
          (katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ (katoToQExt uLocKato) s) :
          Lp ℝ (ENNReal.ofReal kp.q) volume) : HeisenbergGroupN n → ℝ) =ᵐ[volume]
          ((∫ s in (0 : ℝ)..t.1, heisenbergHeatSemigroupZeroAtInfty n hn (t.1 - s)
            (memoryTerm hf kp.hp₁_one hf₀ γ w s) :
            C₀(HeisenbergGroupN n, ℝ)) : HeisenbergGroupN n → ℝ) := by
        refine EventuallyEq.trans (EventuallyEq.of_eq ?_)
          (ae_eq_intervalIntegral_c0_lp hq_one ht.1.le hd1_int hi1 fun s hs ↦ ?_).symm
        · exact congrArg (fun x : Lp ℝ (ENNReal.ofReal kp.q) volume ↦
            (x : HeisenbergGroupN n → ℝ)) (setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
              have hsub : Ioo 0 s ⊆ Ioo 0 T₀ := Ioo_subset_Ioo_right (hs.2.trans ht.2).le
              exact congrArg (heisenbergHeatSemigroupToLp hn kp.hq₁_div kp.hq₁ (t.1 - s))
                (by rw [katoNonlocalSrcGeneral_eq, katoNonlocalSrcGeneral_eq]
                    exact setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
                      rw [hext_eq τ (hsub hτ)]))
        · have hsub_s : Ioo 0 s ⊆ Ioo 0 T₀ := Ioo_subset_Ioo_right (hs.2.trans ht.2).le
          have hmem_int := intervalIntegrable_memory_integrand hf kp.hp₁_one hf₀ hγ₁ hs.1.le
            (hs.2.trans ht.2).le hw_sol.1
          have hmem_ae : (memoryTerm hf kp.hp₁_one hf₀ γ w s : HeisenbergGroupN n → ℝ) =ᵐ[volume]
              (katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ uLocQ s :
                HeisenbergGroupN n → ℝ) := by
            rw [memoryTerm_def, katoNonlocalSrcGeneral_eq]
            exact ae_eq_intervalIntegral_c0_lp kp.hq₁_div hs.1.le hmem_int
              (katoNonlocalSrcGeneral_integrable_of_bound hf kp.hp₁_one _ hf₀ hγ₁ hM_loc hs.1.le
                (huLocQ_m.mono_measure (Measure.restrict_mono hsub_s le_rfl))
                fun τ hτ ↦ huLocQ_b τ (hsub_s hτ))
              fun τ hτ ↦ by
                filter_upwards [Lp.coeFn_smul ((s - τ) ^ (-γ))
                    (nemytskiiLpGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ (uLocQ τ)),
                  hae_nem hf kp.hp₁_one hf₀ kp.hp₁_le_q (hsub_s hτ)] with ξ h1 h2
                rw [h1, Pi.smul_apply, smul_eq_mul, ← h2]; rfl
          filter_upwards [coeFn_heisenbergHeatSemigroupToLp_of_pos hn kp.hq₁_div kp.hq₁
            (sub_pos.mpr hs.2) _, heisenbergHeatSemigroup_congr_ae (t.1 - s) hmem_ae] with ξ h1 h2
          rw [heisenbergHeatSemigroupZeroAtInfty_apply, h1, h2]
      have hae2 : ((∫ s in Ioo 0 t.1, heisenbergHeatSemigroupToLp hn kp.hq₂_div kp.hq₂ (t.1 - s)
          (nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ (katoToQExt uLocKato s)) :
          Lp ℝ (ENNReal.ofReal kp.q) volume) : HeisenbergGroupN n → ℝ) =ᵐ[volume]
          ((∫ s in (0 : ℝ)..t.1, heisenbergHeatSemigroupZeroAtInfty n hn (t.1 - s)
            (hg.compZeroAtInfty kp.hp₂_one hg₀ (w s)) :
            C₀(HeisenbergGroupN n, ℝ)) : HeisenbergGroupN n → ℝ) := by
        refine EventuallyEq.trans (EventuallyEq.of_eq ?_)
          (ae_eq_intervalIntegral_c0_lp hq_one ht.1.le hd2_int hi2 fun s hs ↦ ?_).symm
        · exact congrArg (fun x : Lp ℝ (ENNReal.ofReal kp.q) volume ↦
            (x : HeisenbergGroupN n → ℝ)) (setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
              rw [hext_eq s (hS₀_ioo t.1 ht hs)])
        · filter_upwards [coeFn_heisenbergHeatSemigroupToLp_of_pos hn kp.hq₂_div kp.hq₂
            (sub_pos.mpr hs.2) _, heisenbergHeatSemigroup_congr_ae (t.1 - s)
              (hae_nem hg kp.hp₂_one hg₀ kp.hp₂_lt_q.le ⟨hs.1, hs.2.trans ht.2⟩)] with ξ h1 h2
          rw [heisenbergHeatSemigroupZeroAtInfty_apply, h1, h2]
      let J₀ := (freeHeatKatoFiber hn kp.hqsc_one.le kp.hqsc_lt_q.le u₀_qsc t.1).toLpQ
      let J₁ := ∫ s in Ioo 0 t.1, heisenbergHeatSemigroupToLp hn kp.hq₁_div kp.hq₁ (t.1 - s)
        (katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ (katoToQExt uLocKato) s)
      let J₂ := ∫ s in Ioo 0 t.1, heisenbergHeatSemigroupToLp hn kp.hq₂_div kp.hq₂ (t.1 - s)
        (nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ (katoToQExt uLocKato s))
      have hadd_f : (freeHeatKatoFiber hn kp.hqsc_one.le kp.hqsc_lt_q.le u₀_qsc t.1 +
          ∫ s in Ioo 0 t.1, katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp
            (katoToQExt uLocKato) t.1 s).toLpQ = J₀ + (J₁ + J₂) := by
        change (freeHeatKatoFiber hn kp.hqsc_one.le kp.hqsc_lt_q.le u₀_qsc t.1).toLpQ +
          (∫ s in Ioo 0 t.1, katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp
            (katoToQExt uLocKato) t.1 s).toLpQ = _
        rw [hproj_q]
      have hJ₀_eq : J₀ = heisenbergHeatSemigroupToLp hn kp.hqsc_one.le kp.hqsc_lt_q.le t.1 u₀_qsc :=
        freeHeatKatoFiber_toLpQ hn kp.hqsc_one.le kp.hqsc_lt_q.le u₀_qsc t.1
      rw [hadd_f, hJ₀_eq]
      filter_upwards [Lp.coeFn_add (heisenbergHeatSemigroupToLp hn kp.hqsc_one.le kp.hqsc_lt_q.le
          t.1 u₀_qsc) (J₁ + J₂), Lp.coeFn_add J₁ J₂,
        hae0, hae1, hae2, hw_ae_q t.1 ht] with η hadd1 hadd2 h0 h1 h2 hwt
      rw [hadd1, Pi.add_apply, hadd2, Pi.add_apply]
      rw [h0, h1, h2, ← hwt, hw_split, add_apply, add_apply, add_assoc]
    refine KatoFiber.ext hq_id ?_
    apply Lp.ext
    exact (KatoFiber.ae_eq _).symm.trans ((congrArg (fun x : Lp ℝ (ENNReal.ofReal kp.q) volume ↦
      (x : HeisenbergGroupN n → ℝ)) hq_id) ▸ (KatoFiber.ae_eq _))
  have hcontract := contractingWith_katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp
    Ioo_subset_Ioi_self hS₀_ioo measurableSet_Ioo u₀_qsc hδ hδ_le hsmall hη_small
  have hdist0 : dist uLocKato uRes ≤ (1 / 2 : ℝ) * dist uLocKato uRes := by
    have hlip := hcontract.2 ⟨uLocKato, huLocKato_mem⟩ ⟨uRes, huRes_mem⟩
    have heq1 : (mapsTo_katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp Ioo_subset_Ioi_self hS₀_ioo
        measurableSet_Ioo u₀_qsc hδ hδ_le hsmall hη_small).restrict _ _ _
        ⟨uLocKato, huLocKato_mem⟩ = ⟨uLocKato, huLocKato_mem⟩ :=
      Subtype.ext huLocKato_fix
    have heq2 : (mapsTo_katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp Ioo_subset_Ioi_self hS₀_ioo
        measurableSet_Ioo u₀_qsc hδ hδ_le hsmall hη_small).restrict _ _ _
        ⟨uRes, huRes_mem⟩ = ⟨uRes, huRes_mem⟩ :=
      Subtype.ext huRes_fix
    rw [heq1, heq2, edist_dist, Subtype.dist_eq,
      show ((1 / 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by simp,
      ← ENNReal.ofReal_mul (by norm_num)] at hlip
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) dist_nonneg)).mp hlip
  have heq_res : uLocKato = uRes := dist_le_zero.mp (by linarith)
  intro t ht
  exact congrArg (fun z : KatoSpaceOn S₀ n kp.q qsc kp.β ↦ (z.toFun ⟨t, ht⟩).toLpQ) heq_res

end BalancedBootstrapHelpers

section GlobalBalancedExistence

variable {n : ℕ}

/-- **Balanced Kato global existence for general power-Lipschitz nonlinearities**: given
`kp : KatoParams n γ p₁` ($p_2 = \tilde{p}_2(\gamma, p_1)$, $p_1 > p_1^*(n, \gamma)$) and
$\delta_{\max} > 0$, there exist $\delta \in (0, \delta_{\max}]$ and $\varepsilon_0 > 0$ depending
only on $(n, \gamma, p_1, c_1, c_2, \delta_{\max})$ such that whenever
$\|u_0\|_{L^{q_{\mathrm{sc}}}} \le \varepsilon_0$, the maximal generalized mild solution exists
globally, stays unique in $C([0, \infty), C_0(\mathbf{H}_n))$, obeys
$\sup_{t > 0} t^\beta \|u(t)\|_{L^q} \le \delta$, and persists in
$C([0, \infty), L^{q_{\mathrm{sc}}}(\mathbf{H}_n))$ (`FK22072025.tex`, Section 3 & Remark 1.1(a),
(c)). -/
theorem global_existence_balanced_kato_general (hn : 1 ≤ n) {c₁ c₂ γ p₁ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ (p2Tilde γ p₁) g) (hg₀ : g 0 = 0)
    (hγ₁ : γ < 1) (kp : KatoParams n γ p₁) {δ_max : ℝ} (hδ_max : 0 < δ_max) :
    let qsc := qScaled n γ p₁ (p2Tilde γ p₁)
    ∃ δ > 0, δ ≤ δ_max ∧ ∃ ε₀ > 0, ∀ (u₀ : C₀(HeisenbergGroupN n, ℝ))
      (hu₀_qsc : MemLp (u₀ : HeisenbergGroupN n → ℝ) (ENNReal.ofReal qsc) volume),
      ‖hu₀_qsc.toLp u₀‖ ≤ ε₀ →
      let Tmax := maximalExistenceTime hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀ γ u₀
      let u := maximalGeneralMildSolution hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀ γ u₀
      Tmax = ⊤ ∧
      IsGlobalGeneralMildSolution hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀ γ u₀ u ∧
      (∀ v : ℝ → C₀(HeisenbergGroupN n, ℝ),
        IsGlobalGeneralMildSolution hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀ γ u₀ v →
        ∀ t ≥ 0, v t = u t) ∧
      (∃ uQ : ℝ → Lp ℝ (ENNReal.ofReal kp.q) (volume : Measure (HeisenbergGroupN n)),
        (let _ : Fact (1 ≤ ENNReal.ofReal kp.q) :=
          ⟨by simpa using ENNReal.ofReal_le_ofReal (kp.hqsc_one.le.trans kp.hqsc_lt_q.le)⟩
         AEStronglyMeasurable uQ (volume.restrict (Ioi 0))) ∧
        (∀ t > 0, (u t : HeisenbergGroupN n → ℝ) =ᵐ[volume] uQ t) ∧
        (∀ t > 0, t ^ kp.β * ‖uQ t‖ ≤ δ) ∧
        (∀ t > 0, MemLp (u t : HeisenbergGroupN n → ℝ) (ENNReal.ofReal kp.q) volume)) ∧
      (∃ uQsc : ℝ → Lp ℝ (ENNReal.ofReal qsc) (volume : Measure (HeisenbergGroupN n)),
        (let _ : Fact (1 ≤ ENNReal.ofReal qsc) :=
          ⟨by simpa using ENNReal.ofReal_le_ofReal kp.hqsc_one.le⟩
         ContinuousOn uQsc (Ici 0)) ∧
        (∀ t ≥ 0, (u t : HeisenbergGroupN n → ℝ) =ᵐ[volume] uQsc t) ∧
        (∀ t ≥ 0, ‖uQsc t‖ ≤ katoDispConst n hn * ‖hu₀_qsc.toLp u₀‖ + 1) ∧
        (∀ t ≥ 0, MemLp (u t : HeisenbergGroupN n → ℝ) (ENNReal.ofReal qsc) volume)) := by
  intro qsc
  let p₂ := p2Tilde γ p₁
  have hq_one : 1 ≤ kp.q := kp.hqsc_one.le.trans kp.hqsc_lt_q.le
  have : Fact (1 ≤ ENNReal.ofReal kp.q) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq_one⟩
  have : Fact (1 ≤ ENNReal.ofReal qsc) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal kp.hqsc_one.le⟩
  have : Fact (Ioi (0 : ℝ) ⊆ Ioi 0) := ⟨Subset.rfl⟩
  obtain ⟨δ, hδ_pos, hδ_le_hi, hsmall, ε₀, hε₀_pos, hη_fn⟩ :=
    exists_kato_contraction_params_general hn hf.1 hg.1 hγ₁ kp
      (lt_min hδ_max (by norm_num : (0 : ℝ) < 4))
  have hδ_le_max : δ ≤ δ_max := hδ_le_hi.trans (min_le_left _ _)
  have hδ_le_4 : δ ≤ 4 := hδ_le_hi.trans (min_le_right _ _)
  refine ⟨δ, hδ_pos, hδ_le_max, ε₀, hε₀_pos, fun u₀ hu₀_qsc hu₀_le ↦ ?_⟩
  let u₀_qsc := hu₀_qsc.toLp u₀
  let η_u₀ := katoDispConst n hn * ‖u₀_qsc‖
  have hη_small : η_u₀ + (1 / 4) * δ ≤ δ := hη_fn hu₀_le
  have hmaps := mapsTo_katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp Subset.rfl
    (fun _ _ ↦ Ioo_subset_Ioi_self) measurableSet_Ioi u₀_qsc hδ_pos hδ_le_4 hsmall hη_small
  have hcontract := contractingWith_katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp Subset.rfl
    (fun _ _ ↦ Ioo_subset_Ioi_self) measurableSet_Ioi u₀_qsc hδ_pos hδ_le_4 hsmall hη_small
  have h0_mem : (0 : KatoSpaceOn (Ioi 0) n kp.q qsc kp.β) ∈
      KatoSpaceOn.katoBallOn (S := Ioi (0 : ℝ)) (n := n) (q := kp.q) (qsc := qsc)
        (β := kp.β) δ η_u₀ :=
    KatoSpaceOn.zero_mem_katoBallOn hδ_pos.le (by have := katoDispConst_pos n hn; positivity)
  obtain ⟨u_kato, hu_kato_mem, hu_kato_fix_sub, -⟩ :=
    hcontract.exists_fixedPoint' (KatoSpaceOn.isComplete_katoBallOn δ η_u₀) hmaps h0_mem
      (edist_ne_top _ _)
  have hu_kato_fix :
      katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp Subset.rfl (fun _ _ ↦ Ioo_subset_Ioi_self)
        measurableSet_Ioi u₀_qsc u_kato = u_kato :=
    hu_kato_fix_sub
  let Tmax := maximalExistenceTime hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀ γ u₀
  let u := maximalGeneralMildSolution hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀ γ u₀
  have hTmax_pos : 0 < Tmax :=
    maximalExistenceTime_pos hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀ hγ₁ u₀
  obtain ⟨T₁, hT₁, hT₁max⟩ : ∃ T₁ : ℝ, 0 < T₁ ∧ ENNReal.ofReal T₁ < Tmax := by
    rcases eq_or_lt_of_le (le_top : Tmax ≤ ⊤) with htop | hlt
    · exact ⟨1, zero_lt_one, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
    · have hTr : 0 < Tmax.toReal := ENNReal.toReal_pos hTmax_pos.ne' hlt.ne
      exact ⟨Tmax.toReal / 2, half_pos hTr,
        (ENNReal.ofReal_lt_iff_lt_toReal (half_pos hTr).le hlt.ne).mpr (half_lt_self hTr)⟩
  have hu_sol1 := isGeneralMildSolutionOn_maximalGeneralMildSolution hn hf kp.hp₁_one hf₀ hg
    kp.hp₂_one hg₀ hγ₁ hT₁ u₀ hT₁max
  have hu₀_q : MemLp (u₀ : HeisenbergGroupN n → ℝ) (ENNReal.ofReal kp.q) volume :=
    memLp_of_memLp_of_zeroAtInfty u₀ (zero_lt_one.trans kp.hqsc_one) kp.hqsc_lt_q.le hu₀_qsc
  obtain ⟨hu_qsc_mem, uLocQsc, huLocQsc_cont, huLocQsc_ae⟩ :=
    memLp_and_continuousOn_lp_maximalGeneralMildSolution hn hf kp.hp₁_one hf₀ hg kp.hp₂_one
      hg₀ hγ₁ kp.hqsc_one.le hu₀_qsc
  obtain ⟨hu_q_mem, uLocQ, huLocQ_cont, huLocQ_ae⟩ :=
    memLp_and_continuousOn_lp_maximalGeneralMildSolution hn hf kp.hp₁_one hf₀ hg kp.hp₂_one
      hg₀ hγ₁ hq_one hu₀_q
  have hloc0 : uLocQsc 0 = u₀_qsc := by
    apply Lp.ext
    have hu0 : maximalGeneralMildSolution hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀ γ u₀ 0 =
        u₀ := by
      simpa [duhamelOperator_def] using hu_sol1.2 0 ⟨le_rfl, hT₁.le⟩
    have hae0 := huLocQsc_ae 0 le_rfl (by simpa using hTmax_pos)
    rw [hu0] at hae0
    exact hae0.symm.trans hu₀_qsc.coeFn_toLp.symm
  have h1_le_D := one_le_katoDispConst n hn
  have hu0_norm_lt : ‖uLocQsc 0‖ < η_u₀ + 1 := by
    rw [hloc0]
    have h1 : ‖u₀_qsc‖ ≤ η_u₀ := by
      dsimp [η_u₀]
      calc ‖u₀_qsc‖ = 1 * ‖u₀_qsc‖ := (one_mul _).symm
        _ ≤ katoDispConst n hn * ‖u₀_qsc‖ := mul_le_mul_of_nonneg_right h1_le_D (norm_nonneg _)
    linarith
  have hsub_D : Icc 0 T₁ ⊆ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < Tmax} := fun t ht ↦
    ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hT₁max⟩
  have hcont_norm : ContinuousWithinAt (fun t ↦ ‖uLocQsc t‖) (Icc 0 T₁) 0 :=
    ((huLocQsc_cont.mono hsub_D).continuousWithinAt ⟨le_rfl, hT₁.le⟩).norm
  obtain ⟨δ_q, hδ_q, hδ_q_ball⟩ := Metric.continuousWithinAt_iff.mp hcont_norm
    ((η_u₀ + 1 - ‖uLocQsc 0‖) / 2) (half_pos (sub_pos.mpr hu0_norm_lt))
  let δ_qsc := min T₁ (δ_q / 2)
  have hδ_qsc : 0 < δ_qsc := lt_min hT₁ (half_pos hδ_q)
  have hqsc_bdd : ∀ t ∈ Icc 0 δ_qsc, ‖uLocQsc t‖ ≤ η_u₀ + 1 := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · exact hu0_norm_lt.le
    · have ht_mem : t ∈ Icc 0 T₁ := ⟨ht.1, le_trans ht.2 (min_le_left _ _)⟩
      have hd : dist t 0 < δ_q := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact (le_trans ht.2 (min_le_right _ _)).trans_lt (half_lt_self hδ_q)
      have h1 := (hδ_q_ball ht_mem hd).le
      rw [Real.dist_eq] at h1
      linarith [le_abs_self (‖uLocQsc t‖ - ‖uLocQsc 0‖)]
  obtain ⟨M_c0₀, hMc0₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_sol1.1
  let M_c0 : ℝ := max M_c0₀ 0
  have hMc0 : 0 ≤ M_c0 := le_max_right _ _
  have hu_c0_bdd : ∀ t ∈ Icc 0 T₁, ‖u t‖ ≤ M_c0 := fun t ht ↦
    (hMc0₀ t ht).trans (le_max_left _ _)
  have hqsc_pos : 0 < qsc := zero_lt_one.trans kp.hqsc_one
  let M_loc : ℝ := (η_u₀ + 1) ^ (qsc / kp.q) * M_c0 ^ (1 - qsc / kp.q)
  have hM_loc : 0 ≤ M_loc := by
    have hη_nn : 0 ≤ η_u₀ + 1 := by have := katoDispConst_pos n hn; positivity
    have hθ_nn : 0 ≤ qsc / kp.q := div_nonneg hqsc_pos.le (hqsc_pos.trans kp.hqsc_lt_q).le
    have h1θ_nn : 0 ≤ 1 - qsc / kp.q := sub_nonneg.mpr
      ((div_le_one (hqsc_pos.trans kp.hqsc_lt_q)).mpr kp.hqsc_lt_q.le)
    dsimp [M_loc]
    exact mul_nonneg (Real.rpow_nonneg hη_nn _) (Real.rpow_nonneg hMc0 _)
  have hq_loc_bdd : ∀ t ∈ Ioo 0 δ_qsc, ‖uLocQ t‖ ≤ M_loc := fun t ht ↦ by
    have ht1 : t ∈ Icc 0 T₁ := ⟨ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
    have htmax : ENNReal.ofReal t < Tmax := (ENNReal.ofReal_le_ofReal ht1.2).trans_lt hT₁max
    have hu_q := hu_q_mem t ht.1.le htmax
    have hu_qsc := hu_qsc_mem t ht.1.le htmax
    have hinterp := eLpNorm_interpolation_of_zeroAtInfty (u t) hqsc_pos kp.hqsc_lt_q.le hu_qsc
    have hnq : ‖uLocQ t‖ = (eLpNorm (u t : HeisenbergGroupN n → ℝ) (ENNReal.ofReal kp.q)
        volume).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae (huLocQ_ae t ht.1.le htmax).symm]
    have hnqsc : ‖uLocQsc t‖ = (eLpNorm (u t : HeisenbergGroupN n → ℝ) (ENNReal.ofReal qsc)
        volume).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae (huLocQsc_ae t ht.1.le htmax).symm]
    rw [← hnq, ← hnqsc] at hinterp
    have h1θ : 0 ≤ 1 - qsc / kp.q := sub_nonneg.mpr
      ((div_le_one (hqsc_pos.trans kp.hqsc_lt_q)).mpr kp.hqsc_lt_q.le)
    have hθ : 0 ≤ qsc / kp.q := div_nonneg hqsc_pos.le (hqsc_pos.trans kp.hqsc_lt_q).le
    have hp1 := Real.rpow_le_rpow (norm_nonneg _)
      (hqsc_bdd t ⟨ht.1.le, ht.2.le⟩) hθ
    have hp2 := Real.rpow_le_rpow (norm_nonneg _) (hu_c0_bdd t ht1) h1θ
    exact hinterp.trans (mul_le_mul hp1 hp2 (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (by have := katoDispConst_pos n hn; positivity) _))
  let T₀ := min δ_qsc ((δ / (M_loc + 1)) ^ (kp.β⁻¹))
  have hT₀ : 0 < T₀ := lt_min hδ_qsc (Real.rpow_pos_of_pos (by positivity) _)
  have hT₀_qsc : T₀ ≤ δ_qsc := min_le_left _ _
  have hT₀_T₁ : T₀ ≤ T₁ := hT₀_qsc.trans (min_le_left _ _)
  have hT₀_max : ENNReal.ofReal T₀ < Tmax := (ENNReal.ofReal_le_ofReal hT₀_T₁).trans_lt hT₁max
  have hq_loc_w : ∀ t ∈ Ioo 0 T₀, t ^ kp.β * ‖uLocQ t‖ ≤ δ := fun t ht ↦ by
    have hpow : t ^ kp.β ≤ δ / (M_loc + 1) := by
      calc t ^ kp.β ≤ (((δ / (M_loc + 1)) ^ (kp.β⁻¹))) ^ kp.β :=
            Real.rpow_le_rpow ht.1.le (ht.2.le.trans (min_le_right _ _)) kp.hβ_pos.le
        _ = δ / (M_loc + 1) := Real.rpow_inv_rpow (by positivity) kp.hβ_pos.ne'
    calc t ^ kp.β * ‖uLocQ t‖ ≤ (δ / (M_loc + 1)) * M_loc :=
          mul_le_mul hpow (hq_loc_bdd t ⟨ht.1, ht.2.trans_le hT₀_qsc⟩) (norm_nonneg _)
            (by positivity)
      _ = δ * (M_loc / (M_loc + 1)) := by ring
      _ ≤ δ * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) hδ_pos.le
      _ = δ := mul_one δ
  have heq_small : ∀ (t : ℝ) (ht : t ∈ Ioo 0 T₀), uLocQ t = (u_kato.toFun ⟨t, ht.1⟩).toLpQ :=
    eq_katoFixedPoint_of_local_solution hn hf hf₀ hg hg₀ hγ₁ kp u₀ hu₀_qsc hδ_pos hδ_le_4
      hsmall hη_small hM_loc
      (huLocQ_m := (huLocQ_cont.mono (show Ioo 0 T₀ ⊆ _ from fun _ ht ↦
        ⟨ht.1.le, (ENNReal.ofReal_le_ofReal (ht.2.le.trans hT₀_T₁)).trans_lt
          hT₁max⟩)).aestronglyMeasurable measurableSet_Ioo)
      (huLocQsc_m := (huLocQsc_cont.mono (show Ioo 0 T₀ ⊆ _ from fun _ ht ↦
        ⟨ht.1.le, (ENNReal.ofReal_le_ofReal (ht.2.le.trans hT₀_T₁)).trans_lt
          hT₁max⟩)).aestronglyMeasurable measurableSet_Ioo)
      (fun s hs ↦ hq_loc_bdd s ⟨hs.1, hs.2.trans_le hT₀_qsc⟩) hq_loc_w
      (fun s hs ↦ hqsc_bdd s ⟨hs.1.le, hs.2.le.trans hT₀_qsc⟩)
      ⟨hu_sol1.1.mono (Icc_subset_Icc_right hT₀_T₁),
        fun s hs ↦ hu_sol1.2 s ⟨hs.1, hs.2.trans hT₀_T₁⟩⟩
      (fun s hs ↦ huLocQ_ae s hs.1.le ((ENNReal.ofReal_le_ofReal (hs.2.le.trans hT₀_T₁)).trans_lt
        hT₁max))
      (fun s hs ↦ huLocQsc_ae s hs.1.le ((ENNReal.ofReal_le_ofReal (hs.2.le.trans hT₀_T₁)).trans_lt
        hT₁max))
      hu_kato_mem hu_kato_fix
  let uQ : ℝ → Lp ℝ (ENNReal.ofReal kp.q) (volume : Measure (HeisenbergGroupN n)) :=
    katoToQExt u_kato
  have huQ_meas : AEStronglyMeasurable uQ (volume.restrict (Ioi 0)) :=
    katoToQExt_aestronglyMeasurable measurableSet_Ioi u_kato
  let Mq : ℝ := max M_loc (δ * (T₀ / 2) ^ (-kp.β))
  have hMq : 0 ≤ Mq := le_max_of_le_left hM_loc
  have huQ_bdd_all : ∀ s : ℝ, 0 < s → ‖uQ s‖ ≤ Mq := fun s hs ↦ by
    rw [show uQ s = (u_kato.toFun ⟨s, hs⟩).toLpQ from katoToQExt_of_mem u_kato hs]
    rcases lt_or_ge s T₀ with hs_lt | hs_ge
    · rw [← heq_small s ⟨hs, hs_lt⟩]
      exact (hq_loc_bdd s ⟨hs, hs_lt.trans_le hT₀_qsc⟩).trans (le_max_left _ _)
    · have hs2 : T₀ / 2 ≤ s := by linarith
      have hw : s ^ kp.β * ‖(u_kato.toFun ⟨s, hs⟩).toLpQ‖ ≤ δ := hu_kato_mem.1 ⟨s, hs⟩
      have hsp : ‖(u_kato.toFun ⟨s, hs⟩).toLpQ‖ ≤ δ * s ^ (-kp.β) := by
        simpa using weighted_rpow_le hδ_pos.le zero_le_one hs hw
      have hpow_le : s ^ (-kp.β) ≤ (T₀ / 2) ^ (-kp.β) :=
        Real.rpow_le_rpow_of_nonpos (half_pos hT₀) hs2 (by linarith [kp.hβ_pos])
      exact (hsp.trans (mul_le_mul_of_nonneg_left hpow_le hδ_pos.le)).trans (le_max_right _ _)
  have h_global_sol : ∀ T : ℝ, 0 < T →
      ∃ w : ℝ → C₀(HeisenbergGroupN n, ℝ),
        IsGeneralMildSolutionOn hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀ γ u₀ T w ∧
        ∀ t ∈ Ioo 0 T, (w t : HeisenbergGroupN n → ℝ) =ᵐ[volume] uQ t := by
    intro T hT
    refine exists_c0_mildSolution_of_kato_bound hn hf hf₀ hg hg₀ hγ₁ kp u₀ hu₀_qsc hT hMq
      (huQ_meas.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl))
      (fun s hs ↦ huQ_bdd_all s hs.1) fun t ht ↦ ?_
    have hfix_t := congrArg (fun z : KatoSpaceOn (Ioi (0 : ℝ)) n kp.q qsc kp.β ↦
      (z.toFun ⟨t, ht.1⟩).toLpQ) hu_kato_fix
    rw [katoDuhamelMapGeneral_toFun] at hfix_t
    have hadd : (freeHeatKatoFiber hn kp.hqsc_one.le kp.hqsc_lt_q.le u₀_qsc t +
        ∫ s in Ioo 0 t, katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp uQ t s).toLpQ =
        heisenbergHeatSemigroupToLp hn kp.hqsc_one.le kp.hqsc_lt_q.le t u₀_qsc +
        (∫ s in Ioo 0 t, katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp uQ t s).toLpQ := by
      change (freeHeatKatoFiber hn kp.hqsc_one.le kp.hqsc_lt_q.le u₀_qsc t).toLpQ + _ = _
      rw [freeHeatKatoFiber_toLpQ]
    rw [← hadd, show uQ t = (u_kato.toFun ⟨t, ht.1⟩).toLpQ from katoToQExt_of_mem u_kato ht.1]
    exact hfix_t.symm
  have hTmax_eq_top : Tmax = ⊤ := by
    rcases blowup_alternative_maximalGeneralMildSolution hn hf kp.hp₁_one hf₀ hg kp.hp₂_one
        hg₀ hγ₁ u₀ with
      ⟨htop, -⟩ | ⟨hlt, hlim, -⟩
    · exact htop
    · have hTr_pos : 0 < Tmax.toReal := ENNReal.toReal_pos hTmax_pos.ne' hlt.ne
      obtain ⟨w, hw_sol, -⟩ := h_global_sol (Tmax.toReal + 1) (by positivity)
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_sol.1
      have hev_le : ∀ᶠ t : ℝ in 𝓝[<] Tmax.toReal,
          sSup ((fun s : ℝ ↦ ‖u s‖) '' Ioo 0 t) ≤ B := by
        filter_upwards [Ioo_mem_nhdsLT hTr_pos] with t (ht : 0 < t ∧ t < Tmax.toReal)
        have htmax : ENNReal.ofReal t < Tmax :=
          (ENNReal.ofReal_lt_iff_lt_toReal ht.1.le hlt.ne).mpr ht.2
        have hsol_t := isGeneralMildSolutionOn_maximalGeneralMildSolution hn hf kp.hp₁_one hf₀ hg
          kp.hp₂_one hg₀ hγ₁ ht.1 u₀ htmax
        have heq_t := eq_on_of_isGeneralMildSolutionOn hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀
          hγ₁ ht.1 u₀ hsol_t
          ⟨hw_sol.1.mono (Icc_subset_Icc_right (by linarith)),
            fun s hs ↦ hw_sol.2 s ⟨hs.1, by linarith [hs.2]⟩⟩
        have hne : ((fun s : ℝ ↦ ‖u s‖) '' Ioo 0 t).Nonempty :=
          ⟨‖u (t / 2)‖, t / 2, ⟨by linarith, by linarith⟩, rfl⟩
        refine csSup_le hne ?_
        rintro _ ⟨s, hs, rfl⟩
        dsimp only [u]
        rw [heq_t ⟨hs.1.le, hs.2.le⟩]
        exact hB s ⟨hs.1.le, by linarith [hs.2]⟩
      have htop_lim := hlim.eventually_gt_atTop B
      obtain ⟨t, h1, h2⟩ := (hev_le.and htop_lim).exists
      dsimp only [u] at h1
      exact False.elim (lt_irrefl B (h2.trans_le h1))
  have h_is_glob : IsGlobalGeneralMildSolution hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀ γ u₀ u :=
    ⟨(continuousOn_maximalGeneralMildSolution hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀ hγ₁ u₀).mono
      (fun t (ht : 0 ≤ t) ↦ ⟨ht,
        by change ENNReal.ofReal t < Tmax; rw [hTmax_eq_top]; exact ENNReal.ofReal_lt_top⟩),
      fun T hT ↦ isGeneralMildSolutionOn_maximalGeneralMildSolution hn hf kp.hp₁_one hf₀ hg
        kp.hp₂_one hg₀ hγ₁ hT u₀
        (by change ENNReal.ofReal T < Tmax; rw [hTmax_eq_top]; exact ENNReal.ofReal_lt_top)⟩
  have hu_uniq : ∀ v : ℝ → C₀(HeisenbergGroupN n, ℝ),
      IsGlobalGeneralMildSolution hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀ γ u₀ v →
      ∀ t ≥ 0, v t = u t := fun v hv t ht ↦
    eq_on_of_isGeneralMildSolutionOn hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀ hγ₁
      (by positivity : 0 < t + 1) u₀ (hv.2 (t + 1) (by positivity))
      (h_is_glob.2 (t + 1) (by positivity)) ⟨ht, by linarith⟩
  have hu_ae_uQ : ∀ t > 0, (u t : HeisenbergGroupN n → ℝ) =ᵐ[volume] uQ t := fun t ht ↦ by
    obtain ⟨w, hw_sol, hw_ae⟩ := h_global_sol (t + 1) (by positivity)
    have heq_w := eq_on_of_isGeneralMildSolutionOn hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀ hγ₁
      (by positivity : 0 < t + 1) u₀ (h_is_glob.2 (t + 1) (by positivity)) hw_sol
      ⟨ht.le, by linarith⟩
    rw [heq_w]
    exact hw_ae t ⟨ht, by linarith⟩
  refine ⟨hTmax_eq_top, h_is_glob, hu_uniq, ⟨uQ, huQ_meas, hu_ae_uQ, fun t ht ↦ ?_,
      fun t ht ↦ (Lp.memLp (uQ t)).ae_eq (hu_ae_uQ t ht).symm⟩, ?_⟩
  · rw [show uQ t = (u_kato.toFun ⟨t, ht⟩).toLpQ from katoToQExt_of_mem u_kato ht]
    exact hu_kato_mem.1 ⟨t, ht⟩
  · have hlt_max : ∀ t : ℝ, ENNReal.ofReal t <
        maximalExistenceTime hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀ γ u₀ := fun t ↦ by
      change ENNReal.ofReal t < Tmax; rw [hTmax_eq_top]; exact ENNReal.ofReal_lt_top
    have hD_eq : {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t <
        maximalExistenceTime hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀ γ u₀} = Ici 0 := by
      ext t; simp [hlt_max t]
    refine ⟨uLocQsc, by simpa [hD_eq] using huLocQsc_cont,
      fun t ht ↦ huLocQsc_ae t ht (hlt_max t),
      fun t ht ↦ ?_,
      fun t ht ↦ hu_qsc_mem t ht (hlt_max t)⟩
    rcases ht.eq_or_lt with rfl | ht_pos
    · rw [hloc0] at hu0_norm_lt ⊢
      dsimp only [η_u₀, u₀_qsc] at hu0_norm_lt ⊢
      exact hu0_norm_lt.le
    · have hqsc_eq : uLocQsc t = (u_kato.toFun ⟨t, ht_pos⟩).toLpQsc := by
        apply Lp.ext
        have h1 := huLocQsc_ae t ht (hlt_max t)
        have h2 := hu_ae_uQ t ht_pos
        have h3 := (u_kato.toFun ⟨t, ht_pos⟩).ae_eq
        rw [show uQ t = (u_kato.toFun ⟨t, ht_pos⟩).toLpQ from katoToQExt_of_mem u_kato ht_pos]
          at h2
        exact h1.symm.trans (h2.trans h3)
      rw [hqsc_eq]
      exact hu_kato_mem.2 ⟨t, ht_pos⟩

/-- **Balanced-line global existence (Remark 1.1(a), (c))**: for $0 < \gamma < 1$,
$p_1 > p_1^*(n, \gamma)$, $p_2 = \tilde{p}_2(\gamma, p_1)$, and general power-Lipschitz
nonlinearities $f, g$ ($f(0) = g(0) = 0$), global existence and uniqueness in
$C([0, \infty), C_0(\mathbf{H}_n) \cap L^{q_{\mathrm{sc}}}(\mathbf{H}_n))$ hold under smallness
solely on $\|u_0\|_{L^{q_{\mathrm{sc}}}}$ (`FK22072025.tex`, Remark 1.1(a), (c)). -/
theorem global_existence_balanced_general (hn : 1 ≤ n) {c₁ c₂ γ p₁ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ (p2Tilde γ p₁) g) (hg₀ : g 0 = 0)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hp₁ : p1Star n γ < p₁) :
    let p₂ := p2Tilde γ p₁
    let qsc := qScaled n γ p₁ p₂
    ∃ ε₀ > 0, ∀ (u₀ : C₀(HeisenbergGroupN n, ℝ))
      (hu₀_qsc : MemLp (u₀ : HeisenbergGroupN n → ℝ) (ENNReal.ofReal qsc) volume),
      ‖hu₀_qsc.toLp u₀‖ ≤ ε₀ →
      let Tmax := maximalExistenceTime hn hf ((one_lt_p1Star hn hγ₀ hγ₁).trans hp₁) hf₀
        hg (one_lt_p2Tilde (by linarith : γ < 2) ((one_lt_p1Star hn hγ₀ hγ₁).trans hp₁)) hg₀ γ u₀
      let u := maximalGeneralMildSolution hn hf ((one_lt_p1Star hn hγ₀ hγ₁).trans hp₁) hf₀
        hg (one_lt_p2Tilde (by linarith : γ < 2) ((one_lt_p1Star hn hγ₀ hγ₁).trans hp₁)) hg₀ γ u₀
      Tmax = ⊤ ∧
      IsGlobalGeneralMildSolution hn hf ((one_lt_p1Star hn hγ₀ hγ₁).trans hp₁) hf₀
        hg (one_lt_p2Tilde (by linarith : γ < 2) ((one_lt_p1Star hn hγ₀ hγ₁).trans hp₁))
          hg₀ γ u₀ u ∧
      (∀ v : ℝ → C₀(HeisenbergGroupN n, ℝ),
        IsGlobalGeneralMildSolution hn hf ((one_lt_p1Star hn hγ₀ hγ₁).trans hp₁) hf₀
          hg (one_lt_p2Tilde (by linarith : γ < 2) ((one_lt_p1Star hn hγ₀ hγ₁).trans hp₁))
            hg₀ γ u₀ v →
        ∀ t ≥ 0, v t = u t) ∧
      ∃ uQsc : ℝ → Lp ℝ (ENNReal.ofReal qsc) (volume : Measure (HeisenbergGroupN n)),
        (let _ : Fact (1 ≤ ENNReal.ofReal qsc) := ⟨by
          simpa using ENNReal.ofReal_le_ofReal (one_lt_qScaled hn hγ₀ hγ₁ hp₁
            ((p1Star_lt_iff_p2StarStar_lt_p2Tilde hn hγ₀ hγ₁).mp hp₁)).le⟩
         ContinuousOn uQsc (Ici 0)) ∧
        (∀ t ≥ 0, (u t : HeisenbergGroupN n → ℝ) =ᵐ[volume] uQsc t) ∧
        (∀ t ≥ 0, MemLp (u t : HeisenbergGroupN n → ℝ) (ENNReal.ofReal qsc) volume) := by
  obtain ⟨kp⟩ := exists_katoParams hn hγ₀ hγ₁ hp₁
  obtain ⟨δ, _, _, ε₀, hε₀, hglob⟩ :=
    global_existence_balanced_kato_general hn hf hf₀ hg hg₀ hγ₁ kp zero_lt_one
  refine ⟨ε₀, hε₀, fun u₀ hu₀_qsc hu₀_le ↦ ?_⟩
  obtain ⟨hTmax, hsol, huniq, -, hqsc⟩ := hglob u₀ hu₀_qsc hu₀_le
  obtain ⟨uQsc, hcont, hae, _, hmem⟩ := hqsc
  exact ⟨hTmax, hsol, huniq, uQsc, hcont, hae, hmem⟩

/-- Pure-power specialization of `global_existence_balanced_general` on
$p_2 = \tilde{p}_2(\gamma, p_1)$ (`FK22072025.tex`, Remark 1.1(a)). -/
theorem global_existence_balanced (hn : 1 ≤ n) {γ p₁ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hp₁ : p1Star n γ < p₁) :
    let p₂ := p2Tilde γ p₁
    let qsc := qScaled n γ p₁ p₂
    ∃ ε₀ > 0, ∀ (u₀ : C₀(HeisenbergGroupN n, ℝ))
      (hu₀_qsc : MemLp (u₀ : HeisenbergGroupN n → ℝ) (ENNReal.ofReal qsc) volume),
      ‖hu₀_qsc.toLp u₀‖ ≤ ε₀ →
      let hp₁_one := (one_lt_p1Star hn hγ₀ hγ₁).trans hp₁
      let hp₂_one := one_lt_p2Tilde (by linarith : γ < 2) hp₁_one
      let u := maximalMildSolution hn hp₁_one hp₂_one γ u₀
      maximalExistenceTime hn (isPowerLipschitz_signedPower hp₁_one) hp₁_one (signedPower_zero p₁)
        (isPowerLipschitz_signedPower hp₂_one) hp₂_one (signedPower_zero p₂) γ u₀ = ⊤ ∧
      IsGlobalMildSolution hn hp₁_one hp₂_one γ u₀ u ∧
      (∀ v : ℝ → C₀(HeisenbergGroupN n, ℝ),
        IsGlobalMildSolution hn hp₁_one hp₂_one γ u₀ v → ∀ t ≥ 0, v t = u t) ∧
      ∃ uQsc : ℝ → Lp ℝ (ENNReal.ofReal qsc) (volume : Measure (HeisenbergGroupN n)),
        (let _ : Fact (1 ≤ ENNReal.ofReal qsc) := ⟨by
          simpa using ENNReal.ofReal_le_ofReal (one_lt_qScaled hn hγ₀ hγ₁ hp₁
            ((p1Star_lt_iff_p2StarStar_lt_p2Tilde hn hγ₀ hγ₁).mp hp₁)).le⟩
         ContinuousOn uQsc (Ici 0)) ∧
        (∀ t ≥ 0, (u t : HeisenbergGroupN n → ℝ) =ᵐ[volume] uQsc t) ∧
        (∀ t ≥ 0, MemLp (u t : HeisenbergGroupN n → ℝ) (ENNReal.ofReal qsc) volume) := by
  intro p₂ qsc
  have hp₁_one := (one_lt_p1Star hn hγ₀ hγ₁).trans hp₁
  have hp₂_one := one_lt_p2Tilde (by linarith : γ < 2) hp₁_one
  obtain ⟨ε₀, hε₀, hglob⟩ := global_existence_balanced_general hn
    (isPowerLipschitz_signedPower hp₁_one) (signedPower_zero p₁)
    (isPowerLipschitz_signedPower hp₂_one) (signedPower_zero p₂) hγ₀ hγ₁ hp₁
  refine ⟨ε₀, hε₀, fun u₀ hu₀_qsc hu₀_le ↦ ?_⟩
  obtain ⟨hTmax, hsol, huniq, uQsc, hcont, hae, hmem⟩ := hglob u₀ hu₀_qsc hu₀_le
  have hloc := local_existence_theorem hn hp₁_one hp₂_one hγ₁ u₀
  have hpure_glob : IsGlobalMildSolution hn hp₁_one hp₂_one γ u₀
      (maximalMildSolution hn hp₁_one hp₂_one γ u₀) := by
    rcases hloc.2.2.2.2.1 with ⟨-, h⟩ | ⟨hlt, -⟩
    · exact h
    · rw [hTmax] at hlt; exact False.elim (lt_irrefl (⊤ : ℝ≥0∞) hlt)
  have hpure_eq : ∀ t ≥ 0, maximalMildSolution hn hp₁_one hp₂_one γ u₀ t =
      maximalGeneralMildSolution hn (isPowerLipschitz_signedPower hp₁_one) hp₁_one
        (signedPower_zero p₁) (isPowerLipschitz_signedPower hp₂_one) hp₂_one
        (signedPower_zero p₂) γ u₀ t :=
    huniq (maximalMildSolution hn hp₁_one hp₂_one γ u₀) hpure_glob
  exact ⟨hTmax, hpure_glob, fun v hv t ht ↦ (huniq v hv t ht).trans (hpure_eq t ht).symm,
    uQsc, hcont,
    fun t ht ↦ by rw [hpure_eq t ht]; exact hae t ht,
    fun t ht ↦ by rw [hpure_eq t ht]; exact hmem t ht⟩

end GlobalBalancedExistence

end Papers.arxiv_2507_16411
