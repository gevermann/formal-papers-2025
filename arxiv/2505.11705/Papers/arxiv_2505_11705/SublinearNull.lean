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


public import Papers.arxiv_2505_11705.ResidualRatioAsymptotics
public import Papers.arxiv_2505_11705.SublinearBounds
public import Papers.arxiv_2505_11705.BoundariesAndPosterior

import PaperLib.Probability.Concentration.JohnsonLindenstrauss


/-!
# Sublinear-Regime Null Consistency and Discrepancy 3 Refutations

Null-model consistency for `FS`, `IPH`, `IP`, `Bayarri`, `ZS`, and `Liang` whenever
$p_k / n_k \to 0$, together with Discrepancy 3 refutations of the Appendix A.2 null rate
$1 - \mathcal{B}_{p0} = O_P(n^{-2})$ and Theorem 1(i) (plus the Bayarri et al. 2012 counterexample),
proved under standard Lean axioms for `arXiv:2505.11705v1` (Section 3.3.3 `\label{LBF}`,
Theorem 1(i) `\label{asymptoticLRM0b0}`, and Appendix A.2 `\label{secA2}`).
-/


public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2505_11705

/-! ### Section 1: Analytic, Measure-Theoretic, and Dimension Helpers -/

section Helpers

lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx.le, Real.log_pow]; norm_num
  linarith only [h1, h2]

lemma tendsto_two_mul_exp_neg {d : ℕ → ℝ} (hd : Tendsto d atTop atTop)
    {c d₀ : ℝ} (hc : 0 < c) (hd₀ : 0 < d₀) :
    Tendsto (fun k ↦ 2 * Real.exp (-(d k) * c / d₀)) atTop (𝓝 0) := by
  simp_rw [show ∀ k, -(d k) * c / d₀ = -(d k * c / d₀) from fun k ↦ by ring]
  simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atBot_iff.mpr ((hd.atTop_mul_const hc).atTop_div_const hd₀))).const_mul 2

lemma tendstoInProbToInfty_of_tendsto_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ}
    (h : ∀ M : ℝ, Tendsto (fun k ↦ P.real {ω | Z k ω ≤ M}) atTop (𝓝 0)) :
    TendstoInProbToInfty P Z atTop := by
  rw [tendstoInProbToInfty_iff]; intro M
  simpa only [ENNReal.ofReal_zero, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    using ENNReal.tendsto_ofReal (h M)

lemma not_tendstoInProbToInfty_of_frequently_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : ℕ → Ω → ℝ} {M c : ℝ} (hc : 0 < c)
    (hfreq : ∃ᶠ k in atTop, c ≤ P.real {ω | Z k ω ≤ M}) : ¬ TendstoInProbToInfty P Z atTop := by
  rw [tendstoInProbToInfty_iff]; intro hZ
  have hreal : Tendsto (fun k ↦ P.real {ω | Z k ω ≤ M}) atTop (𝓝 0) := by
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hZ M)
  obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually (hreal.eventually (Iio_mem_nhds hc))).exists
  exact absurd hk2 (not_lt.mpr hk1)

lemma not_isConsistentUnderNull_of_frequently_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : ℕ → Ω → ℝ} {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    (hfreq : ∃ᶠ k in atTop, c ≤ P.real {ω | ε ≤ |Z k ω|}) : ¬ IsConsistentUnderNull P Z := by
  rw [isConsistentUnderNull_iff, tendstoInMeasure_iff_norm]; intro hZ
  have hreal : Tendsto (fun k ↦ P.real {ω | ε ≤ |Z k ω|}) atTop (𝓝 0) := by
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero, Pi.zero_apply, sub_zero,
      Real.norm_eq_abs] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hZ ε hε)
  obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually (hreal.eventually (Iio_mem_nhds hc))).exists
  exact absurd hk2 (not_lt.mpr hk1)

lemma not_tendstoInMeasure_zero_of_tendstoInProbToInfty {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ}
    (hZ : TendstoInProbToInfty P Z atTop) : ¬ TendstoInMeasure P Z atTop 0 := by
  rw [tendstoInProbToInfty_iff] at hZ; rw [tendstoInMeasure_iff_norm]; intro h0
  have h1 : Tendsto (fun k ↦ P.real {ω | 1 ≤ |Z k ω|}) atTop (𝓝 0) := by
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero, Pi.zero_apply, sub_zero,
      Real.norm_eq_abs] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h0 1 zero_lt_one)
  have h2 : Tendsto (fun k ↦ P.real {ω | Z k ω ≤ 1}) atTop (𝓝 0) := by
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hZ 1)
  have hle : ∀ k, (1 : ℝ) ≤ P.real {ω | 1 ≤ |Z k ω|} + P.real {ω | Z k ω ≤ 1} := fun k ↦ by
    have hu : (Set.univ : Set Ω) ⊆ {ω | 1 ≤ |Z k ω|} ∪ {ω | Z k ω ≤ 1} := fun ω _ ↦
      if h : Z k ω ≤ 1 then Or.inr h else Or.inl ((not_le.mp h).le.trans (le_abs_self (Z k ω)))
    simpa only [measureReal_def, measure_univ, ENNReal.toReal_one] using
      (measureReal_mono hu (measure_ne_top P _)).trans (measureReal_union_le _ _)
  obtain ⟨k, hk⟩ := ((h1.add h2).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) + 0 < 1))).exists
  linarith only [hle k, hk]

lemma one_sub_le_measureReal_of_union_univ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E A : Set Ω} (hEA : Set.univ ⊆ E ∪ A) :
    1 - P.real E ≤ P.real A := by
  have hm := (measureReal_mono hEA (measure_ne_top P _)).trans (measureReal_union_le E A)
  rw [measureReal_def, measure_univ, ENNReal.toReal_one] at hm; linarith only [hm]

lemma sublinear_dim_facts {ιSeq κSeq : ℕ → Type*}
    [∀ k, Fintype (ιSeq k)] [∀ k, Fintype (κSeq k)] (hp : ∀ k, 2 ≤ Fintype.card (κSeq k))
    (hcard : ∀ k, Fintype.card (κSeq k) ≤ Fintype.card (ιSeq k))
    (hpn : Tendsto (fun k ↦ ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) /
      (Fintype.card (ιSeq k) : ℝ)) atTop (𝓝 0)) :
    (∀ k, Nonempty (ιSeq k)) ∧ Tendsto (fun k ↦ Fintype.card (ιSeq k)) atTop atTop ∧
    Tendsto (fun k ↦ (Fintype.card (κSeq k) : ℝ) / (Fintype.card (ιSeq k) : ℝ)) atTop (𝓝 0) ∧
    (∀ᶠ k in atTop, 2 * Fintype.card (κSeq k) ≤ Fintype.card (ιSeq k)) ∧
    Tendsto (fun k ↦ Fintype.card (ιSeq k) - Fintype.card (κSeq k)) atTop atTop ∧
    Tendsto (fun k ↦ (Fintype.card (ιSeq k) : ℝ) /
      ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ)) atTop atTop := by
  have hne : ∀ k, Nonempty (ιSeq k) :=
    fun k ↦ Fintype.card_pos_iff.mp (by have := hp k; have := hcard k; omega)
  have hinv_n : Tendsto (fun k ↦ (1 : ℝ) / (Fintype.card (ιSeq k) : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpn (fun _ ↦ by positivity)
      fun k ↦ div_le_div_of_nonneg_right
        (by exact_mod_cast (show 1 ≤ Fintype.card (κSeq k) - 1 by have := hp k; omega))
        (Nat.cast_nonneg _)
  have hn_top : Tendsto (fun k ↦ Fintype.card (ιSeq k)) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    have hlt_ev := hinv_n.eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / ((max b 1 : ℕ) : ℝ)))
    obtain ⟨k₀, hk₀⟩ := hlt_ev.exists_forall_of_atTop; refine ⟨k₀, fun k hk ↦ ?_⟩
    have hlt := hk₀ k hk
    rw [one_div, one_div, inv_lt_inv₀
      (Nat.cast_pos.mpr (by have := hp k; have := hcard k; omega)) (by positivity)] at hlt
    exact le_trans (le_max_left b 1) (by exact_mod_cast hlt.le)
  have hkn : Tendsto (fun k ↦ (Fintype.card (κSeq k) : ℝ) /
      (Fintype.card (ιSeq k) : ℝ)) atTop (𝓝 0) := by
    refine (by simpa only [add_zero] using hpn.add hinv_n : Tendsto (fun k ↦
      ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) / (Fintype.card (ιSeq k) : ℝ) +
      (1 : ℝ) / (Fintype.card (ιSeq k) : ℝ)) atTop (𝓝 0)).congr fun k ↦ ?_
    have hr : (((Fintype.card (κSeq k) - 1) + 1 : ℕ) : ℝ) = (Fintype.card (κSeq k) : ℝ) :=
      by exact_mod_cast (by have := hp k; omega : Fintype.card (κSeq k) - 1 + 1 = _)
    push_cast at hr; rw [← hr, add_div]
  have h2card : ∀ᶠ k in atTop, 2 * Fintype.card (κSeq k) ≤ Fintype.card (ιSeq k) := by
    filter_upwards [hkn.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
    have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (by have := hp k; have := hcard k; omega))).mp hk
    exact_mod_cast (by linarith only [h1] :
      2 * (Fintype.card (κSeq k) : ℝ) ≤ (Fintype.card (ιSeq k) : ℝ))
  have hdR_top : Tendsto (fun k ↦ Fintype.card (ιSeq k) - Fintype.card (κSeq k)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦
      let ⟨k₀, hk₀⟩ :=
        (h2card.and (hn_top.eventually (eventually_ge_atTop (2 * b)))).exists_forall_of_atTop
      ⟨k₀, fun k hk ↦ by have := (hk₀ k hk).1; have := (hk₀ k hk).2; omega⟩
  have hnp_top : Tendsto (fun k ↦ (Fintype.card (ιSeq k) : ℝ) /
      ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ)) atTop atTop := by
    have hpos : ∀ k, 0 < ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) / (Fintype.card (ιSeq k) : ℝ) :=
      fun k ↦ div_pos (Nat.cast_pos.mpr (by have := hp k; omega))
        (Nat.cast_pos.mpr (by have := hp k; have := hcard k; omega))
    exact (tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hpn, Eventually.of_forall hpos⟩)).congr
      fun k ↦ by dsimp [Function.comp_def]; rw [inv_div]
  exact ⟨hne, hn_top, hkn, h2card, hdR_top, hnp_top⟩

lemma sublinear_dim_facts_of_log {ιSeq κSeq : ℕ → Type*}
    [∀ k, Fintype (ιSeq k)] [∀ k, Fintype (κSeq k)] (hp : ∀ k, 2 ≤ Fintype.card (κSeq k))
    (hcard : ∀ k, Fintype.card (κSeq k) ≤ Fintype.card (ιSeq k))
    (hpn_log : Tendsto (fun k ↦ ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) *
      Real.log (Fintype.card (ιSeq k) : ℝ) / (Fintype.card (ιSeq k) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ Fintype.card (ιSeq k)) atTop atTop ∧
    Tendsto (fun k ↦ ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) /
      (Fintype.card (ιSeq k) : ℝ)) atTop (𝓝 0) := by
  have hn_top : Tendsto (fun k ↦ Fintype.card (ιSeq k)) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b; set B : ℕ := max b 2
    obtain ⟨k₀, hk₀⟩ := (hpn_log.eventually
      (Iio_mem_nhds (div_pos (Real.log_pos one_lt_two) (by positivity) :
        0 < Real.log 2 / (B : ℝ)))).exists_forall_of_atTop
    refine ⟨k₀, fun k hk ↦ ?_⟩; by_contra! hlt
    have hn2 : 2 ≤ Fintype.card (ιSeq k) := by have := hp k; have := hcard k; omega
    have hn_pos : (0 : ℝ) < (Fintype.card (ιSeq k) : ℝ) := by positivity
    have hlog := Real.log_le_log zero_lt_two
      (by simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hn2)
    have hp1 : (1 : ℝ) ≤ ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) :=
      by exact_mod_cast (by have := hp k; omega : 1 ≤ Fintype.card (κSeq k) - 1)
    have hmul : Real.log 2 ≤ ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) *
        Real.log (Fintype.card (ιSeq k) : ℝ) := by
      simpa only [one_mul] using mul_le_mul hp1 hlog (Real.log_pos one_lt_two).le (by positivity)
    have hle : Real.log 2 / (B : ℝ) ≤ ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) *
        Real.log (Fintype.card (ιSeq k) : ℝ) / (Fintype.card (ιSeq k) : ℝ) :=
      (div_le_div_of_nonneg_left (Real.log_pos one_lt_two).le hn_pos
        (by exact_mod_cast (hlt.le.trans (le_max_left b 2)))).trans
        (div_le_div_of_nonneg_right hmul hn_pos.le)
    linarith only [hle, hk₀ k hk]
  have hpn : Tendsto (fun k ↦ ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) /
      (Fintype.card (ιSeq k) : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hpn_log.const_mul (Real.log 2)⁻¹)
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [hn_top.eventually (eventually_ge_atTop 2)] with k hk
    have hlog2 : 1 ≤ (Real.log 2)⁻¹ * Real.log (Fintype.card (ιSeq k) : ℝ) := by
      have hl := Real.log_le_log zero_lt_two
        (by simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hk)
      rw [← mul_inv_cancel₀ (Real.log_pos one_lt_two).ne', mul_comm (Real.log 2)]
      exact mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr (Real.log_pos one_lt_two).le)
    simpa only [mul_left_comm, mul_div_assoc] using div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (Nat.cast_nonneg (Fintype.card (κSeq k) - 1)) hlog2)
      (Nat.cast_nonneg (Fintype.card (ιSeq k)))
  exact ⟨hn_top, hpn⟩

lemma tendsto_mul_log_div_zero_of_poly_growth {nSeq pSeq : ℕ → ℕ}
    (hn_top : Tendsto nSeq atTop atTop)
    (hp_poly : ∃ C b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ k, (pSeq k : ℝ) ≤ C * (nSeq k : ℝ) ^ b) :
    Tendsto (fun k ↦ (pSeq k : ℝ) * Real.log (nSeq k : ℝ) / (nSeq k : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C, b, _, hb1, hC⟩ := hp_poly
  set C' : ℝ := max C 0; set α : ℝ := (1 - b) / 2; have hα : 0 < α := by dsimp [α]; linarith [hb1]
  have hbound : Tendsto (fun k ↦ (C' / α) * (nSeq k : ℝ) ^ (-α)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using ((tendsto_rpow_neg_atTop hα).comp
      (tendsto_natCast_atTop_atTop.comp hn_top)).const_mul (C' / α)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
  · filter_upwards [hn_top.eventually (eventually_ge_atTop 1)] with k hk
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast hk))) (by positivity)
  · filter_upwards [hn_top.eventually (eventually_ge_atTop 1)] with k hk
    have hn_pos : (0 : ℝ) < (nSeq k : ℝ) := by exact_mod_cast hk
    have hlog : Real.log (nSeq k : ℝ) ≤ α⁻¹ * (nSeq k : ℝ) ^ α := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos α)
      rw [Real.log_rpow hn_pos α] at h1
      have h2 : Real.log (nSeq k : ℝ) ≤ α⁻¹ * (α * Real.log (nSeq k : ℝ)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
      exact h2.trans (mul_le_mul_of_nonneg_left (by linarith only [h1]) (inv_nonneg.mpr hα.le))
    have hpk : (pSeq k : ℝ) ≤ C' * (nSeq k : ℝ) ^ b :=
      (hC k).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hn_pos.le _))
    calc (pSeq k : ℝ) * Real.log (nSeq k : ℝ) / (nSeq k : ℝ)
        ≤ (C' * (nSeq k : ℝ) ^ b) * (α⁻¹ * (nSeq k : ℝ) ^ α) / (nSeq k : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul hpk hlog (Real.log_nonneg (by exact_mod_cast hk))
            (mul_nonneg (le_max_right C 0) (Real.rpow_nonneg hn_pos.le _))) hn_pos.le
      _ = (C' / α) * ((nSeq k : ℝ) ^ b * (nSeq k : ℝ) ^ α * (nSeq k : ℝ) ^ (-1 : ℝ)) := by
          rw [Real.rpow_neg_one]; ring
      _ = (C' / α) * (nSeq k : ℝ) ^ (-α) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 2; dsimp [α]; ring

private lemma pow_exp_div_sqrt_lt (pSeq : ℕ → ℕ) {f : ℕ → ℝ} (hp : ∀ k, 1 ≤ pSeq k)
    (hf : Tendsto f atTop atTop) (K ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, (Real.exp K / Real.sqrt (f k)) ^ pSeq k < ε := by
  have hlim : Tendsto (fun k ↦ Real.exp K / Real.sqrt (f k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using
      (tendsto_const_nhds (x := Real.exp K)).div_atTop (Real.tendsto_sqrt_atTop.comp hf)
  filter_upwards [hlim.eventually (Iio_mem_nhds (lt_min hε one_pos))] with k hkb
  have hpow := pow_le_pow_of_le_one (by positivity) (hkb.le.trans (min_le_right _ _)) (hp k)
  rw [pow_one] at hpow; exact hpow.trans_lt (hkb.trans_le (min_le_left _ _))

private lemma tendsto_div_add_const_atTop {nSeq pSeq : ℕ → ℕ} (hp : ∀ k, 1 ≤ pSeq k)
    (hnp : Tendsto (fun k ↦ (nSeq k : ℝ) / (pSeq k : ℝ)) atTop atTop) {c a : ℝ} (ha : 0 < a)
    (hc : 0 ≤ c) : Tendsto (fun k ↦ a * (nSeq k : ℝ) / ((pSeq k : ℝ) + c)) atTop atTop := by
  refine tendsto_atTop_mono (fun k ↦ ?_) (hnp.const_mul_atTop (by positivity : 0 < a / (1 + c)))
  have hp1 : (1 : ℝ) ≤ (pSeq k : ℝ) := by exact_mod_cast hp k
  rw [div_mul_div_comm]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [hp1, hc])

end Helpers

/-! ### Section 2: Sublinear Null-Model Consistency (`p_k / n_k → 0`) -/

section SublinearNullConsistency

private lemma isConsistentUnderNull_of_nullScale_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ιSeq κSeq : ℕ → Type*} [∀ k, Fintype (ιSeq k)] [∀ k, Fintype (κSeq k)]
    [∀ k, DecidableEq (ιSeq k)] [∀ k, DecidableEq (κSeq k)]
    (XSeq : ∀ k, Matrix (ιSeq k) (κSeq k) ℝ) (βSeq : ∀ k, κSeq k → ℝ) (σSeq : ℕ → ℝ)
    (YSeq : ∀ k, Ω → EuclideanSpace ℝ (ιSeq k))
    (hY : ∀ k, HasLaw (YSeq k) (linearModelLaw (XSeq k) (βSeq k) (σSeq k)) P)
    (hX : ∀ k, Function.Injective (XSeq k).mulVec)
    (h1 : ∀ k, onesVec (ιSeq k) ∈ designSubspace (XSeq k)) (hσ : ∀ k, σSeq k ≠ 0)
    (h0 : ∀ k, (designSubspace (XSeq k) ⊓ (interceptSubspace (ιSeq k))ᗮ).starProjection
      (WithLp.toLp 2 (XSeq k *ᵥ βSeq k)) = 0) (hp : ∀ k, 2 ≤ Fintype.card (κSeq k))
    (hcard : ∀ k, Fintype.card (κSeq k) ≤ Fintype.card (ιSeq k))
    (hpn : Tendsto (fun k ↦ ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) /
      (Fintype.card (ιSeq k) : ℝ)) atTop (𝓝 0))
    (bf : ℕ → ℕ → ℝ → ℝ) (hbf_pos : ∀ {n p : ℕ} {b : ℝ}, 1 ≤ n → p ≤ n → 0 < b → 0 < bf n p b)
    (U : ℝ → ℕ → ℕ → ℝ)
    (hbf_le : ∀ {n p : ℕ} {b K : ℝ}, 1 ≤ n → p ≤ n → 1 / 2 ≤ b → b ≤ 1 →
      ((n : ℝ) - 1) * (1 - b) ≤ K * (p : ℝ) → bf n p b ≤ U K n p)
    (hU : ∀ K : ℝ, 0 < K → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      U K (Fintype.card (ιSeq k)) (Fintype.card (κSeq k) - 1) < ε) :
    IsConsistentUnderNull P (fun k ω ↦ bf (Fintype.card (ιSeq k)) (Fintype.card (κSeq k) - 1)
      (residualRatioStat (XSeq k) (YSeq k ω))) := by
  let _ : IsProbabilityMeasure P := (hY 0).isProbabilityMeasure
  obtain ⟨hne, hn_top, _, h2card, hdR_top, _⟩ := sublinear_dim_facts hp hcard hpn
  rw [isConsistentUnderNull_iff]; refine tendstoInMeasure_const_of_tendsto_measureReal fun ε hε ↦ ?_
  rw [Metric.tendsto_atTop]; intro δ hδ; refine Filter.eventually_atTop.mp ?_
  set K : ℝ := 2 / δ; have hK : 0 < K := by positivity
  have hexp : Tendsto (fun k ↦ Real.exp (-((Fintype.card (ιSeq k) -
      Fintype.card (κSeq k) : ℕ) : ℝ) / 16)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using Real.tendsto_exp_atBot.comp
      (tendsto_neg_atBot_iff.mpr ((tendsto_natCast_atTop_atTop.comp hdR_top).atTop_div_const
        (by norm_num : (0 : ℝ) < 16)))
  have hKpn : Tendsto (fun k ↦ 4 * K * ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) /
      (Fintype.card (ιSeq k) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero] using (tendsto_const_nhds (x := 4 * K)).mul hpn
  filter_upwards [h2card, hn_top.eventually (eventually_ge_atTop 2),
    hexp.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < δ / 4)),
    hKpn.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hU (4 * K) (by positivity) ε hε] with k hk2 hnk hexp_k hKpn_k hU_k
  let _ := hne k; let n := Fintype.card (ιSeq k); let p := Fintype.card (κSeq k) - 1
  let dR := Fintype.card (ιSeq k) - Fintype.card (κSeq k)
  have hcard_lt : Fintype.card (κSeq k) < n := by have := hp k; omega
  have hn1 : 1 ≤ n := by omega
  have hpn_le : p ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have htail := measureReal_one_sub_residualRatioStat_ge_le_null (hY k) (hX k) (h1 k) (hσ k)
    (h0 k) hcard_lt (c := K * (p : ℝ)) (η := 1 / 2)
    (mul_pos hK (Nat.cast_pos.mpr (by have := hp k; omega))) (by norm_num) (by norm_num)
  have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by have := hp k; omega)).ne'
  have hpc : (p : ℝ) / (K * (p : ℝ)) = δ / 2 := by dsimp [K]; field_simp [hp_ne, hδ.ne']
  have hsub : {ω | ε ≤ |bf n p (residualRatioStat (XSeq k) (YSeq k ω)) - 0|} ⊆
      {ω | K * (p : ℝ) / ((1 - 1 / 2 : ℝ) * (dR : ℝ)) ≤
        1 - residualRatioStat (XSeq k) (YSeq k ω)} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, sub_zero] at hω ⊢; by_contra! hlt
    have h2dR : (n : ℝ) - 1 ≤ 2 * (dR : ℝ) := by
      have : (n : ℝ) ≤ 2 * (dR : ℝ) := by exact_mod_cast (show n ≤ 2 * dR by dsimp [n, dR]; omega)
      linarith only [this]
    have hdR_pos : (0 : ℝ) < (dR : ℝ) := Nat.cast_pos.mpr (by dsimp [dR, n]; omega)
    have h1_lt : 1 - residualRatioStat (XSeq k) (YSeq k ω) < 2 * K * (p : ℝ) / (dR : ℝ) := by
      simpa only [show K * (p : ℝ) / ((1 - 1 / 2 : ℝ) * (dR : ℝ)) =
        2 * K * (p : ℝ) / (dR : ℝ) by ring] using hlt
    have hnb : ((n : ℝ) - 1) * (1 - residualRatioStat (XSeq k) (YSeq k ω)) ≤ (4 * K) * (p : ℝ) :=
      calc ((n : ℝ) - 1) * (1 - residualRatioStat (XSeq k) (YSeq k ω))
          ≤ (2 * (dR : ℝ)) * (2 * K * (p : ℝ) / (dR : ℝ)) :=
            mul_le_mul h2dR h1_lt.le (sub_nonneg.mpr (residualRatioStat_le_one (hX k) (h1 k) _))
              (by positivity)
        _ = (4 * K) * (p : ℝ) := by field_simp [hdR_pos.ne']; ring
    have h1b : 1 - residualRatioStat (XSeq k) (YSeq k ω) ≤ 1 / 2 := by
      have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnk
      have hdiv1 := (le_div_iff₀' (by linarith only [h2] : 0 < (n : ℝ) - 1)).mpr hnb
      have hdiv2 : 4 * K * (p : ℝ) / ((n : ℝ) - 1) ≤ 8 * K * (p : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ (by linarith only [h2]) hn_pos]
        nlinarith only [show 0 ≤ 4 * K * (p : ℝ) by positivity,
          show 0 ≤ (n : ℝ) - 2 by linarith only [h2]]
      linarith only [hdiv1, hdiv2, hKpn_k,
        show 8 * K * (p : ℝ) / (n : ℝ) = 2 * (4 * K * (p : ℝ) / (n : ℝ)) by ring]
    have hpos_bf := hbf_pos hn1 hpn_le
      (by linarith only [h1b] : 0 < residualRatioStat (XSeq k) (YSeq k ω))
    have hle_bf := hbf_le hn1 hpn_le (by linarith only [h1b])
      (residualRatioStat_le_one (hX k) (h1 k) _) hnb
    rw [abs_of_pos hpos_bf] at hω; linarith only [hω, hle_bf, hU_k]
  rw [hpc, show -((dR : ℝ)) * (1 / 2 : ℝ) ^ 2 / 4 = -((dR : ℝ)) / 16 by ring] at htail
  have hle_bd :=
    (measureReal_mono hsub (measure_ne_top P _)).trans (htail.trans (add_le_add le_rfl hexp_k))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact hle_bd.trans_lt (by linarith only [hδ])

section SublinearNullLinear

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ιSeq κSeq : ℕ → Type*} [∀ k, Fintype (ιSeq k)] [∀ k, Fintype (κSeq k)]
  [∀ k, DecidableEq (ιSeq k)] [∀ k, DecidableEq (κSeq k)]
  (XSeq : ∀ k, Matrix (ιSeq k) (κSeq k) ℝ) (βSeq : ∀ k, κSeq k → ℝ) (σSeq : ℕ → ℝ)
  (YSeq : ∀ k, Ω → EuclideanSpace ℝ (ιSeq k))
  (hY : ∀ k, HasLaw (YSeq k) (linearModelLaw (XSeq k) (βSeq k) (σSeq k)) P)
  (hX : ∀ k, Function.Injective (XSeq k).mulVec)
  (h1 : ∀ k, onesVec (ιSeq k) ∈ designSubspace (XSeq k)) (hσ : ∀ k, σSeq k ≠ 0)
  (h0 : ∀ k, (designSubspace (XSeq k) ⊓ (interceptSubspace (ιSeq k))ᗮ).starProjection
    (WithLp.toLp 2 (XSeq k *ᵥ βSeq k)) = 0)
  (hp : ∀ k, 2 ≤ Fintype.card (κSeq k))
  (hcard : ∀ k, Fintype.card (κSeq k) ≤ Fintype.card (ιSeq k))
  (hpn : Tendsto (fun k ↦ ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) /
    (Fintype.card (ιSeq k) : ℝ)) atTop (𝓝 0))
include XSeq βSeq σSeq YSeq hY hX h1 hσ h0 hp hcard hpn

/-- Null-model consistency of `bayesFactorFS` when `p_k / n_k → 0`. -/
theorem isConsistentUnderNull_bayesFactorFS_sublinear :
    IsConsistentUnderNull P (fun k ω ↦ bayesFactorFS (Fintype.card (ιSeq k))
      (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) :=
  isConsistentUnderNull_of_nullScale_bound XSeq βSeq σSeq YSeq hY hX h1 hσ h0 hp hcard hpn
    bayesFactorFS (fun _ _ hb ↦ bayesFactorFS_pos hb)
    (fun K n p ↦ (Real.exp K / Real.sqrt (1 + (n : ℝ))) ^ p)
    (fun hn _ hb₀ hb₁ hK ↦ bayesFactorFS_le_of_nullScale hn hb₀ hb₁ hK)
    fun K _ ε hε ↦ pow_exp_div_sqrt_lt (fun k ↦ Fintype.card (κSeq k) - 1)
      (fun k ↦ by have := hp k; omega) (tendsto_atTop_add_const_left atTop 1
        (tendsto_natCast_atTop_atTop.comp (sublinear_dim_facts hp hcard hpn).2.1)) K ε hε

/-- Null-model consistency of `bayesFactorIPH` when `p_k / n_k → 0`. -/
theorem isConsistentUnderNull_bayesFactorIPH_sublinear :
    IsConsistentUnderNull P (fun k ω ↦ bayesFactorIPH (Fintype.card (ιSeq k))
      (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) :=
  isConsistentUnderNull_of_nullScale_bound XSeq βSeq σSeq YSeq hY hX h1 hσ h0 hp hcard hpn
    bayesFactorIPH (fun _ _ hb ↦ bayesFactorIPH_pos hb)
    (fun K n p ↦ (Real.exp K / Real.sqrt (1 + 2 * (n : ℝ) / ((p : ℝ) + 1))) ^ p)
    (fun hn _ hb₀ hb₁ hK ↦ bayesFactorIPH_le_of_nullScale hn hb₀ hb₁ hK)
    fun K _ ε hε ↦ pow_exp_div_sqrt_lt (fun k ↦ Fintype.card (κSeq k) - 1)
      (fun k ↦ by have := hp k; omega) (tendsto_atTop_add_const_left atTop 1
        (tendsto_div_add_const_atTop (fun k ↦ by have := hp k; omega)
          (sublinear_dim_facts hp hcard hpn).2.2.2.2.2 (by norm_num) zero_le_one)) K ε hε

/-- Null-model consistency of `bayesFactorIP` when `p_k / n_k → 0`. -/
theorem isConsistentUnderNull_bayesFactorIP_sublinear :
    IsConsistentUnderNull P (fun k ω ↦ bayesFactorIP (Fintype.card (ιSeq k))
      (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) := by
  have hratio : Tendsto (fun k ↦ (Fintype.card (ιSeq k) : ℝ) /
      (((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) + 2)) atTop atTop := by
    simpa only [one_mul] using tendsto_div_add_const_atTop (fun k ↦ by have := hp k; omega)
      (sublinear_dim_facts hp hcard hpn).2.2.2.2.2 one_pos (by norm_num : (0 : ℝ) ≤ 2)
  refine isConsistentUnderNull_of_nullScale_bound XSeq βSeq σSeq YSeq hY hX h1 hσ h0 hp hcard hpn
    bayesFactorIP (fun hn _ hb ↦ bayesFactorIP_pos hn hb)
    (fun K n p ↦ (Real.exp K / Real.sqrt (1 + (n : ℝ) / ((p : ℝ) + 2))) ^ p)
    (fun hn _ hb₀ hb₁ hK ↦ bayesFactorIP_le_of_nullScale hn hb₀ hb₁ hK)
    fun K _ ε hε ↦ pow_exp_div_sqrt_lt (fun k ↦ Fintype.card (κSeq k) - 1)
      (fun k ↦ by have := hp k; omega) (tendsto_atTop_add_const_left atTop 1 hratio) K ε hε

/-- Null-model consistency of `bayesFactorBayarri` when `p_k / n_k → 0`. -/
theorem isConsistentUnderNull_bayesFactorBayarri_sublinear :
    IsConsistentUnderNull P (fun k ω ↦ bayesFactorBayarri (Fintype.card (ιSeq k))
      (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) := by
  have h0' : Tendsto (fun k ↦ (Fintype.card (ιSeq k) : ℝ) /
      (1 + ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ))) atTop atTop := by
    have h := tendsto_div_add_const_atTop (fun k ↦ by have := hp k; omega)
      (sublinear_dim_facts hp hcard hpn).2.2.2.2.2 one_pos zero_le_one
    simpa only [one_mul, add_comm _ (1 : ℝ)] using h
  have hratio : Tendsto (fun k ↦ (1 + (Fintype.card (ιSeq k) : ℝ)) /
      (1 + ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ))) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ div_le_div_of_nonneg_right (by linarith) (by positivity)) h0'
  refine isConsistentUnderNull_of_nullScale_bound XSeq βSeq σSeq YSeq hY hX h1 hσ h0 hp hcard hpn
    bayesFactorBayarri (fun hn hpn' hb ↦ bayesFactorBayarri_pos hn hpn' hb)
    (fun K n p ↦ (Real.exp K / Real.sqrt ((1 + (n : ℝ)) / (1 + (p : ℝ)))) ^ p)
    (fun hn hpn' hb₀ hb₁ hK ↦ bayesFactorBayarri_le_of_nullScale hn hpn' hb₀ hb₁ hK)
    fun K _ ε hε ↦ pow_exp_div_sqrt_lt (fun k ↦ Fintype.card (κSeq k) - 1)
      (fun k ↦ by have := hp k; omega) hratio K ε hε

/-- Null-model consistency of `bayesFactorZS` when `p_k / n_k → 0`. -/
theorem isConsistentUnderNull_bayesFactorZS_sublinear :
    IsConsistentUnderNull P (fun k ω ↦ bayesFactorZS (Fintype.card (ιSeq k))
      (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) := by
  have hnp := (sublinear_dim_facts hp hcard hpn).2.2.2.2.2
  have hratio : Tendsto (fun k ↦ (Fintype.card (ιSeq k) : ℝ) /
      (((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) + 1)) atTop atTop := by
    simpa only [one_mul] using
      tendsto_div_add_const_atTop (fun k ↦ by have := hp k; omega) hnp one_pos zero_le_one
  have hsqrt_ratio : Tendsto (fun k ↦ 1 + Real.sqrt ((Fintype.card (ιSeq k) : ℝ) /
      (((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) + 1))) atTop atTop := by
    simpa only [Function.comp_def] using
      tendsto_atTop_add_const_left atTop 1 (Real.tendsto_sqrt_atTop.comp hratio)
  refine isConsistentUnderNull_of_nullScale_bound XSeq βSeq σSeq YSeq hY hX h1 hσ h0 hp hcard hpn
    bayesFactorZS (fun hn _ hb ↦ bayesFactorZS_pos hn hb)
    (fun K n p ↦ Real.sqrt 2 * Real.exp (K * (p : ℝ) - Real.sqrt ((n : ℝ) * ((p : ℝ) + 1)) / 4) +
      (Real.exp K / Real.sqrt (1 + Real.sqrt ((n : ℝ) / ((p : ℝ) + 1)))) ^ p)
    (fun hn _ hb₀ hb₁ hK ↦ bayesFactorZS_le_of_nullScale hn hb₀ hb₁ hK) fun K hK ε hε ↦ ?_
  have ht2 := pow_exp_div_sqrt_lt (fun k ↦ Fintype.card (κSeq k) - 1)
    (fun k ↦ by have := hp k; omega) hsqrt_ratio K (ε / 2) (half_pos hε)
  set C : ℝ := max 1 (Real.log (4 * Real.sqrt 2 / ε))
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hC_exp : Real.sqrt 2 * Real.exp (-C) < ε / 2 := by
    have h1 := (Real.log_le_iff_le_exp (by positivity)).mp
      (le_max_right (1 : ℝ) (Real.log (4 * Real.sqrt 2 / ε)))
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos C)]
    linarith only [(div_le_iff₀ hε).mp h1, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  filter_upwards [ht2, hnp.eventually (eventually_ge_atTop (16 * (K + C) ^ 2))] with k hk2 hk_np
  have hp1 : (1 : ℝ) ≤ ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) :=
    by exact_mod_cast (by have := hp k; omega : 1 ≤ Fintype.card (κSeq k) - 1)
  have h1 : 16 * (K + C) ^ 2 * ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) ≤
      (Fintype.card (ιSeq k) : ℝ) := (le_div_iff₀ (by positivity)).mp hk_np
  have hsqrt : 4 * (K + C) * ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) ≤
      Real.sqrt ((Fintype.card (ιSeq k) : ℝ) * (((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) + 1)) := by
    rw [← Real.sqrt_sq (mul_nonneg (by positivity) (Nat.cast_nonneg _))]
    exact Real.sqrt_le_sqrt (by nlinarith only [h1, hp1])
  have hexp1 : K * ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) -
      Real.sqrt ((Fintype.card (ιSeq k) : ℝ) * (((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) + 1)) / 4 ≤
      -C := by linarith only [hsqrt, mul_le_mul_of_nonneg_left hp1 hC.le]
  have h1' := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp1)
    (by positivity : 0 ≤ Real.sqrt 2)).trans_lt hC_exp
  linarith only [h1', hk2]

/-- Null-model consistency of `bayesFactorLiang` for all `p_k / n_k → 0` (Discrepancy 3),
proved via the three-way split `p_k ≤ M`, `M < p_k ≤ log n_k`, and `log n_k < p_k`. -/
theorem isConsistentUnderNull_bayesFactorLiang_sublinear :
    IsConsistentUnderNull P (fun k ω ↦ bayesFactorLiang (Fintype.card (ιSeq k))
      (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) := by
  let _ : IsProbabilityMeasure P := (hY 0).isProbabilityMeasure
  obtain ⟨hne, hn_top, _, h2card, hdR_top, hnp_top⟩ := sublinear_dim_facts hp hcard hpn
  rw [isConsistentUnderNull_iff]; refine tendstoInMeasure_const_of_tendsto_measureReal fun ε hε ↦ ?_
  rw [Metric.tendsto_atTop]; intro δ hδ; refine Filter.eventually_atTop.mp ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log (8 / δ) / (7 / 324)); let M : ℕ := max N 14
  have hM_exp : 2 * Real.exp (-(M : ℝ) * (7 / 324)) ≤ δ / 4 := by
    have hlog := ((div_lt_iff₀ (by norm_num : (0 : ℝ) < 7 / 324)).mp
      (hN.trans_le ((Nat.cast_le (α := ℝ)).mpr (le_max_left N 14)))).le
    have hmul := (div_le_iff₀ hδ).mp ((Real.log_le_iff_le_exp (by positivity)).mp hlog)
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith only [hmul]
  set K₀ : ℝ := max 1 (16 * (M : ℝ) / δ)
  have hK₀ : 0 < K₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hMK₀ : 4 * (M : ℝ) / K₀ ≤ δ / 4 := by
    rw [div_le_iff₀ hK₀]
    nlinarith only [le_max_right (1 : ℝ) (16 * (M : ℝ) / δ),
      show (δ / 4) * (16 * (M : ℝ) / δ) = 4 * (M : ℝ) by field_simp [hδ.ne']; ring, hδ]
  have hdR_cast : Tendsto (fun k ↦ ((Fintype.card (ιSeq k) - Fintype.card (κSeq k) : ℕ) : ℝ))
      atTop atTop := tendsto_natCast_atTop_atTop.comp hdR_top
  have hn_cast : Tendsto (fun k ↦ (Fintype.card (ιSeq k) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn_top
  have hexp_dR1 : Tendsto (fun k ↦ Real.exp (-((Fintype.card (ιSeq k) -
      Fintype.card (κSeq k) : ℕ) : ℝ) / 16)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using Real.tendsto_exp_atBot.comp
      (tendsto_neg_atBot_iff.mpr (hdR_cast.atTop_div_const (by norm_num : (0 : ℝ) < 16)))
  have hexp_dR2 := tendsto_two_mul_exp_neg hdR_cast (by norm_num : (0 : ℝ) < 7 / 324) one_pos
  have hbd_case1 : Tendsto (fun k ↦ 2 * Real.exp K₀ / Real.sqrt (Fintype.card (ιSeq k) : ℝ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def] using
      (tendsto_const_nhds (x := 2 * Real.exp K₀)).div_atTop (Real.tendsto_sqrt_atTop.comp hn_cast)
  have hbd_case2 : Tendsto (fun k ↦ (31 * Real.sqrt (Fintype.card (ιSeq k) : ℝ) + 2) /
      (2 * (Fintype.card (ιSeq k) : ℝ))) atTop (𝓝 0) := by
    have h1' : Tendsto (fun k ↦ (31 / 2 : ℝ) / Real.sqrt (Fintype.card (ιSeq k) : ℝ)) atTop (𝓝 0) :=
      by simpa only [Function.comp_def] using
        (tendsto_const_nhds (x := (31 / 2 : ℝ))).div_atTop (Real.tendsto_sqrt_atTop.comp hn_cast)
    have h2' : Tendsto (fun k ↦ (1 : ℝ) / (Fintype.card (ιSeq k) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hn_cast
    refine (by simpa only [add_zero] using h1'.add h2' :
      Tendsto (fun k ↦ (31 / 2 : ℝ) / Real.sqrt (Fintype.card (ιSeq k) : ℝ) +
        (1 : ℝ) / (Fintype.card (ιSeq k) : ℝ)) atTop (𝓝 0)).congr' ?_
    filter_upwards [hn_top.eventually (eventually_ge_atTop 1)] with k hk
    have hn_pos : (0 : ℝ) < (Fintype.card (ιSeq k) : ℝ) := by exact_mod_cast hk
    have hsq := Real.mul_self_sqrt hn_pos.le
    field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']; nlinarith only [hsq]
  have hlog_tail : Tendsto (fun k ↦ 2 * Real.exp (-(7 / 324) *
      Real.log (Fintype.card (ιSeq k) : ℝ))) atTop (𝓝 0) := by
    have h0' : Tendsto (fun k ↦ 2 * Real.exp (-(Real.log (Fintype.card (ιSeq k) : ℝ)) *
        (7 / 324) / 1)) atTop (𝓝 0) := by
      simpa only [Function.comp_def] using
        tendsto_two_mul_exp_neg (Real.tendsto_log_atTop.comp hn_cast)
          (by norm_num : (0 : ℝ) < 7 / 324) one_pos
    exact h0'.congr fun k ↦ by congr 2; ring
  have hK₀n : Tendsto (fun k ↦ K₀ / (Fintype.card (ιSeq k) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := K₀)).div_atTop hn_cast
  filter_upwards [h2card, hn_top.eventually (eventually_ge_atTop 2),
    hnp_top.eventually (eventually_ge_atTop 16),
    hexp_dR1.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < δ / 4)),
    hexp_dR2.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < δ / 4)),
    hbd_case1.eventually (Iio_mem_nhds hε), hbd_case2.eventually (Iio_mem_nhds hε),
    hlog_tail.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < δ / 4)),
    hK₀n.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
    k hk2 hnk hnp_16 hexp1 hexp2 hbd1 hbd2 hlogt hK₀n_k
  let _ := hne k; let n := Fintype.card (ιSeq k); let p := Fintype.card (κSeq k) - 1
  let dR := Fintype.card (ιSeq k) - Fintype.card (κSeq k)
  have hn1 : 1 ≤ n := by omega
  have hp1 : 1 ≤ p := by have := hp k; omega
  have hcard_lt : Fintype.card (κSeq k) < n := by have := hp k; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
  have hnp16 : 16 * (p : ℝ) ≤ (n : ℝ) := (le_div_iff₀ hp_pos).mp hnp_16
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnk
  have hdR_ge_p : (p : ℝ) ≤ (dR : ℝ) := by
    have hcast : ((dR + Fintype.card (κSeq k) : ℕ) : ℝ) = (n : ℝ) :=
      by exact_mod_cast (by dsimp [dR, n]; omega : dR + Fintype.card (κSeq k) = n)
    have hkp : (Fintype.card (κSeq k) : ℝ) = (p : ℝ) + 1 :=
      by exact_mod_cast (by have := hp k; omega : Fintype.card (κSeq k) = p + 1)
    push_cast at hcast; linarith only [hnp16, hcast, hkp, hn_ge2]
  have hp_div_nm1 : 2 * (p : ℝ) / ((n : ℝ) - 1) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by linarith only [hn_ge2])]; linarith only [hnp16, hn_ge2]
  have hdist : P.real {ω | ε ≤ |bayesFactorLiang n p (residualRatioStat (XSeq k) (YSeq k ω)) - 0|}
      ≤ δ / 2 := by
    by_cases hpM : p ≤ M
    · have htail := measureReal_card_mul_one_sub_residualRatioStat_ge_le_null (hY k) (hX k) (h1 k)
        (hσ k) (h0 k) hk2 hK₀
      have hsub : {ω | ε ≤ |bayesFactorLiang n p (residualRatioStat (XSeq k) (YSeq k ω)) - 0|} ⊆
          {ω | K₀ ≤ (n : ℝ) * (1 - residualRatioStat (XSeq k) (YSeq k ω))} := fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, sub_zero] at hω ⊢; by_contra! hlt
        have hb1 := residualRatioStat_le_one (hX k) (h1 k) (YSeq k ω)
        have h1b := ((le_div_iff₀' hn_pos).mpr hlt.le).trans hK₀n_k
        have hC : ((n : ℝ) - 1) * (1 - residualRatioStat (XSeq k) (YSeq k ω)) /
            (2 * residualRatioStat (XSeq k) (YSeq k ω)) ≤ K₀ := by
          have hnn : 0 ≤ 1 - residualRatioStat (XSeq k) (YSeq k ω) := by linarith only [hb1]
          calc ((n : ℝ) - 1) * (1 - residualRatioStat (XSeq k) (YSeq k ω)) /
                (2 * residualRatioStat (XSeq k) (YSeq k ω))
              ≤ (n : ℝ) * (1 - residualRatioStat (XSeq k) (YSeq k ω)) / (2 * (1 / 2)) :=
                div_le_div₀ (mul_nonneg (by linarith only [hn_ge2]) hnn)
                  (mul_le_mul_of_nonneg_right (by linarith only [hn_ge2]) hnn)
                  (by norm_num) (by linarith only [h1b])
            _ = (n : ℝ) * (1 - residualRatioStat (XSeq k) (YSeq k ω)) := by ring
            _ ≤ K₀ := hlt.le
        have hbf := bayesFactorLiang_le_exp_div_sqrt hn1 hp1 (by linarith only [h1b]) hb1 hC
        rw [abs_of_pos (bayesFactorLiang_pos hn1 (by linarith only [h1b]))] at hω
        linarith only [hω, hbf, hbd1]
      have hp_bd := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((Nat.cast_le (α := ℝ)).mpr hpM) (by norm_num)) hK₀.le).trans hMK₀
      exact (measureReal_mono hsub (measure_ne_top P _)).trans
        (htail.trans (by linarith only [hp_bd, hexp1]))
    · push Not at hpM; have hp14 : 14 ≤ p := by have := le_max_right N 14; omega
      have h_grow : ∀ {η : ℝ}, 0 ≤ η → η ≤ 1 → (p : ℝ) / 2 * η ^ 2 ≤ Real.log (n : ℝ) / 2 →
          (2 * Real.exp (-((p : ℝ)) * ((η / 3) ^ 2 / 2 - (η / 3) ^ 3 / 3) / 2) +
            2 * Real.exp (-((dR : ℝ)) * ((η / 3) ^ 2 / 2 - (η / 3) ^ 3 / 3) / 2) ≤ δ / 2) →
          P.real {ω | ε ≤ |bayesFactorLiang n p (residualRatioStat (XSeq k) (YSeq k ω)) - 0|} ≤
            δ / 2 := fun {η} hη0 hη1 hexp_ok htail_bd ↦ by
        have htail := measureReal_scaled_one_sub_residualRatioStat_eps_le_null (hY k) (hX k)
          (h1 k) (hσ k) (h0 k) (hp k) hcard_lt hη0 hη1
        have hsub : {ω | ε ≤ |bayesFactorLiang n p (residualRatioStat (XSeq k) (YSeq k ω)) - 0|} ⊆
            {ω | ((n : ℝ) - 1) * (1 - residualRatioStat (XSeq k) (YSeq k ω)) / (p : ℝ) < 1 - η ∨
              1 + η < ((n : ℝ) - 1) * (1 - residualRatioStat (XSeq k) (YSeq k ω)) / (p : ℝ)} := by
          intro ω hω; simp only [Set.mem_ofPred_eq, sub_zero] at hω ⊢; by_contra! hnot
          have hnb := (div_le_iff₀ hp_pos).mp hnot.2
          have hb1 := residualRatioStat_le_one (hX k) (h1 k) (YSeq k ω)
          have h1b : 1 - residualRatioStat (XSeq k) (YSeq k ω) ≤ 1 / 4 :=
            ((le_div_iff₀' (by linarith only [hn_ge2] : 0 < (n : ℝ) - 1)).mpr
              (hnb.trans (mul_le_mul_of_nonneg_right (by linarith only [hη1]) hp_pos.le))).trans
              hp_div_nm1
          have hbf :=
            bayesFactorLiang_le_exp_growing_p hn1 hp14 (by linarith only [h1b]) hb1 hη1 hnb
          have hsqrt_eq : Real.exp ((p : ℝ) / 2 * η ^ 2) ≤ Real.sqrt (n : ℝ) :=
            (Real.exp_le_exp.mpr hexp_ok).trans_eq (by
              rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos]; congr 1; ring)
          have hbf2 : bayesFactorLiang n p (residualRatioStat (XSeq k) (YSeq k ω)) ≤
              (31 * Real.sqrt (n : ℝ) + 2) / (2 * (n : ℝ)) :=
            hbf.trans (div_le_div_of_nonneg_right (by linarith only [hsqrt_eq]) (by positivity))
          rw [abs_of_pos (bayesFactorLiang_pos hn1 (by linarith only [h1b]))] at hω
          linarith only [hω, hbf2, hbd2]
        exact (measureReal_mono hsub (measure_ne_top P _)).trans (htail.trans htail_bd)
      by_cases hplog : (p : ℝ) ≤ Real.log (n : ℝ)
      · refine h_grow zero_le_one le_rfl (by nlinarith only [hplog]) ?_
        have hconst : ∀ a : ℝ, -a * ((1 / 3 : ℝ) ^ 2 / 2 - (1 / 3 : ℝ) ^ 3 / 3) / 2 =
            -a * (7 / 324) := fun a ↦ by ring
        rw [hconst, hconst]
        have h1_le : 2 * Real.exp (-((p : ℝ)) * (7 / 324)) ≤
            2 * Real.exp (-(M : ℝ) * (7 / 324)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (neg_le_neg (by exact_mod_cast hpM.le)) (by norm_num)))
            (by norm_num)
        have hexp2' : 2 * Real.exp (-((dR : ℝ)) * (7 / 324)) ≤ δ / 4 := by
          simpa only [div_one] using hexp2
        linarith only [h1_le, hM_exp, hexp2']
      · push Not at hplog; set η : ℝ := Real.sqrt (Real.log (n : ℝ) / (p : ℝ))
        have hη_sq : η ^ 2 = Real.log (n : ℝ) / (p : ℝ) :=
          Real.sq_sqrt (div_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) hp_pos.le)
        have hη1 : η ≤ 1 :=
          Real.sqrt_le_iff.mpr ⟨zero_le_one, by rw [one_pow, div_le_one hp_pos]; exact hplog.le⟩
        have hexp_ok : (p : ℝ) / 2 * η ^ 2 ≤ Real.log (n : ℝ) / 2 := by
          rw [hη_sq]; field_simp [hp_pos.ne']; rfl
        have hcubic : (7 / 162 : ℝ) * η ^ 2 ≤ (η / 3) ^ 2 / 2 - (η / 3) ^ 3 / 3 := by
          rw [show (η / 3) ^ 2 / 2 - (η / 3) ^ 3 / 3 = η ^ 2 * (1 / 18 - η / 81) by ring]
          nlinarith only [sq_nonneg η, hη1]
        have hrate : (7 / 324 : ℝ) * Real.log (n : ℝ) ≤
            (p : ℝ) * ((η / 3) ^ 2 / 2 - (η / 3) ^ 3 / 3) / 2 := by
          have h1 : (7 / 324 : ℝ) * ((p : ℝ) * η ^ 2) ≤
              (p : ℝ) * ((η / 3) ^ 2 / 2 - (η / 3) ^ 3 / 3) / 2 :=
            by nlinarith only [hcubic, hp_pos]
          rwa [hη_sq, mul_div_cancel₀ _ hp_pos.ne'] at h1
        have hrate_dR : (7 / 324 : ℝ) * Real.log (n : ℝ) ≤
            (dR : ℝ) * ((η / 3) ^ 2 / 2 - (η / 3) ^ 3 / 3) / 2 :=
          hrate.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdR_ge_p
            ((by positivity : (0 : ℝ) ≤ (7 / 162 : ℝ) * η ^ 2).trans hcubic)) (by norm_num))
        have h1_tail : 2 * Real.exp (-((p : ℝ)) * ((η / 3) ^ 2 / 2 - (η / 3) ^ 3 / 3) / 2) ≤
            δ / 4 := (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by linarith only [hrate])) (by norm_num)).trans hlogt
        have h2_tail : 2 * Real.exp (-((dR : ℝ)) * ((η / 3) ^ 2 / 2 - (η / 3) ^ 3 / 3) / 2) ≤
            δ / 4 := (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by linarith only [hrate_dR])) (by norm_num)).trans hlogt
        exact h_grow (Real.sqrt_nonneg _) hη1 hexp_ok (by linarith only [h1_tail, h2_tail])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact hdist.trans_lt (by linarith only [hδ])

end SublinearNullLinear

section SublinearNullModel

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ιSeq κSeq : ℕ → Type*} [∀ k, Fintype (ιSeq k)] [∀ k, Fintype (κSeq k)]
  [∀ k, DecidableEq (ιSeq k)] [∀ k, DecidableEq (κSeq k)]
  (XSeq : ∀ k, Matrix (ιSeq k) (κSeq k) ℝ) (αSeq σSeq : ℕ → ℝ)
  (YSeq : ∀ k, Ω → EuclideanSpace ℝ (ιSeq k))
  (hY : ∀ k, HasLaw (YSeq k) (nullModelLaw (ιSeq k) (αSeq k) (σSeq k)) P)
  (hX : ∀ k, Function.Injective (XSeq k).mulVec)
  (h1 : ∀ k, onesVec (ιSeq k) ∈ designSubspace (XSeq k)) (hσ : ∀ k, σSeq k ≠ 0)
  (hp : ∀ k, 2 ≤ Fintype.card (κSeq k))
  (hcard : ∀ k, Fintype.card (κSeq k) ≤ Fintype.card (ιSeq k))
  (hpn : Tendsto (fun k ↦ ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) /
    (Fintype.card (ιSeq k) : ℝ)) atTop (𝓝 0))
include XSeq αSeq σSeq YSeq hY hX h1 hσ hp hcard hpn

/-- Specialization of null-model sublinear consistency (`FS`, `IPH`, `IP`, `Bayarri`, `ZS`, and
`Liang`) to `nullModelLaw`. -/
theorem isConsistentUnderNull_sublinear_nullModel :
    IsConsistentUnderNull P (fun k ω ↦ bayesFactorFS (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) ∧
      IsConsistentUnderNull P (fun k ω ↦ bayesFactorIPH (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) ∧
      IsConsistentUnderNull P (fun k ω ↦ bayesFactorIP (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) ∧
      IsConsistentUnderNull P (fun k ω ↦ bayesFactorBayarri (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) ∧
      IsConsistentUnderNull P (fun k ω ↦ bayesFactorZS (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) ∧
      IsConsistentUnderNull P (fun k ω ↦ bayesFactorLiang (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) := by
  choose βSeq hβ using fun k ↦
    exists_beta_nullModelLaw_eq_linearModelLaw (hX k) (h1 k) (αSeq k) (σSeq k)
  have hY' := fun k ↦ (hβ k).1 ▸ hY k; have h0' := fun k ↦ (hβ k).2.1
  exact ⟨isConsistentUnderNull_bayesFactorFS_sublinear XSeq βSeq σSeq YSeq hY' hX h1 hσ h0' hp
      hcard hpn,
    isConsistentUnderNull_bayesFactorIPH_sublinear XSeq βSeq σSeq YSeq hY' hX h1 hσ h0' hp hcard
      hpn,
    isConsistentUnderNull_bayesFactorIP_sublinear XSeq βSeq σSeq YSeq hY' hX h1 hσ h0' hp hcard
      hpn,
    isConsistentUnderNull_bayesFactorBayarri_sublinear XSeq βSeq σSeq YSeq hY' hX h1 hσ h0' hp
      hcard hpn,
    isConsistentUnderNull_bayesFactorZS_sublinear XSeq βSeq σSeq YSeq hY' hX h1 hσ h0' hp hcard
      hpn,
    isConsistentUnderNull_bayesFactorLiang_sublinear XSeq βSeq σSeq YSeq hY' hX h1 hσ h0' hp hcard
      hpn⟩

/-- Null-model posterior probability convergence to `1` for `FS`, `IPH`, `IP`, `Bayarri`, `ZS`,
and `Liang` when `p_k / n_k → 0`. -/
theorem tendstoInMeasure_posteriorProbNull_sublinear_null :
    TendstoInMeasure P (fun k ω ↦ posteriorProbNull (bayesFactorFS (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω)))) atTop 1 ∧
      TendstoInMeasure P (fun k ω ↦ posteriorProbNull (bayesFactorIPH (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω)))) atTop 1 ∧
      TendstoInMeasure P (fun k ω ↦ posteriorProbNull (bayesFactorIP (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω)))) atTop 1 ∧
      TendstoInMeasure P (fun k ω ↦ posteriorProbNull (bayesFactorBayarri (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω)))) atTop 1 ∧
      TendstoInMeasure P (fun k ω ↦ posteriorProbNull (bayesFactorZS (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω)))) atTop 1 ∧
      TendstoInMeasure P (fun k ω ↦ posteriorProbNull (bayesFactorLiang (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω)))) atTop 1 := by
  obtain ⟨hFS, hIPH, hIP, hB, hZS, hL⟩ :=
    isConsistentUnderNull_sublinear_nullModel XSeq αSeq σSeq YSeq hY hX h1 hσ hp hcard hpn
  exact ⟨tendstoInMeasure_posteriorProbNull_one_of_tendstoInMeasure_zero hFS,
    tendstoInMeasure_posteriorProbNull_one_of_tendstoInMeasure_zero hIPH,
    tendstoInMeasure_posteriorProbNull_one_of_tendstoInMeasure_zero hIP,
    tendstoInMeasure_posteriorProbNull_one_of_tendstoInMeasure_zero hB,
    tendstoInMeasure_posteriorProbNull_one_of_tendstoInMeasure_zero hZS,
    tendstoInMeasure_posteriorProbNull_one_of_tendstoInMeasure_zero hL⟩

end SublinearNullModel

/-- Specialization of `isConsistentUnderNull_bayesFactorLiang_sublinear` to `seqMeasure`. -/
theorem isConsistentUnderNull_bayesFactorLiang_sublinear_seqMeasure
    (nSeq : ℕ → ℕ) {κSeq : ℕ → Type*} [∀ k, Fintype (κSeq k)] [∀ k, DecidableEq (κSeq k)]
    (XSeq : ∀ k, Matrix (Fin (nSeq k)) (κSeq k) ℝ) (βSeq : ∀ k, κSeq k → ℝ) (σSeq : ℕ → ℝ)
    (hX : ∀ k, Function.Injective (XSeq k).mulVec)
    (h1 : ∀ k, onesVec (Fin (nSeq k)) ∈ designSubspace (XSeq k)) (hσ : ∀ k, σSeq k ≠ 0)
    (h0 : ∀ k, (designSubspace (XSeq k) ⊓ (interceptSubspace (Fin (nSeq k)))ᗮ).starProjection
      (WithLp.toLp 2 (XSeq k *ᵥ βSeq k)) = 0) (hp : ∀ k, 2 ≤ Fintype.card (κSeq k))
    (hcard : ∀ k, Fintype.card (κSeq k) ≤ nSeq k)
    (hpn : Tendsto (fun k ↦ ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) / (nSeq k : ℝ)) atTop (𝓝 0)) :
    IsConsistentUnderNull (seqMeasure nSeq XSeq βSeq σSeq)
      (fun k ω ↦ bayesFactorLiang (nSeq k) (Fintype.card (κSeq k) - 1)
        (residualRatioStat (XSeq k) (ω k))) := by
  simpa only [Fintype.card_fin] using isConsistentUnderNull_bayesFactorLiang_sublinear
    (ιSeq := fun k ↦ Fin (nSeq k)) XSeq βSeq σSeq
    (fun k (ω : (j : ℕ) → EuclideanSpace ℝ (Fin (nSeq j))) ↦ ω k)
    (hasLaw_eval_seqMeasure nSeq XSeq βSeq σSeq) hX h1 hσ h0 hp
    (fun k ↦ by simpa using hcard k) (by simpa using hpn)

/-- Specialization of `isConsistentUnderNull_bayesFactorLiang_sublinear` to `nullSeqMeasure`. -/
theorem isConsistentUnderNull_bayesFactorLiang_sublinear_nullSeqMeasure
    (nSeq : ℕ → ℕ) {κSeq : ℕ → Type*} [∀ k, Fintype (κSeq k)] [∀ k, DecidableEq (κSeq k)]
    (XSeq : ∀ k, Matrix (Fin (nSeq k)) (κSeq k) ℝ) (αSeq σSeq : ℕ → ℝ)
    (hX : ∀ k, Function.Injective (XSeq k).mulVec)
    (h1 : ∀ k, onesVec (Fin (nSeq k)) ∈ designSubspace (XSeq k)) (hσ : ∀ k, σSeq k ≠ 0)
    (hp : ∀ k, 2 ≤ Fintype.card (κSeq k)) (hcard : ∀ k, Fintype.card (κSeq k) ≤ nSeq k)
    (hpn : Tendsto (fun k ↦ ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) / (nSeq k : ℝ)) atTop (𝓝 0)) :
    IsConsistentUnderNull (nullSeqMeasure nSeq αSeq σSeq)
      (fun k ω ↦ bayesFactorLiang (nSeq k) (Fintype.card (κSeq k) - 1)
        (residualRatioStat (XSeq k) (ω k))) := by
  simpa only [Fintype.card_fin] using (isConsistentUnderNull_sublinear_nullModel
    (ιSeq := fun k ↦ Fin (nSeq k)) XSeq αSeq σSeq
    (fun k (ω : (j : ℕ) → EuclideanSpace ℝ (Fin (nSeq j))) ↦ ω k)
    (hasLaw_eval_nullSeqMeasure nSeq αSeq σSeq) hX h1 hσ hp
    (fun k ↦ by simpa using hcard k) (by simpa using hpn)).2.2.2.2.2

end SublinearNullConsistency

/-! ### Section 3: Theorem 1(i), Bayarri (2012) Claim, and Appendix A.2 Refutation -/

section DiscrepancyThreeRefutations

private lemma chiSquaredMeasure_Iic_tendsto_zero {d : ℝ} (hd : 0 < d) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun k ↦ (chiSquaredMeasure d).real (Set.Iic (t k))) atTop (𝓝 0) := by
  let _ := isProbabilityMeasure_chiSquaredMeasure hd.le
  have hzero : chiSquaredMeasure d (Set.Iic 0) = 0 := by
    have hae := ae_pos_chiSquaredMeasure hd
    rwa [ae_iff, show {x : ℝ | ¬ 0 < x} = Set.Iic 0 by ext x; simp] at hae
  have hinter : (⋂ m : ℕ, Set.Iic (1 / ((m : ℝ) + 1))) = Set.Iic (0 : ℝ) := by
    ext x; simp only [Set.mem_iInter, Set.mem_Iic]
    refine ⟨fun hx ↦ ?_, fun hx m ↦ hx.trans (by positivity)⟩
    by_contra! hpos; obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos; linarith only [hm, hx m]
  have hmono : Antitone (fun m : ℕ ↦ Set.Iic (1 / ((m : ℝ) + 1))) := fun m n hmn ↦
    Set.Iic_subset_Iic.mpr (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 1))
  have hlim : Tendsto (fun m : ℕ ↦ chiSquaredMeasure d (Set.Iic (1 / ((m : ℝ) + 1))))
      atTop (𝓝 0) := by
    have h0 := MeasureTheory.tendsto_measure_iInter_atTop (μ := chiSquaredMeasure d)
      (fun _ ↦ measurableSet_Iic.nullMeasurableSet) hmono ⟨0, measure_ne_top _ _⟩
    rwa [hinter, hzero] at h0
  have hreal_lim : Tendsto (fun m : ℕ ↦ (chiSquaredMeasure d).real (Set.Iic (1 / ((m : ℝ) + 1))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  rw [Metric.tendsto_atTop]; intro ε hε; refine Filter.eventually_atTop.mp ?_
  obtain ⟨m, hm⟩ := (hreal_lim.eventually (Iio_mem_nhds hε)).exists
  filter_upwards [ht.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)))]
    with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (Set.Iic_subset_Iic.mpr hk) (measure_ne_top _ _)).trans_lt hm

/-- **Appendix A.2 refutation (Discrepancy 3)**: under the null model `M_0` with `p = 1`,
`n_k = k + 3`, and `canonicalDesignMatrix (n_k) 1`, the scaled difference
`(n_k)^2 * (1 - residualRatioStat (X_k) (ω k))` diverges in probability to `+∞` and does not
converge in measure to `0`. -/
theorem appendix_a2_null_rate_refuted :
    let nSeq : ℕ → ℕ := fun k ↦ k + 3
    let XSeq : ∀ k, Matrix (Fin (nSeq k)) (Fin 2) ℝ := fun k ↦ canonicalDesignMatrix (nSeq k) 1
    let P := nullSeqMeasure nSeq (fun _ ↦ 0) (fun _ ↦ 1)
    (∀ k, Function.Injective (XSeq k).mulVec ∧
      onesVec (Fin (nSeq k)) ∈ designSubspace (XSeq k)) ∧
    TendstoInProbToInfty P (fun k ω ↦ (nSeq k : ℝ) ^ 2 *
      (1 - residualRatioStat (XSeq k) (ω k))) atTop ∧
    ¬ TendstoInMeasure P (fun k ω ↦ (nSeq k : ℝ) ^ 2 *
      (1 - residualRatioStat (XSeq k) (ω k))) atTop 0 := by
  intro nSeq XSeq P
  have hX : ∀ k, Function.Injective (XSeq k).mulVec :=
    fun k ↦ injective_mulVec_canonicalDesignMatrix (by dsimp [nSeq]; omega)
  have h1 : ∀ k, onesVec (Fin (nSeq k)) ∈ designSubspace (XSeq k) :=
    fun k ↦ onesVec_mem_designSubspace_canonicalDesignMatrix (nSeq k) 1
  have hdiv : TendstoInProbToInfty P (fun k ω ↦ (nSeq k : ℝ) ^ 2 *
      (1 - residualRatioStat (XSeq k) (ω k))) atTop := by
    refine tendstoInProbToInfty_of_tendsto_measureReal fun M ↦ ?_
    set M' : ℝ := max M 1; have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hn_top : Tendsto nSeq atTop atTop :=
      tendsto_atTop_mono (fun k ↦ by dsimp [nSeq]; omega) (tendsto_add_atTop_nat 3)
    have hchi1 := chiSquaredMeasure_Iic_tendsto_zero one_pos
      ((tendsto_const_nhds (x := 4 * M')).div_atTop (tendsto_natCast_atTop_atTop.comp hn_top))
    have hexp_lim := tendsto_two_mul_exp_neg
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      (by norm_num : (0 : ℝ) < (1 / 2 : ℝ) ^ 2 / 2 - (1 / 2 : ℝ) ^ 3 / 3)
      (by norm_num : (0 : ℝ) < 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using hchi1.add hexp_lim)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hn_top).eventually
      (eventually_ge_atTop (Real.sqrt (2 * M')))] with k hnk
    have hn_pos : (0 : ℝ) < (nSeq k : ℝ) := by dsimp [nSeq]; positivity
    have hsq : 2 * M' ≤ (nSeq k : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnk 2; rwa [Real.sq_sqrt (by positivity)] at h
    obtain ⟨β, hlaw_eq, h0_k, _⟩ := exists_beta_nullModelLaw_eq_linearModelLaw (hX k) (h1 k) 0 1
    have hY_k : HasLaw (fun ω : (j : ℕ) → EuclideanSpace ℝ (Fin (nSeq j)) ↦ ω k)
        (linearModelLaw (XSeq k) β 1) P :=
      hlaw_eq ▸ hasLaw_eval_nullSeqMeasure nSeq (fun _ ↦ 0) (fun _ ↦ 1) k
    have hQW :=
      hasLaw_norm_sq_designSubspace_inf_linearModel_null hY_k (hX k) (h1 k) one_ne_zero h0_k
    have hQR := hasLaw_norm_sq_designSubspace_orthogonal_linearModel hY_k (hX k) one_ne_zero
    have hcard_W : ((Fintype.card (Fin 2) - 1 : ℕ) : ℝ) = 1 := by simp
    have hcard_R : ((Fintype.card (Fin (nSeq k)) - Fintype.card (Fin 2) : ℕ) : ℝ) = (k : ℝ) + 1 :=
      by simp only [Fintype.card_fin, nSeq]; exact_mod_cast (by omega : k + 3 - 2 = k + 1)
    rw [hcard_W] at hQW; rw [hcard_R] at hQR
    have hQR_tail := hQR.chiSquared_div_two_sided_le_exp (η := 1 / 2)
      (by positivity) (by norm_num) (by norm_num)
    have hsub : {ω : (j : ℕ) → EuclideanSpace ℝ (Fin (nSeq j)) |
          (nSeq k : ℝ) ^ 2 * (1 - residualRatioStat (XSeq k) (ω k)) ≤ M} ⊆
        {ω : (j : ℕ) → EuclideanSpace ℝ (Fin (nSeq j)) |
          ‖(designSubspace (XSeq k) ⊓ (interceptSubspace (Fin (nSeq k)))ᗮ).starProjection
            (ω k)‖ ^ 2 / 1 ^ 2 ≤ 4 * M' / (nSeq k : ℝ)} ∪
          {ω : (j : ℕ) → EuclideanSpace ℝ (Fin (nSeq j)) |
            (‖(designSubspace (XSeq k))ᗮ.starProjection (ω k)‖ ^ 2 / 1 ^ 2) / ((k : ℝ) + 1) <
              1 - 1 / 2 ∨ 1 + 1 / 2 <
              (‖(designSubspace (XSeq k))ᗮ.starProjection (ω k)‖ ^ 2 / 1 ^ 2) /
                ((k : ℝ) + 1)} := by
      intro ω hω; rw [Set.mem_union]; by_contra hnot
      simp only [Set.mem_ofPred_eq, not_or, not_lt, not_le] at hnot
      set qw := ‖(designSubspace (XSeq k) ⊓ (interceptSubspace (Fin (nSeq k)))ᗮ).starProjection
        (ω k)‖ ^ 2
      set qr := ‖(designSubspace (XSeq k))ᗮ.starProjection (ω k)‖ ^ 2
      have hQR_lo : ((k : ℝ) + 1) / 2 ≤ qr := by
        have h1' := (le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp hnot.2.1
        simp only [one_pow, div_one] at h1'; linarith only [h1']
      have hQR_hi : qr ≤ 2 * (nSeq k : ℝ) := by
        have h2' := (div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp hnot.2.2
        simp only [one_pow, div_one] at h2'
        linarith only [h2', (by dsimp [nSeq]; push_cast; ring : (nSeq k : ℝ) = (k : ℝ) + 3)]
      have hden : 0 < qw + qr := add_pos_of_nonneg_of_pos (sq_nonneg _)
        (lt_of_lt_of_le (by positivity) hQR_lo)
      have hstat : 1 - residualRatioStat (XSeq k) (ω k) = qw / (qw + qr) := by
        rw [residualRatioStat_eq_proj_ratio (hX k) (h1 k)]
        change 1 - qr / (qw + qr) = qw / (qw + qr)
        field_simp [hden.ne']; ring
      rw [Set.mem_ofPred_eq, hstat] at hω
      have hmul : (nSeq k : ℝ) ^ 2 * qw ≤ M' * (qw + qr) := by
        have hle_M' := hω.trans (le_max_left M 1)
        rwa [mul_div_assoc', div_le_iff₀ hden] at hle_M'
      have hdiff : ((nSeq k : ℝ) ^ 2 / 2) * qw ≤ M' * (2 * (nSeq k : ℝ)) :=
        by nlinarith only [hmul, hsq, hQR_hi, hM', show 0 ≤ qw by positivity]
      have hqw_le : qw ≤ 4 * M' / (nSeq k : ℝ) := by
        rw [le_div_iff₀ hn_pos]; nlinarith only [hdiff, hn_pos]
      simp only [one_pow, div_one] at hnot
      exact absurd hqw_le (not_le.mpr hnot.1)
    have hQW_eq : P.real {ω : (j : ℕ) → EuclideanSpace ℝ (Fin (nSeq j)) |
        ‖(designSubspace (XSeq k) ⊓ (interceptSubspace (Fin (nSeq k)))ᗮ).starProjection
          (ω k)‖ ^ 2 / 1 ^ 2 ≤ 4 * M' / (nSeq k : ℝ)} =
        (chiSquaredMeasure 1).real (Set.Iic (4 * M' / (nSeq k : ℝ))) :=
      hQW.measureReal_eq measurableSet_Iic
    exact (measureReal_mono hsub (measure_ne_top P _)).trans ((measureReal_union_le _ _).trans
      (add_le_add (hQW_eq ▸ le_rfl) hQR_tail))
  exact ⟨fun k ↦ ⟨hX k, h1 k⟩, hdiv, not_tendstoInMeasure_zero_of_tendstoInProbToInfty hdiv⟩

/-- **Discrepancy 3 refutation**: concrete genuine-carrier witnesses (`canonicalDesignMatrix`,
`nullSeqMeasure`) for both fixed `p = 1` and growing `p_k = k + 2`, `n_k = (k + 2)^2`, showing
`bayesFactorLiang` is consistent under `M_0` and satisfies Bayarri et al. (2012) parameters
`(a = 1/2, d = n, ρ = 1/2)`. -/
theorem theorem1_part_i_refuted :
    let n₁ : ℕ → ℕ := fun k ↦ k + 3
    let X₁ : ∀ k, Matrix (Fin (n₁ k)) (Fin 2) ℝ := fun k ↦ canonicalDesignMatrix (n₁ k) 1
    let P₁ := nullSeqMeasure n₁ (fun _ ↦ 0) (fun _ ↦ 1)
    let n₂ : ℕ → ℕ := fun k ↦ (k + 2) ^ 2
    let p₂ : ℕ → ℕ := fun k ↦ k + 2
    let X₂ : ∀ k, Matrix (Fin (n₂ k)) (Fin (p₂ k + 1)) ℝ :=
      fun k ↦ canonicalDesignMatrix (n₂ k) (p₂ k)
    let P₂ := nullSeqMeasure n₂ (fun _ ↦ 0) (fun _ ↦ 1)
    IsConsistentUnderNull P₁ (fun k ω ↦ bayesFactorLiang (n₁ k) 1
      (residualRatioStat (X₁ k) (ω k))) ∧
    TendstoInMeasure P₁ (fun k ω ↦ posteriorProbNull (bayesFactorLiang (n₁ k) 1
      (residualRatioStat (X₁ k) (ω k)))) atTop 1 ∧
    ¬ TendstoInProbToInfty P₁ (fun k ω ↦ bayesFactorLiang (n₁ k) 1
      (residualRatioStat (X₁ k) (ω k))) atTop ∧
    IsConsistentUnderNull P₂ (fun k ω ↦ bayesFactorLiang (n₂ k) (p₂ k)
      (residualRatioStat (X₂ k) (ω k))) ∧
    TendstoInMeasure P₂ (fun k ω ↦ posteriorProbNull (bayesFactorLiang (n₂ k) (p₂ k)
      (residualRatioStat (X₂ k) (ω k)))) atTop 1 ∧
    ¬ TendstoInProbToInfty P₂ (fun k ω ↦ bayesFactorLiang (n₂ k) (p₂ k)
      (residualRatioStat (X₂ k) (ω k))) atTop ∧
    (∀ (k p : ℕ) (b : ℝ), p ≤ n₁ k - 2 →
      bayesFactorRobust (1 / 2) (n₁ k : ℝ) (1 / 2) (n₁ k) p b = bayesFactorLiang (n₁ k) p b ∧
      (p : ℝ) + 1 + 2 * (1 / 2 : ℝ) ≤ (n₁ k : ℝ)) ∧
    Tendsto (fun k ↦ (1 / 2 : ℝ) * ((n₁ k : ℝ) + (n₁ k : ℝ))) atTop atTop := by
  intro n₁ X₁ P₁ n₂ p₂ X₂ P₂
  have hn₁_top : Tendsto n₁ atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by dsimp [n₁]; omega) (tendsto_add_atTop_nat 3)
  have hpn₁ : Tendsto (fun k ↦ ((Fintype.card (Fin 2) - 1 : ℕ) : ℝ) / (n₁ k : ℝ))
      atTop (𝓝 0) := by
    have h1n : Tendsto (fun k ↦ (1 : ℝ) / (n₁ k : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp hn₁_top)
    simpa only [Fintype.card_fin, Nat.reduceSub, Nat.cast_one] using h1n
  have hnull₁ : IsConsistentUnderNull P₁ (fun k ω ↦ bayesFactorLiang (n₁ k) 1
      (residualRatioStat (X₁ k) (ω k))) := by
    simpa only [Fintype.card_fin, Nat.reduceSub] using
      isConsistentUnderNull_bayesFactorLiang_sublinear_nullSeqMeasure n₁ X₁ (fun _ ↦ 0)
        (fun _ ↦ 1) (fun k ↦ injective_mulVec_canonicalDesignMatrix (by dsimp [n₁]; omega))
        (fun k ↦ onesVec_mem_designSubspace_canonicalDesignMatrix _ _) (fun _ ↦ one_ne_zero)
        (fun _ ↦ le_rfl) (fun k ↦ by dsimp [n₁]; simp) hpn₁
  have hpn₂ : Tendsto (fun k ↦ ((Fintype.card (Fin (p₂ k + 1)) - 1 : ℕ) : ℝ) / (n₂ k : ℝ))
      atTop (𝓝 0) := by
    have heq : (fun k ↦ ((Fintype.card (Fin (p₂ k + 1)) - 1 : ℕ) : ℝ) / (n₂ k : ℝ)) =
        fun k : ℕ ↦ 1 / ((k : ℝ) + 2) := funext fun k ↦ by
      simp only [Fintype.card_fin, Nat.add_sub_cancel, p₂, n₂]
      push_cast; field_simp [(by positivity : (k : ℝ) + 2 ≠ 0)]
    rw [heq]
    exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  have hnull₂ : IsConsistentUnderNull P₂ (fun k ω ↦ bayesFactorLiang (n₂ k) (p₂ k)
      (residualRatioStat (X₂ k) (ω k))) := by
    simpa only [Fintype.card_fin, Nat.add_sub_cancel] using
      isConsistentUnderNull_bayesFactorLiang_sublinear_nullSeqMeasure n₂ X₂ (fun _ ↦ 0)
        (fun _ ↦ 1) (fun k ↦ injective_mulVec_canonicalDesignMatrix
          (by dsimp [n₂, p₂]; nlinarith))
        (fun k ↦ onesVec_mem_designSubspace_canonicalDesignMatrix _ _) (fun _ ↦ one_ne_zero)
        (fun k ↦ by dsimp [p₂]; simp) (fun k ↦ by dsimp [n₂, p₂]; simp; nlinarith) hpn₂
  have hnot_inf₁ : ¬ TendstoInProbToInfty P₁ (fun k ω ↦ bayesFactorLiang (n₁ k) 1
      (residualRatioStat (X₁ k) (ω k))) atTop := fun hinf ↦
    not_tendstoInMeasure_zero_of_tendstoInProbToInfty hinf
      ((isConsistentUnderNull_iff _ _).mp hnull₁)
  have hnot_inf₂ : ¬ TendstoInProbToInfty P₂ (fun k ω ↦ bayesFactorLiang (n₂ k) (p₂ k)
      (residualRatioStat (X₂ k) (ω k))) atTop := fun hinf ↦
    not_tendstoInMeasure_zero_of_tendstoInProbToInfty hinf
      ((isConsistentUnderNull_iff _ _).mp hnull₂)
  have hbay : ∀ (k p : ℕ) (b : ℝ), p ≤ n₁ k - 2 →
      bayesFactorRobust (1 / 2) (n₁ k : ℝ) (1 / 2) (n₁ k) p b = bayesFactorLiang (n₁ k) p b ∧
      (p : ℝ) + 1 + 2 * (1 / 2 : ℝ) ≤ (n₁ k : ℝ) := fun k p b hp ↦
    ⟨bayesFactorRobust_eq_bayesFactorLiang (by dsimp [n₁]; omega) p b,
      by have hle : ((p + 2 : ℕ) : ℝ) ≤ (n₁ k : ℝ) :=
           by exact_mod_cast (by dsimp [n₁] at hp ⊢; omega)
         push_cast at hle; linarith only [hle]⟩
  have hdiv_top : Tendsto (fun k ↦ (1 / 2 : ℝ) * ((n₁ k : ℝ) + (n₁ k : ℝ))) atTop atTop := by
    simp_rw [show ∀ k, (1 / 2 : ℝ) * ((n₁ k : ℝ) + (n₁ k : ℝ)) = (n₁ k : ℝ) by intro k; ring]
    exact tendsto_natCast_atTop_atTop.comp hn₁_top
  exact ⟨hnull₁, tendstoInMeasure_posteriorProbNull_one_of_tendstoInMeasure_zero hnull₁,
    hnot_inf₁, hnull₂, tendstoInMeasure_posteriorProbNull_one_of_tendstoInMeasure_zero hnull₂,
    hnot_inf₂, hbay, hdiv_top⟩

end DiscrepancyThreeRefutations


end Papers.arxiv_2505_11705

end
