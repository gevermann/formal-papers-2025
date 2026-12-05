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

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kernel, Measurability, and Step-Integral Helpers for Continuous-Time $L$-Mixing

Internal helper lemmas supporting `lemma_integral` and `lemma_integral_stepProcess_bound` in
`Papers.arxiv_2504_00217.ContinuousLMixingIntegral`, including `lintegral_mul_cs`.
-/

public section

namespace Papers.arxiv_2504_00217.ContinuousLMixingInternal

open MeasureTheory ProbabilityTheory Filter WeightedSumInternal
open scoped ENNReal NNReal BigOperators Topology

private lemma volume_isNegInvariant : (volume : Measure ℝ).IsNegInvariant := ⟨by
  simpa [Measure.neg_def, neg_one_mul] using
    (Real.smul_map_volume_mul_left (by norm_num : (-1 : ℝ) ≠ 0))⟩

lemma stronglyMeasurable_polyGDeriv {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (q : ℝ≥0) {a b : α → E}
    (ha : StronglyMeasurable a) (hb : StronglyMeasurable b) :
    StronglyMeasurable (fun x ↦ polyGDeriv q (a x) (b x)) := by
  classical
  by_cases hqle : q ≤ 1
  · simpa only [polyGDeriv_def, hqle, ↓reduceIte] using hb
  · simp only [polyGDeriv_def, hqle, ↓reduceIte, reInner_def]
    exact (((ha.norm.pow 2).measurable.pow_const _).stronglyMeasurable.smul hb).add
      (((stronglyMeasurable_const.mul ((ha.norm.pow 2).measurable.pow_const
        _).stronglyMeasurable).mul (Complex.continuous_re.comp_stronglyMeasurable
          (ha.inner hb))).smul ha)

lemma eNorm_polyGDeriv_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {q : ℝ≥0} (hq : 1 ≤ q) (a b : E) :
    ‖polyGDeriv q a b‖ₑ ≤ ENNReal.ofReal (2 * (q : ℝ) - 1) * ‖a‖ₑ ^ (2 * (q : ℝ) - 2) * ‖b‖ₑ := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  rw [← ofReal_norm (polyGDeriv q a b), ← ofReal_norm a, ← ofReal_norm b,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
    ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_mul (mul_nonneg (by linarith) (Real.rpow_nonneg (norm_nonneg _) _))]
  exact ENNReal.ofReal_le_ofReal (norm_polyGDeriv_le q hq a b)

lemma lintegral_mul_cs {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ x, f x * g x ∂μ ≤ (∫⁻ x, f x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
      (∫⁻ x, g x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
  ENNReal.lintegral_mul_le_Lp_mul_Lq μ (by constructor <;> norm_num) hf hg

lemma eNorm_integral_Icc_le_cs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : ℝ} {f₀ : ℝ → ℂ} (hf₀_m : StronglyMeasurable f₀)
    {Uω : ℝ → E} (hUω_m : AEStronglyMeasurable Uω (volume.restrict (Set.Icc 0 T)))
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    ‖∫ t in (0 : ℝ)..s, f₀ t • Uω t‖ₑ ≤
      (∫⁻ t in Set.Icc 0 T, ‖f₀ t‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) *
        (∫⁻ t in Set.Icc 0 T, ‖Uω t‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) := by
  rw [intervalIntegral.integral_of_le hs.1]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  calc ∫⁻ t in Set.Ioc 0 s, ‖f₀ t • Uω t‖ₑ ∂volume
      ≤ ∫⁻ t in Set.Icc 0 T, ‖f₀ t‖ₑ * ‖Uω t‖ₑ ∂volume := by
        simp_rw [eNorm_smul]
        exact lintegral_mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hs.2))
    _ ≤ _ := lintegral_mul_cs hf₀_m.eNorm.aemeasurable hUω_m.eNorm

lemma mixingCoeff_ae_eq_comp_sub {γ γ₀ : ℝ → ℝ}
    (hγ_ae : γ =ᵐ[volume.restrict (Set.Ioi 0)] γ₀) (T : ℝ) :
    ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Icc 0 T)).prod (volume.restrict (Set.Icc 0 T))),
      p.2 ≤ p.1 → γ (p.1 - p.2) = γ₀ (p.1 - p.2) := by
  let _ := volume_isNegInvariant
  have hnull_vol : volume {τ : ℝ | τ ∈ Set.Ioi 0 ∧ γ τ ≠ γ₀ τ} = 0 := by
    have hae : ∀ᵐ τ ∂volume, ¬ (τ ∈ Set.Ioi 0 ∧ γ τ ≠ γ₀ τ) := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi] at hγ_ae
      filter_upwards [hγ_ae] with τ hτ ⟨hτ0, hne⟩ using hne (hτ hτ0)
    simpa only [not_not] using ae_iff.mp hae
  obtain ⟨B, hNB, hBm, hBvol⟩ := exists_measurable_superset_of_null hnull_vol
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 = p.1 ∨ p.1 - p.2 ∈ B}
  have hS : MeasurableSet S := (isClosed_eq continuous_snd continuous_fst).measurableSet.union
    (hBm.preimage (measurable_fst.sub measurable_snd))
  have hnull : ((volume.restrict (Set.Icc 0 T)).prod (volume.restrict (Set.Icc 0 T))) S = 0 := by
    rw [Measure.prod_apply hS,
      lintegral_eq_zero_iff' (measurable_measure_prodMk_left hS).aemeasurable]
    refine Eventually.of_forall fun u ↦ ?_
    rw [Pi.zero_apply]; refine le_antisymm ?_ zero_le
    dsimp only
    rw [show Prod.mk u ⁻¹' S = {u} ∪ (fun s : ℝ ↦ u - s) ⁻¹' B from by ext; simp [S, eq_comm]]
    refine (Measure.restrict_le_self _).trans (measure_union_null (measure_singleton u) ?_).le
    have hpre : MeasurableSet ((fun s : ℝ ↦ u - s) ⁻¹' B) :=
      hBm.preimage (measurable_const.sub measurable_id)
    rw [← setLIntegral_one, ← lintegral_indicator hpre,
      show (fun a ↦ ((fun s ↦ u - s) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) a) =
        fun s ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u - s) from rfl,
      lintegral_sub_left_eq_self _ u, lintegral_indicator hBm, setLIntegral_const, one_mul]
    exact hBvol
  have hnotS : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Icc 0 T)).prod (volume.restrict (Set.Icc 0 T))),
      p ∉ S := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hnull
  filter_upwards [hnotS] with p hp hle
  by_contra hne
  rcases hle.eq_or_lt with heq | hlt
  · exact hp (Or.inl heq)
  · exact hp (Or.inr (hNB ⟨sub_pos.mpr hlt, hne⟩))

lemma kernel_L2_and_integral_bound {T Γ : ℝ} (hT : 0 < T) (hΓ : 0 ≤ Γ)
    {f₀ : ℝ → ℂ} (hf₀_sm : StronglyMeasurable f₀)
    (hf₀_mem : MemLp f₀ 2 (volume.restrict (Set.Icc 0 T)))
    {γ₀ : ℝ → ℝ} (hγ₀_m : Measurable γ₀) (hγ₀_nn : ∀ τ, 0 ≤ γ₀ τ)
    (hγ₀_int : ∫⁻ τ in Set.Ioi (0 : ℝ), ‖γ₀ τ‖ₑ ∂volume ≤ ENNReal.ofReal Γ) :
    let ν := volume.restrict (Set.Icc 0 T)
    let h : ℝ → ℝ := fun s ↦ ∫ u, (if s ≤ u then ‖f₀ u‖ * γ₀ (u - s) else 0) ∂ν
    Integrable (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then ‖f₀ p.2‖ * ‖f₀ p.1‖ * γ₀ (p.1 - p.2) else 0)
      (ν.prod ν) ∧ Integrable (fun s ↦ ‖f₀ s‖ * h s) ν ∧ (∀ s, 0 ≤ h s) ∧
      ∫ s in (0 : ℝ)..T, ‖f₀ s‖ * h s ≤ Γ * ∫ t in (0 : ℝ)..T, ‖f₀ t‖ ^ 2 := by
  intro ν h
  let _ := volume_isNegInvariant
  have hIci_le : ∫⁻ τ in Set.Ici (0 : ℝ), ‖γ₀ τ‖ₑ ∂volume ≤ ENNReal.ofReal Γ := by
    rwa [restrict_Ioi_eq_restrict_Ici] at hγ₀_int
  have hshift_u : ∀ s : ℝ, ∫⁻ u, (if s ≤ u then ‖γ₀ (u - s)‖ₑ else 0) ∂ν ≤ ENNReal.ofReal Γ := by
    intro s
    calc ∫⁻ u, (if s ≤ u then ‖γ₀ (u - s)‖ₑ else 0) ∂ν
        ≤ ∫⁻ u, (Set.Ici (0 : ℝ)).indicator (fun τ ↦ ‖γ₀ τ‖ₑ) (u + (-s)) ∂ν :=
          lintegral_mono fun u ↦ by
            split_ifs with hsu
            · rw [Set.indicator_of_mem (Set.mem_Ici.mpr (by linarith : 0 ≤ u + (-s))),
                sub_eq_add_neg]
            · exact zero_le
      _ ≤ ∫⁻ u, (Set.Ici (0 : ℝ)).indicator (fun τ ↦ ‖γ₀ τ‖ₑ) (u + (-s)) ∂volume :=
          setLIntegral_le_lintegral _ _
      _ ≤ ENNReal.ofReal Γ := by
          rwa [lintegral_add_right_eq_self _ (-s), lintegral_indicator measurableSet_Ici]
  have hshift_s : ∀ u : ℝ, ∫⁻ s, (if s ≤ u then ‖γ₀ (u - s)‖ₑ else 0) ∂ν ≤ ENNReal.ofReal Γ := by
    intro u
    calc ∫⁻ s, (if s ≤ u then ‖γ₀ (u - s)‖ₑ else 0) ∂ν
        ≤ ∫⁻ s, (Set.Ici (0 : ℝ)).indicator (fun τ ↦ ‖γ₀ τ‖ₑ) (u - s) ∂ν :=
          lintegral_mono fun s ↦ by
            split_ifs with hsu
            · rw [Set.indicator_of_mem (Set.mem_Ici.mpr (sub_nonneg.mpr hsu))]
            · exact zero_le
      _ ≤ ∫⁻ s, (Set.Ici (0 : ℝ)).indicator (fun τ ↦ ‖γ₀ τ‖ₑ) (u - s) ∂volume :=
          setLIntegral_le_lintegral _ _
      _ ≤ ENNReal.ofReal Γ := by
          rwa [lintegral_sub_left_eq_self _ u, lintegral_indicator measurableSet_Ici]
  let he : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ u, (if s ≤ u then ‖f₀ u‖ₑ * ‖γ₀ (u - s)‖ₑ else 0) ∂ν
  have he_sq : ∀ s : ℝ, he s ^ (2 : ℝ) ≤
      ENNReal.ofReal Γ * ∫⁻ u, (if s ≤ u then ‖f₀ u‖ₑ ^ (2 : ℝ) * ‖γ₀ (u - s)‖ₑ else 0) ∂ν :=
    fun s ↦ by
      have hm1 : Measurable (fun u ↦ if s ≤ u then ‖f₀ u‖ₑ * ‖γ₀ (u - s)‖ₑ ^ (1 / 2 : ℝ) else 0) :=
        Measurable.ite (measurableSet_Ici (a := s)) (hf₀_sm.eNorm.mul
          ((hγ₀_m.comp (measurable_id.sub measurable_const)).eNorm.pow_const _)) measurable_const
      have hm2 : Measurable (fun u ↦ if s ≤ u then ‖γ₀ (u - s)‖ₑ ^ (1 / 2 : ℝ) else 0) :=
        Measurable.ite (measurableSet_Ici (a := s))
          ((hγ₀_m.comp (measurable_id.sub measurable_const)).eNorm.pow_const _) measurable_const
      have hcs := lintegral_mul_cs (μ := ν) hm1.aemeasurable hm2.aemeasurable
      rw [show (fun u ↦ (if s ≤ u then ‖f₀ u‖ₑ * ‖γ₀ (u - s)‖ₑ ^ (1 / 2 : ℝ) else 0) *
            (if s ≤ u then ‖γ₀ (u - s)‖ₑ ^ (1 / 2 : ℝ) else 0)) =
          fun u ↦ if s ≤ u then ‖f₀ u‖ₑ * ‖γ₀ (u - s)‖ₑ else 0 from funext fun u ↦ by
        split_ifs
        · rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
            show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
        · simp only [mul_zero]] at hcs
      have hp := ENNReal.rpow_le_rpow hcs (by norm_num : (0 : ℝ) ≤ 2)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num] at hp
      simp only [ENNReal.rpow_one] at hp
      rw [mul_comm] at hp
      have hb1 : ∫⁻ u, (if s ≤ u then ‖γ₀ (u - s)‖ₑ ^ (1 / 2 : ℝ) else 0) ^ (2 : ℝ) ∂ν ≤
          ENNReal.ofReal Γ := (lintegral_mono fun u ↦ by
        split_ifs
        · rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
        · simp only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2), zero_le]).trans
        (hshift_u s)
      rw [show ∫⁻ u, (if s ≤ u then ‖f₀ u‖ₑ * ‖γ₀ (u - s)‖ₑ ^ (1 / 2 : ℝ) else 0) ^ (2 : ℝ) ∂ν =
          ∫⁻ u, (if s ≤ u then ‖f₀ u‖ₑ ^ (2 : ℝ) * ‖γ₀ (u - s)‖ₑ else 0) ∂ν from
        lintegral_congr fun u ↦ by
          split_ifs
          · rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
              show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
          · simp only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]] at hp
      exact hp.trans (mul_le_mul_of_nonneg_right hb1 zero_le)
  have hf₀_sq_lt : ∫⁻ t, ‖f₀ t‖ₑ ^ (2 : ℝ) ∂ν < ⊤ := by
    have hi := (hf₀_mem.integrable_norm_rpow (by norm_num) (by norm_num)).hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at hi
    refine lt_of_eq_of_lt (lintegral_congr fun t ↦ ?_) hi
    rw [← ofReal_norm (f₀ t), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      ENNReal.toReal_ofNat]
    exact ((Real.eNorm_eq_ofReal_abs _).trans (by
      rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])).symm
  have hK2_m : Measurable (fun p : ℝ × ℝ ↦
      if p.2 ≤ p.1 then ‖f₀ p.1‖ₑ ^ (2 : ℝ) * ‖γ₀ (p.1 - p.2)‖ₑ else 0) :=
    Measurable.ite (isClosed_le continuous_snd continuous_fst).measurableSet
      ((hf₀_sm.eNorm.comp measurable_fst).pow_const _ |>.mul
        (hγ₀_m.comp (measurable_fst.sub measurable_snd)).eNorm) measurable_const
  have he_int :
      ∫⁻ s, he s ^ (2 : ℝ) ∂ν ≤ ENNReal.ofReal Γ ^ (2 : ℝ) * ∫⁻ u, ‖f₀ u‖ₑ ^ (2 : ℝ) ∂ν :=
    calc ∫⁻ s, he s ^ (2 : ℝ) ∂ν
        ≤ ∫⁻ s, ENNReal.ofReal Γ *
            ∫⁻ u, (if s ≤ u then ‖f₀ u‖ₑ ^ (2 : ℝ) * ‖γ₀ (u - s)‖ₑ else 0) ∂ν ∂ν :=
          lintegral_mono he_sq
      _ = ENNReal.ofReal Γ * ∫⁻ p,
            (if p.2 ≤ p.1 then ‖f₀ p.1‖ₑ ^ (2 : ℝ) * ‖γ₀ (p.1 - p.2)‖ₑ else 0) ∂(ν.prod ν) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_prod_symm _ hK2_m.aemeasurable]
      _ = ENNReal.ofReal Γ * ∫⁻ u, ‖f₀ u‖ₑ ^ (2 : ℝ) *
            ∫⁻ s, (if s ≤ u then ‖γ₀ (u - s)‖ₑ else 0) ∂ν ∂ν := by
          rw [lintegral_prod _ hK2_m.aemeasurable]
          congr 1; refine lintegral_congr fun u ↦ ?_
          rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top)]
          exact lintegral_congr fun s ↦ by split_ifs <;> simp
      _ ≤ ENNReal.ofReal Γ * ∫⁻ u, ‖f₀ u‖ₑ ^ (2 : ℝ) * ENNReal.ofReal Γ ∂ν :=
          mul_le_mul_of_nonneg_left (lintegral_mono fun u ↦
            mul_le_mul_of_nonneg_left (hshift_s u) zero_le) zero_le
      _ = ENNReal.ofReal Γ ^ (2 : ℝ) * ∫⁻ u, ‖f₀ u‖ₑ ^ (2 : ℝ) ∂ν := by
          simp_rw [mul_comm (‖f₀ _‖ₑ ^ (2 : ℝ)) (ENNReal.ofReal Γ)]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← sq, ENNReal.rpow_two]
  have he_m : Measurable he :=
    (Measurable.ite (isClosed_le continuous_fst continuous_snd).measurableSet
      ((hf₀_sm.eNorm.comp measurable_snd).mul
        (hγ₀_m.comp (measurable_snd.sub measurable_fst)).eNorm)
      measurable_const).lintegral_prod_right'
  have hf_he : ∫⁻ s, ‖f₀ s‖ₑ * he s ∂ν ≤ ENNReal.ofReal Γ * ∫⁻ u, ‖f₀ u‖ₑ ^ (2 : ℝ) ∂ν :=
    calc ∫⁻ s, ‖f₀ s‖ₑ * he s ∂ν
        ≤ (∫⁻ s, ‖f₀ s‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) *
            (∫⁻ s, he s ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) :=
          lintegral_mul_cs hf₀_sm.eNorm.aemeasurable he_m.aemeasurable
      _ ≤ (∫⁻ s, ‖f₀ s‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) *
            (ENNReal.ofReal Γ ^ (2 : ℝ) * ∫⁻ u, ‖f₀ u‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow he_int (by norm_num)) zero_le
      _ = ENNReal.ofReal Γ * ∫⁻ u, ‖f₀ u‖ₑ ^ (2 : ℝ) ∂ν := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
            show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one, ← mul_assoc,
            mul_comm ((∫⁻ s, ‖f₀ s‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)), mul_assoc,
            ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
            show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  have hf_he_lt : ∫⁻ s, ‖f₀ s‖ₑ * he s ∂ν < ⊤ :=
    hf_he.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf₀_sq_lt)
  have hK_sm : StronglyMeasurable (fun p : ℝ × ℝ ↦
      if p.2 ≤ p.1 then ‖f₀ p.2‖ * ‖f₀ p.1‖ * γ₀ (p.1 - p.2) else 0) :=
    ((hf₀_sm.norm.comp_measurable measurable_snd).mul
      (hf₀_sm.norm.comp_measurable measurable_fst) |>.mul
      (hγ₀_m.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable).ite
      (isClosed_le continuous_snd continuous_fst).measurableSet stronglyMeasurable_const
  have hK_int : Integrable (fun p : ℝ × ℝ ↦
      if p.2 ≤ p.1 then ‖f₀ p.2‖ * ‖f₀ p.1‖ * γ₀ (p.1 - p.2) else 0) (ν.prod ν) := by
    refine ⟨hK_sm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hK_sm.eNorm.aemeasurable]
    refine (lintegral_congr fun s ↦ ?_).trans_lt hf_he_lt
    rw [← lintegral_const_mul' _ _ eNorm_ne_top]
    exact lintegral_congr fun u ↦ by split_ifs <;> simp [eNorm_mul, mul_assoc]
  have hh_nn : ∀ s, 0 ≤ h s := fun s ↦ integral_nonneg fun u ↦ by
    split_ifs <;> [exact mul_nonneg (norm_nonneg _) (hγ₀_nn _); exact le_rfl]
  have hh_m : StronglyMeasurable h :=
    ((hf₀_sm.norm.comp_measurable measurable_snd).mul
      (hγ₀_m.comp (measurable_snd.sub measurable_fst)).stronglyMeasurable).ite
      (isClosed_le continuous_fst continuous_snd).measurableSet stronglyMeasurable_const
      |>.integral_prod_right'
  have hnorm_h : ∀ s, ‖h s‖ₑ ≤ he s := fun s ↦
    (eNorm_integral_le_lintegral_eNorm _).trans_eq
      (lintegral_congr fun u ↦ by split_ifs <;> simp [eNorm_mul])
  have hfh_int : Integrable (fun s ↦ ‖f₀ s‖ * h s) ν := by
    refine ⟨(hf₀_sm.norm.mul hh_m).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    calc ∫⁻ s, ‖‖f₀ s‖ * h s‖ₑ ∂ν = ∫⁻ s, ‖f₀ s‖ₑ * ‖h s‖ₑ ∂ν := by simp [eNorm_mul]
      _ ≤ ∫⁻ s, ‖f₀ s‖ₑ * he s ∂ν :=
          lintegral_mono fun s ↦ mul_le_mul_of_nonneg_left (hnorm_h s) zero_le
      _ < ⊤ := hf_he_lt
  refine ⟨hK_int, hfh_int, hh_nn, ?_⟩
  have hfh_le : ∫⁻ s, ‖f₀ s‖ₑ * ‖h s‖ₑ ∂ν ≤ ENNReal.ofReal Γ * ∫⁻ t, ‖f₀ t‖ₑ ^ (2 : ℝ) ∂ν :=
    (lintegral_mono fun s ↦ mul_le_mul_of_nonneg_left (hnorm_h s) zero_le).trans hf_he
  have hfh_lt : ∫⁻ s, ‖f₀ s‖ₑ * ‖h s‖ₑ ∂ν < ⊤ :=
    (lintegral_mono fun s ↦ mul_le_mul_of_nonneg_left (hnorm_h s) zero_le).trans_lt hf_he_lt
  rw [← ENNReal.toReal_le_toReal hfh_lt.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf₀_sq_lt.ne),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hΓ] at hfh_le
  rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
    restrict_Ioc_eq_restrict_Icc, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun s ↦
      mul_nonneg (norm_nonneg _) (hh_nn s)) hfh_int.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hf₀_sm.norm.pow 2).aestronglyMeasurable]
  rw [show (∫⁻ s, ENNReal.ofReal (‖f₀ s‖ * h s) ∂ν) = ∫⁻ s, ‖f₀ s‖ₑ * ‖h s‖ₑ ∂ν from
      lintegral_congr fun s ↦ by
        rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm (f₀ s)]
        congr 1
        exact ((Real.eNorm_eq_ofReal_abs _).trans (by rw [abs_of_nonneg (hh_nn s)])).symm,
    show (∫⁻ t, ENNReal.ofReal (‖f₀ t‖ ^ 2) ∂ν) = ∫⁻ t, ‖f₀ t‖ₑ ^ (2 : ℝ) ∂ν from
      lintegral_congr fun t ↦ by
        rw [ENNReal.rpow_two, ← ofReal_norm (f₀ t), ← ENNReal.ofReal_pow (norm_nonneg _)]]
  exact hfh_le

lemma intervalIntegral_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : ℕ → E) (M : ℕ) :
    ∫ t in (0 : ℝ)..(M : ℝ), F (Int.toNat ⌊t⌋) = ∑ k ∈ Finset.range M, F k := by
  have heq : ∀ k : ℕ, Set.EqOn (fun t : ℝ ↦ F (Int.toNat ⌊t⌋)) (fun _ ↦ F k)
      (Set.uIoo (k : ℝ) ((k + 1 : ℕ) : ℝ)) := fun k t ht ↦ by
    have hk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    rw [Set.uIoo_of_le hk] at ht
    have hfl : ⌊t⌋ = (k : ℤ) := Int.floor_eq_iff.mpr
      ⟨by simpa only [Int.cast_natCast] using ht.1.le,
       by simpa only [Nat.cast_add, Nat.cast_one, Int.cast_natCast] using ht.2⟩
    dsimp only; rw [hfl, Int.toNat_natCast]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k : ℝ))
    (n := M) fun k _ ↦ (intervalIntegrable_const (μ := volume) (c := F k)).congr_uIoo (heq k).symm
  simp only [Nat.cast_zero] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_congr_uIoo (μ := volume) (heq k), intervalIntegral.integral_const,
    show ((k + 1 : ℕ) : ℝ) - k = 1 by push_cast; ring, one_smul]

end Papers.arxiv_2504_00217.ContinuousLMixingInternal
