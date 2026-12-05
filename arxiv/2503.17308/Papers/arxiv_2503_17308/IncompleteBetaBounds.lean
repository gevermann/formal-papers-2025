module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Sun, Mathieu Roget, Giuseppe Di
   Molfetta, Hachem Kadri, "On Quantum Perceptron Learning via Quantum Search",
   arXiv:2503.17308, https://arxiv.org/abs/2503.17308, DOI:
   https://doi.org/10.1007/s42484-026-00406-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Incomplete Beta Bounds and Asymptotics (Eqns. (4)–(5))

Non-asymptotic and asymptotic bounds for $\frac{1}{2} I_{\gamma^2}((D - 1)/2, 1/2)$ and the
beta function $B((D - 1)/2, 1/2)$ (`main.tex:132-152`, Eqns. (4)–(5)) in *On Quantum Perceptron
Learning via Quantum Search* (`arXiv:2503.17308`).

## Main results

* `Papers.arxiv_2503_17308.half_regularizedIncompleteBeta_ge_div_beta` and
  `Papers.arxiv_2503_17308.half_regularizedIncompleteBeta_le_div_beta`: non-asymptotic
  two-sided bounds on $\frac{1}{2} I_{\gamma^2}((D - 1)/2, 1/2)$.
* `Papers.arxiv_2503_17308.half_regularizedIncompleteBeta_isEquivalent_zero`: small-margin
  asymptotic equivalence as $\gamma \to 0^+$ (`main.tex:143`, Eqn. (4)).
* `Papers.arxiv_2503_17308.beta_half_le_pi` and
  `Papers.arxiv_2503_17308.half_regularizedIncompleteBeta_ge_div_pi`: explicit bound
  $\frac{\gamma^{D - 1}}{\pi (D - 1)} \le \frac{1}{2} I_{\gamma^2}((D - 1)/2, 1/2)$
  (`main.tex:140, 143`).
* `Papers.arxiv_2503_17308.sqrt_pi_div_lt_beta_half`,
  `Papers.arxiv_2503_17308.beta_half_lt_sqrt_pi_div_sub`, and
  `Papers.arxiv_2503_17308.beta_half_isEquivalent_atTop`: elementary Stirling bounds and
  asymptotic $B((D - 1)/2, 1/2) \sim \sqrt{2\pi / (D - 1)}$ (`main.tex:146-149`).
* `Papers.arxiv_2503_17308.half_regularizedIncompleteBeta_ge_div_two_sqrt_pi` and
  `Papers.arxiv_2503_17308.half_regularizedIncompleteBeta_isEquivalent_joint`: uniform and
  joint asymptotic bounds (`main.tex:149`, Eqn. (5)).
-/

public section

namespace Papers.arxiv_2503_17308

open Asymptotics Filter MeasureTheory Topology

private lemma integral_rpow_zero_sq {D : ℕ} (hD : 2 ≤ D) {γ : ℝ} (hγ0 : 0 ≤ γ) :
    ∫ t in (0 : ℝ)..(γ ^ 2), t ^ (((D : ℝ) - 1) / 2 - 1) = 2 * γ ^ (D - 1) / ((D : ℝ) - 1) := by
  have hDm1_pos : 0 < (D : ℝ) - 1 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have ha : 0 < ((D : ℝ) - 1) / 2 := by linarith
  rw [integral_rpow (Or.inl (by linarith : -1 < ((D : ℝ) - 1) / 2 - 1)),
    show ((D : ℝ) - 1) / 2 - 1 + 1 = ((D : ℝ) - 1) / 2 by ring,
    Real.zero_rpow ha.ne', sub_zero]
  have hpow : (γ ^ 2) ^ (((D : ℝ) - 1) / 2) = γ ^ (D - 1) := by
    rw [← Real.rpow_natCast γ 2, ← Real.rpow_mul hγ0]
    simp only [Nat.cast_ofNat]
    rw [show (2 : ℝ) * (((D : ℝ) - 1) / 2) = ((D - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring]
    exact Real.rpow_natCast γ (D - 1)
  rw [hpow]
  field_simp [hDm1_pos.ne']

/-- Exact non-asymptotic lower bound for `½ I_{γ²}((D - 1)/2, 1/2)`:
for all `D ≥ 2` and `γ ∈ [0, 1]`,
`γ^(D - 1) / ((D - 1) * B((D - 1)/2, 1/2)) ≤ (1 / 2) * I_{γ²}((D - 1)/2, 1/2)`. -/
theorem half_regularizedIncompleteBeta_ge_div_beta {D : ℕ} (hD : 2 ≤ D) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    γ ^ (D - 1) / (((D : ℝ) - 1) * ProbabilityTheory.beta (((D : ℝ) - 1) / 2) (1 / 2)) ≤
      (1 / 2 : ℝ) * TauCeti.regularizedIncompleteBeta (((D : ℝ) - 1) / 2) (1 / 2) (γ ^ 2) := by
  have hDm1_pos : 0 < (D : ℝ) - 1 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have ha : 0 < ((D : ℝ) - 1) / 2 := by linarith
  have hb : 0 < (1 / 2 : ℝ) := by norm_num
  have hβ_pos : 0 < ProbabilityTheory.beta (((D : ℝ) - 1) / 2) (1 / 2) :=
    ProbabilityTheory.beta_pos ha hb
  have hγ2_mem : γ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg γ, by nlinarith⟩
  rw [TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha hb hγ2_mem]
  have hint_lower :
      ∫ t in (0 : ℝ)..(γ ^ 2), t ^ (((D : ℝ) - 1) / 2 - 1) ≤
        ∫ t in (0 : ℝ)..(γ ^ 2), t ^ (((D : ℝ) - 1) / 2 - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1) := by
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (((D : ℝ) - 1) / 2 - 1)) volume 0 (γ ^ 2) := by
      have := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha one_pos
        ⟨le_rfl, zero_le_one⟩ hγ2_mem
      simpa using this
    have hi2 : IntervalIntegrable
        (fun t : ℝ ↦ t ^ (((D : ℝ) - 1) / 2 - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1)) volume 0 (γ ^ 2) :=
      TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb ⟨le_rfl, zero_le_one⟩ hγ2_mem
    refine intervalIntegral.integral_mono_ae_restrict (sq_nonneg γ) hi1 hi2 ?_
    have hne1 : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) (γ ^ 2))), t ≠ 1 :=
      ae_restrict_of_ae (by simp [ae_iff])
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne1] with t ⟨ht0, ht1⟩ htn1
    have hlt1 : t < 1 := lt_of_le_of_ne (ht1.trans hγ2_mem.2) htn1
    have h1mt_pos : 0 < 1 - t := by linarith
    have h1mt_le : 1 - t ≤ 1 := by linarith
    have hrpow_ge : 1 ≤ (1 - t) ^ ((1 / 2 : ℝ) - 1) := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg h1mt_pos.le]
      exact one_le_inv_iff₀.mpr
        ⟨Real.rpow_pos_of_pos h1mt_pos _, Real.rpow_le_one h1mt_pos.le h1mt_le (by norm_num)⟩
    calc t ^ (((D : ℝ) - 1) / 2 - 1)
        = t ^ (((D : ℝ) - 1) / 2 - 1) * 1 := (mul_one _).symm
      _ ≤ t ^ (((D : ℝ) - 1) / 2 - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left hrpow_ge (Real.rpow_nonneg ht0 _)
  rw [integral_rpow_zero_sq hD hγ0] at hint_lower
  calc γ ^ (D - 1) / (((D : ℝ) - 1) * ProbabilityTheory.beta (((D : ℝ) - 1) / 2) (1 / 2))
      = (1 / 2 : ℝ) * ((2 * γ ^ (D - 1) / ((D : ℝ) - 1)) /
          ProbabilityTheory.beta (((D : ℝ) - 1) / 2) (1 / 2)) := by
        field_simp [hDm1_pos.ne', hβ_pos.ne']
    _ ≤ (1 / 2 : ℝ) *
          ((∫ t in (0 : ℝ)..(γ ^ 2), t ^ (((D : ℝ) - 1) / 2 - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1)) /
            ProbabilityTheory.beta (((D : ℝ) - 1) / 2) (1 / 2)) := by
        gcongr

/-- Exact non-asymptotic upper bound for `½ I_{γ²}((D - 1)/2, 1/2)`:
for all `D ≥ 2` and `γ ∈ [0, 1)`,
`(1 / 2) * I_{γ²}((D - 1)/2, 1/2) ≤ (√(1 - γ²))⁻¹ * (γ^(D - 1) / ((D - 1) * B((D - 1)/2, 1/2)))`. -/
theorem half_regularizedIncompleteBeta_le_div_beta {D : ℕ} (hD : 2 ≤ D) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (1 / 2 : ℝ) * TauCeti.regularizedIncompleteBeta (((D : ℝ) - 1) / 2) (1 / 2) (γ ^ 2) ≤
      (Real.sqrt (1 - γ ^ 2))⁻¹ *
        (γ ^ (D - 1) / (((D : ℝ) - 1) * ProbabilityTheory.beta (((D : ℝ) - 1) / 2) (1 / 2))) := by
  have hDm1_pos : 0 < (D : ℝ) - 1 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have ha : 0 < ((D : ℝ) - 1) / 2 := by linarith
  have hb : 0 < (1 / 2 : ℝ) := by norm_num
  have hβ_pos : 0 < ProbabilityTheory.beta (((D : ℝ) - 1) / 2) (1 / 2) :=
    ProbabilityTheory.beta_pos ha hb
  have h1mγ2_pos : 0 < 1 - γ ^ 2 := by nlinarith
  have hγ2_mem : γ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg γ, by nlinarith⟩
  rw [TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha hb hγ2_mem]
  have hint_upper :
      ∫ t in (0 : ℝ)..(γ ^ 2), t ^ (((D : ℝ) - 1) / 2 - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1) ≤
        (Real.sqrt (1 - γ ^ 2))⁻¹ * ∫ t in (0 : ℝ)..(γ ^ 2), t ^ (((D : ℝ) - 1) / 2 - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    have hi1 : IntervalIntegrable
        (fun t : ℝ ↦ t ^ (((D : ℝ) - 1) / 2 - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1)) volume 0 (γ ^ 2) :=
      TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb ⟨le_rfl, zero_le_one⟩ hγ2_mem
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (((D : ℝ) - 1) / 2 - 1)) volume 0 (γ ^ 2) := by
      have := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha one_pos
        ⟨le_rfl, zero_le_one⟩ hγ2_mem
      simpa using this
    refine intervalIntegral.integral_mono_ae_restrict (sq_nonneg γ) hi1 (hi2.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ⟨ht0, ht1⟩
    have h1mt_pos : 0 < 1 - t := by linarith
    have hrpow_le : (1 - t) ^ ((1 / 2 : ℝ) - 1) ≤ (Real.sqrt (1 - γ ^ 2))⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg h1mt_pos.le,
        ← Real.sqrt_eq_rpow]
      exact inv_anti₀ (Real.sqrt_pos.mpr h1mγ2_pos) (Real.sqrt_le_sqrt (by linarith))
    rw [mul_comm (Real.sqrt (1 - γ ^ 2))⁻¹]
    exact mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg ht0 _)
  rw [integral_rpow_zero_sq hD hγ0] at hint_upper
  calc (1 / 2 : ℝ) *
        ((∫ t in (0 : ℝ)..(γ ^ 2), t ^ (((D : ℝ) - 1) / 2 - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1)) /
          ProbabilityTheory.beta (((D : ℝ) - 1) / 2) (1 / 2))
      ≤ (1 / 2 : ℝ) *
          (((Real.sqrt (1 - γ ^ 2))⁻¹ * (2 * γ ^ (D - 1) / ((D : ℝ) - 1))) /
            ProbabilityTheory.beta (((D : ℝ) - 1) / 2) (1 / 2)) := by
        gcongr
    _ = (Real.sqrt (1 - γ ^ 2))⁻¹ *
          (γ ^ (D - 1) /
            (((D : ℝ) - 1) * ProbabilityTheory.beta (((D : ℝ) - 1) / 2) (1 / 2))) := by
        field_simp [hDm1_pos.ne', hβ_pos.ne']

/-- Asymptotic equivalence in Eqn. (4) (`main.tex:135-145`): for fixed `D ≥ 2`, as `γ → 0⁺`,
`(1 / 2) * I_{γ²}((D - 1)/2, 1/2) ~ γ^(D - 1) / ((D - 1) * B((D - 1)/2, 1/2))`. -/
theorem half_regularizedIncompleteBeta_isEquivalent_zero {D : ℕ} (hD : 2 ≤ D) :
    (fun γ : ℝ ↦ (1 / 2 : ℝ) *
        TauCeti.regularizedIncompleteBeta (((D : ℝ) - 1) / 2) (1 / 2) (γ ^ 2)) ~[𝓝[>] 0]
      (fun γ : ℝ ↦
        γ ^ (D - 1) / (((D : ℝ) - 1) * ProbabilityTheory.beta (((D : ℝ) - 1) / 2) (1 / 2))) := by
  have hDm1_pos : 0 < (D : ℝ) - 1 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have hβ_pos : 0 < ProbabilityTheory.beta (((D : ℝ) - 1) / 2) (1 / 2) :=
    ProbabilityTheory.beta_pos (by linarith) (by norm_num)
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hlim_hi : Tendsto (fun γ : ℝ ↦ (Real.sqrt (1 - γ ^ 2))⁻¹) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun γ : ℝ ↦ (Real.sqrt (1 - γ ^ 2))⁻¹) 0 := by
        have h1 : Real.sqrt (1 - (0 : ℝ) ^ 2) ≠ 0 := by norm_num
        exact (ContinuousAt.sqrt (continuousAt_const.sub (continuousAt_id.pow 2))).inv₀ h1
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with γ ⟨hγ0, hγ1⟩
      have hden_pos :
          0 < γ ^ (D - 1) / (((D : ℝ) - 1) * ProbabilityTheory.beta (((D : ℝ) - 1) / 2) (1 / 2)) :=
        div_pos (pow_pos hγ0 _) (mul_pos hDm1_pos hβ_pos)
      simp only [Pi.div_apply]
      exact (one_le_div hden_pos).mpr
        (half_regularizedIncompleteBeta_ge_div_beta hD hγ0.le hγ1.le)
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with γ ⟨hγ0, hγ1⟩
      have hden_pos :
          0 < γ ^ (D - 1) / (((D : ℝ) - 1) * ProbabilityTheory.beta (((D : ℝ) - 1) / 2) (1 / 2)) :=
        div_pos (pow_pos hγ0 _) (mul_pos hDm1_pos hβ_pos)
      simp only [Pi.div_apply]
      exact (div_le_iff₀ hden_pos).mpr
        (half_regularizedIncompleteBeta_le_div_beta hD hγ0.le hγ1)
  · filter_upwards [self_mem_nhdsWithin] with γ hγ
    exact (div_pos (pow_pos hγ _) (mul_pos hDm1_pos hβ_pos)).ne'

/-- `a ↦ B(a, 1/2)` is strictly decreasing on `(0, ∞)`. -/
private lemma beta_right_half_strictAnti :
    StrictAntiOn (fun a : ℝ ↦ ProbabilityTheory.beta a (1 / 2)) (Set.Ioi 0) := by
  intro a ha b hb hab
  dsimp only
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  rw [← TauCeti.integral_rpow_mul_one_sub_rpow ha h12,
    ← TauCeti.integral_rpow_mul_one_sub_rpow hb h12,
    intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  have hint_a : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1))
      (Set.Ioo 0 1) volume :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff).mpr ⟨ha, h12⟩
  have hint_b : IntegrableOn (fun t : ℝ ↦ t ^ (b - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1))
      (Set.Ioo 0 1) volume :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff).mpr ⟨hb, h12⟩
  rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  have hlt : 0 < ∫ t in Set.Ioo (0 : ℝ) 1,
      (t ^ (a - 1) - t ^ (b - 1)) * (1 - t) ^ ((1 / 2 : ℝ) - 1) := by
    let f : ℝ → ℝ := fun t ↦ (t ^ (a - 1) - t ^ (b - 1)) * (1 - t) ^ ((1 / 2 : ℝ) - 1)
    have hf_int : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume :=
      (hint_a.sub hint_b).congr_fun (fun t _ ↦ by dsimp [f]; ring) measurableSet_Ioo
    have hf_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f t := by
      intro t ht
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      have hle : t ^ (b - 1) ≤ t ^ (a - 1) :=
        Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by linarith : a - 1 ≤ b - 1)
      exact mul_nonneg (sub_nonneg.mpr hle) (Real.rpow_nonneg h1mt.le _)
    have hsub_set : Set.Icc (1 / 4 : ℝ) (1 / 2) ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hlow : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2),
        (t ^ (a - 1) * (1 - (1 / 2 : ℝ) ^ (b - a))) * (1 - t) ^ ((1 / 2 : ℝ) - 1) ≤ f t := by
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      have hpow_le : t ^ (b - a) ≤ (1 / 2 : ℝ) ^ (b - a) :=
        Real.rpow_le_rpow ht0.le ht.2 (by linarith)
      have hsplit : t ^ (b - 1) = t ^ (a - 1) * t ^ (b - a) := by
        rw [← Real.rpow_add ht0]; congr 1; ring
      have hdiff : t ^ (a - 1) * (1 - (1 / 2 : ℝ) ^ (b - a)) ≤ t ^ (a - 1) - t ^ (b - 1) := by
        rw [hsplit]
        nlinarith [Real.rpow_pos_of_pos ht0 (a - 1)]
      exact mul_le_mul_of_nonneg_right hdiff (Real.rpow_nonneg h1mt.le _)
    set c1 : ℝ :=
      min ((1 / 4 : ℝ) ^ (a - 1)) ((1 / 2 : ℝ) ^ (a - 1)) * (1 - (1 / 2 : ℝ) ^ (b - a))
    have hc1_pos : 0 < c1 := by
      have hlt1 : (1 / 2 : ℝ) ^ (b - a) < 1 :=
        Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
      exact mul_pos (lt_min (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_pos_of_pos (by norm_num) _)) (sub_pos.mpr hlt1)
    have hf_ge_c1 : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2), c1 ≤ f t := by
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      have hmin_le : min ((1 / 4 : ℝ) ^ (a - 1)) ((1 / 2 : ℝ) ^ (a - 1)) ≤ t ^ (a - 1) := by
        by_cases ha1 : 0 ≤ a - 1
        · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by norm_num) ht.1 ha1)
        · exact (min_le_right _ _).trans
            (Real.rpow_le_rpow_of_nonpos ht0 ht.2 (le_of_not_ge ha1))
      have h1mt_ge : (1 : ℝ) ≤ (1 - t) ^ ((1 / 2 : ℝ) - 1) := by
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg h1mt.le]
        exact one_le_inv_iff₀.mpr ⟨Real.rpow_pos_of_pos h1mt _,
          Real.rpow_le_one h1mt.le (by linarith [ht.1]) (by norm_num)⟩
      have hlt1 : 0 ≤ 1 - (1 / 2 : ℝ) ^ (b - a) :=
        sub_nonneg.mpr (Real.rpow_le_one (by norm_num) (by norm_num) (by linarith))
      calc c1 ≤ (t ^ (a - 1) * (1 - (1 / 2 : ℝ) ^ (b - a))) * 1 := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right hmin_le hlt1
        _ ≤ (t ^ (a - 1) * (1 - (1 / 2 : ℝ) ^ (b - a))) * (1 - t) ^ ((1 / 2 : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left h1mt_ge (mul_nonneg (Real.rpow_nonneg ht0.le _) hlt1)
        _ ≤ f t := hlow t ht
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ c1) (Set.Icc (1 / 4 : ℝ) (1 / 2)) volume :=
      integrableOn_const (by simp)
    have hle1 : ∫ _ in Set.Icc (1 / 4 : ℝ) (1 / 2), c1 ≤ ∫ t in Set.Icc (1 / 4 : ℝ) (1 / 2), f t :=
      setIntegral_mono_on hconst_int (hf_int.mono_set hsub_set) measurableSet_Icc hf_ge_c1
    have hle2 : ∫ t in Set.Icc (1 / 4 : ℝ) (1 / 2), f t ≤ ∫ t in Set.Ioo (0 : ℝ) 1, f t :=
      setIntegral_mono_set hf_int
        (ae_restrict_of_forall_mem measurableSet_Ioo hf_nonneg)
        (Filter.Eventually.of_forall hsub_set)
    have hpos_const : 0 < ∫ _ in Set.Icc (1 / 4 : ℝ) (1 / 2), c1 := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by norm_num)]
      positivity
    exact lt_of_lt_of_le hpos_const (hle1.trans hle2)
  have hsub :
      (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1)) -
        (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (b - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1)) =
      ∫ t in Set.Ioo (0 : ℝ) 1, (t ^ (a - 1) - t ^ (b - 1)) * (1 - t) ^ ((1 / 2 : ℝ) - 1) := by
    rw [← integral_sub hint_a hint_b]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by ring
  linarith

/-- For every `D ≥ 2`, `B((D - 1)/2, 1/2) ≤ π` (`main.tex:140`). -/
theorem beta_half_le_pi {D : ℕ} (hD : 2 ≤ D) :
    ProbabilityTheory.beta (((D : ℝ) - 1) / 2) (1 / 2) ≤ Real.pi := by
  have hhalf_eq : ProbabilityTheory.beta (1 / 2) (1 / 2) = Real.pi := by
    rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq]
    norm_num [Real.Gamma_one, Real.mul_self_sqrt Real.pi_pos.le]
  rw [← hhalf_eq]
  have hle : (1 / 2 : ℝ) ≤ ((D : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  rcases hle.eq_or_lt with heq | hlt
  · rw [← heq]
  · exact (beta_right_half_strictAnti (Set.mem_Ioi.mpr (by norm_num))
      (Set.mem_Ioi.mpr (by linarith)) hlt).le

/-- Exact non-asymptotic lower bound from Eqn. (4) (`main.tex:143`): for all `D ≥ 2` and
`γ ∈ [0, 1]`, `γ^(D - 1) / (π * (D - 1)) ≤ (1 / 2) * I_{γ²}((D - 1)/2, 1/2)`. -/
theorem half_regularizedIncompleteBeta_ge_div_pi {D : ℕ} (hD : 2 ≤ D) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    γ ^ (D - 1) / (Real.pi * ((D : ℝ) - 1)) ≤
      (1 / 2 : ℝ) * TauCeti.regularizedIncompleteBeta (((D : ℝ) - 1) / 2) (1 / 2) (γ ^ 2) := by
  have hDm1_pos : 0 < (D : ℝ) - 1 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have hβ_pos : 0 < ProbabilityTheory.beta (((D : ℝ) - 1) / 2) (1 / 2) :=
    ProbabilityTheory.beta_pos (by linarith) (by norm_num)
  calc γ ^ (D - 1) / (Real.pi * ((D : ℝ) - 1))
      = γ ^ (D - 1) / (((D : ℝ) - 1) * Real.pi) := by ring
    _ ≤ γ ^ (D - 1) / (((D : ℝ) - 1) * ProbabilityTheory.beta (((D : ℝ) - 1) / 2) (1 / 2)) := by
        gcongr
        exact beta_half_le_pi hD
    _ ≤ (1 / 2 : ℝ) * TauCeti.regularizedIncompleteBeta (((D : ℝ) - 1) / 2) (1 / 2) (γ ^ 2) :=
        half_regularizedIncompleteBeta_ge_div_beta hD hγ0 hγ1

/-- Telescoping Beta identity: `B(a, 1/2) * B(a + 1/2, 1/2) = π / a` for `a > 0`. -/
private lemma beta_half_mul_beta_add_half {a : ℝ} (ha : 0 < a) :
    ProbabilityTheory.beta a (1 / 2) * ProbabilityTheory.beta (a + 1 / 2) (1 / 2) =
      Real.pi / a := by
  rw [ProbabilityTheory.beta, ProbabilityTheory.beta, Real.Gamma_one_half_eq,
    show a + 1 / 2 + 1 / 2 = a + 1 by ring, Real.Gamma_add_one ha.ne']
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGa2 : Real.Gamma (a + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [ha.ne', hGa, hGa2]
  rw [Real.sq_sqrt Real.pi_pos.le]

/-- Exact elementary Stirling-type lower bound on `B(a, 1/2)`:
for all `a > 0`, `√(π / a) < B(a, 1/2)`. -/
theorem sqrt_pi_div_lt_beta_half {a : ℝ} (ha : 0 < a) :
    Real.sqrt (Real.pi / a) < ProbabilityTheory.beta a (1 / 2) := by
  have hβ_pos : 0 < ProbabilityTheory.beta a (1 / 2) :=
    ProbabilityTheory.beta_pos ha (by norm_num)
  have hlt : ProbabilityTheory.beta (a + 1 / 2) (1 / 2) < ProbabilityTheory.beta a (1 / 2) :=
    beta_right_half_strictAnti (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr (by linarith)) (by linarith)
  have hsq : Real.pi / a < ProbabilityTheory.beta a (1 / 2) ^ 2 := by
    calc Real.pi / a
        = ProbabilityTheory.beta a (1 / 2) * ProbabilityTheory.beta (a + 1 / 2) (1 / 2) :=
          (beta_half_mul_beta_add_half ha).symm
      _ < ProbabilityTheory.beta a (1 / 2) * ProbabilityTheory.beta a (1 / 2) :=
          mul_lt_mul_of_pos_left hlt hβ_pos
      _ = ProbabilityTheory.beta a (1 / 2) ^ 2 := (sq _).symm
  rw [Real.sqrt_lt' hβ_pos]
  exact hsq

/-- Exact elementary Stirling-type upper bound on `B(a, 1/2)`:
for all `a > 1/2`, `B(a, 1/2) < √(π / (a - 1/2))`. -/
theorem beta_half_lt_sqrt_pi_div_sub {a : ℝ} (ha : 1 / 2 < a) :
    ProbabilityTheory.beta a (1 / 2) < Real.sqrt (Real.pi / (a - 1 / 2)) := by
  have ha' : 0 < a - 1 / 2 := by linarith
  have hβ_pos : 0 < ProbabilityTheory.beta a (1 / 2) :=
    ProbabilityTheory.beta_pos (by linarith) (by norm_num)
  have hlt : ProbabilityTheory.beta a (1 / 2) < ProbabilityTheory.beta (a - 1 / 2) (1 / 2) :=
    beta_right_half_strictAnti (Set.mem_Ioi.mpr ha') (Set.mem_Ioi.mpr (by linarith)) (by linarith)
  have hsq : ProbabilityTheory.beta a (1 / 2) ^ 2 < Real.pi / (a - 1 / 2) := by
    calc ProbabilityTheory.beta a (1 / 2) ^ 2
        = ProbabilityTheory.beta a (1 / 2) * ProbabilityTheory.beta a (1 / 2) := sq _
      _ < ProbabilityTheory.beta (a - 1 / 2) (1 / 2) * ProbabilityTheory.beta a (1 / 2) :=
          mul_lt_mul_of_pos_right hlt hβ_pos
      _ = Real.pi / (a - 1 / 2) := by
          have := beta_half_mul_beta_add_half ha'
          rwa [sub_add_cancel] at this
  exact Real.lt_sqrt_of_sq_lt hsq

/-- Stirling asymptotic for `B((D - 1)/2, 1/2)` (`main.tex:146-149`):
`B((D - 1)/2, 1/2) ~[atTop] √(2π / (D - 1))`. -/
theorem beta_half_isEquivalent_atTop :
    (fun D : ℕ ↦ ProbabilityTheory.beta (((D : ℝ) - 1) / 2) (1 / 2)) ~[atTop]
      (fun D : ℕ ↦ Real.sqrt (2 * Real.pi / ((D : ℝ) - 1))) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hhi : Tendsto (fun D : ℕ ↦ Real.sqrt (((D : ℝ) - 1) / ((D : ℝ) - 2))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun D : ℕ ↦ ((D : ℝ) - 1) / ((D : ℝ) - 2)) atTop (𝓝 1) := by
        have hrew : ∀ᶠ D : ℕ in atTop,
            ((D : ℝ) - 1) / ((D : ℝ) - 2) = 1 + 1 / ((D : ℝ) - 2) := by
          filter_upwards [eventually_ge_atTop 3] with D hD
          have h2 : (D : ℝ) - 2 ≠ 0 := by
            have : (3 : ℝ) ≤ D := by exact_mod_cast hD
            linarith
          field_simp [h2]; ring
        refine Tendsto.congr' (hrew.mono fun _ h ↦ h.symm) ?_
        have hzero : Tendsto (fun D : ℕ ↦ (1 : ℝ) / ((D : ℝ) - 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.add hzero
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with D hD
      have hD3 : (3 : ℝ) ≤ D := by exact_mod_cast hD
      have hden_pos : 0 < Real.sqrt (2 * Real.pi / ((D : ℝ) - 1)) :=
        Real.sqrt_pos.mpr (div_pos (by positivity) (by linarith))
      simp only [Pi.div_apply]
      rw [one_le_div hden_pos]
      have hlo := sqrt_pi_div_lt_beta_half (a := ((D : ℝ) - 1) / 2) (by linarith)
      rw [show Real.pi / (((D : ℝ) - 1) / 2) = 2 * Real.pi / ((D : ℝ) - 1) by
        rw [div_div_eq_mul_div, mul_comm]] at hlo
      exact hlo.le
    · filter_upwards [eventually_ge_atTop 3] with D hD
      have hD3 : (3 : ℝ) ≤ D := by exact_mod_cast hD
      have hden_pos : 0 < Real.sqrt (2 * Real.pi / ((D : ℝ) - 1)) :=
        Real.sqrt_pos.mpr (div_pos (by positivity) (by linarith))
      simp only [Pi.div_apply]
      rw [div_le_iff₀ hden_pos]
      have hup := beta_half_lt_sqrt_pi_div_sub (a := ((D : ℝ) - 1) / 2) (by linarith)
      have hprod : Real.sqrt (((D : ℝ) - 1) / ((D : ℝ) - 2)) *
          Real.sqrt (2 * Real.pi / ((D : ℝ) - 1)) =
          Real.sqrt (Real.pi / (((D : ℝ) - 1) / 2 - 1 / 2)) := by
        rw [← Real.sqrt_mul (div_nonneg (by linarith) (by linarith))]
        congr 1
        have hDm1 : (D : ℝ) - 1 ≠ 0 := by linarith
        have hDm2 : (D : ℝ) - 2 ≠ 0 := by linarith
        rw [show ((D : ℝ) - 1) / 2 - 1 / 2 = ((D : ℝ) - 2) / 2 by ring]
        field_simp [hDm1, hDm2]
      rw [hprod]
      exact hup.le
  · filter_upwards [eventually_ge_atTop 2] with D hD
    have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
    exact (Real.sqrt_pos.mpr (div_pos (by positivity) (by linarith))).ne'

/-- Uniform high-dimensional lower bound valid for **all** `D ≥ 2` and `γ ∈ [0, 1]`:
`γ^(D - 1) / (2 * √π * √(D - 1)) ≤ (1 / 2) * I_{γ²}((D - 1)/2, 1/2)`. -/
theorem half_regularizedIncompleteBeta_ge_div_two_sqrt_pi {D : ℕ} (hD : 2 ≤ D) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    γ ^ (D - 1) / (2 * Real.sqrt Real.pi * Real.sqrt ((D : ℝ) - 1)) ≤
      (1 / 2 : ℝ) * TauCeti.regularizedIncompleteBeta (((D : ℝ) - 1) / 2) (1 / 2) (γ ^ 2) := by
  have hDm1_pos : 0 < (D : ℝ) - 1 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have hβ_pos : 0 < ProbabilityTheory.beta (((D : ℝ) - 1) / 2) (1 / 2) :=
    ProbabilityTheory.beta_pos (by linarith) (by norm_num)
  have hbound :
      ((D : ℝ) - 1) * ProbabilityTheory.beta (((D : ℝ) - 1) / 2) (1 / 2) ≤
        2 * Real.sqrt Real.pi * Real.sqrt ((D : ℝ) - 1) := by
    by_cases hD2 : D = 2
    · subst hD2
      simp only [Nat.cast_ofNat]
      have hβ2 : ProbabilityTheory.beta (((2 : ℝ) - 1) / 2) (1 / 2) = Real.pi := by
        rw [show ((2 : ℝ) - 1) / 2 = 1 / 2 by ring, ProbabilityTheory.beta, Real.Gamma_one_half_eq]
        norm_num [Real.Gamma_one, Real.mul_self_sqrt Real.pi_pos.le]
      rw [hβ2]
      norm_num
      have hpi_le : Real.pi ≤ 4 := Real.pi_lt_four.le
      have hsqrt_le : Real.sqrt Real.pi ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith
      nlinarith [Real.sq_sqrt Real.pi_pos.le, Real.sqrt_pos.mpr Real.pi_pos]
    · have hD3 : (3 : ℝ) ≤ D := by exact_mod_cast (by omega : 3 ≤ D)
      have hup := beta_half_lt_sqrt_pi_div_sub (a := ((D : ℝ) - 1) / 2) (by linarith)
      have hratio : Real.pi / (((D : ℝ) - 1) / 2 - 1 / 2) ≤ 4 * Real.pi / ((D : ℝ) - 1) := by
        rw [show ((D : ℝ) - 1) / 2 - 1 / 2 = ((D : ℝ) - 2) / 2 by ring,
          div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith [Real.pi_pos]
      have hsqrt_bound :
          ProbabilityTheory.beta (((D : ℝ) - 1) / 2) (1 / 2) ≤
            2 * Real.sqrt Real.pi / Real.sqrt ((D : ℝ) - 1) := by
        calc ProbabilityTheory.beta (((D : ℝ) - 1) / 2) (1 / 2)
            ≤ Real.sqrt (Real.pi / (((D : ℝ) - 1) / 2 - 1 / 2)) := hup.le
          _ ≤ Real.sqrt (4 * Real.pi / ((D : ℝ) - 1)) := Real.sqrt_le_sqrt hratio
          _ = 2 * Real.sqrt Real.pi / Real.sqrt ((D : ℝ) - 1) := by
              rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
                show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      calc ((D : ℝ) - 1) * ProbabilityTheory.beta (((D : ℝ) - 1) / 2) (1 / 2)
          ≤ ((D : ℝ) - 1) * (2 * Real.sqrt Real.pi / Real.sqrt ((D : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hsqrt_bound hDm1_pos.le
        _ = 2 * Real.sqrt Real.pi * Real.sqrt ((D : ℝ) - 1) := by
            have hs_ne : Real.sqrt ((D : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hDm1_pos).ne'
            field_simp [hs_ne]
            rw [Real.sq_sqrt hDm1_pos.le]
  calc γ ^ (D - 1) / (2 * Real.sqrt Real.pi * Real.sqrt ((D : ℝ) - 1))
      ≤ γ ^ (D - 1) / (((D : ℝ) - 1) * ProbabilityTheory.beta (((D : ℝ) - 1) / 2) (1 / 2)) := by
        gcongr
    _ ≤ (1 / 2 : ℝ) * TauCeti.regularizedIncompleteBeta (((D : ℝ) - 1) / 2) (1 / 2) (γ ^ 2) :=
        half_regularizedIncompleteBeta_ge_div_beta hD hγ0 hγ1

/-- Joint asymptotic equivalence in Eqn. (5) (`main.tex:149`): as `D → ∞` and `γ → 0⁺`,
`(1 / 2) * I_{γ²}((D - 1)/2, 1/2) ~ γ^(D - 1) / √(2π (D - 1))`. -/
theorem half_regularizedIncompleteBeta_isEquivalent_joint :
    (fun p : ℕ × ℝ ↦ (1 / 2 : ℝ) *
        TauCeti.regularizedIncompleteBeta (((p.1 : ℝ) - 1) / 2) (1 / 2) (p.2 ^ 2))
      ~[atTop ×ˢ 𝓝[>] (0 : ℝ)]
      (fun p : ℕ × ℝ ↦ p.2 ^ (p.1 - 1) / Real.sqrt (2 * Real.pi * ((p.1 : ℝ) - 1))) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hbeta_lim : Tendsto (fun p : ℕ × ℝ ↦
        Real.sqrt (2 * Real.pi / ((p.1 : ℝ) - 1)) /
          ProbabilityTheory.beta (((p.1 : ℝ) - 1) / 2) (1 / 2))
        (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h1 := (Asymptotics.isEquivalent_iff_tendsto_one (by
        filter_upwards [eventually_ge_atTop 2] with D hD
        have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
        exact (ProbabilityTheory.beta_pos (by linarith) (by norm_num)).ne')).mp
          beta_half_isEquivalent_atTop.symm
      exact h1.comp tendsto_fst
    have hlim_hi :
        Tendsto (fun p : ℕ × ℝ ↦
          (Real.sqrt (1 - p.2 ^ 2))⁻¹ *
            (Real.sqrt (2 * Real.pi / ((p.1 : ℝ) - 1)) /
              ProbabilityTheory.beta (((p.1 : ℝ) - 1) / 2) (1 / 2)))
          (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hγ : Tendsto (fun p : ℕ × ℝ ↦ (Real.sqrt (1 - p.2 ^ 2))⁻¹)
          (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hc : ContinuousAt (fun γ : ℝ ↦ (Real.sqrt (1 - γ ^ 2))⁻¹) 0 := by
          have h1 : Real.sqrt (1 - (0 : ℝ) ^ 2) ≠ 0 := by norm_num
          exact (ContinuousAt.sqrt (continuousAt_const.sub (continuousAt_id.pow 2))).inv₀ h1
        have hγ0 : Tendsto (fun γ : ℝ ↦ (Real.sqrt (1 - γ ^ 2))⁻¹) (𝓝[>] 0) (𝓝 1) := by
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        exact hγ0.comp tendsto_snd
      simpa using hγ.mul hbeta_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbeta_lim hlim_hi ?_ ?_
    · filter_upwards [Filter.prod_mem_prod (eventually_ge_atTop 2)
        (Ioo_mem_nhdsGT (zero_lt_one' ℝ))] with ⟨D, γ⟩ ⟨hD, hγ0, hγ1⟩
      have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
      have hDm1 : 0 < (D : ℝ) - 1 := by linarith
      have hβ : 0 < ProbabilityTheory.beta (((D : ℝ) - 1) / 2) (1 / 2) :=
        ProbabilityTheory.beta_pos (by linarith) (by norm_num)
      have hden_pos : 0 < γ ^ (D - 1) / Real.sqrt (2 * Real.pi * ((D : ℝ) - 1)) :=
        div_pos (pow_pos hγ0 _) (Real.sqrt_pos.mpr (by positivity))
      simp only [Pi.div_apply]
      rw [le_div_iff₀ hden_pos]
      have heq :
          Real.sqrt (2 * Real.pi / ((D : ℝ) - 1)) /
            ProbabilityTheory.beta (((D : ℝ) - 1) / 2) (1 / 2) *
            (γ ^ (D - 1) / Real.sqrt (2 * Real.pi * ((D : ℝ) - 1))) =
          γ ^ (D - 1) / (((D : ℝ) - 1) * ProbabilityTheory.beta (((D : ℝ) - 1) / 2) (1 / 2)) := by
        rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi) ((D : ℝ) - 1)]
        have hs1 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hs2 : Real.sqrt ((D : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hDm1).ne'
        have hsq : Real.sqrt ((D : ℝ) - 1) * Real.sqrt ((D : ℝ) - 1) = (D : ℝ) - 1 :=
          Real.mul_self_sqrt hDm1.le
        field_simp [hs1, hs2, hβ.ne', hDm1.ne']
        nlinarith [hsq]
      rw [heq]
      exact half_regularizedIncompleteBeta_ge_div_beta hD hγ0.le hγ1.le
    · filter_upwards [Filter.prod_mem_prod (eventually_ge_atTop 2)
        (Ioo_mem_nhdsGT (zero_lt_one' ℝ))] with ⟨D, γ⟩ ⟨hD, hγ0, hγ1⟩
      have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
      have hDm1 : 0 < (D : ℝ) - 1 := by linarith
      have hβ : 0 < ProbabilityTheory.beta (((D : ℝ) - 1) / 2) (1 / 2) :=
        ProbabilityTheory.beta_pos (by linarith) (by norm_num)
      have hden_pos : 0 < γ ^ (D - 1) / Real.sqrt (2 * Real.pi * ((D : ℝ) - 1)) :=
        div_pos (pow_pos hγ0 _) (Real.sqrt_pos.mpr (by positivity))
      simp only [Pi.div_apply]
      rw [div_le_iff₀ hden_pos]
      have heq :
          (Real.sqrt (1 - γ ^ 2))⁻¹ *
            (Real.sqrt (2 * Real.pi / ((D : ℝ) - 1)) /
              ProbabilityTheory.beta (((D : ℝ) - 1) / 2) (1 / 2)) *
            (γ ^ (D - 1) / Real.sqrt (2 * Real.pi * ((D : ℝ) - 1))) =
          (Real.sqrt (1 - γ ^ 2))⁻¹ *
            (γ ^ (D - 1) /
              (((D : ℝ) - 1) * ProbabilityTheory.beta (((D : ℝ) - 1) / 2) (1 / 2))) := by
        rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi) ((D : ℝ) - 1)]
        have hs1 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hs2 : Real.sqrt ((D : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hDm1).ne'
        field_simp [hs1, hs2, hβ.ne', hDm1.ne']
        rw [Real.sq_sqrt hDm1.le]
      rw [heq]
      exact half_regularizedIncompleteBeta_le_div_beta hD hγ0.le hγ1
  · filter_upwards [Filter.prod_mem_prod (eventually_ge_atTop 2) self_mem_nhdsWithin]
      with ⟨D, γ⟩ ⟨hD, hγ0⟩
    have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
    have hDm1 : 0 < (D : ℝ) - 1 := by linarith
    exact (div_pos (pow_pos hγ0 _) (Real.sqrt_pos.mpr (by positivity))).ne'

end Papers.arxiv_2503_17308
