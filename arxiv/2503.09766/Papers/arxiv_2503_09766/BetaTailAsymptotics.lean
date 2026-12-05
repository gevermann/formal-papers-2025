/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo O. De Carvalho, Fábio P. Machado,
   "Frog model on Z with random survival parameter", arXiv:2503.09766,
   https://arxiv.org/abs/2503.09766, DOI: https://doi.org/10.1016/j.spa.2025.104856. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.09766/README.md.
-/

public import Papers.arxiv_2503_09766.EulerBetaLimits
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Beta-Integral Tail Asymptotics for the Frog Model

This module proves the Beta-integral tail asymptotics for `n * ∫ x, frogRightTailBase x ^ n`
under `betaMeasure α β` across the three regimes `β > 1/2`, `0 < β < 1/2`, and `β = 1/2` with
`α > frogBetaCritAlpha m` (`beta-ressubmissao_SPA-02Out.tex`).

## Main declarations

- `tendsto_natCast_mul_integral_frogRightTailBase_pow_betaMeasure`: for `α > 0` and `β > 1/2`,
  `n * ∫ x, frogRightTailBase x ^ n ∂betaMeasure α β → 0`.
- `tendsto_natCast_mul_integral_frogRightTailBase_pow_betaMeasure_atTop`: for `α > 0` and
  `0 < β < 1/2`, `n * ∫ x, frogRightTailBase x ^ n ∂betaMeasure α β → ∞`.
- `liminf_ennreal_natCast_mul_integral_frogRightTailBase_pow_betaMeasure_eq_top`: `ℝ≥0∞`-valued
  `liminf = ⊤` for `0 < β < 1/2`.
- `inv_lt_liminf_ennreal_natCast_mul_integral_frogRightTailBase_pow_betaMeasure_half`: for
  `m ≠ 0` and `frogBetaCritAlpha m < α`, `m⁻¹ < liminf` at `β = 1/2`.

## Source correspondence

- Proof of Theorem 1.4 (`\label{teo:>1}`, `beta-ressubmissao_SPA-02Out.tex`, lines 400–425):
  `tendsto_natCast_mul_integral_frogRightTailBase_pow_betaMeasure`.
- Proof of Theorem 1.5 (`\label{teo:<0.5}`, `beta-ressubmissao_SPA-02Out.tex`, lines 430–466):
  `tendsto_natCast_mul_integral_frogRightTailBase_pow_betaMeasure_atTop`,
  `liminf_ennreal_natCast_mul_integral_frogRightTailBase_pow_betaMeasure_eq_top`,
  `inv_lt_liminf_ennreal_natCast_mul_integral_frogRightTailBase_pow_betaMeasure_half`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2503_09766

private lemma frogRightTailBase_le_one_div_one_add_sqrt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    frogRightTailBase x ≤ 1 / (1 + Real.sqrt (1 - x)) := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1.le
  have hprod : 1 - x ≤ 1 - x ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (1 - x) ≤ Real.sqrt (1 - x ^ 2) := Real.sqrt_le_sqrt hprod
  have hrat : (1 - Real.sqrt (1 - x)) / x = 1 / (1 + Real.sqrt (1 - x)) := by
    have hden : 1 + Real.sqrt (1 - x) ≠ 0 := by positivity
    rw [div_eq_div_iff hx0.ne' hden]
    calc
      (1 - Real.sqrt (1 - x)) * (1 + Real.sqrt (1 - x))
          = 1 - (Real.sqrt (1 - x)) ^ 2 := by ring
      _ = 1 - (1 - x) := by rw [Real.sq_sqrt h1x]
      _ = 1 * x := by ring
  rw [frogRightTailBase_def, ← hrat]
  exact div_le_div_of_nonneg_right (sub_le_sub_left hsqrt 1) hx0.le

private lemma integrableOn_betaKernel_mul_frogRightTailBase_pow {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    IntegrableOn
      (fun x : ℝ ↦ (x ^ (α - 1) * (1 - x) ^ (β - 1)) * frogRightTailBase x ^ n)
      (Set.Ioo 0 1) := by
  have hdom : IntegrableOn (fun x : ℝ ↦ x ^ (α - 1) * (1 - x) ^ (β - 1)) (Set.Ioo 0 1) :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hα, hβ⟩
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hker : 0 ≤ x ^ (α - 1) * (1 - x) ^ (β - 1) :=
    mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
  have htail0 : 0 ≤ frogRightTailBase x := frogRightTailBase_nonneg hx.1.le hx.2.le
  have htail1 : frogRightTailBase x ≤ 1 := frogRightTailBase_le_one hx.1.le hx.2.le
  have hpow0 : 0 ≤ frogRightTailBase x ^ n := pow_nonneg htail0 n
  have hpow1 : frogRightTailBase x ^ n ≤ 1 := pow_le_one₀ htail0 htail1
  rw [Real.norm_of_nonneg (mul_nonneg hker hpow0)]
  exact mul_le_of_le_one_right hker hpow1

private lemma integral_Ico_one_sub_rpow {β z : ℝ} (hβ : 0 < β) (hz1 : z ≤ 1) :
    ∫ x in Set.Ico z 1, (1 - x) ^ (β - 1) = (1 - z) ^ β / β := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hz1]
  have hcomp : ∫ x in z..1, (1 - x) ^ (β - 1) = ∫ u in (0 : ℝ)..(1 - z), u ^ (β - 1) := by
    have h := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (β - 1)) (1 : ℝ)
      (a := z) (b := 1)
    simpa [sub_self] using h
  rw [hcomp, integral_rpow (Or.inl (by linarith : -1 < β - 1))]
  simp [Real.zero_rpow hβ.ne']

/-- Upper tail vanishing for `β > 1 / 2`: `n * ∫ x, frogRightTailBase x ^ n ∂betaMeasure α β → 0`
as `n → ∞`. -/
theorem tendsto_natCast_mul_integral_frogRightTailBase_pow_betaMeasure {α β : ℝ}
    (hα : 0 < α) (hβ : 1 / 2 < β) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ∫ x, frogRightTailBase x ^ n ∂betaMeasure α β)
      atTop (nhds 0) := by
  have hβ0 : 0 < β := by linarith
  have hBpos : 0 < ProbabilityTheory.beta α β := beta_pos hα hβ0
  let γ : ℝ := (max (1 / β) 1 + 2) / 2
  have hinv_lt : 1 / β < 2 := by
    rw [div_lt_iff₀ hβ0]
    linarith
  have hmax_lt : max (1 / β) 1 < 2 := max_lt hinv_lt one_lt_two
  have hγ1 : 1 < γ := by
    dsimp [γ]
    linarith [le_max_right (1 / β) 1]
  have hγ2 : γ < 2 := by
    dsimp [γ]
    linarith
  have hγβ : 1 < γ * β := by
    have hinv_lt_γ : 1 / β < γ := by
      dsimp [γ]
      linarith [le_max_left (1 / β) 1]
    exact (div_lt_iff₀ hβ0).mp hinv_lt_γ
  let Cα : ℝ := max 1 ((1 / 2 : ℝ) ^ (α - 1))
  have hCα_nonneg : 0 ≤ Cα := le_max_of_le_left zero_le_one
  let upper : ℕ → ℝ := fun n ↦
    (n : ℝ) * ((1 - (n : ℝ) ^ (-γ / 2)) ^ n / (1 - (n : ℝ) ^ (-γ)) ^ n) +
      (Cα / (ProbabilityTheory.beta α β * β)) * (n : ℝ) ^ (1 - γ * β)
  have hupper : Tendsto upper atTop (nhds 0) := by
    have h1 := tendsto_natCast_mul_one_sub_rpow_div hγ1 hγ2
    have h2 : Tendsto (fun n : ℕ ↦ (Cα / (ProbabilityTheory.beta α β * β)) *
        (n : ℝ) ^ (-(γ * β - 1))) atTop (nhds 0) := by
      have hp := (tendsto_rpow_neg_atTop (sub_pos.mpr hγβ)).comp tendsto_natCast_atTop_atTop
      simpa using hp.const_mul (Cα / (ProbabilityTheory.beta α β * β))
    have h2' : Tendsto (fun n : ℕ ↦ (Cα / (ProbabilityTheory.beta α β * β)) *
        (n : ℝ) ^ (1 - γ * β)) atTop (nhds 0) := by
      refine h2.congr fun n ↦ ?_
      ring_nf
    simpa [upper] using h1.add h2'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · refine Eventually.of_forall fun n ↦ ?_
    refine mul_nonneg (Nat.cast_nonneg n) ?_
    refine integral_nonneg_of_ae ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure α β] with x hx
    exact pow_nonneg (frogRightTailBase_nonneg hx.1.le hx.2.le) n
  · have hev_half : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-γ) ≤ 1 / 2 := by
      have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-γ)) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (zero_lt_one.trans hγ1)).comp tendsto_natCast_atTop_atTop
      exact hpow.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [eventually_ge_atTop 2, hev_half] with n hn2 hn_half
    have hn0 : (0 : ℝ) < n := by positivity
    let z : ℝ := 1 - (n : ℝ) ^ (-γ)
    have hz_half : 1 / 2 ≤ z := by dsimp [z]; linarith
    have hz0 : 0 < z := by linarith
    have hz1 : z < 1 := by
      have hpos : 0 < (n : ℝ) ^ (-γ) := Real.rpow_pos_of_pos hn0 _
      dsimp [z]
      linarith
    have hrew : ∫ x, frogRightTailBase x ^ n ∂betaMeasure α β =
        (1 / ProbabilityTheory.beta α β) *
          ∫ x in Set.Ioo (0 : ℝ) 1, (x ^ (α - 1) * (1 - x) ^ (β - 1)) * frogRightTailBase x ^ n :=
      TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hα hβ0 _
    rw [hrew]
    have hIntAll := integrableOn_betaKernel_mul_frogRightTailBase_pow hα hβ0 n
    have hsplit :
        ∫ x in Set.Ioo (0 : ℝ) 1,
            (x ^ (α - 1) * (1 - x) ^ (β - 1)) * frogRightTailBase x ^ n =
          (∫ x in Set.Ioo (0 : ℝ) z,
            (x ^ (α - 1) * (1 - x) ^ (β - 1)) * frogRightTailBase x ^ n) +
          ∫ x in Set.Ico z 1,
            (x ^ (α - 1) * (1 - x) ^ (β - 1)) * frogRightTailBase x ^ n := by
      rw [← Set.Ioo_union_Ico_eq_Ioo hz0 hz1.le] at hIntAll ⊢
      refine setIntegral_union ?_ measurableSet_Ico
        (hIntAll.mono_set Set.subset_union_left) (hIntAll.mono_set Set.subset_union_right)
      exact Set.disjoint_left.mpr fun x h1 h2 ↦ h1.2.not_ge h2.1
    have hsqrt_z : Real.sqrt (1 - z) = (n : ℝ) ^ (-γ / 2) := by
      rw [show (1 : ℝ) - z = (n : ℝ) ^ (-γ) by dsimp [z]; ring, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hn0.le]
      congr 1
      ring
    have hfrac_z : 1 / (1 + Real.sqrt (1 - z)) =
        (1 - (n : ℝ) ^ (-γ / 2)) / (1 - (n : ℝ) ^ (-γ)) := by
      have h1z_nn : 0 ≤ 1 - z := by linarith
      have hz_ne : z ≠ 0 := hz0.ne'
      have hden : 1 + Real.sqrt (1 - z) ≠ 0 := by positivity
      rw [← hsqrt_z]
      change 1 / (1 + Real.sqrt (1 - z)) = (1 - Real.sqrt (1 - z)) / z
      rw [div_eq_div_iff hden hz_ne]
      calc
        1 * z = 1 - (1 - z) := by ring
        _ = 1 - (Real.sqrt (1 - z)) ^ 2 := by rw [Real.sq_sqrt h1z_nn]
        _ = (1 - Real.sqrt (1 - z)) * (1 + Real.sqrt (1 - z)) := by ring
    have hpiece1 :
        ∫ x in Set.Ioo (0 : ℝ) z,
            (x ^ (α - 1) * (1 - x) ^ (β - 1)) * frogRightTailBase x ^ n ≤
          ((1 - (n : ℝ) ^ (-γ / 2)) ^ n / (1 - (n : ℝ) ^ (-γ)) ^ n) *
            ProbabilityTheory.beta α β := by
      let q : ℝ := (1 - (n : ℝ) ^ (-γ / 2)) / (1 - (n : ℝ) ^ (-γ))
      have hq_pow : q ^ n = (1 - (n : ℝ) ^ (-γ / 2)) ^ n / (1 - (n : ℝ) ^ (-γ)) ^ n := by
        dsimp [q]; rw [div_pow]
      have hkerInt : IntegrableOn (fun x : ℝ ↦ x ^ (α - 1) * (1 - x) ^ (β - 1))
          (Set.Ioo (0 : ℝ) 1) :=
        TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hα, hβ0⟩
      have hmono :
          ∫ x in Set.Ioo (0 : ℝ) z,
              (x ^ (α - 1) * (1 - x) ^ (β - 1)) * frogRightTailBase x ^ n ≤
            ∫ x in Set.Ioo (0 : ℝ) z, q ^ n * (x ^ (α - 1) * (1 - x) ^ (β - 1)) := by
        refine setIntegral_mono_on
          (hIntAll.mono_set (Set.Ioo_subset_Ioo_right hz1.le))
          ((hkerInt.mono_set (Set.Ioo_subset_Ioo_right hz1.le)).const_mul (q ^ n))
          measurableSet_Ioo fun x hx ↦ ?_
        have hle1 : frogRightTailBase x ≤ q := by
          have h1 := frogRightTailBase_le_one_div_one_add_sqrt hx.1 (hx.2.trans hz1)
          have h2 : 1 / (1 + Real.sqrt (1 - x)) ≤ 1 / (1 + Real.sqrt (1 - z)) := by
            have hsqrt_le : Real.sqrt (1 - z) ≤ Real.sqrt (1 - x) :=
              Real.sqrt_le_sqrt (by linarith [hx.2])
            exact one_div_le_one_div_of_le (by positivity) (add_le_add_right hsqrt_le 1)
          exact h1.trans (h2.trans_eq hfrac_z)
        have hker_nn : 0 ≤ x ^ (α - 1) * (1 - x) ^ (β - 1) :=
          mul_nonneg (Real.rpow_nonneg hx.1.le _)
            (Real.rpow_nonneg (sub_nonneg.mpr (hx.2.trans hz1).le) _)
        have hpow_le : frogRightTailBase x ^ n ≤ q ^ n :=
          pow_le_pow_left₀ (frogRightTailBase_nonneg hx.1.le (hx.2.trans hz1).le) hle1 n
        rw [mul_comm (q ^ n)]
        exact mul_le_mul_of_nonneg_left hpow_le hker_nn
      have hsub_le :
          ∫ x in Set.Ioo (0 : ℝ) z, (x ^ (α - 1) * (1 - x) ^ (β - 1)) ≤
            ProbabilityTheory.beta α β := by
        rw [beta_eq_integral_Ioo hα hβ0]
        refine setIntegral_mono_set hkerInt ?_
          (Eventually.of_forall (Set.Ioo_subset_Ioo_right hz1.le))
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
      rw [← hq_pow]
      calc
        _ ≤ ∫ x in Set.Ioo (0 : ℝ) z, q ^ n * (x ^ (α - 1) * (1 - x) ^ (β - 1)) := hmono
        _ = q ^ n * ∫ x in Set.Ioo (0 : ℝ) z, (x ^ (α - 1) * (1 - x) ^ (β - 1)) :=
          integral_const_mul _ _
        _ ≤ q ^ n * ProbabilityTheory.beta α β :=
          mul_le_mul_of_nonneg_left hsub_le (pow_nonneg (by
            have hqnn : 0 ≤ 1 / (1 + Real.sqrt (1 - z)) := by positivity
            exact hqnn.trans_eq hfrac_z) n)
    have hpiece2 :
        ∫ x in Set.Ico z 1,
            (x ^ (α - 1) * (1 - x) ^ (β - 1)) * frogRightTailBase x ^ n ≤
          (Cα / β) * (n : ℝ) ^ (-γ * β) := by
      have hIntTail : IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (β - 1)) (Set.Ico z 1) := by
        have h := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 1) (b := β)).mpr
          ⟨zero_lt_one, hβ0⟩
        have h' := h.mono_set (fun x (hx : x ∈ Set.Ico z 1) ↦ ⟨lt_of_lt_of_le hz0 hx.1, hx.2⟩)
        exact h'.congr_fun (fun x _ ↦ by simp) measurableSet_Ico
      have hmono :
          ∫ x in Set.Ico z 1,
              (x ^ (α - 1) * (1 - x) ^ (β - 1)) * frogRightTailBase x ^ n ≤
            ∫ x in Set.Ico z 1, Cα * (1 - x) ^ (β - 1) := by
        refine setIntegral_mono_on
          (hIntAll.mono_set fun x hx ↦ ⟨lt_of_lt_of_le hz0 hx.1, hx.2⟩)
          (hIntTail.const_mul Cα) measurableSet_Ico fun x hx ↦ ?_
        have hx0 : 0 < x := lt_of_lt_of_le hz0 hx.1
        have hx_half : (1 / 2 : ℝ) ≤ x := hz_half.trans hx.1
        have hxα : x ^ (α - 1) ≤ Cα := by
          rcases le_or_gt 1 α with h1α | hα1
          · exact (Real.rpow_le_one hx0.le hx.2.le (by linarith)).trans (le_max_left _ _)
          · exact (Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) hx_half
              (by linarith)).trans (le_max_right _ _)
        have h1x_nn : 0 ≤ (1 - x) ^ (β - 1) := Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _
        have htail_le1 : frogRightTailBase x ^ n ≤ 1 :=
          pow_le_one₀ (frogRightTailBase_nonneg hx0.le hx.2.le)
            (frogRightTailBase_le_one hx0.le hx.2.le)
        have hker_nn : 0 ≤ x ^ (α - 1) * (1 - x) ^ (β - 1) :=
          mul_nonneg (Real.rpow_nonneg hx0.le _) h1x_nn
        calc
          (x ^ (α - 1) * (1 - x) ^ (β - 1)) * frogRightTailBase x ^ n
              ≤ x ^ (α - 1) * (1 - x) ^ (β - 1) := mul_le_of_le_one_right hker_nn htail_le1
          _ ≤ Cα * (1 - x) ^ (β - 1) := mul_le_mul_of_nonneg_right hxα h1x_nn
      calc
        _ ≤ ∫ x in Set.Ico z 1, Cα * (1 - x) ^ (β - 1) := hmono
        _ = Cα * ∫ x in Set.Ico z 1, (1 - x) ^ (β - 1) := integral_const_mul _ _
        _ = Cα * ((1 - z) ^ β / β) := by rw [integral_Ico_one_sub_rpow hβ0 hz1.le]
        _ = (Cα / β) * (n : ℝ) ^ (-γ * β) := by
          rw [show (1 : ℝ) - z = (n : ℝ) ^ (-γ) by dsimp [z]; ring, ← Real.rpow_mul hn0.le]
          ring
    have hcomb :
        (n : ℝ) * ((1 / ProbabilityTheory.beta α β) *
          ((∫ x in Set.Ioo (0 : ℝ) z,
              (x ^ (α - 1) * (1 - x) ^ (β - 1)) * frogRightTailBase x ^ n) +
            ∫ x in Set.Ico z 1,
              (x ^ (α - 1) * (1 - x) ^ (β - 1)) * frogRightTailBase x ^ n)) ≤
          upper n := by
      have hle_sum := add_le_add hpiece1 hpiece2
      have hmul_B := mul_le_mul_of_nonneg_left hle_sum (one_div_nonneg.mpr hBpos.le)
      have hmul_n := mul_le_mul_of_nonneg_left hmul_B hn0.le
      refine hmul_n.trans_eq ?_
      dsimp [upper]
      have hrpow_eq : (n : ℝ) * (n : ℝ) ^ (-γ * β) = (n : ℝ) ^ (1 - γ * β) := by
        rw [← Real.rpow_one_add' hn0.le (by linarith)]
        congr 1
        ring
      have hadd_div : (1 / ProbabilityTheory.beta α β) *
          (((1 - (n : ℝ) ^ (-γ / 2)) ^ n / (1 - (n : ℝ) ^ (-γ)) ^ n) *
              ProbabilityTheory.beta α β +
            (Cα / β) * (n : ℝ) ^ (-γ * β)) =
          (1 - (n : ℝ) ^ (-γ / 2)) ^ n / (1 - (n : ℝ) ^ (-γ)) ^ n +
            (Cα / (ProbabilityTheory.beta α β * β)) * (n : ℝ) ^ (-γ * β) := by
        field_simp [hBpos.ne', hβ0.ne']
      rw [hadd_div, mul_add, mul_left_comm (n : ℝ) (Cα / (ProbabilityTheory.beta α β * β)),
        hrpow_eq]
    rw [hsplit]
    exact hcomb

/-- Lower bound on the Beta integral over an interval `[1 - c₁ / n², 1 - c₂ / n²]` near `1`. -/
private lemma lower_bound_interval_integral {α β c₁ c₂ : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hc2 : 0 ≤ c₂) (hc : c₂ < c₁) :
    ∀ᶠ n : ℕ in atTop,
      ((c₁ ^ β - c₂ ^ β) / (ProbabilityTheory.beta α β * β)) * (n : ℝ) ^ (1 - 2 * β) *
          (1 - Real.sqrt (2 * c₁) / n) ^ n ≤
        (n : ℝ) * ((1 / ProbabilityTheory.beta α β) *
          ∫ x in Set.Ioo (1 - c₁ / (n : ℝ) ^ 2) (1 - c₂ / (n : ℝ) ^ 2),
            (x ^ (α - 1) * (1 - x) ^ (β - 1)) * frogRightTailBase x ^ n) := by
  have hc1 : 0 < c₁ := hc2.trans_lt hc
  have hBpos : 0 < ProbabilityTheory.beta α β := beta_pos hα hβ0
  have hev_n : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ n ∧ α - 1 ≤ n ∧ c₁ / (n : ℝ) ^ 2 ≤ 1 / 2 := by
    have h1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ n :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop 1
    have h2 : ∀ᶠ n : ℕ in atTop, α - 1 ≤ n :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (α - 1)
    have h3 : ∀ᶠ n : ℕ in atTop, c₁ / (n : ℝ) ^ 2 ≤ 1 / 2 := by
      have hlim : Tendsto (fun n : ℕ ↦ c₁ / (n : ℝ) ^ 2) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
      exact hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    exact h1.and (h2.and h3)
  filter_upwards [hev_n] with n ⟨hn1, hnα, hcn⟩
  have hn0 : (0 : ℝ) < n := by linarith
  let z₁ : ℝ := 1 - c₁ / (n : ℝ) ^ 2
  let z₂ : ℝ := 1 - c₂ / (n : ℝ) ^ 2
  have hz₁_half : 1 / 2 ≤ z₁ := by dsimp [z₁]; linarith
  have hz₁_pos : 0 < z₁ := by linarith
  have hz₁₂ : z₁ < z₂ := by
    dsimp [z₁, z₂]
    have hpow0 : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn0
    linarith [div_lt_div_of_pos_right hc hpow0]
  have hz₂_le : z₂ ≤ 1 := by
    dsimp [z₂]
    have : 0 ≤ c₂ / (n : ℝ) ^ 2 := div_nonneg hc2 (sq_nonneg _)
    linarith
  have hsub : Set.Ioo z₁ z₂ ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx ↦
    ⟨hz₁_pos.trans hx.1, hx.2.trans_le hz₂_le⟩
  have hIntAll := integrableOn_betaKernel_mul_frogRightTailBase_pow hα hβ0 n
  have hIntSub : IntegrableOn
      (fun x : ℝ ↦ (x ^ (α - 1) * (1 - x) ^ (β - 1)) * frogRightTailBase x ^ n)
      (Set.Ioo z₁ z₂) :=
    hIntAll.mono_set hsub
  have hIntRHS : IntegrableOn
      (fun x : ℝ ↦ (1 - Real.sqrt (2 * c₁) / n) ^ n * (1 - x) ^ (β - 1))
      (Set.Ioo z₁ z₂) := by
    have h := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 1) (b := β)).mpr
      ⟨zero_lt_one, hβ0⟩
    refine ((h.mono_set hsub).congr_fun (fun x _ ↦ by simp) measurableSet_Ioo).const_mul _
  have hsqrt_eq : Real.sqrt (2 * (1 - z₁)) = Real.sqrt (2 * c₁) / n := by
    rw [show (1 : ℝ) - z₁ = c₁ / (n : ℝ) ^ 2 by dsimp [z₁]; ring,
      show 2 * (c₁ / (n : ℝ) ^ 2) = (2 * c₁) / (n : ℝ) ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq hn0.le]
  have hbase_nn : 0 ≤ 1 - Real.sqrt (2 * c₁) / n := by
    rw [← hsqrt_eq, sub_nonneg, Real.sqrt_le_one]
    linarith
  have hmono :
      ∫ x in Set.Ioo z₁ z₂, (1 - Real.sqrt (2 * c₁) / n) ^ n * (1 - x) ^ (β - 1) ≤
        ∫ x in Set.Ioo z₁ z₂,
          (x ^ (α - 1) * (1 - x) ^ (β - 1)) * frogRightTailBase x ^ n := by
    refine setIntegral_mono_on hIntRHS hIntSub measurableSet_Ioo fun x hx ↦ ?_
    have hx0 : 0 < x := hz₁_pos.trans hx.1
    have hx1 : x ≤ 1 := hx.2.le.trans hz₂_le
    have h1x_nn : 0 ≤ (1 - x) ^ (β - 1) := Real.rpow_nonneg (sub_nonneg.mpr hx1) _
    have hsq_le : 1 - x ^ 2 ≤ 2 * (1 - z₁) := by
      have h1 : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
      have h2 : 1 - x ≤ 1 - z₁ := by linarith [hx.1]
      have h3 : 1 + x ≤ 2 := by linarith
      rw [h1]
      nlinarith [sub_nonneg.mpr hx1]
    have hnum_le : 1 - Real.sqrt (2 * c₁) / n ≤ 1 - Real.sqrt (1 - x ^ 2) := by
      rw [← hsqrt_eq]
      exact sub_le_sub_left (Real.sqrt_le_sqrt hsq_le) 1
    have hpow_le : (1 - Real.sqrt (2 * c₁) / n) ^ n ≤ (1 - Real.sqrt (1 - x ^ 2)) ^ n :=
      pow_le_pow_left₀ hbase_nn hnum_le n
    have hx_pow_ge : 1 ≤ x ^ (α - 1 - n) :=
      calc
        (1 : ℝ) = (1 : ℝ) ^ (α - 1 - n) := (Real.one_rpow _).symm
        _ ≤ x ^ (α - 1 - n) := Real.rpow_le_rpow_of_nonpos hx0 hx1 (by linarith)
    have htail_rewrite : x ^ (α - 1) * frogRightTailBase x ^ n =
        (1 - Real.sqrt (1 - x ^ 2)) ^ n * x ^ (α - 1 - n) := by
      rw [frogRightTailBase_def, div_pow, ← Real.rpow_natCast x n,
        Real.rpow_sub hx0 (α - 1) n]
      ring
    have hcomb_pt : (1 - Real.sqrt (2 * c₁) / n) ^ n ≤ x ^ (α - 1) * frogRightTailBase x ^ n := by
      rw [htail_rewrite]
      calc
        (1 - Real.sqrt (2 * c₁) / n) ^ n ≤ (1 - Real.sqrt (1 - x ^ 2)) ^ n := hpow_le
        _ = (1 - Real.sqrt (1 - x ^ 2)) ^ n * 1 := (mul_one _).symm
        _ ≤ (1 - Real.sqrt (1 - x ^ 2)) ^ n * x ^ (α - 1 - n) :=
          mul_le_mul_of_nonneg_left hx_pow_ge (pow_nonneg (hbase_nn.trans hnum_le) n)
    calc
      (1 - Real.sqrt (2 * c₁) / n) ^ n * (1 - x) ^ (β - 1)
          ≤ (x ^ (α - 1) * frogRightTailBase x ^ n) * (1 - x) ^ (β - 1) :=
        mul_le_mul_of_nonneg_right hcomb_pt h1x_nn
      _ = (x ^ (α - 1) * (1 - x) ^ (β - 1)) * frogRightTailBase x ^ n := by ring
  have hint_sub :
      ∫ x in Set.Ioo z₁ z₂, (1 - x) ^ (β - 1) =
        ((c₁ ^ β - c₂ ^ β) / β) * (n : ℝ) ^ (-2 * β) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz₁₂.le]
    have hcomp : ∫ x in z₁..z₂, (1 - x) ^ (β - 1) =
        ∫ u in (1 - z₂)..(1 - z₁), u ^ (β - 1) := by
      have h := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (β - 1)) (1 : ℝ)
        (a := z₁) (b := z₂)
      simpa using h
    rw [hcomp, integral_rpow (Or.inl (by linarith : -1 < β - 1)),
      show (β - 1 : ℝ) + 1 = β by ring,
      show (1 : ℝ) - z₁ = c₁ / (n : ℝ) ^ 2 by dsimp [z₁]; ring,
      show (1 : ℝ) - z₂ = c₂ / (n : ℝ) ^ 2 by dsimp [z₂]; ring,
      Real.div_rpow hc1.le (sq_nonneg _), Real.div_rpow hc2 (sq_nonneg _),
      ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn0.le]
    have hinv_pow : ((n : ℝ) ^ ((2 : ℝ) * β))⁻¹ = (n : ℝ) ^ (-2 * β) := by
      rw [← Real.rpow_neg hn0.le]
      congr 1
      ring
    rw [sub_div, div_eq_mul_inv (c₁ ^ β), div_eq_mul_inv (c₂ ^ β), div_eq_mul_inv _ β,
      Nat.cast_ofNat, hinv_pow]
    ring
  have hmul_B := mul_le_mul_of_nonneg_left hmono (one_div_nonneg.mpr hBpos.le)
  have hmul_n := mul_le_mul_of_nonneg_left hmul_B hn0.le
  refine le_trans (le_of_eq ?_) hmul_n
  rw [integral_const_mul, hint_sub]
  have hrpow_n : (n : ℝ) * (n : ℝ) ^ (-2 * β) = (n : ℝ) ^ (1 - 2 * β) := by
    calc
      (n : ℝ) * (n : ℝ) ^ (-2 * β) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-2 * β) := by
        rw [Real.rpow_one]
      _ = (n : ℝ) ^ (1 + -2 * β) := (Real.rpow_add hn0 1 (-2 * β)).symm
      _ = (n : ℝ) ^ (1 - 2 * β) := by congr 1; ring
  rw [← hrpow_n]
  ring

/-- Divergence to `+∞` for `0 < β < 1 / 2`: `n * ∫ x, frogRightTailBase x ^ n ∂betaMeasure α β → ∞`
as `n → ∞`. -/
theorem tendsto_natCast_mul_integral_frogRightTailBase_pow_betaMeasure_atTop {α β : ℝ}
    (hα : 0 < α) (hβ0 : 0 < β) (hβ : β < 1 / 2) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ∫ x, frogRightTailBase x ^ n ∂betaMeasure α β)
      atTop atTop := by
  have hBpos : 0 < ProbabilityTheory.beta α β := beta_pos hα hβ0
  have hlow := lower_bound_interval_integral hα hβ0 (c₁ := 1) (c₂ := 0) le_rfl zero_lt_one
  have hexp_lim : Tendsto (fun n : ℕ ↦ (1 - Real.sqrt (2 * 1) / n) ^ n) atTop
      (nhds (Real.exp (-Real.sqrt 2))) := by
    simpa [sub_eq_add_neg, neg_div] using Real.tendsto_one_add_div_pow_exp (-Real.sqrt 2)
  have hpow_lim : Tendsto (fun n : ℕ ↦ ((1 ^ β - (0 : ℝ) ^ β) /
      (ProbabilityTheory.beta α β * β)) * (n : ℝ) ^ (1 - 2 * β)) atTop atTop := by
    have hconst : 0 < (1 ^ β - (0 : ℝ) ^ β) / (ProbabilityTheory.beta α β * β) := by
      rw [Real.one_rpow, Real.zero_rpow hβ0.ne', sub_zero]
      exact div_pos one_pos (mul_pos hBpos hβ0)
    exact ((tendsto_rpow_atTop (by linarith : 0 < 1 - 2 * β)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hconst
  have hlhs_lim : Tendsto (fun n : ℕ ↦
      ((1 ^ β - (0 : ℝ) ^ β) / (ProbabilityTheory.beta α β * β)) * (n : ℝ) ^ (1 - 2 * β) *
        (1 - Real.sqrt (2 * 1) / n) ^ n) atTop atTop :=
    hpow_lim.atTop_mul_pos (Real.exp_pos _) hexp_lim
  refine tendsto_atTop_mono' atTop ?_ hlhs_lim
  have hev_n : ∀ᶠ n : ℕ in atTop, (2 : ℕ) ≤ n := eventually_ge_atTop 2
  filter_upwards [hlow, hev_n] with n hln hn2
  have hn0 : (0 : ℝ) < n := by positivity
  have hz₁_pos : 0 < 1 - (1 : ℝ) / (n : ℝ) ^ 2 := by
    have : (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / 4 := by
      have hsq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        nlinarith
      exact one_div_le_one_div_of_le (by norm_num) hsq
    linarith
  have hsub : Set.Ioo (1 - (1 : ℝ) / (n : ℝ) ^ 2) (1 - (0 : ℝ) / (n : ℝ) ^ 2) ⊆
      Set.Ioo (0 : ℝ) 1 := by
    intro x hx
    simp only [zero_div, sub_zero, Set.mem_Ioo] at hx ⊢
    exact ⟨hz₁_pos.trans hx.1, hx.2⟩
  have hIntAll := integrableOn_betaKernel_mul_frogRightTailBase_pow hα hβ0 n
  have hmono :
      ∫ x in Set.Ioo (1 - (1 : ℝ) / (n : ℝ) ^ 2) (1 - (0 : ℝ) / (n : ℝ) ^ 2),
          (x ^ (α - 1) * (1 - x) ^ (β - 1)) * frogRightTailBase x ^ n ≤
        ∫ x in Set.Ioo (0 : ℝ) 1,
          (x ^ (α - 1) * (1 - x) ^ (β - 1)) * frogRightTailBase x ^ n := by
    refine setIntegral_mono_set hIntAll ?_ (Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _)
      (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _))
      (pow_nonneg (frogRightTailBase_nonneg hx.1.le hx.2.le) n)
  have hrew : ∫ x, frogRightTailBase x ^ n ∂betaMeasure α β =
      (1 / ProbabilityTheory.beta α β) *
        ∫ x in Set.Ioo (0 : ℝ) 1, (x ^ (α - 1) * (1 - x) ^ (β - 1)) * frogRightTailBase x ^ n :=
    TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hα hβ0 _
  rw [hrew]
  refine hln.trans ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hmono (one_div_nonneg.mpr hBpos.le)) hn0.le

/-- For `0 < β < 1 / 2`, the `ℝ≥0∞`-valued `liminf` of
`n * ∫ x, frogRightTailBase x ^ n ∂betaMeasure α β` equals `⊤`. -/
theorem liminf_ennreal_natCast_mul_integral_frogRightTailBase_pow_betaMeasure_eq_top {α β : ℝ}
    (hα : 0 < α) (hβ0 : 0 < β) (hβ : β < 1 / 2) :
    liminf (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) * ∫ x, frogRightTailBase x ^ n ∂betaMeasure α β))
      atTop = ⊤ := by
  have htend := tendsto_natCast_mul_integral_frogRightTailBase_pow_betaMeasure_atTop hα hβ0 hβ
  by_contra hne
  let L := liminf
    (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) * ∫ x, frogRightTailBase x ^ n ∂betaMeasure α β)) atTop
  let C : ℝ := L.toReal + 1
  have hLC : L < ENNReal.ofReal C := by
    have hL_eq : L = ENNReal.ofReal L.toReal := (ENNReal.ofReal_toReal hne).symm
    rw [hL_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < C)).mpr (by dsimp [C]; linarith)
  have hev : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal C ≤ ENNReal.ofReal ((n : ℝ) * ∫ x, frogRightTailBase x ^ n ∂betaMeasure α β) :=
    (htend.eventually_ge_atTop C).mono fun _ hn ↦ ENNReal.ofReal_le_ofReal hn
  have hle : ENNReal.ofReal C ≤ L := le_liminf_of_le (by isBoundedDefault) hev
  exact hLC.not_ge hle

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma exists_riemann_sum_gt {γ : ℝ} (hγ : γ < 1) :
    ∃ M k : ℕ, 1 ≤ M ∧ 2 ≤ k ∧
      γ / Real.sqrt 2 <
        (1 / (M : ℝ)) * ∑ j ∈ Finset.Ico 1 k, Real.exp (-(j : ℝ) * Real.sqrt 2 / M) := by
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hslope : Tendsto (fun x : ℝ ↦ (Real.exp x - Real.exp 0) / (x - 0)) (nhdsWithin 0 {0}ᶜ)
      (nhds (Real.exp 0)) :=
    (Real.hasDerivAt_exp 0).tendsto_slope_zero.congr fun x ↦ by
      simp [div_eq_inv_mul]
  have hinv_slope : Tendsto (fun x : ℝ ↦ x / (Real.exp x - 1)) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have h := hslope.inv₀ (by norm_num : Real.exp 0 ≠ 0)
    rw [Real.exp_zero, inv_one] at h
    refine h.congr fun x ↦ ?_
    simp
  have hx_tendsto : Tendsto (fun M : ℕ ↦ Real.sqrt 2 / (M : ℝ)) atTop (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := Real.sqrt 2)).div_atTop tendsto_natCast_atTop_atTop
    · filter_upwards [eventually_gt_atTop 0] with M hM
      exact div_ne_zero hsqrt2.ne' (Nat.cast_ne_zero.mpr hM.ne')
  have hM_lim : Tendsto
      (fun M : ℕ ↦ (1 / Real.sqrt 2) * ((Real.sqrt 2 / M) / (Real.exp (Real.sqrt 2 / M) - 1)))
      atTop (nhds (1 / Real.sqrt 2)) := by
    simpa using (hinv_slope.comp hx_tendsto).const_mul (1 / Real.sqrt 2)
  have hlt_lim : γ / Real.sqrt 2 < 1 / Real.sqrt 2 := div_lt_div_of_pos_right hγ hsqrt2
  obtain ⟨M, hM1, hM_gt⟩ :=
    ((eventually_ge_atTop 1).and (hM_lim.eventually (lt_mem_nhds hlt_lim))).exists
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  let q : ℝ := Real.exp (-Real.sqrt 2 / M)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_iff_pos.mpr hsqrt2) hM0)
  have hM_geom :
      (1 / (M : ℝ)) * (q / (1 - q)) =
        (1 / Real.sqrt 2) * ((Real.sqrt 2 / M) / (Real.exp (Real.sqrt 2 / M) - 1)) := by
    have hexp_ne : Real.exp (Real.sqrt 2 / M) - 1 ≠ 0 := by
      have : 1 < Real.exp (Real.sqrt 2 / M) := Real.one_lt_exp_iff.mpr (div_pos hsqrt2 hM0)
      linarith
    have hq_inv : q = (Real.exp (Real.sqrt 2 / M))⁻¹ := by
      dsimp [q]
      rw [← Real.exp_neg, neg_div]
    rw [hq_inv]
    field_simp [hM0.ne', hsqrt2.ne', hexp_ne, (Real.exp_pos (Real.sqrt 2 / M)).ne']
  rw [← hM_geom] at hM_gt
  have hk_lim : Tendsto (fun k : ℕ ↦ (1 / (M : ℝ)) * (q * (1 - q ^ (k - 1)) / (1 - q)))
      atTop (nhds ((1 / (M : ℝ)) * (q / (1 - q)))) := by
    have hqpow : Tendsto (fun k : ℕ ↦ q ^ (k - 1)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp (tendsto_sub_atTop_nat 1)
    simpa using
      ((((tendsto_const_nhds (x := (1 : ℝ))).sub hqpow).const_mul q).div_const (1 - q)).const_mul
        (1 / (M : ℝ))
  obtain ⟨k, hk2, hk_gt⟩ :=
    ((eventually_ge_atTop 2).and (hk_lim.eventually (lt_mem_nhds hM_gt))).exists
  refine ⟨M, k, hM1, hk2, ?_⟩
  refine hk_gt.trans_eq ?_
  congr 1
  have hsum_eq : ∑ j ∈ Finset.Ico 1 k, Real.exp (-(j : ℝ) * Real.sqrt 2 / M) =
      q * (1 - q ^ (k - 1)) / (1 - q) := by
    have hIco : Finset.Ico 1 k = (Finset.range (k - 1)).map ⟨(· + 1), Nat.succ_injective⟩ := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro ⟨hj1, hjk⟩
        exact ⟨j - 1, by omega, by omega⟩
      · rintro ⟨i, hik, rfl⟩
        omega
    rw [hIco, Finset.sum_map]
    have hterm : ∀ i : ℕ, Real.exp (-((i + 1 : ℕ) : ℝ) * Real.sqrt 2 / M) = q * q ^ i := by
      intro i
      dsimp [q]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [Function.Embedding.coeFn_mk, hterm, ← Finset.mul_sum, geom_sum_eq hq1.ne]
    have hq_sub1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq1.ne
    have h1_subq : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
    field_simp
    ring
  exact hsum_eq.symm

/-- Critical `β = 1 / 2` lower `liminf` bound: when `frogBetaCritAlpha m < α` and `m ≠ 0`,
`m⁻¹ < liminf (fun n ↦ ENNReal.ofReal (n * ∫ x, frogRightTailBase x ^ n ∂betaMeasure α (1/2)))`.
-/
theorem inv_lt_liminf_ennreal_natCast_mul_integral_frogRightTailBase_pow_betaMeasure_half
    {m : ℝ≥0∞} (hm : m ≠ 0) {α : ℝ} (hα : frogBetaCritAlpha m < α) :
    m⁻¹ < liminf
      (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) * ∫ x, frogRightTailBase x ^ n ∂betaMeasure α (1 / 2)))
      atTop := by
  have hα0 : 0 < α := (frogBetaCritAlpha_nonneg m).trans_lt hα
  have hβ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hBpos : 0 < ProbabilityTheory.beta α (1 / 2) := beta_pos hα0 hβ0
  have hcrit := (frogBetaCritAlpha_lt_iff hm hα0).mp hα
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  obtain ⟨r, hr0, hmr, hr_beta⟩ :
      ∃ r : ℝ, 0 < r ∧ m⁻¹ ≤ ENNReal.ofReal r⁻¹ ∧
        ProbabilityTheory.beta α (1 / 2) < r * Real.sqrt 2 := by
    by_cases hmtop : m = ⊤
    · subst hmtop
      refine ⟨(ProbabilityTheory.beta α (1 / 2) + 1) / Real.sqrt 2, by positivity, ?_, ?_⟩
      · simp
      · rw [div_mul_cancel₀ _ hsqrt2.ne']
        linarith
    · have hr0 : 0 < m.toReal := ENNReal.toReal_pos hm hmtop
      have hm_eq : m = ENNReal.ofReal m.toReal := (ENNReal.ofReal_toReal hmtop).symm
      refine ⟨m.toReal, hr0, ?_, ?_⟩
      · refine le_of_eq ?_
        calc
          m⁻¹ = (ENNReal.ofReal m.toReal)⁻¹ := by rw [← hm_eq]
          _ = ENNReal.ofReal m.toReal⁻¹ := (ENNReal.ofReal_inv_of_pos hr0).symm
      · rw [hm_eq, ← ENNReal.ofReal_mul hr0.le] at hcrit
        exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hr0 hsqrt2)).mp hcrit
  let γ : ℝ := (ProbabilityTheory.beta α (1 / 2) / (r * Real.sqrt 2) + 1) / 2
  have hγ_lt : γ < 1 := by
    dsimp [γ]
    have hratio : ProbabilityTheory.beta α (1 / 2) / (r * Real.sqrt 2) < 1 :=
      (div_lt_one (mul_pos hr0 hsqrt2)).mpr hr_beta
    linarith
  have hB_lt_γ : ProbabilityTheory.beta α (1 / 2) < γ * r * Real.sqrt 2 := by
    have hratio : ProbabilityTheory.beta α (1 / 2) / (r * Real.sqrt 2) < γ := by
      dsimp [γ]
      have : ProbabilityTheory.beta α (1 / 2) / (r * Real.sqrt 2) < 1 :=
        (div_lt_one (mul_pos hr0 hsqrt2)).mpr hr_beta
      linarith
    have h1 := (div_lt_iff₀ (mul_pos hr0 hsqrt2)).mp hratio
    linarith [h1]
  obtain ⟨M, k, hM1, hk2, hsum_gt⟩ := exists_riemann_sum_gt hγ_lt
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  let c : ℕ → ℝ := fun i ↦ (((k - i : ℕ) : ℝ) / M) ^ 2
  let L_lim : ℝ := (2 / ProbabilityTheory.beta α (1 / 2)) *
    ((1 / (M : ℝ)) * ∑ j ∈ Finset.Ico 1 k, Real.exp (-(j : ℝ) * Real.sqrt 2 / M))
  have hr_inv_lt_L : r⁻¹ < L_lim := by
    have h1 : (2 / ProbabilityTheory.beta α (1 / 2)) * (γ / Real.sqrt 2) < L_lim :=
      mul_lt_mul_of_pos_left hsum_gt (div_pos two_pos hBpos)
    have h2 : r⁻¹ < (2 / ProbabilityTheory.beta α (1 / 2)) * (γ / Real.sqrt 2) := by
      rw [div_mul_div_comm, lt_div_iff₀ (mul_pos hBpos hsqrt2)]
      calc
        r⁻¹ * (ProbabilityTheory.beta α (1 / 2) * Real.sqrt 2)
            < r⁻¹ * (γ * r * Real.sqrt 2 * Real.sqrt 2) := by
          gcongr
        _ = 2 * γ := by
          rw [mul_assoc (γ * r) (Real.sqrt 2) (Real.sqrt 2), Real.mul_self_sqrt two_pos.le]
          field_simp [hr0.ne']
    exact h2.trans h1
  let C : ℝ := (r⁻¹ + L_lim) / 2
  have hC_gt_r : r⁻¹ < C := by dsimp [C]; linarith
  have hC_lt_L : C < L_lim := by dsimp [C]; linarith
  have hC_pos : 0 < C := (inv_pos.mpr hr0).trans hC_gt_r
  have hm_lt_C : m⁻¹ < ENNReal.ofReal C :=
    hmr.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hC_pos).mpr hC_gt_r)
  let L : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.Ico 1 k,
    ((c i ^ (1 / 2 : ℝ) - c (i + 1) ^ (1 / 2 : ℝ)) / (ProbabilityTheory.beta α (1 / 2) * (1 / 2))) *
      (n : ℝ) ^ (1 - 2 * (1 / 2 : ℝ)) * (1 - Real.sqrt (2 * c i) / n) ^ n
  have hL_term : ∀ i ∈ Finset.Ico 1 k,
      Tendsto (fun n : ℕ ↦
        ((c i ^ (1 / 2 : ℝ) - c (i + 1) ^ (1 / 2 : ℝ)) /
            (ProbabilityTheory.beta α (1 / 2) * (1 / 2))) *
          (n : ℝ) ^ (1 - 2 * (1 / 2 : ℝ)) * (1 - Real.sqrt (2 * c i) / n) ^ n)
        atTop
        (nhds ((2 / (M * ProbabilityTheory.beta α (1 / 2))) *
          Real.exp (-(((k - i : ℕ) : ℝ) * Real.sqrt 2 / M)))) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hci_sqrt : c i ^ (1 / 2 : ℝ) = ((k - i : ℕ) : ℝ) / M := by
      dsimp [c]
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    have hci1_sqrt : c (i + 1) ^ (1 / 2 : ℝ) = ((k - (i + 1) : ℕ) : ℝ) / M := by
      dsimp [c]
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    have hdiff : c i ^ (1 / 2 : ℝ) - c (i + 1) ^ (1 / 2 : ℝ) = 1 / (M : ℝ) := by
      rw [hci_sqrt, hci1_sqrt]
      have hcast : ((k - i : ℕ) : ℝ) - ((k - (i + 1) : ℕ) : ℝ) = 1 := by
        have hsub : k - i = k - (i + 1) + 1 := by omega
        rw [hsub]
        push_cast
        ring
      rw [← sub_div, hcast]
    have hexp_eq : Real.sqrt (2 * c i) = ((k - i : ℕ) : ℝ) * Real.sqrt 2 / M := by
      dsimp [c]
      rw [mul_comm 2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      ring
    have hexp_lim : Tendsto (fun n : ℕ ↦ (1 - Real.sqrt (2 * c i) / n) ^ n) atTop
        (nhds (Real.exp (-(((k - i : ℕ) : ℝ) * Real.sqrt 2 / M)))) := by
      rw [hexp_eq]
      simpa [sub_eq_add_neg, neg_div] using
        Real.tendsto_one_add_div_pow_exp (-(((k - i : ℕ) : ℝ) * Real.sqrt 2 / M))
    have hconst_lim := hexp_lim.const_mul (2 / (M * ProbabilityTheory.beta α (1 / 2)))
    refine hconst_lim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [hdiff, show (1 - 2 * (1 / 2 : ℝ)) = 0 by norm_num, Real.rpow_zero, mul_one]
    field_simp [hM0.ne', hBpos.ne']
  have hL_lim : Tendsto L atTop (nhds L_lim) := by
    have hsum := tendsto_sum_finset (Finset.Ico 1 k) hL_term
    have hrew_lim :
        ∑ i ∈ Finset.Ico 1 k, (2 / (M * ProbabilityTheory.beta α (1 / 2))) *
            Real.exp (-(((k - i : ℕ) : ℝ) * Real.sqrt 2 / M)) = L_lim := by
      rw [← Finset.mul_sum]
      have hbij : ∑ i ∈ Finset.Ico 1 k, Real.exp (-(((k - i : ℕ) : ℝ) * Real.sqrt 2 / M)) =
          ∑ j ∈ Finset.Ico 1 k, Real.exp (-(j : ℝ) * Real.sqrt 2 / M) := by
        refine Finset.sum_nbij' (fun i ↦ k - i) (fun j ↦ k - j) ?_ ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
        · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
        · intro i hi; simp only [Finset.mem_Ico] at hi; omega
        · intro j hj; simp only [Finset.mem_Ico] at hj; omega
        · intro i _; simp [neg_div]
      rw [hbij]
      dsimp [L_lim]
      ring
    rwa [hrew_lim] at hsum
  have hev_L : ∀ᶠ n : ℕ in atTop, C ≤ L n := hL_lim.eventually (Ici_mem_nhds hC_lt_L)
  have hev_pieces : ∀ᶠ n : ℕ in atTop,
      ∀ i ∈ Finset.Ico 1 k,
        ((c i ^ (1 / 2 : ℝ) - c (i + 1) ^ (1 / 2 : ℝ)) /
            (ProbabilityTheory.beta α (1 / 2) * (1 / 2))) *
          (n : ℝ) ^ (1 - 2 * (1 / 2 : ℝ)) * (1 - Real.sqrt (2 * c i) / n) ^ n ≤
          (n : ℝ) * ((1 / ProbabilityTheory.beta α (1 / 2)) *
            ∫ x in Set.Ioo (1 - c i / (n : ℝ) ^ 2) (1 - c (i + 1) / (n : ℝ) ^ 2),
              (x ^ (α - 1) * (1 - x) ^ (1 / 2 - 1 : ℝ)) * frogRightTailBase x ^ n) := by
    rw [eventually_all_finset]
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hci1_nn : 0 ≤ c (i + 1) := sq_nonneg _
    have hci_lt : c (i + 1) < c i := by
      dsimp [c]
      refine pow_lt_pow_left₀ (div_lt_div_of_pos_right ?_ hM0) (by positivity) two_ne_zero
      exact_mod_cast (by omega : k - (i + 1) < k - i)
    exact lower_bound_interval_integral hα0 hβ0 hci1_nn hci_lt
  have hev_n_large : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < 1 - c 1 / (n : ℝ) ^ 2 := by
    have hlim : Tendsto (fun n : ℕ ↦ c 1 / (n : ℝ) ^ 2) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
    exact (hlim.eventually (Iio_mem_nhds one_pos)).mono fun _ hn ↦ sub_pos.mpr hn
  have hev_ge : ∀ᶠ n : ℕ in atTop,
      C ≤ (n : ℝ) * ∫ x, frogRightTailBase x ^ n ∂betaMeasure α (1 / 2) := by
    filter_upwards [hev_L, hev_pieces, hev_n_large, eventually_gt_atTop 0] with
      n hCL hpieces hc1pos hn0_nat
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn0_nat
    have hIntAll := integrableOn_betaKernel_mul_frogRightTailBase_pow hα0 hβ0 n
    let S : ℕ → Set ℝ := fun i ↦
      Set.Ioo (1 - c i / (n : ℝ) ^ 2) (1 - c (i + 1) / (n : ℝ) ^ 2)
    have hS_sub : ∀ i ∈ Finset.Ico 1 k, S i ⊆ Set.Ioo (0 : ℝ) 1 := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      have hci_le_c1 : c i ≤ c 1 := by
        dsimp [c]
        refine pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ?_ hM0.le) 2
        exact_mod_cast (by omega : k - i ≤ k - 1)
      have hci1_nn : 0 ≤ c (i + 1) := sq_nonneg _
      intro x hx
      refine ⟨?_, ?_⟩
      · have : 1 - c 1 / (n : ℝ) ^ 2 ≤ 1 - c i / (n : ℝ) ^ 2 := by
          gcongr
        linarith [hc1pos, hx.1]
      · have : 1 - c (i + 1) / (n : ℝ) ^ 2 ≤ 1 := by
          have : 0 ≤ c (i + 1) / (n : ℝ) ^ 2 := div_nonneg hci1_nn (sq_nonneg _)
          linarith
        exact hx.2.trans_le this
    have hS_meas : ∀ i ∈ Finset.Ico 1 k, MeasurableSet (S i) := fun _ _ ↦ measurableSet_Ioo
    have hS_disj : Set.Pairwise (↑(Finset.Ico 1 k)) (fun i j ↦ Disjoint (S i) (S j)) := by
      intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_Ico] at hi hj
      wlog hlt : i < j generalizing i j
      · exact (this hj hi hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
      rw [Set.disjoint_left]
      intro x hxi hxj
      have hci_le_cj : c j ≤ c (i + 1) := by
        dsimp [c]
        refine pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ?_ hM0.le) 2
        exact_mod_cast (by omega : k - j ≤ k - (i + 1))
      have hle : 1 - c (i + 1) / (n : ℝ) ^ 2 ≤ 1 - c j / (n : ℝ) ^ 2 := by gcongr
      exact (hxi.2.trans_le hle).not_gt hxj.1
    have hS_int : ∀ i ∈ Finset.Ico 1 k,
        IntegrableOn
          (fun x : ℝ ↦ (x ^ (α - 1) * (1 - x) ^ (1 / 2 - 1 : ℝ)) * frogRightTailBase x ^ n)
          (S i) := fun i hi ↦ hIntAll.mono_set (hS_sub i hi)
    have hsum_eq :
        ∑ i ∈ Finset.Ico 1 k,
            ∫ x in S i, (x ^ (α - 1) * (1 - x) ^ (1 / 2 - 1 : ℝ)) * frogRightTailBase x ^ n =
          ∫ x in ⋃ i ∈ Finset.Ico 1 k, S i,
            (x ^ (α - 1) * (1 - x) ^ (1 / 2 - 1 : ℝ)) * frogRightTailBase x ^ n :=
      (integral_biUnion_finset (Finset.Ico 1 k) hS_meas hS_disj hS_int).symm
    have hunion_le :
        ∫ x in ⋃ i ∈ Finset.Ico 1 k, S i,
            (x ^ (α - 1) * (1 - x) ^ (1 / 2 - 1 : ℝ)) * frogRightTailBase x ^ n ≤
          ∫ x in Set.Ioo (0 : ℝ) 1,
            (x ^ (α - 1) * (1 - x) ^ (1 / 2 - 1 : ℝ)) * frogRightTailBase x ^ n := by
      refine setIntegral_mono_set hIntAll ?_ (Eventually.of_forall (Set.iUnion₂_subset hS_sub))
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _)
        (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _))
        (pow_nonneg (frogRightTailBase_nonneg hx.1.le hx.2.le) n)
    have hrew : ∫ x, frogRightTailBase x ^ n ∂betaMeasure α (1 / 2) =
        (1 / ProbabilityTheory.beta α (1 / 2)) *
          ∫ x in Set.Ioo (0 : ℝ) 1,
            (x ^ (α - 1) * (1 - x) ^ (1 / 2 - 1 : ℝ)) * frogRightTailBase x ^ n :=
      TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hα0 hβ0 _
    calc
      C ≤ L n := hCL
      _ ≤ ∑ i ∈ Finset.Ico 1 k,
            (n : ℝ) * ((1 / ProbabilityTheory.beta α (1 / 2)) *
              ∫ x in S i,
                (x ^ (α - 1) * (1 - x) ^ (1 / 2 - 1 : ℝ)) * frogRightTailBase x ^ n) :=
        Finset.sum_le_sum hpieces
      _ = (n : ℝ) * ((1 / ProbabilityTheory.beta α (1 / 2)) *
            ∑ i ∈ Finset.Ico 1 k,
              ∫ x in S i,
                (x ^ (α - 1) * (1 - x) ^ (1 / 2 - 1 : ℝ)) * frogRightTailBase x ^ n) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (n : ℝ) * ((1 / ProbabilityTheory.beta α (1 / 2)) *
            ∫ x in Set.Ioo (0 : ℝ) 1,
              (x ^ (α - 1) * (1 - x) ^ (1 / 2 - 1 : ℝ)) * frogRightTailBase x ^ n) := by
        rw [hsum_eq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hunion_le (one_div_nonneg.mpr hBpos.le)) hn0.le
      _ = (n : ℝ) * ∫ x, frogRightTailBase x ^ n ∂betaMeasure α (1 / 2) := by rw [← hrew]
  have hev_enn : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal C ≤
        ENNReal.ofReal ((n : ℝ) * ∫ x, frogRightTailBase x ^ n ∂betaMeasure α (1 / 2)) :=
    hev_ge.mono fun _ hn ↦ ENNReal.ofReal_le_ofReal hn
  exact hm_lt_C.trans_le (le_liminf_of_le (by isBoundedDefault) hev_enn)

end Papers.arxiv_2503_09766
