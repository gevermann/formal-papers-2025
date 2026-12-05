module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angha Agarwal, Antti V. Vähäkangas,
   "Limits at infinity for Hajłasz-Sobolev functions in metric spaces", arXiv:2506.05037v1,
   https://arxiv.org/abs/2506.05037v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05037.FractionalSobolev

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Fractional Sobolev Limit-at-Infinity Witness on Completed $\mathbb{R}$

This module provides a joint non-vacuity witness for the fractional Sobolev limit-at-infinity
theorem (`thm:W,s,p,q 1`) on the completed Lebesgue measure space over $\mathbb{R}$ with
`s = 1 / 2`, `p = 1`, `q = 1`, `σ = 1`, and `α = 1 / 4`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.05037».exists_nonvacuous_fracSobolev_witness_real`:
  exhibits the Lipschitz tent cutoff $u(x) = \max(0, 1 - |x|)$ in $\dot{W}_1^{1/2,1}(\mathbb{R})$
  that is $W_1^{1/2,1}$-quasicontinuous and admits an exceptional set $E$ with unbounded
  complement along which the restricted codimension-$1/4$ Hausdorff content series converges to `0`
  and $u(x) \to 0$.

## Source correspondence

* `AV_Limit_at_infinity.tex`, Section 9 (`s.fract_app`):
  non-vacuity verification of the hypotheses and conclusions of `thm:W,s,p,q 1` on $\mathbb{R}$.
-/

@[expose] public section

namespace Papers.arxiv_2506_05037

open Filter Metric MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

noncomputable section

section NonVacuity

open scoped Papers.arxiv_2506_05037

private lemma volume_completion_ball_real (x : NullMeasurableSpace ℝ volume) {r : ℝ} :
    (volume.completion : Measure (NullMeasurableSpace ℝ volume)) (Metric.ball x r) =
      ENNReal.ofReal (2 * r) := by
  let R : NullMeasurableSpace ℝ volume → ℝ := id
  change volume (Metric.ball (R x) r) = ENNReal.ofReal (2 * r)
  rw [Real.ball_eq_Ioo, Real.volume_Ioo]
  congr 1; ring

private lemma lintegral_completion_real {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x : NullMeasurableSpace ℝ volume, f (id x) ∂volume.completion) = ∫⁻ x : ℝ, f x := by
  let coeMap : NullMeasurableSpace ℝ volume → ℝ := id
  have hcoe_meas : Measurable coeMap := measurable_id.nullMeasurable.measurable'
  have hmap : Measure.map coeMap volume.completion = volume := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hcoe_meas hs]
    exact Measure.completion_apply volume s
  have hlm := lintegral_map (μ := volume.completion) hf hcoe_meas
  rw [hmap] at hlm
  exact hlm.symm

/-- Non-vacuity witness on completed Lebesgue measure on `ℝ` with `s = 1 / 2`, `p = 1`, `q = 1`,
`σ = 1` (`s * p = 1 / 2 < 1 = σ`), and `α = 1 / 4`: the Lipschitz tent cutoff
`u x = max 0 (1 - |x|)` lies in `\dot{W}_1^{1/2, 1}(ℝ)`, is `W_1^{1/2, 1}`-quasicontinuous,
and admits an exceptional set `E` with unbounded complement along which the restricted
codimension-`1 / 4` Hausdorff content series converges to `0` and `u x → 0`. -/
theorem exists_nonvacuous_fracSobolev_witness_real :
    ∃ (u : NullMeasurableSpace ℝ volume → EReal) (E : Set (NullMeasurableSpace ℝ volume)),
      MemDotFracSobolev (1 / 2) 1 1
        (volume.completion : Measure (NullMeasurableSpace ℝ volume)) u ∧
      IsWspqQuasicontinuous (1 / 2) 1 1
        (volume.completion : Measure (NullMeasurableSpace ℝ volume)) u ∧
      Tendsto
        (fun m : ℕ ↦ ∑' j : ℕ,
          if m ≤ j then
            codimHausdorffContent (ENNReal.ofReal ((2 : ℝ) ^ (j + 1))) ((1 / 2) * 1 - 1 / 4)
              (volume.completion : Measure (NullMeasurableSpace ℝ volume))
              (E ∩ annulus 2 ((0 : ℝ) : NullMeasurableSpace ℝ volume) ((2 : ℝ) ^ j)) /
              ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (1 / 4)))
          else 0)
        atTop (𝓝 0) ∧
      HasLimitAtInfinityOutside u ((0 : ℝ) : NullMeasurableSpace ℝ volume) E 0 ∧
      ∀ N : ℕ, ∃ x : NullMeasurableSpace ℝ volume,
        x ∉ E ∧ (N : ℝ) < dist x ((0 : ℝ) : NullMeasurableSpace ℝ volume) := by
  let μ : Measure (NullMeasurableSpace ℝ volume) := volume.completion
  let R : NullMeasurableSpace ℝ volume → ℝ := id
  let O : NullMeasurableSpace ℝ volume := ((0 : ℝ) : NullMeasurableSpace ℝ volume)
  have hstand := isStandingMetricMeasure_real_completion
  have hlog : -Real.logb 2 (1 / 2 : ℝ) = 1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two, neg_neg]
  have hσ : IteratedReverseDoublingWith (1 / 2 : ℝ)⁻¹ 1 μ := by
    simpa only [hlog] using hstand.iteratedReverseDoublingWith
  let f : ℝ → ℝ := fun t ↦ max 0 (1 - |t|)
  have hf_cont : Continuous f :=
    continuous_const.max (continuous_const.sub continuous_abs)
  have hf_lip : ∀ a b : ℝ, |f a - f b| ≤ |a - b| := fun a b ↦ by
    dsimp only [f]
    rw [max_comm 0 (1 - |a|), max_comm 0 (1 - |b|)]
    have h1 := abs_max_sub_max_le_abs (1 - |a|) (1 - |b|) 0
    have h2 : |1 - |a| - (1 - |b|)| = |(|b| - |a|)| := by
      congr 1; ring
    exact h1.trans ((h2.trans (abs_sub_comm _ _)).trans_le (abs_abs_sub_abs_le_abs_sub a b))
  have hf_bnd : ∀ a : ℝ, 0 ≤ f a ∧ f a ≤ 1 := fun a ↦
    ⟨le_max_left _ _, max_le zero_le_one (sub_le_self 1 (abs_nonneg a))⟩
  have hf_zero : ∀ a : ℝ, 1 ≤ |a| → f a = 0 := fun a ha ↦ by
    dsimp only [f]; exact max_eq_left (sub_nonpos.mpr ha)
  let u : NullMeasurableSpace ℝ volume → EReal := fun x ↦ (f (R x) : EReal)
  have hu_cont : Continuous (fun x : NullMeasurableSpace ℝ volume ↦ f (R x)) := hf_cont
  have huL0 : InL0 μ u := InL0.of_continuous μ hu_cont
  have hu_qc : IsWspqQuasicontinuous (1 / 2) 1 1 μ u :=
    IsWspqQuasicontinuous.of_continuous zero_lt_one one_pos μ hu_cont
  have hdist_R : ∀ x z : NullMeasurableSpace ℝ volume, dist x z = |R x - R z| := fun x z ↦
    Real.dist_eq (R x) (R z)
  have hR_inj : ∀ {x z : NullMeasurableSpace ℝ volume}, R x = R z → x = z := fun h ↦ h
  have hker_pt : ∀ x z : NullMeasurableSpace ℝ volume, x ≠ z →
      fracSobolevKernel (1 / 2) 1 μ u x z =
        ENNReal.ofReal (|f (R x) - f (R z)| / (2 * |R x - R z| ^ ((3 : ℝ) / 2))) := by
    intro x z hxz
    have hd_pos : 0 < dist x z := dist_pos.mpr hxz
    have hdxz : dist x z = |R x - R z| := hdist_R x z
    have hball_eq : μ (Metric.ball x (dist x z)) = ENNReal.ofReal (2 * dist x z) :=
      volume_completion_ball_real x
    have hden_pos : 0 < dist x z ^ ((1 / 2 : ℝ) * 1) * (2 * dist x z) := by positivity
    have hden_eq : dist x z ^ ((1 / 2 : ℝ) * 1) * (2 * dist x z) =
        2 * |R x - R z| ^ ((3 : ℝ) / 2) := by
      rw [mul_one, ← hdxz]
      calc dist x z ^ (1 / 2 : ℝ) * (2 * dist x z)
          = 2 * (dist x z ^ (1 / 2 : ℝ) * dist x z ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = 2 * dist x z ^ (1 / 2 + 1 : ℝ) := by rw [← Real.rpow_add hd_pos]
        _ = 2 * dist x z ^ ((3 : ℝ) / 2) := by norm_num
    have hu_sub : (u x - u z).abs = ENNReal.ofReal |f (R x) - f (R z)| := by
      change ((f (R x) : EReal) - (f (R z) : EReal)).abs = _
      rw [← EReal.coe_sub, EReal.abs_def]
    rw [fracSobolevKernel_def, ENNReal.rpow_one, hu_sub, hball_eq,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hd_pos.le _),
      ← ENNReal.ofReal_div_of_pos hden_pos, hden_eq]
  let A_dyad : ℕ → ℝ → Set ℝ := fun k rx ↦
    {t : ℝ | (1 / 2 : ℝ) ^ (k + 1) ≤ |t - rx| ∧ |t - rx| ≤ (1 / 2 : ℝ) ^ k}
  let B_dyad : ℕ → ℝ → Set ℝ := fun k rx ↦
    {t : ℝ | (2 : ℝ) ^ k ≤ |t - rx| ∧ |t - rx| ≤ (2 : ℝ) ^ (k + 1)}
  have hA_meas : ∀ k rx, MeasurableSet (A_dyad k rx) := fun k rx ↦
    (measurableSet_le measurable_const
      (continuous_abs.comp (continuous_id.sub continuous_const)).measurable).inter
      (measurableSet_le (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
        measurable_const)
  have hB_meas : ∀ k rx, MeasurableSet (B_dyad k rx) := fun k rx ↦
    (measurableSet_le measurable_const
      (continuous_abs.comp (continuous_id.sub continuous_const)).measurable).inter
      (measurableSet_le (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
        measurable_const)
  have hA_vol : ∀ k rx, volume (A_dyad k rx) ≤ ENNReal.ofReal ((2 : ℝ) * (1 / 2 : ℝ) ^ k) := by
    intro k rx
    have hsub : A_dyad k rx ⊆ Set.Icc (rx - (1 / 2 : ℝ) ^ k) (rx + (1 / 2 : ℝ) ^ k) := fun t ht ↦ by
      have h1 := abs_le.mp ht.2
      exact ⟨by linarith, by linarith⟩
    refine (measure_mono hsub).trans ?_
    rw [Real.volume_Icc]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith
  have hB_vol : ∀ k rx, volume (B_dyad k rx) ≤ ENNReal.ofReal ((2 : ℝ) * (2 : ℝ) ^ (k + 1)) := by
    intro k rx
    have hsub : B_dyad k rx ⊆ Set.Icc (rx - (2 : ℝ) ^ (k + 1)) (rx + (2 : ℝ) ^ (k + 1)) :=
      fun t ht ↦ by
        have h1 := abs_le.mp ht.2
        exact ⟨by linarith, by linarith⟩
    refine (measure_mono hsub).trans ?_
    rw [Real.volume_Icc]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith
  have h_inv_r2_lt : (1 / √2 : ℝ) < 1 := by
    have h1 : (1 : ℝ) < √2 := (Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2))
    exact (div_lt_one (by positivity)).mpr h1
  have h_inv_r2_nn : 0 ≤ (1 / √2 : ℝ) := by positivity
  let S_dyad : ℝ := ∑' k : ℕ, (1 / √2 : ℝ) ^ k
  have h_dyad_sum : Summable (fun k : ℕ ↦ (1 / √2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one h_inv_r2_nn h_inv_r2_lt
  have hint_near : ∀ x : NullMeasurableSpace ℝ volume,
      fracSobolevGradient (1 / 2) 1 μ u x ≤ ENNReal.ofReal (10 * S_dyad) := by
    intro x
    rw [fracSobolevGradient_def, div_one, ENNReal.rpow_one]
    let g_in : ℝ → ℝ≥0∞ := fun t ↦ ∑' k : ℕ, (A_dyad k (R x)).indicator
      (fun _ ↦ ENNReal.ofReal (((1 / 2 : ℝ) ^ (k + 1)) ^ (-1 / 2 : ℝ))) t
    let g_out : ℝ → ℝ≥0∞ := fun t ↦ ∑' k : ℕ, (B_dyad k (R x)).indicator
      (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-3 / 2 : ℝ))) t
    have hpt : ∀ z : NullMeasurableSpace ℝ volume,
        fracSobolevKernel (1 / 2) 1 μ u x z ≤ g_in (R z) + g_out (R z) := by
      intro z
      by_cases hxz : x = z
      · subst hxz
        rw [fracSobolevKernel_def]
        dsimp only [u]
        norm_cast
        simp
      · rw [hker_pt x z hxz]
        have hRz_ne : R z ≠ R x := fun h ↦ hxz (hR_inj h.symm)
        have hdr_pos : 0 < |R z - R x| := abs_pos.mpr (sub_ne_zero.mpr hRz_ne)
        have hcomm : |R x - R z| = |R z - R x| := abs_sub_comm (R x) (R z)
        rw [hcomm]
        rcases lt_or_ge |R z - R x| 1 with hlt1 | hge1
        · have h_ex : ∃ k : ℕ, R z ∈ A_dyad k (R x) := by
            have hinv_gt1 : 1 < |R z - R x|⁻¹ := one_lt_inv₀ hdr_pos |>.mpr hlt1
            let k : ℕ := ⌊Real.logb 2 |R z - R x|⁻¹⌋₊
            have hk_le : (k : ℝ) ≤ Real.logb 2 |R z - R x|⁻¹ :=
              Nat.floor_le (Real.logb_nonneg one_lt_two hinv_gt1.le)
            have hlt_k1 : Real.logb 2 |R z - R x|⁻¹ < (k : ℝ) + 1 := Nat.lt_floor_add_one _
            have h2k_le : (2 : ℝ) ^ k ≤ |R z - R x|⁻¹ := by
              rw [← Real.rpow_natCast]
              exact (Real.le_logb_iff_rpow_le one_lt_two (inv_pos.mpr hdr_pos)).mp hk_le
            have hlt_2k1 : |R z - R x|⁻¹ < (2 : ℝ) ^ (k + 1) := by
              have hrp := (Real.logb_lt_iff_lt_rpow one_lt_two (inv_pos.mpr hdr_pos)).mp hlt_k1
              simpa [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one] using hrp
            refine ⟨k, ?_, ?_⟩
            · rw [one_div, inv_pow]
              simpa using inv_anti₀ (inv_pos.mpr hdr_pos) hlt_2k1.le
            · rw [one_div, inv_pow]
              simpa using inv_anti₀ (pow_pos zero_lt_two k) h2k_le
          obtain ⟨k, hk⟩ := h_ex
          have h1 : |f (R x) - f (R z)| ≤ |R z - R x| := (hf_lip (R x) (R z)).trans_eq hcomm
          have h32 : |R z - R x| ^ ((3 : ℝ) / 2) = |R z - R x| * |R z - R x| ^ ((1 : ℝ) / 2) := by
            conv_lhs => rw [show ((3 : ℝ) / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hdr_pos,
              Real.rpow_one]
          have h2le : |f (R x) - f (R z)| / (2 * |R z - R x| ^ ((3 : ℝ) / 2)) ≤
              ((1 / 2 : ℝ) ^ (k + 1)) ^ (-1 / 2 : ℝ) := by
            have hpow_le :
                ((1 / 2 : ℝ) ^ (k + 1)) ^ ((1 : ℝ) / 2) ≤ |R z - R x| ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow (by positivity) hk.1 (by norm_num)
            have hle1 : |f (R x) - f (R z)| / (2 * |R z - R x| ^ ((3 : ℝ) / 2)) ≤
                |R z - R x| ^ (-1 / 2 : ℝ) := by
              rw [h32, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hdr_pos.le]
              calc |f (R x) - f (R z)| / (2 * (|R z - R x| * |R z - R x| ^ ((1 : ℝ) / 2)))
                  ≤ |R z - R x| / (2 * (|R z - R x| * |R z - R x| ^ ((1 : ℝ) / 2))) :=
                    div_le_div_of_nonneg_right h1 (by positivity)
                _ = (1 / 2 : ℝ) * (|R z - R x| ^ ((1 : ℝ) / 2))⁻¹ := by
                    field_simp [hdr_pos.ne']
                _ ≤ (|R z - R x| ^ ((1 : ℝ) / 2))⁻¹ :=
                    mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg hdr_pos.le _))
                      (by norm_num)
            refine hle1.trans ?_
            rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hdr_pos.le,
              Real.rpow_neg (by positivity)]
            exact (inv_le_inv₀ (Real.rpow_pos_of_pos hdr_pos _) (by positivity)).mpr hpow_le
          have hterm : ENNReal.ofReal (((1 / 2 : ℝ) ^ (k + 1)) ^ (-1 / 2 : ℝ)) ≤ g_in (R z) := by
            have hind_eq := Set.indicator_of_mem hk
              (fun _ ↦ ENNReal.ofReal (((1 / 2 : ℝ) ^ (k + 1)) ^ (-1 / 2 : ℝ)))
            have hle := le_tsum (fun j : ℕ ↦ (A_dyad j (R x)).indicator
              (fun _ ↦ ENNReal.ofReal (((1 / 2 : ℝ) ^ (j + 1)) ^ (-1 / 2 : ℝ))) (R z)) k
            exact hind_eq ▸ hle
          exact (ENNReal.ofReal_le_ofReal h2le).trans (hterm.trans le_self_add)
        · have h_ex : ∃ k : ℕ, R z ∈ B_dyad k (R x) := by
            let k : ℕ := ⌊Real.logb 2 |R z - R x|⌋₊
            have hk_le : (k : ℝ) ≤ Real.logb 2 |R z - R x| :=
              Nat.floor_le (Real.logb_nonneg one_lt_two hge1)
            have hlt_k1 : Real.logb 2 |R z - R x| < (k : ℝ) + 1 := Nat.lt_floor_add_one _
            have h2k_le : (2 : ℝ) ^ k ≤ |R z - R x| := by
              rw [← Real.rpow_natCast]
              exact (Real.le_logb_iff_rpow_le one_lt_two hdr_pos).mp hk_le
            have hlt_2k1 : |R z - R x| < (2 : ℝ) ^ (k + 1) := by
              have hrp := (Real.logb_lt_iff_lt_rpow one_lt_two hdr_pos).mp hlt_k1
              simpa [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one] using hrp
            exact ⟨k, h2k_le, hlt_2k1.le⟩
          obtain ⟨k, hk⟩ := h_ex
          have h1 : |f (R x) - f (R z)| ≤ 1 := by
            have ha := hf_bnd (R x); have hb := hf_bnd (R z)
            exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
          have h2le : |f (R x) - f (R z)| / (2 * |R z - R x| ^ ((3 : ℝ) / 2)) ≤
              ((2 : ℝ) ^ k) ^ (-3 / 2 : ℝ) := by
            have hpow_le : ((2 : ℝ) ^ k) ^ ((3 : ℝ) / 2) ≤ |R z - R x| ^ ((3 : ℝ) / 2) :=
              Real.rpow_le_rpow (by positivity) hk.1 (by norm_num)
            have hle1 : |f (R x) - f (R z)| / (2 * |R z - R x| ^ ((3 : ℝ) / 2)) ≤
                |R z - R x| ^ (-3 / 2 : ℝ) := by
              rw [show (-3 / 2 : ℝ) = -((3 : ℝ) / 2) by norm_num, Real.rpow_neg hdr_pos.le]
              calc |f (R x) - f (R z)| / (2 * |R z - R x| ^ ((3 : ℝ) / 2))
                  ≤ 1 / (2 * |R z - R x| ^ ((3 : ℝ) / 2)) :=
                    div_le_div_of_nonneg_right h1 (by positivity)
                _ = (1 / 2 : ℝ) * (|R z - R x| ^ ((3 : ℝ) / 2))⁻¹ := by ring
                _ ≤ (|R z - R x| ^ ((3 : ℝ) / 2))⁻¹ :=
                    mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg hdr_pos.le _))
                      (by norm_num)
            refine hle1.trans ?_
            rw [show (-3 / 2 : ℝ) = -((3 : ℝ) / 2) by norm_num, Real.rpow_neg hdr_pos.le,
              Real.rpow_neg (by positivity)]
            exact (inv_le_inv₀ (Real.rpow_pos_of_pos hdr_pos _) (by positivity)).mpr hpow_le
          have hterm : ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-3 / 2 : ℝ)) ≤ g_out (R z) := by
            have hind_eq := Set.indicator_of_mem hk
              (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-3 / 2 : ℝ)))
            have hle := le_tsum (fun j : ℕ ↦ (B_dyad j (R x)).indicator
              (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-3 / 2 : ℝ))) (R z)) k
            exact hind_eq ▸ hle
          exact (ENNReal.ofReal_le_ofReal h2le).trans (hterm.trans le_add_self)
    have hg_in_meas : Measurable g_in :=
      Measurable.tsum fun k ↦ measurable_const.indicator (hA_meas k (R x))
    have hg_out_meas : Measurable g_out :=
      Measurable.tsum fun k ↦ measurable_const.indicator (hB_meas k (R x))
    have hsum_in : ∫⁻ t : ℝ, g_in t ≤ ENNReal.ofReal (4 * S_dyad) := by
      have heq : ∫⁻ t : ℝ, g_in t = ∑' k : ℕ,
          ∫⁻ t : ℝ, (A_dyad k (R x)).indicator
            (fun _ ↦ ENNReal.ofReal (((1 / 2 : ℝ) ^ (k + 1)) ^ (-1 / 2 : ℝ))) t :=
        lintegral_tsum fun k ↦ (measurable_const.indicator (hA_meas k (R x))).aemeasurable
      rw [heq]
      have hterm : ∀ k : ℕ,
          (∫⁻ t : ℝ, (A_dyad k (R x)).indicator
            (fun _ ↦ ENNReal.ofReal (((1 / 2 : ℝ) ^ (k + 1)) ^ (-1 / 2 : ℝ))) t) ≤
            ENNReal.ofReal (4 * (1 / √2 : ℝ) ^ k) := by
        intro k
        rw [lintegral_indicator (hA_meas k (R x)), setLIntegral_const]
        refine (mul_le_mul_right (hA_vol k (R x)) _).trans ?_
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpow_eq : ((1 / 2 : ℝ) ^ (k + 1)) ^ (-1 / 2 : ℝ) = √2 * ((√2 : ℝ) ^ k) := by
          rw [one_div, inv_pow, Real.inv_rpow (by positivity), pow_succ',
            show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (by positivity), inv_inv,
            Real.mul_rpow zero_le_two (pow_nonneg zero_le_two _), Real.sqrt_eq_rpow,
            ← Real.rpow_natCast _ k, ← Real.rpow_natCast _ k, ← Real.rpow_mul zero_le_two,
            mul_comm (k : ℝ) (1 / 2), Real.rpow_mul zero_le_two, Real.rpow_natCast]
        have hcancel : (1 / 2 : ℝ) ^ k * (√2) ^ k = (1 / √2 : ℝ) ^ k := by
          rw [← mul_pow]
          congr 1
          have hsq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
          field_simp
          linarith
        calc ((1 / 2 : ℝ) ^ (k + 1)) ^ (-1 / 2 : ℝ) * (2 * (1 / 2 : ℝ) ^ k)
            = (2 * √2) * ((1 / 2 : ℝ) ^ k * (√2) ^ k) := by rw [hpow_eq]; ring
          _ ≤ 4 * (1 / √2 : ℝ) ^ k := by
              rw [hcancel]
              have hle2 : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩
              exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h_inv_r2_nn k)
      have hsumm : Summable (fun k : ℕ ↦ 4 * (1 / √2 : ℝ) ^ k) := h_dyad_sum.mul_left 4
      refine (tsum_le_tsum hterm).trans ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsumm]
      exact ENNReal.ofReal_le_ofReal (by rw [tsum_mul_left])
    have hsum_out : ∫⁻ t : ℝ, g_out t ≤ ENNReal.ofReal (4 * S_dyad) := by
      have heq : ∫⁻ t : ℝ, g_out t = ∑' k : ℕ,
          ∫⁻ t : ℝ, (B_dyad k (R x)).indicator
            (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-3 / 2 : ℝ))) t :=
        lintegral_tsum fun k ↦ (measurable_const.indicator (hB_meas k (R x))).aemeasurable
      rw [heq]
      have hterm : ∀ k : ℕ,
          (∫⁻ t : ℝ, (B_dyad k (R x)).indicator
            (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-3 / 2 : ℝ))) t) ≤
            ENNReal.ofReal (4 * (1 / √2 : ℝ) ^ k) := by
        intro k
        rw [lintegral_indicator (hB_meas k (R x)), setLIntegral_const]
        refine (mul_le_mul_right (hB_vol k (R x)) _).trans ?_
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpow_eq : ((2 : ℝ) ^ k) ^ (-3 / 2 : ℝ) * (2 : ℝ) ^ k = (1 / √2 : ℝ) ^ k := by
          have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos zero_lt_two k
          rw [show (-3 / 2 : ℝ) = -(1 + 1 / 2) by norm_num, Real.rpow_neg hk_pos.le,
            Real.rpow_add hk_pos, Real.rpow_one]
          have hsqrt_eq : ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) = (√2) ^ k := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ k, ← Real.rpow_natCast _ k,
              ← Real.rpow_mul zero_le_two, mul_comm (k : ℝ) (1 / 2), Real.rpow_mul zero_le_two,
              Real.rpow_natCast]
          rw [hsqrt_eq, one_div, inv_pow]
          field_simp [hk_pos.ne']
        exact le_of_eq (by
          calc ((2 : ℝ) ^ k) ^ (-3 / 2 : ℝ) * (2 * (2 : ℝ) ^ (k + 1))
              = 4 * (((2 : ℝ) ^ k) ^ (-3 / 2 : ℝ) * (2 : ℝ) ^ k) := by
                rw [pow_succ' (2 : ℝ) k]; ring
            _ = 4 * (1 / √2 : ℝ) ^ k := by rw [hpow_eq])
      have hsumm : Summable (fun k : ℕ ↦ 4 * (1 / √2 : ℝ) ^ k) := h_dyad_sum.mul_left 4
      refine (tsum_le_tsum hterm).trans ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsumm]
      exact ENNReal.ofReal_le_ofReal (by rw [tsum_mul_left])
    calc ∫⁻ z : NullMeasurableSpace ℝ volume, fracSobolevKernel (1 / 2) 1 μ u x z ∂μ
        ≤ ∫⁻ z : NullMeasurableSpace ℝ volume, (g_in (R z) + g_out (R z)) ∂μ :=
          lintegral_mono hpt
      _ = ∫⁻ t : ℝ, (g_in t + g_out t) := lintegral_completion_real (hg_in_meas.add hg_out_meas)
      _ = (∫⁻ t : ℝ, g_in t) + (∫⁻ t : ℝ, g_out t) := lintegral_add_left hg_in_meas g_out
      _ ≤ ENNReal.ofReal (4 * S_dyad) + ENNReal.ofReal (4 * S_dyad) :=
          add_le_add hsum_in hsum_out
      _ ≤ ENNReal.ofReal (10 * S_dyad) := by
          have hS_nn : 0 ≤ S_dyad := tsum_nonneg fun k ↦ pow_nonneg h_inv_r2_nn k
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  have hint_far : ∀ x : NullMeasurableSpace ℝ volume, 2 ≤ |R x| →
      fracSobolevGradient (1 / 2) 1 μ u x ≤ ENNReal.ofReal (4 * |R x| ^ (-3 / 2 : ℝ)) := by
    intro x hx2
    rw [fracSobolevGradient_def, div_one, ENNReal.rpow_one]
    have hrx_pos : 0 < |R x| := lt_of_lt_of_le (by norm_num) hx2
    have hfx0 : f (R x) = 0 := hf_zero (R x) (by linarith)
    have hpt : ∀ z : NullMeasurableSpace ℝ volume,
        fracSobolevKernel (1 / 2) 1 μ u x z ≤
          (Set.Icc (-1 : ℝ) 1).indicator
            (fun _ ↦ ENNReal.ofReal (2 * |R x| ^ (-3 / 2 : ℝ))) (R z) := by
      intro z
      by_cases hxz : x = z
      · subst hxz
        rw [fracSobolevKernel_def]
        dsimp only [u]
        norm_cast
        simp
      · rw [hker_pt x z hxz]
        by_cases hzIcc : R z ∈ Set.Icc (-1 : ℝ) 1
        · rw [Set.indicator_of_mem hzIcc]
          refine ENNReal.ofReal_le_ofReal ?_
          have hnum_le : |f (R x) - f (R z)| ≤ 1 := by
            rw [hfx0, zero_sub, abs_neg, abs_of_nonneg (hf_bnd (R z)).1]
            exact (hf_bnd (R z)).2
          have hrz_abs : |R z| ≤ 1 := abs_le.mpr hzIcc
          have hdiff_ge : |R x| / 2 ≤ |R x - R z| := by
            have htri : |R x| - |R z| ≤ |R x - R z| := abs_sub_abs_le_abs_sub (R x) (R z)
            linarith
          have hden_ge : 2 * (|R x| / 2) ^ ((3 : ℝ) / 2) ≤ 2 * |R x - R z| ^ ((3 : ℝ) / 2) := by
            gcongr
          have hdiv_le : |f (R x) - f (R z)| / (2 * |R x - R z| ^ ((3 : ℝ) / 2)) ≤
              1 / (2 * (|R x| / 2) ^ ((3 : ℝ) / 2)) :=
            div_le_div₀ zero_le_one hnum_le (by positivity) hden_ge
          refine hdiv_le.trans ?_
          have h2pow : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 4 := by
            calc (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
              _ = 4 := by norm_num
          rw [Real.div_rpow hrx_pos.le zero_le_two,
            show (-3 / 2 : ℝ) = -((3 : ℝ) / 2) by norm_num, Real.rpow_neg hrx_pos.le]
          have heq : 1 / (2 * (|R x| ^ ((3 : ℝ) / 2) / 2 ^ ((3 : ℝ) / 2))) =
              (2 ^ ((3 : ℝ) / 2) / 2) * (|R x| ^ ((3 : ℝ) / 2))⁻¹ := by
            field_simp [hrx_pos.ne']
          rw [heq]
          gcongr
          linarith
        · rw [Set.indicator_of_notMem hzIcc]
          have hfz0 : f (R z) = 0 := by
            refine hf_zero (R z) ?_
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hzIcc
            rcases hzIcc with h | h
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; exact h.le
          rw [hfx0, hfz0, sub_self, abs_zero, zero_div, ENNReal.ofReal_zero]
    have hrhs_meas : Measurable (fun t : ℝ ↦
        (Set.Icc (-1 : ℝ) 1).indicator
          (fun _ ↦ ENNReal.ofReal (2 * |R x| ^ (-3 / 2 : ℝ))) t) :=
      measurable_const.indicator measurableSet_Icc
    refine (lintegral_mono hpt).trans ?_
    erw [lintegral_completion_real hrhs_meas]
    rw [lintegral_indicator measurableSet_Icc,
      setLIntegral_const, Real.volume_Icc,
      show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [Real.rpow_nonneg hrx_pos.le (-3 / 2 : ℝ)]
  let farMajorant : ℝ → ℝ≥0∞ := fun t ↦
    (Set.Ioo (-2 : ℝ) 2).indicator (fun _ ↦ ENNReal.ofReal (10 * S_dyad)) t +
    ∑' k : ℕ, (B_dyad (k + 1) 0).indicator
      (fun _ ↦ ENNReal.ofReal (4 * ((2 : ℝ) ^ (k + 1)) ^ (-3 / 2 : ℝ))) t
  have hfar_meas : Measurable farMajorant :=
    (measurable_const.indicator measurableSet_Ioo).add
      (Measurable.tsum fun k ↦ measurable_const.indicator (hB_meas (k + 1) 0))
  have hgrad_le_far : ∀ x : NullMeasurableSpace ℝ volume,
      fracSobolevGradient (1 / 2) 1 μ u x ^ (1 : ℝ) ≤ farMajorant (R x) := by
    intro x
    rw [ENNReal.rpow_one]
    rcases lt_or_ge |R x| 2 with hlt2 | hge2
    · have hrIoo : R x ∈ Set.Ioo (-2 : ℝ) 2 := by
        rw [abs_lt] at hlt2; exact hlt2
      have h1 := hint_near x
      dsimp only [farMajorant]
      rw [Set.indicator_of_mem hrIoo]
      exact h1.trans le_self_add
    · have h1 := hint_far x hge2
      have h_ex : ∃ k : ℕ, R x ∈ B_dyad (k + 1) 0 := by
        have hrx_pos : 0 < |R x| := lt_of_lt_of_le zero_lt_two hge2
        let m : ℕ := ⌊Real.logb 2 |R x|⌋₊
        have hm_ge1 : 1 ≤ m := by
          refine Nat.le_floor ?_
          rw [Nat.cast_one, ← Real.logb_self_eq_one one_lt_two]
          exact Real.logb_le_logb_of_le one_lt_two zero_lt_two hge2
        let k : ℕ := m - 1
        have hmk : k + 1 = m := Nat.sub_add_cancel hm_ge1
        have hm_le : (m : ℝ) ≤ Real.logb 2 |R x| :=
          Nat.floor_le (Real.logb_nonneg one_lt_two (one_le_two.trans hge2))
        have hlt_m1 : Real.logb 2 |R x| < (m : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2m_le : (2 : ℝ) ^ m ≤ |R x| := by
          rw [← Real.rpow_natCast]
          exact (Real.le_logb_iff_rpow_le one_lt_two hrx_pos).mp hm_le
        have hlt_2m1 : |R x| < (2 : ℝ) ^ (m + 1) := by
          have hrp := (Real.logb_lt_iff_lt_rpow one_lt_two hrx_pos).mp hlt_m1
          simpa [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one] using hrp
        refine ⟨k, ?_, ?_⟩
        · simpa [hmk] using h2m_le
        · simpa [hmk] using hlt_2m1.le
      obtain ⟨k, hk⟩ := h_ex
      have hrpow_le : |R x| ^ (-3 / 2 : ℝ) ≤ ((2 : ℝ) ^ (k + 1)) ^ (-3 / 2 : ℝ) := by
        have h2k_le : (2 : ℝ) ^ (k + 1) ≤ |R x| := by simpa [B_dyad] using hk.1
        have hrx_pos : 0 < |R x| := lt_of_lt_of_le (by positivity) h2k_le
        rw [show (-3 / 2 : ℝ) = -((3 : ℝ) / 2) by norm_num, Real.rpow_neg hrx_pos.le,
          Real.rpow_neg (by positivity)]
        exact (inv_le_inv₀ (Real.rpow_pos_of_pos hrx_pos _) (by positivity)).mpr
          (Real.rpow_le_rpow (by positivity) h2k_le (by norm_num))
      have hterm : ENNReal.ofReal (4 * ((2 : ℝ) ^ (k + 1)) ^ (-3 / 2 : ℝ)) ≤
          ∑' j : ℕ, (B_dyad (j + 1) 0).indicator
            (fun _ ↦ ENNReal.ofReal (4 * ((2 : ℝ) ^ (j + 1)) ^ (-3 / 2 : ℝ))) (R x) := by
        have hind_eq := Set.indicator_of_mem hk
          (fun _ ↦ ENNReal.ofReal (4 * ((2 : ℝ) ^ (k + 1)) ^ (-3 / 2 : ℝ)))
        have hle := le_tsum (fun j : ℕ ↦ (B_dyad (j + 1) 0).indicator
          (fun _ ↦ ENNReal.ofReal (4 * ((2 : ℝ) ^ (j + 1)) ^ (-3 / 2 : ℝ))) (R x)) k
        exact hind_eq ▸ hle
      dsimp only [farMajorant]
      refine h1.trans ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrpow_le
        (by norm_num))).trans (hterm.trans le_add_self))
  have hfar_lt_top : (∫⁻ t : ℝ, farMajorant t) < ⊤ := by
    have hm_in : Measurable (fun t : ℝ ↦
        (Set.Ioo (-2 : ℝ) 2).indicator (fun _ ↦ ENNReal.ofReal (10 * S_dyad)) t) :=
      measurable_const.indicator measurableSet_Ioo
    have hm_out : ∀ k : ℕ, Measurable (fun t : ℝ ↦ (B_dyad (k + 1) 0).indicator
        (fun _ ↦ ENNReal.ofReal (4 * ((2 : ℝ) ^ (k + 1)) ^ (-3 / 2 : ℝ))) t) := fun k ↦
      measurable_const.indicator (hB_meas (k + 1) 0)
    have h1_lt : (∫⁻ t : ℝ, (Set.Ioo (-2 : ℝ) 2).indicator
        (fun _ ↦ ENNReal.ofReal (10 * S_dyad)) t) < ⊤ := by
      rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have h2_lt : (∫⁻ t : ℝ, ∑' k : ℕ, (B_dyad (k + 1) 0).indicator
        (fun _ ↦ ENNReal.ofReal (4 * ((2 : ℝ) ^ (k + 1)) ^ (-3 / 2 : ℝ))) t) < ⊤ := by
      rw [lintegral_tsum fun k ↦ (hm_out k).aemeasurable]
      have hterm : ∀ k : ℕ,
          (∫⁻ t : ℝ, (B_dyad (k + 1) 0).indicator
            (fun _ ↦ ENNReal.ofReal (4 * ((2 : ℝ) ^ (k + 1)) ^ (-3 / 2 : ℝ))) t) ≤
            ENNReal.ofReal (16 * (1 / √2 : ℝ) ^ (k + 1)) := by
        intro k
        rw [lintegral_indicator (hB_meas (k + 1) 0), setLIntegral_const]
        refine (mul_le_mul_right (hB_vol (k + 1) 0) _).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpow_eq : ((2 : ℝ) ^ (k + 1)) ^ (-3 / 2 : ℝ) * (2 : ℝ) ^ (k + 1) =
            (1 / √2 : ℝ) ^ (k + 1) := by
          have hk_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := pow_pos zero_lt_two (k + 1)
          rw [show (-3 / 2 : ℝ) = -(1 + 1 / 2) by norm_num, Real.rpow_neg hk_pos.le,
            Real.rpow_add hk_pos, Real.rpow_one]
          have hsqrt_eq : ((2 : ℝ) ^ (k + 1)) ^ (1 / 2 : ℝ) = (√2) ^ (k + 1) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ (k + 1),
              ← Real.rpow_natCast _ (k + 1), ← Real.rpow_mul zero_le_two,
              mul_comm ((k + 1 : ℕ) : ℝ) (1 / 2), Real.rpow_mul zero_le_two, Real.rpow_natCast]
          rw [hsqrt_eq, one_div, inv_pow]
          field_simp [hk_pos.ne']
        have hstep1 : (4 * ((2 : ℝ) ^ (k + 1)) ^ (-3 / 2 : ℝ)) * (2 * (2 : ℝ) ^ ((k + 1) + 1)) =
            16 * (((2 : ℝ) ^ (k + 1)) ^ (-3 / 2 : ℝ) * (2 : ℝ) ^ (k + 1)) := by
          rw [pow_succ' (2 : ℝ) (k + 1)]; ring
        rw [hstep1, hpow_eq]
      have hsumm : Summable (fun k : ℕ ↦ 16 * (1 / √2 : ℝ) ^ (k + 1)) :=
        ((summable_nat_add_iff 1).mpr h_dyad_sum).mul_left 16
      refine (tsum_le_tsum hterm).trans_lt ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsumm]
      exact ENNReal.ofReal_lt_top
    rw [lintegral_add_left hm_in]
    exact ENNReal.add_lt_top.mpr ⟨h1_lt, h2_lt⟩
  have hu_semi_lt : fracSobolevDotSeminorm (1 / 2) 1 1 μ u < ⊤ := by
    rw [fracSobolevDotSeminorm_def, lpQuasiNorm_def, div_one, ENNReal.rpow_one]
    have h1 : ∫⁻ x, fracSobolevGradient (1 / 2) 1 μ u x ^ (1 : ℝ) ∂μ ≤
        ∫⁻ x : NullMeasurableSpace ℝ volume, farMajorant (R x) ∂μ :=
      lintegral_mono hgrad_le_far
    erw [lintegral_completion_real hfar_meas] at h1
    exact h1.trans_lt hfar_lt_top
  have hu_dot : MemDotFracSobolev (1 / 2) 1 1 μ u := ⟨huL0, hu_semi_lt⟩
  obtain ⟨c, hmed, hO⟩ :=
    exists_codimHausdorffContent_thin_hasLimitAtInfinityOutside_of_memDotFracSobolev hstand hσ
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) zero_lt_one one_pos
      (by norm_num : (1 / 2 : ℝ) * 1 < 1) hu_dot hu_qc
  have hu_lp : InLp 1 μ u := by
    refine ⟨huL0, ?_⟩
    rw [lpQuasiNorm_lt_top_iff zero_lt_one]
    have hpt_u : ∀ x : NullMeasurableSpace ℝ volume, (u x).abs ^ (1 : ℝ) ≤
        (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) (R x) := by
      intro x
      rw [ENNReal.rpow_one]
      change ((f (R x) : EReal)).abs ≤ _
      rw [EReal.abs_def]
      by_cases hx : R x ∈ Set.Icc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hx, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_of_nonneg (hf_bnd (R x)).1]
        exact (hf_bnd (R x)).2
      · rw [Set.indicator_of_notMem hx]
        have hfx0 : f (R x) = 0 := by
          refine hf_zero (R x) ?_
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
          rcases hx with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; exact h.le
        simp [hfx0]
    have h_ind_meas : Measurable (fun t : ℝ ↦
        (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) t) :=
      measurable_const.indicator measurableSet_Icc
    refine (lintegral_mono hpt_u).trans_lt ?_
    erw [lintegral_completion_real h_ind_meas]
    rw [lintegral_indicator measurableSet_Icc,
      setLIntegral_one, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hc0 : c = 0 := tendsto_nhds_unique (hmed O)
    (tendsto_median_annulus_zero_of_inLp hstand zero_lt_one hu_lp O)
  obtain ⟨E, hE_haus, hE_lim⟩ := hO O
  rw [hc0] at hE_lim
  refine ⟨u, E, hu_dot, hu_qc, hE_haus (by norm_num) (by norm_num), hE_lim, fun N ↦ ?_⟩
  by_contra! hle
  obtain ⟨j₀, hj₀⟩ := pow_unbounded_of_one_lt (N : ℝ) one_lt_two
  have hcov : ∀ j : ℕ, j₀ ≤ j → annulus 2 O ((2 : ℝ) ^ j) ⊆ E := fun j hj x hx ↦ by
    by_contra hxE
    have hx_le := hle x hxE
    have hpow_le : (2 : ℝ) ^ j₀ ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ one_le_two hj
    rw [mem_annulus_iff] at hx
    linarith
  have hlower : ∀ m : ℕ, j₀ ≤ m → ENNReal.ofReal (1 / 2 : ℝ) ≤
      codimHausdorffContent (ENNReal.ofReal ((2 : ℝ) ^ (m + 1))) ((1 / 2) * 1 - 1 / 4) μ
        (E ∩ annulus 2 O ((2 : ℝ) ^ m)) / ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * (1 / 4))) := by
    intro m hm
    let A := annulus 2 O ((2 : ℝ) ^ m)
    have hEA : E ∩ A = A := Set.inter_eq_right.mpr (hcov m hm)
    rw [hEA]
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos zero_lt_two m
    have hA_ge : ENNReal.ofReal (2 * (2 : ℝ) ^ m) ≤ μ A := by
      have hcomp := hstand.annulus_ball_comparison O h2m_pos
      have hball : μ (Metric.ball O (2 * (2 : ℝ) ^ m)) = ENNReal.ofReal (2 * (2 * (2 : ℝ) ^ m)) :=
        volume_completion_ball_real O
      have hcR : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2 : ℝ) = ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
      refine (le_trans ?_ hcomp.1)
      rw [hball, hcR, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal (by linarith)
    have hcontent_ge : ENNReal.ofReal (1 / 2 * (2 : ℝ) ^ ((m : ℝ) * (1 / 4))) ≤
        codimHausdorffContent (ENNReal.ofReal ((2 : ℝ) ^ (m + 1))) ((1 / 2) * 1 - 1 / 4) μ A := by
      rw [codimHausdorffContent_def]
      refine le_sInf ?_
      rintro _ ⟨S, cx, cr, hcr, hScov, rfl⟩
      have hle_sum : μ A ≤ ∑' i : S, μ (Metric.ball (cx i) (cr i)) :=
        (measure_mono hScov).trans (measure_iUnion_le _)
      have hball_cr : ∀ i : S, μ (Metric.ball (cx i) (cr i)) = ENNReal.ofReal (2 * cr i) := fun i ↦
        volume_completion_ball_real (cx i)
      have hterm_ge : ∀ i : S,
          ENNReal.ofReal (2 * cr i) ≤
            ENNReal.ofReal ((2 : ℝ) ^ ((m + 1) * (1 / 4 : ℝ))) *
              (μ (Metric.ball (cx i) (cr i)) /
                ENNReal.ofReal (cr i ^ ((1 / 2 : ℝ) * 1 - 1 / 4))) := fun i ↦ by
        have hcr0 : 0 < cr i := (hcr i).1
        have hcr_le : cr i ≤ (2 : ℝ) ^ (m + 1) :=
          (ENNReal.ofReal_le_ofReal_iff (pow_nonneg zero_le_two _)).mp (hcr i).2
        have hpow_le : cr i ^ ((1 / 2 : ℝ) * 1 - 1 / 4) ≤ ((2 : ℝ) ^ (m + 1)) ^ (1 / 4 : ℝ) := by
          rw [show (1 / 2 : ℝ) * 1 - 1 / 4 = (1 / 4 : ℝ) by norm_num]
          exact Real.rpow_le_rpow hcr0.le hcr_le (by norm_num)
        have hpow_eq : ((2 : ℝ) ^ (m + 1)) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ ((m + 1 : ℝ) * (1 / 4)) := by
          rw [← Real.rpow_natCast _ (m + 1), ← Real.rpow_mul zero_le_two, Nat.cast_add,
            Nat.cast_one]
        have hden_pos : 0 < cr i ^ ((1 / 2 : ℝ) * 1 - 1 / 4) :=
          Real.rpow_pos_of_pos hcr0 _
        have h1_le : (1 : ℝ) ≤
            (2 : ℝ) ^ ((m + 1 : ℝ) * (1 / 4)) / cr i ^ ((1 / 2 : ℝ) * 1 - 1 / 4) := by
          rw [one_le_div hden_pos, ← hpow_eq]
          exact hpow_le
        have h1_enn : (1 : ℝ≥0∞) ≤
            ENNReal.ofReal ((2 : ℝ) ^ ((m + 1) * (1 / 4 : ℝ))) /
              ENNReal.ofReal (cr i ^ ((1 / 2 : ℝ) * 1 - 1 / 4)) := by
          rw [← ENNReal.ofReal_div_of_pos hden_pos, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal h1_le
        calc ENNReal.ofReal (2 * cr i)
            ≤ ENNReal.ofReal (2 * cr i) *
                (ENNReal.ofReal ((2 : ℝ) ^ ((m + 1) * (1 / 4 : ℝ))) /
                  ENNReal.ofReal (cr i ^ ((1 / 2 : ℝ) * 1 - 1 / 4))) :=
              le_mul_of_one_le_right' h1_enn
          _ = ENNReal.ofReal ((2 : ℝ) ^ ((m + 1) * (1 / 4 : ℝ))) *
                (μ (Metric.ball (cx i) (cr i)) /
                  ENNReal.ofReal (cr i ^ ((1 / 2 : ℝ) * 1 - 1 / 4))) := by
              rw [hball_cr i, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
              ac_rfl
      have hmul_sum : μ A ≤ ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 / 4 : ℝ))) *
          ∑' i : S, μ (Metric.ball (cx i) (cr i)) /
            ENNReal.ofReal (cr i ^ ((1 / 2 : ℝ) * 1 - 1 / 4)) := by
        calc μ A ≤ ∑' i : S, μ (Metric.ball (cx i) (cr i)) := hle_sum
          _ = ∑' i : S, ENNReal.ofReal (2 * cr i) := tsum_congr hball_cr
          _ ≤ ∑' i : S, ENNReal.ofReal ((2 : ℝ) ^ ((m + 1 : ℝ) * (1 / 4))) *
                (μ (Metric.ball (cx i) (cr i)) /
                  ENNReal.ofReal (cr i ^ ((1 / 2 : ℝ) * 1 - 1 / 4))) := tsum_le_tsum hterm_ge
          _ = ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 / 4 : ℝ))) *
                ∑' i : S, μ (Metric.ball (cx i) (cr i)) /
                  ENNReal.ofReal (cr i ^ ((1 / 2 : ℝ) * 1 - 1 / 4)) := by
              rw [ENNReal.tsum_mul_left]; push_cast; rfl
      have hP_pos : (0 : ℝ) < (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 / 4 : ℝ)) :=
        Real.rpow_pos_of_pos zero_lt_two _
      have hP_ne0 : ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 / 4 : ℝ))) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr hP_pos).ne'
      have hdiv_le : μ A / ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 / 4 : ℝ))) ≤
          ∑' i : S, μ (Metric.ball (cx i) (cr i)) /
            ENNReal.ofReal (cr i ^ ((1 / 2 : ℝ) * 1 - 1 / 4)) :=
        (ENNReal.div_le_iff_le_mul (Or.inl hP_ne0) (Or.inl ENNReal.ofReal_ne_top)).mpr
          (hmul_sum.trans_eq (mul_comm _ _))
      refine le_trans ?_ ((ENNReal.div_le_div_right hA_ge _).trans hdiv_le)
      rw [← ENNReal.ofReal_div_of_pos hP_pos]
      refine ENNReal.ofReal_le_ofReal ?_
      have h_c : (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        have h1 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 :=
          (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (Real.rpow_one 2)
        linarith
      rw [le_div_iff₀ hP_pos, ← Real.rpow_natCast (2 : ℝ) m, Nat.cast_add, Nat.cast_one, add_mul,
        one_mul, Real.rpow_add zero_lt_two]
      have hm_eq : (2 : ℝ) ^ ((m : ℝ) * (1 / 4 : ℝ)) * (2 : ℝ) ^ ((m : ℝ) * (1 / 4 : ℝ)) =
          (2 : ℝ) ^ ((m : ℝ) * (1 / 2 : ℝ)) := by
        rw [← Real.rpow_add zero_lt_two]; congr 1; ring
      have hm_le : (2 : ℝ) ^ ((m : ℝ) * (1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (m : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [Nat.cast_nonneg (α := ℝ) m])
      calc 1 / 2 * (2 : ℝ) ^ ((m : ℝ) * (1 / 4 : ℝ)) *
            ((2 : ℝ) ^ ((m : ℝ) * (1 / 4 : ℝ)) * (2 : ℝ) ^ (1 / 4 : ℝ))
          = (1 / 2 * (2 : ℝ) ^ (1 / 4 : ℝ)) * (2 : ℝ) ^ ((m : ℝ) * (1 / 2 : ℝ)) := by
            rw [← hm_eq]; ring
        _ ≤ 2 * (2 : ℝ) ^ (m : ℝ) := mul_le_mul h_c hm_le (by positivity) zero_le_two
    have hm_pos : (0 : ℝ) < (2 : ℝ) ^ ((m : ℝ) * (1 / 4 : ℝ)) := Real.rpow_pos_of_pos zero_lt_two _
    have hm_ne0 : ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * (1 / 4 : ℝ))) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hm_pos).ne'
    refine (ENNReal.le_div_iff_mul_le (Or.inl hm_ne0) (Or.inl ENNReal.ofReal_ne_top)).mpr ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact hcontent_ge
  have htail := hE_haus (α := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨M, hM⟩ := (ENNReal.tendsto_atTop_zero.mp htail) (ENNReal.ofReal (1 / 4))
    (ENNReal.ofReal_pos.mpr (by norm_num))
  let m : ℕ := max M j₀
  have hmM : M ≤ m := le_max_left M j₀
  have hmj₀ : j₀ ≤ m := le_max_right M j₀
  let termSeq : ℕ → ℝ≥0∞ := fun j ↦
    if m ≤ j then
      codimHausdorffContent (ENNReal.ofReal ((2 : ℝ) ^ (j + 1))) ((1 / 2) * 1 - 1 / 4) μ
        (E ∩ annulus 2 O ((2 : ℝ) ^ j)) / ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (1 / 4)))
    else 0
  have hsum_ge : ENNReal.ofReal (1 / 2 : ℝ) ≤ ∑' j : ℕ, termSeq j := by
    refine (hlower m hmj₀).trans ?_
    have hterm := le_tsum termSeq m
    simpa only [termSeq, le_rfl, ↓reduceIte] using hterm
  have hlt : (∑' j : ℕ, termSeq j) < ENNReal.ofReal (1 / 2 : ℝ) :=
    lt_of_le_of_lt (hM m hmM)
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 2)).mpr (by norm_num))
  exact absurd (hsum_ge.trans_lt hlt) (lt_irrefl _)

end NonVacuity

end

end Papers.arxiv_2506_05037
