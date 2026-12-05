/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Thanh Tung, Le Xuan Truong, Tan Duc
   Do, Nguyen Ngoc Trong, "Blow-up and blow-up-time estimates for a singular pseudo-parabolic
   equation with a space-time variable exponent", arXiv:2506.04498 (v3),
   https://arxiv.org/abs/2506.04498. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04498.UpperBoundsNeg

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Singular Pseudo-Parabolic Equation: Positive-Energy Blow-Up Upper Bound

Formalization of Theorem 1.4 of Section 3 of
`arXiv:2506.04498v3`:
- Theorem 1.4: blow-up time upper bound for nonnegative initial
  modified energy $0 \le C_1 E(u_0, 0) < L(0)$
  (`Papers.arxiv_2506_04498.blowup_upper_bound_pos_energy`).

## Main declarations

- `Papers.arxiv_2506_04498.posEnergyC1`
- `Papers.arxiv_2506_04498.posEnergyC1_def`
- `Papers.arxiv_2506_04498.posEnergyC1_pos`
- `Papers.arxiv_2506_04498.blowup_upper_bound_pos_energy`

## Source correspondence

- `manuscript_v1.3.tex` (`arXiv:2506.04498v3`),
  Section 3:
  - Theorem 1.4: `posEnergyC1`, `blowup_upper_bound_pos_energy`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_04498

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

private def gradOp' {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    W1p0 volume Ω 2 →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  (W1p.gradientL (p := 2)).comp (Submodule.subtypeL _)

private lemma coeff_nonneg_and_le_kInf' {k : ℝ → ℝ} {kInf : ℝ}
    (hk : IsAdmissibleCoeff k kInf) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ k t ∧ k t ≤ kInf := by
  obtain ⟨hk_diff, _, hk0, hk_deriv, hk_tend⟩ := hk
  have hmono : MonotoneOn k (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs ↦ (hk_diff s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hk_diff s (interior_subset hs)).differentiableWithinAt)
      (fun s hs ↦ hk_deriv s (interior_subset hs))
  refine ⟨by linarith [hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht], ?_⟩
  refine ge_of_tendsto hk_tend ?_
  filter_upwards [eventually_ge_atTop t] with s hs
  exact hmono (mem_Ici.mpr ht) (mem_Ici.mpr (ht.trans hs)) hs

/-- Threshold constant $C_1 = \frac{p^-(1 + H_n)}{p^- - 2}$ in Theorem 1.4. -/
def posEnergyC1 (n : ℕ) (pMin : ℝ) : ℝ :=
  pMin * (hardyConst n + 1) / (pMin - 2)

/-- Definitional unfolding of `posEnergyC1`. -/
lemma posEnergyC1_def (n : ℕ) (pMin : ℝ) :
    posEnergyC1 n pMin = pMin * (hardyConst n + 1) / (pMin - 2) := rfl

/-- Positivity of `posEnergyC1 n pMin` for $n \ge 3$ and $p^- > 2$. -/
lemma posEnergyC1_pos {n : ℕ} (hn : 3 ≤ n) {pMin : ℝ} (hpMin2 : 2 < pMin) :
    0 < posEnergyC1 n pMin := by
  have := hardyConst_pos hn
  rw [posEnergyC1_def]
  exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)

private lemma abs_integral_le_sqrt_mul_sqrt {f a b : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hf : IntervalIntegrable f volume 0 h)
    (ha : IntervalIntegrable a volume 0 h)
    (hb : IntervalIntegrable b volume 0 h)
    (ha_nn : ∀ s ∈ Icc 0 h, 0 ≤ a s)
    (hb_nn : ∀ s ∈ Icc 0 h, 0 ≤ b s)
    (hcs : ∀ s ∈ Icc 0 h, (f s) ^ 2 ≤ a s * b s) :
    |∫ s in (0 : ℝ)..h, f s| ≤
      Real.sqrt (∫ s in (0 : ℝ)..h, a s) * Real.sqrt (∫ s in (0 : ℝ)..h, b s) := by
  have hA_nn : 0 ≤ ∫ s in (0 : ℝ)..h, a s :=
    intervalIntegral.integral_nonneg hh ha_nn
  have hB_nn : 0 ≤ ∫ s in (0 : ℝ)..h, b s :=
    intervalIntegral.integral_nonneg hh hb_nn
  have hsq_bound : ∀ t_eps : ℝ, 0 < t_eps →
      |∫ s in (0 : ℝ)..h, f s| ≤
        (1 / (2 * t_eps)) * (∫ s in (0 : ℝ)..h, a s) +
          (t_eps / 2) * (∫ s in (0 : ℝ)..h, b s) := by
    intro t_eps ht_eps
    have hpt : ∀ s ∈ Icc 0 h, |f s| ≤ (1 / (2 * t_eps)) * a s + (t_eps / 2) * b s := by
      intro s hs
      have h1 := hcs s hs
      have has := ha_nn s hs
      have hbs := hb_nn s hs
      have h2 : (|f s|) ^ 2 ≤ ((1 / (2 * t_eps)) * a s + (t_eps / 2) * b s) ^ 2 := by
        rw [sq_abs]
        have : 0 ≤ ((1 / (2 * t_eps)) * a s - (t_eps / 2) * b s) ^ 2 := sq_nonneg _
        have : ((1 / (2 * t_eps)) * a s + (t_eps / 2) * b s) ^ 2 - a s * b s =
            ((1 / (2 * t_eps)) * a s - (t_eps / 2) * b s) ^ 2 := by field_simp; ring
        linarith
      have h_rhs_nn : 0 ≤ (1 / (2 * t_eps)) * a s + (t_eps / 2) * b s := by positivity
      nlinarith [abs_nonneg (f s)]
    calc |∫ s in (0 : ℝ)..h, f s|
        ≤ ∫ s in (0 : ℝ)..h, |f s| :=
          intervalIntegral.abs_integral_le_integral_abs hh
      _ ≤ ∫ s in (0 : ℝ)..h, ((1 / (2 * t_eps)) * a s + (t_eps / 2) * b s) :=
          intervalIntegral.integral_mono_on hh hf.abs
            ((ha.const_mul _).add (hb.const_mul _)) hpt
      _ = (1 / (2 * t_eps)) * (∫ s in (0 : ℝ)..h, a s) +
            (t_eps / 2) * (∫ s in (0 : ℝ)..h, b s) := by
          rw [intervalIntegral.integral_add (ha.const_mul _) (hb.const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  let A_i : ℝ := ∫ s in (0 : ℝ)..h, a s
  let B_i : ℝ := ∫ s in (0 : ℝ)..h, b s
  rcases hB_nn.eq_or_lt with hB0 | hB_pos
  · rw [← hB0, Real.sqrt_zero, mul_zero]
    by_contra hpos_abs
    push Not at hpos_abs
    have h1 := hsq_bound ((A_i + 1) / |∫ s in (0 : ℝ)..h, f s|)
      (div_pos (by linarith) hpos_abs)
    rw [← hB0, mul_zero, add_zero] at h1
    have h2 : (1 / (2 * ((A_i + 1) / |∫ s in (0 : ℝ)..h, f s|))) * A_i <
        |∫ s in (0 : ℝ)..h, f s| := by
      have : 1 / (2 * ((A_i + 1) / |∫ s in (0 : ℝ)..h, f s|)) * A_i =
          |∫ s in (0 : ℝ)..h, f s| * (A_i / (2 * (A_i + 1))) := by field_simp
      rw [this]
      have hfrac_lt : A_i / (2 * (A_i + 1)) < 1 :=
        (div_lt_one (by linarith : 0 < 2 * (A_i + 1))).mpr (by linarith)
      nlinarith
    linarith
  · rcases hA_nn.eq_or_lt with hA0 | hA_pos
    · rw [← hA0, Real.sqrt_zero, zero_mul]
      by_contra hpos_abs
      push Not at hpos_abs
      have h1 := hsq_bound (|∫ s in (0 : ℝ)..h, f s| / B_i) (div_pos hpos_abs hB_pos)
      rw [← hA0, mul_zero, zero_add] at h1
      have : |∫ s in (0 : ℝ)..h, f s| / B_i / 2 * B_i =
          |∫ s in (0 : ℝ)..h, f s| / 2 := by
        have hne : B_i ≠ 0 := hB_pos.ne'
        field_simp
      linarith
    · have h1 := hsq_bound (Real.sqrt A_i / Real.sqrt B_i)
        (div_pos (Real.sqrt_pos.mpr hA_pos) (Real.sqrt_pos.mpr hB_pos))
      have h_eq_sqrt : (1 / (2 * (Real.sqrt A_i / Real.sqrt B_i))) * A_i +
          ((Real.sqrt A_i / Real.sqrt B_i) / 2) * B_i =
          Real.sqrt A_i * Real.sqrt B_i := by
        have hsqA : Real.sqrt A_i ^ 2 = A_i := Real.sq_sqrt hA_pos.le
        have hsqB : Real.sqrt B_i ^ 2 = B_i := Real.sq_sqrt hB_pos.le
        have hneA : Real.sqrt A_i ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
        have hneB : Real.sqrt B_i ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
        calc (1 / (2 * (Real.sqrt A_i / Real.sqrt B_i))) * A_i +
              ((Real.sqrt A_i / Real.sqrt B_i) / 2) * B_i
            = (1 / (2 * (Real.sqrt A_i / Real.sqrt B_i))) * Real.sqrt A_i ^ 2 +
                ((Real.sqrt A_i / Real.sqrt B_i) / 2) * Real.sqrt B_i ^ 2 := by
              rw [hsqA, hsqB]
          _ = Real.sqrt A_i * Real.sqrt B_i := by field_simp; ring
      linarith

private lemma levine_aux_bound_tau_beta {pMin τ β : ℝ} {L L' D : ℝ → ℝ}
    (hpMin2 : 2 < pMin) (hτ : 0 < τ) (hβ : 0 < β)
    (hL0_pos : 0 < L 0)
    (hL_nn : ∀ s ∈ Icc 0 τ, 0 ≤ L s)
    (hD_nn : ∀ s ∈ Icc 0 τ, 0 ≤ D s)
    (hL_contAt : ∀ s ∈ Icc 0 τ, ContinuousAt L s)
    (hL_deriv : ∀ s ∈ Ioo 0 τ, HasDerivAt L (L' s) s)
    (hL'_cont : ContinuousOn L' (Icc 0 τ))
    (hD_cont : ContinuousOn D (Icc 0 τ))
    (hL'_cs : ∀ s ∈ Icc 0 τ, (L' s) ^ 2 ≤ 2 * L s * D s)
    (hL''_conc : ∀ s ∈ Ioo 0 τ,
      2 * pMin * ((∫ r in (0 : ℝ)..s, D r) + β) ≤ 2 * L' s + 2 * β) :
    τ ≤ 8 * L 0 / ((pMin - 2) ^ 2 * β) := by
  have hL_cont : ContinuousOn L (Icc 0 τ) := fun s hs ↦ (hL_contAt s hs).continuousWithinAt
  have h_bound_sigma : ∀ σ > 2 * L 0 / ((pMin - 2) * β),
      τ < 2 * L 0 / ((pMin - 2) * β * σ) * τ + σ / (pMin - 2) := by
    intro σ hσ_gt
    have hσ_pos : 0 < σ := by
      have : 0 < 2 * L 0 / ((pMin - 2) * β) :=
        div_pos (by positivity) (mul_pos (by linarith) hβ)
      linarith
    let L2 : ℝ → ℝ := fun s ↦ 2 * L s
    have hL2_cont : ContinuousOn L2 (Icc 0 τ) := continuousOn_const.mul hL_cont
    let clamp : ℝ → ℝ := fun s ↦ max 0 (min s τ)
    have hclamp_mem : ∀ s, clamp s ∈ Icc 0 τ := fun s ↦
      ⟨le_max_left 0 _, max_le hτ.le (min_le_right s τ)⟩
    have hclamp_eq : ∀ s ∈ Icc 0 τ, clamp s = s := fun s hs ↦ by
      dsimp [clamp]; rw [min_eq_left hs.2, max_eq_right hs.1]
    let L2_ext : ℝ → ℝ := L2 ∘ clamp
    have hL2_ext_cont : Continuous L2_ext :=
      hL2_cont.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
        hclamp_mem
    have hL2_ext_eq : ∀ s ∈ Icc 0 τ, L2_ext s = L2 s := fun s hs ↦ by
      dsimp [L2_ext]; rw [hclamp_eq s hs]
    have hint_ext_eq : ∀ h ∈ Icc 0 τ,
        (∫ s in (0 : ℝ)..h, L2_ext s) = ∫ s in (0 : ℝ)..h, L2 s := by
      intro h hh
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hh.1] at hs
      exact hL2_ext_eq s ⟨hs.1, hs.2.trans hh.2⟩
    let G : ℝ → ℝ := fun h ↦ (∫ s in (0 : ℝ)..h, L2_ext s) + (τ - h) * L2 0 + β * (h + σ) ^ 2
    let G' : ℝ → ℝ := fun h ↦ L2 h - L2 0 + 2 * β * (h + σ)
    let G'' : ℝ → ℝ := fun h ↦ 2 * L' h + 2 * β
    have hG_pos : ∀ h ∈ Icc 0 τ, 0 < G h := by
      intro h hh
      have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..h, 2 * L s :=
        intervalIntegral.integral_nonneg hh.1 fun s hs ↦
          mul_nonneg zero_le_two (hL_nn s ⟨hs.1, hs.2.trans hh.2⟩)
      dsimp [G]
      rw [hint_ext_eq h hh]
      have h1 : 0 ≤ (τ - h) * L2 0 := mul_nonneg (sub_nonneg.mpr hh.2) (by dsimp [L2]; linarith)
      have h2 : 0 < β * (h + σ) ^ 2 := mul_pos hβ (sq_pos_of_pos (by linarith [hh.1, hσ_pos]))
      dsimp [L2] at hint_nn ⊢
      linarith
    have hG_deriv : ∀ h ∈ Icc 0 τ, HasDerivAt G (G' h) h := by
      intro h hh
      have h_int_deriv : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, L2_ext s) (L2 h) h := by
        have hd := intervalIntegral.integral_hasDerivAt_right
          (hL2_ext_cont.intervalIntegrable 0 h)
          hL2_ext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
          hL2_ext_cont.continuousAt
        rwa [hL2_ext_eq h hh] at hd
      have h_lin_deriv : HasDerivAt (fun x ↦ (τ - x) * L2 0 + β * (x + σ) ^ 2)
          (-L2 0 + 2 * β * (h + σ)) h := by
        have d1 : HasDerivAt (fun x ↦ (τ - x) * L2 0) (-L2 0) h := by
          simpa using ((hasDerivAt_const h τ).sub (hasDerivAt_id h)).mul_const (L2 0)
        have d2 : HasDerivAt (fun x ↦ β * (x + σ) ^ 2) (2 * β * (h + σ)) h := by
          have := ((hasDerivAt_id h).add_const σ).pow 2
          simpa [mul_assoc, mul_comm, mul_left_comm] using this.const_mul β
        exact d1.add d2
      have h_sum_deriv : HasDerivAt G (L2 h + (-L2 0 + 2 * β * (h + σ))) h :=
        (h_int_deriv.add h_lin_deriv).congr_of_eventuallyEq
          (.of_forall fun _ ↦ by rw [Pi.add_apply]; dsimp [G]; ring)
      refine h_sum_deriv.congr_deriv ?_
      dsimp [G']; ring
    have hG'_deriv : ∀ h ∈ Ioo 0 τ, HasDerivAt G' (G'' h) h := by
      intro h hh
      have hL2_hd : HasDerivAt L2 (2 * L' h) h := (hL_deriv h hh).const_mul 2
      have d2 : HasDerivAt (fun x ↦ 2 * β * (x + σ)) (2 * β) h := by
        simpa using ((hasDerivAt_id h).add_const σ).const_mul (2 * β)
      exact (hL2_hd.sub_const (L2 0)).add d2
    have hG'_cont : ContinuousOn G' (Icc 0 τ) :=
      (hL2_cont.sub continuousOn_const).add
        (continuousOn_const.mul (continuous_id.add continuous_const).continuousOn)
    have hG''_cont : ContinuousOn G'' (Icc 0 τ) :=
      (continuousOn_const.mul hL'_cont).add continuousOn_const
    let θ : ℝ := (pMin - 2) / 2
    have hθ : 0 < θ := by dsimp [θ]; linarith
    have hconc : ∀ h ∈ Ioo 0 τ, 0 ≤ G'' h * G h - (1 + θ) * (G' h) ^ 2 := by
      intro h hh
      have hh_cc := Ioo_subset_Icc_self hh
      have hsub_h : Icc 0 h ⊆ Icc 0 τ := fun s hs ↦ ⟨hs.1, hs.2.trans hh.2.le⟩
      have hftc_L : ∫ s in (0 : ℝ)..h, L' s = L h - L 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh.1.le
          (hL_cont.mono hsub_h)
          (fun s hs ↦ hL_deriv s ⟨hs.1, lt_trans hs.2 hh.2⟩)
          ((hL'_cont.mono hsub_h).intervalIntegrable_of_Icc hh.1.le)
      have hG'_eq : G' h = 2 * ((∫ s in (0 : ℝ)..h, L' s) + β * (h + σ)) := by
        dsimp [G', L2]; linarith
      have hint_abs := abs_integral_le_sqrt_mul_sqrt hh.1.le
        ((hL'_cont.mono hsub_h).intervalIntegrable_of_Icc hh.1.le)
        ((hL2_cont.mono hsub_h).intervalIntegrable_of_Icc hh.1.le)
        ((hD_cont.mono hsub_h).intervalIntegrable_of_Icc hh.1.le)
        (fun s hs ↦ mul_nonneg zero_le_two (hL_nn s (hsub_h hs)))
        (fun s hs ↦ hD_nn s (hsub_h hs))
        (fun s hs ↦ hL'_cs s (hsub_h hs))
      let S1 : ℝ := Real.sqrt (∫ s in (0 : ℝ)..h, L2 s)
      let S2 : ℝ := Real.sqrt (∫ s in (0 : ℝ)..h, D s)
      have hL2_nn : 0 ≤ ∫ s in (0 : ℝ)..h, L2 s :=
        intervalIntegral.integral_nonneg hh.1.le fun s hs ↦
          mul_nonneg zero_le_two (hL_nn s (hsub_h hs))
      have hD_nn_int : 0 ≤ ∫ s in (0 : ℝ)..h, D s :=
        intervalIntegral.integral_nonneg hh.1.le fun s hs ↦ hD_nn s (hsub_h hs)
      have h_sum_abs : |(∫ s in (0 : ℝ)..h, L' s) + β * (h + σ)| ≤
          S1 * S2 + Real.sqrt β * (h + σ) * Real.sqrt β := by
        have h1 : |(∫ s in (0 : ℝ)..h, L' s) + β * (h + σ)| ≤
            |∫ s in (0 : ℝ)..h, L' s| + β * (h + σ) := by
          have hpos_term : 0 < β * (h + σ) := mul_pos hβ (by linarith [hh.1, hσ_pos])
          calc |(∫ s in (0 : ℝ)..h, L' s) + β * (h + σ)|
              ≤ |∫ s in (0 : ℝ)..h, L' s| + |β * (h + σ)| := abs_add_le _ _
            _ = |∫ s in (0 : ℝ)..h, L' s| + β * (h + σ) := by rw [abs_of_pos hpos_term]
        have h2 : Real.sqrt β * (h + σ) * Real.sqrt β = β * (h + σ) := by
          calc Real.sqrt β * (h + σ) * Real.sqrt β
              = (Real.sqrt β ^ 2) * (h + σ) := by ring
            _ = β * (h + σ) := by rw [Real.sq_sqrt hβ.le]
        linarith
      have h_alg_cs : (S1 * S2 + Real.sqrt β * (h + σ) * Real.sqrt β) ^ 2 ≤
          (S1 ^ 2 + (Real.sqrt β * (h + σ)) ^ 2) * (S2 ^ 2 + Real.sqrt β ^ 2) := by
        nlinarith [sq_nonneg (S1 * Real.sqrt β - Real.sqrt β * (h + σ) * S2)]
      have h_left_le : S1 ^ 2 + (Real.sqrt β * (h + σ)) ^ 2 ≤ G h := by
        rw [Real.sq_sqrt hL2_nn, mul_pow, Real.sq_sqrt hβ.le]
        dsimp [G]
        rw [hint_ext_eq h hh_cc]
        have h1 : 0 ≤ (τ - h) * L2 0 :=
          mul_nonneg (sub_nonneg.mpr hh.2.le) (by dsimp [L2]; linarith)
        linarith
      have h_right_eq : S2 ^ 2 + Real.sqrt β ^ 2 = (∫ s in (0 : ℝ)..h, D s) + β := by
        rw [Real.sq_sqrt hD_nn_int, Real.sq_sqrt hβ.le]
      have h_cs_int : ((∫ s in (0 : ℝ)..h, L' s) + β * (h + σ)) ^ 2 ≤
          G h * ((∫ s in (0 : ℝ)..h, D s) + β) := by
        calc ((∫ s in (0 : ℝ)..h, L' s) + β * (h + σ)) ^ 2
            = |(∫ s in (0 : ℝ)..h, L' s) + β * (h + σ)| ^ 2 := (sq_abs _).symm
          _ ≤ (S1 * S2 + Real.sqrt β * (h + σ) * Real.sqrt β) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) h_sum_abs 2
          _ ≤ (S1 ^ 2 + (Real.sqrt β * (h + σ)) ^ 2) * (S2 ^ 2 + Real.sqrt β ^ 2) := h_alg_cs
          _ ≤ G h * ((∫ s in (0 : ℝ)..h, D s) + β) := by
              rw [h_right_eq]
              exact mul_le_mul_of_nonneg_right h_left_le (by linarith)
      have h_theta_id : (1 + θ) * (G' h) ^ 2 =
          2 * pMin * ((∫ s in (0 : ℝ)..h, L' s) + β * (h + σ)) ^ 2 := by
        rw [hG'_eq]; dsimp [θ]; ring
      have hGh_pos := hG_pos h hh_cc
      have hG''_ge : 2 * pMin * ((∫ s in (0 : ℝ)..h, D s) + β) ≤ G'' h := hL''_conc h hh
      nlinarith
    have hG0_pos : 0 < G 0 := hG_pos 0 ⟨le_rfl, hτ.le⟩
    have hG'0_pos : 0 < G' 0 := by
      dsimp [G']; linarith [mul_pos hβ hσ_pos]
    have hlev := levine_concavity_bound hθ hτ hG0_pos hG'0_pos
      hG_pos hG_deriv hG'_deriv hG'_cont hG''_cont hconc
    have hG0_val : G 0 = τ * (2 * L 0) + β * σ ^ 2 := by
      dsimp [G, L2]; simp
    have hG'0_val : G' 0 = 2 * β * σ := by
      dsimp [G']; ring
    rw [hG0_val, hG'0_val] at hlev
    dsimp [θ] at hlev
    have h_rhs_eq : (τ * (2 * L 0) + β * σ ^ 2) / ((pMin - 2) / 2 * (2 * β * σ)) =
        2 * L 0 / ((pMin - 2) * β * σ) * τ + σ / (pMin - 2) := by
      have hp2 : pMin - 2 ≠ 0 := by linarith
      have hβ0 : β ≠ 0 := hβ.ne'
      have hσ0 : σ ≠ 0 := hσ_pos.ne'
      field_simp
    rwa [h_rhs_eq] at hlev
  let σ₀ : ℝ := 4 * L 0 / ((pMin - 2) * β)
  have hσ₀_gt : σ₀ > 2 * L 0 / ((pMin - 2) * β) := by
    dsimp [σ₀]
    exact div_lt_div_of_pos_right (by linarith) (mul_pos (by linarith) hβ)
  have h1 := h_bound_sigma σ₀ hσ₀_gt
  have h_half : 2 * L 0 / ((pMin - 2) * β * σ₀) = 1 / 2 := by
    dsimp [σ₀]
    have hp2 : pMin - 2 ≠ 0 := by linarith
    have hβ0 : β ≠ 0 := hβ.ne'
    have hL00 : L 0 ≠ 0 := hL0_pos.ne'
    field_simp; norm_num
  rw [h_half] at h1
  have h_sigma_val : σ₀ / (pMin - 2) = 4 * L 0 / ((pMin - 2) ^ 2 * β) := by
    dsimp [σ₀]; field_simp
  rw [h_sigma_val] at h1
  have h_two : 8 * L 0 / ((pMin - 2) ^ 2 * β) = 2 * (4 * L 0 / ((pMin - 2) ^ 2 * β)) := by ring
  linarith

private lemma posEnergy_concavity {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u u_t : ℝ → W1p0 volume Ω 2} {Tstar : ℝ}
    (hu : IsWeakSolution Ω p k u₀ u u_t Tstar)
    (hL_ge : ∀ t ∈ Ico 0 Tstar, normEnergyFunctional hn u₀ ≤ normEnergyFunctional hn (u t))
    {L K L' D : ℝ → ℝ}
    (hL_eq : ∀ t, L t = normEnergyFunctional hn (u t))
    (hK_eq : ∀ t, K t = -modifiedEnergy p k kInf (u t) t)
    (hL'_eq : ∀ t, L' t =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (W1p.value (u t : W1p volume Ω 2) x * W1p.value (u_t t : W1p volume Ω 2) x) / ‖x‖ ^ 2) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient (u t : W1p volume Ω 2) x, W1p.gradient (u_t t : W1p volume Ω 2) x⟫_ℝ))
    (hD_eq : ∀ s, D s =
      ‖hardyL hn Ω (u_t s)‖ ^ 2 +
        ‖W1p.gradient (u_t s : W1p volume Ω 2)‖ ^ 2)
    {τ : ℝ} (hτ : τ ∈ Ioo 0 Tstar)
    {β : ℝ} (hβ : β ∈ Ioo 0 (pMin / ((pMin - 1) * posEnergyC1 n pMin) *
      (normEnergyFunctional hn u₀ - posEnergyC1 n pMin * modifiedEnergy p k kInf u₀ 0))) :
    ∀ h ∈ Ioo 0 τ, 2 * pMin * ((∫ s in (0 : ℝ)..h, D s) + β) ≤ 2 * L' h + 2 * β := by
  have hpMin2 : 2 < pMin := hp.1
  have hu0_eq : u 0 = u₀ := hu.2.1
  have hHn_pos : 0 < hardyConst n := hardyConst_pos hn
  have hC1_pos : 0 < posEnergyC1 n pMin := posEnergyC1_pos hn hpMin2
  let C₁ : ℝ := posEnergyC1 n pMin
  have hsub : Icc 0 τ ⊆ Ico 0 Tstar := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hτ.2⟩
  let M₀ : ℝ := L 0 + C₁ * K 0
  have hD_cont : ContinuousOn D (Icc 0 τ) := by
    have hd1 : ContinuousOn (fun s ↦ ‖hardyL hn Ω (u_t s)‖ ^ 2) (Icc 0 τ) :=
      ((hardyL hn Ω).continuous.comp_continuousOn (hu.2.2.2.1.mono hsub)).norm.pow 2
    have hd2 : ContinuousOn (fun s ↦ ‖gradOp' Ω (u_t s)‖ ^ 2) (Icc 0 τ) :=
      ((gradOp' Ω).continuous.comp_continuousOn (hu.2.2.2.1.mono hsub)).norm.pow 2
    refine (hd1.add hd2).congr fun s _ ↦ ?_
    rw [hD_eq]
    simp [gradOp', W1p.gradientL_apply]
  obtain ⟨K', hK'_within, hK'_cont, hK'_ge⟩ :=
    negModifiedEnergy_hasDerivWithinAt_ge hn hΩ hp hk hu
  intro h hh
  have hh_sub := hsub (Ioo_subset_Icc_self hh)
  have h_K_dissip : (∫ s in (0 : ℝ)..h, D s) ≤ K h - K 0 := by
    have hs_sub : Icc 0 h ⊆ Ico 0 Tstar := fun s hs ↦ hsub ⟨hs.1, hs.2.trans hh.2.le⟩
    have h_int_D : IntervalIntegrable D volume 0 h :=
      ContinuousOn.intervalIntegrable (μ := volume)
        (by rw [uIcc_of_le hh.1.le]; exact hD_cont.mono (Icc_subset_Icc_right hh.2.le))
    have h_int_K' : IntervalIntegrable K' volume 0 h :=
      ContinuousOn.intervalIntegrable (μ := volume)
        (by rw [uIcc_of_le hh.1.le]; exact hK'_cont.mono hs_sub)
    have hK_cont_h : ContinuousOn K (Icc 0 h) := by
      rw [funext hK_eq]
      exact fun s hs ↦ (hK'_within s (hs_sub hs)).continuousWithinAt.mono Icc_subset_Ici_self
    have hK_deriv_h : ∀ s ∈ Ioo 0 h, HasDerivAt K (K' s) s := by
      intro s hs
      rw [funext hK_eq]
      exact (hK'_within s ⟨hs.1.le, lt_trans hs.2 hh_sub.2⟩).hasDerivAt (Ici_mem_nhds hs.1)
    have hftc_K : ∫ s in (0 : ℝ)..h, K' s = K h - K 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh.1.le hK_cont_h hK_deriv_h h_int_K'
    have hmono_int := intervalIntegral.integral_mono_on hh.1.le h_int_D h_int_K' fun s hs ↦ by
      rw [hD_eq]; exact hK'_ge s (hs_sub hs)
    linarith
  have hkInf0 : 0 ≤ kInf := by
    have := coeff_nonneg_and_le_kInf' hk le_rfl; linarith
  have h_energy_h : -energyFunctional p k (u h) h ≥
      -modifiedEnergy p k kInf u₀ 0 + (∫ s in (0 : ℝ)..h, D s) := by
    have hKh_val : K h = -modifiedEnergy p k kInf (u h) h := hK_eq h
    have hK0_val : K 0 = -modifiedEnergy p k kInf u₀ 0 := by rw [hK_eq, hu0_eq]
    rw [hKh_val, hK0_val] at h_K_dissip
    rw [modifiedEnergy_def] at h_K_dissip
    have hint_h_nn : 0 ≤ kInf * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), 1 / p x h := by
      refine mul_nonneg hkInf0 (setIntegral_nonneg Ω.isOpen.measurableSet fun x hx ↦ ?_)
      have : 2 < p x h := by linarith [(hp.2.2.2.1 x (subset_closure hx) h hh.1.le).1]
      positivity
    linarith
  have h_L'h := normEnergyFunctional_deriv_ge_sub_energy hn hp hk hu hh_sub
  rw [← hL'_eq h] at h_L'h
  let H_h : ℝ := ‖hardyL hn Ω (u h)‖ ^ 2
  let G_h : ℝ := ‖W1p.gradient (u h : W1p volume Ω 2)‖ ^ 2
  have h_hardy_h : H_h ≤ hardyConst n * G_h := norm_hardyL_sq_le hn (u h)
  have hL_eq_HG : L h = (1 / 2) * (H_h + G_h) := by
    rw [hL_eq, normEnergyFunctional_def]
  have hIgrad_eq : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient (u h : W1p volume Ω 2) x‖ ^ 2) = G_h :=
    W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (u := (u h : W1p volume Ω 2))
  have hL_le_h : L h ≤ ((hardyConst n + 1) / 2) * G_h := by linarith
  have h_id_C1 : ((pMin - 2) / (hardyConst n + 1)) * C₁ = pMin := by
    dsimp [C₁]; rw [posEnergyC1_def]; field_simp
  have h_id2 : ((pMin - 2) / (hardyConst n + 1)) * (((hardyConst n + 1) / 2) * G_h) =
      ((pMin - 2) / 2) * G_h := by field_simp
  have h_step1 : ((pMin - 2) / (hardyConst n + 1)) * L h ≤
      ((pMin - 2) / 2) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (u h : W1p volume Ω 2) x‖ ^ 2 := by
    rw [hIgrad_eq, ← h_id2]
    exact mul_le_mul_of_nonneg_left hL_le_h (by positivity)
  have hLh_ge : L 0 ≤ L h := by rw [hL_eq, hL_eq, hu0_eq]; exact hL_ge h hh_sub
  have hM₀_eq : M₀ / C₁ = (1 / C₁) * L 0 - modifiedEnergy p k kInf u₀ 0 := by
    have hC10 : C₁ ≠ 0 := hC1_pos.ne'
    dsimp [M₀]; rw [hK_eq, hu0_eq]; field_simp; ring
  have h_alg_G'' : 2 * pMin * ((1 / C₁) * L 0 - modifiedEnergy p k kInf u₀ 0 -
      ((pMin - 1) / pMin) * β) =
      2 * (-pMin * modifiedEnergy p k kInf u₀ 0 +
        ((pMin - 2) / (hardyConst n + 1)) * L 0) - 2 * (pMin - 1) * β := by
    have h_invC1 : (1 / C₁) = (pMin - 2) / (pMin * (hardyConst n + 1)) := by
      dsimp [C₁]; rw [posEnergyC1_def]; field_simp
    rw [h_invC1]
    have hp0 : pMin ≠ 0 := by linarith
    have hHn0 : hardyConst n + 1 ≠ 0 := by linarith
    field_simp; ring
  have h_beta_pos : 0 ≤ M₀ / C₁ - ((pMin - 1) / pMin) * β := by
    have hβ_lt := hβ.2
    have hM₀_eq' : M₀ = normEnergyFunctional hn u₀ -
        posEnergyC1 n pMin * modifiedEnergy p k kInf u₀ 0 := by
      dsimp [M₀, C₁]; rw [hL_eq, hK_eq, hu0_eq]; ring
    rw [← hM₀_eq', div_mul_eq_mul_div, lt_div_iff₀ (mul_pos (by linarith) hC1_pos)] at hβ_lt
    have h1 : (pMin - 1) * β < pMin * (M₀ / C₁) := by
      have : pMin * (M₀ / C₁) = (pMin * M₀) / C₁ := by ring
      rw [this, lt_div_iff₀ hC1_pos]; linarith
    rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    linarith
  have h_G''_ge : (2 * L' h + 2 * β) - 2 * pMin * ((∫ s in (0 : ℝ)..h, D s) + β) ≥
      2 * pMin * (M₀ / C₁ - ((pMin - 1) / pMin) * β) := by
    rw [hM₀_eq, h_alg_G'']
    have h_step2 : ((pMin - 2) / (hardyConst n + 1)) * L 0 ≤
        ((pMin - 2) / (hardyConst n + 1)) * L h :=
      mul_le_mul_of_nonneg_left hLh_ge (by positivity)
    have h_step3 : pMin * (-modifiedEnergy p k kInf u₀ 0 + (∫ s in (0 : ℝ)..h, D s)) ≤
        pMin * (-energyFunctional p k (u h) h) :=
      mul_le_mul_of_nonneg_left h_energy_h (by linarith)
    linarith [h_step1, h_step2, h_step3, h_L'h]
  have h_rhs_nn : 0 ≤ 2 * pMin * (M₀ / C₁ - ((pMin - 1) / pMin) * β) :=
    mul_nonneg (by positivity) h_beta_pos
  linarith

private lemma posEnergy_bound_tau_beta_aux {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u u_t : ℝ → W1p0 volume Ω 2} {Tstar : ℝ}
    (hu : IsWeakSolution Ω p k u₀ u u_t Tstar)
    (hL0_pos_u0 : 0 < normEnergyFunctional hn u₀)
    (hL_ge : ∀ t ∈ Ico 0 Tstar, normEnergyFunctional hn u₀ ≤ normEnergyFunctional hn (u t))
    {L K L' D : ℝ → ℝ}
    (hL_eq : ∀ t, L t = normEnergyFunctional hn (u t))
    (hK_eq : ∀ t, K t = -modifiedEnergy p k kInf (u t) t)
    (hL'_eq : ∀ t, L' t =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (W1p.value (u t : W1p volume Ω 2) x * W1p.value (u_t t : W1p volume Ω 2) x) / ‖x‖ ^ 2) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient (u t : W1p volume Ω 2) x, W1p.gradient (u_t t : W1p volume Ω 2) x⟫_ℝ))
    (hD_eq : ∀ s, D s =
      ‖hardyL hn Ω (u_t s)‖ ^ 2 +
        ‖W1p.gradient (u_t s : W1p volume Ω 2)‖ ^ 2)
    {τ : ℝ} (hτ : τ ∈ Ioo 0 Tstar)
    {β : ℝ} (hβ : β ∈ Ioo 0 (pMin / ((pMin - 1) * posEnergyC1 n pMin) *
      (normEnergyFunctional hn u₀ - posEnergyC1 n pMin * modifiedEnergy p k kInf u₀ 0))) :
    τ ≤ 8 * normEnergyFunctional hn u₀ / ((pMin - 2) ^ 2 * β) := by
  have hu0_eq : u 0 = u₀ := hu.2.1
  have hsub : Icc 0 τ ⊆ Ico 0 Tstar := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hτ.2⟩
  have hL0_pos : 0 < L 0 := by
    rw [hL_eq, hu0_eq]; exact hL0_pos_u0
  have hD_cont : ContinuousOn D (Icc 0 τ) := by
    have hd1 : ContinuousOn (fun s ↦ ‖hardyL hn Ω (u_t s)‖ ^ 2) (Icc 0 τ) :=
      ((hardyL hn Ω).continuous.comp_continuousOn (hu.2.2.2.1.mono hsub)).norm.pow 2
    have hd2 : ContinuousOn (fun s ↦ ‖gradOp' Ω (u_t s)‖ ^ 2) (Icc 0 τ) :=
      ((gradOp' Ω).continuous.comp_continuousOn (hu.2.2.2.1.mono hsub)).norm.pow 2
    refine (hd1.add hd2).congr fun s _ ↦ ?_
    rw [hD_eq]
    simp [gradOp', W1p.gradientL_apply]
  have h_aux := levine_aux_bound_tau_beta (L := L) (L' := L') (D := D)
    hp.1 hτ.1 hβ.1 hL0_pos
    (fun s _ ↦ by rw [hL_eq]; exact normEnergyFunctional_nonneg hn (u s))
    (fun s _ ↦ by rw [hD_eq]; positivity)
    (fun s hs ↦ by
      rw [funext hL_eq]
      exact (normEnergyFunctional_hasDerivAt_inner hn u u_t
        (hu.2.2.1 s (hsub hs))).continuousAt)
    (fun s hs ↦ by
      rw [funext hL_eq, hL'_eq]
      exact normEnergyFunctional_hasDerivAt_inner hn u u_t
        (hu.2.2.1 s ⟨hs.1.le, hs.2.trans hτ.2⟩))
    (by
      rw [funext hL'_eq]
      exact (continuousOn_normEnergyFunctional_deriv hn hu.2.2.1 hu.2.2.2.1).mono hsub)
    hD_cont
    (fun s _ ↦ by
      have hsq := normEnergyFunctional_deriv_sq_le hn (u s) (u_t s)
      rw [← hL'_eq s, ← hL_eq s, ← hD_eq s] at hsq
      exact hsq)
    (posEnergy_concavity hn hΩ hp hk hu hL_ge hL_eq hK_eq hL'_eq hD_eq hτ hβ)
  rwa [hL_eq, hu0_eq] at h_aux

private lemma posEnergy_bound_tau_beta {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u u_t : ℝ → W1p0 volume Ω 2} {Tstar : ℝ}
    (hu : IsWeakSolution Ω p k u₀ u u_t Tstar)
    (hL0_pos_u0 : 0 < normEnergyFunctional hn u₀)
    (hL_ge : ∀ t ∈ Ico 0 Tstar, normEnergyFunctional hn u₀ ≤ normEnergyFunctional hn (u t))
    {τ : ℝ} (hτ : τ ∈ Ioo 0 Tstar)
    {β : ℝ} (hβ : β ∈ Ioo 0 (pMin / ((pMin - 1) * posEnergyC1 n pMin) *
      (normEnergyFunctional hn u₀ - posEnergyC1 n pMin * modifiedEnergy p k kInf u₀ 0))) :
    τ ≤ 8 * normEnergyFunctional hn u₀ / ((pMin - 2) ^ 2 * β) :=
  posEnergy_bound_tau_beta_aux hn hΩ hp hk hu hL0_pos_u0 hL_ge
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hτ hβ

private lemma posEnergy_deriv_lower_bound {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u u_t : ℝ → W1p0 volume Ω 2} {Tstar : ℝ}
    (hu : IsWeakSolution Ω p k u₀ u u_t Tstar) {t : ℝ} (ht : t ∈ Ico 0 Tstar) :
    ((pMin - 2) / (hardyConst n + 1)) *
        (normEnergyFunctional hn (u t) +
          posEnergyC1 n pMin * (-modifiedEnergy p k kInf (u t) t)) ≤
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (W1p.value (u t : W1p volume Ω 2) x * W1p.value (u_t t : W1p volume Ω 2) x) / ‖x‖ ^ 2) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient (u t : W1p volume Ω 2) x, W1p.gradient (u_t t : W1p volume Ω 2) x⟫_ℝ) := by
  have hpMin2 : 2 < pMin := hp.1
  have hHn_pos : 0 < hardyConst n := hardyConst_pos hn
  have h1 := normEnergyFunctional_deriv_ge_sub_energy hn hp hk hu ht
  have h_hardy := norm_hardyL_sq_le hn (u t)
  have hL_le : normEnergyFunctional hn (u t) ≤ ((hardyConst n + 1) / 2) *
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (u t : W1p volume Ω 2) x‖ ^ 2 := by
    rw [normEnergyFunctional_def, W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    linarith
  have hkInf0 : 0 ≤ kInf := by
    have := coeff_nonneg_and_le_kInf' hk ht.1
    linarith
  have hint_nonneg : 0 ≤ kInf * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), 1 / p x t := by
    refine mul_nonneg hkInf0 (setIntegral_nonneg Ω.isOpen.measurableSet fun x hx ↦ ?_)
    have : 2 < p x t := by linarith [(hp.2.2.2.1 x (subset_closure hx) t ht.1).1]
    positivity
  have h_id : ((pMin - 2) / (hardyConst n + 1)) * posEnergyC1 n pMin = pMin := by
    rw [posEnergyC1_def]
    field_simp
  have h_id2 : ((pMin - 2) / (hardyConst n + 1)) * (((hardyConst n + 1) / 2) *
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (u t : W1p volume Ω 2) x‖ ^ 2) =
      ((pMin - 2) / 2) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (u t : W1p volume Ω 2) x‖ ^ 2 := by field_simp
  have h_nonneg_fac : 0 ≤ (pMin - 2) / (hardyConst n + 1) := by positivity
  have h_step1 := mul_le_mul_of_nonneg_left hL_le h_nonneg_fac
  rw [h_id2] at h_step1
  have hKt_eq : -modifiedEnergy p k kInf (u t) t = -(energyFunctional p k (u t) t +
      kInf * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), 1 / p x t) := by
    rw [modifiedEnergy_def]
  have h_alg : ((pMin - 2) / (hardyConst n + 1)) *
      (normEnergyFunctional hn (u t) +
        posEnergyC1 n pMin * (-modifiedEnergy p k kInf (u t) t)) ≤
      -pMin * energyFunctional p k (u t) t +
        ((pMin - 2) / 2) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖W1p.gradient (u t : W1p volume Ω 2) x‖ ^ 2 := by
    calc ((pMin - 2) / (hardyConst n + 1)) *
          (normEnergyFunctional hn (u t) +
            posEnergyC1 n pMin * (-modifiedEnergy p k kInf (u t) t))
        = ((pMin - 2) / (hardyConst n + 1)) * normEnergyFunctional hn (u t) -
            (((pMin - 2) / (hardyConst n + 1)) * posEnergyC1 n pMin) *
              (energyFunctional p k (u t) t +
                kInf * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), 1 / p x t) := by
          rw [hKt_eq]; ring
      _ ≤ ((pMin - 2) / 2) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖W1p.gradient (u t : W1p volume Ω 2) x‖ ^ 2) -
            pMin * (energyFunctional p k (u t) t +
              kInf * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), 1 / p x t) := by
          rw [h_id]; linarith
      _ ≤ -pMin * energyFunctional p k (u t) t +
            ((pMin - 2) / 2) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
              ‖W1p.gradient (u t : W1p volume Ω 2) x‖ ^ 2 := by
          have hpMin0 : 0 ≤ pMin := by linarith
          nlinarith
  exact h_alg.trans h1

private lemma posEnergy_L_ge {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u u_t : ℝ → W1p0 volume Ω 2} {Tstar : ℝ}
    (hu : IsWeakSolution Ω p k u₀ u u_t Tstar)
    (hM₀_pos : 0 < normEnergyFunctional hn u₀ -
      posEnergyC1 n pMin * modifiedEnergy p k kInf u₀ 0) :
    ∀ t ∈ Ico 0 Tstar, normEnergyFunctional hn u₀ ≤ normEnergyFunctional hn (u t) := by
  have hpMin2 : 2 < pMin := hp.1
  have hTstar_pos : 0 < Tstar := hu.1
  have hu0_eq : u 0 = u₀ := hu.2.1
  have hHn_pos : 0 < hardyConst n := hardyConst_pos hn
  have hC1_pos : 0 < posEnergyC1 n pMin := posEnergyC1_pos hn hpMin2
  let C₁ : ℝ := posEnergyC1 n pMin
  let L : ℝ → ℝ := fun t ↦ normEnergyFunctional hn (u t)
  let K : ℝ → ℝ := fun t ↦ -modifiedEnergy p k kInf (u t) t
  let L' : ℝ → ℝ := fun t ↦
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (W1p.value (u t : W1p volume Ω 2) x * W1p.value (u_t t : W1p volume Ω 2) x) / ‖x‖ ^ 2) +
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ⟪W1p.gradient (u t : W1p volume Ω 2) x, W1p.gradient (u_t t : W1p volume Ω 2) x⟫_ℝ)
  obtain ⟨K', hK'_deriv_raw, _, hK'_ge⟩ := negModifiedEnergy_hasDerivAt_ge hn hΩ hp hk hu
  have hL_deriv : ∀ t ∈ Ioo 0 Tstar, HasDerivAt L (L' t) t := fun t ht ↦
    normEnergyFunctional_hasDerivAt_inner hn u u_t (hu.2.2.1 t ⟨ht.1.le, ht.2⟩)
  have hL_cont : ContinuousOn L (Ico 0 Tstar) := fun t ht ↦
    (normEnergyFunctional_hasDerivAt_inner hn u u_t
      (hu.2.2.1 t ht)).continuousAt.continuousWithinAt
  have hM_nonneg : ∀ t ∈ Ico 0 Tstar, 0 ≤ L t + C₁ * K t := by
    let lam : ℝ := (pMin - 2) / (hardyConst n + 1)
    let E_aux : ℝ → ℝ := fun t ↦ Real.exp (-lam * t) * (L t + C₁ * K t)
    have hE_mono : MonotoneOn E_aux (Ico 0 Tstar) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 Tstar) ?_ ?_ ?_
      · intro t ht
        have hK_cont : ContinuousOn K (Ico 0 Tstar) := fun s hs ↦
          ((negModifiedEnergy_hasDerivWithinAt_ge hn hΩ hp hk hu).choose_spec.1 s
            hs).continuousWithinAt.mono Ico_subset_Ici_self
        exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          (hL_cont.add (continuousOn_const.mul hK_cont))) t ht
      · intro t ht
        rw [interior_Ico] at ht
        have hd_exp : HasDerivAt (fun s ↦ Real.exp (-lam * s))
            (Real.exp (-lam * t) * (-lam)) t := by
          simpa using ((hasDerivAt_id t).const_mul (-lam)).exp
        exact (hd_exp.mul ((hL_deriv t ht).add
          ((hK'_deriv_raw t ht).const_mul C₁))).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ico] at ht
        have hd_exp : HasDerivAt (fun s ↦ Real.exp (-lam * s))
            (Real.exp (-lam * t) * (-lam)) t := by
          simpa using ((hasDerivAt_id t).const_mul (-lam)).exp
        have hd : HasDerivAt E_aux
            (Real.exp (-lam * t) * (-lam) * (L t + C₁ * K t) +
              Real.exp (-lam * t) * (L' t + C₁ * K' t)) t :=
          hd_exp.mul ((hL_deriv t ht).add ((hK'_deriv_raw t ht).const_mul C₁))
        rw [hd.deriv]
        have hK't : 0 ≤ K' t :=
          (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (hK'_ge t ⟨ht.1.le, ht.2⟩)
        have hL't := posEnergy_deriv_lower_bound hn hp hk hu ⟨ht.1.le, ht.2⟩
        have hfac : 0 ≤ L' t + C₁ * K' t - lam * (L t + C₁ * K t) := by
          have hCK : 0 ≤ C₁ * K' t := mul_nonneg hC1_pos.le hK't
          change 0 ≤ L' t + C₁ * K' t - lam * (L t + C₁ * K t)
          linarith
        calc 0 ≤ Real.exp (-lam * t) * (L' t + C₁ * K' t - lam * (L t + C₁ * K t)) :=
              mul_nonneg (Real.exp_pos _).le hfac
          _ = Real.exp (-lam * t) * (-lam) * (L t + C₁ * K t) +
                Real.exp (-lam * t) * (L' t + C₁ * K' t) := by ring
    intro t ht
    have h1 : E_aux 0 ≤ E_aux t := hE_mono ⟨le_rfl, hTstar_pos⟩ ht ht.1
    have h0_nn : 0 ≤ E_aux 0 := by
      dsimp [E_aux, L, K, C₁]
      rw [mul_zero, Real.exp_zero, one_mul, hu0_eq]
      linarith
    exact nonneg_of_mul_nonneg_right (h0_nn.trans h1) (Real.exp_pos _)
  have hL_mono : MonotoneOn L (Ico 0 Tstar) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 Tstar) hL_cont
      (fun t ht ↦ by
        rw [interior_Ico] at ht
        exact (hL_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    rw [interior_Ico] at ht
    rw [(hL_deriv t ht).deriv]
    have h1 := posEnergy_deriv_lower_bound hn hp hk hu ⟨ht.1.le, ht.2⟩
    have h2 := hM_nonneg t ⟨ht.1.le, ht.2⟩
    have hlam_nn : 0 ≤ (pMin - 2) / (hardyConst n + 1) := by positivity
    exact (mul_nonneg hlam_nn h2).trans h1
  intro t ht
  have h1 := hL_mono ⟨le_rfl, hTstar_pos⟩ ht ht.1
  dsimp [L] at h1
  rwa [hu0_eq] at h1

/-- **Theorem 1.4** — Blow-up time upper bound for positive initial
modified energy: if $0 \le C_1 E(u_0, 0) < L(0)$ with $C_1 = \frac{p^-(1 + H_n)}{p^- - 2}$ and
$u$ is a weak solution on $[0, T^*)$, then $T^*$ is finite and
$$T^* \le \frac{8 C_1 (p^- - 1) L(0)}{p^- (p^- - 2)^2 (L(0) - C_1 E(u_0, 0))}.$$ -/
theorem blowup_upper_bound_pos_energy {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u u_t : ℝ → W1p0 volume Ω 2} {Tstar : ℝ}
    (hE0_nonneg : 0 ≤ posEnergyC1 n pMin * modifiedEnergy p k kInf u₀ 0)
    (hE0_lt : posEnergyC1 n pMin * modifiedEnergy p k kInf u₀ 0 < normEnergyFunctional hn u₀)
    (hu : IsWeakSolution Ω p k u₀ u u_t Tstar) :
    Tstar ≤ 8 * (pMin - 1) * posEnergyC1 n pMin * normEnergyFunctional hn u₀ /
      (pMin * (pMin - 2) ^ 2 *
        (normEnergyFunctional hn u₀ - posEnergyC1 n pMin * modifiedEnergy p k kInf u₀ 0)) := by
  have hpMin2 : 2 < pMin := hp.1
  have hTstar_pos : 0 < Tstar := hu.1
  have hL0_pos : 0 < normEnergyFunctional hn u₀ := hE0_nonneg.trans_lt hE0_lt
  have hC1_pos : 0 < posEnergyC1 n pMin := posEnergyC1_pos hn hpMin2
  let C₁ : ℝ := posEnergyC1 n pMin
  let L₀ : ℝ := normEnergyFunctional hn u₀
  let M₀ : ℝ := L₀ - C₁ * modifiedEnergy p k kInf u₀ 0
  have hM₀_pos : 0 < M₀ := sub_pos.mpr hE0_lt
  have hL_ge := posEnergy_L_ge hn hΩ hp hk hu hM₀_pos
  by_contra hgt
  push Not at hgt
  let B_lim : ℝ := 8 * (pMin - 1) * C₁ * L₀ / (pMin * (pMin - 2) ^ 2 * M₀)
  change B_lim < Tstar at hgt
  have hB_pos : 0 < B_lim := div_pos
    (mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) hC1_pos) hL0_pos)
    (mul_pos (mul_pos (by linarith) (sq_pos_of_pos (by linarith))) hM₀_pos)
  let τ : ℝ := (B_lim + Tstar) / 2
  have hτ_pos : 0 < τ := by dsimp [τ]; linarith
  have hτ_mem : τ ∈ Ioo 0 Tstar := ⟨hτ_pos, by dsimp [τ]; linarith⟩
  let β_max : ℝ := pMin / ((pMin - 1) * C₁) * M₀
  have hβ_max_pos : 0 < β_max :=
    mul_pos (div_pos (by linarith) (mul_pos (by linarith) hC1_pos)) hM₀_pos
  have h_lim_eq : 8 * L₀ / ((pMin - 2) ^ 2 * β_max) = B_lim := by
    dsimp [β_max, B_lim]
    have hp0 : pMin ≠ 0 := by linarith
    have hp1 : pMin - 1 ≠ 0 := by linarith
    have hp2 : pMin - 2 ≠ 0 := by linarith
    have hC10 : C₁ ≠ 0 := hC1_pos.ne'
    have hM00 : M₀ ≠ 0 := hM₀_pos.ne'
    field_simp
  have h_tau_gt : B_lim < τ := by dsimp [τ]; linarith
  let r : ℝ := B_lim / τ
  have hr_lt_one : r < 1 := (div_lt_one hτ_pos).mpr h_tau_gt
  let β : ℝ := ((r + 1) / 2) * β_max
  have hβ_pos : 0 < β := mul_pos (by have : 0 < r := div_pos hB_pos hτ_pos; linarith) hβ_max_pos
  have hβ_lt : β < β_max := mul_lt_of_lt_one_left hβ_max_pos (by linarith)
  have h_bound := posEnergy_bound_tau_beta hn hΩ hp hk hu hL0_pos hL_ge hτ_mem ⟨hβ_pos, hβ_lt⟩
  have h_contra : 8 * L₀ / ((pMin - 2) ^ 2 * β) < τ := by
    rw [div_lt_iff₀ (mul_pos (sq_pos_of_pos (by linarith)) hβ_pos)]
    have h1 : 8 * L₀ = B_lim * ((pMin - 2) ^ 2 * β_max) := by
      rw [← h_lim_eq, div_mul_cancel₀ _ (mul_pos (sq_pos_of_pos (by linarith)) hβ_max_pos).ne']
    have h2 : B_lim = r * τ := (div_mul_cancel₀ B_lim hτ_pos.ne').symm
    have hpos_fac : 0 < τ * ((pMin - 2) ^ 2 * β_max) :=
      mul_pos hτ_pos (mul_pos (sq_pos_of_pos (by linarith)) hβ_max_pos)
    calc 8 * L₀
        = r * (τ * ((pMin - 2) ^ 2 * β_max)) := by rw [h1, h2]; ring
      _ < ((r + 1) / 2) * (τ * ((pMin - 2) ^ 2 * β_max)) :=
          mul_lt_mul_of_pos_right (by linarith) hpos_fac
      _ = τ * ((pMin - 2) ^ 2 * β) := by dsimp [β]; ring
  exact not_lt.mpr h_bound h_contra

end Papers.arxiv_2506_04498
