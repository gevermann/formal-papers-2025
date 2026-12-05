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

public import Papers.arxiv_2506_04498.EnergyIdentityHelpers

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Singular Pseudo-Parabolic Equation: Energy Identity (Section 2.2)

Formalization of the energy dissipation identity `\eqref{eq:energy-identity}` (Lemma 2.4(1)) in
Section 2.2 of `arXiv:2506.04498v3`, building on `EnergyIdentityHelpers`.

## Main declarations

- `Papers.arxiv_2506_04498.energyFunctional_hasDerivWithinAt`
- `Papers.arxiv_2506_04498.energyFunctional_hasDerivAt`
- `Papers.arxiv_2506_04498.continuousOn_energy_dissipation`
- `Papers.arxiv_2506_04498.energy_identity`

## Source correspondence

- `manuscript_v1.3.tex` (`arXiv:2506.04498v3`), Section 2.2:
  - Lemma 2.4(1) (`\label{lem:energy}`, `\eqref{eq:energy-identity}`):
    `energyFunctional_hasDerivWithinAt`, `energyFunctional_hasDerivAt`,
    `continuousOn_energy_dissipation`, `energy_identity`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_04498

open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology InnerProductSpace

private def gradOp {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    W1p0 volume Ω 2 →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  W1p.gradientL.comp (w1p0Submodule volume Ω 2).toSubmodule.subtypeL

private lemma gradOp_apply {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (v : W1p0 volume Ω 2) :
    gradOp Ω v = W1p.gradient (v : W1p volume Ω 2) := by
  simp [gradOp, W1p.gradientL_apply]

private lemma norm_inv_smul_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : c ≠ 0) (a b : E) {δ : ℝ} (h : ‖a - c • b‖ ≤ δ * |c|) :
    ‖c⁻¹ • a - b‖ ≤ δ := by
  have hid : c⁻¹ • a - b = c⁻¹ • (a - c • b) := by
    rw [smul_sub, inv_smul_smul₀ hc]
  rw [hid, norm_smul, Real.norm_eq_abs, abs_inv]
  calc |c|⁻¹ * ‖a - c • b‖ ≤ |c|⁻¹ * (δ * |c|) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = δ := by rw [mul_comm δ]; exact inv_mul_cancel_left₀ (abs_ne_zero.mpr hc) δ

private lemma w1p0_sub_value_ae {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (a b : W1p0 volume Ω 2) :
    (W1p.value (a : W1p volume Ω 2) : EuclideanSpace ℝ (Fin n) → ℝ) -
      (W1p.value (b : W1p volume Ω 2) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.value ((a - b : W1p0 volume Ω 2) : W1p volume Ω 2) := by
  rw [Submodule.coe_sub]
  exact (W1p.value_sub_ae (a : W1p volume Ω 2) (b : W1p volume Ω 2)).symm

private lemma tendsto_slope_eLpNorm_pMax {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {pMax : ℝ} (hpMax2 : 2 < pMax) (hstar_lt : pMax < sobolevStar n)
    {u u_t : ℝ → W1p0 volume Ω 2} {Tstar : ℝ}
    (hu_deriv : ∀ t ∈ Ico 0 Tstar, HasDerivAt u (u_t t) t)
    {t : ℝ} (ht : t ∈ Ico 0 Tstar)
    {r : ℕ → ℝ} (hr_ne : ∀ k, r k ≠ t) (hr_tend : Tendsto r atTop (𝓝 t))
    {q : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hq_def : ∀ k, q k = (W1p.value (((r k - t)⁻¹ • (u (r k) - u t) : W1p0 volume Ω 2) :
      W1p volume Ω 2) : EuclideanSpace ℝ (Fin n) → ℝ)) :
    Tendsto (fun k ↦ eLpNorm
      (q k - (W1p.value (u_t t : W1p volume Ω 2) : EuclideanSpace ℝ (Fin n) → ℝ))
      (ENNReal.ofReal pMax) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
      atTop (𝓝 0) := by
  obtain ⟨S, _, hsob⟩ := sobolev_embedding_w1p0 hn hΩ (by linarith) hstar_lt
  obtain ⟨d, hd_eq⟩ : ∃ d : ℕ → W1p0 volume Ω 2,
      ∀ k, d k = (r k - t)⁻¹ • (u (r k) - u t) - u_t t := ⟨_, fun _ ↦ rfl⟩
  have hg_deriv : HasDerivAt (fun s ↦ gradOp Ω (u s)) (gradOp Ω (u_t t)) t :=
    (gradOp Ω).hasFDerivAt.comp_hasDerivAt t (hu_deriv t ht)
  have h1 : Tendsto (fun k ↦ ‖gradOp Ω (d k)‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      (hr_tend.eventually (hg_deriv.isLittleO.def (half_pos hε)))
    refine ⟨N₂, fun k hk ↦ ?_⟩
    have hstep := hN₂ k hk
    simp only [Real.norm_eq_abs] at hstep
    have hid : gradOp Ω (d k) =
        (r k - t)⁻¹ • (gradOp Ω (u (r k)) - gradOp Ω (u t)) - gradOp Ω (u_t t) := by
      have h1 : gradOp Ω (d k) =
          gradOp Ω ((r k - t)⁻¹ • (u (r k) - u t)) - gradOp Ω (u_t t) :=
        (congrArg (gradOp Ω) (hd_eq k)).trans ((gradOp Ω).map_sub _ _)
      exact h1.trans (congrArg (· - gradOp Ω (u_t t))
        (((gradOp Ω).map_smul _ _).trans
          (congrArg ((r k - t)⁻¹ • ·) ((gradOp Ω).map_sub _ _))))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hid]
    exact (norm_inv_smul_sub_le (sub_ne_zero.mpr (hr_ne k))
      (gradOp Ω (u (r k)) - gradOp Ω (u t)) (gradOp Ω (u_t t)) hstep).trans_lt (half_lt_self hε)
  have h3 : Tendsto (fun k ↦ S * ‖W1p.gradient (d k : W1p volume Ω 2)‖) atTop (𝓝 0) := by
    simpa only [mul_zero, gradOp_apply] using h1.const_mul S
  have hgrad : Tendsto (fun k ↦ ENNReal.ofReal (S * ‖W1p.gradient (d k : W1p volume Ω 2)‖))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h3
  have hle : ∀ k, eLpNorm
      (q k - (W1p.value (u_t t : W1p volume Ω 2) : EuclideanSpace ℝ (Fin n) → ℝ))
      (ENNReal.ofReal pMax) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≤
      ENNReal.ofReal (S * ‖W1p.gradient (d k : W1p volume Ω 2)‖) := by
    intro k
    have hsub_ae : q k - (W1p.value (u_t t : W1p volume Ω 2) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
        W1p.value (d k : W1p volume Ω 2) := by
      rw [hq_def k, hd_eq k]
      exact w1p0_sub_value_ae ((r k - t)⁻¹ • (u (r k) - u t)) (u_t t)
    refine (eLpNorm_congr_ae hsub_ae).trans_le ?_
    have hmem := memLp_value_of_lt_sobolevStar hn (d k) (by linarith) hstar_lt
    rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal (hsob (d k))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgrad (fun _ ↦ bot_le) hle

private lemma tendsto_space_energy_subseq {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {t : ℝ} (ht0 : 0 ≤ t)
    {r_sub : ℕ → ℝ} (hr_mem : ∀ k, r_sub k ∈ Ici 0 \ {t})
    (hr_dist : ∀ k, |r_sub k - t| ≤ 1)
    (hr_tend : Tendsto r_sub atTop (𝓝 t))
    {v₀ dv₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv₀_mem : MemLp v₀ (ENNReal.ofReal pMax)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {vk q_sub : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hQ_mem : MemLp Q (ENNReal.ofReal pMax)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hQ_nonneg : ∀ x, 0 ≤ Q x)
    (hQ_ae_tend : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      Tendsto (fun k ↦ q_sub k x) atTop (𝓝 (dv₀ x)))
    (hQ_ae_bound : ∀ k, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |q_sub k x| ≤ Q x)
    (hq_ae_eq : ∀ k, q_sub k =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ (vk k x - v₀ x) / (r_sub k - t))
    (hmeas : ∀ k, AEStronglyMeasurable (fun x ↦
      ((1 / p x (r_sub k)) * |vk k x| ^ p x (r_sub k) -
        (1 / p x (r_sub k)) * |v₀ x| ^ p x (r_sub k)) / (r_sub k - t))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    Tendsto (fun k ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ((1 / p x (r_sub k)) * |vk k x| ^ p x (r_sub k) -
        (1 / p x (r_sub k)) * |v₀ x| ^ p x (r_sub k)) / (r_sub k - t))
      atTop (𝓝 (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |v₀ x| ^ (p x t - 2) * v₀ x * dv₀ x)) := by
  obtain ⟨hpMin2, hpMinMax, _, hp_bounds, _, hp_cont, _, _, _⟩ := hp
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by simpa using hΩ.measure_lt_top⟩
  have hdom_mem : MemLp (fun x ↦ |v₀ x| + Q x)
      (ENNReal.ofReal pMax) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    hv₀_mem.norm.add hQ_mem
  have hdom_int : IntegrableOn (fun x ↦ Q x + (|v₀ x| + Q x) ^ pMax)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    have hQ1 : IntegrableOn Q (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      (hQ_mem.mono_exponent (ENNReal.one_le_ofReal.mpr (by linarith))).integrable le_rfl
    have hpow := hdom_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      ENNReal.ofReal_ne_top
    refine hQ1.add (hpow.congr (.of_forall fun x ↦ ?_))
    simp [Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (hQ_nonneg x)),
      ENNReal.toReal_ofReal (by linarith : 0 ≤ pMax)]
  have h_mvt_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ k : ℕ,
      ∃ ξ : ℝ, |ξ| ≤ |v₀ x| + Q x ∧
        |ξ - v₀ x| ≤ Q x * |r_sub k - t| ∧
        ((1 / p x (r_sub k)) * |vk k x| ^ p x (r_sub k) -
          (1 / p x (r_sub k)) * |v₀ x| ^ p x (r_sub k)) /
          (r_sub k - t) = (|ξ| ^ (p x (r_sub k) - 2) * ξ) * q_sub k x := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, ae_all_iff.mpr hq_ae_eq,
      ae_all_iff.mpr hQ_ae_bound] with x hx hq_eq hq_b k
    have hxk := hp_bounds x (subset_closure hx) (r_sub k) (hr_mem k).1
    have hdiff_v : |vk k x - v₀ x| ≤ Q x * |r_sub k - t| := by
      have h1 : |q_sub k x| ≤ Q x := hq_b k
      rw [hq_eq k, abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (hr_mem k).2))] at h1
      exact h1
    rcases lt_trichotomy (v₀ x) (vk k x) with hlt | heq | hgt
    · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope
        (fun z ↦ (1 / p x (r_sub k)) * |z| ^ p x (r_sub k))
        (fun z ↦ |z| ^ (p x (r_sub k) - 2) * z) hlt
        (fun z _ ↦
          (hasDerivAt_inv_mul_abs_rpow (by linarith [hxk.1]) z).continuousAt.continuousWithinAt)
        (fun z _ ↦ hasDerivAt_inv_mul_abs_rpow (by linarith [hxk.1]) z)
      have hξ_sub : |ξ - v₀ x| ≤ |vk k x - v₀ x| := by
        rw [abs_of_pos (sub_pos.mpr hξ_mem.1), abs_of_pos (sub_pos.mpr hlt)]
        linarith [hξ_mem.2]
      refine ⟨ξ, ?_, hξ_sub.trans hdiff_v, ?_⟩
      · calc |ξ| = |v₀ x + (ξ - v₀ x)| := by ring_nf
          _ ≤ |v₀ x| + |ξ - v₀ x| := abs_add_le _ _
          _ ≤ |v₀ x| + Q x * 1 := add_le_add le_rfl ((hξ_sub.trans hdiff_v).trans
              (mul_le_mul_of_nonneg_left (hr_dist k) (hQ_nonneg x)))
          _ = |v₀ x| + Q x := by ring
      · rw [hq_eq k]
        have h_pos_div :
            ((1 / p x (r_sub k)) * |vk k x| ^ p x (r_sub k) -
              (1 / p x (r_sub k)) * |v₀ x| ^ p x (r_sub k)) / (r_sub k - t) =
            ((1 / p x (r_sub k)) * |vk k x| ^ p x (r_sub k) -
              (1 / p x (r_sub k)) * |v₀ x| ^ p x (r_sub k)) / (vk k x - v₀ x) *
              ((vk k x - v₀ x) / (r_sub k - t)) := by
          have hne : vk k x - v₀ x ≠ 0 := sub_ne_zero.mpr hlt.ne'
          field_simp
        rw [h_pos_div, ← hξ_eq]
    · exact ⟨v₀ x, by linarith [hQ_nonneg x],
        by simp only [sub_self, abs_zero]; exact mul_nonneg (hQ_nonneg x) (abs_nonneg _),
        by rw [hq_eq k, ← heq]; simp⟩
    · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope
        (fun z ↦ (1 / p x (r_sub k)) * |z| ^ p x (r_sub k))
        (fun z ↦ |z| ^ (p x (r_sub k) - 2) * z) hgt
        (fun z _ ↦
          (hasDerivAt_inv_mul_abs_rpow (by linarith [hxk.1]) z).continuousAt.continuousWithinAt)
        (fun z _ ↦ hasDerivAt_inv_mul_abs_rpow (by linarith [hxk.1]) z)
      have hξ_sub : |ξ - v₀ x| ≤ |vk k x - v₀ x| := by
        rw [abs_of_neg (sub_neg.mpr hξ_mem.2), abs_of_neg (sub_neg.mpr hgt)]
        linarith [hξ_mem.1]
      refine ⟨ξ, ?_, hξ_sub.trans hdiff_v, ?_⟩
      · calc |ξ| = |v₀ x + (ξ - v₀ x)| := by ring_nf
          _ ≤ |v₀ x| + |ξ - v₀ x| := abs_add_le _ _
          _ ≤ |v₀ x| + Q x * 1 := add_le_add le_rfl ((hξ_sub.trans hdiff_v).trans
              (mul_le_mul_of_nonneg_left (hr_dist k) (hQ_nonneg x)))
          _ = |v₀ x| + Q x := by ring
      · rw [hq_eq k]
        have h_neg_div :
            ((1 / p x (r_sub k)) * |vk k x| ^ p x (r_sub k) -
              (1 / p x (r_sub k)) * |v₀ x| ^ p x (r_sub k)) / (r_sub k - t) =
            ((1 / p x (r_sub k)) * |v₀ x| ^ p x (r_sub k) -
              (1 / p x (r_sub k)) * |vk k x| ^ p x (r_sub k)) / (v₀ x - vk k x) *
              ((vk k x - v₀ x) / (r_sub k - t)) := by
          have hne : v₀ x - vk k x ≠ 0 := sub_ne_zero.mpr hgt.ne'
          field_simp; ring
        rw [h_neg_div, ← hξ_eq]
  refine tendsto_integral_of_dominated_convergence
    (fun x ↦ Q x + (|v₀ x| + Q x) ^ pMax) hmeas hdom_int (fun k ↦ ?_) ?_
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, h_mvt_ae, hQ_ae_bound k]
      with x hx hmvt hqb
    obtain ⟨ξ, hξ_le, _, hξ_eq⟩ := hmvt k
    have hxk := hp_bounds x (subset_closure hx) (r_sub k) (hr_mem k).1
    set B := |v₀ x| + Q x
    have hB_nn : 0 ≤ B := add_nonneg (abs_nonneg _) (hQ_nonneg x)
    have hpow_ξ : |ξ| ^ (p x (r_sub k) - 2) * |ξ| ≤ 1 + B ^ (pMax - 1) := by
      rcases (abs_nonneg ξ).eq_or_lt with hξ0 | hξ0
      · simp only [← hξ0, Real.zero_rpow (by linarith : p x (r_sub k) - 2 ≠ 0), zero_mul]
        exact add_nonneg zero_le_one (Real.rpow_nonneg hB_nn _)
      · have h_exp : |ξ| ^ (p x (r_sub k) - 2) * |ξ| = |ξ| ^ (p x (r_sub k) - 1) := by
          calc |ξ| ^ (p x (r_sub k) - 2) * |ξ|
              = |ξ| ^ (p x (r_sub k) - 2) * |ξ| ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = |ξ| ^ ((p x (r_sub k) - 2) + 1) := (Real.rpow_add hξ0 _ _).symm
            _ = |ξ| ^ (p x (r_sub k) - 1) := by ring_nf
        rw [h_exp]
        rcases le_or_gt |ξ| 1 with h1 | h1
        · exact (Real.rpow_le_one hξ0.le h1 (by linarith)).trans
            (le_add_of_nonneg_right (Real.rpow_nonneg hB_nn _))
        · exact ((Real.rpow_le_rpow hξ0.le hξ_le (by linarith)).trans
            (Real.rpow_le_rpow_of_exponent_le (h1.trans_le hξ_le).le (by linarith))).trans
            (le_add_of_nonneg_left zero_le_one)
    have hmul_le : B ^ (pMax - 1) * Q x ≤ B ^ pMax := by
      rcases hB_nn.eq_or_lt with hB0 | hB_pos
      · have hQ0 : Q x = 0 := by linarith [abs_nonneg (v₀ x), hQ_nonneg x]
        simp only [← hB0, hQ0, mul_zero]
        exact Real.rpow_nonneg le_rfl _
      · calc B ^ (pMax - 1) * Q x
            ≤ B ^ (pMax - 1) * B :=
                mul_le_mul_of_nonneg_left (by dsimp [B]; linarith [abs_nonneg (v₀ x)])
                  (Real.rpow_nonneg hB_nn _)
          _ = B ^ pMax := by
            conv_rhs => rw [show pMax = (pMax - 1) + 1 by ring, Real.rpow_add hB_pos, Real.rpow_one]
    rw [Real.norm_eq_abs, hξ_eq, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    calc |ξ| ^ (p x (r_sub k) - 2) * |ξ| * |q_sub k x|
        ≤ (1 + B ^ (pMax - 1)) * Q x :=
          mul_le_mul hpow_ξ hqb (abs_nonneg _) (add_nonneg zero_le_one (Real.rpow_nonneg hB_nn _))
      _ = Q x + B ^ (pMax - 1) * Q x := by ring
      _ ≤ Q x + B ^ pMax := by linarith
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, h_mvt_ae, hQ_ae_tend]
      with x hx hmvt hqt
    choose ξ _ hξ_sub hξ_eq using hmvt
    have hp_tend : Tendsto (fun k ↦ p x (r_sub k)) atTop (𝓝 (p x t)) :=
      ((hp_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨subset_closure hx, hτ⟩).continuousWithinAt ht0).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hr_tend, Eventually.of_forall fun k ↦ (hr_mem k).1⟩)
    have hξ_tend : Tendsto ξ atTop (𝓝 (v₀ x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ by simpa [Real.norm_eq_abs] using hξ_sub k) ?_
      simpa using tendsto_const_nhds.mul (hr_tend.sub_const t).norm
    have hxt := hp_bounds x (subset_closure hx) t ht0
    have hpow_tend : Tendsto (fun k ↦ |ξ k| ^ (p x (r_sub k) - 2) * ξ k) atTop
        (𝓝 (|v₀ x| ^ (p x t - 2) * v₀ x)) := by
      rcases eq_or_ne (v₀ x) 0 with hv0 | hv0
      · rw [hv0, abs_zero, Real.zero_rpow (by linarith : p x t - 2 ≠ 0), zero_mul,
          tendsto_iff_norm_sub_tendsto_zero]
        have hev1 : ∀ᶠ k in atTop, |ξ k| ≤ 1 :=
          (by simpa [hv0] using hξ_tend.abs : Tendsto (fun k ↦ |ξ k|) atTop (𝓝 0)).eventually
            (ge_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          (by simpa [hv0] using hξ_tend.norm)
        filter_upwards [hev1] with k hk
        have hxk := hp_bounds x (subset_closure hx) (r_sub k) (hr_mem k).1
        rw [sub_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        simpa [Real.norm_eq_abs] using mul_le_mul_of_nonneg_right
          (Real.rpow_le_one (abs_nonneg _) hk (by linarith)) (abs_nonneg (ξ k))
      · exact (hξ_tend.abs.rpow (hp_tend.sub_const 2) (Or.inl (abs_ne_zero.mpr hv0))).mul hξ_tend
    simp_rw [hξ_eq]
    exact hpow_tend.mul hqt

private lemma aesm_space_energy_quotient {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    (w₁ w₂ : W1p0 volume Ω 2) {s t : ℝ} (hs : 0 ≤ s) :
    AEStronglyMeasurable (fun x ↦
      ((1 / p x s) * |W1p.value (w₁ : W1p volume Ω 2) x| ^ p x s -
        (1 / p x s) * |W1p.value (w₂ : W1p volume Ω 2) x| ^ p x s) / (s - t))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  (((integrable_inv_p_mul_abs_rpow hn hp w₁ hs).sub
    (integrable_inv_p_mul_abs_rpow hn hp w₂ hs)).div_const (s - t)).aestronglyMeasurable

private lemma integral_space_energy_quotient_eq {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    (w₁ w₂ : W1p0 volume Ω 2) {s t : ℝ} (hs : 0 ≤ s) :
    ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (1 / p x s) * |W1p.value (w₁ : W1p volume Ω 2) x| ^ p x s) -
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (1 / p x s) * |W1p.value (w₂ : W1p volume Ω 2) x| ^ p x s)) / (s - t) =
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ((1 / p x s) * |W1p.value (w₁ : W1p volume Ω 2) x| ^ p x s -
        (1 / p x s) * |W1p.value (w₂ : W1p volume Ω 2) x| ^ p x s) / (s - t) := by
  rw [← integral_sub
    (integrable_inv_p_mul_abs_rpow hn hp w₁ hs)
    (integrable_inv_p_mul_abs_rpow hn hp w₂ hs), integral_div]

private lemma tendsto_space_energy_quotient_subseq {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {u u_t : ℝ → W1p0 volume Ω 2} {Tstar : ℝ}
    (hu_deriv : ∀ t ∈ Ico 0 Tstar, HasDerivAt u (u_t t) t)
    {t : ℝ} (ht : t ∈ Ico 0 Tstar)
    {r : ℕ → ℝ} (hr_mem : ∀ k, r k ∈ Ici 0 \ {t})
    (hr_dist : ∀ k, |r k - t| ≤ 1) (hr_tend : Tendsto r atTop (𝓝 t)) :
    ∃ φ₀ : ℕ → ℕ, StrictMono φ₀ ∧
      Tendsto (fun k ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ((1 / p x (r (φ₀ k))) * |W1p.value (u (r (φ₀ k)) : W1p volume Ω 2) x| ^ p x (r (φ₀ k)) -
          (1 / p x (r (φ₀ k))) * |W1p.value (u t : W1p volume Ω 2) x| ^ p x (r (φ₀ k))) /
          (r (φ₀ k) - t))
        atTop (𝓝 (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          |W1p.value (u t : W1p volume Ω 2) x| ^ (p x t - 2) *
            W1p.value (u t : W1p volume Ω 2) x *
            W1p.value (u_t t : W1p volume Ω 2) x)) := by
  have hpMin2 : 2 < pMin := hp.1
  have hpMinMax : pMin ≤ pMax := hp.2.1
  have hstar_lt : pMax < sobolevStar n := hp.2.2.1
  obtain ⟨q, hq_def⟩ : ∃ q : ℕ → EuclideanSpace ℝ (Fin n) → ℝ, ∀ k,
      q k = (W1p.value (((r k - t)⁻¹ • (u (r k) - u t) : W1p0 volume Ω 2) : W1p volume Ω 2) :
        EuclideanSpace ℝ (Fin n) → ℝ) := ⟨_, fun _ ↦ rfl⟩
  have hq_tend := tendsto_slope_eLpNorm_pMax hn hΩ (by linarith) hstar_lt hu_deriv ht
    (fun k ↦ (hr_mem k).2) hr_tend hq_def
  simp_rw [hq_def] at hq_tend
  obtain ⟨φ₀, Q, hφ₀_mono, hQ_mem, hQ_nonneg, hQ_ae_tend, hQ_ae_bound⟩ :=
    exists_subseq_ae_tendsto_and_bound (by linarith : 1 ≤ pMax)
      (fun k ↦ memLp_value_of_lt_sobolevStar hn ((r k - t)⁻¹ • (u (r k) - u t))
        (by linarith) hstar_lt)
      (memLp_value_of_lt_sobolevStar hn (u_t t) (by linarith) hstar_lt) hq_tend
  refine ⟨φ₀, hφ₀_mono, ?_⟩
  let val : W1p0 volume Ω 2 → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun w ↦ W1p.value (w : W1p volume Ω 2)
  have hq_ae_eq : ∀ k,
      (W1p.value (((r (φ₀ k) - t)⁻¹ • (u (r (φ₀ k)) - u t) : W1p0 volume Ω 2) : W1p volume Ω 2) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ (val (u (r (φ₀ k))) x - val (u t) x) / (r (φ₀ k) - t) := by
    intro k
    have hcoe_smul :
        (((r (φ₀ k) - t)⁻¹ • (u (r (φ₀ k)) - u t) : W1p0 volume Ω 2) : W1p volume Ω 2) =
        (r (φ₀ k) - t)⁻¹ • ((u (r (φ₀ k)) : W1p volume Ω 2) - (u t : W1p volume Ω 2)) := rfl
    filter_upwards [W1p.value_smul_ae (r (φ₀ k) - t)⁻¹
        ((u (r (φ₀ k)) : W1p volume Ω 2) - (u t : W1p volume Ω 2)),
      W1p.value_sub_ae (u (r (φ₀ k)) : W1p volume Ω 2) (u t : W1p volume Ω 2)] with x hsmul hsub1
    rw [hcoe_smul, hsmul, Pi.smul_apply, smul_eq_mul, hsub1, Pi.sub_apply, div_eq_inv_mul]
  exact tendsto_space_energy_subseq (v₀ := val (u t)) (dv₀ := val (u_t t))
    (vk := fun k ↦ val (u (r (φ₀ k)))) hΩ hp ht.1
    (fun k ↦ hr_mem (φ₀ k)) (fun k ↦ hr_dist (φ₀ k))
    (hr_tend.comp hφ₀_mono.tendsto_atTop)
    (memLp_value_of_lt_sobolevStar hn (u t) (by linarith) hstar_lt)
    hQ_mem hQ_nonneg hQ_ae_tend hQ_ae_bound hq_ae_eq
    (fun k ↦ aesm_space_energy_quotient hn hp (u (r (φ₀ k))) (u t) (hr_mem (φ₀ k)).1)

private lemma tendsto_space_energy_quotient {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {u u_t : ℝ → W1p0 volume Ω 2} {Tstar : ℝ}
    (hu_deriv : ∀ t ∈ Ico 0 Tstar, HasDerivAt u (u_t t) t)
    {t : ℝ} (ht : t ∈ Ico 0 Tstar) :
    Tendsto (fun s ↦
      ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (1 / p x s) * |W1p.value (u s : W1p volume Ω 2) x| ^ p x s) -
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (1 / p x s) * |W1p.value (u t : W1p volume Ω 2) x| ^ p x s)) / (s - t))
      (nhdsWithin t (Ici 0 \ {t}))
      (𝓝 (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |W1p.value (u t : W1p volume Ω 2) x| ^ (p x t - 2) *
          W1p.value (u t : W1p volume Ω 2) x *
          W1p.value (u_t t : W1p volume Ω 2) x)) := by
  let G_fn : ℝ → ℝ := fun τ ↦
    ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (1 / p x τ) * |W1p.value (u τ : W1p volume Ω 2) x| ^ p x τ) -
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (1 / p x τ) * |W1p.value (u t : W1p volume Ω 2) x| ^ p x τ)) / (τ - t)
  change Tendsto G_fn (nhdsWithin t (Ici 0 \ {t})) _
  rw [Filter.tendsto_iff_seq_tendsto]
  intro s hs
  refine tendsto_of_subseq_tendsto fun ψ hψ ↦ ?_
  let s' : ℕ → ℝ := s ∘ ψ
  have hs' : Tendsto s' atTop (nhdsWithin t (Ici 0 \ {t})) := hs.comp hψ.tendsto_atTop
  have hs'_nhds : Tendsto s' atTop (𝓝 t) := (tendsto_nhdsWithin_iff.mp hs').1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hs'.eventually self_mem_nhdsWithin)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hs'_nhds 1 zero_lt_one
  set N := max N₀ N₁
  let r : ℕ → ℝ := fun k ↦ s' (k + N)
  have hr_mem : ∀ k, r k ∈ Ici 0 \ {t} := fun k ↦
    hN₀ (k + N) ((le_max_left _ _).trans (Nat.le_add_left _ _))
  have hr_dist : ∀ k, |r k - t| ≤ 1 := fun k ↦ by
    have hlt : dist (r k) t < 1 :=
      hN₁ (k + N) ((le_max_right _ _).trans (Nat.le_add_left _ _))
    rw [Real.dist_eq] at hlt
    exact hlt.le
  have hr_tend : Tendsto r atTop (𝓝 t) := hs'_nhds.comp (tendsto_add_atTop_nat N)
  obtain ⟨φ₀, hφ₀_mono, hlim⟩ := tendsto_space_energy_quotient_subseq hn hΩ hp hu_deriv ht
    hr_mem hr_dist hr_tend
  refine ⟨fun k ↦ φ₀ k + N,
    strictMono_nat_of_lt_succ fun k ↦ Nat.add_lt_add_right (hφ₀_mono (Nat.lt_succ_self k)) N, ?_⟩
  have hstep : ∀ k, G_fn (s (ψ (φ₀ k + N))) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ((1 / p x (r (φ₀ k))) * |W1p.value (u (r (φ₀ k)) : W1p volume Ω 2) x| ^ p x (r (φ₀ k)) -
          (1 / p x (r (φ₀ k))) * |W1p.value (u t : W1p volume Ω 2) x| ^ p x (r (φ₀ k))) /
          (r (φ₀ k) - t) :=
    fun k ↦ integral_space_energy_quotient_eq hn hp (u (r (φ₀ k))) (u t) (hr_mem (φ₀ k)).1
  exact hlim.congr fun k ↦ (hstep k).symm

/-- Right/within-`[0, ∞)` derivative of the energy functional $J(u(t), t)$ on $[0, T^*)$
(Lemma 2.4(1)). -/
theorem energyFunctional_hasDerivWithinAt {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u u_t : ℝ → W1p0 volume Ω 2} {Tstar : ℝ}
    (hu : IsWeakSolution Ω p k u₀ u u_t Tstar) {t : ℝ} (ht : t ∈ Ico 0 Tstar) :
    HasDerivWithinAt (fun s ↦ energyFunctional p k (u s) s)
      (-(‖hardyL hn Ω (u_t t)‖ ^ 2 +
          ‖W1p.gradient (u_t t : W1p volume Ω 2)‖ ^ 2 +
          deriv k t * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            (1 / p x t) * |W1p.value (u t : W1p volume Ω 2) x| ^ p x t) +
          k t * pTerm Ω p u t))
      (Ici 0) t := by
  obtain ⟨_, _, hu_deriv, _, hu_weak⟩ := hu
  obtain ⟨hk_diff, _, _, _, _⟩ := hk
  have hgrad_deriv : HasDerivWithinAt (fun s ↦
      (1 / 2 : ℝ) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (u s : W1p volume Ω 2) x‖ ^ 2)
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient (u t : W1p volume Ω 2) x,
          W1p.gradient (u_t t : W1p volume Ω 2) x⟫_ℝ) (Ici 0) t := by
    have hd := (((gradOp Ω).hasFDerivAt.comp_hasDerivAt t (hu_deriv t ht)).norm_sq.const_mul
      (1 / 2 : ℝ)).hasDerivWithinAt (s := Ici 0)
    have h_eq_fn : (fun s ↦ (1 / 2 : ℝ) * ‖(gradOp Ω ∘ u) s‖ ^ 2) =
        fun s ↦ (1 / 2 : ℝ) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖W1p.gradient (u s : W1p volume Ω 2) x‖ ^ 2 := by
      ext s; simp [gradOp_apply, W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    have h_eq_d : (1 / 2 : ℝ) * (2 * ⟪gradOp Ω (u t), gradOp Ω (u_t t)⟫_ℝ) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ⟪W1p.gradient (u t : W1p volume Ω 2) x,
            W1p.gradient (u_t t : W1p volume Ω 2) x⟫_ℝ := by
      simp only [gradOp_apply]
      rw [L2.inner_def]
      ring
    exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (congr_fun h_eq_fn s).symm)
      (congr_fun h_eq_fn t).symm).congr_deriv h_eq_d
  have hsp_deriv : HasDerivWithinAt (fun s ↦
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (1 / p x s) * |W1p.value (u s : W1p volume Ω 2) x| ^ p x s)
      ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          |W1p.value (u t : W1p volume Ω 2) x| ^ (p x t - 2) *
            W1p.value (u t : W1p volume Ω 2) x *
            W1p.value (u_t t : W1p volume Ω 2) x) + pTerm Ω p u t) (Ici 0) t := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    refine ((tendsto_space_energy_quotient hn hΩ hp hu_deriv ht).add
      (tendsto_time_energy_quotient hn hΩ hp u ht)).congr' ?_
    filter_upwards with s; simp [slope_def_field]; ring
  have hk_hd : HasDerivWithinAt k (deriv k t) (Ici 0) t :=
    (hk_diff t ht.1).hasDerivAt.hasDerivWithinAt
  have htot := hgrad_deriv.sub (hk_hd.mul hsp_deriv)
  have hweak := hu_weak t ht (u_t t)
  have hgrad_ut : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ⟪W1p.gradient (u_t t : W1p volume Ω 2) x, W1p.gradient (u_t t : W1p volume Ω 2) x⟫_ℝ) =
      ‖W1p.gradient (u_t t : W1p volume Ω 2)‖ ^ 2 := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    exact integral_congr_ae (.of_forall fun _ ↦ real_inner_self_eq_norm_sq _)
  have hval_ut : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (W1p.value (u_t t : W1p volume Ω 2) x * W1p.value (u_t t : W1p volume Ω 2) x) / ‖x‖ ^ 2) =
      ‖hardyL hn Ω (u_t t)‖ ^ 2 := by
    rw [← integral_value_sq_div_norm_sq_eq hn (u_t t)]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [sq_abs]; ring)
  have hweak' : (‖hardyL hn Ω (u_t t)‖ ^ 2 + ‖W1p.gradient (u_t t : W1p volume Ω 2)‖ ^ 2) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient (u t : W1p volume Ω 2) x,
          W1p.gradient (u_t t : W1p volume Ω 2) x⟫_ℝ) =
      k t * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |W1p.value (u t : W1p volume Ω 2) x| ^ (p x t - 2) *
          W1p.value (u t : W1p volume Ω 2) x *
          W1p.value (u_t t : W1p volume Ω 2) x := by
    calc (‖hardyL hn Ω (u_t t)‖ ^ 2 + ‖W1p.gradient (u_t t : W1p volume Ω 2)‖ ^ 2) + _
        = ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
              (W1p.value (u_t t : W1p volume Ω 2) x * W1p.value (u_t t : W1p volume Ω 2) x) /
                ‖x‖ ^ 2) +
            (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
              ⟪W1p.gradient (u_t t : W1p volume Ω 2) x,
                W1p.gradient (u_t t : W1p volume Ω 2) x⟫_ℝ)) + _ := by
          rw [← hval_ut, ← hgrad_ut]
      _ = _ := hweak
  refine (htot.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by
        simp only [Pi.sub_apply, Pi.mul_apply, energyFunctional_def])
      (by simp only [Pi.sub_apply, Pi.mul_apply, energyFunctional_def])
    ).congr_deriv ?_
  let H := ‖hardyL hn Ω (u_t t)‖ ^ 2
  let G := ‖W1p.gradient (u_t t : W1p volume Ω 2)‖ ^ 2
  let G12 := ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
    ⟪W1p.gradient (u t : W1p volume Ω 2) x, W1p.gradient (u_t t : W1p volume Ω 2) x⟫_ℝ
  let E := ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
    (1 / p x t) * |W1p.value (u t : W1p volume Ω 2) x| ^ p x t
  let N := ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
    |W1p.value (u t : W1p volume Ω 2) x| ^ (p x t - 2) *
      W1p.value (u t : W1p volume Ω 2) x *
      W1p.value (u_t t : W1p volume Ω 2) x
  let P := pTerm Ω p u t
  change G12 - (deriv k t * E + k t * (N + P)) = -(H + G + deriv k t * E + k t * P)
  have hweak'' : H + G + G12 = k t * N := hweak'
  calc G12 - (deriv k t * E + k t * (N + P))
      = ((H + G + G12) - k t * N) - (H + G + deriv k t * E + k t * P) := by ring
    _ = 0 - (H + G + deriv k t * E + k t * P) := by rw [hweak'', sub_self]
    _ = -(H + G + deriv k t * E + k t * P) := zero_sub _

/-- Ambient derivative of $J(u(t), t)$ on the open interval $(0, T^*)$
(Lemma 2.4(1)). -/
theorem energyFunctional_hasDerivAt {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u u_t : ℝ → W1p0 volume Ω 2} {Tstar : ℝ}
    (hu : IsWeakSolution Ω p k u₀ u u_t Tstar) {t : ℝ} (ht : t ∈ Ioo 0 Tstar) :
    HasDerivAt (fun s ↦ energyFunctional p k (u s) s)
      (-(‖hardyL hn Ω (u_t t)‖ ^ 2 +
          ‖W1p.gradient (u_t t : W1p volume Ω 2)‖ ^ 2 +
          deriv k t * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            (1 / p x t) * |W1p.value (u t : W1p volume Ω 2) x| ^ p x t) +
          k t * pTerm Ω p u t)) t :=
  (energyFunctional_hasDerivWithinAt hn hΩ hp hk hu ⟨ht.1.le, ht.2⟩).hasDerivAt
    (Ici_mem_nhds ht.1)

private lemma tendsto_diff_eLpNorm_of_hasDerivAt {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {q : ℝ} (hq2 : 2 < q) (hstar_lt : q < sobolevStar n)
    {u u_t : ℝ → W1p0 volume Ω 2} {Tstar : ℝ}
    (hu_deriv : ∀ t ∈ Ico 0 Tstar, HasDerivAt u (u_t t) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ico 0 Tstar)
    {r : ℕ → ℝ} (hr_tend : Tendsto r atTop (𝓝 t₀)) :
    Tendsto (fun k ↦ eLpNorm
      ((W1p.value (u (r k) : W1p volume Ω 2) : EuclideanSpace ℝ (Fin n) → ℝ) -
        (W1p.value (u t₀ : W1p volume Ω 2) : EuclideanSpace ℝ (Fin n) → ℝ))
      (ENNReal.ofReal q) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
      atTop (𝓝 0) := by
  obtain ⟨S, _, hsob⟩ := sobolev_embedding_w1p0 hn hΩ (by linarith) hstar_lt
  obtain ⟨d, hd_eq⟩ : ∃ d : ℕ → W1p0 volume Ω 2, ∀ k, d k = u (r k) - u t₀ := ⟨_, fun _ ↦ rfl⟩
  have hg_deriv : HasDerivAt (fun s ↦ gradOp Ω (u s)) (gradOp Ω (u_t t₀)) t₀ :=
    (gradOp Ω).hasFDerivAt.comp_hasDerivAt t₀ (hu_deriv t₀ ht₀)
  have h1 : Tendsto (fun k ↦ ‖gradOp Ω (d k)‖) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := hg_deriv.isBigO_sub.bound
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hr_tend.eventually hC)
    have h_lim : Tendsto (fun k ↦ max C 0 * |r k - t₀|) atTop (𝓝 0) := by
      simpa only [mul_zero, Real.norm_eq_abs] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hr_tend).const_mul (max C 0)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_lim
    filter_upwards [eventually_ge_atTop N₂] with k hk
    have hstep := hN₂ k hk
    simp only [Real.norm_eq_abs] at hstep
    rw [hd_eq k, (gradOp Ω).map_sub]
    exact hstep.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (abs_nonneg _))
  have h3 : Tendsto (fun k ↦ S * ‖W1p.gradient (d k : W1p volume Ω 2)‖) atTop (𝓝 0) := by
    simpa only [mul_zero, gradOp_apply] using h1.const_mul S
  have hgrad : Tendsto (fun k ↦ ENNReal.ofReal (S * ‖W1p.gradient (d k : W1p volume Ω 2)‖))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h3
  have hle : ∀ k, eLpNorm
      ((W1p.value (u (r k) : W1p volume Ω 2) : EuclideanSpace ℝ (Fin n) → ℝ) -
        (W1p.value (u t₀ : W1p volume Ω 2) : EuclideanSpace ℝ (Fin n) → ℝ))
      (ENNReal.ofReal q) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≤
      ENNReal.ofReal (S * ‖W1p.gradient (d k : W1p volume Ω 2)‖) := by
    intro k
    have hsub_ae : (W1p.value (u (r k) : W1p volume Ω 2) : EuclideanSpace ℝ (Fin n) → ℝ) -
        (W1p.value (u t₀ : W1p volume Ω 2) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
        W1p.value (d k : W1p volume Ω 2) := by
      rw [hd_eq k]
      simpa only [Submodule.coe_sub, Pi.sub_apply] using
        (W1p.value_sub_ae (u (r k) : W1p volume Ω 2) (u t₀ : W1p volume Ω 2)).symm
    refine (eLpNorm_congr_ae hsub_ae).trans_le ?_
    have hmem := memLp_value_of_lt_sobolevStar hn (d k) (by linarith) hstar_lt
    rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal (hsob (d k))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgrad (fun _ ↦ bot_le) hle

private lemma tendsto_pTerm_integrand_ptwise {pMin pMax pt v₀ rt : ℝ}
    (hpMin2 : 2 < pMin) (hpMinMax : pMin ≤ pMax)
    (hpt_bounds : pMin ≤ pt ∧ pt ≤ pMax)
    {pk vk rk : ℕ → ℝ}
    (hpk_bounds : ∀ k, pMin ≤ pk k ∧ pk k ≤ pMax)
    (hpk_tend : Tendsto pk atTop (𝓝 pt))
    (hrk_tend : Tendsto rk atTop (𝓝 rt))
    (hvk_tend : Tendsto vk atTop (𝓝 v₀)) :
    Tendsto (fun k ↦ (rk k / (pk k) ^ 2) * (pk k * Real.log |vk k| - 1) * |vk k| ^ pk k)
      atTop (𝓝 ((rt / pt ^ 2) * (pt * Real.log |v₀| - 1) * |v₀| ^ pt)) := by
  have hr_coeff_tend : Tendsto (fun k ↦ rk k / (pk k) ^ 2) atTop (𝓝 (rt / pt ^ 2)) :=
    hrk_tend.div (hpk_tend.pow 2) (pow_ne_zero 2 (by linarith : pt ≠ 0))
  rcases eq_or_ne v₀ 0 with hv0 | hv0
  · rw [hv0, abs_zero, Real.zero_rpow (by linarith : pt ≠ 0), mul_zero]
    have hrest_tend : Tendsto (fun k ↦ (pk k * Real.log |vk k| - 1) * |vk k| ^ pk k) atTop
        (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      set α := pMin / 2
      have hα : 0 < α := by dsimp [α]; linarith
      have hvk0 : Tendsto vk atTop (𝓝 0) := by simpa [hv0] using hvk_tend
      have hev1 : ∀ᶠ k in atTop, |vk k| ≤ 1 :=
        hvk0.abs.eventually (ge_mem_nhds (by norm_num : |(0 : ℝ)| < 1))
      have hlim_α : Tendsto (fun k ↦ (pMax / α + 1) * |vk k| ^ α) atTop (𝓝 0) := by
        have hc : ContinuousAt (fun z : ℝ ↦ (pMax / α + 1) * |z| ^ α) 0 :=
          continuousAt_const.mul (continuous_abs.continuousAt.rpow_const (Or.inr hα.le))
        simpa [Function.comp_def, Real.zero_rpow hα.ne'] using hc.tendsto.comp hvk0
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_α
      filter_upwards [hev1] with k hk
      rw [sub_zero, Real.norm_eq_abs]
      set a := |vk k|
      have hxk := hpk_bounds k
      rcases (abs_nonneg (vk k)).eq_or_lt with ha0 | ha0
      · simp only [a, ← ha0, Real.zero_rpow (by linarith : pk k ≠ 0), mul_zero, abs_zero]
        exact mul_nonneg (add_nonneg (div_nonneg (by linarith) hα.le) zero_le_one)
          (Real.rpow_nonneg le_rfl _)
      · have hs_Icc : a ^ α ∈ Icc 0 1 :=
          ⟨Real.rpow_nonneg ha0.le _, Real.rpow_le_one ha0.le hk hα.le⟩
        have hlog := mul_log_ge_neg_inv_exp hs_Icc
        have habs_l : a ^ α * |Real.log a| ≤ 1 / α := by
          have h1 : |a ^ α * Real.log (a ^ α)| ≤ 1 := by
            rw [abs_le]
            have : -1 ≤ -1 / Real.exp 1 := by
              rw [neg_div, neg_le_neg_iff]
              exact div_le_one_of_le₀ (Real.one_le_exp zero_le_one) (by positivity)
            exact ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
          rw [Real.log_rpow ha0 α, abs_mul, abs_mul, abs_of_pos hα,
            abs_of_nonneg (Real.rpow_nonneg ha0.le _)] at h1
          rw [le_div_iff₀ hα]; linarith
        have hq_split : a ^ pk k = (a ^ α * a ^ α) * a ^ (pk k - pMin) := by
          rw [← Real.rpow_add ha0, show α + α = pMin by dsimp [α]; ring,
            ← Real.rpow_add ha0, add_sub_cancel]
        have hlin : |pk k * Real.log a - 1| ≤ pk k * |Real.log a| + 1 :=
          (abs_sub _ _).trans (by rw [abs_mul, abs_of_pos (by linarith), abs_one])
        have hrpow1 : a ^ (pk k - pMin) ≤ 1 :=
          Real.rpow_le_one ha0.le hk (by linarith [hxk.1])
        calc |(pk k * Real.log a - 1) * a ^ pk k|
            ≤ (pk k * |Real.log a| + 1) * a ^ pk k := by
              rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ha0.le _)]
              exact mul_le_mul_of_nonneg_right hlin (Real.rpow_nonneg ha0.le _)
          _ = (pk k * (a ^ α * |Real.log a|) + a ^ α) * a ^ α * a ^ (pk k - pMin) := by
              rw [hq_split]; ring
          _ ≤ (pMax * (1 / α) + 1) * a ^ α * 1 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right
                (add_le_add (mul_le_mul hxk.2 habs_l (by positivity) (by linarith))
                  (Real.rpow_le_one ha0.le hk hα.le))
                (Real.rpow_nonneg ha0.le _)) hrpow1 (Real.rpow_nonneg ha0.le _)
                (mul_nonneg (add_nonneg (mul_nonneg (by linarith) (one_div_nonneg.mpr hα.le))
                  zero_le_one) (Real.rpow_nonneg ha0.le _))
          _ = (pMax / α + 1) * a ^ α := by ring
    simpa only [mul_zero, mul_assoc] using hr_coeff_tend.mul hrest_tend
  · exact ((hr_coeff_tend.mul ((hpk_tend.mul
      ((Real.continuousAt_log (abs_ne_zero.mpr hv0)).tendsto.comp hvk_tend.abs)).sub_const 1)).mul
      (hvk_tend.abs.rpow hpk_tend (Or.inl (abs_ne_zero.mpr hv0))))

private lemma continuousOn_deriv_p_div_sq_prod {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax) :
    ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
      deriv (p z.1) z.2 / (p z.1 z.2) ^ 2)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Ici 0) := by
  obtain ⟨hpMin2, _, _, hp_bounds, _, hp_cont, _, hpt_cont, _⟩ := hp
  refine hpt_cont.div (hp_cont.pow 2) fun z hz ↦ ?_
  have : 2 < p z.1 z.2 := by linarith [(hp_bounds z.1 hz.1 z.2 hz.2).1]
  positivity

private lemma continuousOn_pTerm {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {u u_t : ℝ → W1p0 volume Ω 2} {Tstar : ℝ}
    (hu_deriv : ∀ t ∈ Ico 0 Tstar, HasDerivAt u (u_t t) t) :
    ContinuousOn (fun s ↦ pTerm Ω p u s) (Ico 0 Tstar) := by
  have ⟨hpMin2, hpMinMax, hstar_lt, hp_bounds, _, hp_cont, _, hpt_cont, _⟩ := hp
  have hpMax_pos : 0 < pMax := by linarith
  set δ := (sobolevStar n - pMax) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hMax_δ : pMax + δ < sobolevStar n := by dsimp [δ]; linarith
  intro t₀ ht₀
  rw [ContinuousWithinAt, Filter.tendsto_iff_seq_tendsto]
  intro s hs
  rw [tendsto_nhdsWithin_iff] at hs
  obtain ⟨hs_tend, hs_mem⟩ := hs
  set T₁ := (t₀ + Tstar) / 2
  have hT₁_lt : t₀ < T₁ := by dsimp [T₁]; linarith [ht₀.2]
  have hcont_r : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
      deriv (p z.1) z.2 / (p z.1 z.2) ^ 2)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Icc 0 T₁) :=
    (continuousOn_deriv_p_div_sq_prod hp).mono (Set.prod_mono subset_rfl Icc_subset_Ici_self)
  obtain ⟨M, hM⟩ := (hΩ.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn hcont_r
  set M' := max M 0
  refine tendsto_of_subseq_tendsto fun ψ hψ ↦ ?_
  let s' : ℕ → ℝ := s ∘ ψ
  have hs'_tend : Tendsto s' atTop (𝓝 t₀) := hs_tend.comp hψ.tendsto_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hs_mem
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hs'_tend.eventually (gt_mem_nhds hT₁_lt))
  set N := max N₀ N₁
  let r : ℕ → ℝ := fun k ↦ s' (k + N)
  have hr_mem : ∀ k, r k ∈ Ico 0 Tstar := fun k ↦
    hN₀ (ψ (k + N)) ((le_max_left _ _).trans ((Nat.le_add_left _ _).trans (hψ.id_le _)))
  have hr_le : ∀ k, r k ≤ T₁ := fun k ↦
    (hN₁ (k + N) ((le_max_right _ _).trans (Nat.le_add_left _ _))).le
  have hr_tend : Tendsto r atTop (𝓝 t₀) := hs'_tend.comp (tendsto_add_atTop_nat N)
  have hv_tend := tendsto_diff_eLpNorm_of_hasDerivAt hn hΩ (by linarith) hMax_δ hu_deriv ht₀
    hr_tend
  obtain ⟨φ₀, G, hφ₀_mono, hG_mem, hG_nonneg, hG_ae_tend, hG_ae_bound⟩ :=
    exists_subseq_ae_tendsto_and_bound (by linarith : 1 ≤ pMax + δ)
      (fun k ↦ memLp_value_of_lt_sobolevStar hn (u (r k)) (by linarith) hMax_δ)
      (memLp_value_of_lt_sobolevStar hn (u t₀) (by linarith) hMax_δ) hv_tend
  refine ⟨fun k ↦ φ₀ k + N,
    strictMono_nat_of_lt_succ fun k ↦ Nat.add_lt_add_right (hφ₀_mono (Nat.lt_succ_self k)) N, ?_⟩
  have hsr : ∀ k, s (ψ (φ₀ k + N)) = r (φ₀ k) := fun _ ↦ rfl
  have hdom_int : IntegrableOn (fun x ↦ M' * (2 + (pMax / δ + 1) * G x ^ (pMax + δ)))
      (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    have hpow := hG_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      ENNReal.ofReal_ne_top
    have hpow' : Integrable (fun x ↦ G x ^ (pMax + δ))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      hpow.congr (.of_forall fun x ↦ by
        simp [Real.norm_of_nonneg (hG_nonneg x),
          ENNReal.toReal_ofReal (by linarith : 0 ≤ pMax + δ)])
    exact ((integrableOn_const hΩ.measure_lt_top.ne).add (hpow'.const_mul _)).const_mul M'
  simp only [Function.comp_def, pTerm_def]
  simp_rw [hsr]
  refine tendsto_integral_of_dominated_convergence
    (fun x ↦ M' * (2 + (pMax / δ + 1) * G x ^ (pMax + δ)))
    (fun k ↦ (integrable_pTerm hn hΩ hp u (hr_mem (φ₀ k)).1).aestronglyMeasurable)
    hdom_int (fun k ↦ ?_) ?_
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hG_ae_bound k] with x hx hGb
    have hxb := hp_bounds x (subset_closure hx) (r (φ₀ k)) (hr_mem (φ₀ k)).1
    have h1 : |deriv (p x) (r (φ₀ k)) / (p x (r (φ₀ k))) ^ 2| ≤ M' :=
      (hM (x, r (φ₀ k)) ⟨subset_closure hx, ⟨(hr_mem (φ₀ k)).1, hr_le (φ₀ k)⟩⟩).trans
        (le_max_left M 0)
    have h2 : |(p x (r (φ₀ k)) * Real.log |W1p.value (u (r (φ₀ k)) : W1p volume Ω 2) x| - 1) *
        |W1p.value (u (r (φ₀ k)) : W1p volume Ω 2) x| ^ p x (r (φ₀ k))| ≤
        2 + (pMax / δ + 1) * G x ^ (pMax + δ) :=
      (abs_rpow_mul_log_sub_one_le
        (abs_nonneg (W1p.value (u (r (φ₀ k)) : W1p volume Ω 2) x)) (by linarith) hxb.2 hδ).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) hGb (by linarith : 0 ≤ pMax + δ))
          (by positivity)) 2)
    rw [Real.norm_eq_abs, mul_assoc, abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_right M 0)
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hG_ae_tend] with x hx hvt
    have hr_sub : Tendsto (fun k ↦ r (φ₀ k)) atTop (𝓝 t₀) :=
      hr_tend.comp hφ₀_mono.tendsto_atTop
    have hr_nhds : Tendsto (fun k ↦ r (φ₀ k)) atTop (nhdsWithin t₀ (Ici 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hr_sub, Eventually.of_forall fun k ↦ (hr_mem (φ₀ k)).1⟩
    have hp_tend : Tendsto (fun k ↦ p x (r (φ₀ k))) atTop (𝓝 (p x t₀)) :=
      ((hp_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨subset_closure hx, hτ⟩).continuousWithinAt ht₀.1).tendsto.comp hr_nhds
    have hr_deriv_tend : Tendsto (fun k ↦ deriv (p x) (r (φ₀ k))) atTop (𝓝 (deriv (p x) t₀)) :=
      ((hpt_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨subset_closure hx, hτ⟩).continuousWithinAt ht₀.1).tendsto.comp hr_nhds
    exact tendsto_pTerm_integrand_ptwise hpMin2 hpMinMax
      (hp_bounds x (subset_closure hx) t₀ ht₀.1)
      (fun k ↦ hp_bounds x (subset_closure hx) (r (φ₀ k)) (hr_mem (φ₀ k)).1)
      hp_tend hr_deriv_tend hvt

private lemma continuousOn_sum4 {f₁ f₂ f₃ f₄ : ℝ → ℝ} {s : Set ℝ}
    (h1 : ContinuousOn f₁ s) (h2 : ContinuousOn f₂ s)
    (h3 : ContinuousOn f₃ s) (h4 : ContinuousOn f₄ s) :
    ContinuousOn (fun x ↦ f₁ x + f₂ x + f₃ x + f₄ x) s :=
  ((h1.add h2).add h3).add h4

/-- Continuity of the energy dissipation rate on $[0, T^*)$. -/
theorem continuousOn_energy_dissipation {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u u_t : ℝ → W1p0 volume Ω 2} {Tstar : ℝ}
    (hu : IsWeakSolution Ω p k u₀ u u_t Tstar) :
    ContinuousOn (fun s ↦
      ‖hardyL hn Ω (u_t s)‖ ^ 2 +
          ‖W1p.gradient (u_t s : W1p volume Ω 2)‖ ^ 2 +
        deriv k s * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (1 / p x s) * |W1p.value (u s : W1p volume Ω 2) x| ^ p x s) +
        k s * pTerm Ω p u s) (Ico 0 Tstar) := by
  obtain ⟨hk_diff, hk'_cont, _, _, _⟩ := hk
  obtain ⟨_, _, hu_deriv, hut_cont, _⟩ := hu
  have h1 : ContinuousOn (fun s ↦ ‖hardyL hn Ω (u_t s)‖ ^ 2) (Ico 0 Tstar) :=
    ((hardyL hn Ω).continuous.comp_continuousOn hut_cont).norm.pow 2
  have h2 : ContinuousOn (fun s ↦ ‖gradOp Ω (u_t s)‖ ^ 2) (Ico 0 Tstar) :=
    ((gradOp Ω).continuous.comp_continuousOn hut_cont).norm.pow 2
  have h3_int : ContinuousOn (fun s ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (1 / p x s) * |W1p.value (u s : W1p volume Ω 2) x| ^ p x s) (Ico 0 Tstar) := by
    intro t ht
    have hdw : HasDerivWithinAt (fun s ↦
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (1 / p x s) * |W1p.value (u s : W1p volume Ω 2) x| ^ p x s)
        ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            |W1p.value (u t : W1p volume Ω 2) x| ^ (p x t - 2) *
              W1p.value (u t : W1p volume Ω 2) x *
              W1p.value (u_t t : W1p volume Ω 2) x) + pTerm Ω p u t) (Ici 0) t := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      refine ((tendsto_space_energy_quotient hn hΩ hp hu_deriv ht).add
        (tendsto_time_energy_quotient hn hΩ hp u ht)).congr' ?_
      filter_upwards with s; simp [slope_def_field]; ring
    exact hdw.continuousWithinAt.mono Ico_subset_Ici_self
  have hk_cont : ContinuousOn k (Ico 0 Tstar) :=
    fun s hs ↦ (hk_diff s hs.1).continuousAt.continuousWithinAt
  have hp_cont := continuousOn_pTerm hn hΩ hp hu_deriv
  have h2' : ContinuousOn (fun s ↦ ‖W1p.gradient (u_t s : W1p volume Ω 2)‖ ^ 2) (Ico 0 Tstar) := by
    intro s hs
    have hs2 := h2 s hs
    rw [ContinuousWithinAt] at hs2 ⊢
    simpa only [gradOp_apply] using hs2
  have h3 : ContinuousOn (fun s ↦ deriv k s * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (1 / p x s) * |W1p.value (u s : W1p volume Ω 2) x| ^ p x s) (Ico 0 Tstar) :=
    (hk'_cont.mono Ico_subset_Ici_self).mul h3_int
  have h4 : ContinuousOn (fun s ↦ k s * pTerm Ω p u s) (Ico 0 Tstar) := hk_cont.mul hp_cont
  exact continuousOn_sum4 h1 h2' h3 h4

/-- Energy dissipation identity for a weak solution on $[0, T^*)$ (Lemma 2.4(1),
`\eqref{eq:energy-identity}`). -/
theorem energy_identity {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u u_t : ℝ → W1p0 volume Ω 2} {Tstar : ℝ}
    (hu : IsWeakSolution Ω p k u₀ u u_t Tstar) {t₀ : ℝ} (ht₀ : t₀ ∈ Ico 0 Tstar) :
    energyFunctional p k (u t₀) t₀ +
      ∫ s in (0 : ℝ)..t₀,
        (‖hardyL hn Ω (u_t s)‖ ^ 2 +
          ‖W1p.gradient (u_t s : W1p volume Ω 2)‖ ^ 2 +
          deriv k s * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            (1 / p x s) * |W1p.value (u s : W1p volume Ω 2) x| ^ p x s) +
          k s * pTerm Ω p u s) =
      energyFunctional p k u₀ 0 := by
  have hu0 : u 0 = u₀ := hu.2.1
  have hsub : Icc 0 t₀ ⊆ Ico 0 Tstar := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht₀.2⟩
  have hcont : ContinuousOn (fun s ↦ energyFunctional p k (u s) s) (Icc 0 t₀) :=
    fun s hs ↦
      ((energyFunctional_hasDerivWithinAt hn hΩ hp hk hu (hsub hs)).continuousWithinAt).mono
        Icc_subset_Ici_self
  have hd : ∀ s ∈ Ioo 0 t₀, HasDerivWithinAt (fun τ ↦ energyFunctional p k (u τ) τ)
      (-(‖hardyL hn Ω (u_t s)‖ ^ 2 + ‖W1p.gradient (u_t s : W1p volume Ω 2)‖ ^ 2 +
          deriv k s * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            (1 / p x s) * |W1p.value (u s : W1p volume Ω 2) x| ^ p x s) +
          k s * pTerm Ω p u s)) (Ioi s) s :=
    fun s hs ↦ (energyFunctional_hasDerivAt hn hΩ hp hk hu
      ⟨hs.1, hs.2.trans ht₀.2⟩).hasDerivWithinAt
  have hint : IntervalIntegrable (fun s ↦
      -(‖hardyL hn Ω (u_t s)‖ ^ 2 + ‖W1p.gradient (u_t s : W1p volume Ω 2)‖ ^ 2 +
          deriv k s * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            (1 / p x s) * |W1p.value (u s : W1p volume Ω 2) x| ^ p x s) +
          k s * pTerm Ω p u s)) volume 0 t₀ :=
    ((continuousOn_energy_dissipation hn hΩ hp hk hu).neg.mono hsub).intervalIntegrable_of_Icc ht₀.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht₀.1 hcont hd hint
  rw [intervalIntegral.integral_neg, hu0] at hftc
  linarith

end Papers.arxiv_2506_04498
