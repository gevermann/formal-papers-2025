module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Ernesto A. Borrego
   Rodriguez, Adriana C. Briozzo, Colin Rogers, "A class of moving boundary problems with an
   exponential source term", arXiv:2501.08746v1, https://arxiv.org/abs/2501.08746v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08746.CalculusHelpers
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Parabolic Minimum Principle and Lemma 2.1 Sign Properties (`arXiv:2501.08746`)

This module formalizes the parabolic minimum principle on moving boundary domains and Lemma 2.1
(`\label{signos}`, `main.tex:143-152`) of `arXiv:2501.08746` under standard Lean axioms.

## Main results

* `Papers.«arxiv-2501.08746».parabolic_minimum_principle_on_moving_domain`: weak one-dimensional
  parabolic minimum principle on bounded moving domains `D_T ∪ B_T`.
* `Papers.«arxiv-2501.08746».lemma_2_1_signos_nonneg`: nonnegativity `w(z, t) ≥ 0` on `D_T ∪ B_T`
  for classical solutions of `(P_1)` without requiring `w_m(0) > 0`.
* `Papers.«arxiv-2501.08746».lemma_2_1_signos_pos_of_nonneg`: strict positivity `w(z, t) > 0` for
  all `t > 0` in `D_T ∪ B_T` without requiring `w_m(0) > 0`, via an explicit subsolution barrier.
* `Papers.«arxiv-2501.08746».lemma_2_1_signos_pos`: strict positivity `w(z, t) > 0` throughout
  `D_T ∪ B_T` (including `t = 0`) when `w_m(0) > 0` and `w(0, 0) = v(0)`.
* `Papers.«arxiv-2501.08746».partialSpace_at_boundary_nonpos_of_deriv_nonneg`,
  `Papers.«arxiv-2501.08746».lemma_2_1_signos_partialSpace_nonpos`,
  `Papers.«arxiv-2501.08746».lemma_2_1_signos`: nonpositivity `w_z(z, t) ≤ 0` on `D_T ∪ B_T`
  under lateral boundary flux nonpositivity.
* `Papers.«arxiv-2501.08746».lemma_2_1_signos_nonvacuous`: explicit smooth non-vacuity witness
  for `lemma_2_1_signos` on `D_1 ∪ B_1`.
* `Papers.«arxiv-2501.08746».lemma_2_1_signos_false_without_boundary_flux_sign`: globally
  smooth counterexample disproving `w_z ≤ 0` without lateral boundary flux nonpositivity at `z = 0`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology

namespace Papers.arxiv_2501_08746

private theorem deriv2_nonneg_of_isLocalMin {f : ℝ → ℝ} {z₀ : ℝ}
    (hmin : IsLocalMin f z₀)
    (hdiff_nhds : ∀ᶠ ξ in 𝓝 z₀, DifferentiableAt ℝ f ξ)
    (hdiff2 : DifferentiableAt ℝ (deriv f) z₀) :
    0 ≤ deriv (deriv f) z₀ := by
  by_contra hlt
  push Not at hlt
  have hd0 : deriv f z₀ = 0 := hmin.deriv_eq_zero
  have hslope : ∀ᶠ h in 𝓝 (0 : ℝ), 0 < h → h⁻¹ * (deriv f (z₀ + h) - deriv f z₀) < 0 := by
    simpa [smul_eq_mul] using eventually_nhdsWithin_iff.mp
      (hdiff2.hasDerivAt.tendsto_slope_zero_right.eventually (gt_mem_nhds hlt))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := (nhds_basis_Ioo_pos z₀).eventually_iff.mp (hmin.and hdiff_nhds)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := (nhds_basis_Ioo_pos (0 : ℝ)).eventually_iff.mp hslope
  set δ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  have hIcc_mem : ∀ ξ ∈ Icc z₀ (z₀ + δ / 2), ξ ∈ Ioo (z₀ - δ₁) (z₀ + δ₁) := fun ξ hξ ↦
    ⟨by linarith [hξ.1, min_le_left δ₁ δ₂], by linarith [hξ.2, min_le_left δ₁ δ₂]⟩
  obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope f (by linarith : z₀ < z₀ + δ / 2)
    (fun ξ hξ ↦ (hδ₁ (hIcc_mem ξ hξ)).2.continuousAt.continuousWithinAt)
    (fun ξ hξ ↦ (hδ₁ (hIcc_mem ξ (Ioo_subset_Icc_self hξ))).2.differentiableWithinAt)
  have hc_h_pos : 0 < c - z₀ := sub_pos.mpr hc.1
  have hneg_mul := hδ₂ (show c - z₀ ∈ Ioo (0 - δ₂) (0 + δ₂) from
    ⟨by linarith [min_le_right δ₁ δ₂], by linarith [hc.2, min_le_right δ₁ δ₂]⟩) hc_h_pos
  have hfc_neg : deriv f c < 0 := by
    have hsub : z₀ + (c - z₀) = c := by ring
    rw [hsub, hd0, sub_zero] at hneg_mul
    have hinv_pos : 0 < (c - z₀)⁻¹ := inv_pos.mpr hc_h_pos
    nlinarith
  have hf_ge : f z₀ ≤ f (z₀ + δ / 2) := (hδ₁ (hIcc_mem _ ⟨by linarith, le_rfl⟩)).1
  have hslope_nonneg : 0 ≤ (f (z₀ + δ / 2) - f z₀) / (z₀ + δ / 2 - z₀) :=
    div_nonneg (sub_nonneg.mpr hf_ge) (by linarith)
  linarith

private theorem parabolic_minimum_principle_on_moving_domain_Ico
    {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {a T c : ℝ}
    (hs_cont : ContinuousOn s (Ico a T))
    (hw_cont : ContinuousOn (Function.uncurry w)
      ({p : ℝ × ℝ | a < p.2 ∧ p.2 < T ∧ 0 < p.1 ∧ p.1 < s p.2} ∪
        {p : ℝ × ℝ | (a ≤ p.2 ∧ p.2 < T ∧ (p.1 = 0 ∨ p.1 = s p.2)) ∨
          (p.2 = a ∧ 0 ≤ p.1 ∧ p.1 ≤ s a)}))
    (h_heat : ∀ p ∈ {p : ℝ × ℝ | a < p.2 ∧ p.2 < T ∧ 0 < p.1 ∧ p.1 < s p.2},
      partialSpace2 w p.1 p.2 = partialTime w p.1 p.2)
    (hd_z : ∀ p ∈ {p : ℝ × ℝ | a < p.2 ∧ p.2 < T ∧ 0 < p.1 ∧ p.1 < s p.2},
      DifferentiableAt ℝ (fun ξ ↦ w ξ p.2) p.1)
    (hd_zz : ∀ p ∈ {p : ℝ × ℝ | a < p.2 ∧ p.2 < T ∧ 0 < p.1 ∧ p.1 < s p.2},
      DifferentiableAt ℝ (fun ξ ↦ partialSpace w ξ p.2) p.1)
    (hd_t : ∀ p ∈ {p : ℝ × ℝ | a < p.2 ∧ p.2 < T ∧ 0 < p.1 ∧ p.1 < s p.2},
      DifferentiableAt ℝ (fun τ ↦ w p.1 τ) p.2)
    (hbound : ∀ p ∈ {p : ℝ × ℝ | (a ≤ p.2 ∧ p.2 < T ∧ (p.1 = 0 ∨ p.1 = s p.2)) ∨
        (p.2 = a ∧ 0 ≤ p.1 ∧ p.1 ≤ s a)}, c ≤ w p.1 p.2) :
    ∀ p ∈ {p : ℝ × ℝ | a < p.2 ∧ p.2 < T ∧ 0 < p.1 ∧ p.1 < s p.2} ∪
        {p : ℝ × ℝ | (a ≤ p.2 ∧ p.2 < T ∧ (p.1 = 0 ∨ p.1 = s p.2)) ∨
          (p.2 = a ∧ 0 ≤ p.1 ∧ p.1 ≤ s a)}, c ≤ w p.1 p.2 := by
  let dom : Set (ℝ × ℝ) := {p : ℝ × ℝ | a < p.2 ∧ p.2 < T ∧ 0 < p.1 ∧ p.1 < s p.2}
  let bdry : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | (a ≤ p.2 ∧ p.2 < T ∧ (p.1 = 0 ∨ p.1 = s p.2)) ∨
      (p.2 = a ∧ 0 ≤ p.1 ∧ p.1 ≤ s a)}
  change ∀ p ∈ dom ∪ bdry, c ≤ w p.1 p.2
  intro p hp
  rcases hp with hpD | hpB
  · rcases hpD with ⟨ht_gt, ht_lt, hz_pos, hz_lt⟩
    set z₀ := p.1
    set t₀ := p.2
    let K : Set (ℝ × ℝ) := {q : ℝ × ℝ | a ≤ q.2 ∧ q.2 ≤ t₀ ∧ 0 ≤ q.1 ∧ q.1 ≤ s q.2}
    have hK_sub_dom : K ⊆ dom ∪ bdry := by
      rintro q ⟨hq2_ge, hq2_le, hq1_ge, hq1_le⟩
      have hq2_lt : q.2 < T := lt_of_le_of_lt hq2_le ht_lt
      by_cases hq2_eq : q.2 = a
      · exact Or.inr (Or.inr ⟨hq2_eq, hq1_ge, hq2_eq ▸ hq1_le⟩)
      · have hq2_gt : a < q.2 := lt_of_le_of_ne hq2_ge (Ne.symm hq2_eq)
        by_cases hq1_0 : q.1 = 0
        · exact Or.inr (Or.inl ⟨hq2_ge, hq2_lt, Or.inl hq1_0⟩)
        · by_cases hq1_s : q.1 = s q.2
          · exact Or.inr (Or.inl ⟨hq2_ge, hq2_lt, Or.inr hq1_s⟩)
          · exact Or.inl ⟨hq2_gt, hq2_lt, lt_of_le_of_ne hq1_ge (Ne.symm hq1_0),
              lt_of_le_of_ne hq1_le hq1_s⟩
    have hs_Icc : ContinuousOn s (Icc a t₀) :=
      hs_cont.mono fun τ hτ ↦ ⟨hτ.1, lt_of_le_of_lt hτ.2 ht_lt⟩
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hs_Icc).bddAbove
    let B : Set (ℝ × ℝ) := Icc 0 (max M 0) ×ˢ Icc a t₀
    have hK_eq : K = B ∩ (fun q : ℝ × ℝ ↦ q.1 - s q.2) ⁻¹' Iic 0 := by
      ext q
      simp only [K, B, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_Icc, mem_preimage, mem_Iic,
        sub_nonpos]
      exact ⟨fun ⟨h2g, h2l, h1g, h1l⟩ ↦ ⟨⟨⟨h1g, le_trans h1l (le_trans
          (hM ⟨q.2, ⟨h2g, h2l⟩, rfl⟩) (le_max_left M 0))⟩, ⟨h2g, h2l⟩⟩, h1l⟩,
        fun ⟨⟨⟨h1g, _⟩, ⟨h2g, h2l⟩⟩, h1l⟩ ↦ ⟨h2g, h2l, h1g, h1l⟩⟩
    have hK_closed : IsClosed K := by
      rw [hK_eq]
      exact (continuous_fst.continuousOn.sub
        (hs_Icc.comp continuous_snd.continuousOn
          fun _ hq ↦ (mem_prod.mp hq).2)).preimage_isClosed_of_isClosed
        (isClosed_Icc.prod isClosed_Icc) isClosed_Iic
    have hK_compact : IsCompact K := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      hK_closed (by rw [hK_eq]; exact inter_subset_left)
    have hp_K : (z₀, t₀) ∈ K := ⟨le_of_lt ht_gt, le_rfl, le_of_lt hz_pos, le_of_lt hz_lt⟩
    have hle_eps : ∀ ε : ℝ, 0 < ε → c ≤ w z₀ t₀ + ε * (t₀ - a) := by
      intro ε hε
      obtain ⟨q, hq_K, hq_min⟩ := hK_compact.exists_isMinOn ⟨(z₀, t₀), hp_K⟩
        ((hw_cont.mono hK_sub_dom).add
          (continuousOn_const.mul (continuous_snd.continuousOn.sub continuousOn_const)))
      have hq_min' : ∀ r ∈ K, w q.1 q.2 + ε * (q.2 - a) ≤ w r.1 r.2 + ε * (r.2 - a) :=
        fun r hr ↦ isMinOn_iff.mp hq_min r hr
      have hq_B : q ∈ bdry := by
        rcases hK_sub_dom hq_K with hqD | hqB
        · exfalso
          rcases hqD with ⟨hq2_gt, hq2_lt, hq1_pos, hq1_lt⟩
          have hloc_min_z : IsLocalMin (fun ξ ↦ w ξ q.2) q.1 := by
            filter_upwards [Ioo_mem_nhds hq1_pos hq1_lt] with ξ hξ
            have hle := hq_min' (ξ, q.2) ⟨hq_K.1, hq_K.2.1, le_of_lt hξ.1, le_of_lt hξ.2⟩
            linarith
          have hdiff_nhds_z : ∀ᶠ ξ in 𝓝 q.1, DifferentiableAt ℝ (fun x ↦ w x q.2) ξ := by
            filter_upwards [Ioo_mem_nhds hq1_pos hq1_lt] with ξ hξ
            exact hd_z (ξ, q.2) ⟨hq2_gt, hq2_lt, hξ.1, hξ.2⟩
          have hdiff2_z : DifferentiableAt ℝ (deriv (fun ξ ↦ w ξ q.2)) q.1 := by
            have hfn : deriv (fun ξ ↦ w ξ q.2) = fun ξ ↦ partialSpace w ξ q.2 :=
              funext fun ξ ↦ (partialSpace_apply w ξ q.2).symm
            rw [hfn]
            exact hd_zz q ⟨hq2_gt, hq2_lt, hq1_pos, hq1_lt⟩
          have hwt_nonneg : 0 ≤ partialTime w q.1 q.2 := by
            rw [← h_heat q ⟨hq2_gt, hq2_lt, hq1_pos, hq1_lt⟩, partialSpace2_apply]
            exact deriv2_nonneg_of_isLocalMin hloc_min_z hdiff_nhds_z hdiff2_z
          have hφ_deriv :
              HasDerivAt (fun τ ↦ w q.1 τ + ε * (τ - a)) (partialTime w q.1 q.2 + ε) q.2 := by
            have h1 := hasDerivAt_partialTime (hd_t q ⟨hq2_gt, hq2_lt, hq1_pos, hq1_lt⟩)
            have h2 : HasDerivAt (fun τ ↦ ε * (τ - a)) ε q.2 := by
              simpa using ((hasDerivAt_id q.2).sub_const a).const_mul ε
            exact h1.add h2
          have hs_contAt : ContinuousAt s q.2 :=
            hs_cont.continuousAt (Ico_mem_nhds_iff.mpr ⟨hq2_gt, hq2_lt⟩)
          have hshift : Tendsto (fun h : ℝ ↦ q.2 + h) (𝓝 (0 : ℝ)) (𝓝 q.2) := by
            simpa only [add_zero] using (continuous_const_add q.2).tendsto 0
          have hnhds_t : ∀ᶠ h in 𝓝[<] (0 : ℝ), a < q.2 + h ∧ q.1 < s (q.2 + h) :=
            nhdsWithin_le_nhds (hshift.eventually
              ((lt_mem_nhds hq2_gt).and (hs_contAt.eventually (lt_mem_nhds hq1_lt))))
          have hslope_le : ∀ᶠ h in 𝓝[<] (0 : ℝ),
              h⁻¹ • ((w q.1 (q.2 + h) + ε * (q.2 + h - a)) -
                (w q.1 q.2 + ε * (q.2 - a))) ≤ 0 := by
            filter_upwards [hnhds_t, self_mem_nhdsWithin] with h ⟨hgt, hlt⟩ hneg
            have hneg' : h < 0 := mem_Iio.mp hneg
            have hmin_h := hq_min' (q.1, q.2 + h)
              ⟨le_of_lt hgt, by dsimp only; linarith [hq_K.2.1], hq_K.2.2.1, le_of_lt hlt⟩
            rw [smul_eq_mul]
            exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt (inv_lt_zero.mpr hneg'))
              (sub_nonneg.mpr hmin_h)
          have hwt_eps_le := le_of_tendsto hφ_deriv.tendsto_slope_zero_left hslope_le
          linarith
        · exact hqB
      have hmin_p := hq_min' (z₀, t₀) hp_K
      have hmul_nonneg : 0 ≤ ε * (q.2 - a) := mul_nonneg (le_of_lt hε) (sub_nonneg.mpr hq_K.1)
      linarith [hbound q hq_B]
    have hta_pos : 0 < t₀ - a := sub_pos.mpr ht_gt
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have h := hle_eps (δ / (t₀ - a)) (div_pos hδ hta_pos)
    rw [div_mul_cancel₀ δ (ne_of_gt hta_pos)] at h
    exact h
  · exact hbound p hpB

/-- One-dimensional weak parabolic minimum principle on a bounded moving domain `D_T ∪ B_T`:
if `s` is continuous on `[0, T)` with `s(0) = 0`, `w` is continuous on `D_T ∪ B_T` and solves
`w_{zz} = w_t` classically in `D_T`, and `w ≥ c` on the lateral parabolic boundary `B_T`, then
`w ≥ c` throughout `D_T ∪ B_T`. -/
theorem parabolic_minimum_principle_on_moving_domain {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {T c : ℝ}
    (hs_zero : s 0 = 0)
    (hs_cont : ContinuousOn s (Ico 0 T))
    (hw_cont : ContinuousOn (Function.uncurry w)
      (boundedMovingDomain s T ∪ parabolicBoundary s T))
    (h_heat : ∀ p ∈ boundedMovingDomain s T, partialSpace2 w p.1 p.2 = partialTime w p.1 p.2)
    (hd_z : ∀ p ∈ boundedMovingDomain s T, DifferentiableAt ℝ (fun ξ ↦ w ξ p.2) p.1)
    (hd_zz : ∀ p ∈ boundedMovingDomain s T,
      DifferentiableAt ℝ (fun ξ ↦ partialSpace w ξ p.2) p.1)
    (hd_t : ∀ p ∈ boundedMovingDomain s T, DifferentiableAt ℝ (fun τ ↦ w p.1 τ) p.2)
    (hbound : ∀ p ∈ parabolicBoundary s T, c ≤ w p.1 p.2) :
    ∀ p ∈ boundedMovingDomain s T ∪ parabolicBoundary s T, c ≤ w p.1 p.2 := by
  intro p hp
  have hT : 0 < T := by
    rcases hp with hpD | hpB
    · rw [mem_boundedMovingDomain_iff] at hpD; linarith [hpD.1, hpD.2.1]
    · rw [mem_parabolicBoundary_iff] at hpB; linarith [hpB.1, hpB.2.1]
  have hdom_eq :
      {p : ℝ × ℝ | (0 : ℝ) < p.2 ∧ p.2 < T ∧ 0 < p.1 ∧ p.1 < s p.2} =
        boundedMovingDomain s T := by
    ext q; simp [mem_boundedMovingDomain_iff]
  have hbdry_eq :
      {p : ℝ × ℝ | (0 ≤ p.2 ∧ p.2 < T ∧ (p.1 = 0 ∨ p.1 = s p.2)) ∨
        (p.2 = 0 ∧ 0 ≤ p.1 ∧ p.1 ≤ s 0)} = parabolicBoundary s T := by
    ext q
    rw [mem_parabolicBoundary_iff]
    constructor
    · rintro (h | ⟨hq2, hq1_ge, hq1_le⟩)
      · exact h
      · have hq1 : q.1 = 0 := by linarith [hs_zero]
        exact ⟨hq2.ge, hq2 ▸ hT, Or.inl hq1⟩
    · exact fun h ↦ Or.inl h
  have hp' : p ∈ {p : ℝ × ℝ | (0 : ℝ) < p.2 ∧ p.2 < T ∧ 0 < p.1 ∧ p.1 < s p.2} ∪
      {p : ℝ × ℝ | (0 ≤ p.2 ∧ p.2 < T ∧ (p.1 = 0 ∨ p.1 = s p.2)) ∨
        (p.2 = 0 ∧ 0 ≤ p.1 ∧ p.1 ≤ s 0)} := by
    rwa [hdom_eq, hbdry_eq]
  exact parabolic_minimum_principle_on_moving_domain_Ico (a := 0) hs_cont
    (by rwa [hdom_eq, hbdry_eq]) (fun q hq ↦ h_heat q (hdom_eq ▸ hq))
    (fun q hq ↦ hd_z q (hdom_eq ▸ hq)) (fun q hq ↦ hd_zz q (hdom_eq ▸ hq))
    (fun q hq ↦ hd_t q (hdom_eq ▸ hq)) (fun q hq ↦ hbound q (hbdry_eq ▸ hq)) p hp'

/-- Continuity of `s` on `[0, T)` from right-continuity at `0` and `IsProblemP1Solution`. -/
theorem IsProblemP1Solution.continuousOn_s_Ico {L v w_m : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hP1 : IsProblemP1Solution L v w_m w s) (hs_cont0 : ContinuousWithinAt s (Ici 0) 0) (T : ℝ) :
    ContinuousOn s (Ico 0 T) := by
  have hs_diff := (isProblemP1Solution_iff.mp hP1).2.1
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · exact hs_cont0.mono Ico_subset_Ici_self
  · exact (hs_diff t ht_pos).continuousAt.continuousWithinAt

/-- Nonnegativity `w(z, t) ≥ 0` on `D_T ∪ B_T` for classical solutions of `(P_1)` without requiring
`w_m(0) > 0` or a separate value assumption at `(0, 0)`. -/
theorem lemma_2_1_signos_nonneg {L v w_m : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {T : ℝ}
    (hAdm : IsAdmissibleStefanCoeffs L v w_m)
    (hP1 : IsProblemP1Solution L v w_m w s)
    (hs_cont : ContinuousOn s (Ico 0 T))
    (hw_cont : ContinuousOn (Function.uncurry w)
      (boundedMovingDomain s T ∪ parabolicBoundary s T))
    {p : ℝ × ℝ} (hp : p ∈ boundedMovingDomain s T ∪ parabolicBoundary s T) :
    0 ≤ w p.1 p.2 := by
  have hT : 0 < T := by
    rcases hp with hpD | hpB
    · rw [mem_boundedMovingDomain_iff] at hpD; linarith [hpD.1, hpD.2.1]
    · rw [mem_parabolicBoundary_iff] at hpB; linarith [hpB.1, hpB.2.1]
  rcases isProblemP1Solution_iff.mp hP1 with
    ⟨_, _, hw_reg, h_heat, _, hws, hw0, hs_zero⟩
  rcases isClassicalHeatRegOn_iff.mp hw_reg with ⟨_, _, _, _, hw_diff⟩
  have hD_sub : boundedMovingDomain s T ⊆ movingDomain s := fun q hq ↦ by
    rw [mem_boundedMovingDomain_iff] at hq
    exact mem_movingDomain_iff.mpr ⟨hq.1, hq.2.2⟩
  have hw00_nonneg : 0 ≤ w 0 0 := by
    have hf_cont : ContinuousOn (fun τ ↦ w 0 τ) (Ico 0 T) :=
      hw_cont.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦
        Or.inr (mem_parabolicBoundary_iff.mpr ⟨hτ.1, hτ.2, Or.inl rfl⟩)
    have h_tend : Tendsto (fun τ ↦ w 0 τ) (𝓝[Ioo 0 T] 0) (𝓝 (w 0 0)) :=
      (hf_cont 0 ⟨le_rfl, hT⟩).mono_left (nhdsWithin_mono 0 Ioo_subset_Ico_self)
    have hne : (𝓝[Ioo (0 : ℝ) T] 0).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo hT.ne]; exact ⟨le_rfl, hT.le⟩)
    have h_ev : ∀ᶠ τ in 𝓝[Ioo 0 T] 0, 0 ≤ w 0 τ :=
      eventually_nhdsWithin_of_forall fun τ hτ ↦ by
        rw [hw0 τ hτ.1]; exact (hAdm.v_pos hτ.1).le
    exact ge_of_tendsto h_tend h_ev
  refine parabolic_minimum_principle_on_moving_domain hs_zero hs_cont hw_cont
    (fun q hq ↦ by
      rcases mem_boundedMovingDomain_iff.mp hq with ⟨h1, _, h3, h4⟩
      exact h_heat q.1 q.2 h1 h3 h4)
    (fun q hq ↦ (hw_diff q (hD_sub hq)).1)
    (fun q hq ↦ (hw_diff q (hD_sub hq)).2.2)
    (fun q hq ↦ (hw_diff q (hD_sub hq)).2.1)
    (fun q hq ↦ ?_) p hp
  rcases mem_parabolicBoundary_iff.mp hq with ⟨h0, _, hq0 | hqs⟩
  · rcases eq_or_lt_of_le h0 with h0' | hpos
    · rw [hq0, ← h0']; exact hw00_nonneg
    · rw [hq0, hw0 q.2 hpos]; exact (hAdm.v_pos hpos).le
  · rcases eq_or_lt_of_le h0 with h0' | hpos
    · rw [hqs, ← h0', hs_zero]; exact hw00_nonneg
    · rw [hqs, hws q.2 hpos]; exact (hAdm.wm_pos hpos).le

/-- Strict positivity `w(z, t) > 0` for all points `(z, t) ∈ D_T ∪ B_T` with `t > 0`, without
requiring `w_m(0) > 0` or `w(0, 0) = v(0)`, proved via an explicit heat-equation subsolution
barrier on `[t / 2, (t + T) / 2)`. -/
theorem lemma_2_1_signos_pos_of_nonneg {L v w_m : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    {s : ℝ → ℝ} {T : ℝ}
    (hAdm : IsAdmissibleStefanCoeffs L v w_m)
    (hP1 : IsProblemP1Solution L v w_m w s)
    (hs_cont : ContinuousOn s (Ico 0 T))
    (hw_cont : ContinuousOn (Function.uncurry w)
      (boundedMovingDomain s T ∪ parabolicBoundary s T))
    {p : ℝ × ℝ} (hp : p ∈ boundedMovingDomain s T ∪ parabolicBoundary s T)
    (hp_pos : 0 < p.2) :
    0 < w p.1 p.2 := by
  have hw_nonneg : ∀ q ∈ boundedMovingDomain s T ∪ parabolicBoundary s T, 0 ≤ w q.1 q.2 :=
    fun q hq ↦ lemma_2_1_signos_nonneg hAdm hP1 hs_cont hw_cont hq
  rcases isProblemP1Solution_iff.mp hP1 with
    ⟨hs_pos, _, hw_reg, h_heat, _, hws, hw0, _⟩
  rcases isClassicalHeatRegOn_iff.mp hw_reg with ⟨_, _, _, _, hw_diff⟩
  rcases hp with hpD | hpB
  · rw [mem_boundedMovingDomain_iff] at hpD
    rcases hpD with ⟨_, ht_lt, hz_pos, hz_lt⟩
    let z₀ := p.1
    let t₀ := p.2
    let ε := t₀ / 2
    let T' := (t₀ + T) / 2
    have hε_pos : 0 < ε := half_pos hp_pos
    have hε_lt : ε < t₀ := half_lt_self hp_pos
    have hT'_gt : t₀ < T' := by dsimp only [T']; linarith
    have hT'_lt : T' < T := by dsimp only [T']; linarith
    have hε_lt_T : ε < T := hε_lt.trans (hT'_gt.trans hT'_lt)
    have hIcc_Ioi : Icc ε T' ⊆ Ioi 0 := fun τ hτ ↦ lt_of_lt_of_le hε_pos hτ.1
    have hIcc_Ico : Icc ε T' ⊆ Ico 0 T := fun τ hτ ↦
      ⟨le_of_lt (lt_of_lt_of_le hε_pos hτ.1), lt_of_le_of_lt hτ.2 hT'_lt⟩
    have hne_Icc : (Icc ε T').Nonempty := ⟨ε, left_mem_Icc.mpr (hε_lt.trans hT'_gt).le⟩
    obtain ⟨t₁, ht₁_mem, ht₁_min⟩ := isCompact_Icc.exists_isMinOn hne_Icc
      (hAdm.continuousOn_v.mono hIcc_Ioi)
    obtain ⟨t₂, ht₂_mem, ht₂_min⟩ := isCompact_Icc.exists_isMinOn hne_Icc
      (hAdm.continuousOn_wm.mono hIcc_Ioi)
    let c := min (v t₁) (w_m t₂)
    have hc_pos : 0 < c := lt_min (hAdm.v_pos (hIcc_Ioi ht₁_mem)) (hAdm.wm_pos (hIcc_Ioi ht₂_mem))
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn
      (hs_cont.mono hIcc_Ico)).bddAbove
    let M := max M₀ z₀ + 1
    have hz₀_le_M : z₀ ≤ M := le_trans (le_max_right M₀ z₀) (by dsimp only [M]; linarith)
    have hM_pos : 0 < M := lt_of_lt_of_le hz_pos hz₀_le_M
    have hs_le_M : ∀ τ ∈ Icc ε T', s τ ≤ M := fun τ hτ ↦
      le_trans (hM₀ ⟨τ, hτ, rfl⟩) (le_trans (le_max_left M₀ z₀) (by dsimp only [M]; linarith))
    let μ := (M + 1) / (t₀ - ε)
    have hμ_pos : 0 < μ := div_pos (by linarith [hM_pos]) (sub_pos.mpr hε_lt)
    let D_den := 2 * Real.exp (μ ^ 2 * (T' - ε) + μ * M) + 1
    have hD_pos : 0 < D_den := by positivity
    let α := c / D_den
    have hα_pos : 0 < α := div_pos hc_pos hD_pos
    let φ : ℝ → ℝ := fun z ↦ Real.exp (μ * (z - z₀)) + Real.exp (-μ * (z - z₀))
    let g : ℝ → ℝ → ℝ := fun z t ↦ α * (Real.exp (μ ^ 2 * (t - ε)) * φ z - 2 * Real.exp (μ * M))
    have hφ_deriv1 : ∀ z,
        HasDerivAt φ (μ * Real.exp (μ * (z - z₀)) - μ * Real.exp (-μ * (z - z₀))) z := fun z ↦ by
      have h1 : HasDerivAt (fun ξ ↦ Real.exp (μ * (ξ - z₀)))
          (Real.exp (μ * (z - z₀)) * (μ * 1)) z :=
        (((hasDerivAt_id z).sub_const z₀).const_mul μ).exp
      have h2 : HasDerivAt (fun ξ ↦ Real.exp (-μ * (ξ - z₀)))
          (Real.exp (-μ * (z - z₀)) * (-μ * 1)) z :=
        (((hasDerivAt_id z).sub_const z₀).const_mul (-μ)).exp
      convert h1.add h2 using 1
      ring
    have hφ_deriv2 : ∀ z,
        HasDerivAt (fun ξ ↦ μ * Real.exp (μ * (ξ - z₀)) - μ * Real.exp (-μ * (ξ - z₀)))
          (μ ^ 2 * φ z) z := fun z ↦ by
      have h1 : HasDerivAt (fun ξ ↦ μ * Real.exp (μ * (ξ - z₀)))
          (μ * (Real.exp (μ * (z - z₀)) * (μ * 1))) z :=
        ((((hasDerivAt_id z).sub_const z₀).const_mul μ).exp).const_mul μ
      have h2 : HasDerivAt (fun ξ ↦ μ * Real.exp (-μ * (ξ - z₀)))
          (μ * (Real.exp (-μ * (z - z₀)) * (-μ * 1))) z :=
        ((((hasDerivAt_id z).sub_const z₀).const_mul (-μ)).exp).const_mul μ
      convert h1.sub h2 using 1
      dsimp only [φ]
      ring
    have hg_deriv_z : ∀ z t,
        HasDerivAt (fun ξ ↦ g ξ t)
          (α * Real.exp (μ ^ 2 * (t - ε)) *
            (μ * Real.exp (μ * (z - z₀)) - μ * Real.exp (-μ * (z - z₀)))) z := fun z t ↦ by
      have h1 := ((hφ_deriv1 z).const_mul (Real.exp (μ ^ 2 * (t - ε)))).sub_const
        (2 * Real.exp (μ * M))
      convert h1.const_mul α using 1
      ring
    have hg_partialSpace : ∀ z t,
        partialSpace g z t =
          α * Real.exp (μ ^ 2 * (t - ε)) *
            (μ * Real.exp (μ * (z - z₀)) - μ * Real.exp (-μ * (z - z₀))) := fun z t ↦ by
      rw [partialSpace_apply]; exact (hg_deriv_z z t).deriv
    have hg_deriv_zz : ∀ z t,
        HasDerivAt (fun ξ ↦ partialSpace g ξ t)
          (α * Real.exp (μ ^ 2 * (t - ε)) * (μ ^ 2 * φ z)) z := fun z t ↦ by
      rw [show (fun ξ ↦ partialSpace g ξ t) = fun ξ ↦
          α * Real.exp (μ ^ 2 * (t - ε)) *
            (μ * Real.exp (μ * (ξ - z₀)) - μ * Real.exp (-μ * (ξ - z₀))) from
        funext (hg_partialSpace · t)]
      exact (hφ_deriv2 z).const_mul (α * Real.exp (μ ^ 2 * (t - ε)))
    have hg_deriv_t : ∀ z t,
        HasDerivAt (fun τ ↦ g z τ)
          (α * (μ ^ 2 * Real.exp (μ ^ 2 * (t - ε)) * φ z)) t := fun z t ↦ by
      have h1 : HasDerivAt (fun τ ↦ Real.exp (μ ^ 2 * (τ - ε)))
          (Real.exp (μ ^ 2 * (t - ε)) * (μ ^ 2 * 1)) t :=
        (((hasDerivAt_id t).sub_const ε).const_mul (μ ^ 2)).exp
      have h2 := ((h1.mul_const (φ z)).sub_const (2 * Real.exp (μ * M))).const_mul α
      convert h2 using 1
      ring
    have hφ_bound : ∀ z ∈ Icc 0 M, φ z ≤ 2 * Real.exp (μ * M) := fun z hz ↦ by
      have h1 : μ * (z - z₀) ≤ μ * M :=
        mul_le_mul_of_nonneg_left (by linarith [hz.2, hz_pos]) hμ_pos.le
      have h2 : -μ * (z - z₀) ≤ μ * M := by
        rw [show -μ * (z - z₀) = μ * (z₀ - z) by ring]
        exact mul_le_mul_of_nonneg_left (by linarith [hz.1, hz₀_le_M]) hμ_pos.le
      have he1 := Real.exp_le_exp.mpr h1
      have he2 := Real.exp_le_exp.mpr h2
      dsimp only [φ]
      linarith
    have hg_bound_eps : ∀ z ∈ Icc 0 M, g z ε ≤ 0 := fun z hz ↦ by
      dsimp only [g]
      rw [sub_self, mul_zero, Real.exp_zero, one_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hα_pos.le (sub_nonpos.mpr (hφ_bound z hz))
    have hg_bound_c : ∀ z ∈ Icc 0 M, ∀ τ ∈ Icc ε T', g z τ ≤ c := fun z hz τ hτ ↦ by
      have hexp_t : Real.exp (μ ^ 2 * (τ - ε)) ≤ Real.exp (μ ^ 2 * (T' - ε)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hτ.2]) (sq_nonneg μ))
      have hprod : Real.exp (μ ^ 2 * (τ - ε)) * φ z ≤
          2 * Real.exp (μ ^ 2 * (T' - ε) + μ * M) := by
        calc Real.exp (μ ^ 2 * (τ - ε)) * φ z
            ≤ Real.exp (μ ^ 2 * (T' - ε)) * (2 * Real.exp (μ * M)) :=
              mul_le_mul hexp_t (hφ_bound z hz) (by dsimp only [φ]; positivity)
                (Real.exp_pos _).le
          _ = 2 * Real.exp (μ ^ 2 * (T' - ε) + μ * M) := by rw [Real.exp_add]; ring
      have hsub : Real.exp (μ ^ 2 * (τ - ε)) * φ z - 2 * Real.exp (μ * M) ≤ D_den := by
        have hexp_M : 0 ≤ 2 * Real.exp (μ * M) := by positivity
        dsimp only [D_den]
        linarith
      calc g z τ ≤ α * D_den := mul_le_mul_of_nonneg_left hsub hα_pos.le
        _ = c := div_mul_cancel₀ c hD_pos.ne'
    let dom' : Set (ℝ × ℝ) := {q : ℝ × ℝ | ε < q.2 ∧ q.2 < T' ∧ 0 < q.1 ∧ q.1 < s q.2}
    let bdry' : Set (ℝ × ℝ) :=
      {q : ℝ × ℝ | (ε ≤ q.2 ∧ q.2 < T' ∧ (q.1 = 0 ∨ q.1 = s q.2)) ∨
        (q.2 = ε ∧ 0 ≤ q.1 ∧ q.1 ≤ s ε)}
    have hdom'_sub : dom' ⊆ boundedMovingDomain s T := fun q hq ↦
      mem_boundedMovingDomain_iff.mpr
        ⟨lt_trans hε_pos hq.1, lt_trans hq.2.1 hT'_lt, hq.2.2⟩
    have hbdry'_sub : bdry' ⊆ boundedMovingDomain s T ∪ parabolicBoundary s T := by
      rintro q (⟨h1, h2, h3⟩ | ⟨hq2, h1, h2⟩)
      · exact Or.inr (mem_parabolicBoundary_iff.mpr
          ⟨le_trans hε_pos.le h1, lt_trans h2 hT'_lt, h3⟩)
      · by_cases hq1_0 : q.1 = 0
        · exact Or.inr (mem_parabolicBoundary_iff.mpr
            ⟨hq2 ▸ hε_pos.le, hq2 ▸ hε_lt_T, Or.inl hq1_0⟩)
        · by_cases hq1_s : q.1 = s q.2
          · exact Or.inr (mem_parabolicBoundary_iff.mpr
              ⟨hq2 ▸ hε_pos.le, hq2 ▸ hε_lt_T, Or.inr hq1_s⟩)
          · exact Or.inl (mem_boundedMovingDomain_iff.mpr
              ⟨hq2 ▸ hε_pos, hq2 ▸ hε_lt_T, lt_of_le_of_ne h1 (Ne.symm hq1_0),
                lt_of_le_of_ne (hq2 ▸ h2) hq1_s⟩)
    let u : ℝ → ℝ → ℝ := fun z t ↦ w z t - g z t
    have hg_cont : Continuous (Function.uncurry g) := by
      change Continuous fun q : ℝ × ℝ ↦
        α * (Real.exp (μ ^ 2 * (q.2 - ε)) *
          (Real.exp (μ * (q.1 - z₀)) + Real.exp (-μ * (q.1 - z₀))) - 2 * Real.exp (μ * M))
      fun_prop
    have hu_cont : ContinuousOn (Function.uncurry u) (dom' ∪ bdry') :=
      (hw_cont.mono (union_subset (hdom'_sub.trans subset_union_left) hbdry'_sub)).sub
        hg_cont.continuousOn
    have hu_space_eq : ∀ z t, DifferentiableAt ℝ (fun ξ ↦ w ξ t) z →
        partialSpace u z t = partialSpace w z t - partialSpace g z t := fun z t hdw ↦ by
      rw [partialSpace_apply, partialSpace_apply, partialSpace_apply]
      have hfn : (fun ξ ↦ u ξ t) = (fun ξ ↦ w ξ t) - fun ξ ↦ g ξ t := rfl
      rw [hfn, deriv_sub hdw (hg_deriv_z z t).differentiableAt]
    have hdom'_full : dom' ⊆ movingDomain s := fun q hq ↦
      mem_movingDomain_iff.mpr ⟨lt_trans hε_pos hq.1, hq.2.2⟩
    have hu_diff_z : ∀ q ∈ dom', DifferentiableAt ℝ (fun ξ ↦ u ξ q.2) q.1 := fun q hq ↦
      ((hw_diff q (hdom'_full hq)).1).sub (hg_deriv_z q.1 q.2).differentiableAt
    have hu_deriv2 : ∀ q ∈ dom',
        HasDerivAt (fun ξ ↦ partialSpace u ξ q.2)
          (partialSpace2 w q.1 q.2 -
            α * Real.exp (μ ^ 2 * (q.2 - ε)) * (μ ^ 2 * φ q.1)) q.1 := fun q hq ↦ by
      have hdiff2 : HasDerivAt (fun ξ ↦ partialSpace w ξ q.2 - partialSpace g ξ q.2)
          (partialSpace2 w q.1 q.2 -
            α * Real.exp (μ ^ 2 * (q.2 - ε)) * (μ ^ 2 * φ q.1)) q.1 :=
        (hasDerivAt_partialSpace2 (hw_diff q (hdom'_full hq)).2.2).sub (hg_deriv_zz q.1 q.2)
      have hev : (fun ξ ↦ partialSpace u ξ q.2) =ᶠ[𝓝 q.1]
          fun ξ ↦ partialSpace w ξ q.2 - partialSpace g ξ q.2 := by
        filter_upwards [Ioo_mem_nhds hq.2.2.1 hq.2.2.2] with ξ hξ
        have hξM : (ξ, q.2) ∈ movingDomain s :=
          mem_movingDomain_iff.mpr ⟨lt_trans hε_pos hq.1, hξ.1, hξ.2⟩
        exact hu_space_eq ξ q.2 (hw_diff (ξ, q.2) hξM).1
      exact hdiff2.congr_of_eventuallyEq hev
    have hu_heat : ∀ q ∈ dom', partialSpace2 u q.1 q.2 = partialTime u q.1 q.2 := fun q hq ↦ by
      have hqM := mem_movingDomain_iff.mp (hdom'_full hq)
      have h2_eq : partialSpace2 u q.1 q.2 =
          partialSpace2 w q.1 q.2 - α * Real.exp (μ ^ 2 * (q.2 - ε)) * (μ ^ 2 * φ q.1) := by
        rw [partialSpace2_apply,
          show deriv (fun ξ ↦ u ξ q.2) = fun ξ ↦ partialSpace u ξ q.2 from
            funext fun ξ ↦ (partialSpace_apply u ξ q.2).symm]
        exact (hu_deriv2 q hq).deriv
      have ht_eq : partialTime u q.1 q.2 =
          partialTime w q.1 q.2 - α * (μ ^ 2 * Real.exp (μ ^ 2 * (q.2 - ε)) * φ q.1) := by
        rw [partialTime_apply, partialTime_apply,
          show (fun τ ↦ u q.1 τ) = (fun τ ↦ w q.1 τ) - fun τ ↦ g q.1 τ from rfl,
          deriv_sub (hw_diff q (hdom'_full hq)).2.1 (hg_deriv_t q.1 q.2).differentiableAt,
          (hg_deriv_t q.1 q.2).deriv]
      rw [h2_eq, ht_eq, h_heat q.1 q.2 hqM.1 hqM.2.1 hqM.2.2]
      ring
    have hu_diff_t : ∀ q ∈ dom', DifferentiableAt ℝ (fun τ ↦ u q.1 τ) q.2 := fun q hq ↦
      ((hw_diff q (hdom'_full hq)).2.1).sub (hg_deriv_t q.1 q.2).differentiableAt
    have hu_bdry : ∀ q ∈ bdry', 0 ≤ u q.1 q.2 := by
      rintro q (⟨h1, h2, hq0 | hqs⟩ | ⟨hq2, h1, h2⟩)
      · have hq_pos : 0 < q.2 := lt_of_lt_of_le hε_pos h1
        have hq_Icc : q.2 ∈ Icc ε T' := ⟨h1, h2.le⟩
        have hg_le : g 0 q.2 ≤ c := hg_bound_c 0 ⟨le_rfl, hM_pos.le⟩ q.2 hq_Icc
        rw [hq0]; dsimp only [u]
        have hc_le : c ≤ w 0 q.2 := by
          rw [hw0 q.2 hq_pos]; exact le_trans (min_le_left _ _) (ht₁_min hq_Icc)
        linarith
      · have hq_pos : 0 < q.2 := lt_of_lt_of_le hε_pos h1
        have hq_Icc : q.2 ∈ Icc ε T' := ⟨h1, h2.le⟩
        have hg_le : g (s q.2) q.2 ≤ c :=
          hg_bound_c (s q.2) ⟨(hs_pos q.2 hq_pos).le, hs_le_M q.2 hq_Icc⟩ q.2 hq_Icc
        rw [hqs]; dsimp only [u]
        have hc_le : c ≤ w (s q.2) q.2 := by
          rw [hws q.2 hq_pos]; exact le_trans (min_le_right _ _) (ht₂_min hq_Icc)
        linarith
      · have hq1_mem : q.1 ∈ Icc 0 M :=
          ⟨h1, le_trans h2 (hs_le_M ε ⟨le_rfl, (hε_lt.trans hT'_gt).le⟩)⟩
        have hw_nn := hw_nonneg q (hbdry'_sub (Or.inr ⟨hq2, h1, h2⟩))
        have hg_le := hg_bound_eps q.1 hq1_mem
        dsimp only [u]
        rw [hq2] at hw_nn ⊢
        linarith
    have hu_mp := parabolic_minimum_principle_on_moving_domain_Ico
      (hs_cont.mono fun τ hτ ↦ ⟨le_of_lt (lt_of_lt_of_le hε_pos hτ.1), lt_trans hτ.2 hT'_lt⟩)
      hu_cont hu_heat hu_diff_z (fun q hq ↦ (hu_deriv2 q hq).differentiableAt) hu_diff_t
      hu_bdry (z₀, t₀) (Or.inl ⟨hε_lt, hT'_gt, hz_pos, hz_lt⟩)
    have hg_pos : 0 < g z₀ t₀ := by
      have hφ0 : φ z₀ = 2 := by dsimp only [φ]; simp; norm_num
      have harg_lt : μ * M < μ ^ 2 * (t₀ - ε) := by
        have hne : t₀ - ε ≠ 0 := (sub_pos.mpr hε_lt).ne'
        have hmul : μ ^ 2 * (t₀ - ε) = μ * (M + 1) := by
          dsimp only [μ]; field_simp [hne]
        rw [hmul]
        nlinarith [hμ_pos]
      have hexp_lt : Real.exp (μ * M) < Real.exp (μ ^ 2 * (t₀ - ε)) :=
        Real.exp_lt_exp.mpr harg_lt
      dsimp only [g]
      rw [hφ0]
      nlinarith [hα_pos]
    dsimp only [u] at hu_mp
    linarith
  · rcases mem_parabolicBoundary_iff.mp hpB with ⟨_, _, hp0 | hps⟩
    · rw [hp0, hw0 p.2 hp_pos]; exact hAdm.v_pos hp_pos
    · rw [hps, hws p.2 hp_pos]; exact hAdm.wm_pos hp_pos

/-- First assertion of Lemma 2.1 (`\label{signos}`, `main.tex:143-152`): if `(w, s)` is a classical
solution of `(P_1)` under `IsAdmissibleStefanCoeffs L v w_m` with `w_m(0) > 0`, `w(0, 0) = v(0)`,
`s` continuous on `[0, T)`, and `w` continuous on `D_T ∪ B_T`, then `w(z, t) > 0` for all
`(z, t) ∈ D_T ∪ B_T`. -/
theorem lemma_2_1_signos_pos {L v w_m : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {T : ℝ}
    (hAdm : IsAdmissibleStefanCoeffs L v w_m)
    (hP1 : IsProblemP1Solution L v w_m w s)
    (hs_cont : ContinuousOn s (Ico 0 T))
    (hwm0 : 0 < w_m 0)
    (hw00 : w 0 0 = v 0)
    (hw_cont : ContinuousOn (Function.uncurry w)
      (boundedMovingDomain s T ∪ parabolicBoundary s T))
    {p : ℝ × ℝ} (hp : p ∈ boundedMovingDomain s T ∪ parabolicBoundary s T) :
    0 < w p.1 p.2 := by
  have hp_t : 0 ≤ p.2 ∧ p.2 < T := by
    rcases hp with hpD | hpB
    · exact ⟨le_of_lt (mem_boundedMovingDomain_iff.mp hpD).1,
        (mem_boundedMovingDomain_iff.mp hpD).2.1⟩
    · exact ⟨(mem_parabolicBoundary_iff.mp hpB).1, (mem_parabolicBoundary_iff.mp hpB).2.1⟩
  rcases isProblemP1Solution_iff.mp hP1 with
    ⟨_, _, hw_reg, h_heat, _, hws, hw0, hs_zero⟩
  rcases isClassicalHeatRegOn_iff.mp hw_reg with ⟨_, _, _, _, hw_diff⟩
  let T' := (p.2 + T) / 2
  have hp_lt_T' : p.2 < T' := by dsimp only [T']; linarith [hp_t.2]
  have hT'_lt_T : T' < T := by dsimp only [T']; linarith [hp_t.2]
  have hD_sub : boundedMovingDomain s T' ⊆ boundedMovingDomain s T := fun q hq ↦ by
    rw [mem_boundedMovingDomain_iff] at hq ⊢; exact ⟨hq.1, lt_trans hq.2.1 hT'_lt_T, hq.2.2⟩
  have hD_sub_full : boundedMovingDomain s T' ⊆ movingDomain s := fun q hq ↦ by
    rw [mem_boundedMovingDomain_iff] at hq; exact mem_movingDomain_iff.mpr ⟨hq.1, hq.2.2⟩
  have hB_sub : parabolicBoundary s T' ⊆ parabolicBoundary s T := fun q hq ↦ by
    rw [mem_parabolicBoundary_iff] at hq ⊢; exact ⟨hq.1, lt_trans hq.2.1 hT'_lt_T, hq.2.2⟩
  have hw0_cont : ContinuousOn (fun τ ↦ w 0 τ) (Icc 0 T') :=
    hw_cont.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦
      Or.inr (mem_parabolicBoundary_iff.mpr ⟨hτ.1, lt_of_le_of_lt hτ.2 hT'_lt_T, Or.inl rfl⟩)
  have hws_cont : ContinuousOn (fun τ ↦ w (s τ) τ) (Icc 0 T') :=
    hw_cont.comp ((hs_cont.mono fun τ hτ ↦
      ⟨(mem_Icc.mp hτ).1, lt_of_le_of_lt (mem_Icc.mp hτ).2 hT'_lt_T⟩).prodMk
      continuousOn_id) fun τ hτ ↦
      Or.inr (mem_parabolicBoundary_iff.mpr ⟨hτ.1, lt_of_le_of_lt hτ.2 hT'_lt_T, Or.inr rfl⟩)
  have hne_Icc : (Icc (0 : ℝ) T').Nonempty := ⟨0, left_mem_Icc.mpr (by linarith [hp_t.1, hp_t.2])⟩
  obtain ⟨t₁, ht₁_mem, ht₁_min⟩ := isCompact_Icc.exists_isMinOn hne_Icc hw0_cont
  obtain ⟨t₂, ht₂_mem, ht₂_min⟩ := isCompact_Icc.exists_isMinOn hne_Icc hws_cont
  have hc₁_pos : 0 < w 0 t₁ := by
    rcases eq_or_lt_of_le ht₁_mem.1 with h0 | hpos
    · rw [← h0, hw00, hAdm.v_zero_eq_wm_zero]; exact hwm0
    · rw [hw0 t₁ hpos]; exact hAdm.v_pos hpos
  have hc₂_pos : 0 < w (s t₂) t₂ := by
    rcases eq_or_lt_of_le ht₂_mem.1 with h0 | hpos
    · rw [← h0, hs_zero, hw00, hAdm.v_zero_eq_wm_zero]; exact hwm0
    · rw [hws t₂ hpos]; exact hAdm.wm_pos hpos
  have hp' : p ∈ boundedMovingDomain s T' ∪ parabolicBoundary s T' := by
    rcases hp with hpD | hpB
    · rw [mem_boundedMovingDomain_iff] at hpD
      exact Or.inl (mem_boundedMovingDomain_iff.mpr ⟨hpD.1, hp_lt_T', hpD.2.2⟩)
    · rw [mem_parabolicBoundary_iff] at hpB
      exact Or.inr (mem_parabolicBoundary_iff.mpr ⟨hpB.1, hp_lt_T', hpB.2.2⟩)
  refine lt_of_lt_of_le (lt_min hc₁_pos hc₂_pos) (parabolic_minimum_principle_on_moving_domain
    hs_zero (hs_cont.mono fun τ hτ ↦ ⟨hτ.1, lt_trans hτ.2 hT'_lt_T⟩)
    (hw_cont.mono (union_subset_union hD_sub hB_sub))
    (fun q hq ↦ by
      rcases mem_boundedMovingDomain_iff.mp hq with ⟨h1, _, h3, h4⟩
      exact h_heat q.1 q.2 h1 h3 h4)
    (fun q hq ↦ (hw_diff q (hD_sub_full hq)).1)
    (fun q hq ↦ (hw_diff q (hD_sub_full hq)).2.2)
    (fun q hq ↦ (hw_diff q (hD_sub_full hq)).2.1)
    (fun q hq ↦ ?_) p hp')
  rcases mem_parabolicBoundary_iff.mp hq with ⟨h0, hT', hq0 | hqs⟩
  · have hq_Icc : q.2 ∈ Icc 0 T' := ⟨h0, le_of_lt hT'⟩
    rw [hq0]; exact le_trans (min_le_left _ _) (ht₁_min hq_Icc)
  · have hq_Icc : q.2 ∈ Icc 0 T' := ⟨h0, le_of_lt hT'⟩
    rw [hqs]; exact le_trans (min_le_right _ _) (ht₂_min hq_Icc)

/-- Along the moving boundary `z = s(t)` (`t > 0`), the Stefan condition (1b)
`w_z(s(t), t) = -L(t) s'(t)` implies `w_z(s(t), t) ≤ 0` whenever `s'(t) ≥ 0`. -/
theorem partialSpace_at_boundary_nonpos_of_deriv_nonneg {L v w_m : ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hAdm : IsAdmissibleStefanCoeffs L v w_m)
    (hP1 : IsProblemP1Solution L v w_m w s)
    {t : ℝ} (ht : 0 < t) (hs' : 0 ≤ deriv s t) :
    partialSpace w (s t) t ≤ 0 := by
  rw [((isProblemP1Solution_iff.mp hP1).2.2.2.2.1 t ht).2]
  have hL : 0 < L t := hAdm.L_pos ht
  nlinarith

/-- Second assertion of Lemma 2.1 (`\label{signos}`, `main.tex:143-152`) with the required lateral
boundary flux sign condition: if `w_z` satisfies the heat equation classically in `D_T`, is
continuous on `D_T ∪ B_T`, and satisfies `w_z(0, t) ≤ 0` and `w_z(s(t), t) ≤ 0` on `[0, T)`, then
`w_z(z, t) ≤ 0` on `D_T ∪ B_T` by applying the parabolic minimum principle to `-w_z`. -/
theorem lemma_2_1_signos_partialSpace_nonpos {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {T : ℝ}
    (hs_zero : s 0 = 0)
    (hs_cont : ContinuousOn s (Ico 0 T))
    (hwz_cont : ContinuousOn (Function.uncurry (partialSpace w))
      (boundedMovingDomain s T ∪ parabolicBoundary s T))
    (h_heat_wz : ∀ p ∈ boundedMovingDomain s T,
      partialSpace2 (partialSpace w) p.1 p.2 = partialTime (partialSpace w) p.1 p.2)
    (hd_zz : ∀ p ∈ boundedMovingDomain s T,
      DifferentiableAt ℝ (fun ξ ↦ partialSpace w ξ p.2) p.1)
    (hd_zzz : ∀ p ∈ boundedMovingDomain s T,
      DifferentiableAt ℝ (fun ξ ↦ partialSpace2 w ξ p.2) p.1)
    (hd_zt : ∀ p ∈ boundedMovingDomain s T,
      DifferentiableAt ℝ (fun τ ↦ partialSpace w p.1 τ) p.2)
    (hwz0 : ∀ t, 0 ≤ t → t < T → partialSpace w 0 t ≤ 0)
    (hwzs : ∀ t, 0 ≤ t → t < T → partialSpace w (s t) t ≤ 0)
    {p : ℝ × ℝ} (hp : p ∈ boundedMovingDomain s T ∪ parabolicBoundary s T) :
    partialSpace w p.1 p.2 ≤ 0 := by
  let u : ℝ → ℝ → ℝ := fun z t ↦ -partialSpace w z t
  have hu_cont : ContinuousOn (Function.uncurry u)
      (boundedMovingDomain s T ∪ parabolicBoundary s T) := by
    have hfn : Function.uncurry u = -Function.uncurry (partialSpace w) := rfl
    rw [hfn]; exact hwz_cont.neg
  have hu_space : ∀ z t, partialSpace u z t = -partialSpace2 w z t := fun z t ↦ by
    rw [partialSpace_apply, partialSpace2_apply]
    have h1 : (fun ξ ↦ u ξ t) = -(fun ξ ↦ partialSpace w ξ t) := rfl
    have h2 : (fun ξ ↦ partialSpace w ξ t) = deriv (fun ξ ↦ w ξ t) :=
      funext (partialSpace_apply w · t)
    rw [h1, deriv.neg, h2]
  have hu_space2 : ∀ z t, partialSpace2 u z t = -partialSpace2 (partialSpace w) z t := fun z t ↦ by
    rw [partialSpace2_apply, partialSpace2_apply]
    have h1 : deriv (fun ξ ↦ u ξ t) = -(deriv (fun ξ ↦ partialSpace w ξ t)) := funext fun ξ ↦ by
      have hneg : (fun x ↦ u x t) = -(fun x ↦ partialSpace w x t) := rfl
      rw [hneg, deriv.neg]; rfl
    rw [h1, deriv.neg]
  have hu_time : ∀ z t, partialTime u z t = -partialTime (partialSpace w) z t := fun z t ↦ by
    rw [partialTime_apply, partialTime_apply]
    have h1 : (fun τ ↦ u z τ) = -(fun τ ↦ partialSpace w z τ) := rfl
    rw [h1, deriv.neg]
  refine neg_nonneg.mp (parabolic_minimum_principle_on_moving_domain hs_zero hs_cont hu_cont
    (fun q hq ↦ by rw [hu_space2, hu_time, h_heat_wz q hq])
    (fun q hq ↦ (hd_zz q hq).neg)
    (fun q hq ↦ by
      have hfn : (fun ξ ↦ partialSpace u ξ q.2) = fun ξ ↦ -partialSpace2 w ξ q.2 :=
        funext (hu_space · q.2)
      rw [hfn]; exact (hd_zzz q hq).neg)
    (fun q hq ↦ (hd_zt q hq).neg)
    (fun q hq ↦ by
      rcases mem_parabolicBoundary_iff.mp hq with ⟨h0, hT, hq0 | hqs⟩
      · rw [hq0]; exact neg_nonneg.mpr (hwz0 q.2 h0 hT)
      · rw [hqs]; exact neg_nonneg.mpr (hwzs q.2 h0 hT)) p hp)

/-- Repaired Lemma 2.1 (`\label{signos}`, `main.tex:143-152`): under `IsAdmissibleStefanCoeffs`,
`IsProblemP1Solution`, `w_m(0) > 0`, `w(0, 0) = v(0)`, continuity and classical regularity of `w`
and `w_z` on `D_T ∪ B_T`, and the lateral boundary flux sign conditions `w_z(0, t) ≤ 0` and
`w_z(s(t), t) ≤ 0` on `[0, T)`, both `w(z, t) > 0` and `w_z(z, t) ≤ 0` hold throughout
`D_T ∪ B_T`. -/
theorem lemma_2_1_signos {L v w_m : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {T : ℝ}
    (hAdm : IsAdmissibleStefanCoeffs L v w_m)
    (hP1 : IsProblemP1Solution L v w_m w s)
    (hs_cont : ContinuousOn s (Ico 0 T))
    (hwm0 : 0 < w_m 0)
    (hw00 : w 0 0 = v 0)
    (hw_cont : ContinuousOn (Function.uncurry w)
      (boundedMovingDomain s T ∪ parabolicBoundary s T))
    (hwz_cont : ContinuousOn (Function.uncurry (partialSpace w))
      (boundedMovingDomain s T ∪ parabolicBoundary s T))
    (hd_zzz : ∀ p ∈ boundedMovingDomain s T,
      DifferentiableAt ℝ (fun ξ ↦ partialSpace2 w ξ p.2) p.1)
    (hd_zt : ∀ p ∈ boundedMovingDomain s T,
      DifferentiableAt ℝ (fun τ ↦ partialSpace w p.1 τ) p.2)
    (h_heat_wz : ∀ p ∈ boundedMovingDomain s T,
      partialSpace2 (partialSpace w) p.1 p.2 = partialTime (partialSpace w) p.1 p.2)
    (hwz0 : ∀ t, 0 ≤ t → t < T → partialSpace w 0 t ≤ 0)
    (hwzs : ∀ t, 0 ≤ t → t < T → partialSpace w (s t) t ≤ 0)
    {p : ℝ × ℝ} (hp : p ∈ boundedMovingDomain s T ∪ parabolicBoundary s T) :
    0 < w p.1 p.2 ∧ partialSpace w p.1 p.2 ≤ 0 := by
  rcases isProblemP1Solution_iff.mp hP1 with ⟨_, _, hw_reg, _, _, _, _, hs_zero⟩
  rcases isClassicalHeatRegOn_iff.mp hw_reg with ⟨_, _, _, _, hw_diff⟩
  have hd_zz : ∀ q ∈ boundedMovingDomain s T,
      DifferentiableAt ℝ (fun ξ ↦ partialSpace w ξ q.2) q.1 := fun q hq ↦ by
    rw [mem_boundedMovingDomain_iff] at hq
    exact (hw_diff q (mem_movingDomain_iff.mpr ⟨hq.1, hq.2.2⟩)).2.2
  exact ⟨lemma_2_1_signos_pos hAdm hP1 hs_cont hwm0 hw00 hw_cont hp,
    lemma_2_1_signos_partialSpace_nonpos hs_zero hs_cont hwz_cont h_heat_wz hd_zz hd_zzz hd_zt
      hwz0 hwzs hp⟩

/-- Non-vacuity witness for `lemma_2_1_signos`: the explicit smooth solution `w(z, t) = exp(t - z)`
with moving boundary `s(t) = t` and admissible coefficients `L(t) = 1`, `v(t) = exp(t)`,
`w_m(t) = 1` satisfies all hypotheses and conclusions of `lemma_2_1_signos` on `D_1 ∪ B_1`. -/
theorem lemma_2_1_signos_nonvacuous :
    ∃ (L v w_m : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      IsAdmissibleStefanCoeffs L v w_m ∧
      IsProblemP1Solution L v w_m w s ∧
      ContinuousOn s (Ico 0 1) ∧
      0 < w_m 0 ∧
      w 0 0 = v 0 ∧
      ContinuousOn (Function.uncurry w) (boundedMovingDomain s 1 ∪ parabolicBoundary s 1) ∧
      ContinuousOn (Function.uncurry (partialSpace w))
        (boundedMovingDomain s 1 ∪ parabolicBoundary s 1) ∧
      (∀ p ∈ boundedMovingDomain s 1, DifferentiableAt ℝ (fun ξ ↦ partialSpace2 w ξ p.2) p.1) ∧
      (∀ p ∈ boundedMovingDomain s 1, DifferentiableAt ℝ (fun τ ↦ partialSpace w p.1 τ) p.2) ∧
      (∀ p ∈ boundedMovingDomain s 1,
        partialSpace2 (partialSpace w) p.1 p.2 = partialTime (partialSpace w) p.1 p.2) ∧
      (∀ t, 0 ≤ t → t < 1 → partialSpace w 0 t ≤ 0) ∧
      (∀ t, 0 ≤ t → t < 1 → partialSpace w (s t) t ≤ 0) ∧
      (∀ p ∈ boundedMovingDomain s 1 ∪ parabolicBoundary s 1,
        0 < w p.1 p.2 ∧ partialSpace w p.1 p.2 ≤ 0) := by
  let L : ℝ → ℝ := fun _ ↦ 1
  let v : ℝ → ℝ := Real.exp
  let w_m : ℝ → ℝ := fun _ ↦ 1
  let w : ℝ → ℝ → ℝ := fun z t ↦ Real.exp (t - z)
  let s : ℝ → ℝ := fun t ↦ t
  have hAdm : IsAdmissibleStefanCoeffs L v w_m := isAdmissibleStefanCoeffs_exp
  have hw_deriv_z : ∀ z t, HasDerivAt (fun ξ ↦ w ξ t) (-Real.exp (t - z)) z := fun z t ↦ by
    have h1 : HasDerivAt (fun ξ ↦ t - ξ) (0 - 1) z :=
      (hasDerivAt_const z t).sub (hasDerivAt_id' z)
    convert h1.exp using 1; ring
  have hw_partialSpace : ∀ z t, partialSpace w z t = -Real.exp (t - z) := fun z t ↦ by
    rw [partialSpace_apply]; exact (hw_deriv_z z t).deriv
  have hw_deriv_zz : ∀ z t,
      HasDerivAt (fun ξ ↦ partialSpace w ξ t) (Real.exp (t - z)) z := fun z t ↦ by
    rw [show (fun ξ ↦ partialSpace w ξ t) = fun ξ ↦ -w ξ t from funext (hw_partialSpace · t)]
    have hneg := (hw_deriv_z z t).neg
    rw [neg_neg] at hneg
    exact hneg
  have hw_partialSpace2 : ∀ z t, partialSpace2 w z t = Real.exp (t - z) := fun z t ↦ by
    rw [partialSpace2_apply,
      show deriv (fun ξ ↦ w ξ t) = fun ξ ↦ partialSpace w ξ t from
        funext fun ξ ↦ (partialSpace_apply w ξ t).symm]
    exact (hw_deriv_zz z t).deriv
  have hw_deriv_zzz : ∀ z t,
      HasDerivAt (fun ξ ↦ partialSpace2 w ξ t) (-Real.exp (t - z)) z := fun z t ↦ by
    rw [show (fun ξ ↦ partialSpace2 w ξ t) = fun ξ ↦ w ξ t from
      funext (hw_partialSpace2 · t)]
    exact hw_deriv_z z t
  have hw_deriv_t : ∀ z t, HasDerivAt (fun τ ↦ w z τ) (Real.exp (t - z)) t := fun z t ↦ by
    have h1 : HasDerivAt (fun τ ↦ τ - z) (1 - 0) t :=
      (hasDerivAt_id' t).sub (hasDerivAt_const t z)
    convert h1.exp using 1; ring
  have hw_partialTime : ∀ z t, partialTime w z t = Real.exp (t - z) := fun z t ↦ by
    rw [partialTime_apply]; exact (hw_deriv_t z t).deriv
  have hw_deriv_zt : ∀ z t,
      HasDerivAt (fun τ ↦ partialSpace w z τ) (-Real.exp (t - z)) t := fun z t ↦ by
    rw [show (fun τ ↦ partialSpace w z τ) = fun τ ↦ -w z τ from funext (hw_partialSpace z ·)]
    exact (hw_deriv_t z t).neg
  have hw_ps2_ps : ∀ z t, partialSpace2 (partialSpace w) z t = -Real.exp (t - z) :=
    fun z t ↦ by
      rw [partialSpace2_apply,
        show deriv (fun ξ ↦ partialSpace w ξ t) = fun ξ ↦ w ξ t from
          funext fun ξ ↦ (hw_deriv_zz ξ t).deriv]
      exact (hw_deriv_z z t).deriv
  have hw_partialTime_ps : ∀ z t, partialTime (partialSpace w) z t = -Real.exp (t - z) :=
    fun z t ↦ by
      rw [partialTime_apply]; exact (hw_deriv_zt z t).deriv
  have hw_cont : Continuous (Function.uncurry w) := by
    change Continuous fun q : ℝ × ℝ ↦ Real.exp (q.2 - q.1)
    fun_prop
  have hwz_cont : Continuous (Function.uncurry (partialSpace w)) := by
    have hfn : Function.uncurry (partialSpace w) = fun q : ℝ × ℝ ↦ -Real.exp (q.2 - q.1) := by
      ext ⟨z, t⟩; exact hw_partialSpace z t
    rw [hfn]; fun_prop
  have hwt_cont : Continuous (Function.uncurry (partialTime w)) := by
    have hfn : Function.uncurry (partialTime w) = fun q : ℝ × ℝ ↦ Real.exp (q.2 - q.1) := by
      ext ⟨z, t⟩; exact hw_partialTime z t
    rw [hfn]; fun_prop
  have hwzz_cont : Continuous (Function.uncurry (partialSpace2 w)) := by
    have hfn : Function.uncurry (partialSpace2 w) = fun q : ℝ × ℝ ↦ Real.exp (q.2 - q.1) := by
      ext ⟨z, t⟩; exact hw_partialSpace2 z t
    rw [hfn]; fun_prop
  have hw_reg : IsClassicalHeatRegOn w (movingDomain s) := by
    rw [isClassicalHeatRegOn_iff]
    refine ⟨hw_cont.continuousOn, hwz_cont.continuousOn, hwt_cont.continuousOn,
      hwzz_cont.continuousOn, fun p _ ↦
        ⟨(hw_deriv_z p.1 p.2).differentiableAt, (hw_deriv_t p.1 p.2).differentiableAt,
          (hw_deriv_zz p.1 p.2).differentiableAt⟩⟩
  have hP1 : IsProblemP1Solution L v w_m w s := by
    rw [isProblemP1Solution_iff]
    refine ⟨fun _ ht ↦ ht, fun _ _ ↦ differentiableAt_id, hw_reg,
      fun z t _ _ _ ↦ by rw [hw_partialSpace2, hw_partialTime],
      fun t _ ↦ ⟨(hw_deriv_z (s t) t).differentiableAt, by
        rw [hw_partialSpace]; dsimp only [s, L]; rw [sub_self, Real.exp_zero, deriv_id'']; ring⟩,
      fun t _ ↦ by dsimp only [w, s, w_m]; rw [sub_self, Real.exp_zero],
      fun t _ ↦ by dsimp only [w, v]; rw [sub_zero], rfl⟩
  have hs_cont : ContinuousOn s (Ico 0 1) := continuous_id.continuousOn
  have hwm0 : 0 < w_m 0 := by dsimp only [w_m]; exact zero_lt_one
  have hw00 : w 0 0 = v 0 := by dsimp only [w, v]; rw [sub_self]
  have hd_zzz : ∀ p ∈ boundedMovingDomain s 1,
      DifferentiableAt ℝ (fun ξ ↦ partialSpace2 w ξ p.2) p.1 :=
    fun p _ ↦ (hw_deriv_zzz p.1 p.2).differentiableAt
  have hd_zt : ∀ p ∈ boundedMovingDomain s 1,
      DifferentiableAt ℝ (fun τ ↦ partialSpace w p.1 τ) p.2 :=
    fun p _ ↦ (hw_deriv_zt p.1 p.2).differentiableAt
  have h_heat_wz : ∀ p ∈ boundedMovingDomain s 1,
      partialSpace2 (partialSpace w) p.1 p.2 = partialTime (partialSpace w) p.1 p.2 :=
    fun p _ ↦ by rw [hw_ps2_ps, hw_partialTime_ps]
  have hwz0 : ∀ t, 0 ≤ t → t < 1 → partialSpace w 0 t ≤ 0 := fun t _ _ ↦ by
    rw [hw_partialSpace]; exact neg_nonpos.mpr (Real.exp_pos _).le
  have hwzs : ∀ t, 0 ≤ t → t < 1 → partialSpace w (s t) t ≤ 0 := fun t _ _ ↦ by
    rw [hw_partialSpace]; exact neg_nonpos.mpr (Real.exp_pos _).le
  exact ⟨L, v, w_m, w, s, hAdm, hP1, hs_cont, hwm0, hw00, hw_cont.continuousOn,
    hwz_cont.continuousOn, hd_zzz, hd_zt, h_heat_wz, hwz0, hwzs,
    fun _ hp ↦ lemma_2_1_signos hAdm hP1 hs_cont hwm0 hw00 hw_cont.continuousOn
      hwz_cont.continuousOn hd_zzz hd_zt h_heat_wz hwz0 hwzs hp⟩

/-- Counterexample disproving the unguarded second conclusion `w_z ≤ 0` of Lemma 2.1
(`\label{signos}`, `main.tex:143-149`): without a lateral boundary flux sign condition such as
`w_z(0, t) ≤ 0`, there exist globally smooth admissible Stefan coefficients `(L, v, w_m)` with
`w_m(0) > 0` and a globally smooth classical solution `(w, s)` of `(P_1)` with `s(t) = 3t`
satisfying `w(0, 0) = v(0)`, `s'(t) > 0`, `w_z(s(t), t) < 0` for `t > 0`, and `w > 0` on
`D_1 ∪ B_1`, yet `w_z(0, log 2) > 0` on `B_1` and there exists an interior point
`(z, log 2) ∈ D_1` with `w_z(z, log 2) > 0`. -/
theorem lemma_2_1_signos_false_without_boundary_flux_sign :
    ∃ (L v w_m : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      IsAdmissibleStefanCoeffs L v w_m ∧
      IsProblemP1Solution L v w_m w s ∧
      0 < w_m 0 ∧
      w 0 0 = v 0 ∧
      Continuous (Function.uncurry w) ∧
      Continuous s ∧
      (∀ z t, DifferentiableAt ℝ (fun ξ ↦ w ξ t) z) ∧
      (∀ z t, DifferentiableAt ℝ (fun ξ ↦ partialSpace w ξ t) z) ∧
      (∀ z t, DifferentiableAt ℝ (fun τ ↦ w z τ) t) ∧
      (∀ t, 0 < t → 0 < deriv s t ∧ partialSpace w (s t) t < 0) ∧
      (∀ p ∈ boundedMovingDomain s 1 ∪ parabolicBoundary s 1, 0 < w p.1 p.2) ∧
      ((0, Real.log 2) ∈ parabolicBoundary s 1 ∧ 0 < partialSpace w 0 (Real.log 2)) ∧
      ∃ z, (z, Real.log 2) ∈ boundedMovingDomain s 1 ∧ 0 < partialSpace w z (Real.log 2) := by
  let w : ℝ → ℝ → ℝ := fun z t ↦
    10000 + Real.exp (-3 * z + 9 * t) - 175 * Real.exp (-2 * z + 4 * t) +
      2000 * Real.exp (-z + t)
  let s : ℝ → ℝ := fun t ↦ 3 * t
  let L : ℝ → ℝ := fun t ↦ 1 + 550 * Real.exp (-2 * t)
  let v : ℝ → ℝ := fun t ↦ w 0 t
  let w_m : ℝ → ℝ := fun t ↦ w (3 * t) t
  have hlin : ∀ a b x : ℝ,
      HasDerivAt (fun ξ ↦ Real.exp (a * ξ + b)) (a * Real.exp (a * x + b)) x := fun a b x ↦ by
    simpa [mul_comm] using (((hasDerivAt_id x).const_mul a).add_const b).exp
  have hlin_swap : ∀ a b x : ℝ,
      HasDerivAt (fun ξ ↦ Real.exp (b + a * ξ)) (a * Real.exp (b + a * x)) x := fun a b x ↦ by
    have hfn : (fun ξ ↦ Real.exp (b + a * ξ)) = fun ξ ↦ Real.exp (a * ξ + b) :=
      funext fun ξ ↦ by ring_nf
    rw [hfn]; simpa [add_comm] using hlin a b x
  have hneg1 : ∀ z t, HasDerivAt (fun ξ ↦ Real.exp (-ξ + t)) (-1 * Real.exp (-z + t)) z :=
    fun z t ↦ by
      have hfn : (fun ξ ↦ Real.exp (-ξ + t)) = fun ξ ↦ Real.exp ((-1) * ξ + t) :=
        funext fun ξ ↦ by ring_nf
      rw [hfn]; simpa using hlin (-1) t z
  have hw_deriv_z : ∀ z t,
      HasDerivAt (fun ξ ↦ w ξ t)
        (-3 * Real.exp (-3 * z + 9 * t) + 350 * Real.exp (-2 * z + 4 * t) -
          2000 * Real.exp (-z + t)) z := fun z t ↦ by
    convert (((hasDerivAt_const z (10000 : ℝ)).add (hlin (-3) (9 * t) z)).sub
      ((hlin (-2) (4 * t) z).const_mul 175)).add ((hneg1 z t).const_mul 2000) using 1
    ring
  have hw_partialSpace : ∀ z t,
      partialSpace w z t =
        -3 * Real.exp (-3 * z + 9 * t) + 350 * Real.exp (-2 * z + 4 * t) -
          2000 * Real.exp (-z + t) := fun z t ↦ by
    rw [partialSpace_apply]; exact (hw_deriv_z z t).deriv
  have hw_deriv_zz : ∀ z t,
      HasDerivAt (fun ξ ↦ partialSpace w ξ t)
        (9 * Real.exp (-3 * z + 9 * t) - 700 * Real.exp (-2 * z + 4 * t) +
          2000 * Real.exp (-z + t)) z := fun z t ↦ by
    rw [show (fun ξ ↦ partialSpace w ξ t) = _ from funext (hw_partialSpace · t)]
    convert (((hlin (-3) (9 * t) z).const_mul (-3)).add
      ((hlin (-2) (4 * t) z).const_mul 350)).sub ((hneg1 z t).const_mul 2000) using 1
    ring
  have hw_partialSpace2 : ∀ z t,
      partialSpace2 w z t =
        9 * Real.exp (-3 * z + 9 * t) - 700 * Real.exp (-2 * z + 4 * t) +
          2000 * Real.exp (-z + t) := fun z t ↦ by
    rw [partialSpace2_apply,
      show deriv (fun ξ ↦ w ξ t) = fun ξ ↦ partialSpace w ξ t from
        funext fun ξ ↦ (partialSpace_apply w ξ t).symm]
    exact (hw_deriv_zz z t).deriv
  have hw_deriv_t : ∀ z t,
      HasDerivAt (fun τ ↦ w z τ)
        (9 * Real.exp (-3 * z + 9 * t) - 700 * Real.exp (-2 * z + 4 * t) +
          2000 * Real.exp (-z + t)) t := fun z t ↦ by
    have h3 : HasDerivAt (fun τ ↦ Real.exp (-z + τ)) (1 * Real.exp (-z + t)) t := by
      have hfn : (fun τ ↦ Real.exp (-z + τ)) = fun τ ↦ Real.exp (-z + 1 * τ) :=
        funext fun τ ↦ by ring_nf
      rw [hfn]; simpa using hlin_swap 1 (-z) t
    convert (((hasDerivAt_const t (10000 : ℝ)).add (hlin_swap 9 (-3 * z) t)).sub
      ((hlin_swap 4 (-2 * z) t).const_mul 175)).add (h3.const_mul 2000) using 1
    ring
  have hw_partialTime : ∀ z t,
      partialTime w z t =
        9 * Real.exp (-3 * z + 9 * t) - 700 * Real.exp (-2 * z + 4 * t) +
          2000 * Real.exp (-z + t) := fun z t ↦ by
    rw [partialTime_apply]; exact (hw_deriv_t z t).deriv
  have hwm_eq : ∀ t, w_m t = 10001 + 1825 * Real.exp (-2 * t) := fun t ↦ by
    dsimp only [w_m, w]
    rw [show -3 * (3 * t) + 9 * t = 0 by ring, show -2 * (3 * t) + 4 * t = -2 * t by ring,
      show -(3 * t) + t = -2 * t by ring, Real.exp_zero]
    ring
  have hwm0_pos : 0 < w_m 0 := by rw [hwm_eq 0]; positivity
  have hAdm : IsAdmissibleStefanCoeffs L v w_m := by
    rw [isAdmissibleStefanCoeffs_iff]
    refine ⟨by dsimp only [L]; fun_prop, by dsimp only [v, w]; fun_prop,
      fun t _ ↦ by dsimp only [L]; positivity, ?_, ?_, by dsimp only [v, w_m]; norm_num⟩
    · intro t _
      rw [show w_m = fun τ ↦ 10001 + 1825 * Real.exp (-2 * τ) from funext hwm_eq]
      have hd : HasDerivAt (fun τ ↦ Real.exp (-2 * τ)) (-2 * Real.exp (-2 * t)) t := by
        simpa using hlin (-2) 0 t
      exact ((hasDerivAt_const t (10001 : ℝ)).add (hd.const_mul 1825)).differentiableAt
    · intro t ht
      refine ⟨by rw [hwm_eq t]; positivity, ?_⟩
      set u := Real.exp t
      set δ := u - 1
      have hu_gt : 1 < u := Real.one_lt_exp_iff.mpr ht
      have hδ_pos : 0 < δ := by linarith
      have hu_eq : u = 1 + δ := by ring
      have he9 : Real.exp (9 * t) = u ^ 9 := by simpa [u] using Real.exp_nat_mul t 9
      have he4 : Real.exp (4 * t) = u ^ 4 := by simpa [u] using Real.exp_nat_mul t 4
      have hem2 : Real.exp (-2 * t) = (u ^ 2)⁻¹ := by
        rw [show -2 * t = -(2 * t) by ring, Real.exp_neg]
        congr 1; simpa [u] using Real.exp_nat_mul t 2
      have hdiff_eq :
          u ^ 2 * (v t - w_m t) =
            δ * (δ ^ 10 + 11 * δ ^ 9 + 55 * δ ^ 8 +
              165 * δ * (δ ^ 3 - 2) ^ 2 + 330 * (δ ^ 3 - 2) ^ 2 +
              287 * δ * (δ ^ 2 - 2) ^ 2 + 72 * (δ ^ 2 - 7) ^ 2 +
              173 * δ * (δ - 1) ^ 2 + 19 * δ ^ 2 + 1448 * δ + 111) := by
        rw [hwm_eq t]; dsimp only [v, w]
        rw [show -3 * (0 : ℝ) + 9 * t = 9 * t by ring,
          show -2 * (0 : ℝ) + 4 * t = 4 * t by ring,
          show -(0 : ℝ) + t = t by ring, he9, he4, hem2]
        have hsq_ne : u ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
        calc
          u ^ 2 * (10000 + u ^ 9 - 175 * u ^ 4 + 2000 * u - (10001 + 1825 * (u ^ 2)⁻¹))
              = u ^ 11 - 175 * u ^ 6 + 2000 * u ^ 3 - u ^ 2 - 1825 := by
                field_simp [hsq_ne]; ring
          _ = _ := by rw [hu_eq]; ring
      have hpos_diff : 0 < v t - w_m t :=
        pos_of_mul_pos_right (by rw [hdiff_eq]; positivity) (by positivity)
      linarith
  have hw_cont : Continuous (Function.uncurry w) := by
    change Continuous fun q : ℝ × ℝ ↦
      10000 + Real.exp (-3 * q.1 + 9 * q.2) - 175 * Real.exp (-2 * q.1 + 4 * q.2) +
        2000 * Real.exp (-q.1 + q.2)
    fun_prop
  have hw_reg : IsClassicalHeatRegOn w (movingDomain s) := by
    rw [isClassicalHeatRegOn_iff]
    refine ⟨hw_cont.continuousOn, ?_, ?_, ?_, fun p _ ↦
      ⟨(hw_deriv_z p.1 p.2).differentiableAt, (hw_deriv_t p.1 p.2).differentiableAt,
        (hw_deriv_zz p.1 p.2).differentiableAt⟩⟩
    · have hfn : Function.uncurry (partialSpace w) = fun q : ℝ × ℝ ↦
          -3 * Real.exp (-3 * q.1 + 9 * q.2) + 350 * Real.exp (-2 * q.1 + 4 * q.2) -
            2000 * Real.exp (-q.1 + q.2) := by
        ext ⟨z, t⟩; exact hw_partialSpace z t
      rw [hfn]; fun_prop
    · have hfn : Function.uncurry (partialTime w) = fun q : ℝ × ℝ ↦
          9 * Real.exp (-3 * q.1 + 9 * q.2) - 700 * Real.exp (-2 * q.1 + 4 * q.2) +
            2000 * Real.exp (-q.1 + q.2) := by
        ext ⟨z, t⟩; exact hw_partialTime z t
      rw [hfn]; fun_prop
    · have hfn : Function.uncurry (partialSpace2 w) = fun q : ℝ × ℝ ↦
          9 * Real.exp (-3 * q.1 + 9 * q.2) - 700 * Real.exp (-2 * q.1 + 4 * q.2) +
            2000 * Real.exp (-q.1 + q.2) := by
        ext ⟨z, t⟩; exact hw_partialSpace2 z t
      rw [hfn]; fun_prop
  have hP1 : IsProblemP1Solution L v w_m w s := by
    rw [isProblemP1Solution_iff]
    refine ⟨fun t ht ↦ by dsimp only [s]; positivity,
      fun t _ ↦ (hasDerivAt_id t |>.const_mul 3).differentiableAt,
      hw_reg,
      fun z t _ _ _ ↦ by rw [hw_partialSpace2, hw_partialTime],
      ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl, by dsimp only [s]; ring⟩
    intro t _
    refine ⟨(hw_deriv_z (s t) t).differentiableAt, ?_⟩
    have hs_deriv : deriv s t = 3 := by simp [s]
    rw [hw_partialSpace, hs_deriv]; dsimp only [s, L]
    rw [show -3 * (3 * t) + 9 * t = 0 by ring, show -2 * (3 * t) + 4 * t = -2 * t by ring,
      show -(3 * t) + t = -2 * t by ring, Real.exp_zero]
    ring
  have hs_cont : Continuous s := continuous_const.mul continuous_id
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt_one : Real.log 2 < 1 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log two_pos h2
      _ = 1 := Real.log_exp 1
  have hwz_at_0 : partialSpace w 0 (Real.log 2) = 64 := by
    rw [hw_partialSpace, show -3 * (0 : ℝ) + 9 * Real.log 2 = (9 : ℕ) * Real.log 2 by norm_num,
      show -2 * (0 : ℝ) + 4 * Real.log 2 = (4 : ℕ) * Real.log 2 by norm_num,
      show -(0 : ℝ) + Real.log 2 = Real.log 2 by ring,
      Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log two_pos]
    norm_num
  have hex_interior :
      ∃ z, (z, Real.log 2) ∈ boundedMovingDomain s 1 ∧ 0 < partialSpace w z (Real.log 2) := by
    have hcont_z : Continuous (fun z ↦ partialSpace w z (Real.log 2)) := by
      rw [show (fun z ↦ partialSpace w z (Real.log 2)) = _ from funext (hw_partialSpace · _)]
      fun_prop
    have hnhds0 : Ioi (0 : ℝ) ∈ 𝓝 (partialSpace w 0 (Real.log 2)) :=
      lt_mem_nhds (by rw [hwz_at_0]; norm_num)
    obtain ⟨δ, hδ_pos, hδ⟩ := (nhds_basis_Ioo_pos (0 : ℝ)).eventually_iff.mp
      (hcont_z.continuousAt.eventually hnhds0)
    have hmem_D : (min (δ / 2) (Real.log 2), Real.log 2) ∈ boundedMovingDomain s 1 := by
      rw [mem_boundedMovingDomain_iff]
      refine ⟨hlog2_pos, hlog2_lt_one, lt_min (half_pos hδ_pos) hlog2_pos, ?_⟩
      dsimp only [s]; linarith [min_le_right (δ / 2) (Real.log 2)]
    exact ⟨min (δ / 2) (Real.log 2), hmem_D,
      hδ ⟨by linarith [lt_min (half_pos hδ_pos) hlog2_pos],
        by linarith [min_le_left (δ / 2) (Real.log 2)]⟩⟩
  have hmem_B : (0, Real.log 2) ∈ parabolicBoundary s 1 :=
    mem_parabolicBoundary_iff.mpr ⟨le_of_lt hlog2_pos, hlog2_lt_one, Or.inl rfl⟩
  have h_bdry_flux : ∀ t, 0 < t → 0 < deriv s t ∧ partialSpace w (s t) t < 0 := fun t ht ↦ by
    have hs_deriv : deriv s t = 3 := by simp [s]
    have hstef : partialSpace w (s t) t = -L t * deriv s t :=
      ((isProblemP1Solution_iff.mp hP1).2.2.2.2.1 t ht).2
    have hL : 0 < L t := hAdm.L_pos ht
    refine ⟨by rw [hs_deriv]; norm_num, ?_⟩
    rw [hstef, hs_deriv]
    linarith
  exact ⟨L, v, w_m, w, s, hAdm, hP1, hwm0_pos, rfl, hw_cont, hs_cont,
    fun z t ↦ (hw_deriv_z z t).differentiableAt,
    fun z t ↦ (hw_deriv_zz z t).differentiableAt,
    fun z t ↦ (hw_deriv_t z t).differentiableAt,
    h_bdry_flux,
    fun p hp ↦ lemma_2_1_signos_pos hAdm hP1 hs_cont.continuousOn hwm0_pos rfl
      hw_cont.continuousOn hp,
    ⟨hmem_B, by rw [hwz_at_0]; norm_num⟩, hex_interior⟩

end Papers.arxiv_2501_08746

end
