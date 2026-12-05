/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Habring, Alexander Falk, Thomas
   Pock, "Diffusion at Absolute Zero: Langevin Sampling Using Successive Moreau Envelopes
   [conference paper]", arXiv:2502.01358, https://arxiv.org/abs/2502.01358. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01358.EnvelopeRegularity
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Consistency of Diffusion at Absolute Zero: Partition Function and Gibbs Curve

This module formalizes the second half of Section II-A ("Consistency of Diffusion at Absolute
Zero") of Habring, Falk, and Pock (`arXiv:2502.01358`), establishing integrability and Lipschitz
continuity of the normalizing partition function $Z_\tau$ and total-variation Lipschitz
continuity of the curve of Gibbs measures $(\pi^\tau)_{\tau \in (0, t_{\max})}$.

## Main declarations

* `Papers.arxiv_2502_01358.integrable_exp_neg_perturbedPotential_max` and
  `Papers.arxiv_2502_01358.perturbedPartition_lipschitzOn`: finiteness and Lipschitz continuity
  of $\tau \mapsto Z_\tau = \int_{\mathbb{R}^d} e^{-U^\tau(x)}\,dx$ on $(0, t_{\max})$.
* `Papers.arxiv_2502_01358.perturbedGibbs_tvDist_lipschitzOn`: Lipschitz continuity of the curve
  $\tau \mapsto \pi^\tau$ on $(0, t_{\max})$ in total variation distance.

## Source correspondence

Read against `main.tex` (`arXiv:2502.01358`):

* `\label{cor:cont_normalization}` (lines 211–213):
  `integrable_exp_neg_perturbedPotential_max`, `perturbedPartition_lipschitzOn`.
* `\label{prop:curve_lipschitz}` (lines 228–250): `perturbedGibbs_tvDist_lipschitzOn`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace Papers.arxiv_2502_01358

section PartitionAndGibbs

variable {d : ℕ}

private lemma subgradGrowth_nonneg (G : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) :
    0 ≤ subgradGrowth G s := by
  rw [subgradGrowth_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨p, _, rfl⟩
  exact norm_nonneg p

private lemma subgradGrowth_mono {F G : EuclideanSpace ℝ (Fin d) → ℝ} {t_max : ℝ}
    (hass : DazAssumptions F G t_max) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) :
    subgradGrowth G s₁ ≤ subgradGrowth G s₂ := by
  let S₁ := norm '' {p : EuclideanSpace ℝ (Fin d) |
    ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ s₁ ∧ p ∈ Optimization.regularSubdifferential G x}
  by_cases hne : S₁.Nonempty
  · rw [subgradGrowth_def, subgradGrowth_def]
    refine csSup_le_csSup (hass.bddAbove_subgrad s₂ (hs₁.trans hs₁₂)) hne ?_
    rintro _ ⟨p, ⟨x, hx, hp⟩, rfl⟩
    exact ⟨p, ⟨x, hx.trans hs₁₂, hp⟩, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have h0 : subgradGrowth G s₁ = 0 := by
      rw [subgradGrowth_def]
      change sSup S₁ = 0
      rw [hne, Real.sSup_empty]
    rw [h0]
    exact subgradGrowth_nonneg G s₂

private lemma moreauPotential_continuous_space {G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbdd : BddBelow (Set.range G)) {t : ℝ} (ht : 0 < t) :
    Continuous (moreauPotential G t) := by
  obtain ⟨m, hm⟩ := hbdd
  have hbdd' : BddBelow (Set.range G) := ⟨m, hm⟩
  have hm' : ∀ y, m ≤ G y := fun y ↦ hm ⟨y, rfl⟩
  rw [Metric.continuous_iff]
  intro x ε hε
  let B : ℝ := Real.sqrt (2 * t * (G x - m + 1 / (2 * t) + 1))
  have hB_nonneg : 0 ≤ B := Real.sqrt_nonneg _
  let δ : ℝ := min 1 (ε * t / (2 * B + 2))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy
  have hxy_le1 : ‖y - x‖ ≤ 1 := hy.le.trans (min_le_left _ _)
  have hxy_bound : ‖y - x‖ * (2 * B + 2) ≤ ε * t := by
    have hle : ‖y - x‖ ≤ ε * t / (2 * B + 2) := hy.le.trans (min_le_right _ _)
    exact (le_div_iff₀ (by positivity)).1 hle
  have hstep : ∀ u v : EuclideanSpace ℝ (Fin d), ‖u - x‖ ≤ 1 → ‖v - x‖ ≤ 1 →
      ‖u - v‖ * (2 * B + 2) ≤ ε * t →
        moreauPotential G t u < moreauPotential G t v + ε := by
    intro u v _ hv huv
    let η : ℝ := min (ε / 2) 1
    have hη_pos : 0 < η := by positivity
    have hlt : moreauPotential G t v < moreauPotential G t v + η := by linarith
    rw [moreauPotential_eq_sInf hbdd' ht v] at hlt
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt
    rw [← moreauPotential_eq_sInf hbdd' ht v] at hz
    have hMv_le : moreauPotential G t v ≤ G x + ‖v - x‖ ^ 2 / (2 * t) :=
      moreauPotential_le_add_div hbdd' ht v x
    have hvx_sq : ‖v - x‖ ^ 2 / (2 * t) ≤ 1 / (2 * t) := by
      have : ‖v - x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (v - x)]
      gcongr
    have hmz : m ≤ G z := hm' z
    have hη_le1 : η ≤ 1 := min_le_right _ _
    have hvz_sq : ‖v - z‖ ^ 2 ≤ B ^ 2 := by
      have hdiv : ‖v - z‖ ^ 2 / (2 * t) ≤ G x - m + 1 / (2 * t) + 1 := by linarith
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * t)).1 hdiv
      have hB_sq : B ^ 2 = 2 * t * (G x - m + 1 / (2 * t) + 1) := by
        refine Real.sq_sqrt ?_
        have hGx_ge : m ≤ G x := hm' x
        have : 0 ≤ 1 / (2 * t) := by positivity
        nlinarith
      linarith
    have hvz_le_B : ‖v - z‖ ≤ B := by
      nlinarith [norm_nonneg (v - z)]
    have huz_le : ‖u - z‖ ≤ B + ‖u - v‖ := by
      calc ‖u - z‖ = ‖(u - v) + (v - z)‖ := by abel_nf
        _ ≤ ‖u - v‖ + ‖v - z‖ := norm_add_le _ _
        _ ≤ B + ‖u - v‖ := by linarith
    have hdiff_sq : ‖u - z‖ ^ 2 - ‖v - z‖ ^ 2 ≤ ‖u - v‖ * (2 * B + 2) := by
      have huv_le2 : ‖u - v‖ ≤ 2 := by
        calc ‖u - v‖ = ‖(u - x) - (v - x)‖ := by abel_nf
          _ ≤ ‖u - x‖ + ‖v - x‖ := norm_sub_le _ _
          _ ≤ 2 := by linarith
      have hsum : ‖u - z‖ + ‖v - z‖ ≤ 2 * B + 2 := by linarith
      have hsub : ‖u - z‖ - ‖v - z‖ ≤ ‖u - v‖ := by
        have := norm_sub_norm_le (u - z) (v - z)
        simpa [sub_sub_sub_cancel_right] using this
      have hnonneg_sub : 0 ≤ ‖u - z‖ + ‖v - z‖ := by positivity
      have hnonneg_uv : 0 ≤ ‖u - v‖ := norm_nonneg _
      nlinarith
    have hMu_le : moreauPotential G t u ≤ G z + ‖u - z‖ ^ 2 / (2 * t) :=
      moreauPotential_le_add_div hbdd' ht u z
    have hdiv_diff : ‖u - z‖ ^ 2 / (2 * t) - ‖v - z‖ ^ 2 / (2 * t) ≤ ε / 2 := by
      rw [← sub_div, div_le_iff₀ (by positivity)]
      linarith
    have hη_le_eps : η ≤ ε / 2 := min_le_left _ _
    linarith
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, ?_⟩
  · have h := hstep x y (by simp) hxy_le1 (by simpa [norm_sub_rev] using hxy_bound)
    linarith
  · have h := hstep y x hxy_le1 (by simp) hxy_bound
    linarith

/-- **Corollary 1 (`\label{cor:cont_normalization}`, integrability at $t_{\max}$)**: Under
Assumption 1, the weight $\exp(-U^{t_{\max}}(x))$ is Lebesgue integrable on
$\mathbb{R}^d$. -/
theorem integrable_exp_neg_perturbedPotential_max {F G : EuclideanSpace ℝ (Fin d) → ℝ} {t_max : ℝ}
    (hass : DazAssumptions F G t_max) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-perturbedPotential F G t_max x)) volume := by
  obtain ⟨m_F, hm_F⟩ := hass.bddBelow_F
  obtain ⟨m_G, hm_G⟩ := hass.bddBelow_G
  have hm_F' : ∀ x, m_F ≤ F x := fun x ↦ hm_F ⟨x, rfl⟩
  have hm_G' : ∀ x, m_G ≤ G x := fun x ↦ hm_G ⟨x, rfl⟩
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-perturbedPotential F G t_max x)) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-perturbedPotential F G t_max x)) =
        fun x ↦ Real.exp (-(F x + moreauPotential G t_max x)) := by
      ext x; rw [perturbedPotential_def]
    rw [heq]
    exact Real.measurable_exp.comp (Measurable.neg (hass.measurable_F.add
      (moreauPotential_continuous_space hass.bddBelow_G hass.ht_max).measurable))
  have hpoint_le : ∀ x : EuclideanSpace ℝ (Fin d),
      Real.exp (-perturbedPotential F G t_max x) ≤ Real.exp (-(m_F + m_G)) := by
    intro x
    refine Real.exp_le_exp.2 ?_
    have hMF := hm_F' x
    have hMG := le_moreauPotential_of_forall_le hm_G' hass.ht_max x
    rw [perturbedPotential_def]
    linarith
  by_cases hex_pos : ∃ s₀ : ℝ, 0 ≤ s₀ ∧ 0 < subgradGrowth G s₀
  · obtain ⟨s₀, hs₀_nn, hs₀_pos⟩ := hex_pos
    have hball_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-perturbedPotential F G t_max x)) (Metric.closedBall 0 s₀) volume := by
      refine Measure.integrableOn_of_bounded (measure_closedBall_lt_top.ne)
        hmeas.aestronglyMeasurable (M := Real.exp (-(m_F + m_G))) ?_
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hpoint_le x
    have hcompl_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-perturbedPotential F G t_max x)) (Metric.closedBall 0 s₀)ᶜ volume := by
      have hdom : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
          subgradGrowth G s₀ ^ (-2 : ℝ) *
            (subgradGrowth G ‖x‖ ^ 2 * Real.exp (-perturbedPotential F G t_max x)))
          (Metric.closedBall 0 s₀)ᶜ volume :=
        (hass.integrable_subgradGrowth.const_mul _).integrableOn
      refine hdom.mono' hmeas.aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_closedBall.compl]
      refine Eventually.of_forall fun x hx ↦ ?_
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      have hphi_ge : subgradGrowth G s₀ ≤ subgradGrowth G ‖x‖ :=
        subgradGrowth_mono hass hs₀_nn hx.le
      have hsq_ge : subgradGrowth G s₀ ^ 2 ≤ subgradGrowth G ‖x‖ ^ 2 := by
        nlinarith
      have hinv : subgradGrowth G s₀ ^ (-2 : ℝ) = (subgradGrowth G s₀ ^ 2)⁻¹ := by
        rw [Real.rpow_neg hs₀_pos.le, Real.rpow_two]
      rw [hinv, ← mul_assoc]
      have h1 : 1 ≤ (subgradGrowth G s₀ ^ 2)⁻¹ * subgradGrowth G ‖x‖ ^ 2 := by
        rw [inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hs₀_pos)]
        linarith
      calc Real.exp (-perturbedPotential F G t_max x)
          = 1 * Real.exp (-perturbedPotential F G t_max x) := (one_mul _).symm
        _ ≤ ((subgradGrowth G s₀ ^ 2)⁻¹ * subgradGrowth G ‖x‖ ^ 2) *
              Real.exp (-perturbedPotential F G t_max x) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    rw [← integrableOn_univ,
      ← Set.union_compl_self (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) s₀)]
    exact hball_int.union hcompl_int
  · push Not at hex_pos
    -- If `subgradGrowth G s ≤ 0` for all `s ≥ 0`, then `proxPoint G (t_max / 2) x = x` everywhere,
    -- which forces `G(z) ≤ G(0)` for all `z`, implying `d = 0` (compact) by coercivity of `G`.
    have hphi_zero : ∀ s : ℝ, 0 ≤ s → subgradGrowth G s = 0 :=
      fun s hs ↦ le_antisymm (hex_pos s hs) (subgradGrowth_nonneg G s)
    let t₀ : ℝ := t_max / 2
    have ht₀_pos : 0 < t₀ := half_pos hass.ht_max
    have ht₀_nn : 0 < Real.toNNReal t₀ := Real.toNNReal_pos.2 ht₀_pos
    have hprox_id : ∀ x : EuclideanSpace ℝ (Fin d), proxPoint G t₀ x = x := by
      intro x
      have hp_mem : proxPoint G t₀ x ∈
          TauCeti.moreauYosidaResolvent (fun y ↦ (G y : EReal)) (Real.toNNReal t₀) x := by
        rw [proxPoint_def]
        exact TauCeti.proximalMap_mem_of_nonempty
          (Optimization.nonempty_moreauYosidaResolvent_of_coercive hass.continuous_G hass.coercive_G
            ht₀_nn x)
      have hsub := Optimization.smul_sub_mem_regularSubdifferential_of_mem_resolvent ht₀_nn hp_mem
      rw [Real.coe_toNNReal _ ht₀_pos.le] at hsub
      have hle0 : ‖t₀⁻¹ • (x - proxPoint G t₀ x)‖ ≤ 0 := by
        have hle := le_csSup (hass.bddAbove_subgrad ‖proxPoint G t₀ x‖ (norm_nonneg _))
          ⟨t₀⁻¹ • (x - proxPoint G t₀ x), ⟨proxPoint G t₀ x, le_rfl, hsub⟩, rfl⟩
        rw [← subgradGrowth_def, hphi_zero _ (norm_nonneg _)] at hle
        exact hle
      have hzero_vec : t₀⁻¹ • (x - proxPoint G t₀ x) = 0 :=
        norm_le_zero_iff.1 hle0
      rw [smul_eq_zero] at hzero_vec
      rcases hzero_vec with hinv | hdiff
      · exact absurd hinv (inv_ne_zero ht₀_pos.ne')
      · exact (sub_eq_zero.1 hdiff).symm
    have hG_le_zero : ∀ z : EuclideanSpace ℝ (Fin d), G z ≤ G 0 := by
      intro z
      have hstep : ∀ k : ℕ, ∀ n : ℕ, 0 < n →
          G ((((k + 1 : ℕ) : ℝ) / (n : ℝ)) • z) ≤
            G (((k : ℝ) / (n : ℝ)) • z) + (‖z‖ / (n : ℝ)) ^ 2 / (2 * t₀) := by
        intro k n hn
        let u : EuclideanSpace ℝ (Fin d) := (((k + 1 : ℕ) : ℝ) / (n : ℝ)) • z
        let v : EuclideanSpace ℝ (Fin d) := ((k : ℝ) / (n : ℝ)) • z
        have hatt : moreauPotential G t₀ u =
            G (proxPoint G t₀ u) + ‖u - proxPoint G t₀ u‖ ^ 2 / (2 * t₀) := by
          simpa [moreauPotential_def, proxPoint_def, Real.coe_toNNReal _ ht₀_pos.le] using
            Optimization.moreauEnvelope_coe_eq_add_div hass.continuous_G hass.coercive_G ht₀_nn u
        rw [hprox_id u, sub_self, norm_zero, zero_pow two_ne_zero, zero_div, add_zero] at hatt
        have hle := moreauPotential_le_add_div hass.bddBelow_G ht₀_pos u v
        have huv : u - v = (1 / (n : ℝ)) • z := by
          dsimp [u, v]
          push_cast
          rw [← sub_smul]
          congr 1
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
          field_simp
          ring
        have hnorm_uv : ‖u - v‖ = ‖z‖ / (n : ℝ) := by
          rw [huv, norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]
        rw [hatt, hnorm_uv] at hle
        exact hle
      have hteles : ∀ n : ℕ, 0 < n → G z ≤ G 0 + (‖z‖ ^ 2 / (2 * t₀)) / (n : ℝ) := by
        intro n hn
        have hind : ∀ k : ℕ, G (((k : ℝ) / (n : ℝ)) • z) ≤
            G 0 + (k : ℝ) * ((‖z‖ / (n : ℝ)) ^ 2 / (2 * t₀)) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            have hk := hstep k n hn
            push_cast at hk ⊢
            linarith
        have hfn := hind n
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
        rw [div_self hn_ne, one_smul] at hfn
        have halg : (n : ℝ) * ((‖z‖ / (n : ℝ)) ^ 2 / (2 * t₀)) =
            (‖z‖ ^ 2 / (2 * t₀)) / (n : ℝ) := by
          field_simp
        linarith
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ((‖z‖ ^ 2 / (2 * t₀)) / ε)
      let n : ℕ := N + 1
      have hn_pos : 0 < n := Nat.succ_pos N
      have hn_gt : (‖z‖ ^ 2 / (2 * t₀)) / ε < (n : ℝ) := by
        have : (N : ℝ) < (n : ℝ) := by dsimp [n]; push_cast; linarith
        linarith
      have hdiv_lt : (‖z‖ ^ 2 / (2 * t₀)) / (n : ℝ) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hε).1 hn_gt
        linarith
      linarith [hteles n hn_pos]
    have hd_zero : d = 0 := by
      by_contra hd_ne
      have hne_fin : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd_ne⟩⟩
      let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (Classical.arbitrary (Fin d)) 1
      have hev := hass.coercive_G.eventually (eventually_ge_atTop (G 0 + 1))
      obtain ⟨K_c, hKc_comp, hKc_out⟩ := Filter.mem_cocompact.1 hev
      obtain ⟨R₀, hR₀⟩ := hKc_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
      let r : ℝ := max R₀ 0 + 1
      have hr_pos : 0 < r := by positivity
      have hnot_Kc : (r • e₀) ∉ K_c := by
        intro hmem
        have hle : ‖r • e₀‖ ≤ R₀ := by simpa [dist_zero_right] using hR₀ hmem
        have hnorm_e : ‖e₀‖ = 1 := by simp [e₀]
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hnorm_e, mul_one] at hle
        linarith [le_max_left R₀ 0]
      have hge : G 0 + 1 ≤ G (r • e₀) := hKc_out hnot_Kc
      linarith [hge, hG_le_zero (r • e₀)]
    subst hd_zero
    rw [← integrableOn_univ]
    refine Measure.integrableOn_of_bounded (isCompact_univ.measure_lt_top.ne)
      hmeas.aestronglyMeasurable (M := Real.exp (-(m_F + m_G))) ?_
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hpoint_le x

private lemma integrable_exp_neg_perturbedPotential {F G : EuclideanSpace ℝ (Fin d) → ℝ} {t_max : ℝ}
    (hass : DazAssumptions F G t_max) {t : ℝ} (ht0 : 0 ≤ t) (ht_max : t ≤ t_max) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-perturbedPotential F G t x)) volume := by
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-perturbedPotential F G t x)) volume := by
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simpa [perturbedPotential_zero] using hass.integrable_target.aestronglyMeasurable
    · have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
          Real.exp (-perturbedPotential F G t x)) =
          fun x ↦ Real.exp (-(F x + moreauPotential G t x)) := by
        ext x; rw [perturbedPotential_def]
      rw [heq]
      exact (Real.measurable_exp.comp (Measurable.neg (hass.measurable_F.add
        (moreauPotential_continuous_space hass.bddBelow_G ht_pos).measurable))).aestronglyMeasurable
  refine (integrable_exp_neg_perturbedPotential_max hass).mono' hmeas ?_
  refine Eventually.of_forall fun x ↦ ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.2 ?_
  have hM_le : moreauPotential G t_max x ≤ moreauPotential G t x := by
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simpa using moreauPotential_le_self hass.bddBelow_G hass.ht_max.le x
    · exact moreauPotential_antitone hass.bddBelow_G ht_pos ht_max x
  rw [perturbedPotential_def, perturbedPotential_def]
  linarith

private lemma perturbedPartition_bounds {F G : EuclideanSpace ℝ (Fin d) → ℝ} {t_max : ℝ}
    (hass : DazAssumptions F G t_max) {t : ℝ} (ht0 : 0 ≤ t) (ht_max : t ≤ t_max) :
    0 < perturbedPartition F G 0 ∧
      perturbedPartition F G 0 ≤ perturbedPartition F G t ∧
      perturbedPartition F G t ≤ perturbedPartition F G t_max := by
  have hZ0_pos : 0 < perturbedPartition F G 0 := by
    rw [perturbedPartition_def]
    have hint0 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-perturbedPotential F G 0 x)) volume := by
      simpa [perturbedPotential_zero] using hass.integrable_target
    refine (integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hint0).2 ?_
    have hsupp : Function.support (fun x : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-perturbedPotential F G 0 x)) = Set.univ := by
      ext x; simp [(Real.exp_pos _).ne']
    rw [hsupp]
    exact isOpen_univ.measure_pos volume Set.univ_nonempty
  have hint0 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-perturbedPotential F G 0 x)) volume :=
    integrable_exp_neg_perturbedPotential hass le_rfl hass.ht_max.le
  have hintt : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-perturbedPotential F G t x)) volume :=
    integrable_exp_neg_perturbedPotential hass ht0 ht_max
  have hintmax : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-perturbedPotential F G t_max x)) volume :=
    integrable_exp_neg_perturbedPotential_max hass
  have h0_le_t : perturbedPartition F G 0 ≤ perturbedPartition F G t := by
    rw [perturbedPartition_def, perturbedPartition_def]
    refine integral_mono hint0 hintt fun x ↦ Real.exp_le_exp.2 ?_
    have hM : moreauPotential G t x ≤ G x :=
      moreauPotential_le_self hass.bddBelow_G ht0 x
    rw [perturbedPotential_def, perturbedPotential_def, moreauPotential_zero]
    linarith
  have ht_le_max : perturbedPartition F G t ≤ perturbedPartition F G t_max := by
    rw [perturbedPartition_def, perturbedPartition_def]
    refine integral_mono hintt hintmax fun x ↦ Real.exp_le_exp.2 ?_
    have hM : moreauPotential G t_max x ≤ moreauPotential G t x := by
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · simpa using moreauPotential_le_self hass.bddBelow_G hass.ht_max.le x
      · exact moreauPotential_antitone hass.bddBelow_G ht_pos ht_max x
    rw [perturbedPotential_def, perturbedPotential_def]
    linarith
  exact ⟨hZ0_pos, h0_le_t, ht_le_max⟩

/-- **Corollary 1**: Under Assumption 1, the
normalizing partition function $\tau \mapsto Z_\tau = \int_{\mathbb{R}^d} e^{-U^\tau(x)}\,dx$ is
Lipschitz continuous on $(0, t_{\max})$. -/
theorem perturbedPartition_lipschitzOn {F G : EuclideanSpace ℝ (Fin d) → ℝ} {t_max : ℝ}
    (hass : DazAssumptions F G t_max) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Set.Ioo 0 t_max, ∀ t ∈ Set.Ioo 0 t_max,
      |perturbedPartition F G t - perturbedPartition F G s| ≤ L * |t - s| := by
  obtain ⟨C, hC_pos, hM_lip⟩ := moreauPotential_time_lipschitz_bound hass
  have hphi_mono : Monotone (subgradGrowth G) := by
    intro s₁ s₂ hs₁₂
    by_cases hs₂ : 0 ≤ s₂
    · by_cases hs₁ : 0 ≤ s₁
      · exact subgradGrowth_mono hass hs₁ hs₁₂
      · push Not at hs₁
        have hemp : {p : EuclideanSpace ℝ (Fin d) |
            ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ s₁ ∧
              p ∈ Optimization.regularSubdifferential G x} = ∅ := by
          ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
          intro x hx _; linarith [norm_nonneg x]
        rw [subgradGrowth_def, hemp, Set.image_empty, Real.sSup_empty]
        exact subgradGrowth_nonneg G s₂
    · push Not at hs₂
      have hs₁ : s₁ < 0 := lt_of_le_of_lt hs₁₂ hs₂
      have hemp₁ : {p : EuclideanSpace ℝ (Fin d) |
          ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ s₁ ∧
            p ∈ Optimization.regularSubdifferential G x} = ∅ := by
          ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
          intro x hx _; linarith [norm_nonneg x]
      rw [subgradGrowth_def, hemp₁, Set.image_empty, Real.sSup_empty]
      exact subgradGrowth_nonneg G s₂
  have hmeas_weight : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (subgradGrowth G ‖x‖ + C) ^ 2 * Real.exp (-perturbedPotential F G t_max x)) := by
    refine (((hphi_mono.measurable.comp continuous_norm.measurable).add measurable_const).pow_const
      2).mul ?_
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-perturbedPotential F G t_max x)) =
        fun x ↦ Real.exp (-(F x + moreauPotential G t_max x)) := by
      ext x; rw [perturbedPotential_def]
    rw [heq]
    exact Real.measurable_exp.comp (Measurable.neg (hass.measurable_F.add
      (moreauPotential_continuous_space hass.bddBelow_G hass.ht_max).measurable))
  have hweight_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (subgradGrowth G ‖x‖ + C) ^ 2 * Real.exp (-perturbedPotential F G t_max x)) volume := by
    have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        2 * (subgradGrowth G ‖x‖ ^ 2 * Real.exp (-perturbedPotential F G t_max x)) +
          2 * C ^ 2 * Real.exp (-perturbedPotential F G t_max x)) volume :=
      (hass.integrable_subgradGrowth.const_mul 2).add
        ((integrable_exp_neg_perturbedPotential_max hass).const_mul (2 * C ^ 2))
    refine hdom.mono' hmeas_weight.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq : (subgradGrowth G ‖x‖ + C) ^ 2 ≤ 2 * subgradGrowth G ‖x‖ ^ 2 + 2 * C ^ 2 := by
      nlinarith [sq_nonneg (subgradGrowth G ‖x‖ - C)]
    have hexp_pos : 0 ≤ Real.exp (-perturbedPotential F G t_max x) := (Real.exp_pos _).le
    nlinarith
  let L : ℝ := (1 / 2) * ∫ x : EuclideanSpace ℝ (Fin d),
    (subgradGrowth G ‖x‖ + C) ^ 2 * Real.exp (-perturbedPotential F G t_max x)
  have hL_nonneg : 0 ≤ L := by
    dsimp [L]
    refine mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  refine ⟨L, hL_nonneg, fun s hs t ht ↦ ?_⟩
  have hints := integrable_exp_neg_perturbedPotential hass hs.1.le hs.2.le
  have hintt := integrable_exp_neg_perturbedPotential hass ht.1.le ht.2.le
  rw [perturbedPartition_def, perturbedPartition_def, ← integral_sub hintt hints]
  calc |∫ x, (Real.exp (-perturbedPotential F G t x) - Real.exp (-perturbedPotential F G s x))|
      ≤ ∫ x, |Real.exp (-perturbedPotential F G t x) - Real.exp (-perturbedPotential F G s x)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, ((|t - s| / 2) *
          ((subgradGrowth G ‖x‖ + C) ^ 2 * Real.exp (-perturbedPotential F G t_max x))) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (hweight_int.const_mul _) (Eventually.of_forall fun x ↦ ?_)
        have hexp_diff :
            |Real.exp (-perturbedPotential F G t x) - Real.exp (-perturbedPotential F G s x)| ≤
              Real.exp (-perturbedPotential F G t_max x) *
                |perturbedPotential F G t x - perturbedPotential F G s x| := by
          have hexp_le_max_t : Real.exp (-perturbedPotential F G t x) ≤
              Real.exp (-perturbedPotential F G t_max x) := by
            refine Real.exp_le_exp.2 ?_
            have := moreauPotential_antitone hass.bddBelow_G ht.1 ht.2.le x
            rw [perturbedPotential_def, perturbedPotential_def]; linarith
          have hexp_le_max_s : Real.exp (-perturbedPotential F G s x) ≤
              Real.exp (-perturbedPotential F G t_max x) := by
            refine Real.exp_le_exp.2 ?_
            have := moreauPotential_antitone hass.bddBelow_G hs.1 hs.2.le x
            rw [perturbedPotential_def, perturbedPotential_def]; linarith
          rcases le_total (perturbedPotential F G t x) (perturbedPotential F G s x) with hts | hst
          · have hge0 : 0 ≤ Real.exp (-perturbedPotential F G t x) -
                Real.exp (-perturbedPotential F G s x) :=
              sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))
            rw [abs_of_nonneg hge0, abs_of_nonpos (sub_nonpos.2 hts), neg_sub]
            have h1_sub :
                1 - Real.exp (-(perturbedPotential F G s x - perturbedPotential F G t x)) ≤
                perturbedPotential F G s x - perturbedPotential F G t x := by
              have :=
                Real.add_one_le_exp (-(perturbedPotential F G s x - perturbedPotential F G t x))
              linarith
            have hfac : Real.exp (-perturbedPotential F G t x) -
                Real.exp (-perturbedPotential F G s x) =
                Real.exp (-perturbedPotential F G t x) *
                  (1 - Real.exp (-(perturbedPotential F G s x - perturbedPotential F G t x))) := by
              rw [mul_sub, mul_one, ← Real.exp_add]
              congr 2; ring
            rw [hfac]
            have hnn1 :
                0 ≤ 1 - Real.exp (-(perturbedPotential F G s x - perturbedPotential F G t x)) := by
              rw [sub_nonneg]; exact Real.exp_le_one_iff.2 (by linarith)
            nlinarith [Real.exp_pos (-perturbedPotential F G t x)]
          · have hle0 : Real.exp (-perturbedPotential F G t x) -
                Real.exp (-perturbedPotential F G s x) ≤ 0 :=
              sub_nonpos.2 (Real.exp_le_exp.2 (by linarith))
            rw [abs_of_nonpos hle0, neg_sub, abs_of_nonneg (sub_nonneg.2 hst)]
            have h1_sub :
                1 - Real.exp (-(perturbedPotential F G t x - perturbedPotential F G s x)) ≤
                perturbedPotential F G t x - perturbedPotential F G s x := by
              have :=
                Real.add_one_le_exp (-(perturbedPotential F G t x - perturbedPotential F G s x))
              linarith
            have hfac : Real.exp (-perturbedPotential F G s x) -
                Real.exp (-perturbedPotential F G t x) =
                Real.exp (-perturbedPotential F G s x) *
                  (1 - Real.exp (-(perturbedPotential F G t x - perturbedPotential F G s x))) := by
              rw [mul_sub, mul_one, ← Real.exp_add]
              congr 2; ring
            rw [hfac]
            have hnn1 :
                0 ≤ 1 - Real.exp (-(perturbedPotential F G t x - perturbedPotential F G s x)) := by
              rw [sub_nonneg]; exact Real.exp_le_one_iff.2 (by linarith)
            nlinarith [Real.exp_pos (-perturbedPotential F G s x)]
        have hM_bound := hM_lip s hs t ht x
        rw [abs_sub_comm s t] at hM_bound
        rw [perturbedPotential_def, perturbedPotential_def] at hexp_diff
        have hU_diff : (F x + moreauPotential G t x) - (F x + moreauPotential G s x) =
            moreauPotential G t x - moreauPotential G s x := by ring
        rw [hU_diff] at hexp_diff
        have hexp_pos : 0 ≤ Real.exp (-perturbedPotential F G t_max x) := (Real.exp_pos _).le
        have hmul := mul_le_mul_of_nonneg_left hM_bound hexp_pos
        dsimp only
        rw [perturbedPotential_def, perturbedPotential_def]
        calc |Real.exp (-(F x + moreauPotential G t x)) -
                Real.exp (-(F x + moreauPotential G s x))|
            ≤ Real.exp (-perturbedPotential F G t_max x) *
                |moreauPotential G t x - moreauPotential G s x| := hexp_diff
          _ ≤ Real.exp (-perturbedPotential F G t_max x) *
                ((|t - s| / 2) * (subgradGrowth G ‖x‖ + C) ^ 2) := hmul
          _ = (|t - s| / 2) *
                ((subgradGrowth G ‖x‖ + C) ^ 2 * Real.exp (-perturbedPotential F G t_max x)) := by
              ring
    _ = L * |t - s| := by
        rw [integral_const_mul]
        dsimp [L]
        ring

/-- **Proposition 2**: Under Assumption 1, the
curve of Moreau-perturbed Gibbs probability distributions $(\pi^\tau)_{\tau \in (0, t_{\max})}$
is Lipschitz continuous with respect to the total variation distance `MeasureTheory.tvDist`. -/
theorem perturbedGibbs_tvDist_lipschitzOn {F G : EuclideanSpace ℝ (Fin d) → ℝ} {t_max : ℝ}
    (hass : DazAssumptions F G t_max) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Set.Ioo 0 t_max, ∀ t ∈ Set.Ioo 0 t_max,
      tvDist (perturbedGibbs F G s) (perturbedGibbs F G t) ≤ L * |t - s| := by
  obtain ⟨L_Z, hLZ_nn, hZ_lip⟩ := perturbedPartition_lipschitzOn hass
  let Z₀ : ℝ := perturbedPartition F G 0
  have hZ₀_pos : 0 < Z₀ := (perturbedPartition_bounds hass le_rfl hass.ht_max.le).1
  let L : ℝ := 2 * L_Z / Z₀
  have hL_nn : 0 ≤ L := by positivity
  refine ⟨L, hL_nn, fun s hs t ht ↦ ?_⟩
  have hZs_bounds := perturbedPartition_bounds hass hs.1.le hs.2.le
  have hZt_bounds := perturbedPartition_bounds hass ht.1.le ht.2.le
  have hZs_pos : 0 < perturbedPartition F G s := lt_of_lt_of_le hZ₀_pos hZs_bounds.2.1
  have hZt_pos : 0 < perturbedPartition F G t := lt_of_lt_of_le hZ₀_pos hZt_bounds.2.1
  have hints := integrable_exp_neg_perturbedPotential hass hs.1.le hs.2.le
  have hintt := integrable_exp_neg_perturbedPotential hass ht.1.le ht.2.le
  let ps : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ Real.exp (-perturbedPotential F G s x) / perturbedPartition F G s
  let pt : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ Real.exp (-perturbedPotential F G t x) / perturbedPartition F G t
  have hps_int : Integrable ps volume := hints.div_const _
  have hpt_int : Integrable pt volume := hintt.div_const _
  have hfin_s : IsFiniteMeasure (perturbedGibbs F G s) := by
    constructor
    rw [perturbedGibbs_def, gibbsMeasure_apply volume 1 (perturbedPotential F G s) Set.univ]
    have hrew : (fun x : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (Real.exp (-(1 * perturbedPotential F G s x)) /
          gibbsPartition volume 1 (perturbedPotential F G s))) =
        fun x ↦ ENNReal.ofReal (ps x) := by
      ext x; dsimp [ps]; rw [perturbedPartition_def, gibbsPartition_def]; simp
    rw [Measure.restrict_univ, hrew, ← ofReal_integral_eq_lintegral_ofReal hps_int
      (Eventually.of_forall fun _ ↦ by dsimp [ps]; positivity)]
    exact ENNReal.ofReal_lt_top
  have hfin_t : IsFiniteMeasure (perturbedGibbs F G t) := by
    constructor
    rw [perturbedGibbs_def, gibbsMeasure_apply volume 1 (perturbedPotential F G t) Set.univ]
    have hrew : (fun x : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (Real.exp (-(1 * perturbedPotential F G t x)) /
          gibbsPartition volume 1 (perturbedPotential F G t))) =
        fun x ↦ ENNReal.ofReal (pt x) := by
      ext x; dsimp [pt]; rw [perturbedPartition_def, gibbsPartition_def]; simp
    rw [Measure.restrict_univ, hrew, ← ofReal_integral_eq_lintegral_ofReal hpt_int
      (Eventually.of_forall fun _ ↦ by dsimp [pt]; positivity)]
    exact ENNReal.ofReal_lt_top
  have hreal_s : ∀ A : Set (EuclideanSpace ℝ (Fin d)),
      (perturbedGibbs F G s).real A = ∫ x in A, ps x := by
    intro A
    rw [Measure.real, perturbedGibbs_def,
      gibbsMeasure_apply volume 1 (perturbedPotential F G s) A]
    have hrew : (fun x : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (Real.exp (-(1 * perturbedPotential F G s x)) /
          gibbsPartition volume 1 (perturbedPotential F G s))) =
        fun x ↦ ENNReal.ofReal (ps x) := by
      ext x; dsimp [ps]; rw [perturbedPartition_def, gibbsPartition_def]; simp
    rw [hrew, ← ofReal_integral_eq_lintegral_ofReal hps_int.integrableOn
      (Eventually.of_forall fun _ ↦ by dsimp [ps]; positivity),
      ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ by
        dsimp [ps]; positivity))]
  have hreal_t : ∀ A : Set (EuclideanSpace ℝ (Fin d)),
      (perturbedGibbs F G t).real A = ∫ x in A, pt x := by
    intro A
    rw [Measure.real, perturbedGibbs_def,
      gibbsMeasure_apply volume 1 (perturbedPotential F G t) A]
    have hrew : (fun x : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (Real.exp (-(1 * perturbedPotential F G t x)) /
          gibbsPartition volume 1 (perturbedPotential F G t))) =
        fun x ↦ ENNReal.ofReal (pt x) := by
      ext x; dsimp [pt]; rw [perturbedPartition_def, gibbsPartition_def]; simp
    rw [hrew, ← ofReal_integral_eq_lintegral_ofReal hpt_int.integrableOn
      (Eventually.of_forall fun _ ↦ by dsimp [pt]; positivity),
      ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ by
        dsimp [pt]; positivity))]
  have hL1_bound : ∫ x, |ps x - pt x| ≤ L * |t - s| := by
    have hpoint : ∀ x : EuclideanSpace ℝ (Fin d),
        |ps x - pt x| ≤
          |Real.exp (-perturbedPotential F G s x) - Real.exp (-perturbedPotential F G t x)| /
            perturbedPartition F G s +
          |1 / perturbedPartition F G s - 1 / perturbedPartition F G t| *
            Real.exp (-perturbedPotential F G t x) := by
      intro x
      have hdecomp : ps x - pt x =
          (Real.exp (-perturbedPotential F G s x) - Real.exp (-perturbedPotential F G t x)) /
            perturbedPartition F G s +
          (1 / perturbedPartition F G s - 1 / perturbedPartition F G t) *
            Real.exp (-perturbedPotential F G t x) := by
        dsimp [ps, pt]; ring
      rw [hdecomp]
      calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
        _ = |Real.exp (-perturbedPotential F G s x) - Real.exp (-perturbedPotential F G t x)| /
              perturbedPartition F G s +
            |1 / perturbedPartition F G s - 1 / perturbedPartition F G t| *
              Real.exp (-perturbedPotential F G t x) := by
          rw [abs_div, abs_of_pos hZs_pos, abs_mul,
            abs_of_pos (Real.exp_pos (-perturbedPotential F G t x))]
    have hdiff_exp_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        |Real.exp (-perturbedPotential F G s x) - Real.exp (-perturbedPotential F G t x)|) volume :=
      (hints.sub hintt).abs
    have htot_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        |Real.exp (-perturbedPotential F G s x) - Real.exp (-perturbedPotential F G t x)| /
          perturbedPartition F G s +
        |1 / perturbedPartition F G s - 1 / perturbedPartition F G t| *
          Real.exp (-perturbedPotential F G t x)) volume :=
      (hdiff_exp_int.div_const _).add (hintt.const_mul _)
    have h1 : ∫ x, |ps x - pt x| ≤
        (∫ x, |Real.exp (-perturbedPotential F G s x) - Real.exp (-perturbedPotential F G t x)|) /
          perturbedPartition F G s +
        |1 / perturbedPartition F G s - 1 / perturbedPartition F G t| *
          perturbedPartition F G t := by
      calc ∫ x, |ps x - pt x|
          ≤ ∫ x,
              (|Real.exp (-perturbedPotential F G s x) - Real.exp (-perturbedPotential F G t x)| /
                perturbedPartition F G s +
              |1 / perturbedPartition F G s - 1 / perturbedPartition F G t| *
                Real.exp (-perturbedPotential F G t x)) :=
            integral_mono (hps_int.sub hpt_int).abs htot_int hpoint
        _ = (∫ x,
              |Real.exp (-perturbedPotential F G s x) - Real.exp (-perturbedPotential F G t x)|) /
              perturbedPartition F G s +
            |1 / perturbedPartition F G s - 1 / perturbedPartition F G t| *
              perturbedPartition F G t := by
            rw [integral_add (hdiff_exp_int.div_const _) (hintt.const_mul _),
              integral_div, integral_const_mul, ← perturbedPartition_def]
    have hdiff_eq_Z :
        (∫ x, |Real.exp (-perturbedPotential F G s x) - Real.exp (-perturbedPotential F G t x)|) =
          |perturbedPartition F G t - perturbedPartition F G s| := by
      rcases le_total s t with hst | hts
      · have hnonpos : ∀ x : EuclideanSpace ℝ (Fin d),
            Real.exp (-perturbedPotential F G s x) -
              Real.exp (-perturbedPotential F G t x) ≤ 0 := by
          intro x
          rw [sub_nonpos]
          refine Real.exp_le_exp.2 ?_
          rcases eq_or_lt_of_le hst with rfl | hlt
          · exact le_rfl
          · have := moreauPotential_antitone hass.bddBelow_G hs.1 hlt.le x
            rw [perturbedPotential_def, perturbedPotential_def]; linarith
        have habs_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦
            |Real.exp (-perturbedPotential F G s x) - Real.exp (-perturbedPotential F G t x)|) =
            fun x ↦ Real.exp (-perturbedPotential F G t x) -
              Real.exp (-perturbedPotential F G s x) := by
          ext x; rw [abs_of_nonpos (hnonpos x), neg_sub]
        rw [habs_eq, integral_sub hintt hints, ← perturbedPartition_def, ← perturbedPartition_def,
          abs_of_nonneg (sub_nonneg.2 (by
            rw [perturbedPartition_def, perturbedPartition_def]
            refine integral_mono hints hintt fun x ↦ ?_
            have := hnonpos x; linarith))]
      · have hnonneg : ∀ x : EuclideanSpace ℝ (Fin d),
            0 ≤ Real.exp (-perturbedPotential F G s x) -
              Real.exp (-perturbedPotential F G t x) := by
          intro x
          rw [sub_nonneg]
          refine Real.exp_le_exp.2 ?_
          rcases eq_or_lt_of_le hts with rfl | hlt
          · exact le_rfl
          · have := moreauPotential_antitone hass.bddBelow_G ht.1 hlt.le x
            rw [perturbedPotential_def, perturbedPotential_def]; linarith
        have habs_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦
            |Real.exp (-perturbedPotential F G s x) - Real.exp (-perturbedPotential F G t x)|) =
            fun x ↦ Real.exp (-perturbedPotential F G s x) -
              Real.exp (-perturbedPotential F G t x) := by
          ext x; rw [abs_of_nonneg (hnonneg x)]
        rw [habs_eq, integral_sub hints hintt, ← perturbedPartition_def, ← perturbedPartition_def,
          abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (by
            rw [perturbedPartition_def, perturbedPartition_def]
            refine integral_mono hintt hints fun x ↦ ?_
            have := hnonneg x; linarith))]
    have hinv_eq : |1 / perturbedPartition F G s - 1 / perturbedPartition F G t| *
        perturbedPartition F G t =
        |perturbedPartition F G t - perturbedPartition F G s| / perturbedPartition F G s := by
      have halg : 1 / perturbedPartition F G s - 1 / perturbedPartition F G t =
          (perturbedPartition F G t - perturbedPartition F G s) /
            (perturbedPartition F G s * perturbedPartition F G t) := by
        field_simp
      rw [halg, abs_div, abs_of_pos (mul_pos hZs_pos hZt_pos)]
      field_simp
    rw [hdiff_eq_Z, hinv_eq] at h1
    have hZ_bound : |perturbedPartition F G t - perturbedPartition F G s| ≤ L_Z * |t - s| :=
      hZ_lip s hs t ht
    have hZs_ge : Z₀ ≤ perturbedPartition F G s := hZs_bounds.2.1
    have hdiv_le :
        |perturbedPartition F G t - perturbedPartition F G s| / perturbedPartition F G s ≤
        (L_Z * |t - s|) / Z₀ := by
      calc |perturbedPartition F G t - perturbedPartition F G s| / perturbedPartition F G s
          ≤ (L_Z * |t - s|) / perturbedPartition F G s :=
            div_le_div_of_nonneg_right hZ_bound hZs_pos.le
        _ ≤ (L_Z * |t - s|) / Z₀ :=
            div_le_div_of_nonneg_left (mul_nonneg hLZ_nn (abs_nonneg _)) hZ₀_pos hZs_ge
    dsimp [L]
    have h2 : (L_Z * |t - s|) / Z₀ + (L_Z * |t - s|) / Z₀ = 2 * L_Z / Z₀ * |t - s| := by ring
    linarith
  rw [tvDist_eq_iSup_finPartition_abs]
  refine ciSup_le fun P ↦ ?_
  have hsum_le : ∑ A ∈ P.parts, |(perturbedGibbs F G s).real A - (perturbedGibbs F G t).real A| ≤
      ∑ A ∈ P.parts, ∫ x in (A : Set (EuclideanSpace ℝ (Fin d))), |ps x - pt x| := by
    refine Finset.sum_le_sum fun A _ ↦ ?_
    rw [hreal_s A, hreal_t A, ← integral_sub hps_int.integrableOn hpt_int.integrableOn]
    exact abs_integral_le_integral_abs
  have hsum_int : ∑ A ∈ P.parts, ∫ x in (A : Set (EuclideanSpace ℝ (Fin d))), |ps x - pt x| =
      ∫ x in (⋃ A ∈ P.parts, (A : Set (EuclideanSpace ℝ (Fin d)))), |ps x - pt x| := by
    refine (integral_biUnion_finset P.parts (fun A _ ↦ A.2) ?_
      (fun A _ ↦ (hps_int.sub hpt_int).abs.integrableOn)).symm
    intro A hA B hB hAB
    rw [Function.onFun, Set.disjoint_left]
    intro x hxA hxB
    have hdisj : Disjoint A B := P.disjoint hA hB hAB
    have hmem : x ∈ (A ⊓ B : Subtype (MeasurableSet (α := EuclideanSpace ℝ (Fin d)))) :=
      ⟨hxA, hxB⟩
    rw [hdisj.eq_bot] at hmem
    exact hmem
  have hsup_union : ∀ s : Finset (Subtype (MeasurableSet (α := EuclideanSpace ℝ (Fin d)))),
      (s.sup id : Subtype (MeasurableSet (α := EuclideanSpace ℝ (Fin d)))).1 =
        ⋃ A ∈ s, (A : Set (EuclideanSpace ℝ (Fin d))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp [Finset.sup_insert, ih]
  have hunion : (⋃ A ∈ P.parts, (A : Set (EuclideanSpace ℝ (Fin d)))) = Set.univ := by
    rw [← hsup_union P.parts, P.sup_parts]
  rw [hsum_int, hunion, setIntegral_univ] at hsum_le
  exact hsum_le.trans hL1_bound

end PartitionAndGibbs

end Papers.arxiv_2502_01358
