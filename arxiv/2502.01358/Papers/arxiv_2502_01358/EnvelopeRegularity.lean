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

public import Papers.arxiv_2502_01358.Defs

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Time Regularity of the Proximal Trajectory and Moreau Envelope

This module formalizes the first half of Section II-A ("Consistency of Diffusion at Absolute
Zero") of Habring, Falk, and Pock (`arXiv:2502.01358`), establishing time continuity of the
proximal map, time differentiability and Hamilton–Jacobi satisfaction of the Moreau envelope,
and quantitative time-Lipschitz continuity of $M_G^\tau(x)$.

## Main declarations

* `Papers.arxiv_2502_01358.proxPoint_time_continuousOn`: continuity of
  $t \mapsto \mathrm{prox}_{t G}(x)$ on $(0, t_{\max})$.
* `Papers.arxiv_2502_01358.moreauPotential_time_hasDerivAt`,
  `Papers.arxiv_2502_01358.moreauPotential_time_differentiableOn`, and
  `Papers.arxiv_2502_01358.hamiltonJacobi_moreauPotential`: differentiability of
  $\tau \mapsto M_G^\tau(x)$ on $(0, t_{\max})$ with derivative
  $-\frac{1}{2 t^2} \|x - \mathrm{prox}_{t G}(x)\|^2$ and the
  Hamilton–Jacobi remark (lines 166–171).
* `Papers.arxiv_2502_01358.moreauPotential_time_lipschitz_bound`: quantitative time-Lipschitz
  estimate $|M_G^t(x) - M_G^s(x)| \le \frac{|s - t|}{2} (\phi(\|x\|) + C)^2$ on $(0, t_{\max})$.

## Source correspondence

Read against `main.tex` (`arXiv:2502.01358`):

* `\label{lemma:prox_time_cont}` (lines 137–146): `proxPoint_time_continuousOn`.
* `\label{lemma:moreau_diffble}` (lines 148–165) & Remark (lines 166–171):
  `moreauPotential_time_hasDerivAt`, `moreauPotential_time_differentiableOn`,
  `hamiltonJacobi_moreauPotential`.
* `\label{prop:Moreau_cont}` (lines 172–210): `moreauPotential_time_lipschitz_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace Papers.arxiv_2502_01358

section ProxAndMoreauRegularity

variable {d : ℕ}

/-- **Lemma 1**: For any fixed $x \in \mathbb{R}^d$, the proximal
trajectory $t \mapsto \mathrm{prox}_{t G}(x)$ is continuous on $(0, t_{\max})$. -/
theorem proxPoint_time_continuousOn {F G : EuclideanSpace ℝ (Fin d) → ℝ} {t_max : ℝ}
    (hass : DazAssumptions F G t_max) (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun t : ℝ ↦ proxPoint G t x) (Set.Ioo 0 t_max) := by
  simpa [proxPoint_def] using
    Optimization.continuousOn_proximalMap_time hass.continuous_G hass.bddBelow_G
      hass.coercive_G (fun t ht y ↦ by simpa [proxSet_def] using hass.prox_subsingleton t ht y) x

/-- **Lemma 2 (`\label{lemma:moreau_diffble}`, derivative formula)**: For any fixed
$x \in \mathbb{R}^d$ and $t \in (0, t_{\max})$, the map $\tau \mapsto M_G^\tau(x)$ has derivative
$-\frac{1}{2 t^2} \|x - \mathrm{prox}_{t G}(x)\|^2$ at $t$. -/
theorem moreauPotential_time_hasDerivAt {F G : EuclideanSpace ℝ (Fin d) → ℝ} {t_max : ℝ}
    (hass : DazAssumptions F G t_max) (x : EuclideanSpace ℝ (Fin d)) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 t_max) :
    HasDerivAt (fun τ : ℝ ↦ moreauPotential G τ x)
      (-(1 / (2 * t ^ 2)) * ‖x - proxPoint G t x‖ ^ 2) t := by
  simpa [moreauPotential_def, proxPoint_def] using
    Optimization.hasDerivAt_moreauEnvelope_time hass.continuous_G hass.bddBelow_G
      hass.coercive_G (fun τ hτ y ↦ by simpa [proxSet_def] using hass.prox_subsingleton τ hτ y) x ht

/-- **Lemma 2**: For any fixed $x \in \mathbb{R}^d$, the map
$\tau \mapsto M_G^\tau(x)$ is differentiable on $(0, t_{\max})$. -/
theorem moreauPotential_time_differentiableOn {F G : EuclideanSpace ℝ (Fin d) → ℝ} {t_max : ℝ}
    (hass : DazAssumptions F G t_max) (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableOn ℝ (fun τ : ℝ ↦ moreauPotential G τ x) (Set.Ioo 0 t_max) :=
  fun _ ht ↦ (moreauPotential_time_hasDerivAt hass x ht).differentiableAt.differentiableWithinAt

/-- **Remark (lines 166–171, Hamilton–Jacobi equation)**: Whenever $M_G^t$ has spatial Riesz
gradient $\nabla M_G^t(x) = t^{-1}(x - \mathrm{prox}_{t G}(x))$, it solves the Hamilton–Jacobi
equation $\partial_t M_G^t(x) + \frac{1}{2}\|\nabla M_G^t(x)\|^2 = 0$ on $(0, t_{\max})$. -/
theorem hamiltonJacobi_moreauPotential {F G : EuclideanSpace ℝ (Fin d) → ℝ} {t_max : ℝ}
    (hass : DazAssumptions F G t_max) (x : EuclideanSpace ℝ (Fin d)) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 t_max)
    (hgrad : HasGradientAt (moreauPotential G t) ((1 / t) • (x - proxPoint G t x)) x) :
    deriv (fun τ : ℝ ↦ moreauPotential G τ x) t +
      (1 / 2) * ‖∇ (moreauPotential G t) x‖ ^ 2 = 0 := by
  have hfun : ∀ τ : ℝ,
      (fun z ↦ TauCeti.moreauEnvelope (fun y ↦ (G y : EReal)) (Real.toNNReal τ) z) =
        moreauPotential G τ := by
    intro τ; ext z; exact (moreauPotential_def G τ z).symm
  have hgrad' : HasGradientAt
      (fun z ↦ TauCeti.moreauEnvelope (fun y ↦ (G y : EReal)) (Real.toNNReal t) z)
      ((1 / t) • (x - TauCeti.proximalMap (fun y ↦ (G y : EReal)) (Real.toNNReal t) x)) x := by
    rw [hfun t, ← proxPoint_def]
    exact hgrad
  have hhj := Optimization.hamiltonJacobi_moreauEnvelope_of_hasGradientAt hass.continuous_G
    hass.bddBelow_G hass.coercive_G
    (fun τ hτ y ↦ by simpa [proxSet_def] using hass.prox_subsingleton τ hτ y) x ht hgrad'
  simpa [hfun] using hhj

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

/-- **Proposition 1**: For any fixed $x \in \mathbb{R}^d$, the map
$\tau \mapsto M_G^\tau(x)$ is Lipschitz continuous on $(0, t_{\max})$; specifically, there exists
$C > 0$ such that for all $s, t \in (0, t_{\max})$ and all $x \in \mathbb{R}^d$,
$|M_G^t(x) - M_G^s(x)| \le \frac{|s - t|}{2} (\phi(\|x\|) + C)^2$. -/
theorem moreauPotential_time_lipschitz_bound {F G : EuclideanSpace ℝ (Fin d) → ℝ} {t_max : ℝ}
    (hass : DazAssumptions F G t_max) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Set.Ioo 0 t_max, ∀ t ∈ Set.Ioo 0 t_max,
      ∀ x : EuclideanSpace ℝ (Fin d),
        |moreauPotential G t x - moreauPotential G s x| ≤
          (|s - t| / 2) * (subgradGrowth G ‖x‖ + C) ^ 2 := by
  obtain ⟨K, hK_pos, hK_rad⟩ := hass.prox_radial_contraction
  have hball_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) K).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hK_pos.le⟩
  obtain ⟨xMax, _, hxMax⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) K).exists_isMaxOn hball_ne
      hass.continuous_G.continuousOn
  let M_K : ℝ := G xMax
  have hev := hass.coercive_G.eventually (eventually_ge_atTop (M_K + 1))
  obtain ⟨K_c, hKc_comp, hKc_out⟩ := Filter.mem_cocompact.1 hev
  obtain ⟨R₀, hR₀⟩ := hKc_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R_K : ℝ := max R₀ K
  have hRK_nonneg : 0 ≤ R_K := le_trans hK_pos.le (le_max_right _ _)
  let C : ℝ := max (subgradGrowth G R_K) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C, hC_pos, ?_⟩
  have hderiv_bound : ∀ (x : EuclideanSpace ℝ (Fin d)) {τ : ℝ}, τ ∈ Set.Ioo 0 t_max →
      ‖-(1 / (2 * τ ^ 2)) * ‖x - proxPoint G τ x‖ ^ 2‖ ≤
        (1 / 2) * (subgradGrowth G ‖x‖ + C) ^ 2 := by
    intro x τ hτ
    have hτ_pos : 0 < τ := hτ.1
    have hτ_nn : 0 < Real.toNNReal τ := Real.toNNReal_pos.2 hτ_pos
    let p := proxPoint G τ x
    have hp_mem :
        p ∈ TauCeti.moreauYosidaResolvent (fun y ↦ (G y : EReal)) (Real.toNNReal τ) x := by
      dsimp [p]
      rw [proxPoint_def]
      exact TauCeti.proximalMap_mem_of_nonempty
        (Optimization.nonempty_moreauYosidaResolvent_of_coercive hass.continuous_G hass.coercive_G
          hτ_nn x)
    have hsub := Optimization.smul_sub_mem_regularSubdifferential_of_mem_resolvent hτ_nn hp_mem
    rw [Real.coe_toNNReal _ hτ_pos.le] at hsub
    have hnorm_sub : ‖τ⁻¹ • (x - p)‖ ≤ subgradGrowth G ‖x‖ + C := by
      by_cases hxK : K ≤ ‖x‖
      · have hp_le : ‖p‖ ≤ ‖x‖ := hK_rad τ hτ_pos.le x hxK
        have hle_phi : ‖τ⁻¹ • (x - p)‖ ≤ subgradGrowth G ‖x‖ := by
          rw [subgradGrowth_def]
          exact le_csSup (hass.bddAbove_subgrad ‖x‖ (norm_nonneg x))
            ⟨τ⁻¹ • (x - p), ⟨p, hp_le, hsub⟩, rfl⟩
        linarith
      · push Not at hxK
        have hGp_le_Gx : G p ≤ G x := by
          have hmin := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ_nn hp_mem x
          rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, dist_eq_norm, dist_self]
            at hmin
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
            add_zero] at hmin
          have hpen : 0 ≤ ‖x - p‖ ^ 2 / (2 * (Real.toNNReal τ : ℝ)) := by positivity
          linarith
        have hGx_le_MK : G x ≤ M_K := hxMax (by simpa [dist_zero_right] using hxK.le)
        have hp_le_RK : ‖p‖ ≤ R_K := by
          by_contra hp_gt
          push Not at hp_gt
          have hp_not_Kc : p ∉ K_c := by
            intro hpKc
            have hp_r0 : ‖p‖ ≤ R₀ := by simpa [dist_zero_right] using hR₀ hpKc
            exact not_lt.2 (hp_r0.trans (le_max_left _ _)) hp_gt
          have hGp_ge : M_K + 1 ≤ G p := hKc_out hp_not_Kc
          linarith
        have hle_C : ‖τ⁻¹ • (x - p)‖ ≤ C := by
          have hle_phi : ‖τ⁻¹ • (x - p)‖ ≤ subgradGrowth G R_K := by
            rw [subgradGrowth_def]
            exact le_csSup (hass.bddAbove_subgrad R_K hRK_nonneg)
              ⟨τ⁻¹ • (x - p), ⟨p, hp_le_RK, hsub⟩, rfl⟩
          exact hle_phi.trans (le_max_left _ _)
        have hphi_nn : 0 ≤ subgradGrowth G ‖x‖ := subgradGrowth_nonneg G ‖x‖
        linarith
    have hrew : ‖-(1 / (2 * τ ^ 2)) * ‖x - p‖ ^ 2‖ = (1 / 2) * ‖τ⁻¹ • (x - p)‖ ^ 2 := by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity), abs_pow,
        abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hτ_pos), mul_pow]
      field_simp
    rw [hrew]
    have h0 : 0 ≤ ‖τ⁻¹ • (x - p)‖ := norm_nonneg _
    nlinarith
  have hseg : ∀ {s t : ℝ}, s ∈ Set.Ioo 0 t_max → t ∈ Set.Ioo 0 t_max → s ≤ t →
      ∀ x : EuclideanSpace ℝ (Fin d),
        |moreauPotential G t x - moreauPotential G s x| ≤
          (|s - t| / 2) * (subgradGrowth G ‖x‖ + C) ^ 2 := by
    intro s t hs ht hst x
    have hIcc : Set.Icc s t ⊆ Set.Ioo 0 t_max :=
      fun τ hτ ↦ ⟨lt_of_lt_of_le hs.1 hτ.1, lt_of_le_of_lt hτ.2 ht.2⟩
    have hbound := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ ↦ (moreauPotential_time_hasDerivAt hass x (hIcc hτ)).hasDerivWithinAt)
      (fun τ hτ ↦ hderiv_bound x (hIcc hτ))
      (Set.left_mem_Icc.2 hst) (Set.right_mem_Icc.2 hst)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm t s] at hbound
    linarith
  intro s hs t ht x
  rcases le_total s t with hst | hts
  · exact hseg hs ht hst x
  · rw [abs_sub_comm, abs_sub_comm s t]
    exact hseg ht hs hts x

end ProxAndMoreauRegularity

end Papers.arxiv_2502_01358
