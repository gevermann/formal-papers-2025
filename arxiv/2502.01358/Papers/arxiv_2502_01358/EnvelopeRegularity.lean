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

* `Papers.arxiv_2502_01358.proxPoint_time_continuousOn` and
  `Papers.arxiv_2502_01358.proxPoint_space_continuous`: continuity of
  $t \mapsto \mathrm{prox}_{t G}(x)$ on $(0, t_{\max})$ and of $x \mapsto \mathrm{prox}_{t G}(x)$
  on $\mathbb{R}^d$.
* `Papers.arxiv_2502_01358.moreauPotential_time_hasDerivAt`,
  `Papers.arxiv_2502_01358.moreauPotential_time_differentiableOn`,
  `Papers.arxiv_2502_01358.moreauPotential_hasGradientAt`, and
  `Papers.arxiv_2502_01358.hamiltonJacobi_moreauPotential`: time differentiability of
  $\tau \mapsto M_G^\tau(x)$ on $(0, t_{\max})$, spatial Fréchet gradient
  $\nabla M_G^t(x) = \frac{1}{t}(x - \mathrm{prox}_{t G}(x))$, and the
  Hamilton–Jacobi remark (lines 166–171).
* `Papers.arxiv_2502_01358.moreauPotential_time_lipschitz_bound`: quantitative time-Lipschitz
  estimate $|M_G^t(x) - M_G^s(x)| \le \frac{|s - t|}{2} (\phi(\|x\|) + C)^2$ on $(0, t_{\max})$.

## Source correspondence

Read against `main.tex` (`arXiv:2502.01358`):

* Section II / Eq. (4) (line 92): `moreauPotential_hasGradientAt`.
* Lemma 1 (lines 137–146): `proxPoint_time_continuousOn`.
* Lemma 2 (lines 148–165) & Remark 1 (lines 166–171):
  `moreauPotential_time_hasDerivAt`, `moreauPotential_time_differentiableOn`,
  `hamiltonJacobi_moreauPotential`.
* Proposition 1 (lines 172–210): `moreauPotential_time_lipschitz_bound`.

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

/-- **Lemma 2 (derivative formula)**: For any fixed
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

/-- **Spatial continuity of the proximal map**: For any fixed $t \in (0, t_{\max})$ under
Assumption 1, $x \mapsto \mathrm{prox}_{t G}(x)$ is continuous on $\mathbb{R}^d$. -/
theorem proxPoint_space_continuous {F G : EuclideanSpace ℝ (Fin d) → ℝ} {t_max : ℝ}
    (hass : DazAssumptions F G t_max) {t : ℝ} (ht : t ∈ Set.Ioo 0 t_max) :
    Continuous (proxPoint G t) := by
  obtain ⟨m, hm⟩ := hass.bddBelow_G
  have hm' : ∀ y : EuclideanSpace ℝ (Fin d), m ≤ G y := fun y ↦ hm ⟨y, rfl⟩
  have ht_pos : 0 < t := ht.1
  have hτt : 0 < Real.toNNReal t := Real.toNNReal_pos.2 ht_pos
  let p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := proxPoint G t
  have hp_mem : ∀ z : EuclideanSpace ℝ (Fin d),
      p z ∈ TauCeti.moreauYosidaResolvent (fun y ↦ (G y : EReal)) (Real.toNNReal t) z := by
    intro z
    dsimp [p]
    rw [proxPoint_def]
    exact TauCeti.proximalMap_mem_of_nonempty
      (Optimization.nonempty_moreauYosidaResolvent_of_coercive hass.continuous_G hass.coercive_G
        hτt z)
  refine continuous_iff_seqContinuous.2 fun u x hu ↦ ?_
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.1 hu 1 zero_lt_one).exists_forall_of_atTop
  let R₀ : ℝ :=
    max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N)⟩
      fun n ↦ ‖u n - x‖)
  have hR₀_nonneg : 0 ≤ R₀ := le_trans zero_le_one (le_max_left _ _)
  have hu_ball : ∀ n : ℕ, u n ∈ Metric.closedBall x R₀ := by
    intro n
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_cases hn : n < N + 1
    · exact (Finset.le_sup' (fun k ↦ ‖u k - x‖) (Finset.mem_range.2 hn)).trans
        (le_max_right _ _)
    · push Not at hn
      exact (hN n (Nat.le_of_succ_le hn)).le.trans (le_max_left _ _)
  have hball_ne : (Metric.closedBall x R₀).Nonempty := ⟨x, Metric.mem_closedBall_self hR₀_nonneg⟩
  obtain ⟨xMax, _, hxMax⟩ :=
    (isCompact_closedBall x R₀).exists_isMaxOn hball_ne hass.continuous_G.continuousOn
  let M : ℝ := max (G xMax) m
  let R : ℝ := Real.sqrt (2 * t * (M - m)) + R₀
  have hball : ∀ n : ℕ, p (u n) ∈ Metric.closedBall x R := by
    intro n
    have hmin := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτt
      (hp_mem (u n)) (u n)
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, dist_eq_norm, dist_self,
      Real.coe_toNNReal _ ht_pos.le] at hmin
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      add_zero] at hmin
    have hm_le : m ≤ G (p (u n)) := hm' (p (u n))
    have hGu_le : G (u n) ≤ M := (hxMax (hu_ball n)).trans (le_max_left _ _)
    have hsq_le : ‖u n - p (u n)‖ ^ 2 ≤ 2 * t * (M - m) := by
      have hdiv : ‖u n - p (u n)‖ ^ 2 / (2 * t) ≤ M - m := by linarith
      have hdiv' := (div_le_iff₀ (by positivity : 0 < 2 * t)).1 hdiv
      linarith
    have hnorm_diff : ‖p (u n) - u n‖ ≤ Real.sqrt (2 * t * (M - m)) := by
      rw [norm_sub_rev]
      calc ‖u n - p (u n)‖ = Real.sqrt (‖u n - p (u n)‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (2 * t * (M - m)) := Real.sqrt_le_sqrt hsq_le
    have hu_dist : ‖u n - x‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu_ball n
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖p (u n) - x‖ = ‖(p (u n) - u n) + (u n - x)‖ := by abel_nf
      _ ≤ ‖p (u n) - u n‖ + ‖u n - x‖ := norm_add_le _ _
      _ ≤ Real.sqrt (2 * t * (M - m)) + R₀ := add_le_add hnorm_diff hu_dist
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  obtain ⟨φ, hφ, hfar⟩ := Filter.extraction_of_frequently_atTop hnot
  obtain ⟨q, _, ψ, hψ, hlim⟩ :=
    (isCompact_closedBall x R).tendsto_subseq (fun n ↦ hball (φ n))
  have hq_mem : q ∈ TauCeti.moreauYosidaResolvent (fun y ↦ (G y : EReal)) (Real.toNNReal t) x := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    intro z
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτt,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτt, dist_eq_norm, dist_eq_norm,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, Real.coe_toNNReal _ ht_pos.le]
    let idx : ℕ → ℕ := φ ∘ ψ
    have hidx_mono : StrictMono idx := hφ.comp hψ
    have hu_sub : Tendsto (fun n ↦ u (idx n)) atTop (𝓝 x) :=
      hu.comp hidx_mono.tendsto_atTop
    have hp_sub : Tendsto (fun n ↦ p (u (idx n))) atTop (𝓝 q) := hlim
    have hstep : ∀ n : ℕ,
        G (p (u (idx n))) + ‖u (idx n) - p (u (idx n))‖ ^ 2 / (2 * t) ≤
          G z + ‖u (idx n) - z‖ ^ 2 / (2 * t) := by
      intro n
      have hmin := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτt
        (hp_mem (u (idx n))) z
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, dist_eq_norm, dist_eq_norm,
        Real.coe_toNNReal _ ht_pos.le] at hmin
      exact hmin
    have hlhs : Tendsto
        (fun n ↦ G (p (u (idx n))) + ‖u (idx n) - p (u (idx n))‖ ^ 2 / (2 * t))
        atTop (𝓝 (G q + ‖x - q‖ ^ 2 / (2 * t))) := by
      refine (hass.continuous_G.continuousAt.tendsto.comp hp_sub).add ?_
      exact (((hu_sub.sub hp_sub).norm.pow 2).div_const (2 * t))
    have hrhs : Tendsto
        (fun n ↦ G z + ‖u (idx n) - z‖ ^ 2 / (2 * t))
        atTop (𝓝 (G z + ‖x - z‖ ^ 2 / (2 * t))) := by
      refine tendsto_const_nhds.add ?_
      exact (((hu_sub.sub tendsto_const_nhds).norm.pow 2).div_const (2 * t))
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hstep)
  have hq_mem' : q ∈ proxSet G t x := by
    rw [proxSet_def]
    exact hq_mem
  have hpx_mem' : p x ∈ proxSet G t x := by
    rw [proxSet_def]
    exact hp_mem x
  have hq_eq : q = p x := hass.prox_subsingleton t ht x hq_mem' hpx_mem'
  have hlim' : Tendsto (fun n ↦ p (u (φ (ψ n)))) atTop (𝓝 (p x)) := hq_eq ▸ hlim
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.1 hlim' ε hε).exists
  exact hfar (ψ k) hk

/-- **Spatial gradient of the Moreau envelope (Section II / Eq. (4), line 92)**: Under
Assumption 1, for any $t \in (0, t_{\max})$ and $x \in \mathbb{R}^d$, $M_G^t$ is Fréchet
differentiable at $x$ with Riesz gradient
$\nabla M_G^t(x) = \frac{1}{t}(x - \mathrm{prox}_{t G}(x))$. -/
theorem moreauPotential_hasGradientAt {F G : EuclideanSpace ℝ (Fin d) → ℝ} {t_max : ℝ}
    (hass : DazAssumptions F G t_max) (x : EuclideanSpace ℝ (Fin d)) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 t_max) :
    HasGradientAt (moreauPotential G t) ((1 / t) • (x - proxPoint G t x)) x := by
  have ht_pos : 0 < t := ht.1
  have hτt : 0 < Real.toNNReal t := Real.toNNReal_pos.2 ht_pos
  let p := proxPoint G t
  let g := (1 / t) • (x - p x)
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have hbound : ∀ h : EuclideanSpace ℝ (Fin d),
      ‖moreauPotential G t (x + h) - moreauPotential G t x - ⟪g, h⟫‖ ≤
        ((1 / t) * ‖p x - p (x + h)‖ + (1 / (2 * t)) * ‖h‖) * ‖h‖ := by
    intro h
    have hatt_x : moreauPotential G t x = G (p x) + ‖x - p x‖ ^ 2 / (2 * t) := by
      dsimp [p]
      rw [moreauPotential_def, proxPoint_def]
      simpa [Real.coe_toNNReal _ ht_pos.le] using
        Optimization.moreauEnvelope_coe_eq_add_div hass.continuous_G hass.coercive_G hτt x
    have hatt_xh : moreauPotential G t (x + h) =
        G (p (x + h)) + ‖x + h - p (x + h)‖ ^ 2 / (2 * t) := by
      dsimp [p]
      rw [moreauPotential_def, proxPoint_def]
      simpa [Real.coe_toNNReal _ ht_pos.le] using
        Optimization.moreauEnvelope_coe_eq_add_div hass.continuous_G hass.coercive_G
          hτt (x + h)
    have hle_xh := moreauPotential_le_add_div hass.bddBelow_G ht_pos (x + h) (p x)
    have hle_x := moreauPotential_le_add_div hass.bddBelow_G ht_pos x (p (x + h))
    have hnorm_sq : ∀ u : EuclideanSpace ℝ (Fin d),
        ‖u + h‖ ^ 2 / (2 * t) - ‖u‖ ^ 2 / (2 * t) = ⟪(1 / t) • u, h⟫ + ‖h‖ ^ 2 / (2 * t) := by
      intro u
      rw [← sub_div, norm_add_sq_real, inner_smul_left]
      simp only [conj_trivial]
      field_simp
      ring
    have hupper : moreauPotential G t (x + h) - moreauPotential G t x - ⟪g, h⟫ ≤
        ((1 / t) * ‖p x - p (x + h)‖ + (1 / (2 * t)) * ‖h‖) * ‖h‖ := by
      have h1 : moreauPotential G t (x + h) - moreauPotential G t x ≤
          ‖(x - p x) + h‖ ^ 2 / (2 * t) - ‖x - p x‖ ^ 2 / (2 * t) := by
        have hx1 : x + h - p x = (x - p x) + h := by abel
        rw [hx1] at hle_xh
        linarith
      rw [hnorm_sq (x - p x)] at h1
      have h2 : 0 ≤ (1 / t) * ‖p x - p (x + h)‖ * ‖h‖ := by positivity
      have h3 : ‖h‖ ^ 2 / (2 * t) = (1 / (2 * t)) * ‖h‖ * ‖h‖ := by ring
      dsimp [g]
      linarith
    have hlower : -(((1 / t) * ‖p x - p (x + h)‖ + (1 / (2 * t)) * ‖h‖) * ‖h‖) ≤
        moreauPotential G t (x + h) - moreauPotential G t x - ⟪g, h⟫ := by
      have h1 : ‖(x - p (x + h)) + h‖ ^ 2 / (2 * t) - ‖x - p (x + h)‖ ^ 2 / (2 * t) ≤
          moreauPotential G t (x + h) - moreauPotential G t x := by
        have hx1 : x + h - p (x + h) = (x - p (x + h)) + h := by abel
        rw [hx1] at hatt_xh
        linarith
      rw [hnorm_sq (x - p (x + h))] at h1
      have hsplit : ⟪(1 / t) • (x - p (x + h)), h⟫ - ⟪g, h⟫ = (1 / t) * ⟪p x - p (x + h), h⟫ := by
        dsimp [g]
        rw [inner_smul_left, inner_smul_left, ← mul_sub, ← inner_sub_left]
        simp only [conj_trivial]
        congr 1
        congr 1
        abel
      have hcs : |⟪p x - p (x + h), h⟫| ≤ ‖p x - p (x + h)‖ * ‖h‖ := abs_real_inner_le_norm _ _
      have hneg : -(‖p x - p (x + h)‖ * ‖h‖) ≤ ⟪p x - p (x + h), h⟫ := (abs_le.1 hcs).1
      have hmul : -((1 / t) * ‖p x - p (x + h)‖ * ‖h‖) ≤ (1 / t) * ⟪p x - p (x + h), h⟫ := by
        nlinarith [one_div_pos.2 ht_pos]
      have hnn : 0 ≤ (1 / (2 * t)) * ‖h‖ ^ 2 := by positivity
      have hsq : ‖h‖ ^ 2 / (2 * t) = (1 / (2 * t)) * ‖h‖ * ‖h‖ := by ring
      linarith
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨hlower, hupper⟩
  have hcont_p : Continuous (proxPoint G t) := proxPoint_space_continuous hass ht
  have htend : Tendsto (fun h : EuclideanSpace ℝ (Fin d) ↦
      (1 / t) * ‖p x - p (x + h)‖ + (1 / (2 * t)) * ‖h‖) (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun h : EuclideanSpace ℝ (Fin d) ↦ x + h) (𝓝 0) (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add
        (tendsto_id : Tendsto id (𝓝 (0 : EuclideanSpace ℝ (Fin d))) (𝓝 0))
    have h2 : Tendsto (fun h : EuclideanSpace ℝ (Fin d) ↦ p (x + h)) (𝓝 0) (𝓝 (p x)) :=
      (hcont_p.continuousAt.tendsto).comp h1
    have h3 : Tendsto (fun h : EuclideanSpace ℝ (Fin d) ↦ (1 / t) * ‖p x - p (x + h)‖)
        (𝓝 0) (𝓝 0) := by
      have hsub :
          Tendsto (fun h : EuclideanSpace ℝ (Fin d) ↦ ‖p x - p (x + h)‖) (𝓝 0) (𝓝 0) := by
        simpa [sub_self, norm_zero] using ((tendsto_const_nhds (x := p x)).sub h2).norm
      simpa using (tendsto_const_nhds (x := (1 / t : ℝ))).mul hsub
    have h4 : Tendsto (fun h : EuclideanSpace ℝ (Fin d) ↦ (1 / (2 * t)) * ‖h‖) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 / (2 * t) : ℝ))).mul
        ((continuous_norm (E := EuclideanSpace ℝ (Fin d))).tendsto 0)
    simpa using h3.add h4
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [htend (Metric.ball_mem_nhds (0 : ℝ) hc)] with h hh
  rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  have hle_c : (1 / t) * ‖p x - p (x + h)‖ + (1 / (2 * t)) * ‖h‖ ≤ c := (abs_lt.1 hh).2.le
  exact (hbound h).trans (mul_le_mul_of_nonneg_right hle_c (norm_nonneg h))

/-- **Remark 1 (lines 166–171, Hamilton–Jacobi equation)**: Under Assumption 1, for every
$x \in \mathbb{R}^d$ and $t \in (0, t_{\max})$, $M_G^t$ satisfies the Hamilton–Jacobi equation
$\partial_t M_G^t(x) + \frac{1}{2}\|\nabla M_G^t(x)\|^2 = 0$. -/
theorem hamiltonJacobi_moreauPotential {F G : EuclideanSpace ℝ (Fin d) → ℝ} {t_max : ℝ}
    (hass : DazAssumptions F G t_max) (x : EuclideanSpace ℝ (Fin d)) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 t_max) :
    deriv (fun τ : ℝ ↦ moreauPotential G τ x) t +
      (1 / 2) * ‖∇ (moreauPotential G t) x‖ ^ 2 = 0 := by
  have hgrad := moreauPotential_hasGradientAt hass x ht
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
