module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios N. Nikolidakis, "On a constant
   related to the Bellman function of three integral variables of the dyadic maximal operator:
   Part A", arXiv:2501.14236, https://arxiv.org/abs/2501.14236. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14236.Threshold
public import Papers.arxiv_2501_14236.ImplicitCurve
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Basic

/-!
# Continuity and Threshold $C^1$ Regularity of $t(s_1, s_2)$

This module establishes joint continuity of $(s_1, s_2) \mapsto t(s_1, s_2)$ on
`bellmanDomain p q`, proves right-sided and two-sided $C^1$ regularity at the threshold where
`bellmanBoundaryDiff p q s₁ s₂ = 0` by taking the limit of `\eqref{eq:2p10}` as
$\omega_q(\tau) \to 1^+$, and unifies the right-sided and interior differentiability and positivity
results at $s_2^*(s_1)$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_14236.continuousWithinAt_bellmanGamma_sub_bellmanDelta_domain`: joint
  continuity of $\Gamma(y_1, y_2, u) - \Delta(y_1, y_2)$ within `bellmanDomain p q`.
- `Papers.arxiv_2501_14236.continuousOn_bellmanT`,
  `Papers.arxiv_2501_14236.continuousOn_bellmanT_s2`: joint continuity of $t(s_1, s_2)$ on
  `bellmanDomain p q` and slicewise continuity on $[s_1^{(q-1)/(p-1)}, 1)$.
- `Papers.arxiv_2501_14236.tendsto_deriv_bellmanT_nhdsGT_of_boundary_eq`,
  `Papers.arxiv_2501_14236.hasDerivWithinAt_bellmanT_Ici_of_boundary_eq`,
  `Papers.arxiv_2501_14236.hasDerivAt_bellmanT_of_boundary_eq_of_lt`: limit of
  $\partial t / \partial s_2$ at a threshold point `bellmanBoundaryDiff p q s₁ s₂ = 0`, matching
  the derivative of $t_0(s_1, s_2)$ and yielding right-sided or two-sided differentiability.
- `Papers.arxiv_2501_14236.derivWithin_bellmanT_Ici_pos_of_pos`: positivity of the right-sided
  derivative of $t(s_1, \cdot)$ on $[s_1^{(q-1)/(p-1)}, s'_2)$ in the strict interior regime.
- `Papers.arxiv_2501_14236.differentiableWithinAt_bellmanT_s2Star`,
  `Papers.arxiv_2501_14236.derivWithin_bellmanT_s2Star_pos`,
  `Papers.arxiv_2501_14236.differentiableAt_bellmanT_s2Star_of_lt`,
  `Papers.arxiv_2501_14236.deriv_bellmanT_s2Star_pos_of_lt`: unified threshold regularity and
  derivative positivity at $s_2^*(s_1)$.

## Source correspondence

- `main.tex` (`arXiv:2501.14236`): Section 2,
  continuity on $D$ (lines 160–161) and left-endpoint behavior in `\eqref{eq:2p1}` (line 170),
  together with the Case ii) derivative sign argument (lines 421–476).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_14236

open Set Filter Topology Real

/-! ### Joint Continuity of `t(s₁, s₂)` on `bellmanDomain p q` -/

/-- Joint continuity of `y ↦ bellmanGamma p q y.1 y.2 u - bellmanDelta p q y.1 y.2` within
`bellmanDomain p q` at `s` whenever `1 < u < bellmanT0 p q s.1 s.2`. -/
theorem continuousWithinAt_bellmanGamma_sub_bellmanDelta_domain {p q u : ℝ} (hq : 1 < q)
    (hqp : q < p) {s : ℝ × ℝ} (hs : s ∈ bellmanDomain p q) (hu1 : 1 < u)
    (hu_lt : u < bellmanT0 p q s.1 s.2) :
    ContinuousWithinAt
      (fun y : ℝ × ℝ ↦ bellmanGamma p q y.1 y.2 u - bellmanDelta p q y.1 y.2)
      (bellmanDomain p q) s := by
  have hs₂ := bellmanDomain_s₂_mem_Ioo hq hqp hs
  have hτ_s : bellmanTau p q s.1 s.2 u ∈ Ioo 0 1 := by
    have hmono := strictMonoOn_bellmanTau_t hq hqp hs
    refine ⟨(bellmanTau_one_mem_Ioo hq hqp hs).1.trans (hmono le_rfl hu1.le hu1), ?_⟩
    rw [← bellmanTau_bellmanT0 hq hqp hs]
    exact hmono hu1.le (bellmanT0_gt_one hq hqp hs).le hu_lt
  have hden_ne : u ^ (p - q) - s.1 / s.2 ≠ 0 := (bellman_den_pos hq hqp hs hu1.le).ne'
  have hcont_τ : ContinuousAt (fun y : ℝ × ℝ ↦ bellmanTau p q y.1 y.2 u) s := by
    have h1 : ContinuousAt (fun y : ℝ × ℝ ↦
        ((p - q) / p) * ((u ^ p - y.1) / (u ^ (p - q) - y.1 / y.2))) s :=
      continuousAt_const.mul ((continuousAt_const.sub continuousAt_fst).div
        (continuousAt_const.sub (continuousAt_fst.div continuousAt_snd hs₂.1.ne')) hden_ne)
    have hfn : (fun y : ℝ × ℝ ↦
        ((p - q) / p) * ((u ^ p - y.1) / (u ^ (p - q) - y.1 / y.2))) =
        fun y : ℝ × ℝ ↦ bellmanTau p q y.1 y.2 u := by
      ext y
      exact (bellmanTau_def p q y.1 y.2 u).symm
    rwa [hfn] at h1
  have hcont_w : ContinuousAt (fun y : ℝ × ℝ ↦ Real.melasOmega q (bellmanTau p q y.1 y.2 u)) s :=
    (((Real.continuousOn_melasOmega hq).continuousAt
      (Icc_mem_nhds hτ_s.1 hτ_s.2)).tendsto.comp hcont_τ.tendsto)
  have hw₀_pos : 0 < Real.melasOmega q (bellmanTau p q s.1 s.2 u) :=
    zero_lt_one.trans (Real.melasOmega_mem_Ioo hq hτ_s).1
  have hcont_Γ : ContinuousAt (fun y : ℝ × ℝ ↦ bellmanGamma p q y.1 y.2 u) s := by
    have h1 : ContinuousAt (fun y : ℝ × ℝ ↦
        q * (p * Real.melasOmega q (bellmanTau p q y.1 y.2 u) ^ (q - 1) -
          (p - 1) * Real.melasOmega q (bellmanTau p q y.1 y.2 u) ^ q) *
          (u ^ (p - q) - y.1 / y.2)) s := by
      refine ContinuousAt.mul ?_ ?_
      · refine continuousAt_const.mul (ContinuousAt.sub ?_ ?_)
        · exact continuousAt_const.mul (hcont_w.rpow_const (Or.inl hw₀_pos.ne'))
        · exact continuousAt_const.mul (hcont_w.rpow_const (Or.inl hw₀_pos.ne'))
      · exact continuousAt_const.sub (continuousAt_fst.div continuousAt_snd hs₂.1.ne')
    have hfn : (fun y : ℝ × ℝ ↦
        q * (p * Real.melasOmega q (bellmanTau p q y.1 y.2 u) ^ (q - 1) -
          (p - 1) * Real.melasOmega q (bellmanTau p q y.1 y.2 u) ^ q) *
          (u ^ (p - q) - y.1 / y.2)) =
        fun y : ℝ × ℝ ↦ bellmanGamma p q y.1 y.2 u := by
      ext y
      exact (bellmanGamma_def p q y.1 y.2 u).symm
    rwa [hfn] at h1
  have hcont_Δ : ContinuousAt (fun y : ℝ × ℝ ↦ bellmanDelta p q y.1 y.2) s := by
    have hcont_α : ContinuousAt (Real.melasAlpha q) s.2 :=
      (continuousOn_melasAlpha_Ioc hq).continuousAt
        (mem_of_superset (Ioo_mem_nhds hs₂.1 hs₂.2) Ioo_subset_Ioc_self)
    have h1 : ContinuousAt (fun y : ℝ × ℝ ↦ (p - q) * y.1 * Real.melasAlpha q y.2) s :=
      (continuousAt_const.mul continuousAt_fst).mul (hcont_α.comp continuousAt_snd)
    have hfn : (fun y : ℝ × ℝ ↦ (p - q) * y.1 * Real.melasAlpha q y.2) =
        fun y : ℝ × ℝ ↦ bellmanDelta p q y.1 y.2 := by
      ext y
      exact (bellmanDelta_def p q y.1 y.2).symm
    rwa [hfn] at h1
  exact (hcont_Γ.sub hcont_Δ).continuousWithinAt

/-- Joint continuity of `(s₁, s₂) ↦ bellmanT p q s₁ s₂` on `bellmanDomain p q`. -/
theorem continuousOn_bellmanT {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    ContinuousOn (fun s : ℝ × ℝ ↦ bellmanT p q s.1 s.2) (bellmanDomain p q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hcont_t₀ := continuousOn_bellmanT0 hq hqp
  have hcont_diff := continuousOn_bellmanBoundaryDiff_domain hq hqp
  rw [Metric.continuousOn_iff]
  intro s hs ε hε
  rcases lt_trichotomy (bellmanBoundaryDiff p q s.1 s.2) 0 with hneg | hzero | hpos
  · obtain ⟨δ₁, hδ₁_pos, hball₁⟩ := Metric.continuousOn_iff.mp hcont_diff s hs
      (-bellmanBoundaryDiff p q s.1 s.2) (neg_pos.mpr hneg)
    obtain ⟨δ₂, hδ₂_pos, hball₂⟩ := Metric.continuousOn_iff.mp hcont_t₀ s hs ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun y hy hyd ↦ ?_⟩
    have hd1 := hball₁ y hy (hyd.trans_le (min_le_left _ _))
    rw [Real.dist_eq, abs_lt] at hd1
    have hy_neg : bellmanBoundaryDiff p q y.1 y.2 < 0 := by linarith [hd1.2]
    rw [bellmanT_eq_bellmanT0 (not_le.mpr hneg), bellmanT_eq_bellmanT0 (not_le.mpr hy_neg)]
    exact hball₂ y hy (hyd.trans_le (min_le_right _ _))
  · have ht_eq_t₀ : bellmanT p q s.1 s.2 = bellmanT0 p q s.1 s.2 :=
      bellmanT_eq_bellmanT0_of_eq hq hqp hs hzero
    set t₀ := bellmanT0 p q s.1 s.2
    have ht₀_gt : 1 < t₀ := bellmanT0_gt_one hq hqp hs
    set δ₀ := min ((t₀ - 1) / 2) (ε / 2)
    have hδ₀ : 0 < δ₀ := lt_min (half_pos (sub_pos.mpr ht₀_gt)) (half_pos hε)
    set a := t₀ - δ₀
    set b := t₀ + δ₀
    have ha1 : 1 < a := by
      have : δ₀ ≤ (t₀ - 1) / 2 := min_le_left _ _
      linarith
    have ha_lt_t₀ : a < t₀ := by linarith
    have hΓ_t₀_pos : 0 < bellmanGamma p q s.1 s.2 t₀ := by
      rw [bellmanGamma_bellmanT0 hq hqp hs]
      exact mul_pos hq0 (bellman_den_pos hq hqp hs ht₀_gt.le)
    have hΓ_a_lt : bellmanGamma p q s.1 s.2 a < bellmanDelta p q s.1 s.2 := by
      have h1 := bellmanGamma_lt_of_lt hq hqp hs ⟨ha1.le, ha_lt_t₀.le⟩ ⟨ht₀_gt.le, le_rfl⟩
        ha_lt_t₀ hΓ_t₀_pos.le
      rw [bellmanBoundaryDiff_def] at hzero
      linarith [sub_eq_zero.mp hzero]
    set η := bellmanDelta p q s.1 s.2 - bellmanGamma p q s.1 s.2 a
    have hη_pos : 0 < η := sub_pos.mpr hΓ_a_lt
    obtain ⟨δ₁, hδ₁_pos, hball₁⟩ := Metric.continuousWithinAt_iff.mp
      (continuousWithinAt_bellmanGamma_sub_bellmanDelta_domain hq hqp hs ha1 ha_lt_t₀) η hη_pos
    obtain ⟨δ₂, hδ₂_pos, hball₂⟩ := Metric.continuousOn_iff.mp hcont_t₀ s hs δ₀ hδ₀
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun y hy hyd ↦ ?_⟩
    have hd2 := hball₂ y hy (hyd.trans_le (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at hd2
    have ha_lt_ty0 : a < bellmanT0 p q y.1 y.2 := by linarith [hd2.1]
    have hty0_lt_b : bellmanT0 p q y.1 y.2 < b := by linarith [hd2.2]
    have hty_lt_b : bellmanT p q y.1 y.2 < b :=
      (bellmanT_le_bellmanT0 hq hqp hy).trans_lt hty0_lt_b
    have ha_lt_ty : a < bellmanT p q y.1 y.2 := by
      by_cases hreg : 0 ≤ bellmanBoundaryDiff p q y.1 y.2
      · obtain ⟨ht_mem, ht_eq⟩ := bellmanT_eq_of_interior hq hqp hy hreg
        have hd1 := hball₁ hy (hyd.trans_le (min_le_left _ _))
        rw [Real.dist_eq, abs_lt] at hd1
        have hΓ_a_lt_Δ : bellmanGamma p q y.1 y.2 a < bellmanDelta p q y.1 y.2 := by
          dsimp only [η] at hd1
          linarith [hd1.2]
        have hΔ_pos : 0 < bellmanDelta p q y.1 y.2 := by
          rw [bellmanDelta_def]
          exact mul_pos (mul_pos hpq (bellmanDomain_s₁_mem_Ioo hq hqp hy).1)
            (Real.melasAlpha_pos hq (bellmanDomain_s₂_mem_Ioo hq hqp hy))
        by_contra! hle
        rcases eq_or_lt_of_le hle with heq | hlt_a
        · rw [heq] at ht_eq
          linarith
        · have hΓ_a_pos : 0 < bellmanGamma p q y.1 y.2 a :=
            bellmanGamma_pos_of_gt hq hqp hy ht_mem ⟨ha1.le, ha_lt_ty0.le⟩ hlt_a
              (ht_eq ▸ hΔ_pos)
          have hΓ_lt := bellmanGamma_lt_of_lt hq hqp hy ht_mem ⟨ha1.le, ha_lt_ty0.le⟩ hlt_a
            hΓ_a_pos.le
          linarith
      · rw [bellmanT_eq_bellmanT0 hreg]
        exact ha_lt_ty0
    rw [ht_eq_t₀, Real.dist_eq, abs_lt]
    have : δ₀ ≤ ε / 2 := min_le_right _ _
    constructor <;> linarith
  · have ht_mem_Ioo : bellmanT p q s.1 s.2 ∈ Ioo 1 (bellmanT0 p q s.1 s.2) :=
      ⟨bellmanT_gt_one hq hqp hs, bellmanT_lt_bellmanT0 hq hqp hs hpos⟩
    set t := bellmanT p q s.1 s.2
    set δ₀ := min (min ((t - 1) / 2) ((bellmanT0 p q s.1 s.2 - t) / 2)) (ε / 2)
    have hδ₀ : 0 < δ₀ := lt_min
      (lt_min (half_pos (sub_pos.mpr ht_mem_Ioo.1)) (half_pos (sub_pos.mpr ht_mem_Ioo.2)))
      (half_pos hε)
    set a := t - δ₀
    set b := t + δ₀
    have ha1 : 1 < a := by
      have : δ₀ ≤ (t - 1) / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    have ha_lt_t : a < t := by linarith
    have ht_lt_b : t < b := by linarith
    have hb_lt_t₀ : b < bellmanT0 p q s.1 s.2 := by
      have : δ₀ ≤ (bellmanT0 p q s.1 s.2 - t) / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have hΔ_s_pos : 0 < bellmanDelta p q s.1 s.2 := by
      rw [bellmanDelta_def]
      exact mul_pos (mul_pos hpq (bellmanDomain_s₁_mem_Ioo hq hqp hs).1)
        (Real.melasAlpha_pos hq (bellmanDomain_s₂_mem_Ioo hq hqp hs))
    have hΓ_t_eq : bellmanGamma p q s.1 s.2 t = bellmanDelta p q s.1 s.2 :=
      (bellmanT_eq_of_interior hq hqp hs hpos.le).2
    have hΓ_a_lt : bellmanGamma p q s.1 s.2 a < bellmanDelta p q s.1 s.2 := by
      rw [← hΓ_t_eq]
      exact bellmanGamma_lt_of_lt hq hqp hs ⟨ha1.le, (ha_lt_t.trans ht_mem_Ioo.2).le⟩
        ⟨ht_mem_Ioo.1.le, ht_mem_Ioo.2.le⟩ ha_lt_t (hΓ_t_eq ▸ hΔ_s_pos.le)
    have hΓ_b_pos : 0 < bellmanGamma p q s.1 s.2 b :=
      bellmanGamma_pos_of_gt hq hqp hs ⟨ht_mem_Ioo.1.le, ht_mem_Ioo.2.le⟩
        ⟨(ht_mem_Ioo.1.trans ht_lt_b).le, hb_lt_t₀.le⟩ ht_lt_b (hΓ_t_eq ▸ hΔ_s_pos)
    have hΔ_lt_Γ_b : bellmanDelta p q s.1 s.2 < bellmanGamma p q s.1 s.2 b := by
      rw [← hΓ_t_eq]
      exact bellmanGamma_lt_of_lt hq hqp hs ⟨ht_mem_Ioo.1.le, ht_mem_Ioo.2.le⟩
        ⟨(ht_mem_Ioo.1.trans ht_lt_b).le, hb_lt_t₀.le⟩ ht_lt_b hΓ_b_pos.le
    obtain ⟨δ₁, hδ₁_pos, hball₁⟩ := Metric.continuousWithinAt_iff.mp
      (continuousWithinAt_bellmanGamma_sub_bellmanDelta_domain hq hqp hs ha1
        (ha_lt_t.trans ht_mem_Ioo.2))
      (bellmanDelta p q s.1 s.2 - bellmanGamma p q s.1 s.2 a) (sub_pos.mpr hΓ_a_lt)
    obtain ⟨δ₂, hδ₂_pos, hball₂⟩ := Metric.continuousWithinAt_iff.mp
      (continuousWithinAt_bellmanGamma_sub_bellmanDelta_domain hq hqp hs
        (ht_mem_Ioo.1.trans ht_lt_b) hb_lt_t₀)
      (bellmanGamma p q s.1 s.2 b - bellmanDelta p q s.1 s.2) (sub_pos.mpr hΔ_lt_Γ_b)
    obtain ⟨δ₃, hδ₃_pos, hball₃⟩ := Metric.continuousOn_iff.mp hcont_t₀ s hs
      (bellmanT0 p q s.1 s.2 - b) (sub_pos.mpr hb_lt_t₀)
    obtain ⟨δ₄, hδ₄_pos, hball₄⟩ := Metric.continuousOn_iff.mp hcont_diff s hs
      (bellmanBoundaryDiff p q s.1 s.2) hpos
    refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄),
      lt_min (lt_min hδ₁_pos hδ₂_pos) (lt_min hδ₃_pos hδ₄_pos), fun y hy hyd ↦ ?_⟩
    have hd1 := hball₁ hy (hyd.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hd2 := hball₂ hy (hyd.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have hd3 := hball₃ y hy (hyd.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hd4 := hball₄ y hy (hyd.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    rw [Real.dist_eq, abs_lt] at hd1 hd2 hd3 hd4
    have hΓ_a_y : bellmanGamma p q y.1 y.2 a < bellmanDelta p q y.1 y.2 := by linarith [hd1.2]
    have hΓ_b_y : bellmanDelta p q y.1 y.2 < bellmanGamma p q y.1 y.2 b := by linarith [hd2.1]
    have hb_lt_ty0 : b < bellmanT0 p q y.1 y.2 := by linarith [hd3.1]
    have hy_pos : 0 < bellmanBoundaryDiff p q y.1 y.2 := by linarith [hd4.1]
    obtain ⟨ht_mem_y, ht_eq_y⟩ := bellmanT_eq_of_interior hq hqp hy hy_pos.le
    have hΔ_y_pos : 0 < bellmanDelta p q y.1 y.2 := by
      rw [bellmanDelta_def]
      exact mul_pos (mul_pos hpq (bellmanDomain_s₁_mem_Ioo hq hqp hy).1)
        (Real.melasAlpha_pos hq (bellmanDomain_s₂_mem_Ioo hq hqp hy))
    have hΓ_b_y_pos : 0 < bellmanGamma p q y.1 y.2 b := hΔ_y_pos.trans hΓ_b_y
    have ha_lt_ty : a < bellmanT p q y.1 y.2 := by
      by_contra! hle
      rcases eq_or_lt_of_le hle with heq | hlt_a
      · rw [heq] at ht_eq_y
        linarith
      · have hΓ_a_y_pos := bellmanGamma_pos_of_gt hq hqp hy ht_mem_y
          ⟨ha1.le, (ha_lt_t.trans (ht_lt_b.trans hb_lt_ty0)).le⟩ hlt_a (ht_eq_y ▸ hΔ_y_pos)
        have hΓ_lt := bellmanGamma_lt_of_lt hq hqp hy ht_mem_y
          ⟨ha1.le, (ha_lt_t.trans (ht_lt_b.trans hb_lt_ty0)).le⟩ hlt_a hΓ_a_y_pos.le
        linarith
    have hty_lt_b : bellmanT p q y.1 y.2 < b := by
      by_contra! hge
      rcases eq_or_lt_of_le hge with heq | hgt_b
      · rw [← heq] at ht_eq_y
        linarith
      · have hΓ_lt := bellmanGamma_lt_of_lt hq hqp hy
          ⟨(ha1.trans (ha_lt_t.trans ht_lt_b)).le, hb_lt_ty0.le⟩ ht_mem_y hgt_b
          (ht_eq_y ▸ hΔ_y_pos.le)
        linarith
    rw [Real.dist_eq, abs_lt]
    have : δ₀ ≤ ε / 2 := min_le_right _ _
    constructor <;> linarith

/-- Continuity of `s₂ ↦ bellmanT p q s₁ s₂` on `[s₁ ^ ((q - 1) / (p - 1)), 1)`. -/
theorem continuousOn_bellmanT_s2 {p q s₁ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) :
    ContinuousOn (bellmanT p q s₁) (Ico (s₁ ^ ((q - 1) / (p - 1))) 1) := by
  have hmaps : MapsTo (fun s₂ : ℝ ↦ (s₁, s₂)) (Ico (s₁ ^ ((q - 1) / (p - 1))) 1)
      (bellmanDomain p q) := fun s₂ hs₂ ↦
    (mem_bellmanDomain_iff hq hqp).mpr ⟨hs₁.1, hs₁.2, hs₂.1, hs₂.2⟩
  exact (continuousOn_bellmanT hq hqp).comp (continuousOn_const.prodMk continuousOn_id) hmaps

/-! ### Left-Endpoint $C^1$ Regularity at `bellmanBoundaryDiff p q s₁ s₂ = 0` -/

private lemma s2_lt_bellmanS2Prime_of_boundary_eq {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hs₂ : s₂ ∈ Ico (s₁ ^ ((q - 1) / (p - 1))) 1)
    (hzero : bellmanBoundaryDiff p q s₁ s₂ = 0) :
    s₂ < bellmanS2Prime p q s₁ := by
  obtain ⟨_, _, _, hreg'_pos, _, _⟩ := lemma_2_1 hq hqp hs₁
  have hs'₂_Ico : bellmanS2Prime p q s₁ ∈ Ico (s₁ ^ ((q - 1) / (p - 1))) 1 :=
    ⟨(rpow_lt_bellmanS2Prime hq hqp hs₁).le, (bellmanS2Prime_mem_Ioo hq hqp hs₁).2⟩
  by_contra! hle
  have hle_diff :=
    (strictMonoOn_bellmanBoundaryDiff hq hqp hs₁).monotoneOn hs'₂_Ico hs₂ hle
  linarith

private lemma mul_bellmanF_eq_of_mem_Ioo {p q τ : ℝ} (hq : 1 < q) (hτ : τ ∈ Ioo 0 1) :
    (Real.melasOmega q τ - 1) * bellmanF p q τ =
      -τ * (p - (q * (p - 1) / (q - 1)) * Real.melasOmega q τ) -
        (Real.melasOmega q τ - 1) * q *
          (p * Real.melasOmega q τ ^ (q - 1) - (p - 1) * Real.melasOmega q τ ^ q) := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hw := Real.melasOmega_mem_Ioo hq hτ
  have hw1 : 1 - Real.melasOmega q τ ≠ 0 := (sub_neg.mpr hw.1).ne
  rw [bellmanF_def]
  field_simp [hw1, hq1.ne']
  ring

private lemma mul_bellmanDelta1_eq_of_mem_Ioo {p q s₁ y t : ℝ} (hq : 1 < q)
    (hτ : bellmanTau p q s₁ y t ∈ Ioo 0 1) :
    (Real.melasOmega q (bellmanTau p q s₁ y t) - 1) * bellmanDelta1 p q s₁ y t =
      (Real.melasOmega q (bellmanTau p q s₁ y t) - 1) * q *
          (p - (p - 1) * Real.melasOmega q (bellmanTau p q s₁ y t)) *
          Real.melasOmega q (bellmanTau p q s₁ y t) ^ (q - 1) +
        (p - (q * (p - 1) / (q - 1)) * Real.melasOmega q (bellmanTau p q s₁ y t)) *
          (bellmanTau p q s₁ y t - t ^ q) := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hw := Real.melasOmega_mem_Ioo hq hτ
  have hw_sub : Real.melasOmega q (bellmanTau p q s₁ y t) - 1 ≠ 0 := (sub_pos.mpr hw.1).ne'
  rw [bellmanDelta1_def]
  field_simp [hw_sub, hq1.ne']

/-- Right-hand limit of `deriv (bellmanT p q s₁)` at a threshold point where
`bellmanBoundaryDiff p q s₁ s₂ = 0`, matching the derivative formula for `bellmanT0 p q s₁`. -/
theorem tendsto_deriv_bellmanT_nhdsGT_of_boundary_eq {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hs₂ : s₂ ∈ Ico (s₁ ^ ((q - 1) / (p - 1))) 1)
    (hzero : bellmanBoundaryDiff p q s₁ s₂ = 0) :
    Tendsto (deriv (bellmanT p q s₁)) (𝓝[>] s₂)
      (𝓝 (s₁ / ((p - q) * s₂ ^ 2 * bellmanT0 p q s₁ s₂ ^ (p - q - 1) *
        (bellmanT0 p q s₁ s₂ ^ q - 1)))) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hs₂_pos : 0 < s₂ := (Real.rpow_pos_of_pos hs₁.1 _).trans_le hs₂.1
  have hsD : (s₁, s₂) ∈ bellmanDomain p q :=
    (mem_bellmanDomain_iff hq hqp).mpr ⟨hs₁.1, hs₁.2, hs₂.1, hs₂.2⟩
  set s'₂ := bellmanS2Prime p q s₁
  have hs₂_lt_s'₂ : s₂ < s'₂ := s2_lt_bellmanS2Prime_of_boundary_eq hq hqp hs₁ hs₂ hzero
  have hs'₂_lt1 : s'₂ < 1 := (bellmanS2Prime_mem_Ioo hq hqp hs₁).2
  set t₀ := bellmanT0 p q s₁ s₂
  have ht₀_gt : 1 < t₀ := bellmanT0_gt_one hq hqp hsD
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans ht₀_gt
  have ht_s₂ : bellmanT p q s₁ s₂ = t₀ := bellmanT_eq_bellmanT0_of_eq hq hqp hsD hzero
  have hIoo_mem : Ioo s₂ s'₂ ∈ 𝓝[>] s₂ := Ioo_mem_nhdsGT hs₂_lt_s'₂
  have ht_tend : Tendsto (bellmanT p q s₁) (𝓝[>] s₂) (𝓝 t₀) := by
    have hcont := continuousOn_bellmanT_s2 hq hqp hs₁ s₂ hs₂
    rw [ContinuousWithinAt, ht_s₂] at hcont
    exact hcont.mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hs₂.2)
        fun y hy ↦ ⟨hs₂.1.trans hy.1.le, hy.2⟩)))
  let τfn : ℝ → ℝ := fun y ↦ bellmanTau p q s₁ y (bellmanT p q s₁ y)
  let wfn : ℝ → ℝ := fun y ↦ Real.melasOmega q (τfn y)
  have hτ_tend : Tendsto τfn (𝓝[>] s₂) (𝓝 1) := by
    have hτ_one : bellmanTau p q s₁ s₂ t₀ = 1 := bellmanTau_bellmanT0 hq hqp hsD
    have hden_ne : t₀ ^ (p - q) - s₁ / s₂ ≠ 0 := (bellman_den_pos hq hqp hsD ht₀_gt.le).ne'
    have hnum : Tendsto (fun y ↦ bellmanT p q s₁ y ^ p - s₁) (𝓝[>] s₂) (𝓝 (t₀ ^ p - s₁)) :=
      ((continuousAt_id.rpow_const (Or.inl ht₀_pos.ne')).tendsto.comp ht_tend).sub
        tendsto_const_nhds
    have hden : Tendsto (fun y ↦ bellmanT p q s₁ y ^ (p - q) - s₁ / y) (𝓝[>] s₂)
        (𝓝 (t₀ ^ (p - q) - s₁ / s₂)) :=
      ((continuousAt_id.rpow_const (Or.inl ht₀_pos.ne')).tendsto.comp ht_tend).sub
        (tendsto_const_nhds.div nhdsWithin_le_nhds hs₂_pos.ne')
    have hq_tend := (tendsto_const_nhds (x := (p - q) / p)).mul (hnum.div hden hden_ne)
    rw [← bellmanTau_def p q s₁ s₂ t₀, hτ_one] at hq_tend
    exact hq_tend.congr (fun y ↦ (bellmanTau_def p q s₁ y (bellmanT p q s₁ y)).symm)
  have hτ_mem_ev : ∀ᶠ y in 𝓝[>] s₂, τfn y ∈ Ioo 0 1 := by
    filter_upwards [hIoo_mem] with y hy
    have hy_Ico : y ∈ Ico (s₁ ^ ((q - 1) / (p - 1))) 1 :=
      ⟨hs₂.1.trans hy.1.le, hy.2.trans hs'₂_lt1⟩
    have hyD : (s₁, y) ∈ bellmanDomain p q :=
      (mem_bellmanDomain_iff hq hqp).mpr ⟨hs₁.1, hs₁.2, hy_Ico.1, hy_Ico.2⟩
    have hy_pos : 0 < bellmanBoundaryDiff p q s₁ y := by
      have hlt := strictMonoOn_bellmanBoundaryDiff hq hqp hs₁ hs₂ hy_Ico hy.1
      linarith
    exact bellmanTau_bellmanT_mem_Ioo hq hqp hyD hy_pos
  have hw_tend : Tendsto wfn (𝓝[>] s₂) (𝓝 1) := by
    have hcont_w : Tendsto (Real.melasOmega q) (𝓝[Icc 0 1] 1) (𝓝 1) := by
      simpa only [Real.melasOmega_one hq] using
        (Real.continuousOn_melasOmega hq 1 ⟨zero_le_one, le_rfl⟩).tendsto
    refine hcont_w.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hτ_tend ?_)
    filter_upwards [hτ_mem_ev] with y hy
    exact Ioo_subset_Icc_self hy
  have hA_tend : Tendsto (bellmanA q) (𝓝[>] s₂) (𝓝 (bellmanA q s₂)) := by
    have hw_s₂ := Real.melasOmega_mem_Ioo hq ⟨hs₂_pos, hs₂.2⟩
    have hcont_w : ContinuousAt (Real.melasOmega q) s₂ :=
      (Real.continuousOn_melasOmega hq).continuousAt (Icc_mem_nhds hs₂_pos hs₂.2)
    have hw₀_pos : 0 < Real.melasOmega q s₂ := zero_lt_one.trans hw_s₂.1
    have hdenA : (q - 1) * (Real.melasOmega q s₂ - 1) ≠ 0 :=
      (mul_pos hq1 (sub_pos.mpr hw_s₂.1)).ne'
    have hcont_A : ContinuousAt (bellmanA q) s₂ := by
      have h1 : ContinuousAt (fun y : ℝ ↦ y * (Real.melasOmega q y /
          ((q - 1) * (Real.melasOmega q y - 1)) + Real.melasOmega q y ^ q / y)) s₂ :=
        continuousAt_id.mul ((hcont_w.div (continuousAt_const.mul
          (hcont_w.sub continuousAt_const)) hdenA).add
            ((hcont_w.rpow_const (Or.inl hw₀_pos.ne')).div continuousAt_id hs₂_pos.ne'))
      have hfn : (fun y : ℝ ↦ y * (Real.melasOmega q y /
          ((q - 1) * (Real.melasOmega q y - 1)) + Real.melasOmega q y ^ q / y)) = bellmanA q := by
        ext y; exact (bellmanA_def q y).symm
      rwa [hfn] at h1
    exact hcont_A.tendsto.mono_left nhdsWithin_le_nhds
  let N : ℝ → ℝ := fun y ↦
    (s₁ / y ^ 2) * ((wfn y - 1) * bellmanF p q (τfn y) - (p - q) * ((wfn y - 1) * bellmanA q y))
  let D : ℝ → ℝ := fun y ↦
    (p - q) * bellmanT p q s₁ y ^ (p - q - 1) *
      ((wfn y - 1) * bellmanDelta1 p q s₁ y (bellmanT p q s₁ y))
  have hF_tend : Tendsto (fun y ↦ (wfn y - 1) * bellmanF p q (τfn y))
      (𝓝[>] s₂) (𝓝 ((p - q) / (q - 1))) := by
    have h1 : Tendsto (fun y ↦ -τfn y * (p - (q * (p - 1) / (q - 1)) * wfn y) -
        (wfn y - 1) * q * (p * wfn y ^ (q - 1) - (p - 1) * wfn y ^ q))
        (𝓝[>] s₂) (𝓝 (-1 * (p - (q * (p - 1) / (q - 1)) * 1) -
          (1 - 1) * q * (p * (1 : ℝ) ^ (q - 1) - (p - 1) * (1 : ℝ) ^ q))) := by
      refine ((hτ_tend.neg).mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hw_tend))).sub ?_
      refine ((hw_tend.sub tendsto_const_nhds).mul tendsto_const_nhds).mul ?_
      exact (tendsto_const_nhds.mul
        ((continuousAt_id.rpow_const (Or.inl one_ne_zero)).tendsto.comp hw_tend)).sub
          (tendsto_const_nhds.mul
            ((continuousAt_id.rpow_const (Or.inl one_ne_zero)).tendsto.comp hw_tend))
    have hlim : -1 * (p - (q * (p - 1) / (q - 1)) * 1) -
        (1 - 1) * q * (p * (1 : ℝ) ^ (q - 1) - (p - 1) * (1 : ℝ) ^ q) = (p - q) / (q - 1) := by
      simp only [Real.one_rpow, sub_self, zero_mul, sub_zero, mul_one]
      field_simp [hq1.ne']
      ring
    rw [hlim] at h1
    refine h1.congr' ?_
    filter_upwards [hτ_mem_ev] with y hy
    exact (mul_bellmanF_eq_of_mem_Ioo hq hy).symm
  have hΔ₁_tend : Tendsto (fun y ↦ (wfn y - 1) * bellmanDelta1 p q s₁ y (bellmanT p q s₁ y))
      (𝓝[>] s₂) (𝓝 (((p - q) / (q - 1)) * (t₀ ^ q - 1))) := by
    have h1 : Tendsto (fun y ↦ (wfn y - 1) * q * (p - (p - 1) * wfn y) * wfn y ^ (q - 1) +
        (p - (q * (p - 1) / (q - 1)) * wfn y) * (τfn y - bellmanT p q s₁ y ^ q))
        (𝓝[>] s₂) (𝓝 ((1 - 1) * q * (p - (p - 1) * 1) * (1 : ℝ) ^ (q - 1) +
          (p - (q * (p - 1) / (q - 1)) * 1) * (1 - t₀ ^ q))) := by
      refine Tendsto.add ?_ ?_
      · refine (((hw_tend.sub tendsto_const_nhds).mul tendsto_const_nhds).mul
          (tendsto_const_nhds.sub (tendsto_const_nhds.mul hw_tend))).mul ?_
        exact (continuousAt_id.rpow_const (Or.inl one_ne_zero)).tendsto.comp hw_tend
      · refine (tendsto_const_nhds.sub (tendsto_const_nhds.mul hw_tend)).mul ?_
        exact hτ_tend.sub ((continuousAt_id.rpow_const (Or.inl ht₀_pos.ne')).tendsto.comp ht_tend)
    have hlim : (1 - 1) * q * (p - (p - 1) * 1) * (1 : ℝ) ^ (q - 1) +
        (p - (q * (p - 1) / (q - 1)) * 1) * (1 - t₀ ^ q) =
        ((p - q) / (q - 1)) * (t₀ ^ q - 1) := by
      simp only [sub_self, zero_mul, zero_add, mul_one]
      field_simp [hq1.ne']
      ring
    rw [hlim] at h1
    refine h1.congr' ?_
    filter_upwards [hτ_mem_ev] with y hy
    exact (mul_bellmanDelta1_eq_of_mem_Ioo hq hy).symm
  have hA_mul_tend : Tendsto (fun y ↦ (wfn y - 1) * bellmanA q y) (𝓝[>] s₂) (𝓝 0) := by
    have h1 := (hw_tend.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul hA_tend
    simpa only [sub_self, zero_mul] using h1
  have hN_tend : Tendsto N (𝓝[>] s₂) (𝓝 ((s₁ / s₂ ^ 2) * ((p - q) / (q - 1)))) := by
    have hs_tend : Tendsto (fun y : ℝ ↦ s₁ / y ^ 2) (𝓝[>] s₂) (𝓝 (s₁ / s₂ ^ 2)) :=
      tendsto_const_nhds.div ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2)
        (pow_ne_zero 2 hs₂_pos.ne')
    have hdiff := hF_tend.sub ((tendsto_const_nhds (x := p - q)).mul hA_mul_tend)
    have hmul := hs_tend.mul hdiff
    simpa only [mul_zero, sub_zero] using hmul
  set D₀ := (p - q) * t₀ ^ (p - q - 1) * (((p - q) / (q - 1)) * (t₀ ^ q - 1))
  have hD₀_pos : 0 < D₀ :=
    mul_pos (mul_pos hpq (Real.rpow_pos_of_pos ht₀_pos _))
      (mul_pos (div_pos hpq hq1) (sub_pos.mpr (Real.one_lt_rpow ht₀_gt hq0)))
  have hD_tend : Tendsto D (𝓝[>] s₂) (𝓝 D₀) :=
    (tendsto_const_nhds.mul
      ((continuousAt_id.rpow_const (Or.inl ht₀_pos.ne')).tendsto.comp ht_tend)).mul hΔ₁_tend
  have hND_tend : Tendsto (fun y ↦ N y / D y) (𝓝[>] s₂)
      (𝓝 (((s₁ / s₂ ^ 2) * ((p - q) / (q - 1))) / D₀)) :=
    hN_tend.div hD_tend hD₀_pos.ne'
  have hlim_eq : ((s₁ / s₂ ^ 2) * ((p - q) / (q - 1))) / D₀ =
      s₁ / ((p - q) * s₂ ^ 2 * t₀ ^ (p - q - 1) * (t₀ ^ q - 1)) := by
    dsimp only [D₀]
    have ht₀_rpow_ne : (t₀ ^ (p - q - 1) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht₀_pos _).ne'
    have ht₀_sub_ne : t₀ ^ q - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow ht₀_gt hq0)).ne'
    field_simp [hs₂_pos.ne', hpq.ne', hq1.ne', ht₀_rpow_ne, ht₀_sub_ne]
  rw [hlim_eq] at hND_tend
  refine hND_tend.congr' ?_
  filter_upwards [hIoo_mem] with y hy
  have hy_Ioo : y ∈ Ioo (s₁ ^ ((q - 1) / (p - 1))) 1 :=
    ⟨hs₂.1.trans_lt hy.1, hy.2.trans hs'₂_lt1⟩
  have hy_Ico : y ∈ Ico (s₁ ^ ((q - 1) / (p - 1))) 1 := Ioo_subset_Ico_self hy_Ioo
  have hyD : (s₁, y) ∈ bellmanDomain p q :=
    (mem_bellmanDomain_iff hq hqp).mpr ⟨hs₁.1, hs₁.2, hy_Ico.1, hy_Ico.2⟩
  have hy_reg : 0 < bellmanBoundaryDiff p q s₁ y := by
    have hlt := strictMonoOn_bellmanBoundaryDiff hq hqp hs₁ hs₂ hy_Ico hy.1
    linarith
  have h2p10 := deriv_bellmanT_mul_delta1_eq_of_pos hq hqp hs₁ hy_Ioo hy_reg
  have hτ_y : τfn y ∈ Ioo 0 1 := bellmanTau_bellmanT_mem_Ioo hq hqp hyD hy_reg
  have hw_sub : wfn y - 1 ≠ 0 := (sub_pos.mpr (Real.melasOmega_mem_Ioo hq hτ_y).1).ne'
  have ht_y_pos : 0 < bellmanT p q s₁ y := zero_lt_one.trans (bellmanT_gt_one hq hqp hyD)
  have hΔ₁_pos : 0 < bellmanDelta1 p q s₁ y (bellmanT p q s₁ y) :=
    bellmanDelta1_pos hq hqp hyD (bellmanT_gt_one hq hqp hyD).le hτ_y
      (bellmanT_eq_of_interior hq hqp hyD hy_reg.le).2
  have hD_ne : D y ≠ 0 := by
    dsimp only [D]
    exact mul_ne_zero (mul_ne_zero hpq.ne' (Real.rpow_pos_of_pos ht_y_pos _).ne')
      (mul_ne_zero hw_sub hΔ₁_pos.ne')
  refine (eq_div_of_mul_eq hD_ne ?_).symm
  dsimp only [N, D]
  calc
    deriv (bellmanT p q s₁) y * ((p - q) * bellmanT p q s₁ y ^ (p - q - 1) *
        ((wfn y - 1) * bellmanDelta1 p q s₁ y (bellmanT p q s₁ y)))
      = (wfn y - 1) * (deriv (bellmanT p q s₁) y * ((p - q) * bellmanT p q s₁ y ^ (p - q - 1) *
          bellmanDelta1 p q s₁ y (bellmanT p q s₁ y))) := by ring
    _ = (wfn y - 1) * ((s₁ / y ^ 2) * (bellmanF p q (τfn y) - (p - q) * bellmanA q y)) := by
        rw [h2p10]
    _ = (s₁ / y ^ 2) * ((wfn y - 1) * bellmanF p q (τfn y) -
          (p - q) * ((wfn y - 1) * bellmanA q y)) := by ring

/-- Right-sided differentiability of `bellmanT p q s₁` on `Ici s₂` at any threshold point where
`bellmanBoundaryDiff p q s₁ s₂ = 0`, with right derivative matching `bellmanT0 p q s₁`. -/
theorem hasDerivWithinAt_bellmanT_Ici_of_boundary_eq {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hs₂ : s₂ ∈ Ico (s₁ ^ ((q - 1) / (p - 1))) 1)
    (hzero : bellmanBoundaryDiff p q s₁ s₂ = 0) :
    HasDerivWithinAt (bellmanT p q s₁)
      (s₁ / ((p - q) * s₂ ^ 2 * bellmanT0 p q s₁ s₂ ^ (p - q - 1) *
        (bellmanT0 p q s₁ s₂ ^ q - 1)))
      (Ici s₂) s₂ := by
  set d₀ := s₁ / ((p - q) * s₂ ^ 2 * bellmanT0 p q s₁ s₂ ^ (p - q - 1) *
    (bellmanT0 p q s₁ s₂ ^ q - 1))
  set s'₂ := bellmanS2Prime p q s₁
  have hs₂_lt_s'₂ : s₂ < s'₂ := s2_lt_bellmanS2Prime_of_boundary_eq hq hqp hs₁ hs₂ hzero
  have hs'₂_lt1 : s'₂ < 1 := (bellmanS2Prime_mem_Ioo hq hqp hs₁).2
  have hcont := continuousOn_bellmanT_s2 hq hqp hs₁
  have htend := tendsto_deriv_bellmanT_nhdsGT_of_boundary_eq hq hqp hs₁ hs₂ hzero
  have hdiff_eq : Ici s₂ \ {s₂} = Ioi s₂ := by
    ext x
    simp [lt_iff_le_and_ne]
  rw [hasDerivWithinAt_iff_tendsto_slope, hdiff_eq]
  rw [Metric.tendsto_nhdsWithin_nhds] at htend ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hball⟩ := htend ε hε
  refine ⟨min δ₁ (s'₂ - s₂), lt_min hδ₁_pos (sub_pos.mpr hs₂_lt_s'₂), fun y hy_gt hyd ↦ ?_⟩
  have hy_lt : y < s'₂ := by
    have h1 : dist y s₂ < s'₂ - s₂ := hyd.trans_le (min_le_right _ _)
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy_gt)] at h1
    linarith
  have hIcc_sub : Icc s₂ y ⊆ Ico (s₁ ^ ((q - 1) / (p - 1))) 1 :=
    fun z hz ↦ ⟨hs₂.1.trans hz.1, (hz.2.trans_lt hy_lt).trans hs'₂_lt1⟩
  have hdiff_Ioo : DifferentiableOn ℝ (bellmanT p q s₁) (Ioo s₂ y) := by
    intro z hz
    have hz_Ioo : z ∈ Ioo (s₁ ^ ((q - 1) / (p - 1))) 1 :=
      ⟨hs₂.1.trans_lt hz.1, (hz.2.trans hy_lt).trans hs'₂_lt1⟩
    have hz_reg : 0 < bellmanBoundaryDiff p q s₁ z := by
      have hlt := strictMonoOn_bellmanBoundaryDiff hq hqp hs₁ hs₂ (Ioo_subset_Ico_self hz_Ioo) hz.1
      linarith
    exact (differentiableAt_bellmanT_s2_of_pos hq hqp hs₁ hz_Ioo hz_reg).differentiableWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope (bellmanT p q s₁) hy_gt
    (hcont.mono hIcc_sub) hdiff_Ioo
  have hc_dist : dist c s₂ < δ₁ := by
    have h1 : dist y s₂ < δ₁ := hyd.trans_le (min_le_left _ _)
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc_mem.1)]
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy_gt)] at h1
    linarith [hc_mem.2]
  rw [← slope_def_field] at hc_eq
  rw [← hc_eq]
  exact hball hc_mem.1 hc_dist

/-- Full two-sided differentiability of `bellmanT p q s₁` at a threshold point
`s₂ ∈ (s₁ ^ ((q - 1) / (p - 1)), 1)` satisfying `bellmanBoundaryDiff p q s₁ s₂ = 0`. -/
theorem hasDerivAt_bellmanT_of_boundary_eq_of_lt {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hs₂ : s₂ ∈ Ioo (s₁ ^ ((q - 1) / (p - 1))) 1)
    (hzero : bellmanBoundaryDiff p q s₁ s₂ = 0) :
    HasDerivAt (bellmanT p q s₁)
      (s₁ / ((p - q) * s₂ ^ 2 * bellmanT0 p q s₁ s₂ ^ (p - q - 1) *
        (bellmanT0 p q s₁ s₂ ^ q - 1))) s₂ := by
  have hs₂_Ico : s₂ ∈ Ico (s₁ ^ ((q - 1) / (p - 1))) 1 := Ioo_subset_Ico_self hs₂
  have hright := hasDerivWithinAt_bellmanT_Ici_of_boundary_eq hq hqp hs₁ hs₂_Ico hzero
  have hleft_t₀ : HasDerivWithinAt (bellmanT0 p q s₁)
      (s₁ / ((p - q) * s₂ ^ 2 * bellmanT0 p q s₁ s₂ ^ (p - q - 1) *
        (bellmanT0 p q s₁ s₂ ^ q - 1))) (Iic s₂) s₂ :=
    (hasDerivAt_bellmanT0_s2 hq hqp hs₁ hs₂).hasDerivWithinAt
  have hev_left : bellmanT p q s₁ =ᶠ[𝓝[Iic s₂] s₂] bellmanT0 p q s₁ := by
    have hmem : Ioc (s₁ ^ ((q - 1) / (p - 1))) s₂ ∈ 𝓝[Iic s₂] s₂ := by
      refine mem_of_superset (inter_mem_nhdsWithin (Iic s₂) (Ioi_mem_nhds hs₂.1)) ?_
      intro y hy
      exact ⟨hy.2, hy.1⟩
    filter_upwards [hmem] with y hy
    rcases eq_or_lt_of_le hy.2 with rfl | hlt_y
    · have hsD : (s₁, y) ∈ bellmanDomain p q :=
        (mem_bellmanDomain_iff hq hqp).mpr ⟨hs₁.1, hs₁.2, hs₂.1.le, hs₂.2⟩
      exact bellmanT_eq_bellmanT0_of_eq hq hqp hsD hzero
    · have hy_Ico : y ∈ Ico (s₁ ^ ((q - 1) / (p - 1))) 1 :=
        ⟨hy.1.le, hlt_y.trans hs₂.2⟩
      have hneg : bellmanBoundaryDiff p q s₁ y < 0 := by
        have hlt := strictMonoOn_bellmanBoundaryDiff hq hqp hs₁ hy_Ico hs₂_Ico hlt_y
        linarith
      exact bellmanT_eq_bellmanT0 (not_le.mpr hneg)
  have hleft : HasDerivWithinAt (bellmanT p q s₁)
      (s₁ / ((p - q) * s₂ ^ 2 * bellmanT0 p q s₁ s₂ ^ (p - q - 1) *
        (bellmanT0 p q s₁ s₂ ^ q - 1))) (Iic s₂) s₂ :=
    hleft_t₀.congr_of_eventuallyEq hev_left
      (bellmanT_eq_bellmanT0_of_eq hq hqp
        ((mem_bellmanDomain_iff hq hqp).mpr ⟨hs₁.1, hs₁.2, hs₂.1.le, hs₂.2⟩) hzero)
  have hunion := hright.union hleft
  rwa [Ici_union_Iic, hasDerivWithinAt_univ] at hunion

/-! ### Unified Threshold Regularity at `bellmanS2Star p q s₁` -/

/-- Positivity of the right-sided derivative `derivWithin (bellmanT p q s₁) (Ici s₂) s₂` on
`[s₁ ^ ((q - 1) / (p - 1)), s'₂)` in the strict interior regime
`0 < bellmanBoundaryDiff p q s₁ s₂`. -/
theorem derivWithin_bellmanT_Ici_pos_of_pos {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hs₂ : s₂ ∈ Ico (s₁ ^ ((q - 1) / (p - 1))) (bellmanS2Prime p q s₁))
    (hreg_pos : 0 < bellmanBoundaryDiff p q s₁ s₂) :
    0 < derivWithin (bellmanT p q s₁) (Ici s₂) s₂ := by
  have hp : 1 < p := hq.trans hqp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hpq : 0 < p - q := sub_pos.mpr hqp
  set s'₂ := bellmanS2Prime p q s₁
  set lam := Real.melasOmega p s₁
  have hlam : lam ∈ Ioo 1 (p / (p - 1)) := Real.melasOmega_mem_Ioo hp hs₁
  have hlam0 : 0 < lam := zero_lt_one.trans hlam.1
  have hdiv_lt : p / (p - 1) < q / (q - 1) := by
    rw [div_lt_div_iff₀ hp1 hq1]
    nlinarith
  have hlam_q : lam ∈ Ioo 1 (q / (q - 1)) := ⟨hlam.1, hlam.2.trans hdiv_lt⟩
  have hs'₂D := bellmanS2Prime_mem_bellmanDomain hq hqp hs₁
  have hs'₂_Ioo : s'₂ ∈ Ioo 0 1 := bellmanDomain_s₂_mem_Ioo hq hqp hs'₂D
  have hs₂_Ico : s₂ ∈ Ico (s₁ ^ ((q - 1) / (p - 1))) 1 := ⟨hs₂.1, hs₂.2.trans hs'₂_Ioo.2⟩
  have hs₂_pos : 0 < s₂ := (Real.rpow_pos_of_pos hs₁.1 _).trans_le hs₂.1
  have hs₂_Ioo : s₂ ∈ Ioo 0 1 := ⟨hs₂_pos, hs₂_Ico.2⟩
  have hsD : (s₁, s₂) ∈ bellmanDomain p q :=
    (mem_bellmanDomain_iff hq hqp).mpr ⟨hs₁.1, hs₁.2, hs₂_Ico.1, hs₂_Ico.2⟩
  obtain ⟨_, _, _, _, _, hτ'_eq⟩ := lemma_2_1 hq hqp hs₁
  obtain ⟨hF'_eq, _⟩ := lemma_2_2 hq hqp hs₁
  rw [hτ'_eq] at hF'_eq
  set t := bellmanT p q s₁ s₂
  obtain ⟨ht_mem, ht_eq⟩ := bellmanT_eq_of_interior hq hqp hsD hreg_pos.le
  have ht_gt1 : 1 < t := bellmanT_gt_one hq hqp hsD
  have ht_le_lam : t ≤ lam := bellmanT_le_melasOmega hq hqp hsD
  set τ := bellmanTau p q s₁ s₂ t
  have hτ_mem : τ ∈ Ioo 0 1 := bellmanTau_bellmanT_mem_Ioo hq hqp hsD hreg_pos
  set w := Real.melasOmega q τ
  have hw : w ∈ Ioo 1 (q / (q - 1)) := Real.melasOmega_mem_Ioo hq hτ_mem
  have hw0 : 0 < w := zero_lt_one.trans hw.1
  have hden_pos : 0 < t ^ (p - q) - s₁ / s₂ := bellman_den_pos hq hqp hsD ht_mem.1
  have hden'_pos : 0 < lam ^ (p - q) - s₁ / s'₂ :=
    bellman_den_pos hq hqp hs'₂D hlam.1.le
  have hα_gt : Real.melasAlpha q s'₂ < Real.melasAlpha q s₂ :=
    Real.strictAntiOn_melasAlpha hq ⟨hs₂_pos, hs₂_Ico.2.le⟩ (Ioo_subset_Ioc_self hs'₂_Ioo) hs₂.2
  have hlam_qpow : lam ^ q = lam ^ (q - 1) * lam := by
    calc
      lam ^ q = lam ^ ((q - 1) + 1) := by congr 1; ring
      _ = lam ^ (q - 1) * lam ^ (1 : ℝ) := Real.rpow_add hlam0 _ _
      _ = lam ^ (q - 1) * lam := by rw [Real.rpow_one]
  have hlam_pq : lam ^ (p - 1) = lam ^ (p - q) * lam ^ (q - 1) := by
    rw [← Real.rpow_add hlam0]
    congr 1
    ring
  have hlam_p : lam ^ p = lam ^ (p - 1) * lam := by
    calc
      lam ^ p = lam ^ ((p - 1) + 1) := by congr 1; ring
      _ = lam ^ (p - 1) * lam ^ (1 : ℝ) := Real.rpow_add hlam0 _ _
      _ = lam ^ (p - 1) * lam := by rw [Real.rpow_one]
  have hlam_q1_ne : (lam ^ (q - 1) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlam0 _).ne'
  have hlam_pq_ne : (lam ^ (p - q) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlam0 _).ne'
  have hq_lin_ne : q - (q - 1) * lam ≠ 0 := by
    have : (q - 1) * lam < q := (lt_div_iff₀' hq1).mp hlam_q.2
    linarith
  have hs₁_eq : s₁ = Real.melasFunc p lam :=
    (Real.melasFunc_melasOmega hp (Ioo_subset_Icc_self hs₁)).symm
  have hs'₂_eq : s'₂ = Real.melasFunc q lam := bellmanS2Prime_def p q s₁
  have hα_s'₂ : Real.melasAlpha q s'₂ = q * (lam - 1) / (q - (q - 1) * lam) := by
    rw [Real.melasAlpha_def]
    have hw_s'₂ : Real.melasOmega q s'₂ = lam := by
      rw [hs'₂_eq]
      exact Real.melasOmega_melasFunc hq (Ioo_subset_Icc_self hlam_q)
    rw [hw_s'₂, hs'₂_eq, Real.melasFunc_def, hlam_qpow]
    field_simp [hlam_q1_ne, hq_lin_ne]
    ring
  have hden'_eq : lam ^ (p - q) - s₁ / s'₂ =
      lam ^ (p - q) * (p - q) * (lam - 1) / (q - (q - 1) * lam) := by
    rw [hs₁_eq, hs'₂_eq, Real.melasFunc_def, Real.melasFunc_def, hlam_qpow, hlam_p, hlam_pq]
    field_simp [hlam_q1_ne, hq_lin_ne]
    ring
  have h_2p26 : q / lam ^ (p - q) =
      (p - q) * (q * (lam - 1) / (q - (q - 1) * lam)) / (lam ^ (p - q) - s₁ / s'₂) := by
    rw [hden'_eq, mul_div_assoc, div_div_div_cancel_right₀ hq_lin_ne]
    field_simp [hlam_pq_ne, (sub_pos.mpr hlam.1).ne', hpq.ne']
  have hden_lt : t ^ (p - q) - s₁ / s₂ < lam ^ (p - q) - s₁ / s'₂ := by
    have hpow_le : t ^ (p - q) ≤ lam ^ (p - q) :=
      Real.rpow_le_rpow (zero_lt_one.trans ht_gt1).le ht_le_lam hpq.le
    have hdiv_lt' : s₁ / s'₂ < s₁ / s₂ := div_lt_div_of_pos_left hs₁.1 hs₂_pos hs₂.2
    linarith
  have h_2p23 : q / lam ^ (p - q) < (p - q) * Real.melasAlpha q s₂ / (t ^ (p - q) - s₁ / s₂) := by
    have hnum_lt :
        (p - q) * (q * (lam - 1) / (q - (q - 1) * lam)) < (p - q) * Real.melasAlpha q s₂ := by
      rw [← hα_s'₂]
      exact mul_lt_mul_of_pos_left hα_gt hpq
    calc
      q / lam ^ (p - q)
        = (p - q) * (q * (lam - 1) / (q - (q - 1) * lam)) / (lam ^ (p - q) - s₁ / s'₂) := h_2p26
      _ < (p - q) * Real.melasAlpha q s₂ / (lam ^ (p - q) - s₁ / s'₂) :=
        div_lt_div_of_pos_right hnum_lt hden'_pos
      _ < (p - q) * Real.melasAlpha q s₂ / (t ^ (p - q) - s₁ / s₂) :=
        div_lt_div_of_pos_left
          (mul_pos hpq (Real.melasAlpha_pos hq hs₂_Ioo)) hden_pos hden_lt
  have hφ_lam : q * (p * lam ^ (q - 1) - (p - 1) * lam ^ q) = q * s₁ / lam ^ (p - q) := by
    rw [hs₁_eq, Real.melasFunc_def, hlam_p, hlam_qpow, hlam_pq]
    field_simp [hlam_pq_ne]
  have hφ_w : q * (p * w ^ (q - 1) - (p - 1) * w ^ q) =
      (p - q) * s₁ * Real.melasAlpha q s₂ / (t ^ (p - q) - s₁ / s₂) := by
    have hΓ := ht_eq
    rw [bellmanGamma_def, bellmanDelta_def] at hΓ
    exact (eq_div_iff hden_pos.ne').mpr hΓ
  have hφ_lt : q * (p * lam ^ (q - 1) - (p - 1) * lam ^ q) <
      q * (p * w ^ (q - 1) - (p - 1) * w ^ q) := by
    rw [hφ_lam, hφ_w]
    have hmul := mul_lt_mul_of_pos_left h_2p23 hs₁.1
    convert hmul using 1 <;> ring
  have hw_lt_lam : w < lam := by
    by_contra! hle
    have := (strictAntiOn_mixedBellmanPoly hq hqp).antitoneOn hlam.1.le hw.1.le hle
    nlinarith
  have hτ_gt_s'₂ : s'₂ < τ := by
    have hH_lt : Real.melasFunc q lam < Real.melasFunc q w :=
      Real.strictAntiOn_melasFunc_Ici hq hw.1.le hlam.1.le hw_lt_lam
    rw [← hs'₂_eq, Real.melasFunc_melasOmega hq (Ioo_subset_Icc_self hτ_mem)] at hH_lt
    exact hH_lt
  have hF_gt : (p - q) * bellmanA q s₂ < bellmanF p q τ := by
    calc
      (p - q) * bellmanA q s₂
        < (p - q) * bellmanA q s'₂ :=
          mul_lt_mul_of_pos_left (lemma_2_3 hq hs₂_Ioo hs'₂_Ioo hs₂.2) hpq
      _ = bellmanF p q s'₂ := hF'_eq.symm
      _ < bellmanF p q τ := lemma_2_4 hq hqp hs'₂_Ioo hτ_mem hτ_gt_s'₂
  have hΔ₁_pos : 0 < bellmanDelta1 p q s₁ s₂ t :=
    bellmanDelta1_pos hq hqp hsD ht_mem.1 hτ_mem ht_eq
  have hfac_pos : 0 < (p - q) * t ^ (p - q - 1) * bellmanDelta1 p q s₁ s₂ t :=
    mul_pos (mul_pos hpq (Real.rpow_pos_of_pos (zero_lt_one.trans ht_gt1) _)) hΔ₁_pos
  have hrhs_pos : 0 < (s₁ / s₂ ^ 2) * (bellmanF p q τ - (p - q) * bellmanA q s₂) :=
    mul_pos (div_pos hs₁.1 (sq_pos_of_pos hs₂_pos)) (sub_pos.mpr hF_gt)
  have h2p10 := derivWithin_bellmanT_mul_delta1_eq_of_pos hq hqp hs₁ hs₂_Ico hreg_pos
  by_contra! hnonpos
  have : derivWithin (bellmanT p q s₁) (Ici s₂) s₂ *
      ((p - q) * t ^ (p - q - 1) * bellmanDelta1 p q s₁ s₂ t) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hnonpos hfac_pos.le
  linarith

/-- Right-sided differentiability of `s₂ ↦ bellmanT p q s₁ s₂` on `Ici (bellmanS2Star p q s₁)`
at the threshold `bellmanS2Star p q s₁`. -/
theorem differentiableWithinAt_bellmanT_s2Star {p q s₁ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) :
    DifferentiableWithinAt ℝ (bellmanT p q s₁) (Ici (bellmanS2Star p q s₁))
      (bellmanS2Star p q s₁) := by
  have hs_thresh := bellmanS2Star_mem_Ico hq hqp hs₁
  have hs'₂_lt1 : bellmanS2Prime p q s₁ < 1 := (bellmanS2Prime_mem_Ioo hq hqp hs₁).2
  have hs_Ico : bellmanS2Star p q s₁ ∈ Ico (s₁ ^ ((q - 1) / (p - 1))) 1 :=
    ⟨hs_thresh.1, hs_thresh.2.trans hs'₂_lt1⟩
  have hnonneg : 0 ≤ bellmanBoundaryDiff p q s₁ (bellmanS2Star p q s₁) :=
    (mem_Ico_bellmanS2Star_iff hq hqp hs₁ hs_Ico).mp le_rfl
  rcases lt_or_eq_of_le hnonneg with hpos | heq
  · exact differentiableWithinAt_bellmanT_Ici_of_pos hq hqp hs₁ hs_Ico hpos
  · exact (hasDerivWithinAt_bellmanT_Ici_of_boundary_eq hq hqp hs₁ hs_Ico
      heq.symm).differentiableWithinAt

/-- Positivity of the right-sided derivative of `s₂ ↦ bellmanT p q s₁ s₂` on
`Ici (bellmanS2Star p q s₁)` at `bellmanS2Star p q s₁`. -/
theorem derivWithin_bellmanT_s2Star_pos {p q s₁ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) :
    0 < derivWithin (bellmanT p q s₁) (Ici (bellmanS2Star p q s₁)) (bellmanS2Star p q s₁) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hs_thresh := bellmanS2Star_mem_Ico hq hqp hs₁
  have hs'₂_lt1 : bellmanS2Prime p q s₁ < 1 := (bellmanS2Prime_mem_Ioo hq hqp hs₁).2
  have hs_Ico : bellmanS2Star p q s₁ ∈ Ico (s₁ ^ ((q - 1) / (p - 1))) 1 :=
    ⟨hs_thresh.1, hs_thresh.2.trans hs'₂_lt1⟩
  have hnonneg : 0 ≤ bellmanBoundaryDiff p q s₁ (bellmanS2Star p q s₁) :=
    (mem_Ico_bellmanS2Star_iff hq hqp hs₁ hs_Ico).mp le_rfl
  rcases lt_or_eq_of_le hnonneg with hpos | heq
  · exact derivWithin_bellmanT_Ici_pos_of_pos hq hqp hs₁ hs_thresh hpos
  · have hd := hasDerivWithinAt_bellmanT_Ici_of_boundary_eq hq hqp hs₁ hs_Ico heq.symm
    rw [hd.derivWithin (uniqueDiffWithinAt_Ici _)]
    have hsD := bellmanS2Star_mem_bellmanDomain hq hqp hs₁
    have hs_pos : 0 < bellmanS2Star p q s₁ := (Real.rpow_pos_of_pos hs₁.1 _).trans_le hs_thresh.1
    have ht₀_gt : 1 < bellmanT0 p q s₁ (bellmanS2Star p q s₁) := bellmanT0_gt_one hq hqp hsD
    have ht₀_pos : 0 < bellmanT0 p q s₁ (bellmanS2Star p q s₁) := zero_lt_one.trans ht₀_gt
    exact div_pos hs₁.1
      (mul_pos (mul_pos (mul_pos hpq (sq_pos_of_pos hs_pos))
        (Real.rpow_pos_of_pos ht₀_pos _))
        (sub_pos.mpr (Real.one_lt_rpow ht₀_gt hq0)))

private lemma hasDerivAt_bellmanT_s2Star_of_lt {p q s₁ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hlt : s₁ ^ ((q - 1) / (p - 1)) < bellmanS2Star p q s₁) :
    HasDerivAt (bellmanT p q s₁)
      (s₁ / ((p - q) * bellmanS2Star p q s₁ ^ 2 *
        bellmanT0 p q s₁ (bellmanS2Star p q s₁) ^ (p - q - 1) *
        (bellmanT0 p q s₁ (bellmanS2Star p q s₁) ^ q - 1)))
      (bellmanS2Star p q s₁) := by
  have hs_thresh := bellmanS2Star_mem_Ico hq hqp hs₁
  have hs'₂_lt1 : bellmanS2Prime p q s₁ < 1 := (bellmanS2Prime_mem_Ioo hq hqp hs₁).2
  have hs_Ioo : bellmanS2Star p q s₁ ∈ Ioo (s₁ ^ ((q - 1) / (p - 1))) 1 :=
    ⟨hlt, hs_thresh.2.trans hs'₂_lt1⟩
  have hsD := bellmanS2Star_mem_bellmanDomain hq hqp hs₁
  have hs_eq : bellmanS2Star p q s₁ = bellmanS2DoublePrime p q s₁ := by
    rw [bellmanS2Star_def] at hlt ⊢
    rcases max_cases (s₁ ^ ((q - 1) / (p - 1))) (bellmanS2DoublePrime p q s₁) with
      ⟨hmax, _⟩ | ⟨hmax, _⟩
    · exfalso; linarith
    · exact hmax
  have hH_eq : bellmanThresholdH p q (bellmanS2Star p q s₁) = 1 / s₁ ^ q := by
    rw [hs_eq]
    exact bellmanThresholdH_bellmanS2DoublePrime hq hqp hs₁
  have hzero : bellmanBoundaryDiff p q s₁ (bellmanS2Star p q s₁) = 0 :=
    (bellmanBoundaryDiff_eq_zero_iff_eq_bellmanThresholdH hq hqp hsD).mpr hH_eq
  exact hasDerivAt_bellmanT_of_boundary_eq_of_lt hq hqp hs₁ hs_Ioo hzero

/-- Two-sided differentiability of `s₂ ↦ bellmanT p q s₁ s₂` at `bellmanS2Star p q s₁`
whenever `s₁ ^ ((q - 1) / (p - 1)) < bellmanS2Star p q s₁`. -/
theorem differentiableAt_bellmanT_s2Star_of_lt {p q s₁ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hlt : s₁ ^ ((q - 1) / (p - 1)) < bellmanS2Star p q s₁) :
    DifferentiableAt ℝ (bellmanT p q s₁) (bellmanS2Star p q s₁) :=
  (hasDerivAt_bellmanT_s2Star_of_lt hq hqp hs₁ hlt).differentiableAt

/-- Positivity of the two-sided derivative `deriv (bellmanT p q s₁) (bellmanS2Star p q s₁)`
whenever `s₁ ^ ((q - 1) / (p - 1)) < bellmanS2Star p q s₁`. -/
theorem deriv_bellmanT_s2Star_pos_of_lt {p q s₁ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hlt : s₁ ^ ((q - 1) / (p - 1)) < bellmanS2Star p q s₁) :
    0 < deriv (bellmanT p q s₁) (bellmanS2Star p q s₁) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hsD := bellmanS2Star_mem_bellmanDomain hq hqp hs₁
  have hs_pos : 0 < bellmanS2Star p q s₁ :=
    (Real.rpow_pos_of_pos hs₁.1 _).trans hlt
  have ht₀_gt : 1 < bellmanT0 p q s₁ (bellmanS2Star p q s₁) := bellmanT0_gt_one hq hqp hsD
  have ht₀_pos : 0 < bellmanT0 p q s₁ (bellmanS2Star p q s₁) := zero_lt_one.trans ht₀_gt
  rw [(hasDerivAt_bellmanT_s2Star_of_lt hq hqp hs₁ hlt).deriv]
  exact div_pos hs₁.1
    (mul_pos (mul_pos (mul_pos hpq (sq_pos_of_pos hs_pos))
      (Real.rpow_pos_of_pos ht₀_pos _))
      (sub_pos.mpr (Real.one_lt_rpow ht₀_gt hq0)))

end Papers.arxiv_2501_14236
