module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumon Koga, Miroslav Krstic, "Safe
   Stabilization of the Stefan Problem with a High-Order Moving Boundary Dynamics by PDE
   Backstepping", arXiv:2510.06571, https://arxiv.org/abs/2510.06571v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Intrinsic Moving-Domain Calculus and Weak Parabolic Minimum Principle

Provides the moving-domain calculus and parabolic maximum/minimum principle tools used across the
Stefan problem safety and Lyapunov analyses in Koga and Krstic (`arXiv:2510.06571`, Sections II–IV):

- `hasDerivAt_integral_upper_moving`: Leibniz differentiation rule for
  $t \mapsto \int_a^{s(t)} F(x, t)\,dx$ on the intrinsic moving domain
  $\{(x, t) : t \in [t_1, t_2],\, a \le x \le s(t)\}$ without unphysical extensions beyond $s(t)$.
- `eq_neg_mul_of_moving_interface_eq_zero_moving`: moving-interface chain rule
  $w_t(s(t_0), t_0) = -\dot{s}(t_0) w_x(s(t_0), t_0)$ when $w(s(t), t) = 0$.
- `weak_min_principle_moving_domain`: weak parabolic minimum principle on
  $\{(x, t) : t \in [0, \tau],\, 0 \le x \le s(t)\}$, giving $T(x, t) \ge T_{\mathrm{m}}$ and
  $T_x(s(t), t) \le 0$.
-/

@[expose] public section

namespace Papers.arxiv_2510_06571

open MeasureTheory Set Filter Topology

/-! ### 1. Compactness of Moving Domain and Moving-Boundary Leibniz Rule -/

private lemma movingDomain_isCompact {s : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hs_cont : ContinuousOn s (Icc t₁ t₂)) (hs_pos : ∀ t ∈ Icc t₁ t₂, 0 < s t) :
    IsCompact {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc 0 (s q.2)} := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) := isCompact_Icc.prod isCompact_Icc
  have hs_snd : ContinuousOn (fun p : ℝ × ℝ ↦ s p.2) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) :=
    hs_cont.comp continuousOn_snd (fun _ hp ↦ hp.2)
  have hφ : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 * s p.2, p.2)) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) :=
    (continuousOn_fst.mul hs_snd).prodMk continuousOn_snd
  have heq : (fun p : ℝ × ℝ ↦ (p.1 * s p.2, p.2)) '' (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) =
      {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc 0 (s q.2)} := by
    ext ⟨x, t⟩
    simp only [mem_image, mem_prod, mem_Icc, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ξ, τ⟩, ⟨⟨hξ0, hξ1⟩, hτ⟩, rfl, rfl⟩
      exact ⟨hτ, mul_nonneg hξ0 (hs_pos τ hτ).le, by nlinarith [hs_pos τ hτ]⟩
    · rintro ⟨ht, hx0, hxs⟩
      have hst : 0 < s t := hs_pos t ht
      refine ⟨(x / s t, t), ⟨⟨div_nonneg hx0 hst.le, (div_le_one hst).mpr hxs⟩, ht⟩, ?_, rfl⟩
      exact div_mul_cancel₀ x hst.ne'
  rw [← heq]
  exact hK.image_of_continuousOn hφ

/-- Intrinsic moving-domain Leibniz differentiation rule on
$\{(x, t) : t \in [t_1, t_2],\, a \le x \le s(t)\}$ without requiring extensions beyond $s(t)$. -/
theorem hasDerivAt_integral_upper_moving {F Ft : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    {t₁ t₂ a t₀ s' : ℝ} (ht₁ : t₁ < t₀) (ht₂ : t₀ < t₂)
    (hs_cont : ContinuousOn s (Icc t₁ t₂))
    (ha_lt : ∀ t ∈ Icc t₁ t₂, a < s t)
    (hF : ContinuousOn (Function.uncurry F) {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc a (s q.2)})
    (hFt : ContinuousOn (Function.uncurry Ft) {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc a (s q.2)})
    (hderiv : ∀ x t, t ∈ Ioo t₁ t₂ → x ∈ Ioo a (s t) → HasDerivAt (fun τ ↦ F x τ) (Ft x t) t)
    (hs : HasDerivAt s s' t₀) :
    HasDerivAt (fun t ↦ ∫ x in a..(s t), F x t)
      (F (s t₀) t₀ * s' + ∫ x in a..(s t₀), Ft x t₀) t₀ := by
  have ht₀ : t₀ ∈ Icc t₁ t₂ := ⟨ht₁.le, ht₂.le⟩
  have hst₀_pos : 0 < s t₀ - a := sub_pos.mpr (ha_lt t₀ ht₀)
  let sShift : ℝ → ℝ := fun t ↦ s t - a
  have hD_comp : IsCompact {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc a (s q.2)} := by
    have hK := movingDomain_isCompact (s := sShift)
      (hs_cont.sub continuousOn_const) (fun t ht ↦ sub_pos.mpr (ha_lt t ht))
    have hsh : Continuous (fun q : ℝ × ℝ ↦ (q.1 + a, q.2)) :=
      (continuous_fst.add continuous_const).prodMk continuous_snd
    have heq : (fun q : ℝ × ℝ ↦ (q.1 + a, q.2)) ''
        {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc 0 (sShift q.2)} =
        {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc a (s q.2)} := by
      ext ⟨x, t⟩
      simp only [mem_image, mem_Icc, Prod.mk.injEq, sShift]
      constructor
      · rintro ⟨⟨y, τ⟩, ⟨hτ, hy0, hys⟩, rfl, rfl⟩
        exact ⟨hτ, by linarith, by linarith⟩
      · rintro ⟨ht, hxa, hxs⟩
        exact ⟨(x - a, t), ⟨ht, by linarith, by linarith⟩, by ring, rfl⟩
    rw [← heq]
    exact hK.image hsh
  have hD_ne : {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc a (s q.2)}.Nonempty :=
    ⟨(a, t₀), ht₀, le_rfl, (ha_lt t₀ ht₀).le⟩
  obtain ⟨qFt, _, hqFt_max⟩ :=
    hD_comp.exists_isMaxOn hD_ne (continuous_norm.comp_continuousOn hFt)
  set MFt : ℝ := ‖Function.uncurry Ft qFt‖
  have hFt_le : ∀ x t, t ∈ Icc t₁ t₂ → x ∈ Icc a (s t) → |Ft x t| ≤ MFt := fun x t ht hx ↦ by
    dsimp only [MFt]
    rw [← Real.norm_eq_abs]
    exact isMaxOn_iff.mp hqFt_max (x, t) ⟨ht, hx⟩
  have huc_Ft := Metric.uniformContinuousOn_iff.mp (hD_comp.uniformContinuousOn_of_continuous hFt)
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hlen_pos : 0 < s t₀ - a + 1 := by linarith
  set ε₁ : ℝ := ε / (4 * (s t₀ - a + 1))
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨δ₁, hδ₁, hFt_unif⟩ := huc_Ft ε₁ hε₁
  set ε₂ : ℝ := ε / (12 * (|s'| + 1))
  have hε₂ : 0 < ε₂ := by positivity
  obtain ⟨δ₂, hδ₂, hF_cont⟩ := Metric.continuousWithinAt_iff.mp
    (hF (s t₀, t₀) ⟨ht₀, (ha_lt t₀ ht₀).le, le_rfl⟩) ε₂ hε₂
  obtain ⟨δ_s, hδ_s, hs_cont_d⟩ := Metric.continuousWithinAt_iff.mp (hs_cont t₀ ht₀) δ₂ hδ₂
  have hs_so := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hs)
  obtain ⟨δ_lip, hδ_lip, hball_lip⟩ := Metric.eventually_nhds_iff.mp (hs_so one_pos)
  set M1 : ℝ := (MFt + 1) * (|s'| + 1)
  have hM1 : 0 < M1 := by positivity
  have hF_den : 0 < 4 * (|F (s t₀) t₀| + 1) := by positivity
  filter_upwards [Ioo_mem_nhds ht₁ ht₂, Metric.ball_mem_nhds t₀ hδ₁,
    Metric.ball_mem_nhds t₀ hδ₂, Metric.ball_mem_nhds t₀ hδ_s,
    Metric.ball_mem_nhds t₀ hδ_lip,
    hs_so (div_pos hε hF_den),
    Metric.ball_mem_nhds t₀ (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 4) hM1))]
    with t ht_Ioo htd₁ htd₂ htd_s htd_lip hso2 htd_quad
  have ht_Icc : t ∈ Icc t₁ t₂ := Ioo_subset_Icc_self ht_Ioo
  have hJ_sub : uIcc t₀ t ⊆ Icc t₁ t₂ := uIcc_subset_Icc ht₀ ht_Icc
  have hJ_Ioo : uIcc t₀ t ⊆ Ioo t₁ t₂ := fun τ hτ ↦ by
    rcases mem_uIcc.mp hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact ⟨by linarith [ht₁, ht_Ioo.1], by linarith [ht₂, ht_Ioo.2]⟩
  obtain ⟨τ_min, hτ_min_mem, hτ_min⟩ :=
    isCompact_uIcc.exists_isMinOn nonempty_uIcc (hs_cont.mono hJ_sub)
  set μ : ℝ := s τ_min
  have hμ_le : ∀ τ ∈ uIcc t₀ t, μ ≤ s τ := fun τ hτ ↦ isMinOn_iff.mp hτ_min τ hτ
  have hμ_le_t₀ : μ ≤ s t₀ := hμ_le t₀ left_mem_uIcc
  have hμ_le_t : μ ≤ s t := hμ_le t right_mem_uIcc
  have ha_lt_μ : a < μ := ha_lt τ_min (hJ_sub hτ_min_mem)
  have hlip_tau : ∀ τ ∈ uIcc t₀ t, |s τ - s t₀| ≤ (|s'| + 1) * |t - t₀| := fun τ hτ ↦ by
    have hτ_dist : dist τ t₀ < δ_lip :=
      (abs_sub_left_of_mem_uIcc hτ).trans_lt (Real.dist_eq t t₀ ▸ htd_lip)
    have hso := hball_lip hτ_dist
    simp only [Real.norm_eq_abs, smul_eq_mul, one_mul] at hso
    have htri := abs_add_le (s τ - s t₀ - (τ - t₀) * s') ((τ - t₀) * s')
    rw [sub_add_cancel, abs_mul] at htri
    have hτt : |τ - t₀| ≤ |t - t₀| := abs_sub_left_of_mem_uIcc hτ
    nlinarith [abs_nonneg s']
  have hlip_t : |s t - s t₀| ≤ (|s'| + 1) * |t - t₀| := hlip_tau t right_mem_uIcc
  have hlip_min : |s t₀ - μ| ≤ (|s'| + 1) * |t - t₀| := by
    rw [abs_sub_comm]; exact hlip_tau τ_min hτ_min_mem
  have hsd₂ : dist (s t) (s t₀) < δ₂ := hs_cont_d ht_Icc htd_s
  have hμd₂ : dist μ (s t₀) < δ₂ := hs_cont_d (hJ_sub hτ_min_mem) <| by
    rw [Real.dist_eq]
    exact (abs_sub_left_of_mem_uIcc hτ_min_mem).trans_lt (Real.dist_eq t t₀ ▸ htd_s)
  have hi_F_t : ∀ u v, u ∈ Icc a (s t) → v ∈ Icc a (s t) →
      IntervalIntegrable (fun x ↦ F x t) volume u v := fun u v hu hv ↦
    ((hF.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ ⟨ht_Icc, hx⟩).mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  have hi_F_t₀ : ∀ u v, u ∈ Icc a (s t₀) → v ∈ Icc a (s t₀) →
      IntervalIntegrable (fun x ↦ F x t₀) volume u v := fun u v hu hv ↦
    ((hF.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ ⟨ht₀, hx⟩).mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  have hi_Ft_t₀ : ∀ u v, u ∈ Icc a (s t₀) → v ∈ Icc a (s t₀) →
      IntervalIntegrable (fun x ↦ Ft x t₀) volume u v := fun u v hu hv ↦
    ((hFt.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ ⟨ht₀, hx⟩).mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  have hμ_t : μ ∈ Icc a (s t) := ⟨ha_lt_μ.le, hμ_le_t⟩
  have hμ_t₀ : μ ∈ Icc a (s t₀) := ⟨ha_lt_μ.le, hμ_le_t₀⟩
  have ha_t : a ∈ Icc a (s t) := ⟨le_rfl, (ha_lt t ht_Icc).le⟩
  have ha_t₀ : a ∈ Icc a (s t₀) := ⟨le_rfl, (ha_lt t₀ ht₀).le⟩
  have hst_mem : s t ∈ Icc a (s t) := ⟨(ha_lt t ht_Icc).le, le_rfl⟩
  have hst₀_mem : s t₀ ∈ Icc a (s t₀) := ⟨(ha_lt t₀ ht₀).le, le_rfl⟩
  have hsplit : (∫ x in a..(s t), F x t) - (∫ x in a..(s t₀), F x t₀) -
      (t - t₀) * (F (s t₀) t₀ * s' + ∫ x in a..(s t₀), Ft x t₀) =
      (∫ x in a..μ, (F x t - F x t₀ - (t - t₀) * Ft x t₀)) +
        (∫ x in μ..(s t), (F x t - F (s t₀) t₀)) -
        (∫ x in μ..(s t₀), (F x t₀ - F (s t₀) t₀)) -
        (t - t₀) * (∫ x in μ..(s t₀), Ft x t₀) +
        (s t - s t₀ - (t - t₀) * s') * F (s t₀) t₀ := by
    have hadj1 := (intervalIntegral.integral_add_adjacent_intervals (hi_F_t a μ ha_t hμ_t)
      (hi_F_t μ (s t) hμ_t hst_mem)).symm
    have hadj2 := (intervalIntegral.integral_add_adjacent_intervals (hi_F_t₀ a μ ha_t₀ hμ_t₀)
      (hi_F_t₀ μ (s t₀) hμ_t₀ hst₀_mem)).symm
    have hadj3 := (intervalIntegral.integral_add_adjacent_intervals (hi_Ft_t₀ a μ ha_t₀ hμ_t₀)
      (hi_Ft_t₀ μ (s t₀) hμ_t₀ hst₀_mem)).symm
    have hsub1 := intervalIntegral.integral_sub
      ((hi_F_t a μ ha_t hμ_t).sub (hi_F_t₀ a μ ha_t₀ hμ_t₀))
      ((hi_Ft_t₀ a μ ha_t₀ hμ_t₀).const_mul (t - t₀))
    have hsub2 := intervalIntegral.integral_sub (hi_F_t a μ ha_t hμ_t) (hi_F_t₀ a μ ha_t₀ hμ_t₀)
    have hsub3 := intervalIntegral.integral_sub (hi_F_t μ (s t) hμ_t hst_mem)
      (intervalIntegrable_const (c := F (s t₀) t₀))
    have hsub4 := intervalIntegral.integral_sub (hi_F_t₀ μ (s t₀) hμ_t₀ hst₀_mem)
      (intervalIntegrable_const (c := F (s t₀) t₀))
    rw [hadj1, hadj2, hadj3, hsub1, hsub2, intervalIntegral.integral_const_mul, hsub3, hsub4,
      intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
    ring
  have hE1 : |∫ x in a..μ, (F x t - F x t₀ - (t - t₀) * Ft x t₀)| ≤ (ε / 4) * |t - t₀| := by
    have hae : ∀ᵐ x ∂volume, x ∈ uIoc a μ →
        ‖F x t - F x t₀ - (t - t₀) * Ft x t₀‖ ≤ ε₁ * |t - t₀| := by
      filter_upwards [ae_iff.2 (show volume {x : ℝ | ¬ x ≠ μ} = 0 by simp)] with x hne hx
      rw [uIoc_of_le ha_lt_μ.le] at hx
      have hx_lt : x < μ := lt_of_le_of_ne hx.2 hne
      let g : ℝ → ℝ := fun τ ↦ F x τ - (τ - t₀) * Ft x t₀
      have hg_deriv : ∀ τ ∈ uIcc t₀ t, HasDerivWithinAt g (Ft x τ - Ft x t₀) (uIcc t₀ t) τ := by
        intro τ hτ
        have hdF := hderiv x τ (hJ_Ioo hτ) ⟨hx.1, hx_lt.trans_le (hμ_le τ hτ)⟩
        have hlin : HasDerivWithinAt (fun r ↦ (r - t₀) * Ft x t₀) (Ft x t₀) (uIcc t₀ t) τ := by
          simpa using ((hasDerivWithinAt_id τ (uIcc t₀ t)).sub_const t₀).mul_const (Ft x t₀)
        exact hdF.hasDerivWithinAt.sub hlin
      have hg_bd : ∀ τ ∈ uIcc t₀ t, ‖Ft x τ - Ft x t₀‖ ≤ ε₁ := fun τ hτ ↦ by
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        have hd_p : dist (x, τ) (x, t₀) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
          exact (abs_sub_left_of_mem_uIcc hτ).trans_lt (Real.dist_eq t t₀ ▸ htd₁)
        exact (hFt_unif (x, τ) ⟨hJ_sub hτ, hx.1.le, hx_lt.le.trans (hμ_le τ hτ)⟩
          (x, t₀) ⟨ht₀, hx.1.le, hx_lt.le.trans hμ_le_t₀⟩ hd_p).le
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg_bd
        (convex_uIcc t₀ t) left_mem_uIcc right_mem_uIcc
      have hgeq : g t - g t₀ = F x t - F x t₀ - (t - t₀) * Ft x t₀ := by dsimp [g]; ring
      rwa [hgeq, Real.norm_eq_abs (t - t₀)] at hmvt
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const_ae hae
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ha_lt_μ.le)] at hle
    have hμa : μ - a ≤ s t₀ - a + 1 := by linarith
    calc |∫ x in a..μ, (F x t - F x t₀ - (t - t₀) * Ft x t₀)|
        ≤ (ε₁ * |t - t₀|) * (μ - a) := hle
      _ ≤ (ε₁ * |t - t₀|) * (s t₀ - a + 1) :=
          mul_le_mul_of_nonneg_left hμa (mul_nonneg hε₁.le (abs_nonneg _))
      _ = (ε / 4) * |t - t₀| := by
          dsimp [ε₁]; field_simp [hlen_pos.ne']
  have hE2 : |∫ x in μ..(s t), (F x t - F (s t₀) t₀)| ≤ (ε / 6) * |t - t₀| := by
    have hpt : ∀ x ∈ uIoc μ (s t), ‖F x t - F (s t₀) t₀‖ ≤ ε₂ := fun x hx ↦ by
      have hx_Icc : x ∈ Icc μ (s t) := uIcc_of_le hμ_le_t ▸ uIoc_subset_uIcc hx
      have hxd : dist x (s t₀) < δ₂ := by
        rw [Real.dist_eq]
        rw [Real.dist_eq] at hsd₂ hμd₂
        rw [abs_lt]; constructor
        · linarith [hx_Icc.1, (abs_lt.mp hμd₂).1]
        · linarith [hx_Icc.2, (abs_lt.mp hsd₂).2]
      have hpd : dist (x, t) (s t₀, t₀) < δ₂ := by rw [Prod.dist_eq]; exact max_lt hxd htd₂
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact (hF_cont (x := (x, t)) ⟨ht_Icc, ha_lt_μ.le.trans hx_Icc.1, hx_Icc.2⟩ hpd).le
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs] at hle
    have hstμ : |s t - μ| ≤ 2 * (|s'| + 1) * |t - t₀| := by
      have htri := abs_add_le (s t - s t₀) (s t₀ - μ)
      rw [sub_add_sub_cancel] at htri
      linarith
    have hne : |s'| + 1 ≠ 0 := by positivity
    calc |∫ x in μ..(s t), (F x t - F (s t₀) t₀)|
        ≤ ε₂ * |s t - μ| := hle
      _ ≤ ε₂ * (2 * (|s'| + 1) * |t - t₀|) := mul_le_mul_of_nonneg_left hstμ hε₂.le
      _ = (ε / 6) * |t - t₀| := by dsimp [ε₂]; field_simp [hne]; ring
  have hE3 : |∫ x in μ..(s t₀), (F x t₀ - F (s t₀) t₀)| ≤ (ε / 12) * |t - t₀| := by
    have hpt : ∀ x ∈ uIoc μ (s t₀), ‖F x t₀ - F (s t₀) t₀‖ ≤ ε₂ := fun x hx ↦ by
      have hx_Icc : x ∈ Icc μ (s t₀) := uIcc_of_le hμ_le_t₀ ▸ uIoc_subset_uIcc hx
      have hxd : dist x (s t₀) < δ₂ := by
        rw [Real.dist_eq]; rw [Real.dist_eq] at hμd₂
        rw [abs_lt]; constructor <;> linarith [hx_Icc.1, hx_Icc.2, (abs_lt.mp hμd₂).1]
      have hpd : dist (x, t₀) (s t₀, t₀) < δ₂ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hxd
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact (hF_cont (x := (x, t₀)) ⟨ht₀, ha_lt_μ.le.trans hx_Icc.1, hx_Icc.2⟩ hpd).le
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs] at hle
    have hne : |s'| + 1 ≠ 0 := by positivity
    calc |∫ x in μ..(s t₀), (F x t₀ - F (s t₀) t₀)|
        ≤ ε₂ * |s t₀ - μ| := hle
      _ ≤ ε₂ * ((|s'| + 1) * |t - t₀|) := mul_le_mul_of_nonneg_left hlip_min hε₂.le
      _ = (ε / 12) * |t - t₀| := by dsimp [ε₂]; field_simp [hne]
  have hE4 : |(t - t₀) * (∫ x in μ..(s t₀), Ft x t₀)| ≤ (ε / 4) * |t - t₀| := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun x ↦ Ft x t₀)
      (C := MFt) fun x hx ↦ by
        have hx_Icc : x ∈ Icc μ (s t₀) := uIcc_of_le hμ_le_t₀ ▸ uIoc_subset_uIcc hx
        rw [Real.norm_eq_abs]
        exact hFt_le x t₀ ht₀ ⟨ha_lt_μ.le.trans hx_Icc.1, hx_Icc.2⟩
    rw [Real.norm_eq_abs] at hle
    have htd_q : |t - t₀| < ε / (4 * M1) := Real.dist_eq t t₀ ▸ Metric.mem_ball.mp htd_quad
    have hMFt_nn : 0 ≤ MFt := norm_nonneg _
    rw [abs_mul]
    calc |t - t₀| * |∫ x in μ..(s t₀), Ft x t₀|
        ≤ |t - t₀| * (MFt * |s t₀ - μ|) := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ ≤ |t - t₀| * ((MFt + 1) * ((|s'| + 1) * |t - t₀|)) := by
          gcongr; linarith
      _ = (M1 * |t - t₀|) * |t - t₀| := by dsimp [M1]; ring
      _ ≤ (M1 * (ε / (4 * M1))) * |t - t₀| := by gcongr
      _ = (ε / 4) * |t - t₀| := by field_simp [hM1.ne']
  have hE5 : |(s t - s t₀ - (t - t₀) * s') * F (s t₀) t₀| ≤ (ε / 4) * |t - t₀| := by
    simp only [Real.norm_eq_abs, smul_eq_mul] at hso2
    have hne : |F (s t₀) t₀| + 1 ≠ 0 := by positivity
    rw [abs_mul]
    calc |s t - s t₀ - (t - t₀) * s'| * |F (s t₀) t₀|
        ≤ (ε / (4 * (|F (s t₀) t₀| + 1)) * |t - t₀|) * (|F (s t₀) t₀| + 1) := by
          gcongr; linarith
      _ = (ε / 4) * |t - t₀| := by field_simp [hne]
  simp only [Real.norm_eq_abs, smul_eq_mul]
  rw [hsplit]
  have ht1 := abs_add_le
    ((∫ x in a..μ, (F x t - F x t₀ - (t - t₀) * Ft x t₀)) +
      (∫ x in μ..(s t), (F x t - F (s t₀) t₀)) -
      (∫ x in μ..(s t₀), (F x t₀ - F (s t₀) t₀)) -
      (t - t₀) * (∫ x in μ..(s t₀), Ft x t₀))
    ((s t - s t₀ - (t - t₀) * s') * F (s t₀) t₀)
  have ht2 := abs_sub
    ((∫ x in a..μ, (F x t - F x t₀ - (t - t₀) * Ft x t₀)) +
      (∫ x in μ..(s t), (F x t - F (s t₀) t₀)) -
      (∫ x in μ..(s t₀), (F x t₀ - F (s t₀) t₀)))
    ((t - t₀) * (∫ x in μ..(s t₀), Ft x t₀))
  have ht3 := abs_sub
    ((∫ x in a..μ, (F x t - F x t₀ - (t - t₀) * Ft x t₀)) +
      (∫ x in μ..(s t), (F x t - F (s t₀) t₀)))
    (∫ x in μ..(s t₀), (F x t₀ - F (s t₀) t₀))
  have ht4 := abs_add_le
    (∫ x in a..μ, (F x t - F x t₀ - (t - t₀) * Ft x t₀))
    (∫ x in μ..(s t), (F x t - F (s t₀) t₀))
  linarith

/-- Intrinsic moving-interface chain rule on $\{(x, t) : t \in [t_1, t_2],\, 0 \le x \le s(t)\}$:
if $w(s(t), t) = 0$ on $[t_1, t_2]$ and $w, w_x, w_t, w_{xt}$ are continuous on the moving domain,
then $w_t(s(t_0), t_0) = -s' w_x(s(t_0), t_0)$ for $t_0 \in (t_1, t_2)$. -/
theorem eq_neg_mul_of_moving_interface_eq_zero_moving {w wx wt wxt : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    {t₁ t₂ t₀ s' : ℝ} (ht₁ : t₁ < t₀) (ht₂ : t₀ < t₂)
    (hs_cont : ContinuousOn s (Icc t₁ t₂))
    (hs_pos : ∀ t ∈ Icc t₁ t₂, 0 < s t)
    (hw : ContinuousOn (Function.uncurry w) {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc 0 (s q.2)})
    (hwx : ContinuousOn (Function.uncurry wx) {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc 0 (s q.2)})
    (hwt : ContinuousOn (Function.uncurry wt) {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc 0 (s q.2)})
    (hwxt : ContinuousOn (Function.uncurry wxt) {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc 0 (s q.2)})
    (hdx : ∀ t ∈ Icc t₁ t₂, ∀ x ∈ Ioo 0 (s t), HasDerivAt (fun y ↦ w y t) (wx x t) x)
    (hdt : ∀ t ∈ Ioo t₁ t₂, ∀ x ∈ Ioo 0 (s t), HasDerivAt (fun τ ↦ w x τ) (wt x t) t)
    (hxt : ∀ x t, t ∈ Ioo t₁ t₂ → x ∈ Ioo 0 (s t) → HasDerivAt (fun τ ↦ wx x τ) (wxt x t) t)
    (htx : ∀ x ∈ Ioo 0 (s t₀), HasDerivAt (fun y ↦ wt y t₀) (wxt x t₀) x)
    (hs : HasDerivAt s s' t₀)
    (hzero : ∀ t ∈ Icc t₁ t₂, w (s t) t = 0) :
    wt (s t₀) t₀ = -s' * wx (s t₀) t₀ := by
  have ht₀ : t₀ ∈ Icc t₁ t₂ := ⟨ht₁.le, ht₂.le⟩
  have hst₀_pos : 0 < s t₀ := hs_pos t₀ ht₀
  have hftc_t : ∀ t ∈ Icc t₁ t₂, (∫ x in (0 : ℝ)..(s t), wx x t) = -w 0 t := fun t ht ↦ by
    have hwx_slice : ContinuousOn (fun x ↦ wx x t) (Icc 0 (s t)) :=
      hwx.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hx ↦ ⟨ht, hx⟩)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hs_pos t ht).le
      (hw.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hx ↦ ⟨ht, hx⟩))
      (hdx t ht)
      (hwx_slice.mono (uIcc_of_le (hs_pos t ht).le).subset).intervalIntegrable
    dsimp only [Function.comp_apply, Function.uncurry, id_eq] at h
    rw [hzero t ht, zero_sub] at h
    exact h
  have hleib := hasDerivAt_integral_upper_moving ht₁ ht₂ hs_cont hs_pos hwx hwxt hxt hs
  have hwxt_slice : ContinuousOn (fun x ↦ wxt x t₀) (Icc 0 (s t₀)) :=
    hwxt.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hx ↦ ⟨ht₀, hx⟩)
  have hftc_wt : (∫ x in (0 : ℝ)..(s t₀), wxt x t₀) = wt (s t₀) t₀ - wt 0 t₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst₀_pos.le
      (hwt.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hx ↦ ⟨ht₀, hx⟩))
      htx
      (hwxt_slice.mono (uIcc_of_le hst₀_pos.le).subset).intervalIntegrable
  have hd0 : HasDerivAt (fun t ↦ -w 0 t) (-wt 0 t₀) t₀ := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ₂, hδ₂, hwt_cont_0⟩ := Metric.continuousWithinAt_iff.mp
      (hwt (0, t₀) ⟨ht₀, le_rfl, hst₀_pos.le⟩) (ε / 4) (by positivity)
    filter_upwards [Ioo_mem_nhds ht₁ ht₂, Metric.ball_mem_nhds t₀ hδ₂] with t ht_Ioo htd₂
    have ht_Icc : t ∈ Icc t₁ t₂ := Ioo_subset_Icc_self ht_Ioo
    have hJ_Ioo : uIcc t₀ t ⊆ Ioo t₁ t₂ := fun τ hτ ↦ by
      rcases mem_uIcc.mp hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by linarith [ht₁, ht_Ioo.1], by linarith [ht₂, ht_Ioo.2]⟩
    have hJ_sub : uIcc t₀ t ⊆ Icc t₁ t₂ := uIcc_subset_Icc ht₀ ht_Icc
    rcases eq_or_ne t t₀ with rfl | hne_t
    · simp
    · have htt₀_pos : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr hne_t)
      obtain ⟨δ_x, hδ_x, hw_x_close⟩ := Metric.continuousWithinAt_iff.mp
        (hw (0, t) ⟨ht_Icc, le_rfl, (hs_pos t ht_Icc).le⟩) (ε * |t - t₀| / 4) (by positivity)
      obtain ⟨δ_x₀, hδ_x₀, hw_x₀_close⟩ := Metric.continuousWithinAt_iff.mp
        (hw (0, t₀) ⟨ht₀, le_rfl, hst₀_pos.le⟩) (ε * |t - t₀| / 4) (by positivity)
      obtain ⟨τ_m, hτ_m_mem, hτ_m⟩ :=
        isCompact_uIcc.exists_isMinOn nonempty_uIcc (hs_cont.mono hJ_sub)
      have hs_min_pos : 0 < s τ_m := hs_pos τ_m (hJ_sub hτ_m_mem)
      let x : ℝ := min (s τ_m / 2) (min (δ_x / 2) (min (δ_x₀ / 2) (δ₂ / 2)))
      have hx_pos : 0 < x := by positivity
      have hx_lt_s : ∀ τ ∈ uIcc t₀ t, x < s τ := fun τ hτ ↦ by
        have h1 : x ≤ s τ_m / 2 := min_le_left _ _
        have h2 : s τ_m ≤ s τ := isMinOn_iff.mp hτ_m τ hτ
        linarith
      have hwx_t : |w x t - w 0 t| < ε * |t - t₀| / 4 := by
        have hp : dist (x, t) (0, t) < δ_x := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero,
            abs_of_pos hx_pos]
          exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_x))
        simpa [Real.dist_eq] using
          hw_x_close (x := (x, t)) ⟨ht_Icc, hx_pos.le, (hx_lt_s t right_mem_uIcc).le⟩ hp
      have hwx_t₀ : |w x t₀ - w 0 t₀| < ε * |t - t₀| / 4 := by
        have hp : dist (x, t₀) (0, t₀) < δ_x₀ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero,
            abs_of_pos hx_pos]
          exact (min_le_right _ _).trans_lt
            ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_x₀)))
        simpa [Real.dist_eq] using
          hw_x₀_close (x := (x, t₀)) ⟨ht₀, hx_pos.le, (hx_lt_s t₀ left_mem_uIcc).le⟩ hp
      let g : ℝ → ℝ := fun τ ↦ w x τ - (τ - t₀) * wt 0 t₀
      have hg_deriv : ∀ τ ∈ uIcc t₀ t, HasDerivWithinAt g (wt x τ - wt 0 t₀) (uIcc t₀ t) τ :=
        fun τ hτ ↦ by
          have hd := hdt τ (hJ_Ioo hτ) x ⟨hx_pos, hx_lt_s τ hτ⟩
          have hl : HasDerivWithinAt (fun r ↦ (r - t₀) * wt 0 t₀) (wt 0 t₀) (uIcc t₀ t) τ := by
            simpa using ((hasDerivWithinAt_id τ (uIcc t₀ t)).sub_const t₀).mul_const (wt 0 t₀)
          exact hd.hasDerivWithinAt.sub hl
      have hg_bd : ∀ τ ∈ uIcc t₀ t, ‖wt x τ - wt 0 t₀‖ ≤ ε / 4 := fun τ hτ ↦ by
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        have hxd : dist x 0 < δ₂ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
          exact (min_le_right _ _).trans_lt
            ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₂)))
        have hτd : dist τ t₀ < δ₂ :=
          (abs_sub_left_of_mem_uIcc hτ).trans_lt (Real.dist_eq t t₀ ▸ htd₂)
        have hpd : dist (x, τ) (0, t₀) < δ₂ := by rw [Prod.dist_eq]; exact max_lt hxd hτd
        exact (hwt_cont_0 (x := (x, τ)) ⟨hJ_sub hτ, hx_pos.le, (hx_lt_s τ hτ).le⟩ hpd).le
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg_bd
        (convex_uIcc t₀ t) left_mem_uIcc right_mem_uIcc
      have hgeq : g t - g t₀ = w x t - w x t₀ - (t - t₀) * wt 0 t₀ := by dsimp [g]; ring
      rw [hgeq, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      have hmvt' : |w x t - w x t₀ - (t - t₀) * wt 0 t₀| ≤ ε * |t - t₀| / 4 := by
        linarith [show ε / 4 * |t - t₀| = ε * |t - t₀| / 4 by ring]
      have hsplit0 : -w 0 t - -w 0 t₀ - (t - t₀) * -wt 0 t₀ =
          -(w x t - w x t₀ - (t - t₀) * wt 0 t₀) + (w x t - w 0 t) - (w x t₀ - w 0 t₀) := by
        ring
      simp only [Real.norm_eq_abs, smul_eq_mul]
      rw [hsplit0]
      have ht1 := abs_sub
        (-(w x t - w x t₀ - (t - t₀) * wt 0 t₀) + (w x t - w 0 t)) (w x t₀ - w 0 t₀)
      have ht2 := abs_add_le (-(w x t - w x t₀ - (t - t₀) * wt 0 t₀)) (w x t - w 0 t)
      rw [abs_neg] at ht2
      have hq_pos : 0 < ε * |t - t₀| / 4 := by positivity
      linarith [show ε * |t - t₀| = 4 * (ε * |t - t₀| / 4) by ring]
  have hev : (fun t ↦ ∫ x in (0 : ℝ)..(s t), wx x t) =ᶠ[𝓝 t₀] fun t ↦ -w 0 t := by
    filter_upwards [Ioo_mem_nhds ht₁ ht₂] with t ht
    exact hftc_t t (Ioo_subset_Icc_self ht)
  have huniq := hleib.unique (hd0.congr_of_eventuallyEq hev)
  rw [hftc_wt] at huniq
  linarith

/-! ### 2. Endpoint and Interior Extremum Lemmas & Moving-Domain Weak Minimum Principle -/

private lemma derivWithin_nonneg_of_min_left {f : ℝ → ℝ} {a b f'₀ : ℝ} (hab : a < b)
    (hmin : ∀ x ∈ Icc a b, f a ≤ f x)
    (hdf : HasDerivWithinAt f f'₀ (Icc a b) a) : 0 ≤ f'₀ := by
  by_contra hlt
  push Not at hlt
  have hsl : Tendsto (slope f a) (𝓝[Icc a b \ {a}] a) (𝓝 f'₀) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hdf
  have hle : 𝓝[>] a ≤ 𝓝[Icc a b \ {a}] a :=
    nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hab)
      fun x hx ↦ ⟨Ioo_subset_Icc_self hx, ne_of_gt hx.1⟩)
  have hsl_gt : Tendsto (slope f a) (𝓝[>] a) (𝓝 f'₀) := hsl.mono_left hle
  obtain ⟨u, hu_gt, hu_prop⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.mp (hsl_gt.eventually (Iio_mem_nhds hlt))
  have hu_gt' : a < u := hu_gt
  let y : ℝ := (a + min b u) / 2
  have hy_gt : a < y := by dsimp [y]; linarith [lt_min hab hu_gt']
  have hy_lt_u : y < u := by dsimp [y]; linarith [min_le_right b u, lt_min hab hu_gt']
  have hy_le_b : y ≤ b := by dsimp [y]; linarith [min_le_left b u, lt_min hab hu_gt']
  have hsl_neg : slope f a y < 0 := hu_prop ⟨hy_gt, hy_lt_u⟩
  rw [slope_def_field, div_neg_iff] at hsl_neg
  have hfy : f y < f a := by
    rcases hsl_neg with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith
  linarith [hmin y ⟨hy_gt.le, hy_le_b⟩]

/-- Right-endpoint derivative bound at a minimum on $[a, b]$: if $g(b) \le g(t)$ for all
$t \in [a, b]$ with $a < b$, then $g'(b) \le 0$. -/
theorem derivWithin_nonpos_of_min_right {g : ℝ → ℝ} {a b g'₀ : ℝ} (hab : a < b)
    (hmin : ∀ t ∈ Icc a b, g b ≤ g t)
    (hdg : HasDerivWithinAt g g'₀ (Icc a b) b) : g'₀ ≤ 0 := by
  by_contra hgt
  push Not at hgt
  have hsl : Tendsto (slope g b) (𝓝[Icc a b \ {b}] b) (𝓝 g'₀) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hdg
  have hle : 𝓝[<] b ≤ 𝓝[Icc a b \ {b}] b :=
    nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hab)
      fun t ht ↦ ⟨Ioo_subset_Icc_self ht, ne_of_lt ht.2⟩)
  have hsl_lt : Tendsto (slope g b) (𝓝[<] b) (𝓝 g'₀) := hsl.mono_left hle
  obtain ⟨l, hl_lt, hl_prop⟩ :=
    mem_nhdsLT_iff_exists_Ioo_subset.mp (hsl_lt.eventually (Ioi_mem_nhds hgt))
  have hl_lt' : l < b := hl_lt
  let s : ℝ := (max a l + b) / 2
  have hs_lt : s < b := by dsimp [s]; linarith [max_lt hab hl_lt']
  have hs_gt_l : l < s := by dsimp [s]; linarith [le_max_right a l, max_lt hab hl_lt']
  have hs_ge_a : a ≤ s := by dsimp [s]; linarith [le_max_left a l, max_lt hab hl_lt']
  have hsl_pos : 0 < slope g b s := hl_prop ⟨hs_gt_l, hs_lt⟩
  rw [slope_def_field, div_pos_iff] at hsl_pos
  have hgs : g s < g b := by
    rcases hsl_pos with ⟨_, hden⟩ | ⟨hnum, _⟩
    · linarith
    · linarith
  linarith [hmin s ⟨hs_ge_a, hs_lt.le⟩]

private lemma second_deriv_nonneg_of_isLocalMin {f f' : ℝ → ℝ} {x₀ f''₀ : ℝ}
    (hmin : IsLocalMin f x₀)
    (hdf : ∀ᶠ x in 𝓝 x₀, HasDerivAt f (f' x) x)
    (hdf' : HasDerivAt f' f''₀ x₀) : 0 ≤ f''₀ := by
  by_contra hlt
  push Not at hlt
  have hf'0 : f' x₀ = 0 := hmin.hasDerivAt_eq_zero hdf.self_of_nhds
  have hsl : Tendsto (slope f' x₀) (𝓝[>] x₀) (𝓝 f''₀) :=
    (hasDerivAt_iff_tendsto_slope.mp hdf').mono_left (nhdsWithin_mono x₀ fun _ hx ↦ ne_of_gt hx)
  have hev : ∀ᶠ z in 𝓝[>] x₀, slope f' x₀ z < 0 ∧ f x₀ ≤ f z ∧ HasDerivAt f (f' z) z :=
    (hsl.eventually (Iio_mem_nhds hlt)).and ((hmin.and hdf).filter_mono nhdsWithin_le_nhds)
  obtain ⟨u, hu_gt, hu_prop⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  have hu_gt' : x₀ < u := hu_gt
  let y : ℝ := (x₀ + u) / 2
  have hx₀y : x₀ < y := by dsimp [y]; linarith
  have hyu : y < u := by dsimp [y]; linarith
  have hsub : Icc x₀ y ⊆ insert x₀ (Ioo x₀ u) := fun z hz ↦ by
    rcases eq_or_lt_of_le hz.1 with rfl | hgt
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨hgt, hz.2.trans_lt hyu⟩
  have hcd : ContinuousOn f (Icc x₀ y) := fun z hz ↦ by
    rcases hsub hz with rfl | hz'
    · exact (hdf.self_of_nhds).continuousAt.continuousWithinAt
    · exact (hu_prop hz').2.2.continuousAt.continuousWithinAt
  have hdd : ∀ z ∈ Ioo x₀ y, HasDerivAt f (f' z) z := fun z hz ↦
    (hu_prop ⟨hz.1, hz.2.trans hyu⟩).2.2
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hx₀y hcd hdd
  have hfc_nonneg : 0 ≤ f' c := by
    rw [hc_eq]
    exact div_nonneg (sub_nonneg.mpr (hu_prop ⟨hx₀y, hyu⟩).2.1) (sub_pos.mpr hx₀y).le
  have hfc_neg : f' c < 0 := by
    have hsl_c := (hu_prop ⟨hc_mem.1, hc_mem.2.trans hyu⟩).1
    rw [slope_def_field, hf'0, sub_zero, div_neg_iff] at hsl_c
    rcases hsl_c with ⟨_, hden⟩ | ⟨hnum, _⟩
    · linarith [hc_mem.1]
    · exact hnum
  linarith

/-- Moving-domain weak parabolic minimum principle: for any classical solution of
$T_t = \alpha T_{xx}$ on $\{(x, t) : t \in [0, \tau],\, 0 \le x \le s(t)\}$ with
$-k T_x(0, t) = q_{\mathrm{c}}(t) \ge 0$, $T(s(t), t) = T_{\mathrm{m}}$, and
$T(x, 0) \ge T_{\mathrm{m}}$, we have $T(x, t) \ge T_{\mathrm{m}}$ throughout the moving domain
and $T_x(s(t), t) \le 0$ on $[0, \tau]$. -/
theorem weak_min_principle_moving_domain {α k T_m τ : ℝ} (hα : 0 < α) (hk : 0 < k) (hτ : 0 ≤ τ)
    {T Tx Txx Tt : ℝ → ℝ → ℝ} {s qc : ℝ → ℝ}
    (hs_pos : ∀ t ∈ Icc 0 τ, 0 < s t)
    (hs_cont : ContinuousOn s (Icc 0 τ))
    (hT_cont : ContinuousOn (Function.uncurry T) {q : ℝ × ℝ | q.2 ∈ Icc 0 τ ∧ q.1 ∈ Icc 0 (s q.2)})
    (hTx_cont : ContinuousOn (Function.uncurry Tx)
      {q : ℝ × ℝ | q.2 ∈ Icc 0 τ ∧ q.1 ∈ Icc 0 (s q.2)})
    (hT_dx_Icc : ∀ t ∈ Icc 0 τ, ∀ x ∈ Icc 0 (s t),
      HasDerivWithinAt (fun y ↦ T y t) (Tx x t) (Icc 0 (s t)) x)
    (hTx_dx : ∀ t ∈ Ioc 0 τ, ∀ x ∈ Ioo 0 (s t), HasDerivAt (fun y ↦ Tx y t) (Txx x t) x)
    (hT_dt : ∀ t ∈ Ioc 0 τ, ∀ x ∈ Ioo 0 (s t), HasDerivAt (fun r ↦ T x r) (Tt x t) t)
    (hpde : ∀ t ∈ Ioc 0 τ, ∀ x ∈ Ioo 0 (s t), Tt x t = α * Txx x t)
    (hbc_left : ∀ t ∈ Ioc 0 τ, -k * Tx 0 t = qc t)
    (hqc_nonneg : ∀ t ∈ Ioc 0 τ, 0 ≤ qc t)
    (hbc_right : ∀ t ∈ Icc 0 τ, T (s t) t = T_m)
    (hic_T : ∀ x ∈ Icc 0 (s 0), T_m ≤ T x 0) :
    (∀ t ∈ Icc 0 τ, ∀ x ∈ Icc 0 (s t), T_m ≤ T x t) ∧
      (∀ t ∈ Icc 0 τ, Tx (s t) t ≤ 0) := by
  have hT_ge : ∀ t ∈ Icc 0 τ, ∀ x ∈ Icc 0 (s t), T_m ≤ T x t := by
    intro t₀ ht₀ x₀ hx₀
    rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · have ht0 : t₀ = 0 := le_antisymm ht₀.2 ht₀.1
      subst ht0; exact hic_T x₀ hx₀
    · obtain ⟨t_max, ht_max_mem, ht_max⟩ :=
        isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hτ⟩ hs_cont
      set Smax : ℝ := s t_max
      have hs_le_max : ∀ t ∈ Icc 0 τ, s t ≤ Smax := fun t ht ↦ isMaxOn_iff.mp ht_max t ht
      have hD_comp : IsCompact {q : ℝ × ℝ | q.2 ∈ Icc 0 τ ∧ q.1 ∈ Icc 0 (s q.2)} :=
        movingDomain_isCompact hs_cont hs_pos
      have hD_ne : {q : ℝ × ℝ | q.2 ∈ Icc 0 τ ∧ q.1 ∈ Icc 0 (s q.2)}.Nonempty :=
        ⟨(0, 0), ⟨le_rfl, hτ⟩, le_rfl, (hs_pos 0 ⟨le_rfl, hτ⟩).le⟩
      have hε_bound : ∀ ε > 0, T_m - ε * (t₀ + Smax - x₀) ≤ T x₀ t₀ := fun ε hε ↦ by
        let w : ℝ → ℝ → ℝ := fun x t ↦ T x t - T_m + ε * t + ε * (Smax - x)
        have hw_cont : ContinuousOn (Function.uncurry w)
            {q : ℝ × ℝ | q.2 ∈ Icc 0 τ ∧ q.1 ∈ Icc 0 (s q.2)} :=
          ((hT_cont.sub continuousOn_const).add (continuousOn_const.mul continuousOn_snd)).add
            (continuousOn_const.mul (continuousOn_const.sub continuousOn_fst))
        obtain ⟨⟨x₁, t₁⟩, hq₁, hmin₁⟩ := hD_comp.exists_isMinOn hD_ne hw_cont
        have ht₁_Icc : t₁ ∈ Icc 0 τ := hq₁.1
        have hx₁_Icc : x₁ ∈ Icc 0 (s t₁) := hq₁.2
        rcases ht₁_Icc with ⟨ht₁_ge, ht₁_le⟩
        rcases hx₁_Icc with ⟨hx₁_ge, hx₁_le⟩
        have ht₁_Icc : t₁ ∈ Icc 0 τ := ⟨ht₁_ge, ht₁_le⟩
        have hw_min : ∀ x t, t ∈ Icc 0 τ → x ∈ Icc 0 (s t) → w x₁ t₁ ≤ w x t :=
          fun x t ht hx ↦ isMinOn_iff.mp hmin₁ (x, t) ⟨ht, hx⟩
        have hw₁_nonneg : 0 ≤ w x₁ t₁ := by
          rcases eq_or_lt_of_le ht₁_ge with ht₁_zero | ht₁_pos
          · dsimp [w]; rw [← ht₁_zero]
            have hx₁0 : x₁ ∈ Icc 0 (s 0) := ⟨hx₁_ge, by simpa [← ht₁_zero] using hx₁_le⟩
            have h1 : 0 ≤ T x₁ 0 - T_m := sub_nonneg.mpr (hic_T x₁ hx₁0)
            have h2 : 0 ≤ ε * (Smax - x₁) :=
              mul_nonneg hε.le (sub_nonneg.mpr (hx₁0.2.trans (hs_le_max 0 ⟨le_rfl, hτ⟩)))
            linarith
          · rcases eq_or_lt_of_le hx₁_ge with hx₁_zero | hx₁_pos
            · exfalso
              have hst₁ : 0 < s t₁ := hs_pos t₁ ht₁_Icc
              have hmin_x : ∀ x ∈ Icc 0 (s t₁), w 0 t₁ ≤ w x t₁ := fun x hx ↦ by
                have := hw_min x t₁ ht₁_Icc hx
                rwa [← hx₁_zero] at this
              have hdx_w : HasDerivWithinAt (fun y ↦ w y t₁) (Tx 0 t₁ - ε) (Icc 0 (s t₁)) 0 := by
                have hdT := hT_dx_Icc t₁ ht₁_Icc 0 ⟨le_rfl, hst₁.le⟩
                have hl : HasDerivWithinAt (fun y : ℝ ↦ ε * t₁ + ε * (Smax - y))
                    (-ε) (Icc 0 (s t₁)) 0 := by
                  simpa using (((hasDerivWithinAt_id 0 (Icc 0 (s t₁))).const_sub Smax).const_mul
                    ε).const_add (ε * t₁)
                have hfun : (fun y ↦ w y t₁) =
                    (fun y ↦ T y t₁ - T_m) + (fun y ↦ ε * t₁ + ε * (Smax - y)) :=
                  funext fun y ↦ by dsimp [w]; ring
                rw [hfun]
                exact ((hdT.sub_const T_m).add hl).congr_deriv (by ring)
              have hnonneg := derivWithin_nonneg_of_min_left hst₁ hmin_x hdx_w
              have hbc := hbc_left t₁ ⟨ht₁_pos, ht₁_le⟩
              have hqc := hqc_nonneg t₁ ⟨ht₁_pos, ht₁_le⟩
              have hTx0 : Tx 0 t₁ ≤ 0 := by nlinarith
              linarith
            · rcases eq_or_lt_of_le hx₁_le with hx₁_end | hx₁_lt
              · dsimp [w]
                rw [hx₁_end, hbc_right t₁ ht₁_Icc, sub_self, zero_add]
                exact add_nonneg (mul_nonneg hε.le ht₁_ge)
                  (mul_nonneg hε.le (sub_nonneg.mpr (hs_le_max t₁ ht₁_Icc)))
              · exfalso
                obtain ⟨γ, hγ, hs_near⟩ := Metric.continuousWithinAt_iff.mp
                  (hs_cont t₁ ht₁_Icc) (s t₁ - x₁) (sub_pos.mpr hx₁_lt)
                let a_t : ℝ := max 0 (t₁ - γ / 2)
                have ha_lt_t₁ : a_t < t₁ := max_lt ht₁_pos (by linarith)
                have hmin_t : ∀ t ∈ Icc a_t t₁, w x₁ t₁ ≤ w x₁ t := fun t ht ↦ by
                  have ht_Icc : t ∈ Icc 0 τ :=
                    ⟨(le_max_left 0 (t₁ - γ / 2)).trans ht.1, ht.2.trans ht₁_le⟩
                  have hd_t : dist t t₁ < γ := by
                    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
                    linarith [ht.1, le_max_right 0 (t₁ - γ / 2)]
                  have hs_dist := hs_near ht_Icc hd_t
                  rw [Real.dist_eq] at hs_dist
                  have hx₁_le' : x₁ ≤ s t := by linarith [(abs_lt.mp hs_dist).1]
                  exact hw_min x₁ t ht_Icc ⟨hx₁_pos.le, hx₁_le'⟩
                have hdt_w : HasDerivWithinAt (fun r ↦ w x₁ r) (Tt x₁ t₁ + ε) (Icc a_t t₁) t₁ := by
                  have hdT := hT_dt t₁ ⟨ht₁_pos, ht₁_le⟩ x₁ ⟨hx₁_pos, hx₁_lt⟩
                  have hl : HasDerivAt (fun r : ℝ ↦ ε * r + ε * (Smax - x₁)) ε t₁ := by
                    simpa using ((hasDerivAt_id t₁).const_mul ε).add_const (ε * (Smax - x₁))
                  have hfun : (fun r ↦ w x₁ r) =
                      (fun r ↦ T x₁ r - T_m) + (fun r ↦ ε * r + ε * (Smax - x₁)) :=
                    funext fun r ↦ by dsimp [w]; ring
                  rw [hfun]
                  exact ((hdT.sub_const T_m).add hl).hasDerivWithinAt
                have hTt_le : Tt x₁ t₁ + ε ≤ 0 :=
                  derivWithin_nonpos_of_min_right ha_lt_t₁ hmin_t hdt_w
                have hmin_x_loc : IsLocalMin (fun y ↦ w y t₁) x₁ := by
                  filter_upwards [Ioo_mem_nhds hx₁_pos hx₁_lt] with y hy
                  exact hw_min y t₁ ht₁_Icc (Ioo_subset_Icc_self hy)
                have hdx_ev : ∀ᶠ y in 𝓝 x₁, HasDerivAt (fun z ↦ w z t₁) (Tx y t₁ - ε) y := by
                  filter_upwards [Ioo_mem_nhds hx₁_pos hx₁_lt] with y hy
                  have hdT := (hT_dx_Icc t₁ ht₁_Icc y (Ioo_subset_Icc_self hy)).hasDerivAt
                    (Icc_mem_nhds hy.1 hy.2)
                  have hl : HasDerivAt (fun z : ℝ ↦ ε * t₁ + ε * (Smax - z)) (-ε) y := by
                    simpa using (((hasDerivAt_id y).const_sub Smax).const_mul ε).const_add (ε * t₁)
                  have hfun : (fun z ↦ w z t₁) =
                      (fun z ↦ T z t₁ - T_m) + (fun z ↦ ε * t₁ + ε * (Smax - z)) :=
                    funext fun z ↦ by dsimp [w]; ring
                  rw [hfun]
                  exact ((hdT.sub_const T_m).add hl).congr_deriv (by ring)
                have hdxx_w : HasDerivAt (fun y ↦ Tx y t₁ - ε) (Txx x₁ t₁) x₁ := by
                  simpa using (hTx_dx t₁ ⟨ht₁_pos, ht₁_le⟩ x₁ ⟨hx₁_pos, hx₁_lt⟩).sub_const ε
                have hTxx_nonneg : 0 ≤ Txx x₁ t₁ :=
                  second_deriv_nonneg_of_isLocalMin hmin_x_loc hdx_ev hdxx_w
                have hpde₁ := hpde t₁ ⟨ht₁_pos, ht₁_le⟩ x₁ ⟨hx₁_pos, hx₁_lt⟩
                nlinarith
        have hle₀ := hw₁_nonneg.trans (hw_min x₀ t₀ ht₀ hx₀)
        dsimp [w] at hle₀
        linarith
      by_contra hlt_T
      push Not at hlt_T
      have hpos_C : 0 < t₀ + Smax - x₀ + 1 := by
        linarith [ht₀.1, hx₀.2, hs_le_max t₀ ht₀]
      set ε : ℝ := (T_m - T x₀ t₀) / (2 * (t₀ + Smax - x₀ + 1))
      have hε : 0 < ε := div_pos (sub_pos.mpr hlt_T) (by positivity)
      have hb := hε_bound ε hε
      have hmul : ε * (t₀ + Smax - x₀) < (T_m - T x₀ t₀) / 2 := by
        have h1 : ε * (t₀ + Smax - x₀) ≤ ε * (t₀ + Smax - x₀ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hε.le
        have h2 : ε * (t₀ + Smax - x₀ + 1) = (T_m - T x₀ t₀) / 2 := by
          dsimp [ε]; field_simp [hpos_C.ne']
        linarith
      linarith
  refine ⟨hT_ge, fun t ht ↦ ?_⟩
  have hst : 0 < s t := hs_pos t ht
  exact derivWithin_nonpos_of_min_right hst
    (fun x hx ↦ by rw [hbc_right t ht]; exact hT_ge t ht x hx)
    (hT_dx_Icc t ht (s t) ⟨hst.le, le_rfl⟩)

end Papers.arxiv_2510_06571
