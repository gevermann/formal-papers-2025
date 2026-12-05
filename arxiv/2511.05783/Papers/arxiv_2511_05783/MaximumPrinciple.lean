module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingyang Liu,
   "Stability of parabolic equations in non-cylindrical domains", arXiv:2511.05783,
   https://arxiv.org/abs/2511.05783.
   Original paper copyright (c) 2025 Lingyang Liu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import Papers.arxiv_2511_05783.Definitions

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Parabolic Extremum and Comparison Principles on Non-Cylindrical and Cylindrical Domains

This module proves the weak maximum, minimum, and comparison principles for one-dimensional
linear parabolic equations in non-cylindrical domains `{(x, t) : t ∈ (t₁, T), x ∈ (0, l(t))}`
and cylindrical domains `(0, 1) × (t₁, T)` from Section 2.1 (`Lemma \ref{l2.2}`) and Section 3.1
(`Lemma \ref{l4.0}` and `Lemma \ref{l4.1}`) of Lingyang Liu, *"Stability of parabolic equations
in non-cylindrical domains"* (`arXiv:2511.05783`).

## Main declarations

- `Papers.arxiv_2511_05783.noncylindrical_le_of_parabolicBoundary_le`: weak upper bound on a
  non-cylindrical domain `{(x, t) : t ∈ [t₁, T], x ∈ [0, l(t)]}` from parabolic-boundary bounds.
- `Papers.arxiv_2511_05783.noncylindrical_ge_of_parabolicBoundary_ge`: weak lower bound on a
  non-cylindrical domain from parabolic-boundary bounds.
- `Papers.arxiv_2511_05783.noncylindrical_extremum_principle`: two-sided maximum and minimum
  principle (`Lemma \ref{l2.2}`) for classical solutions to `\eqref{e2.1}`.
- `Papers.arxiv_2511_05783.cylindrical_extremum_principle`: two-sided extremum principle
  (`Lemma \ref{l4.0}`) for solutions to `\eqref{e4.1}` on `Q_T = (0, 1) × (0, T)`.
- `Papers.arxiv_2511_05783.cylindrical_comparison_principle`: comparison principle
  (`Lemma \ref{l4.1}`) for solutions to `\eqref{e4.1}` on `Q_T`.
- `Papers.arxiv_2511_05783.noncylindrical_narrower_comparison`: comparison between a solution on
  a wider moving domain `(0, l(t))` and a solution on a narrower moving domain `(0, L(t))`.

## Source correspondence

- `Manuscript.tex`, Section 2.1:
  - Lemma 2.1 (`\label{l2.2}`, lines 418–428): `noncylindrical_extremum_principle`.
- `Manuscript.tex`, Section 3.1:
  - Lemma 3.1 (`\label{l4.0}`, lines 748–758): `cylindrical_extremum_principle`.
  - Lemma 3.2 (`\label{l4.1}`, lines 760–765): `cylindrical_comparison_principle`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Real Set Topology

namespace Papers.arxiv_2511_05783

/-! ### Interior Local Maximum Calculus Helpers -/

/-- At an interior local maximum `x₀` of a `C²` function `f`, `f''(x₀) ≤ 0`. -/
private theorem second_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiffAt ℝ 2 f x₀) (hmax : IsLocalMax f x₀) :
    deriv (deriv f) x₀ ≤ 0 := by
  by_contra! hpos
  have hf1 : ContDiffAt ℝ 1 (deriv f) x₀ :=
    hf.derivWithin (m := 1) le_rfl
  have hd2 : HasDerivAt (deriv f) (deriv (deriv f) x₀) x₀ :=
    (hf1.differentiableAt one_ne_zero).hasDerivAt
  have hd1 : deriv f x₀ = 0 := hmax.deriv_eq_zero
  obtain ⟨δ₁, hδ₁, hslope⟩ := Metric.tendsto_nhdsWithin_nhds.mp hd2.tendsto_slope_zero
    (deriv (deriv f) x₀ / 2) (half_pos hpos)
  obtain ⟨s, hs_le, hs_open, hx₀_s⟩ := eventually_nhds_iff.mp hmax
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.mem_nhds_iff.mp (hs_open.mem_nhds hx₀_s)
  obtain ⟨δ₃, hδ₃, hdiff_nhds⟩ := Metric.mem_nhds_iff.mp
    (hf.eventually_differentiableAt (by decide : (1 : WithTop ℕ∞) ≤ 2))
  set δ := min (min δ₁ δ₂) δ₃
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) hδ₃
  set x₁ := x₀ + δ / 2
  have hx₀x₁ : x₀ < x₁ := by dsimp [x₁]; linarith
  have hderiv_pos : ∀ x ∈ Ioc x₀ x₁, 0 < deriv f x := by
    intro x hx
    have hxgt : x₀ < x := hx.1
    have hdist1 : dist (x - x₀) 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hxgt)]
      have : x - x₀ ≤ δ / 2 := by dsimp [x₁] at hx; linarith [hx.2]
      exact this.trans_lt (by linarith [min_le_left (min δ₁ δ₂) δ₃, min_le_left δ₁ δ₂])
    have hsl := hslope (sub_ne_zero.mpr hxgt.ne') hdist1
    rw [Real.dist_eq, add_sub_cancel, hd1, sub_zero, smul_eq_mul, inv_mul_eq_div, abs_lt] at hsl
    have hquot_pos : 0 < deriv f x / (x - x₀) := by linarith
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hxgt)).mp hquot_pos
  have hcont_on : ContinuousOn f (Icc x₀ x₁) := by
    intro x hx
    have hdist3 : dist x x₀ < δ₃ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      have : x - x₀ ≤ δ / 2 := by dsimp [x₁] at hx; linarith [hx.2]
      exact this.trans_lt (by linarith [min_le_right (min δ₁ δ₂) δ₃])
    exact (hdiff_nhds (by simpa using hdist3)).continuousAt.continuousWithinAt
  have hdiff_on : DifferentiableOn ℝ f (Ioo x₀ x₁) := by
    intro x hx
    have hdist3 : dist x x₀ < δ₃ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
      have : x - x₀ < δ / 2 := by dsimp [x₁] at hx; linarith [hx.2]
      exact this.trans (by linarith [min_le_right (min δ₁ δ₂) δ₃])
    exact (hdiff_nhds (by simpa using hdist3)).differentiableWithinAt
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope f hx₀x₁ hcont_on hdiff_on
  have hc_pos : 0 < deriv f c := hderiv_pos c (Ioo_subset_Ioc_self hc)
  have hfx₁_gt : f x₀ < f x₁ := by
    rw [hmv, div_pos_iff_of_pos_right (sub_pos.mpr hx₀x₁)] at hc_pos
    linarith
  have hx₁_mem : x₁ ∈ s := hball (Metric.mem_ball.mpr (by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx₀x₁)]
    dsimp [x₁]
    linarith [min_le_left (min δ₁ δ₂) δ₃, min_le_right δ₁ δ₂]))
  linarith [hs_le x₁ hx₁_mem]

/-- If `a` is continuous at `x₀`, `f` is `C²` at `x₀`, and `deriv f x₀ = 0`, then
`deriv (fun x ↦ a x * deriv f x) x₀ = a x₀ * deriv (deriv f) x₀`. -/
private theorem deriv_mul_deriv_of_deriv_eq_zero {a f : ℝ → ℝ} {x₀ : ℝ}
    (ha : ContinuousAt a x₀) (hf : ContDiffAt ℝ 2 f x₀) (hf0 : deriv f x₀ = 0) :
    deriv (fun x ↦ a x * deriv f x) x₀ = a x₀ * deriv (deriv f) x₀ := by
  have hf1 : ContDiffAt ℝ 1 (deriv f) x₀ := hf.derivWithin (m := 1) le_rfl
  have hd2 : HasDerivAt (deriv f) (deriv (deriv f) x₀) x₀ :=
    (hf1.differentiableAt one_ne_zero).hasDerivAt
  have hprod : HasDerivAt (fun x ↦ a x * deriv f x) (a x₀ * deriv (deriv f) x₀) x₀ := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hlim1 : Tendsto (fun t : ℝ ↦ a (x₀ + t) * (t⁻¹ • (deriv f (x₀ + t) - deriv f x₀)))
        (𝓝[≠] 0) (𝓝 (a x₀ * deriv (deriv f) x₀)) := by
      have ha_t : Tendsto (fun t : ℝ ↦ a (x₀ + t)) (𝓝[≠] 0) (𝓝 (a x₀)) := by
        have h1 : Tendsto (fun t : ℝ ↦ x₀ + t) (𝓝[≠] 0) (𝓝 (x₀ + 0)) :=
          (continuous_const.add continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        rw [add_zero] at h1
        exact ha.tendsto.comp h1
      exact ha_t.mul (hasDerivAt_iff_tendsto_slope_zero.mp hd2)
    refine hlim1.congr fun t ↦ ?_
    simp [hf0, smul_eq_mul, mul_left_comm]
  exact hprod.deriv

/-- At an interior local maximum `x₀` of `f`, if `a` is continuous at `x₀` with `0 < a x₀` and `f`
is `C²` at `x₀`, then `deriv (fun x ↦ a x * deriv f x) x₀ - b₀ * deriv f x₀ ≤ 0`. -/
private theorem elliptic_operator_nonpos_of_isLocalMax {a f : ℝ → ℝ} {b₀ x₀ : ℝ}
    (ha_cont : ContinuousAt a x₀) (ha_pos : 0 < a x₀)
    (hf : ContDiffAt ℝ 2 f x₀) (hmax : IsLocalMax f x₀) :
    deriv (fun x ↦ a x * deriv f x) x₀ - b₀ * deriv f x₀ ≤ 0 := by
  have hd1 : deriv f x₀ = 0 := hmax.deriv_eq_zero
  have hd2 : deriv (deriv f) x₀ ≤ 0 := second_deriv_nonpos_of_isLocalMax hf hmax
  rw [deriv_mul_deriv_of_deriv_eq_zero ha_cont hf hd1, hd1, mul_zero, sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos ha_pos.le hd2

/-- At a left-sided local maximum `t₀` of `g` (i.e. `g t ≤ g t₀` for `t ≤ t₀` near `t₀`),
`deriv g t₀ ≥ 0`. -/
private theorem deriv_nonneg_of_isLocalMax_left {g : ℝ → ℝ} {t₀ : ℝ}
    (hg : DifferentiableAt ℝ g t₀) (hmax : ∀ᶠ t in 𝓝[≤] t₀, g t ≤ g t₀) :
    0 ≤ deriv g t₀ := by
  by_contra! hneg
  have hd := hg.hasDerivAt
  obtain ⟨δ₁, hδ₁, hslope⟩ := Metric.tendsto_nhdsWithin_nhds.mp hd.tendsto_slope_zero
    ((-deriv g t₀) / 2) (by linarith)
  obtain ⟨s, hs_le, hs_open, ht₀_s⟩ := eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hmax)
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.mem_nhds_iff.mp (hs_open.mem_nhds ht₀_s)
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  set t₁ := t₀ - δ / 2
  have ht₁t₀ : t₁ < t₀ := by dsimp [t₁]; linarith
  have hdist1 : dist (t₁ - t₀) 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_neg (sub_neg.mpr ht₁t₀)]
    dsimp [t₁]; linarith [min_le_left δ₁ δ₂]
  have hsl := hslope (sub_ne_zero.mpr ht₁t₀.ne) hdist1
  rw [Real.dist_eq, add_sub_cancel, smul_eq_mul, inv_mul_eq_div, abs_lt] at hsl
  have hquot_neg : (g t₁ - g t₀) / (t₁ - t₀) < 0 := by linarith
  have hgt : g t₀ < g t₁ := by
    have h1 := (div_neg_iff.mp hquot_neg).resolve_right
      fun h ↦ by linarith [h.2, sub_neg.mpr ht₁t₀]
    linarith
  have ht₁_mem : t₁ ∈ s := hball (Metric.mem_ball.mpr (by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁t₀)]
    dsimp [t₁]; linarith [min_le_right δ₁ δ₂]))
  linarith [hs_le t₁ ht₁_mem ht₁t₀.le]

/-! ### Weak Parabolic Maximum and Minimum Principles on Non-Cylindrical Domains -/

/-- **Weak upper bound on a non-cylindrical domain**: if `l` is continuous and strictly positive on
`[t₁, T]`, `u` is continuous on `{(x, t) : t ∈ [t₁, T], x ∈ [0, l(t)]}`, satisfies
`u_t - (a u_x)_x + b u_x ≤ 0` on the open interior `{(x, t) : t ∈ (t₁, T), x ∈ (0, l(t))}` with
`a(x, t) > 0` and `x ↦ a(x, t)` continuous, and `u ≤ M` on the parabolic boundary
`(t = t₁) ∪ (x = 0) ∪ (x = l(t))`, then `u(x, t) ≤ M` everywhere on the closed domain. -/
theorem noncylindrical_le_of_parabolicBoundary_le {l : ℝ → ℝ} {a b u : ℝ → ℝ → ℝ}
    {t₁ T M : ℝ} (ht₁T : t₁ < T)
    (hl_cont : ContinuousOn l (Icc t₁ T))
    (hl_pos : ∀ t ∈ Icc t₁ T, 0 < l t)
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2)
      {p : ℝ × ℝ | p.2 ∈ Icc t₁ T ∧ p.1 ∈ Icc 0 (l p.2)})
    (ha_pos : ∀ p : ℝ × ℝ, p.2 ∈ Ioo t₁ T → p.1 ∈ Ioo 0 (l p.2) → 0 < a p.1 p.2)
    (ha_cont : ∀ p : ℝ × ℝ, p.2 ∈ Ioo t₁ T → p.1 ∈ Ioo 0 (l p.2) →
      ContinuousAt (fun x ↦ a x p.2) p.1)
    (hpde : ∀ p : ℝ × ℝ, p.2 ∈ Ioo t₁ T → p.1 ∈ Ioo 0 (l p.2) →
      ContDiffAt ℝ 2 (fun x ↦ u x p.2) p.1 ∧
      DifferentiableAt ℝ (fun t ↦ u p.1 t) p.2 ∧
      deriv (fun t ↦ u p.1 t) p.2 -
        deriv (fun x ↦ a x p.2 * deriv (fun ξ ↦ u ξ p.2) x) p.1 +
        b p.1 p.2 * deriv (fun ξ ↦ u ξ p.2) p.1 ≤ 0)
    (hinit : ∀ x ∈ Icc 0 (l t₁), u x t₁ ≤ M)
    (hlateral : ∀ t ∈ Icc t₁ T, u 0 t ≤ M ∧ u (l t) t ≤ M) :
    ∀ t ∈ Icc t₁ T, ∀ x ∈ Icc 0 (l t), u x t ≤ M := by
  have hsub : ∀ T' ∈ Ioo t₁ T, ∀ t ∈ Icc t₁ T', ∀ x ∈ Icc 0 (l t), u x t ≤ M := by
    intro T' hT'
    let D' : Set (ℝ × ℝ) := {p | p.2 ∈ Icc t₁ T' ∧ p.1 ∈ Icc 0 (l p.2)}
    have hD'_eq : D' = (fun q : ℝ × ℝ ↦ (l q.2 * q.1, q.2)) '' (Icc 0 1 ×ˢ Icc t₁ T') := by
      ext p
      simp only [D', mem_ofPred_eq, mem_image, mem_prod]
      constructor
      · rintro ⟨hp2, hp1⟩
        have hlt_pos : 0 < l p.2 := hl_pos p.2 ⟨hp2.1, hp2.2.trans hT'.2.le⟩
        refine ⟨(p.1 / l p.2, p.2), ⟨⟨div_nonneg hp1.1 hlt_pos.le,
          (div_le_one hlt_pos).mpr hp1.2⟩, hp2⟩, ?_⟩
        ext
        · exact mul_div_cancel₀ p.1 hlt_pos.ne'
        · rfl
      · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
        have hlt_pos : 0 < l q.2 := hl_pos q.2 ⟨hq2.1, hq2.2.trans hT'.2.le⟩
        exact ⟨hq2, ⟨mul_nonneg hlt_pos.le hq1.1, mul_le_of_le_one_right hlt_pos.le hq1.2⟩⟩
    have hD'_comp : IsCompact D' := by
      rw [hD'_eq]
      refine (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ?_
      refine ContinuousOn.prodMk ?_ continuous_snd.continuousOn
      exact ((hl_cont.mono (Icc_subset_Icc_right hT'.2.le)).comp continuous_snd.continuousOn
        fun _ hq ↦ (Set.mem_prod.mp hq).2).mul continuous_fst.continuousOn
    have hD'_ne : D'.Nonempty :=
      ⟨(0, t₁), ⟨le_rfl, hT'.1.le⟩, ⟨le_rfl, (hl_pos t₁ ⟨le_rfl, ht₁T.le⟩).le⟩⟩
    have heps : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Icc t₁ T', ∀ x ∈ Icc 0 (l t),
        u x t - ε * (t - t₁) ≤ M := by
      intro ε hε
      have hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2 - ε * (p.2 - t₁)) D' :=
        (hu_cont.mono fun p (hp : p ∈ D') ↦
          ⟨⟨hp.1.1, hp.1.2.trans hT'.2.le⟩, hp.2⟩).sub
          (continuous_const.mul (continuous_snd.sub continuous_const)).continuousOn
      obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := hD'_comp.exists_isMaxOn hD'_ne hw_cont
      have hmax_val : u p₀.1 p₀.2 - ε * (p₀.2 - t₁) ≤ M := by
        by_cases ht₀ : p₀.2 = t₁
        · have hx₀ : p₀.1 ∈ Icc 0 (l t₁) := by simpa [ht₀] using hp₀_mem.2
          rw [ht₀, sub_self, mul_zero, sub_zero]
          exact hinit p₀.1 hx₀
        · by_cases hx₀_left : p₀.1 = 0
          · have ht₀_mem : p₀.2 ∈ Icc t₁ T := ⟨hp₀_mem.1.1, hp₀_mem.1.2.trans hT'.2.le⟩
            have hnonneg : 0 ≤ ε * (p₀.2 - t₁) :=
              mul_nonneg hε.le (sub_nonneg.mpr hp₀_mem.1.1)
            rw [hx₀_left]
            linarith [(hlateral p₀.2 ht₀_mem).1]
          · by_cases hx₀_right : p₀.1 = l p₀.2
            · have ht₀_mem : p₀.2 ∈ Icc t₁ T := ⟨hp₀_mem.1.1, hp₀_mem.1.2.trans hT'.2.le⟩
              have hnonneg : 0 ≤ ε * (p₀.2 - t₁) :=
                mul_nonneg hε.le (sub_nonneg.mpr hp₀_mem.1.1)
              rw [hx₀_right]
              linarith [(hlateral p₀.2 ht₀_mem).2]
            · -- Strictly interior point: `p₀.2 ∈ (t₁, T'] ⊆ (t₁, T)` and `p₀.1 ∈ (0, l p₀.2)`
              exfalso
              have ht₀_gt : t₁ < p₀.2 := lt_of_le_of_ne hp₀_mem.1.1 (Ne.symm ht₀)
              have ht₀_lt : p₀.2 < T := hp₀_mem.1.2.trans_lt hT'.2
              have hx₀_gt : 0 < p₀.1 := lt_of_le_of_ne hp₀_mem.2.1 (Ne.symm hx₀_left)
              have hx₀_lt : p₀.1 < l p₀.2 := lt_of_le_of_ne hp₀_mem.2.2 hx₀_right
              obtain ⟨hf_c2, ht_diff, hpde_le⟩ := hpde p₀ ⟨ht₀_gt, ht₀_lt⟩ ⟨hx₀_gt, hx₀_lt⟩
              have hx_max : IsLocalMax (fun x ↦ u x p₀.2) p₀.1 := by
                change ∀ᶠ x in 𝓝 p₀.1, u x p₀.2 ≤ u p₀.1 p₀.2
                filter_upwards [Ioo_mem_nhds hx₀_gt hx₀_lt] with x hx
                have hmem : (x, p₀.2) ∈ D' := ⟨hp₀_mem.1, Ioo_subset_Icc_self hx⟩
                have hle : u x p₀.2 - ε * (p₀.2 - t₁) ≤ u p₀.1 p₀.2 - ε * (p₀.2 - t₁) :=
                  hp₀_max hmem
                linarith
              have hellip := elliptic_operator_nonpos_of_isLocalMax (b₀ := b p₀.1 p₀.2)
                (ha_cont p₀ ⟨ht₀_gt, ht₀_lt⟩ ⟨hx₀_gt, hx₀_lt⟩)
                (ha_pos p₀ ⟨ht₀_gt, ht₀_lt⟩ ⟨hx₀_gt, hx₀_lt⟩) hf_c2 hx_max
              have ht_max : ∀ᶠ t in 𝓝[≤] p₀.2,
                  u p₀.1 t - ε * (t - t₁) ≤ u p₀.1 p₀.2 - ε * (p₀.2 - t₁) := by
                have hl_nhds : ∀ᶠ t in 𝓝[≤] p₀.2, p₀.1 < l t := by
                  have hl_within : ContinuousWithinAt l (Icc t₁ T) p₀.2 :=
                    hl_cont p₀.2 ⟨ht₀_gt.le, ht₀_lt.le⟩
                  have hl_at : ContinuousAt l p₀.2 :=
                    hl_within.continuousAt (Icc_mem_nhds ht₀_gt ht₀_lt)
                  exact (hl_at.eventually (lt_mem_nhds hx₀_lt)).filter_mono nhdsWithin_le_nhds
                have ht_ge : ∀ᶠ t in 𝓝[≤] p₀.2, t₁ ≤ t := by
                  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht₀_gt)] with t ht
                  exact ht.le
                filter_upwards [hl_nhds, ht_ge, self_mem_nhdsWithin] with t hlt ht1 ht2
                have hmem : (p₀.1, t) ∈ D' := ⟨⟨ht1, ht2.trans hp₀_mem.1.2⟩, ⟨hx₀_gt.le, hlt.le⟩⟩
                exact hp₀_max hmem
              have ht_deriv_nonneg : 0 ≤ deriv (fun t ↦ u p₀.1 t - ε * (t - t₁)) p₀.2 :=
                deriv_nonneg_of_isLocalMax_left
                  (ht_diff.sub ((differentiableAt_id.sub_const t₁).const_mul ε)) ht_max
              have hd_sub : deriv (fun t ↦ u p₀.1 t - ε * (t - t₁)) p₀.2 =
                  deriv (fun t ↦ u p₀.1 t) p₀.2 - ε := by
                have hd2 : HasDerivAt (fun t : ℝ ↦ ε * (t - t₁)) ε p₀.2 := by
                  simpa using ((hasDerivAt_id p₀.2).sub_const t₁).const_mul ε
                exact (ht_diff.hasDerivAt.sub hd2).deriv
              rw [hd_sub] at ht_deriv_nonneg
              linarith
      intro t ht x hx
      have hmem : (x, t) ∈ D' := ⟨ht, hx⟩
      exact (hp₀_max hmem).trans hmax_val
    intro t ht x hx
    have hnonneg : 0 ≤ t - t₁ := sub_nonneg.mpr ht.1
    rcases hnonneg.eq_or_lt with ht0 | htpos
    · have htt1 : t = t₁ := by linarith
      subst htt1
      exact hinit x hx
    · by_contra! hgt
      set ε := (u x t - M) / (2 * (t - t₁))
      have hε : 0 < ε := div_pos (by linarith) (by positivity)
      have hle := heps ε hε t ht x hx
      have heq : ε * (t - t₁) = (u x t - M) / 2 := by
        dsimp [ε]; field_simp [htpos.ne']
      linarith
  -- Extend from `[t₁, T']` (`T' < T`) to `[t₁, T]` by continuity on `D`
  intro t ht x hx
  rcases ht.2.eq_or_lt with htT | htT
  · rw [htT] at hx ⊢
    rcases hx.1.eq_or_lt with hx0 | hx0
    · rw [← hx0]; exact (hlateral T ⟨ht₁T.le, le_rfl⟩).1
    · rcases hx.2.eq_or_lt with hxL | hxL
      · rw [hxL]; exact (hlateral T ⟨ht₁T.le, le_rfl⟩).2
      · -- Interior spatial point `(x, T)` with `0 < x < l T`: approach from `(x, t')`
        have hl_within : ContinuousWithinAt l (Icc t₁ T) T := hl_cont T ⟨ht₁T.le, le_rfl⟩
        obtain ⟨δ₁, hδ₁, hball_l⟩ := Metric.tendsto_nhdsWithin_nhds.mp hl_within
          (l T - x) (sub_pos.mpr hxL)
        have hu_within : ContinuousWithinAt (fun p : ℝ × ℝ ↦ u p.1 p.2)
            {p | p.2 ∈ Icc t₁ T ∧ p.1 ∈ Icc 0 (l p.2)} (x, T) :=
          hu_cont (x, T) ⟨⟨ht₁T.le, le_rfl⟩, ⟨hx0.le, hxL.le⟩⟩
        by_contra! hgt
        obtain ⟨δ₂, hδ₂, hball_u⟩ := Metric.tendsto_nhdsWithin_nhds.mp hu_within
          ((u x T - M) / 2) (by linarith)
        set δ := min (min δ₁ δ₂) (T - t₁)
        have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (sub_pos.mpr ht₁T)
        set t' := T - δ / 2
        have ht'_gt : t₁ < t' := by dsimp [t']; linarith [min_le_right (min δ₁ δ₂) (T - t₁)]
        have ht'_lt : t' < T := by dsimp [t']; linarith
        have hlt'_mem : t' ∈ Icc t₁ T := ⟨ht'_gt.le, ht'_lt.le⟩
        have hdist1 : dist t' T < δ₁ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_lt)]
          dsimp [t']; linarith [min_le_left (min δ₁ δ₂) (T - t₁), min_le_left δ₁ δ₂]
        have hxl : x < l t' := by
          have hl_diff := hball_l hlt'_mem hdist1
          rw [Real.dist_eq, abs_lt] at hl_diff
          linarith
        have hmem' : (x, t') ∈ {p | p.2 ∈ Icc t₁ T ∧ p.1 ∈ Icc 0 (l p.2)} :=
          ⟨hlt'_mem, ⟨hx0.le, hxl.le⟩⟩
        have hdist2 : dist (x, t') (x, T) < δ₂ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
            abs_of_neg (sub_neg.mpr ht'_lt), max_eq_right (by linarith)]
          dsimp [t']; linarith [min_le_left (min δ₁ δ₂) (T - t₁), min_le_right δ₁ δ₂]
        have hu_diff := hball_u hmem' hdist2
        rw [Real.dist_eq, abs_lt] at hu_diff
        set T' := (t' + T) / 2
        have hT'_mem : T' ∈ Ioo t₁ T := ⟨by dsimp [T']; linarith, by dsimp [T']; linarith⟩
        have hle' := hsub T' hT'_mem t' ⟨ht'_gt.le, by dsimp [T']; linarith⟩ x ⟨hx0.le, hxl.le⟩
        linarith
  · set T' := (t + T) / 2
    exact hsub T' ⟨ht.1.trans_lt (by dsimp [T']; linarith), by dsimp [T']; linarith⟩
      t ⟨ht.1, by dsimp [T']; linarith⟩ x hx

/-- **Weak lower bound on a non-cylindrical domain**: dual to
`noncylindrical_le_of_parabolicBoundary_le` applied to `-u`. -/
theorem noncylindrical_ge_of_parabolicBoundary_ge {l : ℝ → ℝ} {a b u : ℝ → ℝ → ℝ}
    {t₁ T m : ℝ} (ht₁T : t₁ < T)
    (hl_cont : ContinuousOn l (Icc t₁ T))
    (hl_pos : ∀ t ∈ Icc t₁ T, 0 < l t)
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2)
      {p : ℝ × ℝ | p.2 ∈ Icc t₁ T ∧ p.1 ∈ Icc 0 (l p.2)})
    (ha_pos : ∀ p : ℝ × ℝ, p.2 ∈ Ioo t₁ T → p.1 ∈ Ioo 0 (l p.2) → 0 < a p.1 p.2)
    (ha_cont : ∀ p : ℝ × ℝ, p.2 ∈ Ioo t₁ T → p.1 ∈ Ioo 0 (l p.2) →
      ContinuousAt (fun x ↦ a x p.2) p.1)
    (hpde : ∀ p : ℝ × ℝ, p.2 ∈ Ioo t₁ T → p.1 ∈ Ioo 0 (l p.2) →
      ContDiffAt ℝ 2 (fun x ↦ u x p.2) p.1 ∧
      DifferentiableAt ℝ (fun t ↦ u p.1 t) p.2 ∧
      0 ≤ deriv (fun t ↦ u p.1 t) p.2 -
        deriv (fun x ↦ a x p.2 * deriv (fun ξ ↦ u ξ p.2) x) p.1 +
        b p.1 p.2 * deriv (fun ξ ↦ u ξ p.2) p.1)
    (hinit : ∀ x ∈ Icc 0 (l t₁), m ≤ u x t₁)
    (hlateral : ∀ t ∈ Icc t₁ T, m ≤ u 0 t ∧ m ≤ u (l t) t) :
    ∀ t ∈ Icc t₁ T, ∀ x ∈ Icc 0 (l t), m ≤ u x t := by
  have hle := noncylindrical_le_of_parabolicBoundary_le (u := fun x t ↦ -u x t) (M := -m)
    ht₁T hl_cont hl_pos hu_cont.neg ha_pos ha_cont
    (fun p ht hx ↦ by
      obtain ⟨hc2, htd, hp⟩ := hpde p ht hx
      refine ⟨hc2.neg, htd.neg, ?_⟩
      have hd_t : deriv (fun t ↦ -u p.1 t) p.2 = -deriv (fun t ↦ u p.1 t) p.2 :=
        deriv.neg
      have hd_x : deriv (fun ξ ↦ -u ξ p.2) = fun ξ ↦ -deriv (fun ζ ↦ u ζ p.2) ξ := by
        ext ξ; exact deriv.neg
      have hd_ax : deriv (fun x ↦ a x p.2 * deriv (fun ξ ↦ -u ξ p.2) x) p.1 =
          -deriv (fun x ↦ a x p.2 * deriv (fun ξ ↦ u ξ p.2) x) p.1 := by
        have heq : (fun x ↦ a x p.2 * deriv (fun ξ ↦ -u ξ p.2) x) =
            fun x ↦ -(a x p.2 * deriv (fun ξ ↦ u ξ p.2) x) := by
          ext x; rw [hd_x]; ring
        rw [heq]; exact deriv.neg
      rw [hd_t, hd_ax, hd_x]
      linarith)
    (fun x hx ↦ neg_le_neg (hinit x hx))
    (fun t ht ↦ ⟨neg_le_neg (hlateral t ht).1, neg_le_neg (hlateral t ht).2⟩)
  intro t ht x hx
  linarith [hle t ht x hx]

/-- **Lemma 2.1**: two-sided parabolic extremum principle for classical solutions
to `\eqref{e2.1}` on `Q_T^l`: if `m ≤ y ≤ M` on the parabolic boundary `Γ_T`, then `m ≤ y ≤ M` on
`\overline{Q_T^l}`. -/
theorem noncylindrical_extremum_principle {l : ℝ → ℝ} {a y : ℝ → ℝ → ℝ}
    {T ρ m M : ℝ} (hT : 0 < T) (hρ : 0 < ρ)
    (hl_cont : ContinuousOn l (Icc 0 T))
    (hl_pos : ∀ t ∈ Icc 0 T, 0 < l t)
    (ha_low : ∀ p ∈ nonCylindricalDomain l T, ρ ≤ a p.1 p.2)
    (ha_cont : ∀ p ∈ nonCylindricalDomain l T, ContinuousAt (fun x ↦ a x p.2) p.1)
    (hysol : IsNoncylindricalParabolicSol l a T y)
    (hinit : ∀ x ∈ Icc 0 (l 0), m ≤ y x 0 ∧ y x 0 ≤ M)
    (hlateral : ∀ t ∈ Icc 0 T, m ≤ y 0 t ∧ y 0 t ≤ M ∧ m ≤ y (l t) t ∧ y (l t) t ≤ M) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 (l t), m ≤ y x t ∧ y x t ≤ M := by
  obtain ⟨hy_cont, hypde, _, _⟩ := hysol
  have hup := noncylindrical_le_of_parabolicBoundary_le
    (a := a) (b := fun _ _ ↦ 0) (u := y) (M := M)
    hT hl_cont hl_pos hy_cont
    (fun p ht hx ↦ lt_of_lt_of_le hρ (ha_low p ⟨ht, hx⟩))
    (fun p ht hx ↦ ha_cont p ⟨ht, hx⟩)
    (fun p ht hx ↦ by
      obtain ⟨hc2, htd, _, heq⟩ := hypde p ⟨ht, hx⟩
      refine ⟨hc2, htd, ?_⟩
      rw [zero_mul, add_zero]
      exact heq.le)
    (fun x hx ↦ (hinit x hx).2)
    (fun t ht ↦ ⟨(hlateral t ht).2.1, (hlateral t ht).2.2.2⟩)
  have hlow := noncylindrical_ge_of_parabolicBoundary_ge
    (a := a) (b := fun _ _ ↦ 0) (u := y) (m := m)
    hT hl_cont hl_pos hy_cont
    (fun p ht hx ↦ lt_of_lt_of_le hρ (ha_low p ⟨ht, hx⟩))
    (fun p ht hx ↦ ha_cont p ⟨ht, hx⟩)
    (fun p ht hx ↦ by
      obtain ⟨hc2, htd, _, heq⟩ := hypde p ⟨ht, hx⟩
      refine ⟨hc2, htd, ?_⟩
      rw [zero_mul, add_zero]
      exact heq.ge)
    (fun x hx ↦ (hinit x hx).1)
    (fun t ht ↦ ⟨(hlateral t ht).1, (hlateral t ht).2.2.1⟩)
  intro t ht x hx
  exact ⟨hlow t ht x hx, hup t ht x hx⟩

/-! ### Cylindrical Extremum and Comparison Principles (`Lemma \ref{l4.0}`, `Lemma \ref{l4.1}`) -/

/-- **Lemma 3.1**: two-sided extremum principle for solutions to the cylindrical
degenerate problem `\eqref{e4.1}` on `Q_T = (0, 1) × (0, T)`. -/
theorem cylindrical_extremum_principle {α T m M : ℝ} {p q : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hp_pos : ∀ t ∈ Ioo 0 T, 0 < p t)
    (husol : IsCylindricalDegenerateSol α p q T u)
    (hinit : ∀ x ∈ Icc (0 : ℝ) 1, m ≤ u x 0 ∧ u x 0 ≤ M)
    (hm0 : m ≤ 0) (hM0 : 0 ≤ M) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (0 : ℝ) 1, m ≤ u x t ∧ u x t ≤ M := by
  obtain ⟨hu_cont, hubdry, hupde, _, _⟩ := husol
  have hdom_eq : {z : ℝ × ℝ | z.2 ∈ Icc 0 T ∧ z.1 ∈ Icc 0 ((fun _ : ℝ ↦ (1 : ℝ)) z.2)} =
      Icc (0 : ℝ) 1 ×ˢ Icc 0 T := by
    ext ⟨x, t⟩; simp only [mem_ofPred_eq, mem_prod, mem_Icc]; tauto
  have hu_cont' : ContinuousOn (fun z : ℝ × ℝ ↦ u z.1 z.2)
      {z : ℝ × ℝ | z.2 ∈ Icc 0 T ∧ z.1 ∈ Icc 0 ((fun _ : ℝ ↦ (1 : ℝ)) z.2)} := by
    rwa [hdom_eq]
  have ha_pos : ∀ z : ℝ × ℝ, z.2 ∈ Ioo 0 T → z.1 ∈ Ioo 0 ((fun _ : ℝ ↦ (1 : ℝ)) z.2) →
      0 < p z.2 * z.1 ^ α := by
    intro z ht hx
    exact mul_pos (hp_pos z.2 ht) (rpow_pos_of_pos hx.1 α)
  have ha_cont : ∀ z : ℝ × ℝ, z.2 ∈ Ioo 0 T → z.1 ∈ Ioo 0 ((fun _ : ℝ ↦ (1 : ℝ)) z.2) →
      ContinuousAt (fun x ↦ p z.2 * x ^ α) z.1 := by
    intro z _ hx
    exact continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hx.1.ne'))
  have hup := noncylindrical_le_of_parabolicBoundary_le (l := fun _ ↦ (1 : ℝ))
    (a := fun x t ↦ p t * x ^ α) (b := fun x t ↦ q t * x) (u := u) (M := M)
    hT continuousOn_const (fun _ _ ↦ zero_lt_one) hu_cont' ha_pos ha_cont
    (fun z ht hx ↦ by
      obtain ⟨hc2, htd, _, heq⟩ := hupde z ⟨hx, ht⟩
      exact ⟨hc2, htd, heq.le⟩)
    (fun x hx ↦ (hinit x hx).2)
    (fun t ht ↦ by rw [(hubdry t ht).1, (hubdry t ht).2]; exact ⟨hM0, hM0⟩)
  have hlow := noncylindrical_ge_of_parabolicBoundary_ge (l := fun _ ↦ (1 : ℝ))
    (a := fun x t ↦ p t * x ^ α) (b := fun x t ↦ q t * x) (u := u) (m := m)
    hT continuousOn_const (fun _ _ ↦ zero_lt_one) hu_cont' ha_pos ha_cont
    (fun z ht hx ↦ by
      obtain ⟨hc2, htd, _, heq⟩ := hupde z ⟨hx, ht⟩
      exact ⟨hc2, htd, heq.ge⟩)
    (fun x hx ↦ (hinit x hx).1)
    (fun t ht ↦ by rw [(hubdry t ht).1, (hubdry t ht).2]; exact ⟨hm0, hm0⟩)
  intro t ht x hx
  exact ⟨hlow t ht x hx, hup t ht x hx⟩

/-- **Lemma 3.2**: comparison principle for two solutions `v` and `w` to
`\eqref{e4.1}` on `Q_T = (0, 1) × (0, T)`: if `v ≤ w` at `t = 0` and on the lateral boundary
`{0, 1} × [0, T]`, then `v ≤ w` everywhere on `[0, 1] × [0, T]`. -/
theorem cylindrical_comparison_principle {α T : ℝ} {p q : ℝ → ℝ} {v w : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hp_pos : ∀ t ∈ Ioo 0 T, 0 < p t)
    (hv_cont : ContinuousOn (fun z : ℝ × ℝ ↦ v z.1 z.2) (Icc 0 1 ×ˢ Icc 0 T))
    (hw_cont : ContinuousOn (fun z : ℝ × ℝ ↦ w z.1 z.2) (Icc 0 1 ×ˢ Icc 0 T))
    (hvpde : ∀ z ∈ cylindricalDomain T,
      ContDiffAt ℝ 2 (fun x ↦ v x z.2) z.1 ∧
      DifferentiableAt ℝ (fun t ↦ v z.1 t) z.2 ∧
      deriv (fun t ↦ v z.1 t) z.2 -
        deriv (fun x ↦ p z.2 * x ^ α * deriv (fun ξ ↦ v ξ z.2) x) z.1 +
        q z.2 * z.1 * deriv (fun ξ ↦ v ξ z.2) z.1 ≤ 0)
    (hwpde : ∀ z ∈ cylindricalDomain T,
      ContDiffAt ℝ 2 (fun x ↦ w x z.2) z.1 ∧
      DifferentiableAt ℝ (fun t ↦ w z.1 t) z.2 ∧
      0 ≤ deriv (fun t ↦ w z.1 t) z.2 -
        deriv (fun x ↦ p z.2 * x ^ α * deriv (fun ξ ↦ w ξ z.2) x) z.1 +
        q z.2 * z.1 * deriv (fun ξ ↦ w ξ z.2) z.1)
    (hinit : ∀ x ∈ Icc (0 : ℝ) 1, v x 0 ≤ w x 0)
    (hlateral : ∀ t ∈ Icc 0 T, v 0 t ≤ w 0 t ∧ v 1 t ≤ w 1 t) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (0 : ℝ) 1, v x t ≤ w x t := by
  have hdom_eq : {z : ℝ × ℝ | z.2 ∈ Icc 0 T ∧ z.1 ∈ Icc 0 ((fun _ : ℝ ↦ (1 : ℝ)) z.2)} =
      Icc (0 : ℝ) 1 ×ˢ Icc 0 T := by
    ext ⟨x, t⟩; simp only [mem_ofPred_eq, mem_prod, mem_Icc]; tauto
  have hdiff_cont : ContinuousOn (fun z : ℝ × ℝ ↦ v z.1 z.2 - w z.1 z.2)
      {z : ℝ × ℝ | z.2 ∈ Icc 0 T ∧ z.1 ∈ Icc 0 ((fun _ : ℝ ↦ (1 : ℝ)) z.2)} := by
    rw [hdom_eq]; exact hv_cont.sub hw_cont
  have hle := noncylindrical_le_of_parabolicBoundary_le (l := fun _ ↦ (1 : ℝ))
    (a := fun x t ↦ p t * x ^ α) (b := fun x t ↦ q t * x)
    (u := fun x t ↦ v x t - w x t) (M := 0)
    hT continuousOn_const (fun _ _ ↦ zero_lt_one) hdiff_cont
    (fun z ht hx ↦ mul_pos (hp_pos z.2 ht) (rpow_pos_of_pos hx.1 α))
    (fun z _ hx ↦ continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hx.1.ne')))
    (fun z ht hx ↦ by
      obtain ⟨hc2v, htdv, hpv⟩ := hvpde z ⟨hx, ht⟩
      obtain ⟨hc2w, htdw, hpw⟩ := hwpde z ⟨hx, ht⟩
      refine ⟨hc2v.sub hc2w, htdv.sub htdw, ?_⟩
      have hd_t : deriv (fun t ↦ v z.1 t - w z.1 t) z.2 =
          deriv (fun t ↦ v z.1 t) z.2 - deriv (fun t ↦ w z.1 t) z.2 :=
        (htdv.hasDerivAt.sub htdw.hasDerivAt).deriv
      have hev_dx : deriv (fun ξ ↦ v ξ z.2 - w ξ z.2) =ᶠ[𝓝 z.1]
          fun ξ ↦ deriv (fun ζ ↦ v ζ z.2) ξ - deriv (fun ζ ↦ w ζ z.2) ξ := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with ξ hξ
        obtain ⟨hc2v', _, _⟩ := hvpde (ξ, z.2) ⟨hξ, ht⟩
        obtain ⟨hc2w', _, _⟩ := hwpde (ξ, z.2) ⟨hξ, ht⟩
        exact ((hc2v'.differentiableAt two_ne_zero).hasDerivAt.sub
          (hc2w'.differentiableAt two_ne_zero).hasDerivAt).deriv
      have hev_ax : (fun x ↦ p z.2 * x ^ α * deriv (fun ξ ↦ v ξ z.2 - w ξ z.2) x) =ᶠ[𝓝 z.1]
          fun x ↦ p z.2 * x ^ α * deriv (fun ζ ↦ v ζ z.2) x -
            p z.2 * x ^ α * deriv (fun ζ ↦ w ζ z.2) x := by
        filter_upwards [hev_dx] with ξ hξ
        rw [hξ]; ring
      have hx_rpow : DifferentiableAt ℝ (fun x : ℝ ↦ x ^ α) z.1 :=
        (differentiableAt_id : DifferentiableAt ℝ id z.1).rpow_const (Or.inl hx.1.ne')
      have hd_v1 : DifferentiableAt ℝ (fun x ↦ p z.2 * x ^ α * deriv (fun ζ ↦ v ζ z.2) x) z.1 :=
        (hx_rpow.const_mul (p z.2)).mul
          ((hc2v.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero)
      have hd_w1 : DifferentiableAt ℝ (fun x ↦ p z.2 * x ^ α * deriv (fun ζ ↦ w ζ z.2) x) z.1 :=
        (hx_rpow.const_mul (p z.2)).mul
          ((hc2w.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero)
      have hd_sub : deriv (fun x ↦ p z.2 * x ^ α * deriv (fun ζ ↦ v ζ z.2) x -
          p z.2 * x ^ α * deriv (fun ζ ↦ w ζ z.2) x) z.1 =
          deriv (fun x ↦ p z.2 * x ^ α * deriv (fun ζ ↦ v ζ z.2) x) z.1 -
            deriv (fun x ↦ p z.2 * x ^ α * deriv (fun ζ ↦ w ζ z.2) x) z.1 :=
        (hd_v1.hasDerivAt.sub hd_w1.hasDerivAt).deriv
      rw [hd_t, hev_ax.deriv_eq, hd_sub, hev_dx.self_of_nhds]
      linarith)
    (fun x hx ↦ sub_nonpos.mpr (hinit x hx))
    (fun t ht ↦ ⟨sub_nonpos.mpr (hlateral t ht).1, sub_nonpos.mpr (hlateral t ht).2⟩)
  intro t ht x hx
  linarith [hle t ht x hx]

/-- **Comparison principle on a narrower non-cylindrical domain**: if `L(t) ≤ l(t)` on `[t₁, T]`,
`y` solves `y_t - (x^α y_x)_x = 0` on the wider domain `(0, l(t))` with `y ≥ 0` on its parabolic
boundary, and `y₁` solves `y_{1,t} - (x^α y_{1,x})_x = 0` on `(0, L(t))` with `y₁(0, t) = 0`,
`y₁(L(t), t) = 0`, and `|y₁(x, t₁)| ≤ y(x, t₁)` on `[0, L(t₁)]`, then `|y₁(x, t)| ≤ y(x, t)`
for all `t ∈ [t₁, T]` and `x ∈ [0, L(t)]`. -/
theorem noncylindrical_narrower_comparison {α t₁ T : ℝ} {L l : ℝ → ℝ} {y y₁ : ℝ → ℝ → ℝ}
    (ht₁T : t₁ < T)
    (hL_cont : ContinuousOn L (Icc t₁ T))
    (hl_cont : ContinuousOn l (Icc t₁ T))
    (hL_pos : ∀ t ∈ Icc t₁ T, 0 < L t)
    (hLl : ∀ t ∈ Icc t₁ T, L t ≤ l t)
    (hy_cont : ContinuousOn (fun p : ℝ × ℝ ↦ y p.1 p.2)
      {p : ℝ × ℝ | p.2 ∈ Icc t₁ T ∧ p.1 ∈ Icc 0 (l p.2)})
    (hy₁_cont : ContinuousOn (fun p : ℝ × ℝ ↦ y₁ p.1 p.2)
      {p : ℝ × ℝ | p.2 ∈ Icc t₁ T ∧ p.1 ∈ Icc 0 (L p.2)})
    (hypde : ∀ p : ℝ × ℝ, p.2 ∈ Ioo t₁ T → p.1 ∈ Ioo 0 (l p.2) →
      ContDiffAt ℝ 2 (fun x ↦ y x p.2) p.1 ∧
      DifferentiableAt ℝ (fun t ↦ y p.1 t) p.2 ∧
      deriv (fun t ↦ y p.1 t) p.2 - deriv (fun x ↦ x ^ α * deriv (fun ξ ↦ y ξ p.2) x) p.1 = 0)
    (hy₁pde : ∀ p : ℝ × ℝ, p.2 ∈ Ioo t₁ T → p.1 ∈ Ioo 0 (L p.2) →
      ContDiffAt ℝ 2 (fun x ↦ y₁ x p.2) p.1 ∧
      DifferentiableAt ℝ (fun t ↦ y₁ p.1 t) p.2 ∧
      deriv (fun t ↦ y₁ p.1 t) p.2 - deriv (fun x ↦ x ^ α * deriv (fun ξ ↦ y₁ ξ p.2) x) p.1 = 0)
    (hy_init_nonneg : ∀ x ∈ Icc 0 (l t₁), 0 ≤ y x t₁)
    (hy_lat_nonneg : ∀ t ∈ Icc t₁ T, 0 ≤ y 0 t ∧ 0 ≤ y (l t) t)
    (hy₁_lat_zero : ∀ t ∈ Icc t₁ T, y₁ 0 t = 0 ∧ y₁ (L t) t = 0)
    (hinit_dom : ∀ x ∈ Icc 0 (L t₁), |y₁ x t₁| ≤ y x t₁) :
    ∀ t ∈ Icc t₁ T, ∀ x ∈ Icc 0 (L t), |y₁ x t| ≤ y x t := by
  have hy_nonneg : ∀ t ∈ Icc t₁ T, ∀ x ∈ Icc 0 (l t), 0 ≤ y x t :=
    noncylindrical_ge_of_parabolicBoundary_ge (a := fun x _ ↦ x ^ α) (b := fun _ _ ↦ 0)
      (u := y) (m := 0)
      ht₁T hl_cont (fun t ht ↦ lt_of_lt_of_le (hL_pos t ht) (hLl t ht)) hy_cont
      (fun p _ hx ↦ rpow_pos_of_pos hx.1 α)
      (fun p _ hx ↦ continuousAt_id.rpow_const (Or.inl hx.1.ne'))
      (fun p ht hx ↦ by
        obtain ⟨hc2, htd, heq⟩ := hypde p ht hx
        refine ⟨hc2, htd, ?_⟩
        rw [zero_mul, add_zero]
        exact heq.ge)
      hy_init_nonneg hy_lat_nonneg
  have hsub_dom : {p : ℝ × ℝ | p.2 ∈ Icc t₁ T ∧ p.1 ∈ Icc 0 (L p.2)} ⊆
      {p : ℝ × ℝ | p.2 ∈ Icc t₁ T ∧ p.1 ∈ Icc 0 (l p.2)} := by
    intro p hp
    exact ⟨hp.1, ⟨hp.2.1, hp.2.2.trans (hLl p.2 hp.1)⟩⟩
  have hsign : ∀ s : ℝ, s = 1 ∨ s = -1 →
      ∀ t ∈ Icc t₁ T, ∀ x ∈ Icc 0 (L t), s * y₁ x t ≤ y x t := by
    intro s hs
    have hdiff_cont : ContinuousOn (fun p : ℝ × ℝ ↦ s * y₁ p.1 p.2 - y p.1 p.2)
        {p : ℝ × ℝ | p.2 ∈ Icc t₁ T ∧ p.1 ∈ Icc 0 (L p.2)} :=
      (continuousOn_const.mul hy₁_cont).sub (hy_cont.mono hsub_dom)
    have hle := noncylindrical_le_of_parabolicBoundary_le (l := L)
      (a := fun x _ ↦ x ^ α) (b := fun _ _ ↦ 0)
      (u := fun x t ↦ s * y₁ x t - y x t) (M := 0)
      ht₁T hL_cont hL_pos hdiff_cont
      (fun p _ hx ↦ rpow_pos_of_pos hx.1 α)
      (fun p _ hx ↦ continuousAt_id.rpow_const (Or.inl hx.1.ne'))
      (fun p ht hx ↦ by
        have hx_wide : p.1 ∈ Ioo 0 (l p.2) :=
          ⟨hx.1, hx.2.trans_le (hLl p.2 (Ioo_subset_Icc_self ht))⟩
        obtain ⟨hc2_1, htd_1, heq_1⟩ := hy₁pde p ht hx
        obtain ⟨hc2_2, htd_2, heq_2⟩ := hypde p ht hx_wide
        refine ⟨(contDiffAt_const.mul hc2_1).sub hc2_2, (htd_1.const_mul s).sub htd_2, ?_⟩
        have hd_t : deriv (fun t ↦ s * y₁ p.1 t - y p.1 t) p.2 =
            s * deriv (fun t ↦ y₁ p.1 t) p.2 - deriv (fun t ↦ y p.1 t) p.2 :=
          ((htd_1.hasDerivAt.const_mul s).sub htd_2.hasDerivAt).deriv
        have hev_dx : deriv (fun ξ ↦ s * y₁ ξ p.2 - y ξ p.2) =ᶠ[𝓝 p.1]
            fun ξ ↦ s * deriv (fun ζ ↦ y₁ ζ p.2) ξ - deriv (fun ζ ↦ y ζ p.2) ξ := by
          filter_upwards [Ioo_mem_nhds hx.1 hx.2] with ξ hξ
          have hξ_wide : ξ ∈ Ioo 0 (l p.2) :=
            ⟨hξ.1, hξ.2.trans_le (hLl p.2 (Ioo_subset_Icc_self ht))⟩
          obtain ⟨hc2_1', _, _⟩ := hy₁pde (ξ, p.2) ht hξ
          obtain ⟨hc2_2', _, _⟩ := hypde (ξ, p.2) ht hξ_wide
          have hd1 := hc2_1'.differentiableAt two_ne_zero
          have hd2 := hc2_2'.differentiableAt two_ne_zero
          exact ((hd1.hasDerivAt.const_mul s).sub hd2.hasDerivAt).deriv
        have hev_ax : (fun x ↦ x ^ α * deriv (fun ξ ↦ s * y₁ ξ p.2 - y ξ p.2) x) =ᶠ[𝓝 p.1]
            fun x ↦ s * (x ^ α * deriv (fun ζ ↦ y₁ ζ p.2) x) -
              x ^ α * deriv (fun ζ ↦ y ζ p.2) x := by
          filter_upwards [hev_dx] with ξ hξ
          rw [hξ]; ring
        have hx_rpow : DifferentiableAt ℝ (fun x : ℝ ↦ x ^ α) p.1 :=
          (differentiableAt_id : DifferentiableAt ℝ id p.1).rpow_const (Or.inl hx.1.ne')
        have hd_a1 : DifferentiableAt ℝ (fun x ↦ x ^ α * deriv (fun ζ ↦ y₁ ζ p.2) x) p.1 :=
          hx_rpow.mul ((hc2_1.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero)
        have hd_a2 : DifferentiableAt ℝ (fun x ↦ x ^ α * deriv (fun ζ ↦ y ζ p.2) x) p.1 :=
          hx_rpow.mul ((hc2_2.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero)
        have hd_sub : deriv (fun x ↦ s * (x ^ α * deriv (fun ζ ↦ y₁ ζ p.2) x) -
            x ^ α * deriv (fun ζ ↦ y ζ p.2) x) p.1 =
            s * deriv (fun x ↦ x ^ α * deriv (fun ζ ↦ y₁ ζ p.2) x) p.1 -
              deriv (fun x ↦ x ^ α * deriv (fun ζ ↦ y ζ p.2) x) p.1 :=
          ((hd_a1.hasDerivAt.const_mul s).sub hd_a2.hasDerivAt).deriv
        rw [hd_t, hev_ax.deriv_eq, hd_sub, hev_dx.self_of_nhds, zero_mul, add_zero]
        linear_combination s * heq_1 - heq_2)
      (fun x hx ↦ by
        have h1 : s * y₁ x t₁ ≤ |y₁ x t₁| := by
          rcases hs with rfl | rfl
          · simpa using le_abs_self (y₁ x t₁)
          · simpa using neg_le_abs (y₁ x t₁)
        linarith [hinit_dom x hx])
      (fun t ht ↦ by
        rw [(hy₁_lat_zero t ht).1, (hy₁_lat_zero t ht).2]
        simp only [mul_zero, zero_sub]
        exact ⟨neg_nonpos.mpr (hy_nonneg t ht 0 ⟨le_rfl, (hLl t ht).trans' (hL_pos t ht).le⟩),
          neg_nonpos.mpr (hy_nonneg t ht (L t) ⟨(hL_pos t ht).le, hLl t ht⟩)⟩)
    intro t ht x hx
    linarith [hle t ht x hx]
  intro t ht x hx
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h := hsign (-1) (Or.inr rfl) t ht x hx
    linarith
  · have h := hsign 1 (Or.inl rfl) t ht x hx
    linarith

end Papers.arxiv_2511_05783
