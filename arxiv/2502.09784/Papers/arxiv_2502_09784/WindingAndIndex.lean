module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges,
"On the Constructive Theory of Jordan Curves", arXiv:2502.09784 (v1),
https://arxiv.org/abs/2502.09784. Original paper copyright (c) 14 February 2025
Douglas S. Bridges, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of CC BY 4.0; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2502_09784.ContourEstimates
public import Papers.arxiv_2502_09784.CurveCrossing
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Normal Crossing, Winding Number, and Index Equivalence (`arXiv:2502.09784v1`)

This module completes Section 5 of Douglas S. Bridges, *On the Constructive Theory of Jordan
Curves* (`arXiv:2502.09784v1`), proved under standard Lean axioms on canonical `Mathlib` and
`TauCeti` carriers:

- **Local normal-line separation (`\label{oct26l1}`)**: near any smooth parameter `t₀` of a
  parameterized Jordan curve `γ`, points `γ t` for `0 < |t - t₀| < δ` stay off the normal line
  `normalLineAt γ t₀`, remain smooth, and the left and right branches `γ '' (t₀ - δ, t₀)` and
  `γ '' (t₀, t₀ + δ)` lie on opposite sides of `normalLineAt γ t₀`.
- **Normal-point triangle and acute-angle estimate (`\label{oct26l2}`)**: for any point
  `z₁ ∈ normalLineAt γ t₀ \ {γ t₀}` and `ε ∈ (0, 1)`, points `γ t` close to `γ t₀` form a
  non-collinear (proper) triangle with `γ t₀` and `z₁`, the segments `[z₁, γ t₀]` and `[z₁, γ t]`
  intersect only at `z₁`, and the acute angle between them is `< Real.arcsin ε`.
- **Index and winding number (`\label{oct25p1}`)**: bridges `TauCeti.Contour.windingNumber γ a b ζ`
  with `jordanCurveIndex γ a b ζ` via `TauCeti.Contour.jordanSign` and the local inward-normal
  characterization, proving that for every piecewise differentiable Jordan curve `γ`:
  1. `windingNumber γ a b ζ = (TauCeti.Contour.jordanSign γ a b : ℂ) * jordanCurveIndex γ a b ζ`
     for all `ζ ∈ metricCompl (pathCarrier γ a b)` (hence `‖windingNumber γ a b ζ‖ =
     jordanCurveIndex γ a b ζ` and `windingNumber γ a b ζ = ±1` on `curveIn γ a b`),
  2. for positively oriented curves (characterized both globally by `jordanSign γ a b = 1` and
     locally at any smooth parameter `t₀` by the inward-normal condition `γ t₀ + s • (I * γ'(t₀)) ∈
     curveIn γ a b` for small `s > 0`), `windingNumber γ a b ζ = jordanCurveIndex γ a b ζ` for all
     `ζ ∈ metricCompl (pathCarrier γ a b)`, and
  3. for negatively oriented curves (characterized by `jordanSign γ a b = -1` or by the opposite
     normal ray `γ t₀ - s • (I * γ'(t₀))` entering `curveIn γ a b`),
     `windingNumber γ a b ζ = -jordanCurveIndex γ a b ζ` (explaining and repairing the orientation
     omission in `main.tex` lines 2667–2686).

## Source correspondence

- `main.tex` (`arXiv:2502.09784v1`), Section 5:
  - Lemma `\label{oct26l1}` (lines 2290–2394):
    `IsParamJordanCurve.exists_normal_separation_at_smooth`.
  - Lemma `\label{oct26l2}` (lines 2416–2449):
    `IsParamJordanCurve.exists_proper_triangle_and_acuteAngle_lt`.
  - Proposition `\label{oct25p1}` (lines 2667–3090):
    `IsParamJordanCurve.windingNumber_eq_jordanSign_mul_jordanCurveIndex`,
    `IsParamJordanCurve.windingNumber_eq_jordanCurveIndex_of_jordanSign_eq_one`,
    `IsParamJordanCurve.windingNumber_eq_jordanCurveIndex_of_inward_normal`, and
    `IsParamJordanCurve.windingNumber_eq_neg_jordanCurveIndex_of_outward_normal`.

## Formalization notes

- In `main.tex` (`arXiv:2502.09784v1`), Proposition `\label{oct25p1}`
  (lines 2667–2671) asserts `j(γ, ζ) = ind(ζ; γ)` without requiring positive (counterclockwise)
  orientation of `γ`. For a negatively oriented curve such as `t ↦ exp (-t * I)` on `[0, 2π]`,
  `ind(0; γ) = 1` while `j(γ, 0) = -1` (see `Papers/arxiv-2502.09784/Errata.lean` and
  `README.md#formalization-notes`).
  In the proof (lines 2678–2686), after rotating so `Im(γ'(t₀)) = 0`, the proof states "without
  loss of generality" that `(ζ₀, ζ₀ - iδ] ⊂ in(γ)` while simultaneously taking `γ` to run in the
  positive `t`-direction and gluing a clockwise circle `σ` at `z₁ = ζ₀ - iδ`; in fact choosing the
  sign of the inward normal relative to `γ'(t₀)` fixes the orientation of `γ` (the opposite
  orientation reverses the sign of `j(γ, z₁)`).
- In Lemma `\label{oct26l2}` (`main.tex` line 2421), the parameter range is printed as `t ∈ (0, 1)`
  instead of `t ∈ (a, b)` (the proof at line 2432 uses `t ∈ (a, b)`); our formalization states the
  result on `(a, b)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_09784

open Filter Metric Set Topology
open scoped ComplexConjugate

/-! ### 1. Local normal-line separation (`\label{oct26l1}`) -/

section NormalSeparation

private lemma exists_smooth_local_ball {γ : ℝ → ℂ} {a b t₀ : ℝ}
    (ht₀ : IsSmoothParamAt γ a b t₀) :
    ∃ α > 0, a < t₀ - α ∧ t₀ + α < b ∧
      IsBishopDifferentiableOnCompact γ (Icc (t₀ - α) (t₀ + α)) ∧
      (∀ t ∈ Icc (t₀ - α) (t₀ + α),
        IsSmoothParamAt γ a b t ∧
        ‖deriv γ t₀‖ / 2 ≤ ‖deriv γ t‖ ∧
        acuteAngle (deriv γ t) (deriv γ t₀) < Real.pi / 4) := by
  obtain ⟨c, d, hac, hct, htd, hdb, hdiff, hu⟩ := isSmoothParamAt_iff.mp ht₀
  obtain ⟨g, hg⟩ := isBishopDifferentiableOnCompact_iff.mp hdiff
  set u := deriv γ t₀
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hgt₀ : g t₀ = u := hg.eq_deriv_of_mem_Ioo ⟨hct, htd⟩
  have hg_cont : ContinuousAt g t₀ :=
    (hg.continuousOn_deriv t₀ ⟨hct.le, htd.le⟩).continuousAt (Icc_mem_nhds hct htd)
  let ψ : ℝ → ℝ := fun t ↦ |(g t * star u).im| / (‖g t‖ * ‖u‖)
  have hψ_cont : ContinuousAt ψ t₀ :=
    (continuous_abs.continuousAt.comp (Complex.continuous_im.continuousAt.comp
      (hg_cont.mul continuousAt_const))).div (hg_cont.norm.mul continuousAt_const)
      (by rw [hgt₀]; positivity)
  have hψ₀ : ψ t₀ = 0 := by
    dsimp only [ψ]
    rw [hgt₀, Complex.star_def, Complex.mul_conj, Complex.ofReal_im, abs_zero, zero_div]
  have hsin_pi4 : 0 < Real.sin (Real.pi / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hev_all : ∀ᶠ t in 𝓝 t₀,
      t ∈ Ioo c d ∧ ‖u‖ / 2 < ‖g t‖ ∧ ψ t < Real.sin (Real.pi / 4) :=
    Filter.Eventually.and (Ioo_mem_nhds hct htd)
      ((hg_cont.norm.eventually (Ioi_mem_nhds (show ‖u‖ / 2 < ‖g t₀‖ by rw [hgt₀]; linarith))).and
        (hψ_cont.eventually (Iio_mem_nhds (show ψ t₀ < Real.sin (Real.pi / 4) by rwa [hψ₀]))))
  obtain ⟨r₁, hr₁, hr₁_spec⟩ := Metric.eventually_nhds_iff.mp hev_all
  set α : ℝ := min (r₁ / 2) (min (t₀ - c) (d - t₀) / 2)
  have hα_pos : 0 < α :=
    lt_min (half_pos hr₁) (half_pos (lt_min (sub_pos.mpr hct) (sub_pos.mpr htd)))
  have hcα : c < t₀ - α := by
    have h1 : α ≤ min (t₀ - c) (d - t₀) / 2 := min_le_right _ _
    linarith [min_le_left (t₀ - c) (d - t₀)]
  have hdα : t₀ + α < d := by
    have h1 : α ≤ min (t₀ - c) (d - t₀) / 2 := min_le_right _ _
    linarith [min_le_right (t₀ - c) (d - t₀)]
  refine ⟨α, hα_pos, hac.trans_lt hcα, hdα.trans_le hdb,
    (isBishopDifferentiableOnCompact_iff.mpr ⟨g, hg⟩).mono isCompact_Icc
      (Icc_subset_Icc hcα.le hdα.le), fun t ht ↦ ?_⟩
  have hdist : dist t t₀ < r₁ := by
    rw [Real.dist_eq, abs_lt]
    have hle : α ≤ r₁ / 2 := min_le_left _ _
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨ht_Ioo, hb, hc⟩ := hr₁_spec hdist
  have hgt_eq : g t = deriv γ t := hg.eq_deriv_of_mem_Ioo ht_Ioo
  have hnorm_ge : ‖u‖ / 2 ≤ ‖deriv γ t‖ := by rw [← hgt_eq]; exact hb.le
  have hdt_ne : deriv γ t ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨isSmoothParamAt_iff.mpr
      ⟨c, d, hac, ht_Ioo.1, ht_Ioo.2, hdb, isBishopDifferentiableOnCompact_iff.mpr ⟨g, hg⟩,
      hdt_ne⟩, hnorm_ge, ?_⟩
  have hsin_lt : Real.sin (acuteAngle (deriv γ t) u) < Real.sin (Real.pi / 4) := by
    rw [sin_acuteAngle hdt_ne hu, ← hgt_eq]; exact hc
  exact (Real.strictMonoOn_sin.lt_iff_lt
    ⟨by linarith [acuteAngle_nonneg (deriv γ t) u, Real.pi_pos],
      acuteAngle_le_pi_div_two (deriv γ t) u⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).mp hsin_lt

/-- **Lemma `\label{oct26l1}`**: at any smooth parameter `t₀` of a parameterized Jordan curve
`γ : [a, b] → ℂ`, letting `N = normalLineAt γ t₀`, there exists `δ > 0` with
`[t₀ - δ, t₀ + δ] ⊆ (a, b)` such that:
1. for every `t ∈ (a, b)` with `0 < |t - t₀| < δ`, `γ t ∈ metricCompl N` and `t` is a smooth
   parameter (hence `γ t` is a smooth point of `γ`); and
2. every point of `γ '' (t₀ - δ, t₀)` lies on the opposite side of `N` from every point of
   `γ '' (t₀, t₀ + δ)`. -/
theorem IsParamJordanCurve.exists_normal_separation_at_smooth
    {γ : ℝ → ℂ} {a b t₀ : ℝ} (hγ : IsParamJordanCurve γ a b)
    (ht₀ : IsSmoothParamAt γ a b t₀) :
    ∃ δ > 0, a < t₀ - δ ∧ t₀ + δ < b ∧
      (∀ t ∈ Set.Ioo a b, 0 < |t - t₀| → |t - t₀| < δ →
        γ t ∈ metricCompl (normalLineAt γ t₀) ∧
          IsSmoothParamAt γ a b t ∧ IsSmoothPointOf γ a b (γ t)) ∧
      (∀ t₁ ∈ Set.Ioo (t₀ - δ) t₀, ∀ t₂ ∈ Set.Ioo t₀ (t₀ + δ),
        OppositeSidesOfLine (normalLineAt γ t₀) (γ t₁) (γ t₂)) := by
  set ζ₀ := γ t₀
  set u := deriv γ t₀
  set N := normalLineAt γ t₀
  have hu : u ≠ 0 := ht₀.deriv_ne_zero
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hIu : Complex.I * u ≠ 0 := mul_ne_zero Complex.I_ne_zero hu
  have hN_eq : N = lineThrough ζ₀ (Complex.I * u) := normalLineAt_def γ t₀
  have hN_line : IsLine N := ht₀.isLine_normalLineAt
  obtain ⟨α, hα_pos, haα, hαb, hdiff_α, hα_props⟩ := exists_smooth_local_ball ht₀
  obtain ⟨_, _, ρ, hρ_pos, -, -, -, -, z₁, hz₁N, z₂, hz₂N, hopp_z, hz₁_norm, hz₂_norm, hregs⟩ :=
    hγ.exists_normal_crossing ht₀
  have hz₁_ne_ζ₀ : z₁ ≠ ζ₀ := fun h ↦ by rw [h, sub_self, norm_zero] at hz₁_norm; linarith
  have hz₁₂_ne : z₁ ≠ z₂ := fun h ↦ by
    rw [h, tangentLineAt_def, oppositeSidesOfLine_lineThrough_iff hu] at hopp_z
    nlinarith [sq_nonneg ((z₂ - ζ₀) * star u).im]
  have hseg_off : ∀ w ∈ N, w ≠ ζ₀ → ‖w - ζ₀‖ ≤ ‖z₁ - ζ₀‖ →
      w ∈ metricCompl (pathCarrier γ a b) := by
    intro w hwN hw_ne hw_le
    obtain ⟨s₁, hs₁⟩ := mem_lineThrough_iff.mp (normalLineAt_def γ t₀ ▸ hz₁N)
    obtain ⟨s₂, hs₂⟩ := mem_lineThrough_iff.mp (normalLineAt_def γ t₀ ▸ hz₂N)
    obtain ⟨sw, hsw⟩ := mem_lineThrough_iff.mp (hN_eq ▸ hwN)
    have hs₁_norm : |s₁| * ‖u‖ = ‖z₁ - ζ₀‖ := by
      rw [hs₁, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_mul, Complex.norm_I,
        one_mul]
    have hs₂_norm : |s₂| * ‖u‖ = ‖z₁ - ζ₀‖ := by
      rw [hz₁_norm, ← hz₂_norm, hs₂, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        norm_mul, Complex.norm_I, one_mul]
    have hsw_norm : |sw| * ‖u‖ = ‖w - ζ₀‖ := by
      rw [hsw, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_mul, Complex.norm_I,
        one_mul]
    have hsw_ne : sw ≠ 0 := by rintro rfl; simp [hsw] at hw_ne
    have hs₁_pos : 0 < |s₁| := by
      by_contra h0; push Not at h0
      have hs10 : s₁ = 0 := abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))
      have hz1_eq : z₁ = ζ₀ := by simp [hs₁, hs10, ζ₀]
      exact hz₁_ne_ζ₀ hz1_eq
    have hsw_le : |sw| ≤ |s₁| := by nlinarith
    have hs₂_eq : s₂ = -s₁ := by
      have habs : |s₂| = |s₁| := mul_right_cancel₀ hu_pos.ne' (hs₂_norm.trans hs₁_norm.symm)
      have hne : s₂ ≠ s₁ := fun h ↦ hz₁₂_ne (hs₁.trans (h ▸ hs₂.symm))
      exact (abs_eq_abs.mp habs).resolve_left hne
    have hmem_ioc : w ∈ iocSegment ζ₀ z₁ ∨ w ∈ iocSegment ζ₀ z₂ := by
      by_cases hsame : 0 < sw / s₁
      · left
        rw [mem_iocSegment_iff]
        have hle1 : sw / s₁ ≤ 1 := by
          have hab : |sw / s₁| ≤ 1 := by rw [abs_div]; exact (div_le_one hs₁_pos).mpr hsw_le
          rwa [abs_of_pos hsame] at hab
        refine ⟨sw / s₁, ⟨hsame, hle1⟩, ?_⟩
        rw [hs₁, hsw, smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul,
          div_mul_cancel₀ _ (abs_pos.mp hs₁_pos)]
      · right
        have hneg : 0 < sw / s₂ := by
          rw [hs₂_eq, div_neg, neg_pos]
          exact lt_of_le_of_ne (not_lt.mp hsame) (div_ne_zero hsw_ne (abs_pos.mp hs₁_pos))
        have hle1 : sw / s₂ ≤ 1 := by
          have hab : |sw / s₂| ≤ 1 := by
            rw [abs_div, hs₂_eq, abs_neg]; exact (div_le_one hs₁_pos).mpr hsw_le
          rwa [abs_of_pos hneg] at hab
        rw [mem_iocSegment_iff]
        refine ⟨sw / s₂, ⟨hneg, hle1⟩, ?_⟩
        rw [hs₂, hsw, smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul,
          div_mul_cancel₀ _ (by rw [hs₂_eq]; exact neg_ne_zero.mpr (abs_pos.mp hs₁_pos))]
    rcases hregs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hmem_ioc.elim (fun h ↦ (curveIn_def γ a b ▸ h1 h).1)
        (fun h ↦ (curveOut_def γ a b ▸ h2 h).1)
    · exact hmem_ioc.elim (fun h ↦ (curveOut_def γ a b ▸ h1 h).1)
        (fun h ↦ (curveIn_def γ a b ▸ h2 h).1)
  have hε_pos : 0 < ‖z₁ - ζ₀‖ / 3 := by
    have hpos : 0 < ‖z₁ - ζ₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz₁_ne_ζ₀)
    positivity
  have hcont_t₀ : ContinuousAt γ t₀ :=
    (hγ.isParamPath.continuousOn t₀ (Ioo_subset_Icc_self ht₀.mem_Ioo)).continuousAt
      (Icc_mem_nhds ht₀.mem_Ioo.1 ht₀.mem_Ioo.2)
  obtain ⟨r₂, hr₂, hr₂_spec⟩ := Metric.continuousAt_iff.mp hcont_t₀ (‖z₁ - ζ₀‖ / 3) hε_pos
  set δ : ℝ := min (r₂ / 2) α
  have hδ_pos : 0 < δ := lt_min (half_pos hr₂) hα_pos
  have hδ_le_α : δ ≤ α := min_le_right _ _
  have hpart1 : ∀ t ∈ Ioo a b, 0 < |t - t₀| → |t - t₀| < δ →
      γ t ∈ metricCompl N ∧ IsSmoothParamAt γ a b t ∧ IsSmoothPointOf γ a b (γ t) := by
    intro t ht habs_pos habs_lt
    have ht_α : t ∈ Icc (t₀ - α) (t₀ + α) := by
      have h1 := abs_lt.mp habs_lt; exact ⟨by linarith, by linarith⟩
    have hsm : IsSmoothParamAt γ a b t := (hα_props t ht_α).1
    have hγt_ne : γ t ≠ ζ₀ := fun heq ↦
      (abs_pos.mp habs_pos) (sub_eq_zero.mpr (hγ.satisfiesJ1.injOn_Ioo ht ht₀.mem_Ioo heq))
    have hdist_ε : ‖γ t - ζ₀‖ < ‖z₁ - ζ₀‖ / 3 := by
      simpa only [dist_eq_norm] using hr₂_spec (by
        rw [Real.dist_eq]; exact habs_lt.trans_le ((min_le_left _ _).trans (by linarith)))
    have hγt_off_N : γ t ∈ metricCompl N := by
      rw [hN_eq, metricCompl_lineThrough hIu]
      intro hmemN
      have hmc := hseg_off (γ t) (hN_eq ▸ hmemN) hγt_ne (by linarith)
      exact disjoint_left.mp (disjoint_self_metricCompl (pathCarrier γ a b))
        (mem_pathCarrier_of_mem_Icc (Ioo_subset_Icc_self ht)) hmc
    exact ⟨hγt_off_N, hsm, isSmoothPointOf_iff.mpr ⟨t, hsm, rfl⟩⟩
  refine ⟨δ, hδ_pos, by linarith, by linarith, hpart1, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have ht₁_Ioo : t₁ ∈ Ioo a b := ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
  have ht₂_Ioo : t₂ ∈ Ioo a b := ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
  have h1_mc : γ t₁ ∈ metricCompl N :=
    (hpart1 t₁ ht₁_Ioo (abs_pos.mpr (sub_ne_zero.mpr ht₁.2.ne))
      (abs_lt.mpr ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩)).1
  have h2_mc : γ t₂ ∈ metricCompl N :=
    (hpart1 t₂ ht₂_Ioo (abs_pos.mpr (sub_ne_zero.mpr ht₂.1.ne'))
      (abs_lt.mpr ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩)).1
  let g : ℝ → ℝ := fun t ↦ ((γ t - ζ₀) * star (Complex.I * u)).im
  have hg_cont : ContinuousOn g (Icc t₁ t₂) :=
    Complex.continuous_im.comp_continuousOn
      (((hγ.isParamPath.continuousOn.mono
        (Icc_subset_Icc ht₁_Ioo.1.le ht₂_Ioo.2.le)).sub continuousOn_const).mul
        continuousOn_const)
  have hg1_ne : g t₁ ≠ 0 := by
    intro h0; rw [hN_eq, metricCompl_lineThrough hIu] at h1_mc
    exact h1_mc ((mem_lineThrough_iff_im_mul_star_eq_zero hIu).mpr h0)
  have hg2_ne : g t₂ ≠ 0 := by
    intro h0; rw [hN_eq, metricCompl_lineThrough hIu] at h2_mc
    exact h2_mc ((mem_lineThrough_iff_im_mul_star_eq_zero hIu).mpr h0)
  rw [hN_eq, oppositeSidesOfLine_lineThrough_iff hIu]
  by_contra hnot_neg
  have hprod_pos : 0 < g t₁ * g t₂ :=
    lt_of_le_of_ne (not_lt.mp hnot_neg) (mul_ne_zero hg1_ne hg2_ne).symm
  have hgt₀ : g t₀ = 0 := by simp [g, ζ₀]
  have hex_s₁s₂ : ∃ s₁ ∈ Ioo t₁ t₀, ∃ s₂ ∈ Ioo t₀ t₂, g s₁ = g s₂ := by
    rcases mul_pos_iff.mp hprod_pos with ⟨h1p, h2p⟩ | ⟨h1n, h2n⟩
    · set c : ℝ := min (g t₁) (g t₂) / 2
      have hc_pos : 0 < c := half_pos (lt_min h1p h2p)
      have hc_lt1 : c < g t₁ := by dsimp only [c]; linarith [min_le_left (g t₁) (g t₂)]
      have hc_lt2 : c < g t₂ := by dsimp only [c]; linarith [min_le_right (g t₁) (g t₂)]
      obtain ⟨s₁, hs₁, hgs₁⟩ := intermediate_value_Icc' ht₁.2.le
        (hg_cont.mono (Icc_subset_Icc_right ht₂.1.le))
        ⟨by linarith [hgt₀], hc_lt1.le⟩
      obtain ⟨s₂, hs₂, hgs₂⟩ := intermediate_value_Icc ht₂.1.le
        (hg_cont.mono (Icc_subset_Icc_left ht₁.2.le))
        ⟨by linarith [hgt₀], hc_lt2.le⟩
      exact ⟨s₁, ⟨lt_of_le_of_ne hs₁.1 fun h ↦ by linarith [h ▸ hgs₁],
          lt_of_le_of_ne hs₁.2 fun h ↦ by linarith [h ▸ hgs₁]⟩,
        s₂, ⟨lt_of_le_of_ne hs₂.1 fun h ↦ by linarith [h ▸ hgs₂],
          lt_of_le_of_ne hs₂.2 fun h ↦ by linarith [h ▸ hgs₂]⟩, hgs₁.trans hgs₂.symm⟩
    · set c : ℝ := max (g t₁) (g t₂) / 2
      have hc_neg : c < 0 := by dsimp only [c]; linarith [max_lt h1n h2n]
      have hc_gt1 : g t₁ < c := by dsimp only [c]; linarith [le_max_left (g t₁) (g t₂)]
      have hc_gt2 : g t₂ < c := by dsimp only [c]; linarith [le_max_right (g t₁) (g t₂)]
      obtain ⟨s₁, hs₁, hgs₁⟩ := intermediate_value_Icc ht₁.2.le
        (hg_cont.mono (Icc_subset_Icc_right ht₂.1.le))
        ⟨hc_gt1.le, by linarith [hgt₀]⟩
      obtain ⟨s₂, hs₂, hgs₂⟩ := intermediate_value_Icc' ht₂.1.le
        (hg_cont.mono (Icc_subset_Icc_left ht₁.2.le))
        ⟨hc_gt2.le, by linarith [hgt₀]⟩
      exact ⟨s₁, ⟨lt_of_le_of_ne hs₁.1 fun h ↦ by linarith [h ▸ hgs₁],
          lt_of_le_of_ne hs₁.2 fun h ↦ by linarith [h ▸ hgs₁]⟩,
        s₂, ⟨lt_of_le_of_ne hs₂.1 fun h ↦ by linarith [h ▸ hgs₂],
          lt_of_le_of_ne hs₂.2 fun h ↦ by linarith [h ▸ hgs₂]⟩, hgs₁.trans hgs₂.symm⟩
  obtain ⟨s₁, hs₁, s₂, hs₂, hgs_eq⟩ := hex_s₁s₂
  have hs₁₂ : s₁ < s₂ := hs₁.2.trans hs₂.1
  have hsub_α : Icc s₁ s₂ ⊆ Icc (t₀ - α) (t₀ + α) :=
    Icc_subset_Icc (by linarith [ht₁.1, hs₁.1]) (by linarith [ht₂.2, hs₂.2])
  have hγs_ne : γ s₁ ≠ γ s₂ := fun heq ↦
    hs₁₂.ne (hγ.satisfiesJ1.injOn_Ioo
      ⟨ht₁_Ioo.1.trans hs₁.1, hs₁.2.trans ht₀.mem_Ioo.2⟩
      ⟨ht₀.mem_Ioo.1.trans hs₂.1, hs₂.2.trans ht₂_Ioo.2⟩ heq)
  have hdiff_s : IsDiffPath γ s₁ s₂ :=
    isDiffPath_iff.mpr ⟨hs₁₂, hdiff_α.mono isCompact_Icc hsub_α⟩
  obtain ⟨τ, hτ, hang_τ⟩ := hdiff_s.exists_mem_Ioo_acuteAngle_deriv_eq_zero hγs_ne fun t ht ↦
    (hα_props t (hsub_α (Ioo_subset_Icc_self ht))).1.deriv_ne_zero
  have hchord_par : ((γ s₂ - γ s₁) * star (Complex.I * u)).im = 0 := by
    have hsub : (γ s₂ - γ s₁) * star (Complex.I * u) =
        (γ s₂ - ζ₀) * star (Complex.I * u) - (γ s₁ - ζ₀) * star (Complex.I * u) := by ring
    rw [hsub, Complex.sub_im]; change g s₂ - g s₁ = 0; linarith
  have hchord_ang : acuteAngle (γ s₂ - γ s₁) (Complex.I * u) = 0 := by
    have hsin0 : Real.sin (acuteAngle (γ s₂ - γ s₁) (Complex.I * u)) = 0 := by
      rw [sin_acuteAngle (sub_ne_zero.mpr hγs_ne.symm) hIu, hchord_par, abs_zero, zero_div]
    have hnn := acuteAngle_nonneg (γ s₂ - γ s₁) (Complex.I * u)
    have hle := acuteAngle_le_pi_div_two (γ s₂ - γ s₁) (Complex.I * u)
    exact (Real.strictMonoOn_sin.injOn ⟨by linarith [Real.pi_pos], hle⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by simpa using hsin0))
  have hτ_α : τ ∈ Icc (t₀ - α) (t₀ + α) := hsub_α (Ioo_subset_Icc_self hτ)
  have hτ_ne : deriv γ τ ≠ 0 := (hα_props τ hτ_α).1.deriv_ne_zero
  have htri := acuteAngle_triangle (u := deriv γ τ) (v := γ s₂ - γ s₁) (w := Complex.I * u)
    (sub_ne_zero.mpr hγs_ne.symm)
  rw [hang_τ, hchord_ang, add_zero, acuteAngle_mul_I_right hτ_ne hu] at htri
  have hτ_lt : acuteAngle (deriv γ τ) u < Real.pi / 4 := (hα_props τ hτ_α).2.2
  linarith [Real.pi_pos]

end NormalSeparation

/-! ### 2. Proper triangle and acute-angle bound at a smooth point (`\label{oct26l2}`) -/

section SmoothTriangle

/-- Three planar points `p, q, r ∈ ℂ` form the vertices of a **proper triangle** if they are not
collinear, equivalently `q ≠ p` and `r ∉ lineThrough p (q - p)`. -/
def IsProperTriangle (p q r : ℂ) : Prop :=
  q ≠ p ∧ r ∉ lineThrough p (q - p)

theorem isProperTriangle_def (p q r : ℂ) :
    IsProperTriangle p q r = (q ≠ p ∧ r ∉ lineThrough p (q - p)) := by rfl

@[simp, grind =]
theorem isProperTriangle_iff {p q r : ℂ} :
    IsProperTriangle p q r ↔ q ≠ p ∧ r ∉ lineThrough p (q - p) := Iff.rfl

/-- If `p, q, r` form a proper triangle, then `r ≠ p`, `r ≠ q`, and the closed segments
`segment ℝ q p` and `segment ℝ q r` intersect solely at `{q}`. -/
theorem IsProperTriangle.segment_inter_eq_singleton {p q r : ℂ} (h : IsProperTriangle p q r) :
    segment ℝ q p ∩ segment ℝ q r = {q} := by
  ext w
  simp only [mem_inter_iff, mem_singleton_iff]
  refine ⟨fun ⟨hw₁, hw₂⟩ ↦ ?_, fun hw ↦ by
      rw [hw]; exact ⟨left_mem_segment ℝ q p, left_mem_segment ℝ q r⟩⟩
  obtain ⟨s, ⟨hs0, hs1⟩, hws⟩ := segment_eq_image_Icc q p ▸ hw₁
  obtain ⟨t, ⟨ht0, ht1⟩, hwt⟩ := segment_eq_image_Icc q r ▸ hw₂
  dsimp only at hws hwt
  rcases ht0.eq_or_lt with rfl | ht_pos
  · simp [← hwt]
  · exfalso
    have hcomb : t • (r - q) = s • (p - q) := by
      have : t • r - t • q = s • p - s • q := by
        have := congrArg (· - q) (hwt.trans hws.symm)
        rw [sub_smul, one_smul, sub_smul, one_smul] at this
        abel_nf at this ⊢; exact this
      rw [smul_sub, smul_sub]; exact this
    have hr_mem : r ∈ lineThrough p (q - p) := by
      rw [mem_lineThrough_iff]
      refine ⟨1 - s / t, ?_⟩
      have h1 : r - q = (s / t) • (p - q) := by
        rw [div_eq_inv_mul, mul_smul, ← hcomb, inv_smul_smul₀ ht_pos.ne']
      rw [show p + (1 - s / t) • (q - p) = q + (s / t) • (p - q) by
        rw [sub_smul, one_smul, smul_sub, smul_sub]; abel, ← h1]; abel
    exact h.2 hr_mem

/-- **Lemma `\label{oct26l2}`**: at a smooth parameter `t₀` of a parameterized Jordan curve `γ` on
`[a, b]`, for any point `z₁ ∈ normalLineAt γ t₀ \ {γ t₀}` and any `ε ∈ (0, 1)`, there exists
`δ > 0` such that whenever `t ∈ (a, b)` and `0 < |t - t₀| < δ`:
1. `γ t₀`, `z₁`, and `γ t` are the vertices of a proper triangle (`IsProperTriangle`);
2. `segment ℝ z₁ (γ t₀) ∩ segment ℝ z₁ (γ t) = {z₁}`; and
3. `acuteAngle (γ t₀ - z₁) (γ t - z₁) < Real.arcsin ε`. -/
theorem IsParamJordanCurve.exists_proper_triangle_and_acuteAngle_lt
    {γ : ℝ → ℂ} {a b t₀ ε : ℝ} {z₁ : ℂ} (hγ : IsParamJordanCurve γ a b)
    (ht₀ : IsSmoothParamAt γ a b t₀) (hz₁N : z₁ ∈ normalLineAt γ t₀) (hz₁_ne : z₁ ≠ γ t₀)
    (hε : ε ∈ Set.Ioo 0 1) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo a b, 0 < |t - t₀| → |t - t₀| < δ →
      IsProperTriangle (γ t₀) z₁ (γ t) ∧
        segment ℝ z₁ (γ t₀) ∩ segment ℝ z₁ (γ t) = {z₁} ∧
        acuteAngle (γ t₀ - z₁) (γ t - z₁) < Real.arcsin ε := by
  set ζ₀ := γ t₀
  set N := normalLineAt γ t₀
  have hN_eq : N = lineThrough ζ₀ (Complex.I * deriv γ t₀) := normalLineAt_def γ t₀
  have hdist_pos : 0 < ‖ζ₀ - z₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz₁_ne.symm)
  have hdist_pos' : 0 < ‖z₁ - ζ₀‖ := by rwa [norm_sub_rev]
  have hr_pos : 0 < ε * ‖ζ₀ - z₁‖ := mul_pos hε.1 hdist_pos
  have hr_lt : ε * ‖ζ₀ - z₁‖ < ‖z₁ - ζ₀‖ := by
    rw [norm_sub_rev]; nlinarith [hε.2, hdist_pos']
  obtain ⟨δ₁, hδ₁, -, -, hsep, -⟩ := hγ.exists_normal_separation_at_smooth ht₀
  have hcont_t₀ : ContinuousAt γ t₀ :=
    (hγ.isParamPath.continuousOn t₀ (Ioo_subset_Icc_self ht₀.mem_Ioo)).continuousAt
      (Icc_mem_nhds ht₀.mem_Ioo.1 ht₀.mem_Ioo.2)
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.continuousAt_iff.mp hcont_t₀ (ε * ‖ζ₀ - z₁‖) hr_pos
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht habs_pos habs_lt ↦ ?_⟩
  have hγt_mc : γ t ∈ metricCompl N :=
    (hsep t ht habs_pos (habs_lt.trans_le (min_le_left _ _))).1
  have hγt_ball : ‖γ t - ζ₀‖ < ε * ‖ζ₀ - z₁‖ := by
    simpa only [dist_eq_norm] using hδ₂_spec (by
      rw [Real.dist_eq]; exact habs_lt.trans_le (min_le_right _ _))
  have hline_eq : lineThrough ζ₀ (z₁ - ζ₀) = N := by
    obtain ⟨s, hs⟩ := mem_lineThrough_iff.mp (hN_eq ▸ hz₁N)
    have hs_ne : s ≠ 0 := by rintro rfl; simp [hs] at hz₁_ne
    rw [hN_eq, show z₁ - ζ₀ = s • (Complex.I * deriv γ t₀) by rw [hs]; abel,
      lineThrough_smul ζ₀ _ hs_ne]
  have htri : IsProperTriangle ζ₀ z₁ (γ t) := by
    refine ⟨hz₁_ne, fun hmem ↦ ?_⟩
    rw [hline_eq] at hmem
    exact disjoint_left.mp (disjoint_self_metricCompl N) hmem hγt_mc
  have hang : acuteAngle (ζ₀ - z₁) (γ t - z₁) < Real.arcsin ε := by
    have hlt := acuteAngle_lt_arcsin_of_norm_sub_lt hr_pos hr_lt hγt_ball
    rwa [mul_div_cancel_right₀ ε hdist_pos.ne'] at hlt
  exact ⟨htri, htri.segment_inter_eq_singleton, hang⟩

end SmoothTriangle

/-! ### 3. Winding number and Jordan curve index (`\label{oct25p1}`) -/

section WindingAndIndex

/-- **Proposition `\label{oct25p1}` (general signed form)**: for every piecewise differentiable
Jordan curve `γ : [a, b] → ℂ` and every `ζ ∈ metricCompl (pathCarrier γ a b)`,
`windingNumber γ a b ζ = (jordanSign γ a b : ℂ) * jordanCurveIndex γ a b ζ`,
where `jordanSign γ a b ∈ {1, -1}` is the orientation sign of `γ`. -/
theorem IsParamJordanCurve.windingNumber_eq_jordanSign_mul_jordanCurveIndex
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsParamJordanCurve γ a b) (hpw : IsPiecewiseDiffPath γ a b)
    {ζ : ℂ} (hζ : ζ ∈ metricCompl (pathCarrier γ a b)) :
    TauCeti.Contour.windingNumber γ a b ζ =
      (TauCeti.Contour.jordanSign γ a b : ℂ) * (jordanCurveIndex γ a b ζ : ℂ) := by
  have hmem_union : ζ ∈ curveIn γ a b ∪ curveOut γ a b := by
    rwa [curveIn_union_curveOut]
  rcases hmem_union with hIn | hOut
  · have hidx : jordanCurveIndex γ a b ζ = 1 := (curveIn_def γ a b ▸ hIn).2
    have hmem : ζ ∈ TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b) := by
      have hIn' : ζ ∈ TauCeti.jordanInside (pathCarrier γ a b) :=
        curveIn_eq_jordanInside γ a b ▸ hIn
      rw [TauCeti.mem_jordanInside_iff, hγ.isParamPath.pathCarrier_eq_image,
        ← uIcc_of_le hγ.isParamPath.lt.le] at hIn'
      exact hIn'
    rw [hidx, Nat.cast_one, mul_one]
    exact hpw.absolutelyContinuousOnInterval.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff
      hγ.isParamPath.lt hγ.eq_endpoints hγ.injOn_Ico hmem
  · have hidx : jordanCurveIndex γ a b ζ = 0 := (curveOut_def γ a b ▸ hOut).2
    rw [hidx, Nat.cast_zero, mul_zero]
    exact hγ.windingNumber_eq_zero_of_mem_curveOut hpw hOut

/-- For every piecewise differentiable Jordan curve `γ : [a, b] → ℂ`, the orientation sign
`TauCeti.Contour.jordanSign γ a b` is either `1` or `-1`. -/
theorem IsParamJordanCurve.jordanSign_eq_one_or_neg_one
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsParamJordanCurve γ a b) (hpw : IsPiecewiseDiffPath γ a b) :
    TauCeti.Contour.jordanSign γ a b = 1 ∨ TauCeti.Contour.jordanSign γ a b = -1 :=
  hpw.absolutelyContinuousOnInterval.jordanSign_eq_one_or_neg_one
    hγ.isParamPath.lt hγ.eq_endpoints hγ.injOn_Ico

/-- **Proposition `\label{oct25p1}` (norm form, orientation-independent)**: for every piecewise
differentiable Jordan curve `γ : [a, b] → ℂ` and `ζ ∈ metricCompl (pathCarrier γ a b)`,
`‖windingNumber γ a b ζ‖ = jordanCurveIndex γ a b ζ`. -/
theorem IsParamJordanCurve.norm_windingNumber_eq_jordanCurveIndex
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsParamJordanCurve γ a b) (hpw : IsPiecewiseDiffPath γ a b)
    {ζ : ℂ} (hζ : ζ ∈ metricCompl (pathCarrier γ a b)) :
    ‖TauCeti.Contour.windingNumber γ a b ζ‖ = (jordanCurveIndex γ a b ζ : ℝ) := by
  rw [hγ.windingNumber_eq_jordanSign_mul_jordanCurveIndex hpw hζ, norm_mul,
    Complex.norm_intCast, Complex.norm_natCast]
  have habs : |(TauCeti.Contour.jordanSign γ a b : ℝ)| = 1 := by
    rcases hγ.jordanSign_eq_one_or_neg_one hpw with h | h <;> simp [h]
  rw [habs, one_mul]

/-- **Proposition `\label{oct25p1}` (positively oriented form)**: if `γ : [a, b] → ℂ` is a
positively oriented (`TauCeti.Contour.jordanSign γ a b = 1`) piecewise differentiable Jordan curve,
then `windingNumber γ a b ζ = jordanCurveIndex γ a b ζ` for all
`ζ ∈ metricCompl (pathCarrier γ a b)`. -/
theorem IsParamJordanCurve.windingNumber_eq_jordanCurveIndex_of_jordanSign_eq_one
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsParamJordanCurve γ a b) (hpw : IsPiecewiseDiffPath γ a b)
    (hpos : TauCeti.Contour.jordanSign γ a b = 1)
    {ζ : ℂ} (hζ : ζ ∈ metricCompl (pathCarrier γ a b)) :
    TauCeti.Contour.windingNumber γ a b ζ = (jordanCurveIndex γ a b ζ : ℂ) := by
  rw [hγ.windingNumber_eq_jordanSign_mul_jordanCurveIndex hpw hζ, hpos, Int.cast_one, one_mul]

/-- **Proposition `\label{oct25p1}` (negatively oriented form)**: if `γ : [a, b] → ℂ` is a
negatively oriented (`TauCeti.Contour.jordanSign γ a b = -1`) piecewise differentiable Jordan
curve, then `windingNumber γ a b ζ = -(jordanCurveIndex γ a b ζ : ℂ)` for all
`ζ ∈ metricCompl (pathCarrier γ a b)`. -/
theorem IsParamJordanCurve.windingNumber_eq_neg_jordanCurveIndex_of_jordanSign_eq_neg_one
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsParamJordanCurve γ a b) (hpw : IsPiecewiseDiffPath γ a b)
    (hneg : TauCeti.Contour.jordanSign γ a b = -1)
    {ζ : ℂ} (hζ : ζ ∈ metricCompl (pathCarrier γ a b)) :
    TauCeti.Contour.windingNumber γ a b ζ = -(jordanCurveIndex γ a b ζ : ℂ) := by
  rw [hγ.windingNumber_eq_jordanSign_mul_jordanCurveIndex hpw hζ, hneg, Int.cast_neg,
    Int.cast_one, neg_one_mul]

/-- **Local orientation criterion at a smooth point**: for a piecewise differentiable Jordan curve
`γ : [a, b] → ℂ` and a smooth parameter `t₀ ∈ (a, b)`, `jordanSign γ a b = 1` if and only if
the left-hand normal ray `γ t₀ + s • (I * deriv γ t₀)` eventually enters `curveIn γ a b` for
small `s > 0`. -/
theorem IsParamJordanCurve.jordanSign_eq_one_iff_inward_normal
    {γ : ℝ → ℂ} {a b t₀ : ℝ} (hγ : IsParamJordanCurve γ a b) (hpw : IsPiecewiseDiffPath γ a b)
    (ht₀ : IsSmoothParamAt γ a b t₀) :
    TauCeti.Contour.jordanSign γ a b = 1 ↔
      ∃ δ : ℝ, 0 < δ ∧ iocSegment (γ t₀) (γ t₀ + δ • (Complex.I * deriv γ t₀)) ⊆ curveIn γ a b := by
  have hmem_eq : ∀ z, z ∈ TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b) ↔
      z ∈ curveIn γ a b := fun z ↦ by
    rw [curveIn_eq_jordanInside, TauCeti.mem_jordanInside_iff,
      hγ.isParamPath.pathCarrier_eq_image, uIcc_of_le hγ.isParamPath.lt.le, Set.mem_sdiff]
  have hiff :=
    hpw.absolutelyContinuousOnInterval.jordanSign_eq_one_iff_eventually_mem_filledHull_sdiff
      hγ.eq_endpoints hγ.injOn_Ico ht₀.mem_Ioo ht₀.hasDerivAt ht₀.deriv_ne_zero
  rw [hiff]
  constructor
  · intro hev
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
    obtain ⟨ε, hε, hspec⟩ := hev
    refine ⟨ε / 2, half_pos hε, fun z hz ↦ ?_⟩
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := mem_iocSegment_iff.mp hz
    have hpt : (1 - t) • γ t₀ + t • (γ t₀ + (ε / 2) • (Complex.I * deriv γ t₀)) =
        γ t₀ + (t * (ε / 2)) • (Complex.I * deriv γ t₀) := by
      rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul]
    rw [hpt, ← hmem_eq]
    have hs_pos : 0 < t * (ε / 2) := mul_pos ht0 (half_pos hε)
    have hs_ball : t * (ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]; nlinarith
    have hres := hspec ⟨hs_ball, hs_pos⟩
    simpa only [Set.mem_ofPred_eq, Complex.real_smul, mul_assoc] using hres
  · rintro ⟨δ, hδ, hsub⟩
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
    refine ⟨δ, hδ, fun s ⟨hs_ball, hs_pos⟩ ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos] at hs_ball
    have hmem : γ t₀ + s • (Complex.I * deriv γ t₀) ∈
        iocSegment (γ t₀) (γ t₀ + δ • (Complex.I * deriv γ t₀)) := by
      rw [mem_iocSegment_iff]
      refine ⟨s / δ, ⟨div_pos hs_pos hδ, (div_le_one hδ).mpr hs_ball.le⟩, ?_⟩
      rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul,
        div_mul_cancel₀ _ hδ.ne']
    have hres := (hmem_eq _).mpr (hsub hmem)
    simpa only [Set.mem_ofPred_eq, Complex.real_smul, mul_assoc] using hres

/-- **Proposition `\label{oct25p1}` (repaired with Bridges' inward-normal orientation)**: if
`γ : [a, b] → ℂ` is a piecewise differentiable Jordan curve admitting a smooth parameter `t₀` whose
left-hand normal segment `(γ t₀, γ t₀ + δ • (I * γ'(t₀))]` lies in `curveIn γ a b` for some
`δ > 0`, then `windingNumber γ a b ζ = jordanCurveIndex γ a b ζ` for all
`ζ ∈ metricCompl (pathCarrier γ a b)`. -/
theorem IsParamJordanCurve.windingNumber_eq_jordanCurveIndex_of_inward_normal
    {γ : ℝ → ℂ} {a b t₀ δ : ℝ} (hγ : IsParamJordanCurve γ a b) (hpw : IsPiecewiseDiffPath γ a b)
    (ht₀ : IsSmoothParamAt γ a b t₀) (hδ : 0 < δ)
    (hin : iocSegment (γ t₀) (γ t₀ + δ • (Complex.I * deriv γ t₀)) ⊆ curveIn γ a b)
    {ζ : ℂ} (hζ : ζ ∈ metricCompl (pathCarrier γ a b)) :
    TauCeti.Contour.windingNumber γ a b ζ = (jordanCurveIndex γ a b ζ : ℂ) :=
  hγ.windingNumber_eq_jordanCurveIndex_of_jordanSign_eq_one hpw
    ((hγ.jordanSign_eq_one_iff_inward_normal hpw ht₀).mpr ⟨δ, hδ, hin⟩) hζ

/-- **Proposition `\label{oct25p1}` (opposite local normal orientation)**: if at a smooth parameter
`t₀` of a piecewise differentiable Jordan curve `γ` the right-hand normal segment
`(γ t₀, γ t₀ - δ • (I * γ'(t₀))]` lies in `curveIn γ a b` for some `δ > 0`, then
`windingNumber γ a b ζ = -(jordanCurveIndex γ a b ζ : ℂ)` for all
`ζ ∈ metricCompl (pathCarrier γ a b)`. -/
theorem IsParamJordanCurve.windingNumber_eq_neg_jordanCurveIndex_of_outward_normal
    {γ : ℝ → ℂ} {a b t₀ δ : ℝ} (hγ : IsParamJordanCurve γ a b) (hpw : IsPiecewiseDiffPath γ a b)
    (ht₀ : IsSmoothParamAt γ a b t₀) (hδ : 0 < δ)
    (hout : iocSegment (γ t₀) (γ t₀ - δ • (Complex.I * deriv γ t₀)) ⊆ curveIn γ a b)
    {ζ : ℂ} (hζ : ζ ∈ metricCompl (pathCarrier γ a b)) :
    TauCeti.Contour.windingNumber γ a b ζ = -(jordanCurveIndex γ a b ζ : ℂ) := by
  have hneg : TauCeti.Contour.jordanSign γ a b = -1 := by
    rcases hγ.jordanSign_eq_one_or_neg_one hpw with hpos | hneg
    · exfalso
      obtain ⟨δ₁, hδ₁, hin⟩ := (hγ.jordanSign_eq_one_iff_inward_normal hpw ht₀).mp hpos
      have hIu : Complex.I * deriv γ t₀ ≠ 0 := mul_ne_zero Complex.I_ne_zero ht₀.deriv_ne_zero
      obtain ⟨_, _, hr, hhr, -, -, -, -, -, hflip⟩ :=
        hγ.exists_cone_crossing ht₀ (θ := Real.pi / 4) ⟨by positivity, by linarith [Real.pi_pos]⟩
      set s : ℝ := min (min δ δ₁) (hr / (2 * ‖deriv γ t₀‖))
      have hu_pos : 0 < ‖deriv γ t₀‖ := norm_pos_iff.mpr ht₀.deriv_ne_zero
      have hs_pos : 0 < s := lt_min (lt_min hδ hδ₁) (by positivity)
      let p₁ : ℂ := γ t₀ + s • (Complex.I * deriv γ t₀)
      let p₂ : ℂ := γ t₀ - s • (Complex.I * deriv γ t₀)
      have hp₁_in : p₁ ∈ curveIn γ a b := hin (by
        rw [mem_iocSegment_iff]
        refine ⟨s / δ₁, ⟨div_pos hs_pos hδ₁,
          (div_le_one hδ₁).mpr ((min_le_left _ _).trans (min_le_right _ _))⟩, ?_⟩
        dsimp only [p₁]
        rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul,
          div_mul_cancel₀ _ hδ₁.ne'])
      have hp₂_in : p₂ ∈ curveIn γ a b := hout (by
        rw [mem_iocSegment_iff]
        refine ⟨s / δ, ⟨div_pos hs_pos hδ,
          (div_le_one hδ).mpr ((min_le_left _ _).trans (min_le_left _ _))⟩, ?_⟩
        dsimp only [p₂]
        rw [smul_sub, ← add_sub_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul,
          div_mul_cancel₀ _ hδ.ne'])
      have hs_mul_le : s * ‖deriv γ t₀‖ ≤ hr := by
        have hs_le : s ≤ hr / (2 * ‖deriv γ t₀‖) := min_le_right _ _
        have hmul : s * (2 * ‖deriv γ t₀‖) ≤ hr := (le_div_iff₀ (by positivity)).mp hs_le
        nlinarith
      have hp₁_cone : p₁ ∈ interior (axisCone (γ t₀) (deriv γ t₀) (Real.pi / 4)) ∩
          Metric.closedBall (γ t₀) hr := by
        refine ⟨mem_interior_axisCone_of_mem_normal ht₀.deriv_ne_zero
            ⟨by positivity, by linarith [Real.pi_pos]⟩ (add_smul_mem_lineThrough _ _ _)
            (by dsimp only [p₁]; simp [hs_pos.ne', hIu]), ?_⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        dsimp only [p₁]
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le, norm_mul,
          Complex.norm_I, one_mul]
        exact hs_mul_le
      have hp₂_cone : p₂ ∈ interior (axisCone (γ t₀) (deriv γ t₀) (Real.pi / 4)) ∩
          Metric.closedBall (γ t₀) hr := by
        have hp₂_eq : p₂ = γ t₀ + (-s) • (Complex.I * deriv γ t₀) := by
          dsimp only [p₂]; rw [neg_smul, sub_eq_add_neg]
        refine ⟨mem_interior_axisCone_of_mem_normal ht₀.deriv_ne_zero
            ⟨by positivity, by linarith [Real.pi_pos]⟩
            (hp₂_eq ▸ add_smul_mem_lineThrough _ _ _)
            (by rw [hp₂_eq]; simp [hs_pos.ne', hIu]), ?_⟩
        rw [Metric.mem_closedBall, dist_eq_norm, hp₂_eq, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_neg, abs_of_pos hs_pos, norm_mul, Complex.norm_I, one_mul]
        exact hs_mul_le
      have hopp_p : OppositeSidesOfLine (tangentLineAt γ t₀) p₁ p₂ := by
        rw [tangentLineAt_def, oppositeSidesOfLine_lineThrough_iff ht₀.deriv_ne_zero]
        have h1 : ((p₁ - γ t₀) * star (deriv γ t₀)).im = s * ‖deriv γ t₀‖ ^ 2 := by
          dsimp only [p₁]
          rw [add_sub_cancel_left, smul_mul_assoc, mul_assoc, Complex.star_def, Complex.mul_conj,
            Complex.normSq_eq_norm_sq, Complex.smul_im, smul_eq_mul, Complex.I_mul_im,
            Complex.ofReal_re]
        have h2 : ((p₂ - γ t₀) * star (deriv γ t₀)).im = -(s * ‖deriv γ t₀‖ ^ 2) := by
          dsimp only [p₂]
          rw [sub_sub_cancel_left, neg_mul, smul_mul_assoc, mul_assoc, Complex.star_def,
            Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.neg_im, Complex.smul_im,
            smul_eq_mul, Complex.I_mul_im, Complex.ofReal_re]
        rw [h1, h2]
        nlinarith [mul_pos hs_pos (sq_pos_of_pos hu_pos)]
      have hflip_eq := hflip p₁ hp₁_cone p₂ hp₂_cone hopp_p
      rw [curveIn_def] at hp₁_in hp₂_in
      rw [hp₁_in.2, hp₂_in.2] at hflip_eq
      omega
    · exact hneg
  exact hγ.windingNumber_eq_neg_jordanCurveIndex_of_jordanSign_eq_neg_one hpw hneg hζ

end WindingAndIndex

end Papers.arxiv_2502_09784

end

end
