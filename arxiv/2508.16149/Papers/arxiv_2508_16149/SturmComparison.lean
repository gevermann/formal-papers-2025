module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongmin Lee, Sungkyu Jung, "General
   M-estimators of location on Riemannian manifolds: existence and uniqueness",
   arXiv:2508.16149, https://arxiv.org/abs/2508.16149, DOI:
   https://doi.org/10.1016/j.spl.2026.110670. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.HessianComparison

/-!
# 1D Sturm–Liouville ODE Comparison and Radial Distance Potential Estimates

Formalizes in Lean with standard axioms the 1D Sturm–Liouville differential inequality comparison
principles (`w'' + b w ≥ 0` on `[0, L]` with initial or two-point boundary conditions) and
monotonicity/derivative identities for the constant-curvature radial distance potential used in
Toponogov hinge comparison and geodesic convexity in Jongmin Lee and Sungkyu Jung, *General
M-estimators of location on Riemannian manifolds: existence and uniqueness* (`arXiv:2508.16149`).

## Main declarations

- `Papers.arxiv_2508_16149.sturm_comparison_nonneg`,
  `Papers.arxiv_2508_16149.sturm_comparison_nonneg_of_deriv_zero`,
  `Papers.arxiv_2508_16149.sturm_two_point_nonneg`:
  1D Sturm–Liouville comparison principles for `w'' + b w ≥ 0` (and `≤ 0`) on `[0, L]`.
- `Papers.arxiv_2508_16149.radialDistancePotentialDeriv_pos_of_lt_pi_div_sqrt`,
  `Papers.arxiv_2508_16149.radialDistancePotential_lt_of_lt_pi_div_sqrt`,
  `Papers.arxiv_2508_16149.radialDistancePotentialSecondDeriv_eq_of_lt_pi_div_sqrt`:
  positivity, strict monotonicity, and second-derivative cotangent identity for the model radial
  distance potential.

## Source correspondence

Corresponds to `main.tex`:
- Section 3, Lemma 2 (`\label{lem:contain:ball}`, Step 2) and Theorem 2:
  1D Sturm–Liouville comparison foundation for Toponogov hinge and ball convexity estimates.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_16149

open Filter Function Set TauCeti TauCeti.Manifold Topology
open scoped Topology

noncomputable section

section SturmComparison

theorem contDiffOn_deriv_Ioo_of_Icc {L : ℝ} {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Icc 0 L)) :
    ContDiffOn ℝ 1 (deriv w) (Ioo 0 L) ∧ ContinuousOn (deriv (deriv w)) (Ioo 0 L) := by
  have hw'_c1 : ContDiffOn ℝ 1 (deriv w) (Ioo 0 L) :=
    ((hw.mono Ioo_subset_Icc_self).derivWithin (m := 1) (n := 2)
      isOpen_Ioo.uniqueDiffOn le_rfl).congr fun _ hs ↦
        (derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hs)).symm
  exact ⟨hw'_c1, ((hw'_c1.derivWithin (m := 0) (n := 1) isOpen_Ioo.uniqueDiffOn le_rfl).congr
    fun _ hs ↦ (derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hs)).symm).continuousOn⟩

theorem hasDerivAt_of_contDiffOn_Ioo {L : ℝ} {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Icc 0 L)) {t : ℝ} (ht : t ∈ Ioo 0 L) :
    HasDerivAt w (deriv w t) t := by
  have hd := (((hw.mono Ioo_subset_Icc_self).differentiableOn two_ne_zero t
    ht).hasDerivWithinAt).hasDerivAt (isOpen_Ioo.mem_nhds ht)
  rwa [derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)] at hd

theorem hasDerivAt_deriv_of_contDiffOn_Ioo {L : ℝ} {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Icc 0 L)) {t : ℝ} (ht : t ∈ Ioo 0 L) :
    HasDerivAt (deriv w) (deriv (deriv w) t) t := by
  have hd := (((contDiffOn_deriv_Ioo_of_Icc hw).1.differentiableOn one_ne_zero t
    ht).hasDerivWithinAt).hasDerivAt (isOpen_Ioo.mem_nhds ht)
  rwa [derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)] at hd

/-- Wronskian `w'(s) S_b(s) - w(s) C_b(s)` used in 1D Sturm–Liouville comparison. -/
private def wronskianCurvature (b L : ℝ) (w : ℝ → ℝ) (s : ℝ) : ℝ :=
  derivWithin w (Icc 0 L) s * curvatureSine b s - w s * curvatureCosine b s

private theorem continuousOn_wronskianCurvature {b L : ℝ} (hL : 0 < L) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Icc 0 L)) :
    ContinuousOn (wronskianCurvature b L w) (Icc 0 L) :=
  ((hw.derivWithin (m := 1) (n := 2) (uniqueDiffOn_Icc hL) le_rfl).continuousOn.mul
    (contDiff_curvatureSine b).continuous.continuousOn).sub
    (hw.continuousOn.mul (contDiff_curvatureCosine b).continuous.continuousOn)

private theorem hasDerivAt_wronskianCurvature {b L : ℝ} {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Icc 0 L)) {t : ℝ} (ht : t ∈ Ioo 0 L) :
    HasDerivAt (wronskianCurvature b L w)
      ((deriv (deriv w) t + b * w t) * curvatureSine b t) t := by
  have h1 := (hasDerivAt_deriv_of_contDiffOn_Ioo hw ht).mul (hasDerivAt_curvatureSine b t)
  have h2 := (hasDerivAt_of_contDiffOn_Ioo hw ht).mul (hasDerivAt_curvatureCosine b t)
  refine ((h1.sub h2).congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  simp only [Pi.sub_apply, Pi.mul_apply, wronskianCurvature,
    derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]

private theorem hasDerivAt_div_curvatureSine {b L : ℝ}
    (hbound : 0 < b → L < Real.pi / Real.sqrt b) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Icc 0 L)) {t : ℝ} (ht : t ∈ Ioo 0 L) :
    HasDerivAt (fun s : ℝ ↦ w s / curvatureSine b s)
      (wronskianCurvature b L w t / curvatureSine b t ^ 2) t :=
  (((hw.differentiableOn two_ne_zero t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)).div (hasDerivAt_curvatureSine b t)
    (curvatureSine_pos ht.1 fun hb ↦ ht.2.trans (hbound hb)).ne'

private theorem tendsto_div_curvatureSine_nhdsGT_zero {b L : ℝ} (hL : 0 < L) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Icc 0 L)) (hw0 : w 0 = 0)
    (hw'0 : derivWithin w (Icc 0 L) 0 = 0) :
    Tendsto (fun t : ℝ ↦ w t / curvatureSine b t) (𝓝[>] 0) (𝓝 0) := by
  have hw_slope : Tendsto (fun t : ℝ ↦ t⁻¹ • w t) (𝓝[>] 0) (𝓝 0) := by
    have hd : HasDerivWithinAt w 0 (Icc 0 L) 0 := by
      have hd0 := (hw.differentiableOn two_ne_zero 0 (left_mem_Icc.mpr hL.le)).hasDerivWithinAt
      rwa [hw'0] at hd0
    rw [hasDerivWithinAt_iff_tendsto_slope] at hd
    refine (hd.mono_left (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hL)
      fun t ht ↦ ⟨Ioo_subset_Icc_self ht, ht.1.ne'⟩))).congr'
      (Filter.mem_of_superset self_mem_nhdsWithin fun t _ ↦ by
        simp [slope, vsub_eq_sub, hw0, smul_eq_mul])
  have hdiv := hw_slope.div ((tendsto_curvatureSine_div_zero b).mono_left
    (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)) one_ne_zero
  rw [zero_div] at hdiv
  refine hdiv.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
  change (t⁻¹ • w t) / (curvatureSine b t / t) = w t / curvatureSine b t
  simp only [smul_eq_mul]; field_simp [ht.ne']

/-- **1D Sturm–Liouville ODE comparison (`w'' + b w ≥ 0`).** If `0 < L`, `0 < b → L < π / √b`,
`w` is `C²` on `[0, L]` with `w(0) = 0`, `derivWithin w [0, L] 0 = 0`, and
`0 ≤ w''(t) + b w(t)` on `(0, L)`, then `0 ≤ w(t)` for all `t ∈ [0, L]`. -/
theorem sturm_comparison_nonneg {b L : ℝ} (hL : 0 < L)
    (hbound : 0 < b → L < Real.pi / Real.sqrt b) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Icc 0 L)) (hw0 : w 0 = 0)
    (hw'0 : derivWithin w (Icc 0 L) 0 = 0)
    (hode : ∀ t ∈ Ioo 0 L, 0 ≤ deriv (deriv w) t + b * w t) :
    ∀ t ∈ Icc 0 L, 0 ≤ w t := by
  let g : ℝ → ℝ := wronskianCurvature b L w
  have hg0 : g 0 = 0 := by simp [g, wronskianCurvature, hw0, hw'0]
  have hg_mono : MonotoneOn g (Icc 0 L) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 L) (continuousOn_wronskianCurvature hL hw)
      (fun t ht ↦ ?_) fun t ht ↦ ?_
    · rw [interior_Icc] at ht
      exact (hasDerivAt_wronskianCurvature hw ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht; rw [(hasDerivAt_wronskianCurvature hw ht).deriv]
      exact mul_nonneg (hode t ht) (curvatureSine_pos ht.1 fun hb ↦ ht.2.trans (hbound hb)).le
  have hg_nonneg : ∀ t ∈ Icc 0 L, 0 ≤ g t := fun t ht ↦ by
    rw [← hg0]; exact hg_mono (left_mem_Icc.mpr hL.le) ht ht.1
  let h : ℝ → ℝ := fun s ↦ w s / curvatureSine b s
  have hs_pos : ∀ t ∈ Ioc 0 L, 0 < curvatureSine b t := fun t ht ↦
    curvatureSine_pos ht.1 fun hb ↦ ht.2.trans_lt (hbound hb)
  have hh_tend : Tendsto h (𝓝[>] 0) (𝓝 0) :=
    tendsto_div_curvatureSine_nhdsGT_zero hL hw hw0 hw'0
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · exact hw0.ge
  · have hh_nonneg : 0 ≤ h t := by
      refine le_of_tendsto_of_tendsto hh_tend tendsto_const_nhds
        (Filter.mem_of_superset (Ioo_mem_nhdsGT ht_pos) fun ε hε ↦ ?_)
      have hsub : Icc ε t ⊆ Icc 0 L := Icc_subset_Icc hε.1.le ht.2
      have hmono_ε : MonotoneOn h (Icc ε t) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc ε t)
          ((hw.continuousOn.mono hsub).div
            ((contDiff_curvatureSine b).continuous.continuousOn.mono hsub)
            fun s hs ↦ (hs_pos s ⟨hε.1.trans_le hs.1, hs.2.trans ht.2⟩).ne')
          (fun s hs ↦ ?_) fun s hs ↦ ?_
        · rw [interior_Icc] at hs
          exact (hasDerivAt_div_curvatureSine hbound hw
            ⟨hε.1.trans hs.1, hs.2.trans_le ht.2⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Icc] at hs
          have hs_mem : s ∈ Ioo 0 L := ⟨hε.1.trans hs.1, hs.2.trans_le ht.2⟩
          rw [(hasDerivAt_div_curvatureSine hbound hw hs_mem).deriv]
          exact div_nonneg (hg_nonneg s (Ioo_subset_Icc_self hs_mem)) (sq_nonneg _)
      exact hmono_ε (left_mem_Icc.mpr hε.2.le) (right_mem_Icc.mpr hε.2.le) hε.2.le
    have hmul := mul_nonneg hh_nonneg (hs_pos t ⟨ht_pos, ht.2⟩).le
    rwa [div_mul_cancel₀ _ (hs_pos t ⟨ht_pos, ht.2⟩).ne'] at hmul

/-- Convenience form of `sturm_comparison_nonneg` when `w` is differentiable at `0` with
`deriv w 0 = 0`. -/
theorem sturm_comparison_nonneg_of_deriv_zero {b L : ℝ} (hL : 0 < L)
    (hbound : 0 < b → L < Real.pi / Real.sqrt b) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Icc 0 L)) (hw0 : w 0 = 0)
    (hw_diff0 : DifferentiableAt ℝ w 0) (hw'0 : deriv w 0 = 0)
    (hode : ∀ t ∈ Ioo 0 L, 0 ≤ deriv (deriv w) t + b * w t) :
    ∀ t ∈ Icc 0 L, 0 ≤ w t := by
  refine sturm_comparison_nonneg hL hbound hw hw0 ?_ hode
  rw [(hw_diff0.hasDerivAt.hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Icc hL 0 (left_mem_Icc.mpr hL.le)), hw'0]

/-- Two-point Sturm comparison on `[0, L]`: if `0 < L`, `0 < b → L < π / √b`, `w` is `C²` on
`[0, L]` with `w 0 = 0`, `w L = 0`, and `deriv (deriv w) t + b * w t ≤ 0` on `(0, L)`, then
`0 ≤ w t` for all `t ∈ [0, L]`. -/
theorem sturm_two_point_nonneg {b L : ℝ} (hL : 0 < L)
    (hbound : 0 < b → L < Real.pi / Real.sqrt b) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Icc 0 L)) (hw0 : w 0 = 0) (hwL : w L = 0)
    (hode : ∀ t ∈ Ioo 0 L, deriv (deriv w) t + b * w t ≤ 0) :
    ∀ t ∈ Icc 0 L, 0 ≤ w t := by
  let g : ℝ → ℝ := wronskianCurvature b L w
  have hg_anti : AntitoneOn g (Icc 0 L) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 L) (continuousOn_wronskianCurvature hL hw)
      (fun t ht ↦ ?_) fun t ht ↦ ?_
    · rw [interior_Icc] at ht
      exact (hasDerivAt_wronskianCurvature hw ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht; rw [(hasDerivAt_wronskianCurvature hw ht).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (hode t ht)
        (curvatureSine_pos ht.1 fun hb ↦ ht.2.trans (hbound hb)).le
  have hg0 : g 0 = 0 := by simp [g, wronskianCurvature, hw0]
  have hg_nonpos : ∀ t ∈ Icc 0 L, g t ≤ 0 := fun t ht ↦ by
    rw [← hg0]; exact hg_anti (left_mem_Icc.mpr hL.le) ht ht.1
  let h : ℝ → ℝ := fun s ↦ w s / curvatureSine b s
  have hs_pos : ∀ t ∈ Ioc 0 L, 0 < curvatureSine b t := fun t ht ↦
    curvatureSine_pos ht.1 fun hb ↦ ht.2.trans_lt (hbound hb)
  have hhL : h L = 0 := by simp [h, hwL]
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · exact hw0.ge
  · rcases ht.2.eq_or_lt with rfl | ht_lt
    · exact hwL.ge
    · have hh_nonneg : 0 ≤ h t := by
        rw [← hhL]
        have hsub : Icc t L ⊆ Icc 0 L := Icc_subset_Icc ht_pos.le le_rfl
        have hanti_h : AntitoneOn h (Icc t L) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc t L)
            ((hw.continuousOn.mono hsub).div
              ((contDiff_curvatureSine b).continuous.continuousOn.mono hsub)
              fun s hs ↦ (hs_pos s ⟨ht_pos.trans_le hs.1, hs.2⟩).ne')
            (fun s hs ↦ ?_) fun s hs ↦ ?_
          · rw [interior_Icc] at hs
            exact (hasDerivAt_div_curvatureSine hbound hw
              ⟨ht_pos.trans hs.1, hs.2⟩).differentiableAt.differentiableWithinAt
          · rw [interior_Icc] at hs
            have hs_mem : s ∈ Ioo 0 L := ⟨ht_pos.trans hs.1, hs.2⟩
            rw [(hasDerivAt_div_curvatureSine hbound hw hs_mem).deriv]
            exact div_nonpos_of_nonpos_of_nonneg (hg_nonpos s (Ioo_subset_Icc_self hs_mem))
              (sq_nonneg _)
        exact hanti_h (left_mem_Icc.mpr ht_lt.le) (right_mem_Icc.mpr ht_lt.le) ht_lt.le
      have hmul := mul_nonneg hh_nonneg (hs_pos t ⟨ht_pos, ht_lt.le⟩).le
      rwa [div_mul_cancel₀ _ (hs_pos t ⟨ht_pos, ht_lt.le⟩).ne'] at hmul

theorem radialDistancePotentialDeriv_pos_of_lt_pi_div_sqrt {b t : ℝ} (ht : 0 < t)
    (hbound : 0 < b → t < Real.pi / Real.sqrt b) :
    0 < radialDistancePotentialDeriv b t := by
  rw [radialDistancePotentialDeriv_eq_mul_curvatureSine]
  refine mul_pos ?_ (curvatureSine_pos ht hbound)
  split_ifs with h
  · positivity
  · exact abs_pos.mpr h

theorem radialDistancePotential_lt_of_lt_pi_div_sqrt {b s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (ht_bound : 0 < b → t < Real.pi / Real.sqrt b) :
    radialDistancePotential b s < radialDistancePotential b t :=
  strictMonoOn_of_deriv_pos (convex_Icc s t)
    (contDiff_radialDistancePotential b).continuous.continuousOn (fun x hx ↦ by
      rw [interior_Icc] at hx; rw [deriv_radialDistancePotential]
      exact radialDistancePotentialDeriv_pos_of_lt_pi_div_sqrt (hs.trans_lt hx.1)
        fun hb ↦ hx.2.trans (ht_bound hb))
    (left_mem_Icc.mpr hst.le) (right_mem_Icc.mpr hst.le) hst

theorem radialDistancePotentialSecondDeriv_eq_of_lt_pi_div_sqrt {b t : ℝ} (ht : 0 < t)
    (hbound : 0 < b → t < Real.pi / Real.sqrt b) :
    radialDistancePotentialSecondDeriv b t =
      radialDistancePotentialDeriv b t * curvatureCotangent b t := by
  rw [radialDistancePotentialSecondDeriv_eq_mul_curvatureCosine,
    radialDistancePotentialDeriv_eq_mul_curvatureSine, curvatureCotangent_def, mul_assoc]
  exact congrArg _ (mul_div_cancel₀ _ (curvatureSine_pos ht hbound).ne').symm

end SturmComparison

end

end Papers.arxiv_2508_16149
