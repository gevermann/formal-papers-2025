module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phoebus Rosakis, "Uniqueness for Some Mixed
   Problems of Nonlinear Elastostatics", arXiv:2504.09600, https://arxiv.org/abs/2504.09600.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Phoebus Rosakis,
"Uniqueness for Some Mixed Problems of Nonlinear Elastostatics", arXiv:2504.09600 (v1),
https://arxiv.org/abs/2504.09600. Original paper copyright (c) 2025 Phoebus Rosakis,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See Papers/arxiv-2504.09600/README.md.
-/

public import Papers.arxiv_2504_09600.Defs

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2504_09600.Domains.PolarGaussGreen
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Radial Dilation Approximation for Piecewise-C¹ Domains

Private-support module (not part of the paper public surface) providing the radial dilation
Gauss--Green approximation theorem `Papers.«arxiv-2504.09600».divergence_of_dilated_approx` used in
`Papers.«arxiv-2504.09600».Domains`.
-/

public section

namespace Papers.arxiv_2504_09600

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace Topology

/-- If a vector field $W$ is continuous on a compact set $S \supseteq \Omega$, $C^1$ on an open
neighborhood $U \supseteq \mathrm{int}\,\Omega$ with bounded divergence on $U$, and radial
dilations $y \mapsto x_0 + c_k(y - x_0)$ map $\Omega$ into $U \cap S$ with $c_k \to 1$, then
the Gauss--Green divergence identity on $\mathrm{int}\,\Omega$ extends to $W$ on $\Omega$. -/
theorem divergence_of_dilated_approx {N : ℕ}
    {Ω S U : Set (EuclideanSpace ℝ (Fin N))} {D : GaussGreenBundle N}
    (hΩ_cpt : IsCompact Ω) (hS_cpt : IsCompact S) (hΩ_sub_S : Ω ⊆ S)
    (hU_open : IsOpen U) (hsub : interior Ω ⊆ U)
    (hfr_eq : frontier (interior Ω) = frontier Ω) (hvol_fr : volume (frontier Ω) = 0)
    (hD : IsGaussGreenBoundaryDomain (interior Ω) D)
    {W : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hW_cont : ContinuousOn W S) (hW_cd : ContDiffOn ℝ 1 W U)
    {M_div : ℝ} (hW_div_bdd : ∀ x ∈ U, ‖fderivDivergence W x‖ ≤ M_div)
    (x₀ : EuclideanSpace ℝ (Fin N)) (c : ℕ → ℝ)
    (hc_pos : ∀ k, 0 < c k) (hc_le : ∀ k, c k ≤ 2) (hc_tend : Tendsto c atTop (𝓝 1))
    (hc_maps : ∀ k, ∀ x ∈ Ω, x₀ + c k • (x - x₀) ∈ U ∩ S) :
    IntegrableOn (fderivDivergence W) Ω volume ∧
    IntegrableOn (fun x ↦ ⟪W x, D.outwardNormal x⟫_ℝ) (frontier Ω) D.boundaryMeasure ∧
    ∫ x in Ω, fderivDivergence W x =
      ∫ x in frontier Ω, ⟪W x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure := by
  have hD_unp := isGaussGreenBoundaryDomain_iff.mp hD
  have hfin_bd : IsFiniteMeasure D.boundaryMeasure := hD_unp.2.2.2.1
  have hmeas_ν : Measurable D.outwardNormal := hD_unp.2.2.2.2.2.1
  have hunit_ν : ∀ x ∈ frontier (interior Ω), ‖D.outwardNormal x‖ = 1 := hD_unp.2.2.2.2.2.2.1
  have hgg_F := hD_unp.2.2.2.2.2.2.2
  have hΩ_eq : interior Ω ∪ frontier Ω = Ω := by
    ext x; simp only [mem_union, frontier, Set.mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun hx ↦ interior_subset hx) fun hx ↦ hΩ_cpt.isClosed.closure_eq ▸ hx.1,
      fun hx ↦ (em (x ∈ interior Ω)).imp_right fun hni ↦ ⟨subset_closure hx, hni⟩⟩
  have hfin_vol : IsFiniteMeasure (volume.restrict (interior Ω)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono interior_subset).trans_lt hΩ_cpt.measure_lt_top⟩
  obtain ⟨M_W, hM_W⟩ := hS_cpt.exists_bound_of_continuousOn hW_cont
  let B_W : ℝ := max M_W 0
  let φ : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun k y ↦ x₀ + c k • (y - x₀)
  have hφ_cd : ∀ k, ContDiff ℝ ∞ (φ k) := fun k ↦
    contDiff_const.add
      ((contDiff_const (c := c k)).smul (contDiff_id.sub contDiff_const))
  have hφ_open : ∀ k, IsOpen (φ k ⁻¹' U) := fun k ↦ hU_open.preimage (hφ_cd k).continuous
  have hex_F : ∀ k, ∃ F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
      ContDiff ℝ 1 F ∧ ∀ x ∈ Ω, F =ᶠ[𝓝 x] (fun y ↦ W (φ k y)) := fun k ↦ by
    obtain ⟨ψ, hψ, -, hψ_one, -, hψ_tsupp⟩ :=
      hΩ_cpt.exists_contDiff_cutoff_eventuallyEq_one (hφ_open k) fun x hx ↦ (hc_maps k x hx).1
    have hWφ_cd : ContDiffOn ℝ 1 (fun y ↦ W (φ k y)) (φ k ⁻¹' U) :=
      hW_cd.comp ((hφ_cd k).of_le (by simp)).contDiffOn (mapsTo_preimage _ U)
    refine ⟨fun y ↦ ψ y • W (φ k y),
      hWφ_cd.contDiff_smul_of_tsupport_subset (hφ_open k)
        ((hψ.of_le (by simp)).contDiffOn) hψ_tsupp,
      fun x hx ↦ (hψ_one x hx).mono fun y hy ↦ by simp [hy]⟩
  choose F hF_cd hF_ev using hex_F
  have hF_eq_Ω : ∀ k, ∀ x ∈ Ω, F k x = W (φ k x) := fun k x hx ↦ (hF_ev k x hx).eq_of_nhds
  have hF_div_int : ∀ k, ∀ x ∈ interior Ω,
      fderivDivergence (F k) x = c k * fderivDivergence W (φ k x) := fun k x hx ↦ by
    rw [fderivDivergence_eq_of_eventuallyEq (hF_ev k x (interior_subset hx))]
    exact fderivDivergence_dilate x₀ (c k) hU_open hW_cd (hc_maps k x (interior_subset hx)).1
  have hφ_tend : ∀ x : EuclideanSpace ℝ (Fin N), Tendsto (fun k ↦ φ k x) atTop (𝓝 x) := fun x ↦ by
    have h1 : Tendsto (fun k ↦ x₀ + c k • (x - x₀)) atTop (𝓝 (x₀ + (1 : ℝ) • (x - x₀))) :=
      tendsto_const_nhds.add (hc_tend.smul_const (x - x₀))
    simpa only [one_smul, add_sub_cancel] using h1
  have hdiv_cont_U : ContinuousOn (fderivDivergence W) U :=
    continuousOn_fderivDivergence hU_open hW_cd
  have hdiv_meas_int : IntegrableOn (fderivDivergence W) (interior Ω) volume := by
    refine Integrable.of_bound
      ((hdiv_cont_U.mono hsub).aestronglyMeasurable isOpen_interior.measurableSet) M_div ?_
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
    exact hW_div_bdd x (hsub hx)
  have hfr_zero : IntegrableOn (fderivDivergence W) (frontier Ω) volume :=
    integrableOn_empty.congr_set_ae (ae_eq_empty.mpr hvol_fr)
  have hdiv_int_Ω : IntegrableOn (fderivDivergence W) Ω volume := by
    rw [← hΩ_eq]
    exact hdiv_meas_int.union hfr_zero
  have hfr_sub_S : frontier Ω ⊆ S :=
    (frontier_subset_iff_isClosed.mpr hΩ_cpt.isClosed).trans hΩ_sub_S
  have hflux_int : IntegrableOn (fun x ↦ ⟪W x, D.outwardNormal x⟫_ℝ) (frontier Ω)
      D.boundaryMeasure := by
    have hW_meas : AEStronglyMeasurable W (D.boundaryMeasure.restrict (frontier Ω)) :=
      (hW_cont.mono hfr_sub_S).aestronglyMeasurable isClosed_frontier.measurableSet
    refine Integrable.of_bound
      (continuous_inner.comp_aestronglyMeasurable (hW_meas.prodMk hmeas_ν.aestronglyMeasurable))
      B_W ?_
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    exact ((norm_inner_le_norm _ _).trans_eq (by rw [hunit_ν x (hfr_eq.symm ▸ hx), mul_one])).trans
      ((hM_W x (hfr_sub_S hx)).trans (le_max_left _ _))
  have hlhs_tend : Tendsto (fun k ↦ ∫ x in interior Ω, fderivDivergence (F k) x) atTop
      (𝓝 (∫ x in interior Ω, fderivDivergence W x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * M_div)
      (fun k ↦ (hgg_F (F k) (hF_cd k)).1.aestronglyMeasurable) (integrable_const _)
      (fun k ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
      rw [hF_div_int k x hx, norm_mul, Real.norm_of_nonneg (hc_pos k).le]
      exact mul_le_mul (hc_le k) (hW_div_bdd _ (hc_maps k x (interior_subset hx)).1)
        (norm_nonneg _) zero_le_two
    · filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
      have ht_div :=
        (hdiv_cont_U.continuousAt (hU_open.mem_nhds (hsub hx))).tendsto.comp (hφ_tend x)
      have ht_mul := hc_tend.mul ht_div
      rw [one_mul] at ht_mul
      exact ht_mul.congr fun k ↦ (hF_div_int k x hx).symm
  have hrhs_tend : Tendsto
      (fun k ↦ ∫ x in frontier (interior Ω), ⟪F k x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure)
      atTop (𝓝 (∫ x in frontier Ω, ⟪W x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure)) := by
    rw [hfr_eq]
    have : IsFiniteMeasure (D.boundaryMeasure.restrict (frontier Ω)) := inferInstance
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B_W)
      (fun k ↦ by
        have hi := (hgg_F (F k) (hF_cd k)).2.1
        rw [hfr_eq] at hi
        exact hi.aestronglyMeasurable)
      (integrable_const _) (fun k ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
      have hx_reg : x ∈ Ω := (frontier_subset_iff_isClosed.mpr hΩ_cpt.isClosed) hx
      rw [hF_eq_Ω k x hx_reg]
      exact ((norm_inner_le_norm _ _).trans_eq
        (by rw [hunit_ν x (hfr_eq.symm ▸ hx), mul_one])).trans
        ((hM_W _ (hc_maps k x hx_reg).2).trans (le_max_left _ _))
    · filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
      have hx_reg : x ∈ Ω := (frontier_subset_iff_isClosed.mpr hΩ_cpt.isClosed) hx
      have htW : Tendsto (fun k ↦ W (φ k x)) atTop (𝓝 (W x)) :=
        (hW_cont x (hΩ_sub_S hx_reg)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hφ_tend x)
            (Eventually.of_forall fun k ↦ (hc_maps k x hx_reg).2))
      exact (htW.inner tendsto_const_nhds).congr fun k ↦ by rw [hF_eq_Ω k x hx_reg]
  have heq_int : ∫ x in interior Ω, fderivDivergence W x =
      ∫ x in frontier Ω, ⟪W x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure :=
    tendsto_nhds_unique hlhs_tend (hrhs_tend.congr fun k ↦ ((hgg_F (F k) (hF_cd k)).2.2).symm)
  have hvol_eq : ∫ x in Ω, fderivDivergence W x = ∫ x in interior Ω, fderivDivergence W x := by
    have hdisj_int_fr : Disjoint (interior Ω) (frontier Ω) := by
      rw [← hfr_eq]
      exact (disjoint_frontier_iff_isOpen.mpr isOpen_interior).symm
    conv_lhs => rw [← hΩ_eq]
    rw [setIntegral_union hdisj_int_fr isClosed_frontier.measurableSet hdiv_meas_int hfr_zero,
      setIntegral_measure_zero _ hvol_fr, add_zero]
  exact ⟨hdiv_int_Ω, hflux_int, hvol_eq.trans heq_int⟩

end Papers.arxiv_2504_09600
