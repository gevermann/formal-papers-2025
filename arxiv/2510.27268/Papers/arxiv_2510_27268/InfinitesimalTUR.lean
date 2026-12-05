module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Loutchko, Keisuke Sugie, Tetsuya J
   Kobayashi, "Information geometry of perturbed gradient flow systems on hypergraphs: A
   perspective towards nonequilibrium physics", arXiv:2510.27268 (v2),
   https://arxiv.org/abs/2510.27268. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27268.InfinitesimalGeometry

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Infinitesimal Precision Decompositions, Riemannian Dissipation Splittings, and Split TURs

This module formalizes the Pythagorean Riemannian decomposition of relative flux precision into
cycle and velocity precisions, the unsplit velocity and cycle TURs, and both the ray-varying
(`rgHousekeepingRate`, `rgExcessRate`) and fixed-projection (`fixedRgHousekeepingRate`,
`fixedRgExcessRate`) Riemannian dissipation decompositions and tightened split TURs from
Section 4.2.3 of `arXiv:2510.27268v2` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2510.27268».velocityPrecision`, `Papers.«arxiv-2510.27268».cyclePrecision`,
  `Papers.«arxiv-2510.27268».metricNormSq_eq_cyclePrecision_add_velocityPrecision`
- `Papers.«arxiv-2510.27268».PerturbedHypergraphSystem.velocityPrecision_le_dissipationRate`,
  `Papers.«arxiv-2510.27268».PerturbedHypergraphSystem.cyclePrecision_le_dissipationRate`
- `Papers.«arxiv-2510.27268».rgHousekeepingRate`, `Papers.«arxiv-2510.27268».rgExcessRate`,
  `Papers.«arxiv-2510.27268».velocityPrecision_le_rgExcessRate`,
  `Papers.«arxiv-2510.27268».cyclePrecision_le_rgHousekeepingRate_of_ray_invariant`
- `Papers.«arxiv-2510.27268».fixedRgHousekeepingRate`,
  `Papers.«arxiv-2510.27268».fixedRgExcessRate`,
  `Papers.«arxiv-2510.27268».PerturbedHypergraphSystem.dissipationRate_eq_fixedRg_add_cross`

## Source correspondence

- `article_0.99.tex` (`arXiv:2510.27268v2`): Section 4.2.3 (Eqs. (4.20)--(4.23)). Note that
  `velocityPrecision` and `cyclePrecision` omit the `1/2` factor from v2 Eq. (4.8); see
  `README.md#formalization-notes` for the cross-term
  `2 ∫_0^1 g^J_{x, τ j}(π^c_x j, π^b_x j) dτ` under fixed `τ = 1` projections
  (`dissipationRate_eq_fixedRg_add_cross`) and the ray-invariance condition for the ray-varying
  cycle split TUR (`cyclePrecision_le_rgHousekeepingRate_of_ray_invariant`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_27268

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped ContDiff RealInnerProductSpace

section InfinitesimalDecompositions

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Relative precision `p_x(x') = ‖π^b_x(j)‖²_G` of the state velocity component. -/
def velocityPrecision (H : OrientedHypergraph V E)
    (G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E) (hG : IsMetricOperator G)
    (j : EuclideanSpace ℝ E) : ℝ :=
  ⟪G (projBoundary H G hG j), projBoundary H G hG j⟫_ℝ

theorem velocityPrecision_def (H : OrientedHypergraph V E)
    (G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E) (hG : IsMetricOperator G) :
    velocityPrecision H G hG = fun j ↦ ⟪G (projBoundary H G hG j), projBoundary H G hG j⟫_ℝ := by
  ext j; rw [velocityPrecision]

@[simp, grind =]
theorem velocityPrecision_apply (H : OrientedHypergraph V E)
    (G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E) (hG : IsMetricOperator G)
    (j : EuclideanSpace ℝ E) :
    velocityPrecision H G hG j = ⟪G (projBoundary H G hG j), projBoundary H G hG j⟫_ℝ := by
  rw [velocityPrecision]

/-- Relative precision `p_x(j^c) = ‖π^c_x(j)‖²_G` of the cycle flux component. -/
def cyclePrecision (H : OrientedHypergraph V E)
    (G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E) (hG : IsMetricOperator G)
    (j : EuclideanSpace ℝ E) : ℝ :=
  ⟪G (projCycle H G hG j), projCycle H G hG j⟫_ℝ

theorem cyclePrecision_def (H : OrientedHypergraph V E)
    (G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E) (hG : IsMetricOperator G) :
    cyclePrecision H G hG = fun j ↦ ⟪G (projCycle H G hG j), projCycle H G hG j⟫_ℝ := by
  ext j; rw [cyclePrecision]

@[simp, grind =]
theorem cyclePrecision_apply (H : OrientedHypergraph V E)
    (G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E) (hG : IsMetricOperator G)
    (j : EuclideanSpace ℝ E) :
    cyclePrecision H G hG j = ⟪G (projCycle H G hG j), projCycle H G hG j⟫_ℝ := by
  rw [cyclePrecision]

theorem velocityPrecision_nonneg (H : OrientedHypergraph V E)
    (G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E) (hG : IsMetricOperator G)
    (j : EuclideanSpace ℝ E) : 0 ≤ velocityPrecision H G hG j := hG.nonneg _

theorem cyclePrecision_nonneg (H : OrientedHypergraph V E)
    (G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E) (hG : IsMetricOperator G)
    (j : EuclideanSpace ℝ E) : 0 ≤ cyclePrecision H G hG j := hG.nonneg _

/-- **Pythagorean Riemannian decomposition of relative precision**:
`⟪G j, j⟫ = cyclePrecision H G hG j + velocityPrecision H G hG j`. -/
theorem metricNormSq_eq_cyclePrecision_add_velocityPrecision (H : OrientedHypergraph V E)
    (G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E) (hG : IsMetricOperator G)
    (j : EuclideanSpace ℝ E) :
    ⟪G j, j⟫_ℝ = cyclePrecision H G hG j + velocityPrecision H G hG j := by
  have h := metricNormSq_sub_eq_projBoundary_add H G hG j (LinearMap.ker H.divH).zero_mem
  simp only [sub_zero] at h
  rw [cyclePrecision_apply, velocityPrecision_apply, add_comm]; exact h

theorem PerturbedHypergraphSystem.relativePrecision_eq_cyclePrecision_add_velocityPrecision
    (P : PerturbedHypergraphSystem V E) {x : EuclideanSpace ℝ V} {j : EuclideanSpace ℝ E}
    {G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E} (hG : IsMetricOperator G)
    (hG_form : ∀ u v, fluxMetricForm (P.dualPot x) j u v = ⟪G u, v⟫_ℝ) :
    relativePrecision (P.dualPot x) j =
      cyclePrecision P.hypergraph G hG j + velocityPrecision P.hypergraph G hG j := by
  rw [relativePrecision_apply, fluxMetricNormSq_def, hG_form j j,
    metricNormSq_eq_cyclePrecision_add_velocityPrecision P.hypergraph G hG j]

/-- **Unsplit Velocity TUR**: `velocityPrecision P.hypergraph G hG j ≤ P.dissipationRate x j`. -/
theorem PerturbedHypergraphSystem.velocityPrecision_le_dissipationRate
    (P : PerturbedHypergraphSystem V E) {x : EuclideanSpace ℝ V} (hx : x ∈ P.stateSet)
    (hψ : ContDiff ℝ 2 (legendreDual (P.dualPot x))) {j : EuclideanSpace ℝ E}
    (hj : j = P.constitutiveFlux x) {G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E}
    (hG : IsMetricOperator G) (hG_form : ∀ u v, fluxMetricForm (P.dualPot x) j u v = ⟪G u, v⟫_ℝ)
    (hray : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      fluxMetricNorm (P.dualPot x) j j ≤ fluxMetricNorm (P.dualPot x) (τ • j) j) :
    velocityPrecision P.hypergraph G hG j ≤ P.dissipationRate x j := by
  have htur := P.relativePrecision_le_dissipationRate hx hψ hj hray
  rw [P.relativePrecision_eq_cyclePrecision_add_velocityPrecision hG hG_form] at htur
  linarith [cyclePrecision_nonneg P.hypergraph G hG j]

/-- **Unsplit Cycle TUR**: `cyclePrecision P.hypergraph G hG j ≤ P.dissipationRate x j`. -/
theorem PerturbedHypergraphSystem.cyclePrecision_le_dissipationRate
    (P : PerturbedHypergraphSystem V E) {x : EuclideanSpace ℝ V} (hx : x ∈ P.stateSet)
    (hψ : ContDiff ℝ 2 (legendreDual (P.dualPot x))) {j : EuclideanSpace ℝ E}
    (hj : j = P.constitutiveFlux x) {G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E}
    (hG : IsMetricOperator G) (hG_form : ∀ u v, fluxMetricForm (P.dualPot x) j u v = ⟪G u, v⟫_ℝ)
    (hray : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      fluxMetricNorm (P.dualPot x) j j ≤ fluxMetricNorm (P.dualPot x) (τ • j) j) :
    cyclePrecision P.hypergraph G hG j ≤ P.dissipationRate x j := by
  have htur := P.relativePrecision_le_dissipationRate hx hψ hj hray
  rw [P.relativePrecision_eq_cyclePrecision_add_velocityPrecision hG hG_form] at htur
  linarith [velocityPrecision_nonneg P.hypergraph G hG j]

private theorem exists_coercive_of_isMetricOperator {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]
    {G : F →L[ℝ] F} (hG : IsMetricOperator G) :
    ∃ m > 0, ∀ u : F, m * ‖u‖ ^ 2 ≤ ⟪G u, u⟫_ℝ := by
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : F)
  have hsp_ne : (Metric.sphere (0 : F) 1).Nonempty := ⟨‖u₀‖⁻¹ • u₀, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hu₀)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀)]⟩
  have hcont : Continuous (fun u : F ↦ ⟪G u, u⟫_ℝ) := G.continuous.inner continuous_id
  obtain ⟨v_min, hv_sp, hv_min⟩ :=
    (isCompact_sphere (0 : F) 1).exists_isMinOn hsp_ne hcont.continuousOn
  have hv_norm : ‖v_min‖ = 1 := by simpa [Metric.mem_sphere] using hv_sp
  have hv_ne : v_min ≠ 0 := fun h ↦ by simp [h] at hv_norm
  refine ⟨⟪G v_min, v_min⟫_ℝ, hG.pos_def v_min hv_ne, fun u ↦ ?_⟩
  rcases eq_or_ne u 0 with rfl | hu; · simp
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set w := ‖u‖⁻¹ • u
  have hw_sp : w ∈ Metric.sphere (0 : F) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ hu_pos.ne']
  have hle : ⟪G v_min, v_min⟫_ℝ ≤ ⟪G w, w⟫_ℝ := hv_min hw_sp
  have hscale : ⟪G w, w⟫_ℝ = ‖u‖⁻¹ ^ 2 * ⟪G u, u⟫_ℝ := by
    simp only [w, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
  rw [hscale] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖u‖)
  have hcancel : ‖u‖ ^ 2 * (‖u‖⁻¹ ^ 2 * ⟪G u, u⟫_ℝ) = ⟪G u, u⟫_ℝ := by field_simp [hu_pos.ne']
  rw [hcancel, mul_comm] at hmul; exact hmul

private theorem clusterPt_pair_of_map {Y W : Type*} [TopologicalSpace Y] [TopologicalSpace W]
    {g : Y → W} {y₀ : Y} {w₀ : W} (hw : ClusterPt w₀ (Filter.map g (𝓝 y₀))) :
    ClusterPt (y₀, w₀) (Filter.map (fun y : Y ↦ (y, g y)) (𝓝 y₀)) := by
  rw [clusterPt_iff_nonempty] at hw ⊢
  intro U hU S hS; rw [Filter.mem_map] at hS
  obtain ⟨U₁, hU₁, U₂, hU₂, hUprod⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨w, hwU₂, hwMap⟩ := hw hU₂ (Filter.image_mem_map (Filter.inter_mem hU₁ hS))
  obtain ⟨y, ⟨hyU₁, hyS⟩, rfl⟩ := hwMap
  exact ⟨(y, g y), hUprod ⟨hyU₁, hwU₂⟩, Set.mem_preimage.mp hyS⟩

/-- Parametric continuity of `τ ↦ projCycle H (G τ) (hG τ) j` on any set `s` where `G` is
continuous. -/
theorem continuousOn_projCycle (H : OrientedHypergraph V E)
    {G : ℝ → EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E} (hG : ∀ τ, IsMetricOperator (G τ))
    {s : Set ℝ} (hG_cont : ContinuousOn G s) (j : EuclideanSpace ℝ E) :
    ContinuousOn (fun τ ↦ projCycle H (G τ) (hG τ) j) s := by
  rw [continuousOn_iff_continuous_domRestrict] at hG_cont ⊢
  rcases subsingleton_or_nontrivial (EuclideanSpace ℝ E) with _ | _
  · exact continuous_of_const fun _ _ ↦ Subsingleton.elim _ _
  · rw [continuous_iff_continuousAt]; intro y₀
    obtain ⟨m₂, hm₂_pos, hcoer₀⟩ := exists_coercive_of_isMetricOperator (hG y₀.1)
    set m := m₂ / 2
    have hm_pos : 0 < m := half_pos hm₂_pos
    have hnhds_G : ∀ᶠ y : s in 𝓝 y₀, ‖G y.1 - G y₀.1‖ < m := by
      filter_upwards [hG_cont.continuousAt (Metric.ball_mem_nhds (G y₀.1) hm_pos)] with y hy
      rwa [Set.mem_preimage, Set.domRestrict_apply, Metric.mem_ball, dist_eq_norm] at hy
    set R := Real.sqrt (((‖G y₀.1‖ + m) * ‖j‖ ^ 2) / m) + 1
    set K_set : Set (EuclideanSpace ℝ E) :=
      Metric.closedBall 0 R ∩ (LinearMap.ker H.divH : Set (EuclideanSpace ℝ E))
    have hK_compact : IsCompact K_set :=
      (isCompact_closedBall 0 R).inter_right (LinearMap.ker H.divH).isClosed_of_finiteDimensional
    let c : s → EuclideanSpace ℝ E := fun y ↦ projCycle H (G y.1) (hG y.1) j
    have hmem_K : ∀ᶠ y : s in 𝓝 y₀, c y ∈ K_set := by
      filter_upwards [hnhds_G] with y hy
      refine ⟨?_, projCycle_mem_ker_divH H (G y.1) (hG y.1) j⟩
      have h1 : |⟪(G y.1 - G y₀.1) (c y), c y⟫_ℝ| ≤ m * ‖c y‖ ^ 2 := by
        calc |⟪(G y.1 - G y₀.1) (c y), c y⟫_ℝ|
            = ‖⟪(G y.1 - G y₀.1) (c y), c y⟫_ℝ‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖(G y.1 - G y₀.1) (c y)‖ * ‖c y‖ := norm_inner_le_norm _ _
          _ ≤ (‖G y.1 - G y₀.1‖ * ‖c y‖) * ‖c y‖ :=
              mul_le_mul_of_nonneg_right ((G y.1 - G y₀.1).le_opNorm _) (norm_nonneg _)
          _ = ‖G y.1 - G y₀.1‖ * ‖c y‖ ^ 2 := by ring
          _ ≤ m * ‖c y‖ ^ 2 := mul_le_mul_of_nonneg_right hy.le (sq_nonneg _)
      have hlow : m * ‖c y‖ ^ 2 ≤ ⟪G y.1 (c y), c y⟫_ℝ := by
        have hdecomp : ⟪G y.1 (c y), c y⟫_ℝ =
            ⟪G y₀.1 (c y), c y⟫_ℝ + ⟪(G y.1 - G y₀.1) (c y), c y⟫_ℝ := by
          rw [sub_apply, inner_sub_left]; ring
        have h0 := hcoer₀ (c y)
        have hm2 : m₂ = 2 * m := by simp only [m]; ring
        rw [hm2] at h0; linarith [(abs_le.mp h1).1]
      have hpyth := metricNormSq_eq_cyclePrecision_add_velocityPrecision H (G y.1) (hG y.1) j
      have hvel_nn := velocityPrecision_nonneg H (G y.1) (hG y.1) j
      have hGnorm : ‖G y.1‖ ≤ ‖G y₀.1‖ + m := by
        have htri : ‖G y.1‖ ≤ ‖G y₀.1‖ + ‖G y.1 - G y₀.1‖ := by
          simpa using norm_add_le (G y₀.1) (G y.1 - G y₀.1)
        linarith
      have hupp : ⟪G y.1 (c y), c y⟫_ℝ ≤ (‖G y₀.1‖ + m) * ‖j‖ ^ 2 := by
        have hle_j : ⟪G y.1 (c y), c y⟫_ℝ ≤ ⟪G y.1 j, j⟫_ℝ := by
          rw [cyclePrecision_apply] at hpyth; linarith
        refine le_trans hle_j ?_
        calc ⟪G y.1 j, j⟫_ℝ ≤ ‖G y.1 j‖ * ‖j‖ := real_inner_le_norm _ _
          _ ≤ (‖G y.1‖ * ‖j‖) * ‖j‖ :=
              mul_le_mul_of_nonneg_right ((G y.1).le_opNorm j) (norm_nonneg _)
          _ = ‖G y.1‖ * ‖j‖ ^ 2 := by ring
          _ ≤ (‖G y₀.1‖ + m) * ‖j‖ ^ 2 := mul_le_mul_of_nonneg_right hGnorm (sq_nonneg _)
      have hsq_le : ‖c y‖ ^ 2 ≤ ((‖G y₀.1‖ + m) * ‖j‖ ^ 2) / m :=
        (le_div_iff₀ hm_pos).mpr (by linarith)
      have hnorm_le : ‖c y‖ ≤ Real.sqrt (((‖G y₀.1‖ + m) * ‖j‖ ^ 2) / m) := by
        rw [← Real.sqrt_sq (norm_nonneg (c y))]; exact Real.sqrt_le_sqrt hsq_le
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    refine IsDissipationPotential.tendsto_of_compact_unique_cluster hK_compact hmem_K
      fun kStar hkStar hcl ↦ ?_
    have hjb_pert : j - kStar ∈ isoPerturbationTangent H (G y₀.1) := by
      rw [mem_isoPerturbationTangent_iff, ← H.orthogonal_ker_divH, Submodule.mem_orthogonal]
      intro w hw
      let Φ : s × EuclideanSpace ℝ E → ℝ := fun p ↦ ⟪w, (s.domRestrict G p.1) (j - p.2)⟫_ℝ
      have hΦ_cont : Continuous Φ :=
        continuous_const.inner
          ((hG_cont.comp continuous_fst).clm_apply (continuous_const.sub continuous_snd))
      have hcl_Φ : ClusterPt (Φ (y₀, kStar))
          (Filter.map (Φ ∘ fun y : s ↦ (y, c y)) (𝓝 y₀)) := by
        rw [← Filter.map_map]
        exact (clusterPt_pair_of_map hcl).map hΦ_cont.continuousAt tendsto_id
      have hΦ_zero : (Φ ∘ fun y : s ↦ (y, c y)) = fun _ ↦ (0 : ℝ) := funext fun y ↦ by
        have hb_eq : j - c y = projBoundary H (G y.1) (hG y.1) j := by
          simp only [c, projCycle_apply_eq_sub, sub_sub_cancel]
        change ⟪w, G y.1 (j - c y)⟫_ℝ = 0
        rw [hb_eq, real_inner_comm]
        exact isoPerturbationTangent_orthogonal_isoVelocityTangent H
          (projBoundary_mem H (G y.1) (hG y.1) j) (isoVelocityTangent_def H ▸ hw)
      rw [hΦ_zero, Filter.map_const] at hcl_Φ
      exact eq_of_nhds_neBot (hcl_Φ.mono (pure_le_nhds 0)).neBot
    exact (eq_projBoundary_and_projCycle_of_mem H (hG y₀.1) hjb_pert
      (isoVelocityTangent_def H ▸ hkStar.2) (sub_add_cancel j _)).2

theorem continuousOn_projBoundary (H : OrientedHypergraph V E)
    {G : ℝ → EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E} (hG : ∀ τ, IsMetricOperator (G τ))
    {s : Set ℝ} (hG_cont : ContinuousOn G s) (j : EuclideanSpace ℝ E) :
    ContinuousOn (fun τ ↦ projBoundary H (G τ) (hG τ) j) s := by
  have heq : (fun τ ↦ projBoundary H (G τ) (hG τ) j) =
      fun τ ↦ j - projCycle H (G τ) (hG τ) j := funext fun _ ↦ by simp [projCycle_apply_eq_sub]
  rw [heq]; exact continuousOn_const.sub (continuousOn_projCycle H hG hG_cont j)

private theorem continuousOn_cyclePrecision (H : OrientedHypergraph V E)
    {G : ℝ → EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E} (hG : ∀ τ, IsMetricOperator (G τ))
    {s : Set ℝ} (hG_cont : ContinuousOn G s) (j : EuclideanSpace ℝ E) :
    ContinuousOn (fun τ ↦ cyclePrecision H (G τ) (hG τ) j) s := by
  have hc := continuousOn_projCycle H hG hG_cont j; exact (hG_cont.clm_apply hc).inner hc

private theorem continuousOn_velocityPrecision (H : OrientedHypergraph V E)
    {G : ℝ → EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E} (hG : ∀ τ, IsMetricOperator (G τ))
    {s : Set ℝ} (hG_cont : ContinuousOn G s) (j : EuclideanSpace ℝ E) :
    ContinuousOn (fun τ ↦ velocityPrecision H (G τ) (hG τ) j) s := by
  have hb := continuousOn_projBoundary H hG hG_cont j; exact (hG_cont.clm_apply hb).inner hb

/-- Ray-varying Riemannian housekeeping dissipation rate
`σ^{hk}_{RG}(x, j) = ∫_0^1 ‖π^c_{x, τ j}(j)‖²_{g^J_{x, τ j}} dτ`. -/
def rgHousekeepingRate (H : OrientedHypergraph V E)
    (G : ℝ → EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E)
    (hG : ∀ τ, IsMetricOperator (G τ)) (j : EuclideanSpace ℝ E) : ℝ :=
  ∫ τ in (0 : ℝ)..1, cyclePrecision H (G τ) (hG τ) j

theorem rgHousekeepingRate_def (H : OrientedHypergraph V E)
    (G : ℝ → EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E)
    (hG : ∀ τ, IsMetricOperator (G τ)) (j : EuclideanSpace ℝ E) :
    rgHousekeepingRate H G hG j = ∫ τ in (0 : ℝ)..1, cyclePrecision H (G τ) (hG τ) j := by
  rw [rgHousekeepingRate]

/-- Ray-varying Riemannian excess dissipation rate
`σ^{ex}_{RG}(x, j) = ∫_0^1 ‖π^b_{x, τ j}(j)‖²_{g^J_{x, τ j}} dτ`. -/
def rgExcessRate (H : OrientedHypergraph V E)
    (G : ℝ → EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E)
    (hG : ∀ τ, IsMetricOperator (G τ)) (j : EuclideanSpace ℝ E) : ℝ :=
  ∫ τ in (0 : ℝ)..1, velocityPrecision H (G τ) (hG τ) j

theorem rgExcessRate_def (H : OrientedHypergraph V E)
    (G : ℝ → EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E)
    (hG : ∀ τ, IsMetricOperator (G τ)) (j : EuclideanSpace ℝ E) :
    rgExcessRate H G hG j = ∫ τ in (0 : ℝ)..1, velocityPrecision H (G τ) (hG τ) j := by
  rw [rgExcessRate]

/-- **Ray-varying Riemannian dissipation decomposition**: expresses `P.dissipationRate x j` as
`rgHousekeepingRate P.hypergraph G hG j + rgExcessRate P.hypergraph G hG j`. -/
theorem PerturbedHypergraphSystem.dissipationRate_eq_rgHousekeepingRate_add_rgExcessRate
    (P : PerturbedHypergraphSystem V E) {x : EuclideanSpace ℝ V} (hx : x ∈ P.stateSet)
    (hψ : ContDiff ℝ 2 (legendreDual (P.dualPot x))) {j : EuclideanSpace ℝ E}
    (hj : j = P.constitutiveFlux x)
    {G : ℝ → EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E}
    (hG : ∀ τ, IsMetricOperator (G τ)) (hG_cont : ContinuousOn G (Set.Icc 0 1))
    (hG_form : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u v,
      fluxMetricForm (P.dualPot x) (τ • j) u v = ⟪G τ u, v⟫_ℝ) :
    P.dissipationRate x j =
      rgHousekeepingRate P.hypergraph G hG j + rgExcessRate P.hypergraph G hG j := by
  have hint_c : IntervalIntegrable (fun τ ↦ cyclePrecision P.hypergraph (G τ) (hG τ) j)
      volume 0 1 :=
    (continuousOn_cyclePrecision P.hypergraph hG hG_cont j).intervalIntegrable_of_Icc zero_le_one
  have hint_b : IntervalIntegrable (fun τ ↦ velocityPrecision P.hypergraph (G τ) (hG τ) j)
      volume 0 1 :=
    (continuousOn_velocityPrecision P.hypergraph hG hG_cont j).intervalIntegrable_of_Icc
      zero_le_one
  rw [P.dissipationRate_eq_integral_fluxMetricNormSq hx hψ hj, rgHousekeepingRate_def,
    rgExcessRate_def, ← intervalIntegral.integral_add hint_c hint_b]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hτ
  rw [fluxMetricNormSq_def, hG_form τ hτ j j]
  exact metricNormSq_eq_cyclePrecision_add_velocityPrecision P.hypergraph (G τ) (hG τ) j

/-- **Sharp Excess / Velocity Split TUR (ray-varying form)**: under Loewner ray monotonicity
`⟪G 1 u, u⟫ ≤ ⟪G τ u, u⟫` on `[0, 1]`,
`velocityPrecision H (G 1) (hG 1) j ≤ rgExcessRate H G hG j`. -/
theorem velocityPrecision_le_rgExcessRate (H : OrientedHypergraph V E)
    {G : ℝ → EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E}
    (hG : ∀ τ, IsMetricOperator (G τ)) (hG_cont : ContinuousOn G (Set.Icc 0 1))
    (hLoewner : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u, ⟪G 1 u, u⟫_ℝ ≤ ⟪G τ u, u⟫_ℝ)
    (j : EuclideanSpace ℝ E) :
    velocityPrecision H (G 1) (hG 1) j ≤ rgExcessRate H G hG j := by
  have hpoint : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      velocityPrecision H (G 1) (hG 1) j ≤ velocityPrecision H (G τ) (hG τ) j := fun τ hτ ↦ by
    set kτ := projCycle H (G τ) (hG τ) j
    have hbτ : j - kτ = projBoundary H (G τ) (hG τ) j := by simp [kτ, projCycle_apply_eq_sub]
    calc velocityPrecision H (G 1) (hG 1) j
        = ⟪G 1 (projBoundary H (G 1) (hG 1) j), projBoundary H (G 1) (hG 1) j⟫_ℝ :=
          velocityPrecision_apply H (G 1) (hG 1) j
      _ ≤ ⟪G 1 (j - kτ), j - kτ⟫_ℝ :=
          projBoundary_variational_le H (G 1) (hG 1) j (projCycle_mem_ker_divH H (G τ) (hG τ) j)
      _ ≤ ⟪G τ (j - kτ), j - kτ⟫_ℝ := hLoewner τ hτ (j - kτ)
      _ = velocityPrecision H (G τ) (hG τ) j := by rw [hbτ, velocityPrecision_apply]
  have hint_b : IntervalIntegrable (fun τ ↦ velocityPrecision H (G τ) (hG τ) j) volume 0 1 :=
    (continuousOn_velocityPrecision H hG hG_cont j).intervalIntegrable_of_Icc zero_le_one
  have hint := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_const (μ := volume)) hint_b hpoint
  rw [intervalIntegral.integral_const, sub_zero, one_smul, ← rgExcessRate_def] at hint
  exact hint

/-- **Sharp Housekeeping / Cycle Split TUR (ray-varying form under ray-invariant cycle
projection)**: if `projCycle H (G τ) (hG τ) j = projCycle H (G 1) (hG 1) j` on `[0, 1]` and Loewner
ray monotonicity holds, then `cyclePrecision H (G 1) (hG 1) j ≤ rgHousekeepingRate H G hG j`. -/
theorem cyclePrecision_le_rgHousekeepingRate_of_ray_invariant (H : OrientedHypergraph V E)
    {G : ℝ → EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E}
    (hG : ∀ τ, IsMetricOperator (G τ)) (hG_cont : ContinuousOn G (Set.Icc 0 1))
    (hLoewner : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u, ⟪G 1 u, u⟫_ℝ ≤ ⟪G τ u, u⟫_ℝ)
    (j : EuclideanSpace ℝ E)
    (hinv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, projCycle H (G τ) (hG τ) j = projCycle H (G 1) (hG 1) j) :
    cyclePrecision H (G 1) (hG 1) j ≤ rgHousekeepingRate H G hG j := by
  have hpoint : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      cyclePrecision H (G 1) (hG 1) j ≤ cyclePrecision H (G τ) (hG τ) j := fun τ hτ ↦ by
    rw [cyclePrecision_apply, cyclePrecision_apply, hinv τ hτ]; exact hLoewner τ hτ _
  have hint_c : IntervalIntegrable (fun τ ↦ cyclePrecision H (G τ) (hG τ) j) volume 0 1 :=
    (continuousOn_cyclePrecision H hG hG_cont j).intervalIntegrable_of_Icc zero_le_one
  have hint := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_const (μ := volume)) hint_c hpoint
  rw [intervalIntegral.integral_const, sub_zero, one_smul, ← rgHousekeepingRate_def] at hint
  exact hint

/-- Concrete Pythagorean decomposition of `relativePrecision (P.dualPot x) j` for the canonical
Hessian metric operator `fluxMetricOp (P.dualPot x) j`. -/
theorem PerturbedHypergraphSystem.relativePrecision_eq_cycle_add_velocity_fluxMetricOp
    (P : PerturbedHypergraphSystem V E) {x : EuclideanSpace ℝ V} (hx : x ∈ P.stateSet)
    (hφ2 : ContDiff ℝ 2 (P.dualPot x)) (hψ2 : ContDiff ℝ 2 (legendreDual (P.dualPot x)))
    (j : EuclideanSpace ℝ E) :
    relativePrecision (P.dualPot x) j =
      cyclePrecision P.hypergraph (fluxMetricOp (P.dualPot x) j)
        ((P.isDissipation x hx).isMetricOperator_fluxMetricOp hφ2 hψ2 j) j +
      velocityPrecision P.hypergraph (fluxMetricOp (P.dualPot x) j)
        ((P.isDissipation x hx).isMetricOperator_fluxMetricOp hφ2 hψ2 j) j :=
  P.relativePrecision_eq_cyclePrecision_add_velocityPrecision _
    (fluxMetricForm_eq_inner_fluxMetricOp hψ2 j)

/-- Concrete ray-varying Riemannian dissipation decomposition for the canonical Hessian ray
`τ ↦ fluxMetricOp (P.dualPot x) (τ • j)`. -/
theorem PerturbedHypergraphSystem.dissipationRate_eq_rg_fluxMetricOp
    (P : PerturbedHypergraphSystem V E) {x : EuclideanSpace ℝ V} (hx : x ∈ P.stateSet)
    (hφ2 : ContDiff ℝ 2 (P.dualPot x)) (hψ2 : ContDiff ℝ 2 (legendreDual (P.dualPot x)))
    {j : EuclideanSpace ℝ E} (hj : j = P.constitutiveFlux x) :
    P.dissipationRate x j =
      rgHousekeepingRate P.hypergraph (fun τ ↦ fluxMetricOp (P.dualPot x) (τ • j))
        (fun τ ↦ (P.isDissipation x hx).isMetricOperator_fluxMetricOp hφ2 hψ2 (τ • j)) j +
      rgExcessRate P.hypergraph (fun τ ↦ fluxMetricOp (P.dualPot x) (τ • j))
        (fun τ ↦ (P.isDissipation x hx).isMetricOperator_fluxMetricOp hφ2 hψ2 (τ • j)) j :=
  P.dissipationRate_eq_rgHousekeepingRate_add_rgExcessRate hx hψ2 hj _
    (((continuous_fluxMetricOp hψ2).comp (continuous_id.smul continuous_const)).continuousOn)
    fun τ _ ↦ fluxMetricForm_eq_inner_fluxMetricOp hψ2 (τ • j)

/-- Fixed-projection (`τ = 1`) Riemannian housekeeping dissipation rate
`∫_0^1 ‖π^c_{x, j}(j)‖²_{g^J_{x, τ j}} dτ`. -/
def fixedRgHousekeepingRate (H : OrientedHypergraph V E)
    (G : ℝ → EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E)
    (hG1 : IsMetricOperator (G 1)) (j : EuclideanSpace ℝ E) : ℝ :=
  ∫ τ in (0 : ℝ)..1, ⟪G τ (projCycle H (G 1) hG1 j), projCycle H (G 1) hG1 j⟫_ℝ

theorem fixedRgHousekeepingRate_def (H : OrientedHypergraph V E)
    (G : ℝ → EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E)
    (hG1 : IsMetricOperator (G 1)) (j : EuclideanSpace ℝ E) :
    fixedRgHousekeepingRate H G hG1 j =
      ∫ τ in (0 : ℝ)..1, ⟪G τ (projCycle H (G 1) hG1 j), projCycle H (G 1) hG1 j⟫_ℝ := by
  rw [fixedRgHousekeepingRate]

/-- Fixed-projection (`τ = 1`) Riemannian excess dissipation rate
`∫_0^1 ‖π^b_{x, j}(j)‖²_{g^J_{x, τ j}} dτ`. -/
def fixedRgExcessRate (H : OrientedHypergraph V E)
    (G : ℝ → EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E)
    (hG1 : IsMetricOperator (G 1)) (j : EuclideanSpace ℝ E) : ℝ :=
  ∫ τ in (0 : ℝ)..1, ⟪G τ (projBoundary H (G 1) hG1 j), projBoundary H (G 1) hG1 j⟫_ℝ

theorem fixedRgExcessRate_def (H : OrientedHypergraph V E)
    (G : ℝ → EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E)
    (hG1 : IsMetricOperator (G 1)) (j : EuclideanSpace ℝ E) :
    fixedRgExcessRate H G hG1 j =
      ∫ τ in (0 : ℝ)..1, ⟪G τ (projBoundary H (G 1) hG1 j), projBoundary H (G 1) hG1 j⟫_ℝ := by
  rw [fixedRgExcessRate]

/-- **Fixed-projection Riemannian dissipation identity**: decomposes `P.dissipationRate x j` into
`fixedRgHousekeepingRate + fixedRgExcessRate` plus the explicit ray cross-term
`2 * ∫_0^1 ⟪G τ (π^c j), π^b j⟫ dτ`. -/
theorem PerturbedHypergraphSystem.dissipationRate_eq_fixedRg_add_cross
    (P : PerturbedHypergraphSystem V E) {x : EuclideanSpace ℝ V} (hx : x ∈ P.stateSet)
    (hψ : ContDiff ℝ 2 (legendreDual (P.dualPot x))) {j : EuclideanSpace ℝ E}
    (hj : j = P.constitutiveFlux x)
    {G : ℝ → EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E}
    (hG : ∀ τ, IsMetricOperator (G τ)) (hG_cont : ContinuousOn G (Set.Icc 0 1))
    (hG_form : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u v,
      fluxMetricForm (P.dualPot x) (τ • j) u v = ⟪G τ u, v⟫_ℝ) :
    P.dissipationRate x j =
      fixedRgHousekeepingRate P.hypergraph G (hG 1) j +
        fixedRgExcessRate P.hypergraph G (hG 1) j +
        2 * ∫ τ in (0 : ℝ)..1,
          ⟪G τ (projCycle P.hypergraph (G 1) (hG 1) j),
            projBoundary P.hypergraph (G 1) (hG 1) j⟫_ℝ := by
  set jc := projCycle P.hypergraph (G 1) (hG 1) j
  set jb := projBoundary P.hypergraph (G 1) (hG 1) j
  have hint_c : IntervalIntegrable (fun τ ↦ ⟪G τ jc, jc⟫_ℝ) volume 0 1 :=
    ((hG_cont.clm_apply continuousOn_const).inner continuousOn_const).intervalIntegrable_of_Icc
      zero_le_one
  have hint_b : IntervalIntegrable (fun τ ↦ ⟪G τ jb, jb⟫_ℝ) volume 0 1 :=
    ((hG_cont.clm_apply continuousOn_const).inner continuousOn_const).intervalIntegrable_of_Icc
      zero_le_one
  have hint_cb : IntervalIntegrable (fun τ ↦ ⟪G τ jc, jb⟫_ℝ) volume 0 1 :=
    ((hG_cont.clm_apply continuousOn_const).inner continuousOn_const).intervalIntegrable_of_Icc
      zero_le_one
  rw [P.dissipationRate_eq_integral_fluxMetricNormSq hx hψ hj, fixedRgHousekeepingRate_def,
    fixedRgExcessRate_def, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hint_c hint_b,
    ← intervalIntegral.integral_add (hint_c.add hint_b) (hint_cb.const_mul 2)]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hτ
  have hj_split : j = jb + jc := (projBoundary_add_projCycle P.hypergraph (G 1) (hG 1) j).symm
  have hquad : ⟪G τ (jb + jc), jb + jc⟫_ℝ =
      ⟪G τ jc, jc⟫_ℝ + ⟪G τ jb, jb⟫_ℝ + 2 * ⟪G τ jc, jb⟫_ℝ := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, (hG τ).symm jb jc,
      real_inner_comm jb (G τ jc)]; ring
  rw [← hj_split] at hquad
  rw [fluxMetricNormSq_def, hG_form τ hτ j j, hquad]

/-- **Fixed-projection Velocity Split TUR**: under Loewner ray monotonicity on `[0, 1]`,
`velocityPrecision H (G 1) hG1 j ≤ fixedRgExcessRate H G hG1 j`. -/
theorem velocityPrecision_le_fixedRgExcessRate (H : OrientedHypergraph V E)
    {G : ℝ → EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E}
    (hG1 : IsMetricOperator (G 1)) (hG_cont : ContinuousOn G (Set.Icc 0 1))
    (hLoewner : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u, ⟪G 1 u, u⟫_ℝ ≤ ⟪G τ u, u⟫_ℝ)
    (j : EuclideanSpace ℝ E) :
    velocityPrecision H (G 1) hG1 j ≤ fixedRgExcessRate H G hG1 j := by
  set jb := projBoundary H (G 1) hG1 j
  have hint_b : IntervalIntegrable (fun τ ↦ ⟪G τ jb, jb⟫_ℝ) volume 0 1 :=
    ((hG_cont.clm_apply continuousOn_const).inner continuousOn_const).intervalIntegrable_of_Icc
      zero_le_one
  have hint := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_const (μ := volume)) hint_b fun τ hτ ↦ hLoewner τ hτ jb
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at hint
  rw [velocityPrecision_apply, fixedRgExcessRate_def]; exact hint

/-- **Fixed-projection Cycle Split TUR**: under Loewner ray monotonicity on `[0, 1]`,
`cyclePrecision H (G 1) hG1 j ≤ fixedRgHousekeepingRate H G hG1 j`. -/
theorem cyclePrecision_le_fixedRgHousekeepingRate (H : OrientedHypergraph V E)
    {G : ℝ → EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E}
    (hG1 : IsMetricOperator (G 1)) (hG_cont : ContinuousOn G (Set.Icc 0 1))
    (hLoewner : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u, ⟪G 1 u, u⟫_ℝ ≤ ⟪G τ u, u⟫_ℝ)
    (j : EuclideanSpace ℝ E) :
    cyclePrecision H (G 1) hG1 j ≤ fixedRgHousekeepingRate H G hG1 j := by
  set jc := projCycle H (G 1) hG1 j
  have hint_c : IntervalIntegrable (fun τ ↦ ⟪G τ jc, jc⟫_ℝ) volume 0 1 :=
    ((hG_cont.clm_apply continuousOn_const).inner continuousOn_const).intervalIntegrable_of_Icc
      zero_le_one
  have hint := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_const (μ := volume)) hint_c fun τ hτ ↦ hLoewner τ hτ jc
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at hint
  rw [cyclePrecision_apply, fixedRgHousekeepingRate_def]; exact hint

end InfinitesimalDecompositions

end Papers.arxiv_2510_27268
