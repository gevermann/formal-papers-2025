module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, "On a
   geometric extremum problem for convex cones", arXiv:2502.19381,
   https://arxiv.org/abs/2502.19381. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19381.BoundaryZero

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Boundary Infimum and Asymptotic Cone Segments

Formalization in Lean with standard axioms of the characterization of the infimal cross-section
volume at boundary points of a closed, salient, solid proper convex cone $K \subseteq E$ in a
finite-dimensional real inner product space $E$ with $\dim E \ge 2$ (publicly re-exporting
`BoundarySegment` and `BoundaryZero`).

## Main declarations

* `unique_boundaryHyperplane_of_mem_interior_preimage_frontier`,
  `infSectionVolume_le_minBoundaryConeSegmentVolume`,
  `infSectionVolume_eq_minBoundaryConeSegmentVolume_of_not_isMinOn`,
  `infSectionVolume_pos_of_exists_boundaryHyperplane`,
  `boundaryInfimum_of_mem_interior_preimage_frontier`: uniqueness of the boundary-interior
  hyperplane $T$, strict positivity $m_A > 0$, unconditional upper bound $m_A \le m'_A$, exact
  equality $m_A = m'_A$ when $m_A$ is not attained, and the degenerate centroid–projection relation
  $0 - A = \dim E \cdot (G - A)$.
* `nonnegOrthant_finThree_boundary_witness`: concrete witnesses on
  `ProperCone.nonnegOrthant (Fin 3)` at an interior point, an edge point, and a facet-interior
  point.

## Source correspondence

Formalizes Proposition 5 (`\label{geom5}`) of Section 2 of:
* Oleg Mushkarov and Nikolai Nikolov, *On a geometric extremum problem for convex cones*,
  arXiv:2502.19381 (`cone.tex`, lines 306–373), together with the degenerate case of `\eqref{main}`
  and the distance footnote (`BoundarySegment` and `BoundaryZero`).
-/

@[expose] public section

namespace Papers.arxiv_2502_19381

open MeasureTheory Measure Metric Set Filter
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

/-! ### Proposition 5(ii): boundary hyperplane uniqueness, positivity, and unattained equality -/

section BoundaryInfimumPositive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Uniqueness of the boundary supporting hyperplane: any two hyperplanes `T, T'`
containing `A ∈ frontier (K : Set E)` in the relative interior of `T.subtype ⁻¹' frontier K` and
`T'.subtype ⁻¹' frontier K` coincide: `T' = T`. -/
theorem unique_boundaryHyperplane_of_mem_interior_preimage_frontier {K : ProperCone ℝ E}
    (hint : (interior (K : Set E)).Nonempty) {A : E} (hA_fr : A ∈ frontier (K : Set E))
    {T T' : Submodule ℝ E}
    (hT_dim : Module.finrank ℝ T = Module.finrank ℝ E - 1)
    (hT'_dim : Module.finrank ℝ T' = Module.finrank ℝ E - 1)
    (hAT : A ∈ T) (hAT' : A ∈ T')
    (hA_int : (⟨A, hAT⟩ : T) ∈ interior ((T.subtype ⁻¹' frontier (K : Set E)) : Set T))
    (hA_int' : (⟨A, hAT'⟩ : T') ∈ interior ((T'.subtype ⁻¹' frontier (K : Set E)) : Set T')) :
    T' = T := by
  rw [← mem_interior_boundarySectionCone_iff_mem_interior_preimage_frontier hA_fr hAT] at hA_int
  rw [← mem_interior_boundarySectionCone_iff_mem_interior_preimage_frontier hA_fr hAT'] at hA_int'
  obtain ⟨n_T, _, hnT_dual, _, hT_eq⟩ :=
    exists_unit_inwardNormal_eq_orthogonal hint hA_fr hT_dim hAT hA_int
  have hT'_le : T' ≤ T := by
    rw [hT_eq]
    intro v hv
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hA_int')
    let t : ℝ := r / (2 * (‖v‖ + 1))
    have ht_pos : 0 < t := by positivity
    have hnorm_lt : t * ‖v‖ < r := by
      have hpos : 0 < ‖v‖ + 1 := by positivity
      calc t * ‖v‖ = (r / 2) * (‖v‖ / (‖v‖ + 1)) := by dsimp [t]; field_simp [hpos.ne']
        _ < (r / 2) * 1 := by gcongr; exact (div_lt_one hpos).mpr (lt_add_one _)
        _ < r := by linarith
    have hp : (⟨A, hAT'⟩ : T') + t • ⟨v, hv⟩ ∈ boundarySectionCone K T' :=
      hball (by simpa [Metric.mem_ball, dist_eq_norm, norm_smul,
        Real.norm_of_nonneg ht_pos.le] using hnorm_lt)
    have hm : (⟨A, hAT'⟩ : T') - t • ⟨v, hv⟩ ∈ boundarySectionCone K T' :=
      hball (by simpa [Metric.mem_ball, dist_eq_norm, norm_neg, norm_smul,
        Real.norm_of_nonneg ht_pos.le] using hnorm_lt)
    have hA_orth : ⟪n_T, A⟫ = 0 := by
      have hAT_orth := hT_eq ▸ hAT
      rwa [Submodule.mem_orthogonal_singleton_iff_inner_right] at hAT_orth
    have hp_K : A + t • v ∈ K := mem_boundarySectionCone.mp hp
    have hm_K : A - t • v ∈ K := mem_boundarySectionCone.mp hm
    have h1 : 0 ≤ ⟪n_T, A + t • v⟫ := by rw [real_inner_comm]; exact hnT_dual hp_K
    have h2 : 0 ≤ ⟪n_T, A - t • v⟫ := by rw [real_inner_comm]; exact hnT_dual hm_K
    rw [inner_add_right, real_inner_smul_right, hA_orth, zero_add] at h1
    rw [inner_sub_right, real_inner_smul_right, hA_orth, zero_sub] at h2
    have hzero : t * ⟪n_T, v⟫ = 0 := by linarith
    exact (mul_eq_zero.mp hzero).resolve_left ht_pos.ne'
  exact Submodule.eq_of_le_of_finrank_eq hT'_le (by rw [hT'_dim, hT_dim])

/-- Unconditional boundary upper bound: whenever `T` is a hyperplane containing
`A ∈ frontier (K : Set E)` in the relative interior of `T.subtype ⁻¹' frontier (K : Set E)`,
`infSectionVolume K A ≤ minBoundaryConeSegmentVolume K T A`. -/
theorem infSectionVolume_le_minBoundaryConeSegmentVolume {K : ProperCone ℝ E}
    (hn : 2 ≤ Module.finrank ℝ E) (hsal : (K : ConvexCone ℝ E).Salient)
    (hint : (interior (K : Set E)).Nonempty) {A : E}
    (hA_fr : A ∈ frontier (K : Set E))
    {T : Submodule ℝ E} (hT_dim : Module.finrank ℝ T = Module.finrank ℝ E - 1)
    (hAT : A ∈ T)
    (hA_int : (⟨A, hAT⟩ : T) ∈ interior ((T.subtype ⁻¹' frontier (K : Set E)) : Set T)) :
    infSectionVolume K A ≤ minBoundaryConeSegmentVolume K T A := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have : Nontrivial T := Module.nontrivial_of_finrank_pos (R := ℝ) (M := T) (by omega)
  rw [← mem_interior_boundarySectionCone_iff_mem_interior_preimage_frontier hA_fr hAT] at hA_int
  obtain ⟨n_T, hnT_norm, hnT_dual, _, hT_eq⟩ :=
    exists_unit_inwardNormal_eq_orthogonal hint hA_fr hT_dim hAT hA_int
  let K' := boundarySectionCone K T
  obtain ⟨b'₀, ⟨hb'₀_adm, _, hmin_eq, _⟩, _⟩ :=
    existsUnique_minBoundaryConeSegment hn hsal hT_dim hAT hA_int
  rw [← hmin_eq]
  let K'' : Set T := Convex.coneTruncated K' b'₀
  have hK''_comp : IsCompact K'' := Convex.isCompact_coneTruncated hb'₀_adm.1
  obtain ⟨δ', hδ'_pos, hδ'_bound⟩ :=
    K'.exists_pos_mul_norm_le_inner_of_mem_strictDualCone hb'₀_adm.1
  obtain ⟨C₀, hC₀_pos, hC₀_bound⟩ := exists_shift_lowerBound_on_sphere hδ'_pos hnT_dual
    (b₀ := (b'₀ : E)) fun y hy hy_orth ↦ by
      have hyT : y ∈ T := by
        rw [hT_eq]
        exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr hy_orth
      have hy_norm : ‖(⟨y, hyT⟩ : T)‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using hy.2
      have hle := hδ'_bound ⟨y, hyT⟩ hy.1
      rw [hy_norm, mul_one] at hle
      exact hle
  let π_T : E →L[ℝ] T := T.orthogonalProjectionOnto
  have hb₀_nT : ⟪(b'₀ : E), n_T⟫ = 0 := by
    have hb₀T : (b'₀ : E) ∈ (ℝ ∙ n_T)ᗮ := hT_eq ▸ b'₀.2
    exact (Submodule.mem_orthogonal_singleton_iff_inner_left).mp hb₀T
  have hA_nT : ⟪n_T, A⟫ = 0 := by
    have hAT' : A ∈ (ℝ ∙ n_T)ᗮ := hT_eq ▸ hAT
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hAT'
  let R_u : ℝ := 2 / δ'
  have hsec_bound : ∀ C : ℝ, C₀ ≤ C → ∀ x ∈ Convex.properConeSection K ((b'₀ : E) + C • n_T),
      ‖x‖ ≤ R_u ∧ ⟪(b'₀ : E), x⟫ ≤ 1 := by
    intro C hC x hx
    have hcoer := coercive_of_sphere_lowerBound (hC₀_bound C hC)
    have hx_norm : ‖x‖ ≤ R_u := by
      have hle := hcoer x hx.1
      rw [Convex.mem_coneHyperplane.mp hx.2] at hle
      have h1 : ‖x‖ ≤ 1 / (δ' / 2) := (le_div_iff₀ (half_pos hδ'_pos)).mpr (by linarith)
      dsimp [R_u]
      linarith [show 1 / (δ' / 2) = 2 / δ' by ring]
    have hx_b₀ : ⟪(b'₀ : E), x⟫ ≤ 1 := by
      have h1 : ⟪(b'₀ : E) + C • n_T, x⟫ = 1 := hx.2
      rw [inner_add_left, real_inner_smul_left] at h1
      have hn_x : 0 ≤ ⟪n_T, x⟫ := by rw [real_inner_comm]; exact hnT_dual hx.1
      nlinarith [mul_nonneg (hC₀_pos.trans_le hC).le hn_x]
    exact ⟨hx_norm, hx_b₀⟩
  have hstep_thick : ∀ δ > 0, infSectionVolume K A ≤ volume.real (Metric.cthickening δ K'') := by
    intro δ hδ
    let Bad_δ : Set E :=
      (K : Set E) ∩ Metric.closedBall (0 : E) R_u ∩ {x : E | ⟪(b'₀ : E), x⟫ ≤ 1} ∩
        π_T ⁻¹' (Metric.thickening δ K'')ᶜ
    have hBad_comp : IsCompact Bad_δ := by
      have hcl : IsClosed Bad_δ :=
        ((K.isClosed.inter isClosed_closedBall).inter
          (isClosed_le (continuous_const.inner continuous_id) continuous_const)).inter
          (Metric.isOpen_thickening.isClosed_compl.preimage π_T.continuous)
      exact (isCompact_closedBall (0 : E) R_u).of_isClosed_subset hcl fun _ hx ↦ hx.1.1.2
    have hBad_pos : ∀ x ∈ Bad_δ, 0 < ⟪n_T, x⟫ := by
      intro x hx
      have h0 : 0 ≤ ⟪n_T, x⟫ := by rw [real_inner_comm]; exact hnT_dual hx.1.1.1
      refine lt_of_le_of_ne h0 fun heq ↦ ?_
      have hxT : x ∈ T := by
        rw [hT_eq]
        exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr heq.symm
      have hproj_eq : π_T x = ⟨x, hxT⟩ := T.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hxT⟩
      have hmem_K'' : π_T x ∈ K'' := by rw [hproj_eq]; exact ⟨hx.1.1.1, hx.1.2⟩
      exact hx.2 (Metric.self_subset_thickening hδ K'' hmem_K'')
    obtain ⟨C_δ, hC_δ_ge₀, hC_δ_prop⟩ :
        ∃ C_δ : ℝ, C₀ ≤ C_δ ∧ ∀ C : ℝ, C_δ ≤ C →
          ∀ x ∈ Convex.properConeSection K ((b'₀ : E) + C • n_T),
            π_T x ∈ Metric.cthickening δ K'' := by
      rcases Bad_δ.eq_empty_or_nonempty with hBad_empty | hBad_ne
      · refine ⟨C₀, le_rfl, fun C hC x hx ↦ ?_⟩
        obtain ⟨hx_norm, hx_b₀⟩ := hsec_bound C hC x hx
        by_contra hnot
        have hx_bad : x ∈ Bad_δ :=
          ⟨⟨⟨hx.1, Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hx_norm)⟩,
            hx_b₀⟩, fun ht ↦ hnot (Metric.thickening_subset_cthickening δ K'' ht)⟩
        rw [hBad_empty] at hx_bad
        exact Set.notMem_empty x hx_bad
      · have hcont : Continuous fun z : E ↦ ⟪n_T, z⟫ := continuous_const.inner continuous_id
        obtain ⟨x_min, hx_min_mem, hx_min⟩ := hBad_comp.exists_isMinOn hBad_ne hcont.continuousOn
        let m_δ : ℝ := ⟪n_T, x_min⟫
        have hm_δ_pos : 0 < m_δ := hBad_pos x_min hx_min_mem
        refine ⟨max C₀ ((1 + ‖b'₀‖ * R_u) / m_δ + 1), le_max_left _ _, fun C hC x hx ↦ ?_⟩
        have hC_ge₀ : C₀ ≤ C := (le_max_left _ _).trans hC
        obtain ⟨hx_norm, hx_b₀⟩ := hsec_bound C hC_ge₀ x hx
        by_contra hnot
        have hx_bad : x ∈ Bad_δ :=
          ⟨⟨⟨hx.1, Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hx_norm)⟩,
            hx_b₀⟩, fun ht ↦ hnot (Metric.thickening_subset_cthickening δ K'' ht)⟩
        have hnx_min : m_δ ≤ ⟪n_T, x⟫ := hx_min hx_bad
        have h1 : ⟪(b'₀ : E) + C • n_T, x⟫ = 1 := hx.2
        rw [inner_add_left, real_inner_smul_left] at h1
        have hb₀_low : -(‖b'₀‖ * R_u) ≤ ⟪(b'₀ : E), x⟫ := by
          have := (abs_le.mp (abs_real_inner_le_norm (b'₀ : E) x)).1
          have hle : ‖(b'₀ : E)‖ * ‖x‖ ≤ ‖b'₀‖ * R_u :=
            mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
          linarith
        have hCm : 1 + ‖b'₀‖ * R_u < C * m_δ := by
          have hlt1 : (1 + ‖b'₀‖ * R_u) / m_δ < C :=
            lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans hC)
          exact (div_lt_iff₀ hm_δ_pos).mp hlt1
        have hCn : C * m_δ ≤ C * ⟪n_T, x⟫ :=
          mul_le_mul_of_nonneg_left hnx_min (hC₀_pos.trans_le hC_ge₀).le
        linarith
    have hvol_C : ∀ C : ℝ, max C_δ 1 ≤ C →
        infSectionVolume K A ≤
          (1 + ‖b'₀‖ / C) ^ (Module.finrank ℝ E - 1) * volume.real (Metric.cthickening δ K'') := by
      intro C hC
      have hC_ge_δ : C_δ ≤ C := (le_max_left _ _).trans hC
      have hC_ge₀ : C₀ ≤ C := hC_δ_ge₀.trans hC_ge_δ
      have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hC)
      let b_C : E := (b'₀ : E) + C • n_T
      have hb_C_adm : b_C ∈ admissibleVectors K A := by
        refine ⟨?_, ?_⟩
        · rw [ProperCone.mem_strictDualCone_iff_forall_pos]
          intro x hx hx0
          have hcoer := coercive_of_sphere_lowerBound (hC₀_bound C hC_ge₀)
          exact lt_of_lt_of_le (mul_pos (half_pos hδ'_pos) (norm_pos_iff.mpr hx0)) (hcoer x hx)
        · rw [Convex.mem_coneHyperplane, inner_add_left, real_inner_smul_left,
            show ⟪(b'₀ : E), A⟫ = ⟪b'₀, (⟨A, hAT⟩ : T)⟫ from rfl,
            Convex.mem_coneHyperplane.mp hb'₀_adm.2, hA_nT, mul_zero, add_zero]
      let ψ_C : T → E := fun z ↦ (z : E) + ((1 - ⟪b'₀, z⟫) / C) • n_T
      have hsec_sub : Convex.properConeSection K b_C ⊆ ψ_C '' Metric.cthickening δ K'' := by
        intro x hx
        refine ⟨π_T x, hC_δ_prop C hC_ge_δ x hx, ?_⟩
        have hx_diff : x - T.starProjection x ∈ (ℝ ∙ n_T)ᗮᗮ := by
          rw [← hT_eq]
          exact Submodule.sub_starProjection_mem_orthogonal x
        rw [Submodule.orthogonal_orthogonal] at hx_diff
        obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hx_diff
        have hx_eq : x = ((π_T x : T) : E) + s • n_T := by
          change x = T.starProjection x + s • n_T
          rw [hs]; abel
        have hs_val : s = (1 - ⟪b'₀, π_T x⟫) / C := by
          have h1 : ⟪b_C, x⟫ = 1 := hx.2
          conv_lhs at h1 =>
            rw [hx_eq, inner_add_right, inner_add_left, inner_add_left, real_inner_smul_left,
              real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
              show ⟪(b'₀ : E), ((π_T x : T) : E)⟫ = ⟪b'₀, π_T x⟫ from rfl,
              hb₀_nT, mul_zero, zero_add, real_inner_self_eq_norm_sq, hnT_norm, one_pow, mul_one]
          have hnT_proj : ⟪n_T, ((π_T x : T) : E)⟫ = 0 := by
            have hmem : ((π_T x : T) : E) ∈ (ℝ ∙ n_T)ᗮ := hT_eq ▸ (π_T x).2
            exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hmem
          rw [hnT_proj, mul_zero, add_zero] at h1
          exact eq_div_of_mul_eq hC_pos.ne' (by linarith)
        dsimp [ψ_C]
        change ((π_T x : T) : E) + ((1 - ⟪b'₀, π_T x⟫) / C) • n_T = x
        rw [← hs_val, ← hx_eq]
      let L_C : ℝ≥0 := ⟨1 + ‖b'₀‖ / C, by positivity⟩
      have hψ_lip : LipschitzWith L_C ψ_C := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro z₁ z₂
        rw [dist_eq_norm, dist_eq_norm]
        have hdiff : ψ_C z₁ - ψ_C z₂ =
            ((z₁ - z₂ : T) : E) - (⟪b'₀, z₁ - z₂⟫ / C) • n_T := by
          simp only [ψ_C, Submodule.coe_sub, inner_sub_right]
          module
        rw [hdiff]
        calc ‖((z₁ - z₂ : T) : E) - (⟪b'₀, z₁ - z₂⟫ / C) • n_T‖
            ≤ ‖((z₁ - z₂ : T) : E)‖ + ‖(⟪b'₀, z₁ - z₂⟫ / C) • n_T‖ := norm_sub_le _ _
          _ = ‖z₁ - z₂‖ + |⟪b'₀, z₁ - z₂⟫| / C * ‖n_T‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hC_pos]; rfl
          _ = ‖z₁ - z₂‖ + |⟪b'₀, z₁ - z₂⟫| / C := by rw [hnT_norm, mul_one]
          _ ≤ ‖z₁ - z₂‖ + (‖b'₀‖ * ‖z₁ - z₂‖) / C := by
              gcongr; exact abs_real_inner_le_norm _ _
          _ = (L_C : ℝ) * ‖z₁ - z₂‖ := by
              change ‖z₁ - z₂‖ + ‖b'₀‖ * ‖z₁ - z₂‖ / C = (1 + ‖b'₀‖ / C) * ‖z₁ - z₂‖
              ring
      have hfin : Module.finrank ℝ E - 1 = Module.finrank ℝ T := hT_dim.symm
      have h_haus : μHE[Module.finrank ℝ E - 1] (Convex.properConeSection K b_C) ≤
          (L_C : ℝ≥0∞) ^ (Module.finrank ℝ E - 1) *
            μHE[Module.finrank ℝ E - 1] (Metric.cthickening δ K'') := by
        refine (measure_mono hsec_sub).trans ?_
        exact (hψ_lip.lipschitzOnWith
          (s := Metric.cthickening δ K'')).euclideanHausdorffMeasure_image_le
          (Module.finrank ℝ E - 1)
      rw [hfin, InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := T)] at h_haus
      have hthick_lt : volume (Metric.cthickening δ K'') ≠ ⊤ :=
        hK''_comp.cthickening.measure_lt_top.ne
      have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hthick_lt) h_haus
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, ← hfin] at hreal
      have hvol_C_le : Convex.coneSectionVolume K b_C ≤
          (1 + ‖b'₀‖ / C) ^ (Module.finrank ℝ E - 1) *
            volume.real (Metric.cthickening δ K'') := by
        rw [show (L_C : ℝ) = 1 + ‖b'₀‖ / C from rfl] at hreal
        simpa [Convex.coneSectionVolume_def, Measure.real] using hreal
      exact (infSectionVolume_le_of_mem hb_C_adm).trans hvol_C_le
    have htend_C :
        Tendsto (fun C : ℝ ↦ (1 + ‖b'₀‖ / C) ^ (Module.finrank ℝ E - 1) *
            volume.real (Metric.cthickening δ K''))
          atTop (𝓝 (volume.real (Metric.cthickening δ K''))) := by
      have h1 : Tendsto (fun C : ℝ ↦ 1 + ‖b'₀‖ / C) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
      simpa using (h1.pow (Module.finrank ℝ E - 1)).mul_const
        (volume.real (Metric.cthickening δ K''))
    refine le_of_tendsto_of_tendsto tendsto_const_nhds htend_C ?_
    filter_upwards [Filter.eventually_ge_atTop (max C_δ 1)] with C hC
    exact hvol_C C hC
  let seq : ℕ → Set T := fun k ↦ Metric.cthickening ((k + 1 : ℝ)⁻¹) K''
  have hseq_meas : ∀ k, NullMeasurableSet (seq k) volume := fun _ ↦
    Metric.isClosed_cthickening.measurableSet.nullMeasurableSet
  have hseq_anti : Antitone seq := fun i j hij ↦
    Metric.cthickening_mono (inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)) K''
  have hseq_fin : ∃ k, volume (seq k) ≠ ⊤ := ⟨0, hK''_comp.cthickening.measure_lt_top.ne⟩
  have hseq_inter : (⋂ k : ℕ, seq k) = K'' := by
    have hs_sub : ∀ ε : ℝ, 0 < ε →
        (Set.range (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹)) ∩ Set.Ioc 0 ε).Nonempty := by
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      exact ⟨((k + 1 : ℝ)⁻¹), ⟨k, rfl⟩, by positivity, by simpa [one_div] using hk.le⟩
    have hcl := Metric.closure_eq_iInter_cthickening' K'' _ hs_sub
    rw [hK''_comp.isClosed.closure_eq] at hcl
    rw [hcl]
    ext x
    simp [seq]
  have htend_meas := MeasureTheory.tendsto_measure_iInter_atTop hseq_meas hseq_anti hseq_fin
  rw [hseq_inter] at htend_meas
  have htend_real :
      Tendsto (fun k : ℕ ↦ volume.real (seq k)) atTop (𝓝 (volume.real K'')) :=
    (ENNReal.tendsto_toReal (hK''_comp.measure_lt_top.ne)).comp htend_meas
  refine le_of_tendsto_of_tendsto tendsto_const_nhds htend_real (Eventually.of_forall fun k ↦ ?_)
  exact hstep_thick ((k + 1 : ℝ)⁻¹) (by positivity)

private lemma exists_seq_tendsto_infSectionVolume {K : ProperCone ℝ E} {A : E}
    (hne : (admissibleVectors K A).Nonempty) :
    ∃ b : ℕ → E, (∀ i, b i ∈ admissibleVectors K A) ∧
      Tendsto (fun i ↦ Convex.coneSectionVolume K (b i)) atTop (𝓝 (infSectionVolume K A)) := by
  let S : Set ℝ := Convex.coneSectionVolume K '' admissibleVectors K A
  have hS_ne : S.Nonempty := hne.image _
  have hS_bdd : BddBelow S :=
    ⟨0, by rintro _ ⟨b, _, rfl⟩; exact Convex.coneSectionVolume_nonneg K b⟩
  obtain ⟨u, _, hu_tend, hu_mem⟩ := exists_seq_tendsto_sInf hS_ne hS_bdd
  choose b hb_adm hb_eq using hu_mem
  refine ⟨b, hb_adm, ?_⟩
  simpa [infSectionVolume_def, hb_eq] using hu_tend

private lemma tendsto_norm_atTop_of_minimizing_not_exists_isMinOn {K : ProperCone ℝ E}
    (hn : 2 ≤ Module.finrank ℝ E) (hint : (interior (K : Set E)).Nonempty) {A : E}
    (hA0 : A ≠ 0) {b : ℕ → E} (hb_adm : ∀ i, b i ∈ admissibleVectors K A)
    (hb_tend : Tendsto (fun i ↦ Convex.coneSectionVolume K (b i)) atTop
      (𝓝 (infSectionVolume K A)))
    (hnot_min : ¬ ∃ b₀ ∈ admissibleVectors K A,
      IsMinOn (Convex.coneSectionVolume K) (admissibleVectors K A) b₀) :
    Tendsto (fun i ↦ ‖b i‖) atTop atTop := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  by_contra hnot
  rw [Filter.tendsto_atTop_atTop] at hnot
  push Not at hnot
  obtain ⟨R, hR⟩ := hnot
  have hfreq : ∃ᶠ i in atTop, ‖b i‖ < R := Filter.frequently_atTop.mpr hR
  obtain ⟨φ, hφ_mono, hφ_lt⟩ := Filter.extraction_of_frequently_atTop hfreq
  let M_V : ℝ := infSectionVolume K A + 1
  have hM_ev : ∀ᶠ k in atTop, Convex.coneSectionVolume K (b (φ k)) ≤ M_V := by
    have ht : Tendsto (fun k ↦ Convex.coneSectionVolume K (b (φ k))) atTop
        (𝓝 (infSectionVolume K A)) := hb_tend.comp hφ_mono.tendsto_atTop
    exact (ht.eventually (gt_mem_nhds (lt_add_one _))).mono fun k hk ↦ hk.le
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hM_ev
  let n : ℝ := Module.finrank ℝ E
  have hn_pos : 0 < n := Nat.cast_pos.mpr (by omega)
  have hA_norm_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA0
  let M_W : ℝ := M_V / (n * ‖A‖⁻¹)
  let C := admissibleVectors K A ∩ Metric.closedBall (0 : E) R ∩
    {x : E | volume.real (Convex.coneTruncated K x) ≤ M_W}
  have hC_closed : IsClosed C :=
    isClosed_admissible_inter_closedBall_coneTruncated_le hint hA0 R M_W
  have hC_comp : IsCompact C :=
    (isCompact_closedBall (0 : E) R).of_isClosed_subset hC_closed fun _ hx ↦ hx.1.2
  have hmem_C : ∀ k, b (φ (k + K₀)) ∈ C := by
    intro k
    have hV_le : Convex.coneSectionVolume K (b (φ (k + K₀))) ≤ M_V := hK₀ (k + K₀) (by omega)
    have hadm := hb_adm (φ (k + K₀))
    have hball : b (φ (k + K₀)) ∈ Metric.closedBall (0 : E) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hφ_lt (k + K₀)).le
    have hnorm_ge : ‖A‖⁻¹ ≤ ‖b (φ (k + K₀))‖ := by
      have h1 : 1 = ⟪b (φ (k + K₀)), A⟫ := (Convex.mem_coneHyperplane.mp hadm.2).symm
      have hcs : 1 ≤ ‖b (φ (k + K₀))‖ * ‖A‖ := h1.trans_le (real_inner_le_norm _ _)
      exact (inv_le_iff_one_le_mul₀ hA_norm_pos).mpr hcs
    have hW_eq := Convex.coneSectionVolume_eq_finrank_mul_norm_mul_volume_coneTruncated hint hadm.1
    have hW_le : volume.real (Convex.coneTruncated K (b (φ (k + K₀)))) ≤ M_W := by
      have h1 : n * ‖A‖⁻¹ * volume.real (Convex.coneTruncated K (b (φ (k + K₀)))) ≤ M_V := by
        calc n * ‖A‖⁻¹ * volume.real (Convex.coneTruncated K (b (φ (k + K₀))))
            ≤ n * ‖b (φ (k + K₀))‖ * volume.real (Convex.coneTruncated K (b (φ (k + K₀)))) := by
              gcongr
          _ = Convex.coneSectionVolume K (b (φ (k + K₀))) := hW_eq.symm
          _ ≤ M_V := hV_le
      exact (le_div_iff₀' (mul_pos hn_pos (inv_pos.mpr hA_norm_pos))).mpr h1
    exact ⟨⟨hadm, hball⟩, hW_le⟩
  obtain ⟨b₀, hb₀_C, ψ, hψ_mono, hψ_tend⟩ := hC_comp.tendsto_subseq hmem_C
  have hV_cont : ContinuousAt (Convex.coneSectionVolume K) b₀ :=
    (Convex.hasFDerivAt_coneSectionVolume hint hb₀_C.1.1.1).continuousAt
  have hV_lim1 : Tendsto (fun j ↦ Convex.coneSectionVolume K (b (φ (ψ j + K₀)))) atTop
      (𝓝 (Convex.coneSectionVolume K b₀)) := hV_cont.tendsto.comp hψ_tend
  have hcomp_mono : StrictMono (fun j ↦ φ (ψ j + K₀)) :=
    hφ_mono.comp fun a b hab ↦ Nat.add_lt_add_right (hψ_mono hab) K₀
  have hV_lim2 : Tendsto (fun j ↦ Convex.coneSectionVolume K (b (φ (ψ j + K₀)))) atTop
      (𝓝 (infSectionVolume K A)) := hb_tend.comp hcomp_mono.tendsto_atTop
  have hV_eq : Convex.coneSectionVolume K b₀ = infSectionVolume K A :=
    tendsto_nhds_unique hV_lim1 hV_lim2
  refine hnot_min ⟨b₀, hb₀_C.1.1, fun x hx ↦ ?_⟩
  rw [hV_eq]
  exact infSectionVolume_le_of_mem hx

/-- Unattained boundary infimum equality: if `infSectionVolume K A` is not attained on
`admissibleVectors K A`, then `infSectionVolume K A = minBoundaryConeSegmentVolume K T A`. -/
theorem infSectionVolume_eq_minBoundaryConeSegmentVolume_of_not_isMinOn {K : ProperCone ℝ E}
    (hn : 2 ≤ Module.finrank ℝ E) (hsal : (K : ConvexCone ℝ E).Salient)
    (hint : (interior (K : Set E)).Nonempty) {A : E}
    (hA_fr : A ∈ frontier (K : Set E)) (hA0 : A ≠ 0)
    {T : Submodule ℝ E} (hT_dim : Module.finrank ℝ T = Module.finrank ℝ E - 1)
    (hAT : A ∈ T)
    (hA_int : (⟨A, hAT⟩ : T) ∈ interior ((T.subtype ⁻¹' frontier (K : Set E)) : Set T))
    (hnot_min : ¬ ∃ b₀ ∈ admissibleVectors K A,
      IsMinOn (Convex.coneSectionVolume K) (admissibleVectors K A) b₀) :
    infSectionVolume K A = minBoundaryConeSegmentVolume K T A := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have : Nontrivial T := Module.nontrivial_of_finrank_pos (R := ℝ) (M := T) (by omega)
  refine le_antisymm
    (infSectionVolume_le_minBoundaryConeSegmentVolume hn hsal hint hA_fr hT_dim hAT hA_int) ?_
  rw [← mem_interior_boundarySectionCone_iff_mem_interior_preimage_frontier hA_fr hAT] at hA_int
  obtain ⟨n_T, hnT_norm, hnT_dual, hnT_int, hT_eq⟩ :=
    exists_unit_inwardNormal_eq_orthogonal hint hA_fr hT_dim hAT hA_int
  have hA_K : A ∈ K := by
    have hfr : frontier (K : Set E) = (K : Set E) \ interior (K : Set E) := by
      rw [frontier, K.isClosed.closure_eq]
    exact (hfr ▸ hA_fr).1
  have hA_notNegK : A ∉ -(K : Set E) := fun hneg ↦
    hsal A hA_K hA0 (Set.mem_neg.mp hneg)
  obtain ⟨b, hb_adm, hb_tend⟩ :=
    exists_seq_tendsto_infSectionVolume (nonempty_admissibleVectors_of_notMem_neg hsal hA_notNegK)
  have hb_norm_top :=
    tendsto_norm_atTop_of_minimizing_not_exists_isMinOn hn hint hA0 hb_adm hb_tend hnot_min
  let c : ℕ → E := fun i ↦ ‖b i‖⁻¹ • b i
  have hc_sph : ∀ i, c i ∈ Metric.sphere (0 : E) 1 := fun i ↦ by
    have hbi0 : b i ≠ 0 := ne_zero_of_mem_admissibleVectors (hb_adm i)
    have hbi_pos : 0 < ‖b i‖ := norm_pos_iff.mpr hbi0
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hbi_pos.le), inv_mul_cancel₀ hbi_pos.ne']
  obtain ⟨c_inf, hc_inf_sph, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq hc_sph
  have hc_inf_eq : c_inf = n_T := by
    have hc_inf_dual : c_inf ∈ ProperCone.innerDual (K : Set E) := by
      refine (ProperCone.innerDual (K : Set E)).isClosed.mem_of_tendsto hφ_tend
        (Eventually.of_forall fun k ↦ ?_)
      exact (ProperCone.innerDual (K : Set E)).smul_mem
        (K.strictDualCone_subset_innerDual (hb_adm (φ k)).1) (inv_nonneg.mpr (norm_nonneg _))
    have hc_inf_A : ⟪c_inf, A⟫ = 0 := by
      have h1 : ∀ k, ⟪c (φ k), A⟫ = ‖b (φ k)‖⁻¹ := fun k ↦ by
        rw [real_inner_smul_left, Convex.mem_coneHyperplane.mp (hb_adm (φ k)).2, mul_one]
      have ht1 : Tendsto (fun k ↦ ⟪c (φ k), A⟫) atTop (𝓝 ⟪c_inf, A⟫) :=
        hφ_tend.inner tendsto_const_nhds
      have ht2 : Tendsto (fun k ↦ ‖b (φ k)‖⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (hb_norm_top.comp hφ_mono.tendsto_atTop)
      simp_rw [h1] at ht1
      exact tendsto_nhds_unique ht1 ht2
    have hT_sub : T ≤ (ℝ ∙ c_inf)ᗮ := by
      intro x hx
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hA_int)
      let t : ℝ := r / (2 * (‖x‖ + 1))
      have ht_pos : 0 < t := by positivity
      have hnorm_lt : t * ‖x‖ < r := by
        have hpos : 0 < ‖x‖ + 1 := by positivity
        calc t * ‖x‖ = (r / 2) * (‖x‖ / (‖x‖ + 1)) := by dsimp [t]; field_simp [hpos.ne']
          _ < (r / 2) * 1 := by gcongr; exact (div_lt_one hpos).mpr (lt_add_one _)
          _ < r := by linarith
      have hp_T : (⟨A, hAT⟩ : T) + t • ⟨x, hx⟩ ∈ boundarySectionCone K T := hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht_pos.le]
        exact hnorm_lt)
      have hm_T : (⟨A, hAT⟩ : T) - t • ⟨x, hx⟩ ∈ boundarySectionCone K T := hball (by
        rw [Metric.mem_ball, dist_eq_norm,
          show (⟨A, hAT⟩ : T) - t • ⟨x, hx⟩ - ⟨A, hAT⟩ = -(t • ⟨x, hx⟩) by abel,
          norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
        exact hnorm_lt)
      have hp : A + t • x ∈ K := mem_boundarySectionCone.mp hp_T
      have hm : A - t • x ∈ K := mem_boundarySectionCone.mp hm_T
      have h1 : 0 ≤ ⟪c_inf, A + t • x⟫ := by rw [real_inner_comm]; exact hc_inf_dual hp
      have h2 : 0 ≤ ⟪c_inf, A - t • x⟫ := by rw [real_inner_comm]; exact hc_inf_dual hm
      rw [inner_add_right, real_inner_smul_right, hc_inf_A, zero_add] at h1
      rw [inner_sub_right, real_inner_smul_right, hc_inf_A, zero_sub] at h2
      have hzero : t * ⟪c_inf, x⟫ = 0 := by linarith
      exact (mul_eq_zero.mp hzero).resolve_left ht_pos.ne'
    have hc_inf_ne : c_inf ≠ 0 := by
      intro h0; simp [h0] at hc_inf_sph
    have hc_inf_span : c_inf ∈ ℝ ∙ n_T := by
      have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ c_inf)
      rw [finrank_span_singleton hc_inf_ne] at hadd
      have hdim_eq : Module.finrank ℝ T = Module.finrank ℝ (ℝ ∙ c_inf)ᗮ := by
        rw [hT_dim, ← hadd, Nat.add_sub_cancel_left]
      have hTeq : T = (ℝ ∙ c_inf)ᗮ := Submodule.eq_of_le_of_finrank_eq hT_sub hdim_eq
      rw [hT_eq] at hTeq
      have hsub_orth : (ℝ ∙ n_T)ᗮᗮ = (ℝ ∙ c_inf)ᗮᗮ := congrArg Submodule.orthogonal hTeq
      rw [Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal] at hsub_orth
      rw [hsub_orth]
      exact Submodule.mem_span_singleton_self c_inf
    obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hc_inf_span
    have hc_norm : ‖c_inf‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hc_inf_sph
    have hα_abs : |α| = 1 := by
      rw [← hα, norm_smul, Real.norm_eq_abs, hnT_norm, mul_one] at hc_norm
      exact hc_norm
    obtain ⟨x₀, hx₀⟩ := id hint
    have hx₀_pos : 0 < ⟪n_T, x₀⟫ := hnT_int x₀ hx₀
    have hx₀_nonneg : 0 ≤ ⟪c_inf, x₀⟫ := by
      rw [real_inner_comm]
      exact hc_inf_dual (interior_subset hx₀)
    rw [← hα, real_inner_smul_left] at hx₀_nonneg
    have hα_nonneg : 0 ≤ α := nonneg_of_mul_nonneg_left hx₀_nonneg hx₀_pos
    have hα1 : α = 1 := by
      rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp hα_abs with h | h <;> linarith
    rw [← hα, hα1, one_smul]
  rw [hc_inf_eq] at hφ_tend
  let π_T : E →L[ℝ] T := T.orthogonalProjectionOnto
  let b' : ℕ → T := fun k ↦ π_T (b (φ k))
  let s : ℕ → ℝ := fun k ↦ ⟪n_T, b (φ k)⟫
  have hb_decomp : ∀ k, b (φ k) = ((b' k : T) : E) + s k • n_T := fun k ↦ by
    have hdiff : b (φ k) - T.starProjection (b (φ k)) ∈ (ℝ ∙ n_T)ᗮᗮ := by
      rw [← hT_eq]
      exact Submodule.sub_starProjection_mem_orthogonal (b (φ k))
    rw [Submodule.orthogonal_orthogonal] at hdiff
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hdiff
    have h1 : b (φ k) = ((b' k : T) : E) + t • n_T := by
      change b (φ k) = T.starProjection (b (φ k)) + t • n_T
      rw [ht]; abel
    have hnt_b' : ⟪n_T, ((b' k : T) : E)⟫ = 0 := by
      have hmem : ((b' k : T) : E) ∈ (ℝ ∙ n_T)ᗮ := hT_eq ▸ (b' k).2
      exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hmem
    have ht_eq : s k = t := by
      dsimp [s]
      conv_lhs => rw [h1, inner_add_right, hnt_b', zero_add, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hnT_norm, one_pow, mul_one]
    rw [ht_eq]
    exact h1
  let K' := boundarySectionCone K T
  have hA_nT : ⟪n_T, A⟫ = 0 := by
    have hmem : A ∈ (ℝ ∙ n_T)ᗮ := hT_eq ▸ hAT
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hmem
  have hb'_adm : ∀ k, b' k ∈ admissibleVectors K' ⟨A, hAT⟩ := fun k ↦ by
    refine ⟨?_, ?_⟩
    · rw [ProperCone.mem_strictDualCone_iff_forall_pos]
      intro y hy hy0
      have hy_orth : ⟪n_T, (y : E)⟫ = 0 := by
        have hmem : (y : E) ∈ (ℝ ∙ n_T)ᗮ := hT_eq ▸ y.2
        exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hmem
      have heq : ⟪b' k, y⟫ = ⟪b (φ k), (y : E)⟫ := by
        change ⟪((b' k : T) : E), (y : E)⟫ = _
        have h1 : ⟪b (φ k), (y : E)⟫ = ⟪((b' k : T) : E), (y : E)⟫ + s k * ⟪n_T, (y : E)⟫ := by
          conv_lhs => rw [hb_decomp k, inner_add_left, real_inner_smul_left]
        rw [hy_orth, mul_zero, add_zero] at h1
        exact h1.symm
      rw [heq]
      exact K.inner_mem_strictDualCone_pos (hb_adm (φ k)).1 (mem_boundarySectionCone.mp hy)
        (fun h0 ↦ hy0 (Subtype.ext h0))
    · rw [Convex.mem_coneHyperplane]
      change ⟪((b' k : T) : E), A⟫ = 1
      have h1 : ⟪b (φ k), A⟫ = ⟪((b' k : T) : E), A⟫ + s k * ⟪n_T, A⟫ := by
        conv_lhs => rw [hb_decomp k, inner_add_left, real_inner_smul_left]
      rw [hA_nT, mul_zero, add_zero, Convex.mem_coneHyperplane.mp (hb_adm (φ k)).2] at h1
      exact h1.symm
  obtain ⟨d_A, hd_A_pos, hd_A_bound⟩ :=
    exists_pos_le_norm_orthProjOriginHyperplane_of_mem_interior hA_int
  have hb'_norm_bound : ∀ k, ‖b' k‖ ≤ d_A⁻¹ := fun k ↦ by
    have h := hd_A_bound (b' k) (hb'_adm k)
    rw [Convex.norm_orthProjOriginHyperplane, ← one_div, le_div_iff₀ (by
      exact norm_pos_iff.mpr (ne_zero_of_mem_admissibleVectors (hb'_adm k)))] at h
    rw [← one_div, le_div_iff₀ hd_A_pos]
    linarith
  obtain ⟨x₀, hx₀⟩ := id hint
  have hx₀_pos : 0 < ⟪n_T, x₀⟫ := hnT_int x₀ hx₀
  have hx₀_ne : x₀ ≠ 0 := by intro h0; simp [h0] at hx₀_pos
  let X : ℕ → E := fun k ↦ (⟪b (φ k), x₀⟫)⁻¹ • x₀
  let O : ℕ → T := fun k ↦ π_T (X k)
  have hX_sec : ∀ k, X k ∈ Convex.properConeSection K (b (φ k)) := fun k ↦ by
    have hbx₀ : 0 < ⟪b (φ k), x₀⟫ :=
      K.inner_mem_strictDualCone_pos (hb_adm (φ k)).1 (interior_subset hx₀) hx₀_ne
    exact ⟨K.smul_mem (interior_subset hx₀) (inv_nonneg.mpr hbx₀.le), by
      rw [Convex.mem_coneHyperplane, real_inner_smul_right, inv_mul_cancel₀ hbx₀.ne']⟩
  have hX_tend : Tendsto X atTop (𝓝 0) := by
    have hden_top : Tendsto (fun k ↦ ⟪b (φ k), x₀⟫) atTop atTop := by
      have h_eq : ∀ k, ⟪b (φ k), x₀⟫ = ‖b (φ k)‖ * ⟪c (φ k), x₀⟫ := fun k ↦ by
        dsimp [c]
        have hbi0 : b (φ k) ≠ 0 := ne_zero_of_mem_admissibleVectors (hb_adm (φ k))
        rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hbi0),
          one_mul]
      simp_rw [h_eq]
      exact (hb_norm_top.comp hφ_mono.tendsto_atTop).atTop_mul_pos hx₀_pos
        (hφ_tend.inner tendsto_const_nhds)
    simpa using (tendsto_inv_atTop_zero.comp hden_top).smul_const x₀
  have hO_tend : Tendsto O atTop (𝓝 0) := by
    simpa [O, Function.comp_def] using π_T.continuous.continuousAt.tendsto.comp hX_tend
  have hdet_tend : Tendsto (fun k ↦ |1 - ⟪b' k, O k⟫|) atTop (𝓝 1) := by
    have hinner_zero : Tendsto (fun k ↦ ⟪b' k, O k⟫) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop] at hO_tend ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hO_tend (ε * d_A) (mul_pos hε hd_A_pos)
      refine ⟨N, fun k hk ↦ ?_⟩
      have hOk := hN k hk
      rw [dist_zero_right] at hOk ⊢
      calc |⟪b' k, O k⟫| ≤ ‖b' k‖ * ‖O k‖ := abs_real_inner_le_norm _ _
        _ ≤ d_A⁻¹ * ‖O k‖ := mul_le_mul_of_nonneg_right (hb'_norm_bound k) (norm_nonneg _)
        _ < d_A⁻¹ * (ε * d_A) := mul_lt_mul_of_pos_left hOk (inv_pos.mpr hd_A_pos)
        _ = ε := by field_simp [hd_A_pos.ne']
    have hsub_one : Tendsto (fun k ↦ 1 - ⟪b' k, O k⟫) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hinner_zero
    simpa using hsub_one.abs
  have hineq_k : ∀ k,
      |1 - ⟪b' k, O k⟫| * minBoundaryConeSegmentVolume K T A ≤
        Convex.coneSectionVolume K (b (φ k)) := by
    intro k
    let K''_k : Set T := Convex.coneTruncated K' (b' k)
    have hm_le : minBoundaryConeSegmentVolume K T A ≤ volume.real K''_k := by
      rw [minBoundaryConeSegmentVolume_eq_sInf_of_mem K hAT]
      exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact MeasureTheory.measureReal_nonneg⟩
        ⟨b' k, hb'_adm k, rfl⟩
    let L_k : T →ₗ[ℝ] T :=
      { toFun := fun y : T ↦ y - ⟪b' k, y⟫ • O k
        map_add' := fun y₁ y₂ ↦ by rw [inner_add_right, add_smul]; abel
        map_smul' := fun r y ↦ by
          rw [real_inner_smul_right, RingHom.id_apply, smul_sub, smul_smul] }
    let φ_k : T → T := fun y ↦ y + (1 - ⟪b' k, y⟫) • O k
    have hφ_eq : ∀ y : T, φ_k y = O k + L_k y := fun y ↦ by
      simp only [φ_k, L_k, LinearMap.coe_mk, AddHom.coe_mk]
      rw [sub_smul, one_smul]
      abel
    have himg_vol : volume.real (φ_k '' K''_k) = |1 - ⟪b' k, O k⟫| * volume.real K''_k := by
      have himg_eq : φ_k '' K''_k = (fun z : T ↦ O k + z) '' (L_k '' K''_k) := by
        ext z
        refine ⟨?_, ?_⟩
        · rintro ⟨y, hy, rfl⟩; exact ⟨L_k y, ⟨y, hy, rfl⟩, (hφ_eq y).symm⟩
        · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, hφ_eq y⟩
      have hadd_eq : (fun z : T ↦ O k + z) '' (L_k '' K''_k) =
          (fun z : T ↦ -(O k) + z) ⁻¹' (L_k '' K''_k) := by
        ext z
        exact ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw, fun hz ↦ ⟨-(O k) + z, hz, by simp⟩⟩
      rw [Measure.real, himg_eq, hadd_eq, measure_preimage_add,
        Measure.addHaar_image_linearMap, det_sub_inner_smul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (abs_nonneg _)]
      rfl
    have himg_sub : φ_k '' K''_k ⊆ π_T '' Convex.properConeSection K (b (φ k)) := by
      rintro _ ⟨y, hy, rfl⟩
      let t : ℝ := ⟪b' k, y⟫
      have ht_le : t ≤ 1 := hy.2
      let w : E := (1 - t) • X k + (y : E)
      have hw_sec : w ∈ Convex.properConeSection K (b (φ k)) := by
        refine ⟨K.add_mem (K.smul_mem (hX_sec k).1 (sub_nonneg.mpr ht_le))
          (mem_boundarySectionCone.mp hy.1), ?_⟩
        have hy_nT : ⟪n_T, (y : E)⟫ = 0 := by
          have hmem : (y : E) ∈ (ℝ ∙ n_T)ᗮ := hT_eq ▸ y.2
          exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hmem
        have hby : ⟪b (φ k), (y : E)⟫ = t := by
          conv_lhs => rw [hb_decomp k, inner_add_left, real_inner_smul_left, hy_nT, mul_zero,
            add_zero]
          rfl
        rw [Convex.mem_coneHyperplane, inner_add_right, real_inner_smul_right,
          Convex.mem_coneHyperplane.mp (hX_sec k).2, hby]
        ring
      have hw_proj : π_T w = φ_k y := by
        have hy_proj : π_T (y : E) = y := T.orthogonalProjectionOnto_mem_subspace_eq_self y
        dsimp [w, φ_k, t, O]
        rw [map_add, map_smul, hy_proj, add_comm]
      exact ⟨w, hw_sec, hw_proj⟩
    have hπ_lip : LipschitzWith 1 π_T := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x₁ x₂
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← map_sub]
      exact T.norm_orthogonalProjectionOnto_apply_le _
    have hπ_haus : volume.real (π_T '' Convex.properConeSection K (b (φ k))) ≤
        Convex.coneSectionVolume K (b (φ k)) := by
      have hfin : Module.finrank ℝ E - 1 = Module.finrank ℝ T := hT_dim.symm
      have h_haus : μHE[Module.finrank ℝ E - 1] (π_T '' Convex.properConeSection K (b (φ k))) ≤
          ((1 : ℝ≥0) : ℝ≥0∞) ^ (Module.finrank ℝ E - 1) *
            μHE[Module.finrank ℝ E - 1] (Convex.properConeSection K (b (φ k))) :=
        (hπ_lip.lipschitzOnWith
          (s := Convex.properConeSection K (b (φ k)))).euclideanHausdorffMeasure_image_le
          (Module.finrank ℝ E - 1)
      rw [hfin, InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := T),
        ENNReal.coe_one, one_pow, one_mul] at h_haus
      have hsec_lt : μHE[Module.finrank ℝ T] (Convex.properConeSection K (b (φ k))) ≠ ⊤ := by
        rw [← hfin]
        exact (Convex.measure_coneSection_lt_top hint (hb_adm (φ k)).1).ne
      have hreal := ENNReal.toReal_mono hsec_lt h_haus
      rw [← hfin] at hreal
      simpa [Convex.coneSectionVolume_def, Measure.real] using hreal
    have hvol_mono : volume.real (φ_k '' K''_k) ≤
        volume.real (π_T '' Convex.properConeSection K (b (φ k))) := by
      have hcomp_img : IsCompact (π_T '' Convex.properConeSection K (b (φ k))) :=
        (Convex.isCompact_coneSection (hb_adm (φ k)).1).image π_T.continuous
      exact MeasureTheory.measureReal_mono himg_sub hcomp_img.measure_lt_top.ne
    calc |1 - ⟪b' k, O k⟫| * minBoundaryConeSegmentVolume K T A
        ≤ |1 - ⟪b' k, O k⟫| * volume.real K''_k :=
          mul_le_mul_of_nonneg_left hm_le (abs_nonneg _)
      _ = volume.real (φ_k '' K''_k) := himg_vol.symm
      _ ≤ volume.real (π_T '' Convex.properConeSection K (b (φ k))) := hvol_mono
      _ ≤ Convex.coneSectionVolume K (b (φ k)) := hπ_haus
  have hlim_left : Tendsto (fun k ↦ |1 - ⟪b' k, O k⟫| * minBoundaryConeSegmentVolume K T A) atTop
      (𝓝 (minBoundaryConeSegmentVolume K T A)) := by
    simpa using hdet_tend.mul_const (minBoundaryConeSegmentVolume K T A)
  have hlim_right : Tendsto (fun k ↦ Convex.coneSectionVolume K (b (φ k))) atTop
      (𝓝 (infSectionVolume K A)) := hb_tend.comp hφ_mono.tendsto_atTop
  exact le_of_tendsto_of_tendsto hlim_left hlim_right (Eventually.of_forall hineq_k)

/-- Strict positivity of the boundary infimal cross-section volume: whenever
`A ∈ frontier (K : Set E) \ {0}` admits a hyperplane `T` containing `A` in the relative interior of
`T.subtype ⁻¹' frontier (K : Set E)`, `0 < infSectionVolume K A`. -/
theorem infSectionVolume_pos_of_exists_boundaryHyperplane {K : ProperCone ℝ E}
    (hn : 2 ≤ Module.finrank ℝ E) (hsal : (K : ConvexCone ℝ E).Salient)
    (hint : (interior (K : Set E)).Nonempty) {A : E}
    (hA_fr : A ∈ frontier (K : Set E)) (hA0 : A ≠ 0)
    {T : Submodule ℝ E} (hT_dim : Module.finrank ℝ T = Module.finrank ℝ E - 1)
    (hAT : A ∈ T)
    (hA_int : (⟨A, hAT⟩ : T) ∈ interior ((T.subtype ⁻¹' frontier (K : Set E)) : Set T)) :
    0 < infSectionVolume K A := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have : Nontrivial T := Module.nontrivial_of_finrank_pos (R := ℝ) (M := T) (by omega)
  by_cases hmin : ∃ b₀ ∈ admissibleVectors K A,
      IsMinOn (Convex.coneSectionVolume K) (admissibleVectors K A) b₀
  · obtain ⟨b₀, hb₀, hb₀_min⟩ := hmin
    have heq : infSectionVolume K A = Convex.coneSectionVolume K b₀ :=
      le_antisymm (infSectionVolume_le_of_mem hb₀)
        (le_infSectionVolume_of_forall ⟨b₀, hb₀⟩ fun _ hb ↦ hb₀_min hb)
    rw [heq]
    exact Convex.coneSectionVolume_pos hint hb₀.1
  · rw [infSectionVolume_eq_minBoundaryConeSegmentVolume_of_not_isMinOn
      hn hsal hint hA_fr hA0 hT_dim hAT hA_int hmin]
    have hA_int' := (mem_interior_boundarySectionCone_iff_mem_interior_preimage_frontier
      hA_fr hAT).mpr hA_int
    obtain ⟨b'₀, ⟨hb'₀_adm, _, hmin_eq, _⟩, _⟩ :=
      existsUnique_minBoundaryConeSegment hn hsal hT_dim hAT hA_int'
    rw [← hmin_eq]
    have hreg := isRegular_boundarySectionCone hsal hAT hA_int'
    exact Convex.volume_coneTruncated_pos hreg.isSolid.interior_nonempty hb'₀_adm.1

/-- Characterization of `infSectionVolume K A` when a hyperplane `T` contains
`A ∈ frontier (K : Set E) \ {0}` in the relative interior of `T.subtype ⁻¹' frontier (K : Set E)`:
- `T` is unique among all such hyperplanes;
- `0 < infSectionVolume K A`;
- `infSectionVolume K A ≤ minBoundaryConeSegmentVolume K T A`;
- when `infSectionVolume K A` is not attained on `admissibleVectors K A`,
  `infSectionVolume K A = minBoundaryConeSegmentVolume K T A`; and
- there is a unique boundary minimizer `b'₀` attaining `minBoundaryConeSegmentVolume K T A`, at
  which the degenerate centroid relation `(0 : E) - A = (finrank ℝ E : ℝ) • ((G : E) - A)` holds. -/
theorem boundaryInfimum_of_mem_interior_preimage_frontier {K : ProperCone ℝ E}
    (hn : 2 ≤ Module.finrank ℝ E) (hsal : (K : ConvexCone ℝ E).Salient)
    (hint : (interior (K : Set E)).Nonempty) {A : E}
    (hA_fr : A ∈ frontier (K : Set E)) (hA0 : A ≠ 0)
    {T : Submodule ℝ E} (hT_dim : Module.finrank ℝ T = Module.finrank ℝ E - 1)
    (hAT : A ∈ T)
    (hA_int : (⟨A, hAT⟩ : T) ∈ interior ((T.subtype ⁻¹' frontier (K : Set E)) : Set T)) :
    (∀ T' : Submodule ℝ E, Module.finrank ℝ T' = Module.finrank ℝ E - 1 →
        ∀ hAT' : A ∈ T',
          (⟨A, hAT'⟩ : T') ∈ interior ((T'.subtype ⁻¹' frontier (K : Set E)) : Set T') → T' = T) ∧
      0 < infSectionVolume K A ∧
      infSectionVolume K A ≤ minBoundaryConeSegmentVolume K T A ∧
      ((¬ ∃ b₀ ∈ admissibleVectors K A,
          IsMinOn (Convex.coneSectionVolume K) (admissibleVectors K A) b₀) →
        infSectionVolume K A = minBoundaryConeSegmentVolume K T A) ∧
      (∃! b'₀ : T,
        b'₀ ∈ admissibleVectors (boundarySectionCone K T) ⟨A, hAT⟩ ∧
          IsMinOn (fun b' : T ↦ volume.real (Convex.coneTruncated (boundarySectionCone K T) b'))
            (admissibleVectors (boundarySectionCone K T) ⟨A, hAT⟩) b'₀ ∧
          volume.real (Convex.coneTruncated (boundarySectionCone K T) b'₀) =
            minBoundaryConeSegmentVolume K T A ∧
          (let G : T :=
              (volume.real (Convex.coneTruncated (boundarySectionCone K T) b'₀))⁻¹ •
                ∫ x in Convex.coneTruncated (boundarySectionCone K T) b'₀, x;
            (0 : E) - A = (Module.finrank ℝ E : ℝ) • ((G : E) - A))) := by
  have hA_int' := (mem_interior_boundarySectionCone_iff_mem_interior_preimage_frontier
    hA_fr hAT).mpr hA_int
  refine ⟨fun T' hT'_dim hAT' hA_int'_pre ↦
      unique_boundaryHyperplane_of_mem_interior_preimage_frontier hint hA_fr hT_dim hT'_dim
        hAT hAT' hA_int hA_int'_pre,
    infSectionVolume_pos_of_exists_boundaryHyperplane hn hsal hint hA_fr hA0 hT_dim hAT hA_int,
    infSectionVolume_le_minBoundaryConeSegmentVolume hn hsal hint hA_fr hT_dim hAT hA_int,
    fun hnot ↦ infSectionVolume_eq_minBoundaryConeSegmentVolume_of_not_isMinOn
      hn hsal hint hA_fr hA0 hT_dim hAT hA_int hnot,
    existsUnique_minBoundaryConeSegment hn hsal hT_dim hAT hA_int'⟩

end BoundaryInfimumPositive

/-! ### Concrete witnesses on the 3D nonnegative orthant -/

section Witnesses

/-- Concrete non-vacuity and negative witnesses on `EuclideanSpace ℝ (Fin 3)` with
`ProperCone.nonnegOrthant (Fin 3)`:
- Distance lower-bound witness on the interior point `!₂[1, 1, 1]`: uniform positive distance
  lower bound for `Metric.infDist 0 (Convex.coneHyperplane b)` and
  `‖Convex.orthProjOriginHyperplane b‖`;
- Edge point `!₂[1, 0, 0]`: no hyperplane contains it in the relative boundary interior, so
  `infSectionVolume K !₂[1, 0, 0] = 0` and no minimizer exists;
- Facet-interior point `!₂[1, 1, 0]`: `T₀ := (ℝ ∙ (!₂[0, 0, 1] : _))ᗮ` is the unique
  boundary-interior hyperplane, `0 < infSectionVolume K !₂[1, 1, 0]`, no minimizer exists on
  `admissibleVectors K !₂[1, 1, 0]`, `infSectionVolume K !₂[1, 1, 0]` equals
  `minBoundaryConeSegmentVolume K T₀ !₂[1, 1, 0]`, and the unique boundary segment minimizer `b'₀`
  satisfies `(0 : _) - !₂[1, 1, 0] = 3 • ((G : _) - !₂[1, 1, 0])`. -/
theorem nonnegOrthant_finThree_boundary_witness :
    let E := EuclideanSpace ℝ (Fin 3)
    let K := ProperCone.nonnegOrthant (Fin 3)
    let T₀ : Submodule ℝ E := (ℝ ∙ (!₂[0, 0, 1] : E))ᗮ
    (∃ d_A > 0, ∀ b ∈ admissibleVectors K !₂[1, 1, 1],
        d_A ≤ Metric.infDist (0 : E) (Convex.coneHyperplane b) ∧
          d_A ≤ ‖Convex.orthProjOriginHyperplane b‖) ∧
      (infSectionVolume K !₂[1, 0, 0] = 0 ∧
        ¬ ∃ b₀ ∈ admissibleVectors K !₂[1, 0, 0],
          IsMinOn (Convex.coneSectionVolume K) (admissibleVectors K !₂[1, 0, 0]) b₀) ∧
      ((∀ T' : Submodule ℝ E, Module.finrank ℝ T' = 2 →
          ∀ hAT' : (!₂[1, 1, 0] : E) ∈ T',
            (⟨!₂[1, 1, 0], hAT'⟩ : T') ∈ interior ((T'.subtype ⁻¹' frontier (K : Set E)) : Set T') →
              T' = T₀) ∧
        0 < infSectionVolume K !₂[1, 1, 0] ∧
        (¬ ∃ b₀ ∈ admissibleVectors K !₂[1, 1, 0],
          IsMinOn (Convex.coneSectionVolume K) (admissibleVectors K !₂[1, 1, 0]) b₀) ∧
        infSectionVolume K !₂[1, 1, 0] = minBoundaryConeSegmentVolume K T₀ !₂[1, 1, 0] ∧
        ∃! b'₀ : T₀,
          b'₀ ∈ admissibleVectors (boundarySectionCone K T₀) ⟨!₂[1, 1, 0], by
            rw [Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply,
              Fin.sum_univ_three]
            norm_num⟩ ∧
          IsMinOn (fun b' : T₀ ↦ volume.real (Convex.coneTruncated (boundarySectionCone K T₀) b'))
            (admissibleVectors (boundarySectionCone K T₀) ⟨!₂[1, 1, 0], by
              rw [Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply,
                Fin.sum_univ_three]
              norm_num⟩) b'₀ ∧
          volume.real (Convex.coneTruncated (boundarySectionCone K T₀) b'₀) =
            minBoundaryConeSegmentVolume K T₀ !₂[1, 1, 0] ∧
          (let G : T₀ :=
              (volume.real (Convex.coneTruncated (boundarySectionCone K T₀) b'₀))⁻¹ •
                ∫ x in Convex.coneTruncated (boundarySectionCone K T₀) b'₀, x;
            (0 : E) - !₂[1, 1, 0] = (3 : ℝ) • ((G : E) - !₂[1, 1, 0]))) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let K := ProperCone.nonnegOrthant (Fin 3)
  let T₀ : Submodule ℝ E := (ℝ ∙ (!₂[0, 0, 1] : E))ᗮ
  have hn : 2 ≤ Module.finrank ℝ E := by rw [finrank_euclideanSpace_fin]; norm_num
  have hsal : (K : ConvexCone ℝ E).Salient :=
    ProperCone.isSalient_iff_salient_toConvexCone.mp
      (ProperCone.isRegular_nonnegOrthant (Fin 3)).isSalient
  have hint : (interior (K : Set E)).Nonempty :=
    (ProperCone.isRegular_nonnegOrthant (Fin 3)).isSolid.interior_nonempty
  have hfoot : ∃ d_A > 0, ∀ b ∈ admissibleVectors K !₂[1, 1, 1],
      d_A ≤ Metric.infDist (0 : E) (Convex.coneHyperplane b) ∧
        d_A ≤ ‖Convex.orthProjOriginHyperplane b‖ := by
    have hA1_int : (!₂[1, 1, 1] : E) ∈ interior (K : Set E) :=
      ProperCone.mem_interior_nonnegOrthant_iff.mpr fun i ↦ by fin_cases i <;> norm_num
    obtain ⟨d_A, hd_pos, hbound⟩ :=
      exists_pos_le_norm_orthProjOriginHyperplane_of_mem_interior hA1_int
    refine ⟨d_A, hd_pos, fun b hb ↦ ?_⟩
    rw [infDist_zero_coneHyperplane_eq (ne_zero_of_mem_admissibleVectors hb)]
    exact ⟨hbound b hb, hbound b hb⟩
  have hA1_fr : (!₂[1, 0, 0] : E) ∈ frontier (K : Set E) := by
    rw [frontier, K.isClosed.closure_eq]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun hmem ↦ ?_⟩
    have := (ProperCone.mem_interior_nonnegOrthant_iff.mp hmem) 1
    norm_num at this
  have hA1_ne : (!₂[1, 0, 0] : E) ≠ 0 := by
    intro h0
    have := congrArg (fun z : E ↦ z.ofLp 0) h0
    norm_num at this
  have hA1_no : ¬ ∃ T : Submodule ℝ E, Module.finrank ℝ T = Module.finrank ℝ E - 1 ∧
      ∃ hAT : (!₂[1, 0, 0] : E) ∈ T,
        (⟨!₂[1, 0, 0], hAT⟩ : T) ∈ interior ((T.subtype ⁻¹' frontier (K : Set E)) : Set T) := by
    rintro ⟨T, hT_dim, hAT, hA_int⟩
    rw [← mem_interior_boundarySectionCone_iff_mem_interior_preimage_frontier hA1_fr hAT] at hA_int
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hA_int)
    have hT_le : T ≤ ℝ ∙ (!₂[1, 0, 0] : E) := by
      intro v hv
      let t : ℝ := r / (2 * (‖v‖ + 1))
      have ht_pos : 0 < t := by positivity
      have hnorm_lt : t * ‖v‖ < r := by
        have hpos : 0 < ‖v‖ + 1 := by positivity
        calc t * ‖v‖ = (r / 2) * (‖v‖ / (‖v‖ + 1)) := by dsimp [t]; field_simp [hpos.ne']
          _ < (r / 2) * 1 := by gcongr; exact (div_lt_one hpos).mpr (lt_add_one _)
          _ < r := by linarith
      have hp : (⟨!₂[1, 0, 0], hAT⟩ : T) + t • ⟨v, hv⟩ ∈ boundarySectionCone K T :=
        hball (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          simpa [norm_smul, Real.norm_of_nonneg ht_pos.le] using hnorm_lt)
      have hm : (⟨!₂[1, 0, 0], hAT⟩ : T) - t • ⟨v, hv⟩ ∈ boundarySectionCone K T :=
        hball (by
          rw [Metric.mem_ball, dist_eq_norm,
            show (⟨!₂[1, 0, 0], hAT⟩ : T) - t • ⟨v, hv⟩ - ⟨!₂[1, 0, 0], hAT⟩ =
              -(t • ⟨v, hv⟩) by abel,
            norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
          exact hnorm_lt)
      have hadd_lp : ∀ (x y : E) (i : Fin 3), (x + y).ofLp i = x.ofLp i + y.ofLp i :=
        fun _ _ _ ↦ rfl
      have hsub_lp : ∀ (x y : E) (i : Fin 3), (x - y).ofLp i = x.ofLp i - y.ofLp i :=
        fun _ _ _ ↦ rfl
      have hsmul_lp : ∀ (r : ℝ) (x : E) (i : Fin 3), (r • x).ofLp i = r * x.ofLp i :=
        fun _ _ _ ↦ rfl
      have hp1 : 0 ≤ t * v.ofLp 1 := by
        have h := (mem_boundarySectionCone.mp hp) 1
        change 0 ≤ ((!₂[1, 0, 0] : E) + t • v).ofLp 1 at h
        rw [hadd_lp, hsmul_lp] at h
        simpa using h
      have hm1 : 0 ≤ -(t * v.ofLp 1) := by
        have h := (mem_boundarySectionCone.mp hm) 1
        change 0 ≤ ((!₂[1, 0, 0] : E) - t • v).ofLp 1 at h
        rw [hsub_lp, hsmul_lp] at h
        simpa using h
      have hp2 : 0 ≤ t * v.ofLp 2 := by
        have h := (mem_boundarySectionCone.mp hp) 2
        change 0 ≤ ((!₂[1, 0, 0] : E) + t • v).ofLp 2 at h
        rw [hadd_lp, hsmul_lp] at h
        simpa using h
      have hm2 : 0 ≤ -(t * v.ofLp 2) := by
        have h := (mem_boundarySectionCone.mp hm) 2
        change 0 ≤ ((!₂[1, 0, 0] : E) - t • v).ofLp 2 at h
        rw [hsub_lp, hsmul_lp] at h
        simpa using h
      have hv1 : v.ofLp 1 = 0 := by nlinarith
      have hv2 : v.ofLp 2 = 0 := by nlinarith
      rw [Submodule.mem_span_singleton]
      refine ⟨v.ofLp 0, WithLp.ofLp_injective 2 ?_⟩
      ext i
      change (v.ofLp 0 • (!₂[1, 0, 0] : E)).ofLp i = v.ofLp i
      rw [hsmul_lp]
      fin_cases i <;> simp [hv1, hv2]
    have hrank_le : Module.finrank ℝ T ≤ 1 := by
      calc Module.finrank ℝ T ≤ Module.finrank ℝ (ℝ ∙ (!₂[1, 0, 0] : E)) :=
            Submodule.finrank_mono hT_le
        _ = 1 := finrank_span_singleton hA1_ne
    rw [finrank_euclideanSpace_fin] at hT_dim
    omega
  have hedge : infSectionVolume K !₂[1, 0, 0] = 0 ∧
      ¬ ∃ b₀ ∈ admissibleVectors K !₂[1, 0, 0],
        IsMinOn (Convex.coneSectionVolume K) (admissibleVectors K !₂[1, 0, 0]) b₀ :=
    ⟨infSectionVolume_eq_zero_of_not_exists_boundaryHyperplane hn hsal hint hA1_fr hA1_ne hA1_no,
      not_exists_isMinOn_of_not_exists_boundaryHyperplane hn hsal hint hA1_fr hA1_ne hA1_no⟩
  have hA2_fr : (!₂[1, 1, 0] : E) ∈ frontier (K : Set E) := by
    rw [frontier, K.isClosed.closure_eq]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun hmem ↦ ?_⟩
    have := (ProperCone.mem_interior_nonnegOrthant_iff.mp hmem) 2
    norm_num at this
  have hA2_ne : (!₂[1, 1, 0] : E) ≠ 0 := by
    intro h0
    have := congrArg (fun z : E ↦ z.ofLp 0) h0
    norm_num at this
  have hAT₀ : (!₂[1, 1, 0] : E) ∈ T₀ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num
  have hT₀_dim : Module.finrank ℝ T₀ = Module.finrank ℝ E - 1 := by
    have he3 : (!₂[0, 0, 1] : E) ≠ 0 := by
      intro h0
      have := congrArg (fun z : E ↦ z.ofLp 2) h0
      norm_num at this
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (!₂[0, 0, 1] : E))
    rw [finrank_span_singleton he3] at hadd
    rw [← hadd, Nat.add_sub_cancel_left]
  have hA2_int : (⟨!₂[1, 1, 0], hAT₀⟩ : T₀) ∈
      interior ((T₀.subtype ⁻¹' frontier (K : Set E)) : Set T₀) := by
    have hsub : Metric.ball (⟨!₂[1, 1, 0], hAT₀⟩ : T₀) (1 / 2) ⊆
        (T₀.subtype ⁻¹' frontier (K : Set E)) := by
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hy2 : (y : E).ofLp 2 = 0 := by
        have hmem := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
        rw [PiLp.inner_apply, Fin.sum_univ_three] at hmem
        simpa using hmem
      have hcoord : ∀ i : Fin 3, |(y : E).ofLp i - (!₂[1, 1, 0] : E).ofLp i| < 1 / 2 := fun i ↦ by
        have hle := PiLp.norm_apply_le ((y : E) - !₂[1, 1, 0]) i
        change |(y : E).ofLp i - (!₂[1, 1, 0] : E).ofLp i| ≤ ‖y - ⟨!₂[1, 1, 0], hAT₀⟩‖ at hle
        exact hle.trans_lt hy
      have hy0 : 0 ≤ (y : E).ofLp 0 := by
        have := (abs_lt.mp (hcoord 0)).1
        norm_num at this
        linarith
      have hy1 : 0 ≤ (y : E).ofLp 1 := by
        have := (abs_lt.mp (hcoord 1)).1
        norm_num at this
        linarith
      change (y : E) ∈ frontier (K : Set E)
      rw [frontier, K.isClosed.closure_eq]
      refine ⟨fun i ↦ by fin_cases i <;> [exact hy0; exact hy1; exact hy2.ge], fun hmem ↦ ?_⟩
      have := (ProperCone.mem_interior_nonnegOrthant_iff.mp hmem) 2
      linarith
    exact interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self (by norm_num))
  have hnot_min₂ : ¬ ∃ b₀ ∈ admissibleVectors K !₂[1, 1, 0],
      IsMinOn (Convex.coneSectionVolume K) (admissibleVectors K !₂[1, 1, 0]) b₀ := by
    rintro ⟨b₀, hb₀, hb₀_min⟩
    have hb₀_pos : ∀ i : Fin 3, 0 < b₀.ofLp i := by
      have h := hb₀.1
      rw [ProperCone.mem_strictDualCone_iff,
        (ProperCone.isSelfDual_nonnegOrthant (Fin 3)).innerDual_eq,
        ProperCone.mem_interior_nonnegOrthant_iff] at h
      exact h
    have hb₀_sum : b₀.ofLp 0 + b₀.ofLp 1 = 1 := by
      have h := Convex.mem_coneHyperplane.mp hb₀.2
      rw [PiLp.inner_apply, Fin.sum_univ_three] at h
      simpa using h
    let b₁ : E := !₂[b₀.ofLp 0, b₀.ofLp 1, 2 * b₀.ofLp 2]
    have hb₁_adm : b₁ ∈ admissibleVectors K !₂[1, 1, 0] := by
      refine ⟨?_, ?_⟩
      · rw [ProperCone.mem_strictDualCone_iff,
          (ProperCone.isSelfDual_nonnegOrthant (Fin 3)).innerDual_eq,
          ProperCone.mem_interior_nonnegOrthant_iff]
        intro i
        fin_cases i
        · exact hb₀_pos 0
        · exact hb₀_pos 1
        · exact mul_pos zero_lt_two (hb₀_pos 2)
      · rw [Convex.mem_coneHyperplane, PiLp.inner_apply, Fin.sum_univ_three]
        simpa [b₁] using hb₀_sum
    have hadd_lp : ∀ (x y : E) (i : Fin 3), (x + y).ofLp i = x.ofLp i + y.ofLp i := fun _ _ _ ↦ rfl
    have hsmul_lp : ∀ (r : ℝ) (x : E) (i : Fin 3), (r • x).ofLp i = r * x.ofLp i :=
      fun _ _ _ ↦ rfl
    let S_map : E →ₗ[ℝ] E :=
      { toFun := fun x : E ↦ !₂[x.ofLp 0, x.ofLp 1, 2⁻¹ * x.ofLp 2]
        map_add' := fun x y ↦ WithLp.ofLp_injective 2 (by
          ext i; simp only [hadd_lp]; fin_cases i <;> simp; ring)
        map_smul' := fun r x ↦ WithLp.ofLp_injective 2 (by
          ext i; simp only [hsmul_lp, RingHom.id_apply]; fin_cases i <;> simp; ring) }
    have hS_img : S_map '' Convex.coneTruncated K b₀ = Convex.coneTruncated K b₁ := by
      ext y
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hx, rfl⟩
        refine ⟨fun i ↦ ?_, ?_⟩
        · fin_cases i
          · exact hx.1 0
          · exact hx.1 1
          · exact mul_nonneg (by positivity) (hx.1 2)
        · rw [PiLp.inner_apply, Fin.sum_univ_three]
          have hx_le := hx.2
          rw [PiLp.inner_apply, Fin.sum_univ_three] at hx_le
          simp only [RCLike.inner_apply, conj_trivial] at hx_le ⊢
          calc (S_map x).ofLp 0 * b₁.ofLp 0 + (S_map x).ofLp 1 * b₁.ofLp 1 +
                (S_map x).ofLp 2 * b₁.ofLp 2
              = x.ofLp 0 * b₀.ofLp 0 + x.ofLp 1 * b₀.ofLp 1 + x.ofLp 2 * b₀.ofLp 2 := by
                  simp [S_map, b₁]; ring
            _ ≤ 1 := hx_le
      · intro hy
        refine ⟨!₂[y.ofLp 0, y.ofLp 1, 2 * y.ofLp 2], ⟨fun i ↦ ?_, ?_⟩, ?_⟩
        · fin_cases i
          · exact hy.1 0
          · exact hy.1 1
          · exact mul_nonneg zero_le_two (hy.1 2)
        · rw [PiLp.inner_apply, Fin.sum_univ_three]
          have hy_le := hy.2
          rw [PiLp.inner_apply, Fin.sum_univ_three] at hy_le
          simp only [RCLike.inner_apply, conj_trivial] at hy_le ⊢
          calc (!₂[y.ofLp 0, y.ofLp 1, 2 * y.ofLp 2] : E).ofLp 0 * b₀.ofLp 0 +
                (!₂[y.ofLp 0, y.ofLp 1, 2 * y.ofLp 2] : E).ofLp 1 * b₀.ofLp 1 +
                (!₂[y.ofLp 0, y.ofLp 1, 2 * y.ofLp 2] : E).ofLp 2 * b₀.ofLp 2
              = y.ofLp 0 * b₁.ofLp 0 + y.ofLp 1 * b₁.ofLp 1 + y.ofLp 2 * b₁.ofLp 2 := by
                  simp [b₁]; ring
            _ ≤ 1 := hy_le
        · exact WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [S_map])
    have hS_det : LinearMap.det S_map = 2⁻¹ := by
      let B := EuclideanSpace.basisFun (Fin 3) ℝ
      have hmat : LinearMap.toMatrix B.toBasis B.toBasis S_map =
          Matrix.diagonal ![1, 1, (2⁻¹ : ℝ)] := by
        ext i j
        dsimp [B]
        rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
          OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
          EuclideanSpace.basisFun_apply]
        fin_cases i <;> fin_cases j <;> simp [S_map]
      rw [← LinearMap.det_toMatrix B.toBasis S_map, hmat, Matrix.det_diagonal, Fin.prod_univ_three]
      norm_num
    have hW_eq : volume.real (Convex.coneTruncated K b₁) =
        2⁻¹ * volume.real (Convex.coneTruncated K b₀) := by
      rw [← hS_img, Measure.real, Measure.addHaar_image_linearMap, hS_det,
        abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by norm_num)]
      rfl
    have hnorm_lt : ‖b₁‖ < 2 * ‖b₀‖ := by
      have hsq : ‖b₁‖ ^ 2 < (2 * ‖b₀‖) ^ 2 := by
        have hb₁_sq : ‖b₁‖ ^ 2 = b₀.ofLp 0 ^ 2 + b₀.ofLp 1 ^ 2 + 4 * b₀.ofLp 2 ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
          simp only [RCLike.inner_apply, conj_trivial]
          simp [b₁]
          ring
        have hb₀_sq : ‖b₀‖ ^ 2 = b₀.ofLp 0 ^ 2 + b₀.ofLp 1 ^ 2 + b₀.ofLp 2 ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
          simp only [RCLike.inner_apply, conj_trivial]
          ring
        rw [hb₁_sq, mul_pow, hb₀_sq]
        have hpos01 : 0 < b₀.ofLp 0 ^ 2 + b₀.ofLp 1 ^ 2 := by
          nlinarith [hb₀_pos 0, hb₀_pos 1]
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    have hW_pos : 0 < volume.real (Convex.coneTruncated K b₀) :=
      Convex.volume_coneTruncated_pos hint hb₀.1
    have hV_lt : Convex.coneSectionVolume K b₁ < Convex.coneSectionVolume K b₀ := by
      rw [Convex.coneSectionVolume_eq_finrank_mul_norm_mul_volume_coneTruncated hint hb₁_adm.1,
        Convex.coneSectionVolume_eq_finrank_mul_norm_mul_volume_coneTruncated hint hb₀.1,
        hW_eq]
      have hdim_pos : (0 : ℝ) < Module.finrank ℝ E := by
        rw [finrank_euclideanSpace_fin]; norm_num
      have : (Module.finrank ℝ E : ℝ) * ‖b₁‖ * (2⁻¹ * volume.real (Convex.coneTruncated K b₀)) <
          (Module.finrank ℝ E : ℝ) * (2 * ‖b₀‖) * (2⁻¹ * volume.real (Convex.coneTruncated K b₀)) :=
        by gcongr
      linarith
    exact (not_lt_of_ge (hb₀_min hb₁_adm)) hV_lt
  obtain ⟨huniq, hpos, _, heq_min, hmin_seg⟩ :=
    boundaryInfimum_of_mem_interior_preimage_frontier hn hsal hint hA2_fr hA2_ne
      (by rw [finrank_euclideanSpace_fin] at hT₀_dim ⊢; exact hT₀_dim) hAT₀ hA2_int
  refine ⟨hfoot, hedge, ?_, hpos, hnot_min₂, heq_min hnot_min₂, ?_⟩
  · intro T' hT' hAT' hA'
    exact huniq T' (by rw [finrank_euclideanSpace_fin]; exact hT') hAT' hA'
  · dsimp only [E, K, T₀] at hmin_seg
    rw [finrank_euclideanSpace_fin] at hmin_seg
    exact hmin_seg

end Witnesses

end Papers.arxiv_2502_19381
