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

public import Papers.arxiv_2502_19381.Stationarity

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Boundary-Hyperplane Cone Segments and Origin-to-Hyperplane Distance Bounds

Supporting theory in Lean with standard axioms for the boundary-infimum analysis of a proper
convex cone $K \subseteq E$ in a finite-dimensional real inner product space $E$:

## Main declarations

* `infDist_zero_coneHyperplane_eq`, `exists_pos_le_norm_orthProjOriginHyperplane_of_mem_interior`,
  `exists_pos_le_infDist_coneHyperplane_of_mem_interior`: uniform positive lower bound $d_A > 0$
  for the origin-to-hyperplane distance $\mathrm{dist}(0, H_b)$ over all admissible hyperplanes
  through an interior point $A \in \mathrm{int}(L)$ of a proper convex cone $L$.
* `boundarySectionCone`, `subset_frontier_of_mem_frontier_of_mem_interior_boundarySectionCone`,
  `mem_interior_boundarySectionCone_iff_mem_interior_preimage_frontier`,
  `isRegular_boundarySectionCone`, `minBoundaryConeSegmentVolume`: restriction of $K$ to a linear
  hyperplane $T$ containing $A$ in the relative interior of $\partial K \cap T$, regularity of the
  restricted cone, and minimal $(n - 1)$-volume of truncated boundary cone segments.
* `integral_coneTruncated_eq_smul_coneSectionCentroid`,
  `existsUnique_isMinOn_volume_coneTruncated_admissible`,
  `coneSectionCentroid_eq_of_isMinOn_volume_coneTruncated`,
  `degenerate_centroid_relation_of_isMinOn_boundarySectionCone`,
  `existsUnique_minBoundaryConeSegment`: unique minimizer for the $(n - 1)$-volume of truncated
  boundary cone segments and the degenerate centroid–projection relation
  $0 - A = \dim E \cdot (G - A)$.

## Source correspondence

Formalizes the boundary-infimum footnote and the $(n - 1)$-dimensional boundary segment
extremum problem appearing in Proposition 5 (`\label{geom5}`) and the degenerate case of
`\eqref{main}` in:
* Oleg Mushkarov and Nikolai Nikolov, *On a geometric extremum problem for convex cones*,
  arXiv:2502.19381 (`cone.tex`, lines 306–373).
-/

@[expose] public section

namespace Papers.arxiv_2502_19381

open MeasureTheory Measure Metric Set Filter
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

/-! ### Origin-to-hyperplane distance lower bound on cone interiors -/

section DistanceFootnote

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any `b ∈ admissibleVectors L A` is nonzero since `⟪b, A⟫ = 1`. -/
lemma ne_zero_of_mem_admissibleVectors [CompleteSpace E] {L : ProperCone ℝ E} {A b : E}
    (hb : b ∈ admissibleVectors L A) : b ≠ 0 := by
  intro hb0
  have h1 : ⟪b, A⟫ = 1 := Convex.mem_coneHyperplane.mp hb.2
  simp [hb0] at h1

/-- The metric distance from `0` to `Convex.coneHyperplane b` equals
`‖Convex.orthProjOriginHyperplane b‖` whenever `b ≠ 0`. -/
theorem infDist_zero_coneHyperplane_eq {b : E} (hb : b ≠ 0) :
    Metric.infDist (0 : E) (Convex.coneHyperplane b) =
      ‖Convex.orthProjOriginHyperplane b‖ := by
  have hp : Convex.orthProjOriginHyperplane b ∈ Convex.coneHyperplane b :=
    Convex.orthProjOriginHyperplane_mem_coneHyperplane hb
  refine le_antisymm ?_ ?_
  · exact (Metric.infDist_le_dist_of_mem hp).trans_eq (dist_zero_left _)
  · refine (Metric.le_infDist ⟨Convex.orthProjOriginHyperplane b, hp⟩).mpr fun x hx ↦ ?_
    rw [dist_zero_left]
    exact Convex.norm_orthProjOriginHyperplane_le hb hx

/-- For any finite-dimensional real inner product space, any proper cone `L`, and any interior
point `A ∈ interior (L : Set E)`, there exists `d_A > 0` such that
`d_A ≤ ‖Convex.orthProjOriginHyperplane b‖` for every `b ∈ admissibleVectors L A`. -/
theorem exists_pos_le_norm_orthProjOriginHyperplane_of_mem_interior
    [FiniteDimensional ℝ E] {L : ProperCone ℝ E} {A : E}
    (hA : A ∈ interior (L : Set E)) :
    ∃ d_A > 0, ∀ b ∈ admissibleVectors L A, d_A ≤ ‖Convex.orthProjOriginHyperplane b‖ := by
  obtain ⟨d_A, hd_pos, hbound⟩ :=
    ProperCone.exists_pos_mul_norm_le_inner_of_forall_innerDual_pos
      (ProperCone.mem_interior_iff_forall_innerDual_pos.mp hA)
  refine ⟨d_A, hd_pos, fun b hb ↦ ?_⟩
  have hb0 : b ≠ 0 := ne_zero_of_mem_admissibleVectors hb
  have hbn : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  have hle : d_A * ‖b‖ ≤ 1 := by
    have h := hbound b (L.strictDualCone_subset_innerDual hb.1)
    rwa [real_inner_comm, Convex.mem_coneHyperplane.mp hb.2] at h
  rw [Convex.norm_orthProjOriginHyperplane, ← one_div, le_div_iff₀ hbn]
  exact hle

/-- For any finite-dimensional real inner product space, any proper cone `L`, and any interior
point `A ∈ interior (L : Set E)`, there exists `d_A > 0` such that
`d_A ≤ Metric.infDist (0 : E) (Convex.coneHyperplane b)` for every `b ∈ admissibleVectors L A`. -/
theorem exists_pos_le_infDist_coneHyperplane_of_mem_interior
    [FiniteDimensional ℝ E] {L : ProperCone ℝ E} {A : E}
    (hA : A ∈ interior (L : Set E)) :
    ∃ d_A > 0, ∀ b ∈ admissibleVectors L A,
      d_A ≤ Metric.infDist (0 : E) (Convex.coneHyperplane b) := by
  obtain ⟨d_A, hd_pos, hbound⟩ := exists_pos_le_norm_orthProjOriginHyperplane_of_mem_interior hA
  refine ⟨d_A, hd_pos, fun b hb ↦ ?_⟩
  rw [infDist_zero_coneHyperplane_eq (ne_zero_of_mem_admissibleVectors hb)]
  exact hbound b hb

end DistanceFootnote

/-! ### Relative boundary-hyperplane cone and minimal boundary segments -/

section BoundarySectionCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Restriction of a proper cone `K` to a linear subspace `T : Submodule ℝ E`, defined as
`K.comap T.subtypeL`. -/
def boundarySectionCone (K : ProperCone ℝ E) (T : Submodule ℝ E) : ProperCone ℝ T :=
  K.comap T.subtypeL

/-- Definitional unfolding of `boundarySectionCone`. -/
lemma boundarySectionCone_def (K : ProperCone ℝ E) (T : Submodule ℝ E) :
    boundarySectionCone K T = K.comap T.subtypeL := rfl

/-- Membership characterization for `boundarySectionCone`. -/
@[simp, grind =]
lemma mem_boundarySectionCone {K : ProperCone ℝ E} {T : Submodule ℝ E} {x : T} :
    x ∈ boundarySectionCone K T ↔ (x : E) ∈ K := Iff.rfl

/-- If `A ∈ frontier (K : Set E)` lies in `T` and `⟨A, hAT⟩` belongs to the interior of
`boundarySectionCone K T` inside `T`, then `(K : Set E) ∩ (T : Set E) ⊆ frontier (K : Set E)`. -/
theorem subset_frontier_of_mem_frontier_of_mem_interior_boundarySectionCone
    {K : ProperCone ℝ E} {T : Submodule ℝ E} {A : E}
    (hA_fr : A ∈ frontier (K : Set E)) (hAT : A ∈ T)
    (hA_int : (⟨A, hAT⟩ : T) ∈ interior (boundarySectionCone K T : Set T)) :
    (K : Set E) ∩ (T : Set E) ⊆ frontier (K : Set E) := by
  intro y ⟨hyK, hyT⟩
  have hfr_eq : frontier (K : Set E) = (K : Set E) \ interior (K : Set E) := by
    rw [frontier, K.isClosed.closure_eq]
  rw [hfr_eq] at hA_fr ⊢
  refine ⟨hyK, fun hy_int ↦ hA_fr.2 ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hA_int)
  let t : ℝ := r / (2 * (‖y - A‖ + 1))
  have ht_pos : 0 < t := by positivity
  let z : T := ⟨A, hAT⟩ - t • (⟨y, hyT⟩ - ⟨A, hAT⟩)
  have hz_mem : z ∈ boundarySectionCone K T := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm : ‖z - ⟨A, hAT⟩‖ = t * ‖y - A‖ := by
      have hz_sub : z - ⟨A, hAT⟩ = (-t) • (⟨y, hyT⟩ - ⟨A, hAT⟩) := by
        dsimp [z]; module
      rw [hz_sub, norm_smul, Real.norm_eq_abs, abs_of_neg (neg_lt_zero.mpr ht_pos), neg_neg]
      rfl
    rw [hnorm]
    dsimp [t]
    have h1 : ‖y - A‖ < ‖y - A‖ + 1 := lt_add_one _
    have hpos : 0 < ‖y - A‖ + 1 := by positivity
    have hmul : r / (2 * (‖y - A‖ + 1)) * ‖y - A‖ =
        (r / 2) * (‖y - A‖ / (‖y - A‖ + 1)) := by
      field_simp [hpos.ne']
    rw [hmul]
    calc (r / 2) * (‖y - A‖ / (‖y - A‖ + 1)) < (r / 2) * 1 := by
          gcongr; exact (div_lt_one hpos).mpr h1
      _ < r := by linarith
  have hwK : (z : E) ∈ K := mem_boundarySectionCone.mp hz_mem
  have hcombo : A = (1 / (1 + t)) • (z : E) + (t / (1 + t)) • y := by
    have h1t : (1 + t : ℝ) ≠ 0 := by positivity
    have hz_coe : (z : E) = (1 + t) • A - t • y := by
      simp only [z, Submodule.coe_sub, SetLike.val_smul]
      module
    rw [hz_coe, smul_sub, smul_smul, smul_smul, one_div_mul_cancel h1t,
      one_div_mul_eq_div, one_smul, sub_add_cancel]
  rw [hcombo]
  have hclosed_cl : (z : E) ∈ closure (K : Set E) := K.isClosed.closure_eq.symm ▸ hwK
  exact K.convex.combo_closure_interior_mem_interior hclosed_cl hy_int
    (by positivity) (by positivity) (by field_simp)

/-- Under `A ∈ frontier (K : Set E)` and `hAT : A ∈ T`, relative interior membership in
`boundarySectionCone K T` is equivalent to relative interior membership in
`T.subtype ⁻¹' frontier (K : Set E)`. -/
theorem mem_interior_boundarySectionCone_iff_mem_interior_preimage_frontier
    {K : ProperCone ℝ E} {T : Submodule ℝ E} {A : E}
    (hA_fr : A ∈ frontier (K : Set E)) (hAT : A ∈ T) :
    (⟨A, hAT⟩ : T) ∈ interior (boundarySectionCone K T : Set T) ↔
      (⟨A, hAT⟩ : T) ∈ interior ((T.subtype ⁻¹' frontier (K : Set E)) : Set T) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsub := subset_frontier_of_mem_frontier_of_mem_interior_boundarySectionCone
      hA_fr hAT h
    have hset : (boundarySectionCone K T : Set T) ⊆ (T.subtype ⁻¹' frontier (K : Set E)) := by
      intro x hx
      exact hsub ⟨mem_boundarySectionCone.mp hx, x.2⟩
    exact interior_mono hset h
  · have hsub : (T.subtype ⁻¹' frontier (K : Set E) : Set T) ⊆ (boundarySectionCone K T : Set T) :=
      by
      intro x hx
      have hfr_sub : frontier (K : Set E) ⊆ (K : Set E) := by
        rw [frontier, K.isClosed.closure_eq]
        exact Set.sdiff_subset
      exact hfr_sub hx
    exact interior_mono hsub h

/-- If `K` is salient and `⟨A, hAT⟩ ∈ interior (boundarySectionCone K T : Set T)`, then
`boundarySectionCone K T` is regular (`IsSalient` and `IsSolid`) in `T`. -/
theorem isRegular_boundarySectionCone {K : ProperCone ℝ E} {T : Submodule ℝ E} {A : E}
    (hsal : (K : ConvexCone ℝ E).Salient) (hAT : A ∈ T)
    (hA_int : (⟨A, hAT⟩ : T) ∈ interior (boundarySectionCone K T : Set T)) :
    (boundarySectionCone K T).IsRegular := by
  refine ⟨?_, ⟨⟨A, hAT⟩, hA_int⟩⟩
  exact (ProperCone.isSalient_iff_salient_toConvexCone.mpr hsal).comap_of_injective
    Subtype.coe_injective

/-- The minimal `(n - 1)`-volume `minBoundaryConeSegmentVolume K T A` of truncated cone segments
of `K ∩ T` cut off by `(n - 2)`-planes in `T` passing through the orthogonal projection of `A`
onto `T` (which equals `A` when `A ∈ T`). -/
noncomputable def minBoundaryConeSegmentVolume [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (K : ProperCone ℝ E) (T : Submodule ℝ E) (A : E) : ℝ :=
  sInf ((fun b' : T ↦ volume.real (Convex.coneTruncated (boundarySectionCone K T) b')) ''
    admissibleVectors (boundarySectionCone K T) (T.orthogonalProjectionOnto A))

/-- When `hAT : A ∈ T`, `minBoundaryConeSegmentVolume K T A` unfolds to the infimum over
`admissibleVectors (boundarySectionCone K T) ⟨A, hAT⟩`. -/
lemma minBoundaryConeSegmentVolume_eq_sInf_of_mem [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (K : ProperCone ℝ E) {T : Submodule ℝ E} {A : E} (hAT : A ∈ T) :
    minBoundaryConeSegmentVolume K T A =
      sInf ((fun b' : T ↦ volume.real (Convex.coneTruncated (boundarySectionCone K T) b')) ''
        admissibleVectors (boundarySectionCone K T) ⟨A, hAT⟩) := by
  have hproj : T.orthogonalProjectionOnto A = ⟨A, hAT⟩ :=
    T.orthogonalProjectionOnto_mem_subspace_eq_self ⟨A, hAT⟩
  rw [minBoundaryConeSegmentVolume, hproj]

end BoundarySectionCone

/-! ### Shared compactness helper, truncated cone centroid, and unique boundary minimizer -/

section TruncatedConeCentroidAndMin

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Shared compactness closure helper for bounded admissible sublevel sets of truncated cone
volumes: for any solid proper cone `L` and nonzero `A`,
`admissibleVectors L A ∩ closedBall 0 R ∩ {b | volume.real (coneTruncated L b) ≤ M}` is closed. -/
theorem isClosed_admissible_inter_closedBall_coneTruncated_le {L : ProperCone ℝ F}
    (hint : (interior (L : Set F)).Nonempty) {A : F} (hA0 : A ≠ 0) (R M : ℝ) :
    IsClosed (admissibleVectors L A ∩ Metric.closedBall (0 : F) R ∩
      {b : F | volume.real (Convex.coneTruncated L b) ≤ M}) := by
  rw [← closure_eq_iff_isClosed]
  apply Set.Subset.antisymm _ subset_closure
  intro b_inf hb_cl
  let C := admissibleVectors L A ∩ Metric.closedBall (0 : F) R ∩
    {b : F | volume.real (Convex.coneTruncated L b) ≤ M}
  change b_inf ∈ closure C at hb_cl
  have hcl_sub : closure C ⊆
      (ProperCone.innerDual (L : Set F) : Set F) ∩
        Convex.coneHyperplane A ∩ Metric.closedBall (0 : F) R := by
    refine closure_minimal ?_
      (((ProperCone.innerDual (L : Set F)).isClosed.inter
        (Convex.isClosed_coneHyperplane A)).inter isClosed_closedBall)
    intro b hb
    refine ⟨⟨L.strictDualCone_subset_innerDual hb.1.1.1, ?_⟩, hb.1.2⟩
    rw [Convex.mem_coneHyperplane, real_inner_comm]
    exact Convex.mem_coneHyperplane.mp hb.1.1.2
  have hb_inf_mem := hcl_sub hb_cl
  have hb_inf_dual : b_inf ∈ L.strictDualCone := by
    by_contra hnot
    rw [ProperCone.mem_strictDualCone_iff_forall_pos] at hnot
    push Not at hnot
    obtain ⟨x_inf, hx_inf_L, hx_inf_ne, hx_inf_nonpos⟩ := hnot
    have hx_inf_zero : ⟪b_inf, x_inf⟫ = 0 :=
      le_antisymm hx_inf_nonpos ((ProperCone.mem_innerDual.mp hb_inf_mem.1.1) hx_inf_L |>.trans_eq
        (real_inner_comm _ _))
    let u : F := ‖x_inf‖⁻¹ • x_inf
    have hu_norm : ‖u‖ = 1 := by
      have hx0 : 0 < ‖x_inf‖ := norm_pos_iff.mpr hx_inf_ne
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx0.le), inv_mul_cancel₀ hx0.ne']
    have hu_L : u ∈ L := L.smul_mem hx_inf_L (inv_nonneg.mpr (norm_nonneg _))
    have hu_orth : ⟪b_inf, u⟫ = 0 := by rw [real_inner_smul_right, hx_inf_zero, mul_zero]
    obtain ⟨a, ha_int⟩ := hint
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ha_int)
    let C_b : ℝ := max R 0 * (‖a‖ + r) + 1
    have hCb_pos : 0 < C_b := by positivity
    let r' : ℝ := (4 * C_b)⁻¹ * r
    have hr'_pos : 0 < r' := by positivity
    let c_vol : ℝ := (volume : Measure (ℝ ∙ u)ᗮ).real (Metric.closedBall (0 : (ℝ ∙ u)ᗮ) r')
    have hcvol_pos : 0 < c_vol := by
      refine ENNReal.toReal_pos ?_ isBounded_closedBall.measure_lt_top.ne
      exact ((isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hr'_pos⟩).trans_le
        (measure_mono ball_subset_closedBall)).ne'
    let ε : ℝ := min 1 (c_vol / (2 * (|M| + 1)))
    have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
    obtain ⟨b, hbC, hdb⟩ := Metric.mem_closure_iff.mp hb_cl ε hε_pos
    have hbu_pos : 0 < ⟪b, u⟫ :=
      L.inner_mem_strictDualCone_pos hbC.1.1.1 hu_L (norm_ne_zero_iff.mp (hu_norm ▸ one_ne_zero))
    have hbu_lt : ⟪b, u⟫ < ε := by
      have h1 : ⟪b, u⟫ = ⟪b - b_inf, u⟫ := by rw [inner_sub_left, hu_orth, sub_zero]
      rw [h1]
      have hcs : ⟪b - b_inf, u⟫ ≤ ‖b - b_inf‖ * ‖u‖ := real_inner_le_norm _ _
      rw [hu_norm, mul_one] at hcs
      exact hcs.trans_lt (by simpa [dist_eq_norm, norm_sub_rev] using hdb)
    let w₀ : F := (2 * C_b)⁻¹ • a
    let Ψ : ((ℝ ∙ u)ᗮ × ℝ) ≃L[ℝ] F := TauCeti.orthogonalLineEquiv u hu_norm
    have hΨ := TauCeti.measurePreserving_orthogonalLineEquiv u hu_norm
    let p₀ := Ψ.symm w₀
    let S_prod : Set ((ℝ ∙ u)ᗮ × ℝ) :=
      Metric.closedBall (0 : (ℝ ∙ u)ᗮ) r' ×ˢ Set.Icc (0 : ℝ) (2 * ε)⁻¹
    have hsub : (fun q : (ℝ ∙ u)ᗮ × ℝ ↦ Ψ (p₀ + q)) '' S_prod ⊆ Convex.coneTruncated L b := by
      rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      have hpt : (fun q : (ℝ ∙ u)ᗮ × ℝ ↦ Ψ (p₀ + q)) (y, t) = w₀ + (y : F) + t • u := by
        dsimp only
        rw [map_add, Ψ.apply_symm_apply, TauCeti.orthogonalLineEquiv_apply]
        abel
      rw [hpt]
      have hwy_L : w₀ + (y : F) ∈ L := by
        have heq : w₀ + (y : F) = (2 * C_b)⁻¹ • (a + (2 * C_b) • (y : F)) := by
          dsimp [w₀]
          rw [smul_add, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
        rw [heq]
        refine L.smul_mem (hr_ball ?_) (by positivity)
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity)]
        have hy_le : ‖(y : F)‖ ≤ r' := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
        calc 2 * C_b * ‖(y : F)‖ ≤ 2 * C_b * r' := by gcongr
          _ = r / 2 := by dsimp [r']; field_simp [hCb_pos.ne']; ring
          _ < r := half_lt_self hr_pos
      refine ⟨L.add_mem hwy_L (L.smul_mem hu_L ht.1), ?_⟩
      have hb_norm : ‖b‖ ≤ max R 0 :=
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hbC.1.2 : ‖b‖ ≤ R).trans
          (le_max_left R 0)
      have h1 : ⟪b, w₀ + (y : F)⟫ ≤ 1 / 2 := by
        have hnorm_le : ‖a + (2 * C_b) • (y : F)‖ ≤ ‖a‖ + r := by
          have hy_le : ‖(y : F)‖ ≤ r' := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hy
          calc ‖a + (2 * C_b) • (y : F)‖ ≤ ‖a‖ + ‖(2 * C_b) • (y : F)‖ := norm_add_le _ _
            _ = ‖a‖ + 2 * C_b * ‖(y : F)‖ := by
                rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
            _ ≤ ‖a‖ + 2 * C_b * r' := by gcongr
            _ ≤ ‖a‖ + r := by
                have : 2 * C_b * r' = r / 2 := by dsimp [r']; field_simp [hCb_pos.ne']; ring
                linarith
        have heq : w₀ + (y : F) = (2 * C_b)⁻¹ • (a + (2 * C_b) • (y : F)) := by
          dsimp [w₀]
          rw [smul_add, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
        rw [heq, real_inner_smul_right]
        have hcs : ⟪b, a + (2 * C_b) • (y : F)⟫ ≤ ‖b‖ * (‖a‖ + r) :=
          (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg _))
        have hCb_le : ‖b‖ * (‖a‖ + r) ≤ C_b := by
          dsimp [C_b]
          nlinarith [hb_norm, norm_nonneg a]
        calc (2 * C_b)⁻¹ * ⟪b, a + (2 * C_b) • (y : F)⟫
            ≤ (2 * C_b)⁻¹ * C_b := mul_le_mul_of_nonneg_left (hcs.trans hCb_le) (by positivity)
          _ = 1 / 2 := by field_simp [hCb_pos.ne']
      have h2 : ⟪b, t • u⟫ ≤ 1 / 2 := by
        rw [real_inner_smul_right]
        calc t * ⟪b, u⟫ ≤ (2 * ε)⁻¹ * ε := by
              exact mul_le_mul ht.2 hbu_lt.le hbu_pos.le (by positivity)
          _ = 1 / 2 := by field_simp [hε_pos.ne']
      rw [inner_add_right]
      linarith
    have hvol_low : c_vol * (2 * ε)⁻¹ ≤ volume.real (Convex.coneTruncated L b) := by
      let T_add : ((ℝ ∙ u)ᗮ × ℝ) ≃ᵐ ((ℝ ∙ u)ᗮ × ℝ) := MeasurableEquiv.addLeft p₀
      have hT_mp : MeasurePreserving T_add (volume.prod volume) (volume.prod volume) :=
        measurePreserving_add_left (volume.prod volume) p₀
      have hcomp_mp : MeasurePreserving (Ψ ∘ T_add) (volume.prod volume) volume := hΨ.comp hT_mp
      have himg_eq : (fun q : (ℝ ∙ u)ᗮ × ℝ ↦ Ψ (p₀ + q)) '' S_prod =
          (Ψ ∘ T_add) '' S_prod := rfl
      rw [himg_eq] at hsub
      have hpre : S_prod ⊆ (Ψ ∘ T_add) ⁻¹' Convex.coneTruncated L b :=
        fun q hq ↦ hsub ⟨q, hq, rfl⟩
      have hmeas_le : volume S_prod ≤ volume (Convex.coneTruncated L b) := by
        rw [← hcomp_mp.measure_preimage
          (Convex.isClosed_coneTruncated L b).measurableSet.nullMeasurableSet]
        exact measure_mono hpre
      have hprod_vol : volume S_prod =
          volume (Metric.closedBall (0 : (ℝ ∙ u)ᗮ) r') * ENNReal.ofReal ((2 * ε)⁻¹) := by
        dsimp [S_prod]
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero]
      have hW_lt_top : volume (Convex.coneTruncated L b) ≠ ⊤ :=
        (Convex.isCompact_coneTruncated hbC.1.1.1).measure_lt_top.ne
      have hreal_le := ENNReal.toReal_mono hW_lt_top (hprod_vol ▸ hmeas_le)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal_le
      exact hreal_le
    have hM_lt : M < c_vol * (2 * ε)⁻¹ := by
      have hε_le : ε ≤ c_vol / (2 * (|M| + 1)) := min_le_right _ _
      have h_inv : 2 * (|M| + 1) / c_vol ≤ ε⁻¹ := by
        rw [← inv_div]; exact inv_anti₀ hε_pos hε_le
      have hmul : |M| + 1 ≤ c_vol * (2 * ε)⁻¹ := by
        have hcalc : (|M| + 1 : ℝ) = c_vol * (2⁻¹ * (2 * (|M| + 1) / c_vol)) := by
          field_simp [hcvol_pos.ne']
        have h2 : (2 * ε)⁻¹ = 2⁻¹ * ε⁻¹ := by ring
        rw [hcalc, h2]
        gcongr
      linarith [le_abs_self M, abs_nonneg M, hmul]
    exact (not_lt_of_ge hbC.2) (hM_lt.trans_le hvol_low)
  have hb_inf_hyp : A ∈ Convex.coneHyperplane b_inf := by
    rw [Convex.mem_coneHyperplane, real_inner_comm]
    exact Convex.mem_coneHyperplane.mp hb_inf_mem.1.2
  refine ⟨⟨⟨hb_inf_dual, hb_inf_hyp⟩, hb_inf_mem.2⟩, ?_⟩
  change volume.real (Convex.coneTruncated L b_inf) ≤ M
  have hnt : Nontrivial F := ⟨⟨A, 0, hA0⟩⟩
  by_contra! hgt
  have hcont : ContinuousAt (fun b ↦ volume.real (Convex.coneTruncated L b)) b_inf :=
    (Convex.hasFDerivAt_volume_coneTruncated hint hb_inf_dual).continuousAt
  have hnhds : {b : F | M < volume.real (Convex.coneTruncated L b)} ∈ 𝓝 b_inf :=
    hcont.preimage_mem_nhds (Ioi_mem_nhds hgt)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  obtain ⟨b, hbC, hdb⟩ := Metric.mem_closure_iff.mp hb_cl ε hε
  have hlt : M < volume.real (Convex.coneTruncated L b) :=
    hball (by simpa [dist_comm] using hdb)
  exact (not_lt_of_ge hbC.2) hlt

/-- Exact formula for the first moment vector of a truncated cone cap `Convex.coneTruncated L b'`
in terms of its volume and the cross-section centroid `Convex.coneSectionCentroid L b'`:
$$\int_{L_{\le}(b')} x \, dx = \frac{\dim F}{\dim F + 1} \mathrm{vol}(L_{\le}(b')) \, c_L(b').$$ -/
theorem integral_coneTruncated_eq_smul_coneSectionCentroid [Nontrivial F] {L : ProperCone ℝ F}
    (hint : (interior (L : Set F)).Nonempty) {b' : F} (hb' : b' ∈ L.strictDualCone) :
    ∫ x in Convex.coneTruncated L b', x =
      (volume.real (Convex.coneTruncated L b') *
        ((Module.finrank ℝ F : ℝ) / ((Module.finrank ℝ F : ℝ) + 1))) •
        Convex.coneSectionCentroid L b' := by
  let d : ℕ := Module.finrank ℝ F
  have hd_pos : 0 < d := Module.finrank_pos
  have hdℝ_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hb'0 : b' ≠ 0 := ProperCone.ne_zero_of_mem_strictDualCone hint hb'
  have hnb'_pos : 0 < ‖b'‖ := norm_pos_iff.mpr hb'0
  let e : F := ‖b'‖⁻¹ • b'
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnb'_pos.le), inv_mul_cancel₀ hnb'_pos.ne']
  have hb'_eq : b' = ‖b'‖ • e := by
    dsimp [e]
    rw [smul_smul, mul_inv_cancel₀ hnb'_pos.ne', one_smul]
  let Φ : ((ℝ ∙ e)ᗮ × ℝ) ≃L[ℝ] F := TauCeti.orthogonalLineEquiv e he_norm
  have hΦ : MeasurePreserving Φ (volume.prod volume) volume :=
    TauCeti.measurePreserving_orthogonalLineEquiv e he_norm
  let Kcap : Set F := Convex.coneTruncated L b'
  have hKcap_comp : IsCompact Kcap := Convex.isCompact_coneTruncated hb'
  have hKcap_meas : MeasurableSet Kcap := (Convex.isClosed_coneTruncated L b').measurableSet
  let g : (ℝ ∙ e)ᗮ × ℝ → F := fun p ↦ (Φ ⁻¹' Kcap).indicator Φ p
  have hg_int : Integrable g (volume.prod volume) := by
    have hint_id : IntegrableOn id Kcap volume :=
      continuousOn_id.integrableOn_compact hKcap_comp
    have hcomp := (hΦ.integrable_comp_of_integrable
      ((integrable_indicator_iff hKcap_meas).mpr hint_id))
    refine hcomp.congr (Eventually.of_forall fun p ↦ ?_)
    change (Kcap.indicator id) (Φ p) = g p
    by_cases hp : Φ p ∈ Kcap <;> simp [g, hp]
  have hLHS : ∫ x in Kcap, x = ∫ s : ℝ, ∫ y : (ℝ ∙ e)ᗮ, g (y, s) := by
    have h1 : ∫ x in Kcap, x = ∫ x, Kcap.indicator id x :=
      (integral_indicator hKcap_meas).symm
    have h2 : ∫ x, Kcap.indicator id x = ∫ p : (ℝ ∙ e)ᗮ × ℝ, g p ∂(volume.prod volume) := by
      rw [← hΦ.integral_comp Φ.toHomeomorph.measurableEmbedding (Kcap.indicator id)]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      change g p = (Kcap.indicator id) (Φ p)
      by_cases hp : Φ p ∈ Kcap <;> simp [g, hp]
    rw [h1, h2, integral_prod_symm _ hg_int]
  let p_b : F := Convex.orthProjOriginHyperplane b'
  have hpb_eq : p_b = ‖b'‖⁻¹ • e := by
    dsimp [p_b, e]
    rw [Convex.orthProjOriginHyperplane_def, smul_smul, sq, mul_inv]
  let S₀ : Set (ℝ ∙ e)ᗮ := {w : (ℝ ∙ e)ᗮ | (w : F) + p_b ∈ L}
  have hspan_e : ℝ ∙ e = ℝ ∙ b' :=
    Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero hnb'_pos.ne')) b'
  let f : (ℝ ∙ e)ᗮ → F := fun w ↦ (w : F) + p_b
  have hf_iso : Isometry f := (isometry_add_right p_b).comp isometry_subtype_coe
  have hS₀_img : f '' S₀ = Convex.properConeSection L b' := by
    ext x
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨hw, ?_⟩
      rw [Convex.mem_coneHyperplane, inner_add_right, hb'_eq, real_inner_smul_left,
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2, mul_zero, zero_add,
        ← hb'_eq, Convex.orthProjOriginHyperplane_mem_coneHyperplane hb'0]
    · have hw_orth : x - p_b ∈ (ℝ ∙ e)ᗮ := by
        rw [hspan_e, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, hx.2,
          Convex.orthProjOriginHyperplane_mem_coneHyperplane hb'0, sub_self]
      exact ⟨⟨x - p_b, hw_orth⟩, by simpa [S₀, f] using hx.1, by simp [f]⟩
  have hS₀_comp : IsCompact S₀ := by
    have hf_closed : Topology.IsClosedEmbedding f :=
      ((Homeomorph.addRight p_b).isClosedEmbedding.comp
        (Isometry.isClosedEmbedding isometry_subtype_coe))
    have hpre : S₀ = f ⁻¹' Convex.properConeSection L b' := by
      ext w
      have hmem : f w ∈ Convex.coneHyperplane b' := by
        rw [Convex.mem_coneHyperplane, inner_add_right, hb'_eq, real_inner_smul_left,
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2, mul_zero, zero_add,
          ← hb'_eq, Convex.orthProjOriginHyperplane_mem_coneHyperplane hb'0]
      exact ⟨fun hw ↦ ⟨hw, hmem⟩, fun hw ↦ hw.1⟩
    rw [hpre]
    exact hf_closed.isCompact_preimage (Convex.isCompact_coneSection hb')
  have hrank_orth : Module.finrank ℝ (ℝ ∙ e)ᗮ = d - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
    rw [finrank_span_singleton (norm_ne_zero_iff.mp (he_norm ▸ one_ne_zero))] at hadd
    omega
  have hmap_f : (volume : Measure (ℝ ∙ e)ᗮ).map f =
      (μHE[d - 1] : Measure F).restrict (Convex.coneHyperplane b') := by
    have hrange : Set.range f = Convex.coneHyperplane b' := by
      rw [← Convex.coe_coneHyperplaneAffine hb'0]
      ext x
      refine ⟨?_, fun hx ↦ ?_⟩
      · rintro ⟨w, rfl⟩
        rw [SetLike.mem_coe, Convex.coneHyperplaneAffine_def, AffineSubspace.mem_mk',
          vsub_eq_sub, add_sub_cancel_right, ← hspan_e]
        exact w.2
      · rw [SetLike.mem_coe, Convex.coneHyperplaneAffine_def, AffineSubspace.mem_mk',
          vsub_eq_sub, ← hspan_e] at hx
        exact ⟨⟨x - p_b, hx⟩, by simp [f]⟩
    rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume, hrank_orth,
      hf_iso.map_euclideanHausdorffMeasure, hrange]
  have hint_S₀ : ∫ w in S₀, f w =
      Convex.coneSectionVolume L b' • Convex.coneSectionCentroid L b' := by
    have hsec_eq : Convex.coneSectionVolume L b' • Convex.coneSectionCentroid L b' =
        ∫ x in Convex.properConeSection L b', x ∂μHE[d - 1] := by
      rw [Convex.coneSectionCentroid_def, smul_smul,
        mul_inv_cancel₀ (Convex.coneSectionVolume_pos hint hb').ne', one_smul]
    rw [hsec_eq]
    have hf_emb : MeasurableEmbedding f :=
      ((Homeomorph.addRight p_b).measurableEmbedding.comp
        (Isometry.isClosedEmbedding isometry_subtype_coe).measurableEmbedding)
    have hrestrict : (μHE[d - 1] : Measure F).restrict (Convex.properConeSection L b') =
        ((volume : Measure (ℝ ∙ e)ᗮ).restrict S₀).map f := by
      rw [← Set.inter_eq_left.mpr (Convex.coneSection_subset_coneHyperplane L b'),
        ← Measure.restrict_restrict (Convex.isClosed_coneSection L b').measurableSet,
        ← hmap_f, Measure.restrict_map hf_emb.measurable
          (Convex.isClosed_coneSection L b').measurableSet,
        ← hS₀_img, Set.preimage_image_eq _ hf_emb.injective]
    change _ = ∫ x, id x ∂((μHE[d - 1] : Measure F).restrict (Convex.properConeSection L b'))
    rw [hrestrict, integral_map hf_emb.measurable.aemeasurable
      continuous_id.aestronglyMeasurable]
    rfl
  have hinner_zero : ∀ s ∉ Set.Ioc (0 : ℝ) ‖b'‖⁻¹, ∫ y : (ℝ ∙ e)ᗮ, g (y, s) = 0 := by
    intro s hs
    have hforall : ∀ y : (ℝ ∙ e)ᗮ, g (y, s) = 0 := by
      intro y
      by_cases hy : Φ (y, s) ∈ Kcap
      · have hby : ⟪b', Φ (y, s)⟫ = ‖b'‖ * s := by
          dsimp [Φ]
          rw [TauCeti.orthogonalLineEquiv_apply, inner_add_right, real_inner_smul_right]
          conv_lhs => rw [hb'_eq]
          rw [real_inner_smul_left, Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2,
            mul_zero, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq, he_norm,
            one_pow, mul_one]
          ring
        rcases le_or_gt s 0 with hs0 | hs_pos
        · rcases eq_or_lt_of_le hs0 with rfl | hs_neg
          · have hzero_inner : ⟪b', Φ (y, 0)⟫ = 0 := by simpa using hby
            have hmem0 : Φ (y, 0) = 0 := by
              by_contra hne
              have hpos := L.inner_mem_strictDualCone_pos hb' hy.1 hne
              linarith
            simp [g, hmem0]
          · have hneg : ⟪b', Φ (y, s)⟫ < 0 := by
              rw [hby]; exact mul_neg_of_pos_of_neg hnb'_pos hs_neg
            have hnonneg : 0 ≤ ⟪b', Φ (y, s)⟫ := L.inner_nonneg_of_mem_strictDualCone hb' hy.1
            linarith
        · have hgt : ‖b'‖⁻¹ < s := by
            by_contra hle
            exact hs ⟨hs_pos, not_lt.mp hle⟩
          have h1 : 1 < ⟪b', Φ (y, s)⟫ := by
            have hlt' : 1 / ‖b'‖ < s := by simpa [one_div] using hgt
            have hmul := (div_lt_iff₀ hnb'_pos).mp hlt'
            rw [hby]
            linarith
          linarith [hy.2]
      · simp [g, hy]
    exact integral_eq_zero_of_ae (Eventually.of_forall hforall)
  have hinner_Ioc : ∀ s ∈ Set.Ioc (0 : ℝ) ‖b'‖⁻¹,
      ∫ y : (ℝ ∙ e)ᗮ, g (y, s) =
        (‖b'‖ * s) ^ d • (Convex.coneSectionVolume L b' • Convex.coneSectionCentroid L b') := by
    intro s hs
    have hs_pos : 0 < s := hs.1
    let t : ℝ := ‖b'‖ * s
    have ht_pos : 0 < t := mul_pos hnb'_pos hs_pos
    have ht_le : t ≤ 1 := by
      have : s ≤ 1 / ‖b'‖ := by simpa [one_div] using hs.2
      have h1 := (le_div_iff₀ hnb'_pos).mp this
      simpa [t, mul_comm] using h1
    have hpre_s : ∀ y : (ℝ ∙ e)ᗮ, Φ (y, s) ∈ Kcap ↔ y ∈ t • S₀ := by
      intro y
      have hby : ⟪b', Φ (y, s)⟫ = t := by
        dsimp [Φ, t]
        rw [TauCeti.orthogonalLineEquiv_apply, inner_add_right, real_inner_smul_right]
        conv_lhs => rw [hb'_eq]
        rw [real_inner_smul_left, Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2,
          mul_zero, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq, he_norm,
          one_pow, mul_one]
        ring
      have hscaled : Φ (y, s) = t • (f (t⁻¹ • y)) := by
        dsimp [Φ, f]
        simp only [TauCeti.orthogonalLineEquiv_apply, smul_add, smul_smul,
          mul_inv_cancel₀ ht_pos.ne', one_smul, hpb_eq]
        congr 2
        dsimp [t]
        field_simp [hnb'_pos.ne']
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht_pos.ne']
      refine ⟨fun hy ↦ ?_, fun hy ↦ ⟨?_, hby.le.trans ht_le⟩⟩
      · have hmem : t⁻¹ • Φ (y, s) ∈ L := L.smul_mem hy.1 (inv_nonneg.mpr ht_pos.le)
        rw [hscaled, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul] at hmem
        exact hmem
      · rw [hscaled]
        exact L.smul_mem hy ht_pos.le
    have hg_eq : ∀ y : (ℝ ∙ e)ᗮ, g (y, s) = (t • S₀).indicator (fun w ↦ Φ (w, s)) y := by
      intro y
      by_cases hy : y ∈ t • S₀
      · have hy' : Φ (y, s) ∈ Kcap := (hpre_s y).mpr hy
        simp [g, hy, hy']
      · have hy' : Φ (y, s) ∉ Kcap := fun h ↦ hy ((hpre_s y).mp h)
        simp [g, hy, hy']
    simp_rw [hg_eq]
    have hsmul_meas : MeasurableSet (t • S₀) :=
      (hS₀_comp.image (Homeomorph.smulOfNeZero t ht_pos.ne').continuous).measurableSet
        |> fun h ↦ by simpa [Set.image_smul] using h
    rw [integral_indicator hsmul_meas]
    let σ : (ℝ ∙ e)ᗮ ≃ₜ (ℝ ∙ e)ᗮ := Homeomorph.smulOfNeZero t ht_pos.ne'
    have hrestrict_smul : (volume : Measure (ℝ ∙ e)ᗮ).restrict (t • S₀) =
        ((ENNReal.ofReal (t ^ (d - 1)) : ℝ≥0∞)) •
          ((volume : Measure (ℝ ∙ e)ᗮ).restrict S₀).map σ := by
      ext A hA
      rw [Measure.restrict_apply hA, smul_apply, Measure.map_apply σ.continuous.measurable hA,
        Measure.restrict_apply (σ.continuous.measurable hA), smul_eq_mul]
      have himg : t • (S₀ ∩ σ ⁻¹' A) = A ∩ t • S₀ := by
        ext w
        simp only [σ, Homeomorph.smulOfNeZero_apply, Set.mem_smul_set_iff_inv_smul_mem₀
          ht_pos.ne', Set.mem_inter_iff, Set.mem_preimage]
        rw [and_comm]
        exact and_congr_left fun _ ↦ by
          rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
      rw [← himg, Measure.addHaar_smul_of_nonneg _ ht_pos.le, hrank_orth, Set.inter_comm (σ ⁻¹' A)]
    rw [hrestrict_smul, integral_smul_measure,
      integral_map (f := fun x : (ℝ ∙ e)ᗮ ↦ Φ (x, s)) σ.continuous.measurable.aemeasurable
        (Φ.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable,
      ENNReal.toReal_ofReal (pow_nonneg ht_pos.le _)]
    have hcomp_eq : ∫ w in S₀, Φ (σ w, s) = t • ∫ w in S₀, f w := by
      have hse : s • e = t • p_b := by
        dsimp [e, p_b, t]
        rw [Convex.orthProjOriginHyperplane_def, smul_smul, smul_smul, sq, mul_inv]
        congr 1
        field_simp [hnb'_pos.ne']
      have hpt : ∀ w : (ℝ ∙ e)ᗮ, Φ (σ w, s) = t • f w := fun w ↦ by
        dsimp [Φ, σ, f]
        rw [TauCeti.orthogonalLineEquiv_apply, Homeomorph.smulOfNeZero_apply, SetLike.val_smul,
          smul_add, hse]
      simp_rw [hpt, integral_smul]
    rw [hcomp_eq, smul_smul, hint_S₀]
    have hpow_d : t ^ (d - 1) * t = t ^ d := by
      conv_rhs => rw [← Nat.sub_add_cancel hd_pos, pow_succ]
    rw [hpow_d]
  rw [hLHS, ← setIntegral_eq_integral_of_forall_compl_eq_zero hinner_zero,
    setIntegral_congr_fun measurableSet_Ioc hinner_Ioc, integral_smul_const]
  have h_int_t : ∫ s in Set.Ioc (0 : ℝ) ‖b'‖⁻¹, (‖b'‖ * s) ^ d =
      (‖b'‖ * ((d : ℝ) + 1))⁻¹ := by
    rw [← intervalIntegral.integral_of_le (inv_nonneg.mpr hnb'_pos.le)]
    simp_rw [mul_pow, intervalIntegral.integral_const_mul, integral_pow,
      zero_pow (Nat.succ_ne_zero d), sub_zero]
    rw [pow_succ, mul_inv, inv_pow]
    field_simp [hnb'_pos.ne', (show (d : ℝ) + 1 ≠ 0 by positivity)]
  rw [h_int_t, smul_smul, Convex.volume_coneTruncated_eq_coneSectionVolume_div hb']
  congr 1
  dsimp [d]
  have h1 : (Module.finrank ℝ F : ℝ) ≠ 0 := hdℝ_pos.ne'
  have h2 : (Module.finrank ℝ F : ℝ) + 1 ≠ 0 := by positivity
  field_simp [h1, h2, hnb'_pos.ne']

/-- Existence and uniqueness of a global minimizer `b'₀` of the truncated cone volume
`b' ↦ volume.real (Convex.coneTruncated L b')` over `admissibleVectors L A'` for an interior
point `A' ∈ interior (L : Set F)`. -/
theorem existsUnique_isMinOn_volume_coneTruncated_admissible [Nontrivial F] {L : ProperCone ℝ F}
    (hsal : (L : ConvexCone ℝ F).Salient) (hint : (interior (L : Set F)).Nonempty)
    {A' : F} (hA' : A' ∈ interior (L : Set F)) :
    ∃! b'₀ : F, b'₀ ∈ admissibleVectors L A' ∧
      IsMinOn (fun b' ↦ volume.real (Convex.coneTruncated L b')) (admissibleVectors L A') b'₀ := by
  let W : F → ℝ := fun b' ↦ volume.real (Convex.coneTruncated L b')
  have hsharp := L.isSharpConvexCone_interior hsal hint
  have hA'_L : A' ∈ L := interior_subset hA'
  have hA'_ne : A' ≠ 0 := hsharp.ne_zero hA'
  obtain ⟨b_init, hb_init⟩ := (L.nonempty_strictDualCone_iff).mpr hsal
  have hbA'_pos : 0 < ⟪b_init, A'⟫ := L.inner_mem_strictDualCone_pos hb_init hA'_L hA'_ne
  let b₁ : F := (⟪b_init, A'⟫)⁻¹ • b_init
  have hb₁ : b₁ ∈ admissibleVectors L A' := by
    refine ⟨L.smul_mem_strictDualCone hb_init (inv_pos.mpr hbA'_pos), ?_⟩
    rw [Convex.mem_coneHyperplane, real_inner_smul_left, inv_mul_cancel₀ hbA'_pos.ne']
  obtain ⟨δ, hδ, hδ_bound⟩ := ProperCone.exists_pos_mul_norm_le_inner_of_forall_innerDual_pos
    (ProperCone.mem_interior_iff_forall_innerDual_pos.mp hA')
  have hadm_ball : admissibleVectors L A' ⊆ Metric.closedBall (0 : F) δ⁻¹ := by
    intro b hb
    have hle : δ * ‖b‖ ≤ 1 := by
      have := hδ_bound b (L.strictDualCone_subset_innerDual hb.1)
      rwa [real_inner_comm, Convex.mem_coneHyperplane.mp hb.2] at this
    rw [Metric.mem_closedBall, dist_zero_right, ← one_div, le_div_iff₀ hδ]
    linarith
  let M : ℝ := W b₁ + 1
  let C : Set F := admissibleVectors L A' ∩ Metric.closedBall (0 : F) δ⁻¹ ∩ {b : F | W b ≤ M}
  have hC_nonempty : C.Nonempty := ⟨b₁, ⟨hb₁, hadm_ball hb₁⟩, by dsimp [M]; linarith⟩
  have hC_closed : IsClosed C :=
    isClosed_admissible_inter_closedBall_coneTruncated_le hint hA'_ne δ⁻¹ M
  have hC_compact : IsCompact C :=
    (isCompact_closedBall (0 : F) δ⁻¹).of_isClosed_subset hC_closed fun _ hb ↦ hb.1.2
  have hW_cont : ContinuousOn W C := fun b hb ↦
    (Convex.hasFDerivAt_volume_coneTruncated hint hb.1.1.1).continuousAt.continuousWithinAt
  obtain ⟨b'₀, hb'₀_C, hb'₀_min_C⟩ := hC_compact.exists_isMinOn hC_nonempty hW_cont
  have hb'₀_min : IsMinOn W (admissibleVectors L A') b'₀ := by
    intro b hb
    change W b'₀ ≤ W b
    by_cases hbC : b ∈ C
    · exact hb'₀_min_C hbC
    · have hgt : M < W b := not_le.mp fun hle ↦ hbC ⟨⟨hb, hadm_ball hb⟩, hle⟩
      have hb₀_le_b₁ : W b'₀ ≤ W b₁ := hb'₀_min_C ⟨⟨hb₁, hadm_ball hb₁⟩, by dsimp [M]; linarith⟩
      linarith [show W b₁ < M by dsimp [M]; linarith]
  refine ⟨b'₀, ⟨hb'₀_C.1.1, hb'₀_min⟩, fun b ⟨hb_adm, hb_min⟩ ↦ ?_⟩
  by_contra hne
  have hstrict := Convex.strictConvexOn_volume_coneTruncated hint
  have hmid_adm : ((2⁻¹ : ℝ) • b + (2⁻¹ : ℝ) • b'₀) ∈ admissibleVectors L A' :=
    convex_admissibleVectors L A' hb_adm hb'₀_C.1.1 (by norm_num) (by norm_num) (by norm_num)
  have hlt := hstrict.2 hb_adm.1 hb'₀_C.1.1.1 hne
    (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
  simp only [smul_eq_mul] at hlt
  have hmin1 : W b'₀ ≤ W ((2⁻¹ : ℝ) • b + (2⁻¹ : ℝ) • b'₀) := hb'₀_min hmid_adm
  have hmin2 : W b ≤ W b'₀ := hb_min hb'₀_C.1.1
  have hmin3 : W b'₀ ≤ W b := hb'₀_min hb_adm
  linarith

/-- At any minimizer `b'₀ ∈ admissibleVectors L A'` of
`b' ↦ volume.real (Convex.coneTruncated L b')`, the cross-section centroid
`Convex.coneSectionCentroid L b'₀` coincides with `A'`. -/
theorem coneSectionCentroid_eq_of_isMinOn_volume_coneTruncated [Nontrivial F] {L : ProperCone ℝ F}
    (hint : (interior (L : Set F)).Nonempty) {A' b'₀ : F} (hb'₀ : b'₀ ∈ admissibleVectors L A')
    (hmin : IsMinOn (fun b' ↦ volume.real (Convex.coneTruncated L b'))
      (admissibleVectors L A') b'₀) :
    Convex.coneSectionCentroid L b'₀ = A' := by
  have hgrad := Convex.hasGradientAt_volume_coneTruncated hint hb'₀.1
  let c : F := Convex.coneSectionCentroid L b'₀
  have hV_pos : 0 < Convex.coneSectionVolume L b'₀ := Convex.coneSectionVolume_pos hint hb'₀.1
  have hb'₀_ne : b'₀ ≠ 0 := ProperCone.ne_zero_of_mem_strictDualCone hint hb'₀.1
  have hnb'₀_pos : 0 < ‖b'₀‖ := norm_pos_iff.mpr hb'₀_ne
  have hcoef_ne : -(Convex.coneSectionVolume L b'₀ / ‖b'₀‖) ≠ 0 :=
    neg_ne_zero.mpr (div_pos hV_pos hnb'₀_pos).ne'
  have h_orth : ∀ v : F, ⟪v, A'⟫ = 0 → ⟪c, v⟫ = 0 := by
    intro v hv
    let γ : ℝ → F := fun t ↦ b'₀ + t • v
    have hγ_hyp : ∀ t : ℝ, A' ∈ Convex.coneHyperplane (γ t) := fun t ↦ by
      rw [Convex.mem_coneHyperplane, inner_add_left, real_inner_smul_left,
        Convex.mem_coneHyperplane.mp hb'₀.2, hv, mul_zero, add_zero]
    have hγ_deriv : HasDerivAt γ v 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add b'₀).congr_deriv (one_smul ℝ v)
    have hγ0 : γ 0 = b'₀ := by simp [γ]
    have hlocal : IsLocalMin (fun t ↦ volume.real (Convex.coneTruncated L (γ t))) 0 := by
      have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ admissibleVectors L A' := by
        filter_upwards [hγ_deriv.continuousAt.preimage_mem_nhds
          (by rw [hγ0]; exact L.isOpen_strictDualCone.mem_nhds hb'₀.1)] with t ht
        exact ⟨ht, hγ_hyp t⟩
      refine hmem.mono fun t ht ↦ ?_
      dsimp only
      rw [hγ0]
      exact hmin ht
    have hcomp := (hγ0 ▸ hgrad.hasFDerivAt).comp_hasDerivAt 0 hγ_deriv
    have hderiv0 := hlocal.hasDerivAt_eq_zero hcomp
    rw [hγ0] at hderiv0
    have hmul0 : -(Convex.coneSectionVolume L b'₀ / ‖b'₀‖) * ⟪c, v⟫ = 0 := by
      simpa [c, InnerProductSpace.toDual_apply_apply, real_inner_smul_left] using hderiv0
    exact (mul_eq_zero.mp hmul0).resolve_left hcoef_ne
  have hA'0 : A' ≠ 0 := by
    intro h0
    have := Convex.mem_coneHyperplane.mp hb'₀.2
    simp [h0] at this
  have hAnorm : ‖A'‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hA'0)
  let l : ℝ := ⟪c, A'⟫ / ‖A'‖ ^ 2
  let v_perp : F := c - l • A'
  have hv_orth : ⟪v_perp, A'⟫ = 0 := by
    simp only [v_perp, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, l]
    field_simp [hAnorm]
    ring
  have hv_self : ⟪v_perp, v_perp⟫ = 0 := by
    have hc_perp := h_orth v_perp hv_orth
    have hAv : ⟪A', v_perp⟫ = 0 := by rw [real_inner_comm]; exact hv_orth
    calc ⟪v_perp, v_perp⟫ = ⟪c - l • A', v_perp⟫ := rfl
      _ = ⟪c, v_perp⟫ - l * ⟪A', v_perp⟫ := by rw [inner_sub_left, real_inner_smul_left]
      _ = 0 := by rw [hc_perp, hAv, mul_zero, sub_zero]
  have hc_eq : c = l • A' := sub_eq_zero.mp (inner_self_eq_zero.mp hv_self)
  have hc_hyp : ⟪b'₀, c⟫ = 1 :=
    Convex.mem_coneHyperplane.mp (Convex.coneSectionCentroid_mem_coneHyperplane hint hb'₀.1)
  have hl1 : l = 1 := by
    rw [hc_eq, real_inner_smul_right, Convex.mem_coneHyperplane.mp hb'₀.2, mul_one] at hc_hyp
    exact hc_hyp
  change c = A'
  rw [hc_eq, hl1, one_smul]

end TruncatedConeCentroidAndMin

section BoundarySegmentMin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Degenerate centroid relation at any boundary segment minimizer `b'₀` of
`minBoundaryConeSegmentVolume K T A`. -/
theorem degenerate_centroid_relation_of_isMinOn_boundarySectionCone {K : ProperCone ℝ E}
    (hn : 2 ≤ Module.finrank ℝ E) (hsal : (K : ConvexCone ℝ E).Salient)
    {T : Submodule ℝ E} (hT_dim : Module.finrank ℝ T = Module.finrank ℝ E - 1)
    {A : E} (hAT : A ∈ T)
    (hA_int : (⟨A, hAT⟩ : T) ∈ interior (boundarySectionCone K T : Set T))
    {b'₀ : T} (hb'₀ : b'₀ ∈ admissibleVectors (boundarySectionCone K T) ⟨A, hAT⟩)
    (hmin : IsMinOn (fun b' : T ↦ volume.real (Convex.coneTruncated (boundarySectionCone K T) b'))
      (admissibleVectors (boundarySectionCone K T) ⟨A, hAT⟩) b'₀) :
    let G : T :=
      (volume.real (Convex.coneTruncated (boundarySectionCone K T) b'₀))⁻¹ •
        ∫ x in Convex.coneTruncated (boundarySectionCone K T) b'₀, x
    (0 : E) - A = (Module.finrank ℝ E : ℝ) • ((G : E) - A) := by
  have : Nontrivial T := Module.nontrivial_of_finrank_pos (R := ℝ) (M := T) (by omega)
  let K' := boundarySectionCone K T
  have hreg := isRegular_boundarySectionCone hsal hAT hA_int
  have hK'_int : (interior (K' : Set T)).Nonempty := hreg.isSolid.interior_nonempty
  dsimp only
  have hV_pos : 0 < volume.real (Convex.coneTruncated K' b'₀) :=
    Convex.volume_coneTruncated_pos hK'_int hb'₀.1
  have hint_eq := integral_coneTruncated_eq_smul_coneSectionCentroid hK'_int hb'₀.1
  have hcent_eq := coneSectionCentroid_eq_of_isMinOn_volume_coneTruncated hK'_int hb'₀ hmin
  have hG_T :
      (volume.real (Convex.coneTruncated K' b'₀))⁻¹ • ∫ x in Convex.coneTruncated K' b'₀, x =
        ((Module.finrank ℝ T : ℝ) / ((Module.finrank ℝ T : ℝ) + 1)) • (⟨A, hAT⟩ : T) := by
    rw [hint_eq, hcent_eq, smul_smul, ← mul_assoc, inv_mul_cancel₀ hV_pos.ne', one_mul]
  have hdim_eq : (Module.finrank ℝ T : ℝ) + 1 = (Module.finrank ℝ E : ℝ) := by
    have : Module.finrank ℝ T + 1 = Module.finrank ℝ E := by omega
    exact_mod_cast this
  have hnum_eq : (Module.finrank ℝ T : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by linarith
  have hG_E :
      (((volume.real (Convex.coneTruncated K' b'₀))⁻¹ •
        ∫ x in Convex.coneTruncated K' b'₀, x : T) : E) =
        (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) • A := by
    rw [hG_T, SetLike.val_smul, hdim_eq, hnum_eq]
  rw [hG_E]
  have hn_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := by
    have : (0 : ℝ) < Module.finrank ℝ E := by
      have : 0 < Module.finrank ℝ E := by omega
      exact_mod_cast this
    exact this.ne'
  calc (0 : E) - A = (-1 : ℝ) • A := by rw [zero_sub, neg_one_smul]
    _ = ((Module.finrank ℝ E : ℝ) *
          ((((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) - 1)) • A := by
        congr 1
        field_simp [hn_ne]
        ring
    _ = (Module.finrank ℝ E : ℝ) •
          ((((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) • A - A) := by
        rw [mul_smul, sub_smul, one_smul]

/-- Existence and uniqueness of the boundary minimizer `b'₀` realizing
`minBoundaryConeSegmentVolume K T A`, together with the degenerate centroid–projection relation
`(0 : E) - A = (Module.finrank ℝ E : ℝ) • ((G : E) - A)`. -/
theorem existsUnique_minBoundaryConeSegment {K : ProperCone ℝ E}
    (hn : 2 ≤ Module.finrank ℝ E) (hsal : (K : ConvexCone ℝ E).Salient)
    {T : Submodule ℝ E} (hT_dim : Module.finrank ℝ T = Module.finrank ℝ E - 1)
    {A : E} (hAT : A ∈ T)
    (hA_int : (⟨A, hAT⟩ : T) ∈ interior (boundarySectionCone K T : Set T)) :
    ∃! b'₀ : T,
      b'₀ ∈ admissibleVectors (boundarySectionCone K T) ⟨A, hAT⟩ ∧
        IsMinOn (fun b' : T ↦ volume.real (Convex.coneTruncated (boundarySectionCone K T) b'))
          (admissibleVectors (boundarySectionCone K T) ⟨A, hAT⟩) b'₀ ∧
        volume.real (Convex.coneTruncated (boundarySectionCone K T) b'₀) =
          minBoundaryConeSegmentVolume K T A ∧
        (let G : T :=
            (volume.real (Convex.coneTruncated (boundarySectionCone K T) b'₀))⁻¹ •
              ∫ x in Convex.coneTruncated (boundarySectionCone K T) b'₀, x;
          (0 : E) - A = (Module.finrank ℝ E : ℝ) • ((G : E) - A)) := by
  have : Nontrivial T := Module.nontrivial_of_finrank_pos (R := ℝ) (M := T) (by omega)
  let K' := boundarySectionCone K T
  have hreg := isRegular_boundarySectionCone hsal hAT hA_int
  have hK'_sal : (K' : ConvexCone ℝ T).Salient :=
    ProperCone.isSalient_iff_salient_toConvexCone.mp hreg.isSalient
  have hK'_int : (interior (K' : Set T)).Nonempty := hreg.isSolid.interior_nonempty
  obtain ⟨b'₀, ⟨hb'₀_adm, hb'₀_min⟩, huniq⟩ :=
    existsUnique_isMinOn_volume_coneTruncated_admissible hK'_sal hK'_int hA_int
  have hmin_eq :
      volume.real (Convex.coneTruncated K' b'₀) = minBoundaryConeSegmentVolume K T A := by
    rw [minBoundaryConeSegmentVolume_eq_sInf_of_mem K hAT]
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨volume.real (Convex.coneTruncated K' b'₀), ⟨b'₀, hb'₀_adm, rfl⟩⟩ ?_
      rintro _ ⟨b', hb', rfl⟩
      exact hb'₀_min hb'
    · exact csInf_le ⟨0, by rintro _ ⟨b', _, rfl⟩; exact MeasureTheory.measureReal_nonneg⟩
        ⟨b'₀, hb'₀_adm, rfl⟩
  have hdeg := degenerate_centroid_relation_of_isMinOn_boundarySectionCone
    hn hsal hT_dim hAT hA_int hb'₀_adm hb'₀_min
  refine ⟨b'₀, ⟨hb'₀_adm, hb'₀_min, hmin_eq, hdeg⟩, ?_⟩
  intro b' ⟨hb'_adm, hb'_min, _, _⟩
  exact huniq b' ⟨hb'_adm, hb'_min⟩

end BoundarySegmentMin

end Papers.arxiv_2502_19381
