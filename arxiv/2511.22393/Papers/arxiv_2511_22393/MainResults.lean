module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Haddad, C. Hugo Jiménez, Rafael
   Villa, "Centroids of sections of convex bodies and Lusternik-Schnirelmann category",
   arXiv:2511.22393 (v1), https://arxiv.org/abs/2511.22393v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2511_22393.Defs
public import Papers.arxiv_2511_22393.SectionVolume

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2511_22393.LusternikSchnirelmann

/-!
# Main Multiplicity Theorem and Geometric Corollaries for `arXiv:2511.22393v1`

This module proves the main critical-point characterization, supporting-hyperplane multiplicity
theorem, and both geometric corollaries under standard Lean axioms for Julian Haddad, C. Hugo
Jiménez, and Rafael Villa, *"Centroids of sections of convex bodies and Lusternik-Schnirelmann
category"* (`arXiv:2511.22393v1`), together with a concrete non-smooth polytope witness in `ℝ²`.

## Main declarations

* `sectionCentroid_eq_gradient_supportFun_of_isSphereCriticalPoint`,
  `sectionCentroid_mem_frontier_inter_of_isSphereCriticalPoint`: at every spherical critical point
  `z ∈ S^{n-1}` of `v ↦ V_{K, h_L}(v)`, the section centroid `c(K ∩ H_{h_L(z), z})` equals the
  Euclidean gradient `∇ h_L(z)` and lies in `∂L ∩ H_{h_L(z), z}`.
* `exists_unit_normal_pairs_sectionCentroid_mem_frontier`,
  `exists_supporting_hyperplane_pairs_sectionCentroid_mem_frontier`: existence of at least `n`
  distinct antipodal pairs `{H_i, -H_i}` of supporting hyperplanes of a symmetric strictly convex
  body `L ⊆ interior K` whose `K`-section centroids lie on `∂L`.
* `orthogonal_supporting_hyperplane_iff_starProjection_subset`,
  `exists_frontier_pairs_orthogonal_supporting_hyperplane`,
  `exists_one_dim_starProjection_subset`, and
  `exists_frontier_pairs_orthogonal_supporting_hyperplane_iff_exists_one_dim_starProjection_subset`
  (pointwise equivalence between normal supporting hyperplanes at `x ∈ ∂L` and
  `P_{\mathrm{span}(x)}(L) ⊆ L`, existence of `n` antipodal boundary pairs and `n` distinct
  `1`-dimensional orthogonal projections mapping `L` into `L`, and the equivalence between
  these two `n`-tuple conditions).
* `exists_non_antipodal_directions_sectionCentroid_eq_smul`,
  `exists_directions_sectionCentroid_eq_smul`: for every symmetric convex body `K ⊆ ℝⁿ` and
  `0 < t < \mathrm{inradius}(K)`, existence of `n` distinct unit directions `v_i ∈ S^{n-1}` with
  `c(K ∩ \{x : ⟪x, v_i⟫ = t\}) = t • v_i`.
* `cube_unitBall_main_theorem_witness`: concrete intended-domain instantiation on the non-smooth
  symmetric square `[-2, 2]² ⊆ ℝ²` and the closed unit disk `closedBall 0 1`.

## Source correspondence

* Introduction (`main_2.tex`, lines 115–137): main supporting-hyperplane centroid theorem,
  orthogonal supporting hyperplane and `1`-dimensional projection corollary
  (`\label{cor_normal}`, lines 123–129; including the equivalence theorem
  `exists_frontier_pairs_orthogonal_supporting_hyperplane_iff_exists_one_dim_starProjection_subset`
  and the fixed-distance section centroid corollary on lines 132–137).
* Section 1 (`main_2.tex`, lines 273–300): variational proof of `\label{thm_main}` via the capped
  volume functional `f(x) = V_{K, h_L}(x)` on `S^{n-1}`.

## Formalization notes

* Statement discrepancy in `\label{thm_main}` (`main_2.tex`, line 117): the source hypothesis
  writes `L ⊆ K` rather than `L ⊆ interior K`. When `∂L` meets `∂K`, a supporting hyperplane `H` of
  `L` can simultaneously support `K`, so `V_{K, h_L}` need not lie strictly in
  `(0, \mathrm{vol}_n(K))` as required by the differentiability lemma
  (`\label{lem_differentiability}`, line 181), and `\mathrm{vol}_{n-1}(K ∩ H)` can vanish.
  Strengthening `L ⊆ K` to `L ⊆ interior K` (matching the interior containment hypothesis in
  Question 3 and satisfied automatically in both corollaries) ensures
  `0 < V_{K, h_L}(v) < \mathrm{vol}_n(K)` everywhere on `S^{n-1}`.
-/

public section

open Convex MeasureTheory Metric Set
open TauCeti.PDE (IsSupportingHyperplane isSupportingHyperplane_def)
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2511_22393

/-! ### Critical-point characterization and main supporting-hyperplane theorem -/

section MainTheorem

variable {n : ℕ} {K L : Set (EuclideanSpace ℝ (Fin n))}

/-- At any critical point `z ∈ S^{n-1}` of the capped volume `v ↦ V_{K, h_L}(v)` for a convex body
`K` containing a strictly convex body `L` in its interior, the centroid of the section
`K ∩ hyperplane (supportFun L z) z` coincides with `gradient (supportFun L) z`. -/
theorem sectionCentroid_eq_gradient_supportFun_of_isSphereCriticalPoint
    (hK : IsConvexBody K) (hL : IsStrictlyConvexBody L) (hLK : L ⊆ interior K)
    {z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hcrit : IsSphereCriticalPoint (cappedVolume K (fun v ↦ supportFun L v)) z) :
    sectionCentroid K (hyperplane (supportFun L z) z) = gradient (supportFun L) z := by
  let E := EuclideanSpace ℝ (Fin n)
  let hS : sphere (0 : E) 1 → ℝ := fun v ↦ supportFun L v
  let H : Set E := hyperplane (supportFun L z) z
  have hh_c1 : IsSphereC1 hS := hL.isSphereC1_supportFun
  have hslice : ∀ v : sphere (0 : E) 1,
      0 < cappedVolume K hS v ∧ cappedVolume K hS v < volume.real K :=
    cappedVolume_supportFun_pos_and_lt hK hL.isConvexBody hLK
  have hgrad0 : sphereGradient (cappedVolume K hS) z = 0 :=
    isSphereCriticalPoint_iff.mp hcrit
  rw [sphereGradient_cappedVolume_of_isConvexBody hK hh_c1 hslice z] at hgrad0
  have hvol_pos : 0 < sectionVolume (K ∩ H) :=
    sectionVolume_inter_hyperplane_supportFun_pos hK hL.isConvexBody hLK z
  have hmul_eq : sectionVolume (K ∩ H) • sphereGradient hS z =
      orthProj z (∫ y in K ∩ H, y ∂μHE[n - 1]) := by
    have hsub : orthProj z (∫ y in K ∩ H, y ∂μHE[n - 1]) -
        sectionVolume (K ∩ H) • sphereGradient hS z = 0 := by
      simpa [H, hS, sub_eq_add_neg, add_comm] using hgrad0
    exact (sub_eq_zero.mp hsub).symm
  have hsph_eq : sphereGradient hS z = orthProj z (sectionCentroid K H) := by
    calc sphereGradient hS z
        = (sectionVolume (K ∩ H))⁻¹ • (sectionVolume (K ∩ H) • sphereGradient hS z) :=
          (inv_smul_smul₀ hvol_pos.ne' _).symm
      _ = (sectionVolume (K ∩ H))⁻¹ • orthProj z (∫ y in K ∩ H, y ∂μHE[n - 1]) := by
          rw [hmul_eq]
      _ = orthProj z ((sectionVolume (K ∩ H))⁻¹ • ∫ y in K ∩ H, y ∂μHE[n - 1]) :=
          (orthProj_smul _ _ _).symm
      _ = orthProj z (sectionCentroid K H) := by
          rw [← sectionCentroid_def K H]
  have hz_norm : ‖(z : E)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
  have hinner : ⟪(z : E), sectionCentroid K H⟫ = supportFun L z :=
    inner_sectionCentroid_hyperplane hK (supportFun L z) hz_norm hvol_pos.ne'
  calc sectionCentroid K H
      = ⟪(z : E), sectionCentroid K H⟫ • (z : E) + orthProj z (sectionCentroid K H) :=
        eq_inner_smul_add_orthProj (z : E) (sectionCentroid K H)
    _ = supportFun L z • (z : E) + sphereGradient hS z := by
        rw [hinner, hsph_eq]
    _ = gradient (supportFun L) z :=
        (hL.gradient_supportFun_eq_add_sphereGradient z).symm

/-- At any critical point `z ∈ S^{n-1}` of `v ↦ V_{K, h_L}(v)` for a convex body `K` and a
strictly convex body `L ⊆ interior K`, the section centroid `c(K ∩ hyperplane (supportFun L z) z)`
belongs to `frontier L ∩ hyperplane (supportFun L z) z` (the unique boundary contact point of `L`
with that supporting hyperplane). -/
theorem sectionCentroid_mem_frontier_inter_of_isSphereCriticalPoint
    (hK : IsConvexBody K) (hL : IsStrictlyConvexBody L) (hLK : L ⊆ interior K)
    {z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hcrit : IsSphereCriticalPoint (cappedVolume K (fun v ↦ supportFun L v)) z) :
    sectionCentroid K (hyperplane (supportFun L z) z) ∈
      frontier L ∩ hyperplane (supportFun L z) z := by
  have hz_norm : ‖(z : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
  have hz_ne : (z : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h0 ↦ by simp [h0] at hz_norm
  rw [sectionCentroid_eq_gradient_supportFun_of_isSphereCriticalPoint hK hL hLK hcrit]
  exact hL.gradient_supportFun_mem hz_ne

/-- Unit-normal formulation of the main multiplicity theorem: for origin-symmetric convex bodies
`K, L ⊆ ℝⁿ` with `L` strictly convex and `L ⊆ interior K`, there exist `n` pairwise non-equal and
non-antipodal unit vectors `z_0, ..., z_{n-1} ∈ S^{n-1}` such that for both `z_i` and `-z_i`, the
section centroid of `K` along the corresponding supporting hyperplane of `L` lies on `∂L`. -/
theorem exists_unit_normal_pairs_sectionCentroid_mem_frontier
    (hK : IsCenteredSymmetricConvexBody K) (hL_symm : IsCenteredSymmetricConvexBody L)
    (hL_strict : IsStrictlyConvexBody L) (hLK : L ⊆ interior K) :
    ∃ z : Fin n → sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∀ i,
        sectionCentroid K (hyperplane (supportFun L (z i)) (z i)) ∈
          frontier L ∩ hyperplane (supportFun L (z i)) (z i) ∧
        sectionCentroid K (hyperplane (supportFun L (-z i)) (-z i)) ∈
          frontier L ∩ hyperplane (supportFun L (-z i)) (-z i)) ∧
      ∀ i j, i ≠ j →
        (z i : EuclideanSpace ℝ (Fin n)) ≠ z j ∧
          (z i : EuclideanSpace ℝ (Fin n)) ≠ -(z j : EuclideanSpace ℝ (Fin n)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let hS : sphere (0 : E) 1 → ℝ := fun v ↦ supportFun L v
  have hKb := isConvexBody_of_isCenteredSymmetricConvexBody hK
  have hf_c1 : IsSphereC1 (cappedVolume K hS) :=
    isSphereC1_cappedVolume_of_isConvexBody hKb hL_strict.isSphereC1_supportFun
      (cappedVolume_supportFun_pos_and_lt hKb hL_strict.isConvexBody hLK)
  have hf_even : ∀ v : sphere (0 : E) 1, cappedVolume K hS (-v) = cappedVolume K hS v :=
    cappedVolume_neg_of_even (neg_eq_of_isCenteredSymmetricConvexBody hK) fun v ↦ by
      change supportFun L ((-v : sphere (0 : E) 1) : E) = supportFun L v
      rw [coe_neg_sphere, supportFun_neg_of_symm hL_symm]
  obtain ⟨z, hz_crit, hz_dist⟩ :=
    lusternik_schnirelmann_even_c1_sphere_non_antipodal hf_c1 hf_even
  refine ⟨z, fun i ↦ ⟨?_, ?_⟩, hz_dist⟩
  · exact sectionCentroid_mem_frontier_inter_of_isSphereCriticalPoint
      hKb hL_strict hLK (hz_crit i).1
  · exact sectionCentroid_mem_frontier_inter_of_isSphereCriticalPoint
      hKb hL_strict hLK (hz_crit i).2

/-- **Main supporting-hyperplane centroid multiplicity theorem**: let `K, L ⊆ ℝⁿ` be
origin-symmetric convex bodies with `L` strictly convex and `L ⊆ interior K`. Then there exist at
least `n` distinct antipodal pairs `{H_i, -H_i}` of supporting hyperplanes of `L` such that both
`sectionCentroid K (H_i)` and `sectionCentroid K (-H_i)` belong to `frontier L`. -/
theorem exists_supporting_hyperplane_pairs_sectionCentroid_mem_frontier
    (hK : IsCenteredSymmetricConvexBody K) (hL_symm : IsCenteredSymmetricConvexBody L)
    (hL_strict : IsStrictlyConvexBody L) (hLK : L ⊆ interior K) :
    ∃ H : Fin n → Set (EuclideanSpace ℝ (Fin n)),
      (∀ i, IsSupportingHyperplane L (H i) ∧ IsSupportingHyperplane L (-H i) ∧
        sectionCentroid K (H i) ∈ frontier L ∧ sectionCentroid K (-H i) ∈ frontier L) ∧
      ∀ i j, i ≠ j →
        ({H i, -H i} : Set (Set (EuclideanSpace ℝ (Fin n)))) ≠ {H j, -H j} := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨z, hz_mem, hz_dist⟩ :=
    exists_unit_normal_pairs_sectionCentroid_mem_frontier hK hL_symm hL_strict hLK
  let H : Fin n → Set E := fun i ↦ hyperplane (supportFun L (z i)) (z i)
  have hneg_H : ∀ i, -H i = hyperplane (supportFun L (-z i)) (-z i) := fun i ↦ by
    change -hyperplane (supportFun L (z i)) (z i) =
      hyperplane (supportFun L ((-z i : sphere (0 : E) 1) : E)) ((-z i : sphere (0 : E) 1) : E)
    rw [neg_hyperplane, coe_neg_sphere, supportFun_neg_of_symm hL_symm]
  refine ⟨H, fun i ↦ ?_, fun i j hij heq ↦ ?_⟩
  · have hsupp_pos : IsSupportingHyperplane L (H i) :=
      (isSupportingHyperplane_iff_exists_sphere hL_strict.isConvexBody).mpr ⟨z i, rfl⟩
    refine ⟨hsupp_pos, isSupportingHyperplane_neg_of_symm hL_symm hsupp_pos, (hz_mem i).1.1, ?_⟩
    rw [hneg_H i]
    exact (hz_mem i).2.1
  · have hmem : H i ∈ ({H j, -H j} : Set (Set E)) := heq ▸ mem_insert (H i) {-H i}
    rcases mem_insert_iff.mp hmem with h_eq | h_neg
    · have hz_eq : z i = z j := hyperplane_supportFun_inj hL_strict.isConvexBody h_eq
      exact (hz_dist i j hij).1 (congrArg Subtype.val hz_eq)
    · rw [mem_singleton_iff, hneg_H j] at h_neg
      have hz_eq : z i = -z j := hyperplane_supportFun_inj hL_strict.isConvexBody h_neg
      have hval : (z i : E) = -(z j : E) := by
        simpa [coe_neg_sphere] using congrArg Subtype.val hz_eq
      exact (hz_dist i j hij).2 hval

end MainTheorem

/-! ### Normal supporting hyperplanes and one-dimensional orthogonal projections -/

section NormalProjections

variable {n : ℕ} {L : Set (EuclideanSpace ℝ (Fin n))}

/-- Every boundary point `x ∈ frontier L` of an origin-symmetric convex body `L` is nonzero. -/
theorem ne_zero_of_mem_frontier_of_isCenteredSymmetricConvexBody
    (hL : IsCenteredSymmetricConvexBody L) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier L) :
    x ≠ 0 := by
  rintro rfl
  exact hx.2 hL.zero_mem_interior

/-- Pointwise negation preserves `frontier L` for any origin-symmetric convex body `L`. -/
theorem neg_mem_frontier_of_isCenteredSymmetricConvexBody
    (hL : IsCenteredSymmetricConvexBody L) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier L) :
    -x ∈ frontier L := by
  refine ⟨subset_closure (hL.neg_mem (hL.isClosed.frontier_subset hx)),
    fun hneg_int ↦ hx.2 ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hneg_int)
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨ε, hε, fun y hy ↦ ?_⟩)
  have hny : -y ∈ ball (-x) ε := by
    rwa [mem_ball, dist_eq_norm, neg_sub_neg, norm_sub_rev, ← dist_eq_norm]
  simpa using hL.neg_mem (hball hny)

/-- For any origin-symmetric convex body `L ⊆ ℝⁿ` and boundary point `x ∈ frontier L`, `L` admits
a supporting hyperplane through `x` orthogonal to `x` if and only if the orthogonal projection
onto the line `ℝ ∙ x` maps `L` into `L`. -/
theorem orthogonal_supporting_hyperplane_iff_starProjection_subset
    (hL : IsCenteredSymmetricConvexBody L) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier L) :
    (∃ H, IsSupportingHyperplane L H ∧ x ∈ H ∧ ∀ y ∈ H, ⟪x, y - x⟫ = 0) ↔
      ((ℝ ∙ x).starProjection :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) '' L ⊆ L := by
  let E := EuclideanSpace ℝ (Fin n)
  have hxL : x ∈ L := hL.isClosed.frontier_subset hx
  have hx_ne : x ≠ 0 := ne_zero_of_mem_frontier_of_isCenteredSymmetricConvexBody hL hx
  have hx_sq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
  constructor
  · rintro ⟨H, hH_supp, hxH, horth⟩
    obtain ⟨u, t, hu_ne, rfl, hle, -⟩ := (isSupportingHyperplane_def L H).mp hH_supp
    have hx_ut : ⟪u, x⟫ = t := hxH
    have ht_nonneg : 0 ≤ t := by simpa using hle 0 hL.zero_mem
    have ht_ne : t ≠ 0 := fun ht0 ↦
      disjoint_left.mp (disjoint_interior_of_isSupportingHyperplane hH_supp) hL.zero_mem_interior
        (by simp [ht0])
    have ht_pos : 0 < t := lt_of_le_of_ne ht_nonneg ht_ne.symm
    have hu_sq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
    let c : ℝ := t / ‖u‖ ^ 2
    have hc_pos : 0 < c := div_pos ht_pos hu_sq_pos
    let w : E := x - c • u
    have huw : ⟪u, w⟫ = 0 := by
      rw [inner_sub_right, hx_ut, inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ hu_sq_pos.ne', sub_self]
    have hxw_H : x + w ∈ {z : E | ⟪u, z⟫ = t} := by
      change ⟪u, x + w⟫ = t
      rw [inner_add_right, hx_ut, huw, add_zero]
    have hxw : ⟪x, w⟫ = 0 := by simpa using horth (x + w) hxw_H
    have hw_sq : ‖w‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, hxw, real_inner_smul_left, huw,
        mul_zero, sub_zero]
    have hx_eq : x = c • u := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hw_sq))
    have hx_norm_sq : ‖x‖ ^ 2 = c * t := by
      rw [← real_inner_self_eq_norm_sq, hx_eq, real_inner_smul_left, ← hx_eq, hx_ut]
    have hbound : ∀ y ∈ L, ⟪x, y⟫ ≤ ‖x‖ ^ 2 := fun y hy ↦ by
      rw [hx_norm_sq, hx_eq, real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left (hle y hy) hc_pos.le
    rintro _ ⟨y, hyL, rfl⟩
    rw [Submodule.starProjection_singleton ℝ y]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    set s : ℝ := ⟪x, y⟫ / ‖x‖ ^ 2
    have hs_le : s ≤ 1 := (div_le_one hx_sq_pos).mpr (hbound y hyL)
    have hs_ge : -1 ≤ s := by
      rw [le_div_iff₀ hx_sq_pos, neg_one_mul, neg_le]
      simpa [inner_neg_right] using hbound (-y) (hL.neg_mem hyL)
    have hcomb : ((1 + s) / 2) • x + ((1 - s) / 2) • (-x) = s • x := by
      rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
      congr 1
      ring
    rw [← hcomb]
    exact hL.convex hxL (hL.neg_mem hxL) (by linarith) (by linarith) (by ring)
  · intro hproj
    let H : Set E := hyperplane (‖x‖ ^ 2) x
    have hxH : x ∈ H := mem_hyperplane_iff.mpr (real_inner_self_eq_norm_sq x)
    refine ⟨H, ?_, hxH, fun y hy ↦ ?_⟩
    · rw [isSupportingHyperplane_def]
      refine ⟨x, ‖x‖ ^ 2, hx_ne, hyperplane_def (‖x‖ ^ 2) x, (fun y hyL ↦ ?_), ⟨x, hxL, hxH⟩⟩
      by_contra hgt
      push Not at hgt
      set c : ℝ := ⟪x, y⟫ / ‖x‖ ^ 2
      have hc_gt : 1 < c := (one_lt_div hx_sq_pos).mpr hgt
      have hc_pos : 0 < c := zero_lt_one.trans hc_gt
      have hc_inv_lt : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc_gt
      have hcx_mem : c • x ∈ L := by
        have hproj_eq : (ℝ ∙ x).starProjection y = c • x := by
          simp [Submodule.starProjection_singleton, c]
        exact hproj ⟨y, hyL, hproj_eq⟩
      have hx_int : x ∈ interior L := by
        have hcomb : c⁻¹ • (c • x) + (1 - c⁻¹) • (0 : E) = x := by
          rw [smul_zero, add_zero, inv_smul_smul₀ hc_pos.ne']
        rw [← hcomb]
        exact hL.convex.combo_self_interior_mem_interior hcx_mem
          hL.zero_mem_interior (inv_nonneg.mpr hc_pos.le) (sub_pos.mpr hc_inv_lt)
          (add_sub_cancel _ _)
      exact hx.2 hx_int
    · rw [inner_sub_right, mem_hyperplane_iff.mp hy, real_inner_self_eq_norm_sq, sub_self]

/-- For `R > 0`, unit direction `u ∈ ℝⁿ` (`‖u‖ = 1`), and `|t| < R`, the centroid of the spherical
cross-section `closedBall 0 R ∩ hyperplane t u` equals `t • u`. -/
theorem sectionCentroid_closedBall_zero_hyperplane {R t : ℝ} (hR : 0 < R)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (ht : |t| < R) :
    sectionCentroid (closedBall (0 : EuclideanSpace ℝ (Fin n)) R) (hyperplane t u) = t • u := by
  let E := EuclideanSpace ℝ (Fin n)
  let B : Set E := closedBall 0 R
  let H : Set E := hyperplane t u
  let W := (ℝ ∙ u)ᗮ
  let U : Set W := {w : W | (w : E) + t • u ∈ B}
  have htu_int : t • u ∈ interior B :=
    ball_subset_interior_closedBall <| by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, hu, mul_one]
      exact ht
  have htu_H : t • u ∈ H := by
    rw [mem_hyperplane_iff, inner_smul_right, real_inner_self_eq_norm_sq, hu]
    ring
  have hvol_pos : 0 < sectionVolume (B ∩ H) :=
    sectionVolume_pos_of_inter_interior_nonempty (isConvexBody_closedBall 0 hR) hu
      ⟨t • u, htu_int, htu_H⟩
  have hU_eq : U = {w : W | ‖w‖ ^ 2 + t ^ 2 ≤ R ^ 2} := by
    ext w
    have horth : ⟪(w : E), t • u⟫ = 0 := by
      rw [inner_smul_right, real_inner_comm,
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2, mul_zero]
    have hpyth : ‖(w : E) + t • u‖ ^ 2 = ‖w‖ ^ 2 + t ^ 2 := by
      rw [norm_add_sq_real, horth, mul_zero, add_zero, Submodule.norm_coe, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, hu, one_pow, mul_one]
    change (w : E) + t • u ∈ closedBall 0 R ↔ ‖w‖ ^ 2 + t ^ 2 ≤ R ^ 2
    rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) hR.le, hpyth]
  have hU_closed : IsClosed U := by
    rw [hU_eq]
    exact isClosed_le ((continuous_norm.pow 2).add continuous_const) continuous_const
  have hU_bdd : Bornology.IsBounded U := by
    refine isBounded_closedBall (x := (0 : W)) (r := R) |>.subset fun w hw ↦ ?_
    rw [hU_eq, mem_ofPred_eq] at hw
    rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg w) hR.le]
    linarith [sq_nonneg t]
  have hU_compact : IsCompact U := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hU_closed, hU_bdd⟩
  have hint_w : IntegrableOn (fun w : W ↦ (w : E)) U volume :=
    continuous_subtype_val.continuousOn.integrableOn_compact hU_compact
  have hint_c : IntegrableOn (fun _ : W ↦ t • u) U volume :=
    continuous_const.continuousOn.integrableOn_compact hU_compact
  have hzero_w : ∫ w in U, (w : E) = 0 := by
    have hpre : (Neg.neg : W → W) ⁻¹' U = U := by
      ext w
      simp [hU_eq, norm_neg]
    have hmp : MeasurePreserving (Neg.neg : W → W) volume volume :=
      Measure.measurePreserving_neg volume
    have hemb : MeasurableEmbedding (Neg.neg : W → W) := (Homeomorph.neg W).measurableEmbedding
    have hneg_eq : ∫ w in U, (w : E) = -∫ w in U, (w : E) := by
      have hsub := hmp.setIntegral_preimage_emb hemb (fun w : W ↦ -((w : W) : E)) U
      simp only [Submodule.coe_neg, neg_neg] at hsub
      nth_rw 1 [← hpre]
      rw [hsub, integral_neg]
    have h2 : (2 : ℝ) • ∫ w in U, (w : E) = 0 := by
      rw [two_smul]
      nth_rw 2 [hneg_eq]
      exact add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hmom : ∫ z in B ∩ H, z ∂μHE[n - 1] = sectionVolume (B ∩ H) • (t • u) := by
    rw [setIntegral_inter_hyperplane_eq B t hu (fun z ↦ z), integral_add hint_w hint_c, hzero_w,
      zero_add, setIntegral_const, ← sectionVolume_inter_hyperplane_eq B t hu]
  rw [sectionCentroid_def B H, hmom, inv_smul_smul₀ hvol_pos.ne']

/-- **Normal supporting-hyperplane corollary**: for every origin-symmetric strictly convex body
`L ⊆ ℝⁿ`, there exist `n` distinct antipodal pairs `{x_i, -x_i}` of boundary points
`x_i ∈ frontier L` at which `L` admits a supporting hyperplane orthogonal to `x_i`. -/
theorem exists_frontier_pairs_orthogonal_supporting_hyperplane
    (hL_symm : IsCenteredSymmetricConvexBody L) (hL_strict : IsStrictlyConvexBody L) :
    ∃ x : Fin n → EuclideanSpace ℝ (Fin n),
      (∀ i, x i ∈ frontier L ∧ -x i ∈ frontier L ∧
        ∃ H, IsSupportingHyperplane L H ∧ x i ∈ H ∧ ∀ y ∈ H, ⟪x i, y - x i⟫ = 0) ∧
      ∀ i j, i ≠ j → ({x i, -x i} : Set (EuclideanSpace ℝ (Fin n))) ≠ {x j, -x j} := by
  rcases n with _ | m
  · exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  · let E := EuclideanSpace ℝ (Fin (m + 1))
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hL_symm.isBounded
    let R : ℝ := max M 0 + 1
    have hR_pos : 0 < R := by positivity
    let K : Set E := closedBall 0 R
    have hK : IsCenteredSymmetricConvexBody K := isCenteredSymmetricConvexBody_closedBall hR_pos
    have hLK : L ⊆ interior K := fun y hy ↦
      ball_subset_interior_closedBall <| by
        rw [mem_ball_zero_iff]
        exact (hM y hy).trans_lt (by linarith [le_max_left M 0])
    obtain ⟨z, hz_mem, hz_dist⟩ :=
      exists_unit_normal_pairs_sectionCentroid_mem_frontier hK hL_symm hL_strict hLK
    let t : Fin (m + 1) → ℝ := fun i ↦ supportFun L (z i)
    have ht_pos : ∀ i, 0 < t i := fun i ↦ by
      have hz_norm : ‖(z i : E)‖ = 1 := mem_sphere_zero_iff_norm.mp (z i).2
      exact supportFun_pos_of_symm hL_symm (fun h0 ↦ by simp [h0] at hz_norm)
    have ht_lt : ∀ i, |t i| < R := fun i ↦ by
      obtain ⟨p, hpL, hp_eq⟩ := exists_mem_inner_eq_supportFun
        hL_strict.isConvexBody.isCompact hL_symm.nonempty (z i)
      have hz_norm : ‖(z i : E)‖ = 1 := mem_sphere_zero_iff_norm.mp (z i).2
      have hti_le : t i ≤ max M 0 := by
        calc t i = ⟪p, (z i : E)⟫ := hp_eq.symm
          _ ≤ ‖p‖ * ‖(z i : E)‖ := real_inner_le_norm _ _
          _ = ‖p‖ := by rw [hz_norm, mul_one]
          _ ≤ max M 0 := (hM p hpL).trans (le_max_left M 0)
      rw [abs_of_pos (ht_pos i)]
      linarith
    let x : Fin (m + 1) → E := fun i ↦ t i • (z i : E)
    have hcent_eq : ∀ i, sectionCentroid K (hyperplane (t i) (z i)) = x i := fun i ↦
      sectionCentroid_closedBall_zero_hyperplane hR_pos
        (mem_sphere_zero_iff_norm.mp (z i).2) (ht_lt i)
    refine ⟨x, fun i ↦ ?_, fun i j hij heq ↦ ?_⟩
    · have hxi_mem : x i ∈ frontier L ∩ hyperplane (t i) (z i) := hcent_eq i ▸ (hz_mem i).1
      refine ⟨hxi_mem.1, neg_mem_frontier_of_isCenteredSymmetricConvexBody hL_symm hxi_mem.1,
        hyperplane (t i) (z i),
        (isSupportingHyperplane_iff_exists_sphere hL_strict.isConvexBody).mpr ⟨z i, rfl⟩,
        hxi_mem.2, fun y hy ↦ ?_⟩
      change ⟪t i • (z i : E), y - x i⟫ = 0
      rw [real_inner_smul_left, inner_sub_right, mem_hyperplane_iff.mp hy,
        mem_hyperplane_iff.mp hxi_mem.2, sub_self, mul_zero]
    · have hnorm_x : ∀ k, ‖x k‖ = t k := fun k ↦ by
        rw [norm_smul, Real.norm_of_nonneg (ht_pos k).le,
          mem_sphere_zero_iff_norm.mp (z k).2, mul_one]
      have hz_rec : ∀ k, (z k : E) = ‖x k‖⁻¹ • x k := fun k ↦ by
        rw [hnorm_x k, inv_smul_smul₀ (ht_pos k).ne']
      have hmem : x i ∈ ({x j, -x j} : Set E) := heq ▸ mem_insert (x i) {-x i}
      rcases mem_insert_iff.mp hmem with h_eq | h_neg
      · exact (hz_dist i j hij).1 (by rw [hz_rec i, hz_rec j, h_eq])
      · rw [mem_singleton_iff] at h_neg
        exact (hz_dist i j hij).2 (by rw [hz_rec i, hz_rec j, h_neg, norm_neg, smul_neg])

/-- **One-dimensional orthogonal-projection corollary**: for every origin-symmetric strictly convex
body `L ⊆ ℝⁿ`, there exist `n` distinct `1`-dimensional subspaces `V_0, ..., V_{n-1}` of `ℝⁿ`
whose orthogonal projections map `L` into `L`. -/
theorem exists_one_dim_starProjection_subset
    (hL_symm : IsCenteredSymmetricConvexBody L) (hL_strict : IsStrictlyConvexBody L) :
    ∃ V : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      Function.Injective V ∧
      (∀ i, Module.finrank ℝ (V i) = 1) ∧
      ∀ i, ((V i).starProjection : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) '' L ⊆ L :=
  by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨x, hx_prop, hx_dist⟩ :=
    exists_frontier_pairs_orthogonal_supporting_hyperplane hL_symm hL_strict
  let V : Fin n → Submodule ℝ E := fun i ↦ ℝ ∙ x i
  refine ⟨V, fun i j hV ↦ ?_, fun i ↦
    finrank_span_singleton
      (ne_zero_of_mem_frontier_of_isCenteredSymmetricConvexBody hL_symm (hx_prop i).1),
    fun i ↦ (orthogonal_supporting_hyperplane_iff_starProjection_subset
      hL_symm (hx_prop i).1).mp (hx_prop i).2.2⟩
  by_contra hij
  have hV_eq : (ℝ ∙ x i : Submodule ℝ E) = ℝ ∙ x j := hV
  have hxi_mem : x i ∈ ℝ ∙ x j := hV_eq ▸ Submodule.mem_span_singleton_self (x i)
  obtain ⟨c, hcx⟩ := Submodule.mem_span_singleton.mp hxi_mem
  have hxi_ne : x i ≠ 0 :=
    ne_zero_of_mem_frontier_of_isCenteredSymmetricConvexBody hL_symm (hx_prop i).1
  have hc_ne : c ≠ 0 := fun hc0 ↦ hxi_ne (by simp [← hcx, hc0])
  have hc_abs_pos : 0 < |c| := abs_pos.mpr hc_ne
  let p : E := |c| • x j
  have hp_front : p ∈ frontier L := by
    rcases le_or_gt 0 c with hc | hc
    · simpa [p, abs_of_nonneg hc, hcx] using (hx_prop i).1
    · simpa [p, abs_of_neg hc, neg_smul, hcx] using (hx_prop i).2.1
  have hp_L : p ∈ L := hL_symm.isClosed.frontier_subset hp_front
  have hxj_L : x j ∈ L := hL_symm.isClosed.frontier_subset (hx_prop j).1
  have hc_abs_eq : |c| = 1 := by
    rcases lt_trichotomy |c| 1 with hlt | heq | hgt
    · have hp_int : p ∈ interior L := by
        have hcomb : |c| • x j + (1 - |c|) • (0 : E) = p := by simp [p]
        rw [← hcomb]
        exact hL_symm.convex.combo_self_interior_mem_interior hxj_L
          hL_symm.zero_mem_interior hc_abs_pos.le (sub_pos.mpr hlt) (add_sub_cancel _ _)
      exact False.elim (hp_front.2 hp_int)
    · exact heq
    · have hc_inv_lt : |c|⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
      have hxj_int : x j ∈ interior L := by
        have hcomb : |c|⁻¹ • p + (1 - |c|⁻¹) • (0 : E) = x j := by
          simp [p, inv_smul_smul₀ hc_abs_pos.ne']
        rw [← hcomb]
        exact hL_symm.convex.combo_self_interior_mem_interior hp_L
          hL_symm.zero_mem_interior (inv_nonneg.mpr hc_abs_pos.le) (sub_pos.mpr hc_inv_lt)
          (add_sub_cancel _ _)
      exact False.elim ((hx_prop j).1.2 hxj_int)
  have hpair_eq : ({x i, -x i} : Set E) = {x j, -x j} := by
    rcases (abs_eq (zero_le_one' ℝ)).mp hc_abs_eq with rfl | rfl
    · simp [← hcx]
    · have hxi_eq : x i = -x j := by simpa using hcx.symm
      rw [hxi_eq, neg_neg, Set.pair_comm]
  exact hx_dist i j hij hpair_eq

private theorem starProjection_coe_congr {n : ℕ}
    {S₁ S₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (h : S₁ = S₂) :
    (S₁.starProjection : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      S₂.starProjection := by
  subst h
  rfl

/-- **Equivalence in the normal supporting-hyperplane corollary**: for any origin-symmetric
convex body `L ⊆ ℝⁿ`, there exist `n` distinct antipodal pairs `{x_i, -x_i} ⊆ ∂L` admitting
orthogonal supporting hyperplanes if and only if there exist `n` distinct `1`-dimensional
subspaces `V_0, ..., V_{n-1}` of `ℝⁿ` whose orthogonal projections map `L` into `L`. -/
theorem
    exists_frontier_pairs_orthogonal_supporting_hyperplane_iff_exists_one_dim_starProjection_subset
    (hL_symm : IsCenteredSymmetricConvexBody L) :
    (∃ x : Fin n → EuclideanSpace ℝ (Fin n),
      (∀ i, x i ∈ frontier L ∧ -x i ∈ frontier L ∧
        ∃ H, IsSupportingHyperplane L H ∧ x i ∈ H ∧ ∀ y ∈ H, ⟪x i, y - x i⟫ = 0) ∧
      ∀ i j, i ≠ j → ({x i, -x i} : Set (EuclideanSpace ℝ (Fin n))) ≠ {x j, -x j}) ↔
    (∃ V : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      Function.Injective V ∧
      (∀ i, Module.finrank ℝ (V i) = 1) ∧
      ∀ i, ((V i).starProjection : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) '' L ⊆ L) :=
  by
  let E := EuclideanSpace ℝ (Fin n)
  constructor
  · rintro ⟨x, hx_prop, hx_dist⟩
    let V : Fin n → Submodule ℝ E := fun i ↦ ℝ ∙ x i
    refine ⟨V, fun i j hV ↦ ?_, fun i ↦
      finrank_span_singleton
        (ne_zero_of_mem_frontier_of_isCenteredSymmetricConvexBody hL_symm (hx_prop i).1),
      fun i ↦ (orthogonal_supporting_hyperplane_iff_starProjection_subset
        hL_symm (hx_prop i).1).mp (hx_prop i).2.2⟩
    by_contra hij
    have hV_eq : (ℝ ∙ x i : Submodule ℝ E) = ℝ ∙ x j := hV
    have hxi_mem : x i ∈ ℝ ∙ x j := hV_eq ▸ Submodule.mem_span_singleton_self (x i)
    obtain ⟨c, hcx⟩ := Submodule.mem_span_singleton.mp hxi_mem
    have hgi : gauge L (x i) = 1 := hL_symm.mem_frontier_iff_gauge_eq_one.mp (hx_prop i).1
    have hgj : gauge L (x j) = 1 := hL_symm.mem_frontier_iff_gauge_eq_one.mp (hx_prop j).1
    have hc_abs : |c| = 1 := by
      simpa [← hcx, hL_symm.gauge_smul, hgj] using hgi
    have hpair_eq : ({x i, -x i} : Set E) = {x j, -x j} := by
      rcases (abs_eq (zero_le_one' ℝ)).mp hc_abs with rfl | rfl
      · simp [← hcx]
      · have hxi_eq : x i = -x j := by simpa using hcx.symm
        rw [hxi_eq, neg_neg, Set.pair_comm]
    exact hx_dist i j hij hpair_eq
  · rintro ⟨V, hV_inj, hV_dim, hV_proj⟩
    have hu_ex : ∀ i, ∃ u : E, u ∈ V i ∧ u ≠ 0 := fun i ↦
      Submodule.exists_mem_ne_zero_of_ne_bot fun hbot ↦ by
        have h0 := hV_dim i
        rw [hbot, finrank_bot] at h0
        exact one_ne_zero h0.symm
    choose u hu_mem hu_ne using hu_ex
    have hspan_u : ∀ i, (ℝ ∙ u i : Submodule ℝ E) = V i := fun i ↦
      Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem (u i) (V i)).mpr (hu_mem i))
        ((finrank_span_singleton (hu_ne i)).trans (hV_dim i).symm)
    let x : Fin n → E := fun i ↦ (gauge L (u i))⁻¹ • u i
    have hg_pos : ∀ i, 0 < gauge L (u i) := fun i ↦ hL_symm.pos_gauge_of_ne_zero (hu_ne i)
    have hx_gauge : ∀ i, gauge L (x i) = 1 := fun i ↦ by
      rw [hL_symm.gauge_smul, abs_of_pos (inv_pos.mpr (hg_pos i)),
        inv_mul_cancel₀ (hg_pos i).ne']
    have hx_front : ∀ i, x i ∈ frontier L := fun i ↦
      hL_symm.mem_frontier_iff_gauge_eq_one.mpr (hx_gauge i)
    have hspan_x : ∀ i, (ℝ ∙ x i : Submodule ℝ E) = V i := fun i ↦
      (Submodule.span_singleton_smul_eq (Ne.isUnit (inv_ne_zero (hg_pos i).ne'))
        (u i)).trans (hspan_u i)
    refine ⟨x, fun i ↦ ⟨hx_front i,
      neg_mem_frontier_of_isCenteredSymmetricConvexBody hL_symm (hx_front i),
      (orthogonal_supporting_hyperplane_iff_starProjection_subset
        hL_symm (hx_front i)).mpr ?_⟩, fun i j hij heq ↦ ?_⟩
    · rw [starProjection_coe_congr (hspan_x i)]
      exact hV_proj i
    · have hmem : x i ∈ ({x j, -x j} : Set E) := heq ▸ mem_insert (x i) {-x i}
      have hV_eq : V i = V j := by
        rcases mem_insert_iff.mp hmem with h_eq | h_neg
        · exact (hspan_x i).symm.trans (by rw [h_eq, hspan_x j])
        · rw [mem_singleton_iff] at h_neg
          exact (hspan_x i).symm.trans <| by
            rw [h_neg, ← neg_one_smul ℝ (x j),
              Submodule.span_singleton_smul_eq isUnit_one.neg (x j), hspan_x j]
      exact hij (hV_inj hV_eq)

end NormalProjections

/-! ### Fixed-distance section centroids inside the inradius -/

section FixedDistanceSections

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}

/-- Stronger pairwise non-antipodal form of the fixed-distance section-centroid corollary: for any
origin-symmetric convex body `K ⊆ ℝⁿ` and `0 < t < inradius K`, there exist `n` pairwise non-equal
and non-antipodal unit directions `v_0, ..., v_{n-1} ∈ S^{n-1}` such that
`sectionCentroid K {x | ⟪x, v_i⟫ = t} = t • v_i`. -/
theorem exists_non_antipodal_directions_sectionCentroid_eq_smul
    (hK : IsCenteredSymmetricConvexBody K) {t : ℝ} (ht_pos : 0 < t) (ht_lt : t < inradius K) :
    ∃ v : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∀ i j, i ≠ j →
        (v i : EuclideanSpace ℝ (Fin n)) ≠ v j ∧
          (v i : EuclideanSpace ℝ (Fin n)) ≠ -(v j : EuclideanSpace ℝ (Fin n))) ∧
      ∀ i, sectionCentroid K
          {x : EuclideanSpace ℝ (Fin n) | ⟪x, (v i : EuclideanSpace ℝ (Fin n))⟫ = t} =
        t • (v i : EuclideanSpace ℝ (Fin n)) := by
  rcases n with _ | m
  · exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  · let E := EuclideanSpace ℝ (Fin (m + 1))
    let L : Set E := closedBall 0 t
    have hL_symm : IsCenteredSymmetricConvexBody L :=
      isCenteredSymmetricConvexBody_closedBall ht_pos
    have hL_strict : IsStrictlyConvexBody L := isStrictlyConvexBody_closedBall 0 ht_pos
    have hLK : L ⊆ interior K := closedBall_zero_subset_interior_of_lt_inradius hK ht_lt
    obtain ⟨v, hv_mem, hv_dist⟩ :=
      exists_unit_normal_pairs_sectionCentroid_mem_frontier hK hL_symm hL_strict hLK
    refine ⟨v, hv_dist, fun i ↦ ?_⟩
    have hv_norm : ‖(v i : E)‖ = 1 := mem_sphere_zero_iff_norm.mp (v i).2
    have hsup : supportFun L (v i) = t := by
      simp [L, supportFun_closedBall ht_pos.le, hv_norm]
    have hset : {x : E | ⟪x, (v i : E)⟫ = t} = hyperplane t (v i) := by
      ext x
      exact mem_hyperplane_iff_inner_right.symm
    rw [hset]
    let c : E := sectionCentroid K (hyperplane t (v i))
    have hc_mem : c ∈ frontier L ∩ hyperplane t (v i) := by
      change sectionCentroid K (hyperplane t (v i)) ∈ frontier L ∩ hyperplane t (v i)
      rw [← hsup]
      exact (hv_mem i).1
    have hc_norm : ‖c‖ ≤ t :=
      mem_closedBall_zero_iff.mp (isClosed_closedBall.frontier_subset hc_mem.1)
    have hc_inner : ⟪c, (v i : E)⟫ = t := by
      rw [real_inner_comm, mem_hyperplane_iff.mp hc_mem.2]
    have hdiff_sq : ‖c - t • (v i : E)‖ ^ 2 = 0 := by
      have hle : ‖c - t • (v i : E)‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq_real, inner_smul_right, hc_inner,
          norm_smul, Real.norm_of_nonneg ht_pos.le, hv_norm, mul_one]
        nlinarith [norm_nonneg c]
      exact le_antisymm hle (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))

/-- **Fixed-distance section-centroid corollary**: for every origin-symmetric convex body `K ⊆ ℝⁿ`
and every `0 < t < inradius K`, there exist `n` distinct unit directions `v_0, ..., v_{n-1}` in
`S^{n-1}` such that `sectionCentroid K {x | ⟪x, v_i⟫ = t} = t • v_i`. -/
theorem exists_directions_sectionCentroid_eq_smul
    (hK : IsCenteredSymmetricConvexBody K) {t : ℝ} (ht_pos : 0 < t) (ht_lt : t < inradius K) :
    ∃ v : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Function.Injective v ∧
      ∀ i, sectionCentroid K
          {x : EuclideanSpace ℝ (Fin n) | ⟪x, (v i : EuclideanSpace ℝ (Fin n))⟫ = t} =
        t • (v i : EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨v, hv_dist, hv_eq⟩ :=
    exists_non_antipodal_directions_sectionCentroid_eq_smul hK ht_pos ht_lt
  refine ⟨v, fun i j hij ↦ ?_, hv_eq⟩
  by_contra hne
  exact (hv_dist i j hne).1 (congrArg Subtype.val hij)

end FixedDistanceSections

/-! ### Concrete intended-domain witness on a non-smooth symmetric polytope -/

section ConcreteWitness

/-- The axis-aligned square `[-2, 2]² ⊆ ℝ²`, a concrete non-smooth origin-symmetric convex body
containing the closed Euclidean unit disk `closedBall 0 1` strictly inside its interior. -/
def planarSquareTwo : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | |x 0| ≤ 2 ∧ |x 1| ≤ 2}

/-- Definitional unfolding of `planarSquareTwo`. -/
theorem planarSquareTwo_def :
    planarSquareTwo = {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 2 ∧ |x 1| ≤ 2} := by rfl

/-- Characterization of membership in `planarSquareTwo`. -/
@[simp, grind =]
theorem mem_planarSquareTwo_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarSquareTwo ↔ |x 0| ≤ 2 ∧ |x 1| ≤ 2 := by rfl

private theorem closedBall_two_subset_planarSquareTwo :
    closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 ⊆ planarSquareTwo := fun x hx ↦ by
  rw [mem_closedBall_zero_iff] at hx
  exact ⟨(Real.norm_eq_abs (x 0) ▸ PiLp.norm_apply_le x 0).trans hx,
    (Real.norm_eq_abs (x 1) ▸ PiLp.norm_apply_le x 1).trans hx⟩

/-- The square `planarSquareTwo` is an origin-symmetric convex body in `ℝ²`. -/
theorem isCenteredSymmetricConvexBody_planarSquareTwo :
    IsCenteredSymmetricConvexBody planarSquareTwo := by
  rw [isCenteredSymmetricConvexBody_iff]
  have hclosed : IsClosed planarSquareTwo :=
    (isClosed_le (EuclideanSpace.proj 0).continuous.abs continuous_const).inter
      (isClosed_le (EuclideanSpace.proj 1).continuous.abs continuous_const)
  have hbdd : Bornology.IsBounded planarSquareTwo := by
    refine isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 3) |>.subset
      fun x ⟨hx0, hx1⟩ ↦ ?_
    rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg x) (by norm_num),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h0 : (x 0) ^ 2 ≤ 4 := by nlinarith [abs_le.mp hx0]
    have h1 : (x 1) ^ 2 ≤ 4 := by nlinarith [abs_le.mp hx1]
    linarith
  have hball_int : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 ⊆ interior planarSquareTwo :=
    isOpen_ball.subset_interior_iff.mpr
      (ball_subset_closedBall.trans closedBall_two_subset_planarSquareTwo)
  refine ⟨?_, hclosed, hbdd, hball_int (mem_ball_self (by norm_num)), ?_⟩
  · intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · calc |(a • x + b • y) 0| = |a * x 0 + b * y 0| := rfl
        _ ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
        _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 2 + b * 2 := add_le_add (mul_le_mul_of_nonneg_left hx.1 ha)
            (mul_le_mul_of_nonneg_left hy.1 hb)
        _ = 2 := by linarith
    · calc |(a • x + b • y) 1| = |a * x 1 + b * y 1| := rfl
        _ ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
        _ = a * |x 1| + b * |y 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 2 + b * 2 := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
            (mul_le_mul_of_nonneg_left hy.2 hb)
        _ = 2 := by linarith
  · intro x hx
    simpa [Set.mem_neg] using hx

/-- The polytope `planarSquareTwo` is not strictly convex: its vertical supporting line `x_0 = 2`
meets `frontier planarSquareTwo` in more than one point. -/
theorem not_isStrictlyConvexBody_planarSquareTwo : ¬ IsStrictlyConvexBody planarSquareTwo := by
  rw [isStrictlyConvexBody_iff]
  rintro ⟨hconv, huniq⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have h1 : e₀ 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [e₀] at h1
  let p : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
  let q : EuclideanSpace ℝ (Fin 2) := !₂[2, 1]
  have hp_mem : p ∈ planarSquareTwo := by norm_num [p]
  have hq_mem : q ∈ planarSquareTwo := by norm_num [q]
  have hp_H : p ∈ hyperplane 2 e₀ := by
    rw [mem_hyperplane_iff, PiLp.inner_apply, Fin.sum_univ_two]
    simp [e₀, p]
  have hq_H : q ∈ hyperplane 2 e₀ := by
    rw [mem_hyperplane_iff, PiLp.inner_apply, Fin.sum_univ_two]
    simp [e₀, q]
  have hsupp : IsSupportingHyperplane planarSquareTwo (hyperplane 2 e₀) := by
    rw [isSupportingHyperplane_def]
    refine ⟨e₀, 2, he₀_ne, hyperplane_def 2 e₀, (fun y hy ↦ ?_), ⟨p, hp_mem, hp_H⟩⟩
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    have hy0 : y 0 ≤ 2 := (abs_le.mp hy.1).2
    simpa [e₀] using hy0
  have hinter := inter_eq_frontier_inter_of_isSupportingHyperplane hsupp hconv.isClosed
  have hpF : p ∈ frontier planarSquareTwo ∩ hyperplane 2 e₀ := hinter ▸ ⟨hp_mem, hp_H⟩
  have hqF : q ∈ frontier planarSquareTwo ∩ hyperplane 2 e₀ := hinter ▸ ⟨hq_mem, hq_H⟩
  have hpq : p = q := (huniq _ hsupp).unique hpF hqF
  have h01 : p 1 = q 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hpq
  norm_num [p, q] at h01

/-- Concrete non-degenerate intended-domain witness instantiating the main theorem and both
corollaries on the non-smooth symmetric square `K = planarSquareTwo = [-2, 2]² ⊆ ℝ²` and the
strictly convex unit disk `L = closedBall 0 1 ⊆ interior K` (with `1 < inradius K`). -/
theorem cube_unitBall_main_theorem_witness :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := planarSquareTwo
    let L : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
    IsCenteredSymmetricConvexBody K ∧
      ¬ IsStrictlyConvexBody K ∧
      IsCenteredSymmetricConvexBody L ∧
      IsStrictlyConvexBody L ∧
      L ⊆ interior K ∧
      1 < inradius K ∧
      (∃ H : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)),
        (∀ i, IsSupportingHyperplane L (H i) ∧ IsSupportingHyperplane L (-H i) ∧
          sectionCentroid K (H i) ∈ frontier L ∧ sectionCentroid K (-H i) ∈ frontier L) ∧
        ∀ i j, i ≠ j →
          ({H i, -H i} : Set (Set (EuclideanSpace ℝ (Fin 2)))) ≠ {H j, -H j}) ∧
      (∃ x : Fin 2 → EuclideanSpace ℝ (Fin 2),
        (∀ i, x i ∈ frontier L ∧ -x i ∈ frontier L ∧
          ∃ H, IsSupportingHyperplane L H ∧ x i ∈ H ∧ ∀ y ∈ H, ⟪x i, y - x i⟫ = 0) ∧
        ∀ i j, i ≠ j →
          ({x i, -x i} : Set (EuclideanSpace ℝ (Fin 2))) ≠ {x j, -x j}) ∧
      (∃ V : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
        Function.Injective V ∧ (∀ i, Module.finrank ℝ (V i) = 1) ∧
        ∀ i, ((V i).starProjection :
            EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) '' L ⊆ L) ∧
      (∃ v : Fin 2 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Function.Injective v ∧
        ∀ i, sectionCentroid K
            {x : EuclideanSpace ℝ (Fin 2) | ⟪x, (v i : EuclideanSpace ℝ (Fin 2))⟫ = 1} =
          (1 : ℝ) • (v i : EuclideanSpace ℝ (Fin 2))) := by
  dsimp only
  have hK : IsCenteredSymmetricConvexBody planarSquareTwo :=
    isCenteredSymmetricConvexBody_planarSquareTwo
  have hL_symm : IsCenteredSymmetricConvexBody (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCenteredSymmetricConvexBody_closedBall zero_lt_one
  have hL_strict : IsStrictlyConvexBody (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isStrictlyConvexBody_closedBall 0 zero_lt_one
  have hLK : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ interior planarSquareTwo :=
    (closedBall_subset_ball (by norm_num : (1 : ℝ) < 2)).trans
      (isOpen_ball.subset_interior_iff.mpr
        (ball_subset_closedBall.trans closedBall_two_subset_planarSquareTwo))
  have hinr : 1 < inradius planarSquareTwo := by
    have hbdd : BddAbove {r : ℝ | 0 < r ∧
        ∃ c : EuclideanSpace ℝ (Fin 2), c ∈ planarSquareTwo ∧
          ball c r ⊆ planarSquareTwo} :=
      ⟨Metric.diam planarSquareTwo / 2, fun r ⟨_, _, _, hr⟩ ↦ by
        linarith [two_mul_le_diam_of_ball_subset hK.isBounded hr]⟩
    have h2_le : (2 : ℝ) ≤ inradius planarSquareTwo := by
      rw [inradius_def]
      exact le_csSup hbdd ⟨by norm_num, 0, hK.zero_mem,
        ball_subset_closedBall.trans closedBall_two_subset_planarSquareTwo⟩
    linarith
  exact ⟨hK, not_isStrictlyConvexBody_planarSquareTwo, hL_symm, hL_strict, hLK, hinr,
    exists_supporting_hyperplane_pairs_sectionCentroid_mem_frontier hK hL_symm hL_strict hLK,
    exists_frontier_pairs_orthogonal_supporting_hyperplane hL_symm hL_strict,
    exists_one_dim_starProjection_subset hL_symm hL_strict,
    exists_directions_sectionCentroid_eq_smul hK zero_lt_one hinr⟩

end ConcreteWitness

end Papers.arxiv_2511_22393
