module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petar Kenderov, Oleg Mushkarov, Nikolai
   Nikolov, "A Generalization of a Classical Geometric Extremum Problem", arXiv:2506.07252,
   https://arxiv.org/abs/2506.07252. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2506_07252.HigherDimDefs

import Mathlib.Analysis.Convex.Topology
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Papers.arxiv_2506_07252.HigherDimExtrema
import Papers.arxiv_2506_07252.PlanarExterior
import Papers.arxiv_2506_07252.PlaneReductions
import Papers.arxiv_2506_07252.PolytopeBounds
import Papers.arxiv_2506_07252.StripAndAngleReductions
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Exterior Minimizer Bounds for Polytopes Without Parallel Facets (Proposition 30)

This module formalizes the end of Section 4 of Kenderov, Mushkarov, and Nikolov (`arXiv:2506.07252`,
lines 1252–1285) under standard Lean axioms:

- **Unique-supporting-hyperplane facet criterion** (`unique_supporting_hyperplane_implies_isFacet`):
  at a boundary point `A ∈ frontier C` of a compact convex polytope `C` with nonempty interior, a
  unique supporting hyperplane `H` determines a facet `C ∩ H` containing `A` in its relative
  interior (`intrinsicInterior ℝ (C ∩ H)`).
- **Positive minimum angle between non-parallel facets** (`facets_normal_sin_min_pos`): for a
  compact convex polytope with nonempty interior and no two distinct parallel facets, the sines of
  pairwise facet dihedral angles are bounded below by a positive constant `m > 0`.
- **Proposition 30** (`prop_polytope_no_parallel_facets_exterior_far_no_localMin`,
  `cor_polytope_no_parallel_facets_exterior_far_subset_frontier`): when `O` lies outside a bounded
  neighborhood `U ⊇ C`, no exterior local minimizer of `G` meets `interior C`, and every
  exterior local minimizer is contained in `frontier C`.

## Main declarations

- `prop_polytope_no_parallel_facets_exterior_far_no_localMin`
- `cor_polytope_no_parallel_facets_exterior_far_subset_frontier`

## Source correspondence

`kmn.tex` (Section 4, lines 1252–1285):
- Proposition 30 (lines 1252–1285): `prop_polytope_no_parallel_facets_exterior_far_no_localMin`,
  `cor_polytope_no_parallel_facets_exterior_far_subset_frontier`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology
open scoped Real InnerProductSpace

namespace Papers.arxiv_2506_07252

/-! ### Proposition 30: Exterior local minimizers for polytopes without parallel facets -/

section Prop30ExteriorMinNoParallel

private lemma unique_supporting_hyperplane_implies_isFacet {n : ℕ} {C : Set (E n)}
    (hC : Convex.IsCompactPolyhedron C) (hC_int : (interior C).Nonempty)
    {A : E n} (hA_fr : A ∈ frontier C) {H : AffineSubspace ℝ (E n)}
    (hH : IsSupportingHyperplane C A H)
    (huniq : ∀ H' : AffineSubspace ℝ (E n), IsSupportingHyperplane C A H' → H' = H) :
    Convex.IsFacet C (C ∩ H) ∧ H = affineSpan ℝ (C ∩ H) ∧
      A ∈ intrinsicInterior ℝ (C ∩ H) := by
  rcases hH.exists_unit_normal with ⟨u₀, hu₀_norm, hH_eq, hle₀⟩
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀_norm
  have hA_C : A ∈ C := hH.mem_set
  have : Nontrivial (E n) := ⟨⟨u₀, 0, hu₀_ne⟩⟩
  obtain ⟨_, _, r, l, c, _, hl_ne, hC_eq⟩ :=
    Convex.isCompactPolyhedron_iff_exists_ne_zero_supportingHalfspace.mp hC
  have hmem_C : ∀ X : E n, X ∈ C ↔ ∀ i : Fin r, l i X ≤ c i := fun X ↦ by
    rw [hC_eq, mem_iInter]; simp [ContinuousLinearMap.mem_supportingHalfspace_iff]
  set I : Finset (Fin r) := Finset.univ.filter (fun i ↦ l i A = c i)
  have hI_ne : I.Nonempty := by
    by_contra hI_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hI_empty
    have hlt_all : ∀ i : Fin r, l i A < c i := fun i ↦ by
      have hne_i : l i A ≠ c i := fun heq ↦ by
        have hmem : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩
        rw [hI_empty] at hmem; exact Finset.notMem_empty i hmem
      exact lt_of_le_of_ne ((hmem_C A).mp hA_C i) hne_i
    have hA_iInter : A ∈ ⋂ i : Fin r, interior ((l i).supportingHalfspace (c i)) :=
      mem_iInter.mpr fun i ↦ by
        rw [ContinuousLinearMap.interior_supportingHalfspace (hl_ne i) (c i)]
        exact hlt_all i
    have hopen : IsOpen (⋂ i : Fin r, interior ((l i).supportingHalfspace (c i))) :=
      isOpen_iInter_of_finite fun _ ↦ isOpen_interior
    have hsub : (⋂ i : Fin r, interior ((l i).supportingHalfspace (c i))) ⊆ C := by
      rw [hC_eq]; exact iInter_mono fun _ ↦ interior_subset
    exact hA_fr.2 (interior_maximal hsub hopen hA_iInter)
  have h_lin : ∀ i ∈ I, ∃ a : ℝ, (InnerProductSpace.toDual ℝ (E n)).symm (l i) = a • u₀ := by
    intro i hi
    have hi_eq : l i A = c i := (Finset.mem_filter.mp hi).2
    set u_i : E n := (InnerProductSpace.toDual ℝ (E n)).symm (l i)
    have hu_i_apply : ∀ X : E n, ⟪u_i, X⟫_ℝ = l i X := fun X ↦
      InnerProductSpace.toDual_symm_apply
    have hu_i_ne : u_i ≠ 0 := fun h0 ↦ hl_ne i (by
      ext X; rw [← hu_i_apply X, h0, inner_zero_left, zero_apply])
    set H_i : AffineSubspace ℝ (E n) := AffineSubspace.mk' A (Submodule.span ℝ {u_i})ᗮ
    have hH_i : IsSupportingHyperplane C A H_i := by
      refine isSupportingHyperplane_iff.mpr
        ⟨hA_C, AffineSubspace.self_mem_mk' _ _, u_i, hu_i_ne, rfl, fun X hX ↦ ?_⟩
      rw [inner_sub_right, hu_i_apply X, hu_i_apply A, hi_eq]
      exact sub_nonpos.mpr ((hmem_C X).mp hX i)
    have hH_eq_i : H_i = H := huniq H_i hH_i
    have hdir_eq : (Submodule.span ℝ {u_i})ᗮ = (Submodule.span ℝ {u₀})ᗮ := by
      have h1 := congr_arg AffineSubspace.direction hH_eq_i
      rwa [hH_eq, AffineSubspace.direction_mk', AffineSubspace.direction_mk'] at h1
    have hsp_eq : Submodule.span ℝ {u_i} = Submodule.span ℝ {u₀} := by
      have h1 := congr_arg Submodule.orthogonal hdir_eq
      rwa [Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal] at h1
    have hu_mem : u_i ∈ Submodule.span ℝ {u₀} :=
      hsp_eq ▸ Submodule.subset_span (Set.mem_singleton u_i)
    rcases Submodule.mem_span_singleton.mp hu_mem with ⟨a, ha⟩
    exact ⟨a, ha.symm⟩
  set U : Set (E n) := {X : E n | ∀ j : Fin r, j ∉ I → l j X < c j}
  have hU_open : IsOpen U := by
    have hU_eq : U = ⋂ j : {j : Fin r // j ∉ I}, {X : E n | l j.1 X < c j.1} := by
      ext X; simp [U]
    rw [hU_eq]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt (l j.1).continuous continuous_const
  have hA_U : A ∈ U := fun j hj ↦ lt_of_le_of_ne ((hmem_C A).mp hA_C j) fun heq ↦
    hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
  have hU_nhds : U ∈ 𝓝 A := hU_open.mem_nhds hA_U
  have hUH : ∀ X ∈ U, X ∈ H → X ∈ C ∩ H := fun X hXU hXH ↦ by
    refine ⟨(hmem_C X).mpr fun i ↦ ?_, hXH⟩
    by_cases hi : i ∈ I
    · obtain ⟨a, ha⟩ := h_lin i hi
      have hi_eq : l i A = c i := (Finset.mem_filter.mp hi).2
      have horth : ⟪u₀, X - A⟫_ℝ = 0 := by
        rw [hH_eq, AffineSubspace.mem_mk', Submodule.mem_orthogonal, vsub_eq_sub] at hXH
        exact hXH u₀ (Submodule.subset_span (Set.mem_singleton u₀))
      have hliX : l i X = c i := by
        calc l i X = l i A + l i (X - A) := by rw [map_sub]; ring
          _ = c i + ⟪(InnerProductSpace.toDual ℝ (E n)).symm (l i), X - A⟫_ℝ := by
              rw [hi_eq, InnerProductSpace.toDual_symm_apply]
          _ = c i + ⟪a • u₀, X - A⟫_ℝ := by rw [ha]
          _ = c i := by rw [inner_smul_left, conj_trivial, horth, mul_zero, add_zero]
      exact hliX.le
    · exact (hXU i hi).le
  have hA_int : A ∈ intrinsicInterior ℝ (C ∩ H) := by
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨subset_affineSpan ℝ (C ∩ H) ⟨hA_C, hH.mem_hyperplane⟩, ?_⟩
    filter_upwards [hU_nhds] with y hyU hy_span
    exact hUH y hyU ((affineSpan_le.mpr inter_subset_right) hy_span)
  have hH_span : H = affineSpan ℝ (C ∩ H) := by
    refine le_antisymm (fun X hXH ↦ ?_) (affineSpan_le.mpr inter_subset_right)
    have hcont : ContinuousAt (fun t : ℝ ↦ A + t • (X - A)) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), A + t • (X - A) ∈ U :=
      hcont.preimage_mem_nhds (by simpa using hU_nhds)
    rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ, hball⟩
    set t : ℝ := δ / 2
    have ht : 0 < t := half_pos hδ
    have htU : A + t • (X - A) ∈ U := hball (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht]; dsimp [t]; linarith)
    have hXA_dir : X - A ∈ H.direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hXH hH.mem_hyperplane
    have htH : A + t • (X - A) ∈ H := by
      rw [add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction (H.direction.smul_mem t hXA_dir)
        hH.mem_hyperplane
    have ht_mem : A + t • (X - A) ∈ affineSpan ℝ (C ∩ H) :=
      subset_affineSpan ℝ (C ∩ H) (hUH _ htU htH)
    have hdir : X - A ∈ (affineSpan ℝ (C ∩ H)).direction := by
      have hv := AffineSubspace.vsub_mem_direction ht_mem
        (subset_affineSpan ℝ (C ∩ H) ⟨hA_C, hH.mem_hyperplane⟩)
      rw [vsub_eq_sub, add_sub_cancel_left] at hv
      simpa [inv_smul_smul₀ ht.ne'] using (affineSpan ℝ (C ∩ H)).direction.smul_mem t⁻¹ hv
    rw [← add_sub_cancel A X, add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction hdir
      (subset_affineSpan ℝ (C ∩ H) ⟨hA_C, hH.mem_hyperplane⟩)
  have hfacet : Convex.IsFacet C (C ∩ H) := by
    rw [Convex.isFacet_iff]
    set f₀ : StrongDual ℝ (E n) := (InnerProductSpace.toDual ℝ (E n)) u₀
    set c₀ : ℝ := ⟪u₀, A⟫_ℝ
    have hf₀_apply : ∀ X : E n, f₀ X = ⟪u₀, X⟫_ℝ := fun X ↦
      InnerProductSpace.toDual_apply_apply
    have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ by
      have h1 : f₀ u₀ = 0 := by rw [h0]; rfl
      rw [hf₀_apply, real_inner_self_eq_norm_sq, hu₀_norm, one_pow] at h1
      norm_num at h1
    have hsub₀ : C ⊆ f₀.supportingHalfspace c₀ := fun X hX ↦ by
      rw [ContinuousLinearMap.mem_supportingHalfspace_iff, hf₀_apply]
      have hle := hle₀ X hX
      rw [inner_sub_right] at hle
      linarith
    have hfr_eq : C ∩ H = C ∩ frontier (f₀.supportingHalfspace c₀) := by
      ext X; constructor
      · rintro ⟨hXC, hXH⟩
        refine ⟨hXC, ?_⟩
        rw [ContinuousLinearMap.frontier_supportingHalfspace hf₀_ne c₀, Set.mem_ofPred_eq,
          hf₀_apply]
        have horth : ⟪u₀, X - A⟫_ℝ = 0 := by
          rw [hH_eq] at hXH
          change X ∈ AffineSubspace.mk' A (Submodule.span ℝ {u₀})ᗮ at hXH
          rw [AffineSubspace.mem_mk', Submodule.mem_orthogonal, vsub_eq_sub] at hXH
          exact hXH u₀ (Submodule.subset_span (Set.mem_singleton u₀))
        rw [inner_sub_right] at horth
        dsimp [c₀]; linarith
      · rintro ⟨hXC, hXfr⟩
        rw [ContinuousLinearMap.frontier_supportingHalfspace hf₀_ne c₀, Set.mem_ofPred_eq,
          hf₀_apply] at hXfr
        refine ⟨hXC, ?_⟩
        rw [hH_eq]
        change X ∈ AffineSubspace.mk' A (Submodule.span ℝ {u₀})ᗮ
        rw [AffineSubspace.mem_mk', Submodule.mem_orthogonal, vsub_eq_sub]
        intro w hw; rcases Submodule.mem_span_singleton.mp hw with ⟨t, rfl⟩
        rw [inner_smul_left, conj_trivial, inner_sub_right, hXfr, sub_self, mul_zero]
    have hCH_ne : (C ∩ (H : Set (E n))).Nonempty := ⟨A, hA_C, hH.mem_hyperplane⟩
    have htfae : Convex.IsFace C (C ∩ H) ↔ (C ∩ (H : Set (E n)) = C ∨
        ∃ (l : StrongDual ℝ (E n)) (c : ℝ), l ≠ 0 ∧ C ⊆ l.supportingHalfspace c ∧
          C ∩ (H : Set (E n)) = C ∩ frontier (l.supportingHalfspace c)) :=
      (hC.isFace_tfae hCH_ne).out 1 3
    have hface : Convex.IsFace C (C ∩ H) := htfae.mpr (Or.inr ⟨f₀, c₀, hf₀_ne, hsub₀, hfr_eq⟩)
    obtain ⟨y₀, hy₀⟩ := hC_int
    have hne_C : C ∩ H ≠ C := fun heq ↦
      hH.not_mem_interior ((heq ▸ interior_subset hy₀).2) hy₀
    have hdim_CH : Convex.affineDim (C ∩ H) = Module.finrank ℝ H.direction := by
      rw [Convex.affineDim_eq_finrank_direction_affineSpan, ← hH_span]
    have hdim_C : Convex.affineDim C = n := affineDim_eq_of_nonempty_interior ⟨y₀, hy₀⟩
    exact ⟨hface, ⟨A, hA_C, hH.mem_hyperplane⟩, hne_C, by
      rw [hdim_CH, hdim_C]; exact hH.finrank_direction⟩
  exact ⟨hfacet, hH_span, hA_int⟩

private lemma facets_normal_sin_min_pos {n : ℕ} {C : Set (E n)}
    (hC : Convex.IsCompactPolyhedron C) (hC_int : (interior C).Nonempty)
    (hnopar : ∀ F₁ F₂ : Set (E n), Convex.IsFacet C F₁ → Convex.IsFacet C F₂ →
      F₁ ≠ F₂ → (affineSpan ℝ F₁).direction ≠ (affineSpan ℝ F₂).direction) :
    ∃ m : ℝ, 0 < m ∧
      ∀ F₁ F₂ : Set (E n), Convex.IsFacet C F₁ → Convex.IsFacet C F₂ → F₁ ≠ F₂ →
        ∀ u₁ u₂ : E n, u₁ ∈ (affineSpan ℝ F₁).directionᗮ →
          u₂ ∈ (affineSpan ℝ F₂).directionᗮ → ‖u₁‖ = 1 → ‖u₂‖ = 1 →
          m ≤ Real.sqrt (1 - ⟪u₁, u₂⟫_ℝ ^ 2) := by
  classical
  have hpoly : Convex.IsPolytope C :=
    (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hC).2
  have hdim_C : Convex.affineDim C = n := affineDim_eq_of_nonempty_interior hC_int
  have horth_dim : ∀ F : Set (E n), Convex.IsFacet C F →
      Module.finrank ℝ (affineSpan ℝ F).directionᗮ = 1 := fun F hF ↦ by
    have h1 := (Convex.isFacet_iff.mp hF).2.2.2
    rw [hdim_C, Convex.affineDim_eq_finrank_direction_affineSpan] at h1
    have h2 := Submodule.finrank_add_finrank_orthogonal (affineSpan ℝ F).direction
    rw [finrank_euclideanSpace_fin] at h2
    omega
  have hex_u : ∀ F : Set (E n), Convex.IsFacet C F →
      ∃ u : E n, u ∈ (affineSpan ℝ F).directionᗮ ∧ ‖u‖ = 1 := fun F hF ↦ by
    have hbot : (affineSpan ℝ F).directionᗮ ≠ ⊥ := fun h0 ↦ by
      have hd := horth_dim F hF; rw [h0, finrank_bot] at hd; omega
    obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    exact ⟨‖w‖⁻¹ • w, Submodule.smul_mem _ _ hw_mem, by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]⟩
  let u_of : Set (E n) → E n := fun F ↦
    if hF : Convex.IsFacet C F then (hex_u F hF).choose else 0
  have hu_of_spec : ∀ F : Set (E n), (hF : Convex.IsFacet C F) →
      u_of F ∈ (affineSpan ℝ F).directionᗮ ∧ ‖u_of F‖ = 1 := fun F hF ↦ by
    simp only [u_of, hF, dite_true]; exact (hex_u F hF).choose_spec
  have hu_pm : ∀ {F : Set (E n)} (hF : Convex.IsFacet C F) {u : E n},
      u ∈ (affineSpan ℝ F).directionᗮ → ‖u‖ = 1 → u = u_of F ∨ u = -u_of F := by
    intro F hF u hu_mem hu_norm
    obtain ⟨huF_mem, huF_norm⟩ := hu_of_spec F hF
    have huF_ne : u_of F ≠ 0 := fun h0 ↦ by simp [h0] at huF_norm
    have hsp_eq : Submodule.span ℝ {u_of F} = (affineSpan ℝ F).directionᗮ :=
      Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr huF_mem)
        (by rw [finrank_span_singleton huF_ne, horth_dim F hF])
    have hu_sp : u ∈ Submodule.span ℝ {u_of F} := hsp_eq ▸ hu_mem
    rcases Submodule.mem_span_singleton.mp hu_sp with ⟨a, rfl⟩
    have ha_abs : |a| = 1 := by
      have h1 := hu_norm
      rwa [norm_smul, Real.norm_eq_abs, huF_norm, mul_one] at h1
    rcases (abs_eq zero_le_one).mp ha_abs with rfl | rfl
    · exact Or.inl (one_smul ℝ _)
    · exact Or.inr (neg_one_smul ℝ _)
  let facetSet : Set (Set (E n)) := {F : Set (E n) | Convex.IsFacet C F}
  have hfacet_fin : facetSet.Finite :=
    hpoly.finite_faces.subset fun _ h ↦ (Convex.isFacet_iff.mp h).1
  let S : Set ℝ := insert 1
    ((fun p : Set (E n) × Set (E n) ↦ Real.sqrt (1 - ⟪u_of p.1, u_of p.2⟫_ℝ ^ 2)) ''
      {p ∈ facetSet ×ˢ facetSet | p.1 ≠ p.2})
  have hpair_fin : {p ∈ facetSet ×ˢ facetSet | p.1 ≠ p.2}.Finite :=
    (hfacet_fin.prod hfacet_fin).subset fun _ h ↦ h.1
  have hS_fin : S.Finite := (hpair_fin.image _).insert 1
  have hS_ne : S.Nonempty := ⟨1, mem_insert 1 _⟩
  have hS_pos : ∀ r ∈ S, 0 < r := by
    rintro r (rfl | ⟨⟨F₁, F₂⟩, ⟨⟨hF₁, hF₂⟩, hne⟩, rfl⟩)
    · exact zero_lt_one
    · obtain ⟨hu₁_mem, hu₁_norm⟩ := hu_of_spec F₁ hF₁
      obtain ⟨hu₂_mem, hu₂_norm⟩ := hu_of_spec F₂ hF₂
      have hu₁_ne : u_of F₁ ≠ 0 := fun h0 ↦ by simp [h0] at hu₁_norm
      have hu₂_ne : u_of F₂ ≠ 0 := fun h0 ↦ by simp [h0] at hu₂_norm
      have hdir_ne_orth : (affineSpan ℝ F₁).directionᗮ ≠ (affineSpan ℝ F₂).directionᗮ := fun heq ↦
        hnopar F₁ F₂ hF₁ hF₂ hne (by
          have h1 := congr_arg Submodule.orthogonal heq
          rwa [Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal] at h1)
      have hsp₁ : Submodule.span ℝ {u_of F₁} = (affineSpan ℝ F₁).directionᗮ :=
        Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hu₁_mem)
          (by rw [finrank_span_singleton hu₁_ne, horth_dim F₁ hF₁])
      have hsp₂ : Submodule.span ℝ {u_of F₂} = (affineSpan ℝ F₂).directionᗮ :=
        Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hu₂_mem)
          (by rw [finrank_span_singleton hu₂_ne, horth_dim F₂ hF₂])
      have hu_ne : u_of F₁ ≠ u_of F₂ := fun heq ↦ hdir_ne_orth (by rw [← hsp₁, ← hsp₂, heq])
      have hu_neg_ne : u_of F₁ ≠ -u_of F₂ := fun heq ↦ hdir_ne_orth (by
        have hsp_neg : Submodule.span ℝ {-u_of F₂} = Submodule.span ℝ {u_of F₂} := by
          rw [show -u_of F₂ = (-1 : ℝ) • u_of F₂ by simp]
          exact Submodule.span_singleton_smul_eq (IsUnit.mk0 (-1 : ℝ) (by norm_num)) (u_of F₂)
        rw [← hsp₁, ← hsp₂, heq, hsp_neg])
      have hsq_pos1 : 0 < ‖u_of F₁ - u_of F₂‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hu_ne))
      have hsq_pos2 : 0 < ‖u_of F₁ + u_of F₂‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hu_neg_ne (eq_neg_of_add_eq_zero_left h0))
      have hsq1 : ‖u_of F₁ - u_of F₂‖ ^ 2 = 2 - 2 * ⟪u_of F₁, u_of F₂⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, hu₁_norm, hu₂_norm,
          real_inner_comm (u_of F₂) (u_of F₁)]
        ring
      have hsq2 : ‖u_of F₁ + u_of F₂‖ ^ 2 = 2 + 2 * ⟪u_of F₁, u_of F₂⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq, hu₁_norm, hu₂_norm,
          real_inner_comm (u_of F₂) (u_of F₁)]
        ring
      have hsq_lt : ⟪u_of F₁, u_of F₂⟫_ℝ ^ 2 < 1 := by nlinarith
      exact Real.sqrt_pos.mpr (sub_pos.mpr hsq_lt)
  refine ⟨sInf S, hS_pos _ (hS_fin.isCompact.sInf_mem hS_ne),
    fun F₁ F₂ hF₁ hF₂ hne u₁ u₂ hu₁ hu₂ hn₁ hn₂ ↦ ?_⟩
  have hsq_eq : ⟪u₁, u₂⟫_ℝ ^ 2 = ⟪u_of F₁, u_of F₂⟫_ℝ ^ 2 := by
    rcases hu_pm hF₁ hu₁ hn₁ with rfl | rfl <;> rcases hu_pm hF₂ hu₂ hn₂ with rfl | rfl <;>
      simp only [inner_neg_left, inner_neg_right, neg_neg, neg_sq]
  rw [hsq_eq]
  exact csInf_le hS_fin.bddBelow (mem_insert_of_mem 1 ⟨(F₁, F₂), ⟨⟨hF₁, hF₂⟩, hne⟩, rfl⟩)

/-- **Proposition 30** (`kmn.tex`, lines 1252–1285):
if `C ⊂ ℝⁿ` is a convex polytope with nonempty interior and no two distinct parallel facets, then
there exists a bounded set `U` (containing `C`) such that for any `O ∉ U`, no exterior local
minimizer `[A*, B*]` of `G` intersects `interior C`. -/
theorem prop_polytope_no_parallel_facets_exterior_far_no_localMin {n : ℕ} {C : Set (E n)}
    (hC : Convex.IsCompactPolyhedron C) (hC_int : (interior C).Nonempty)
    (hnopar : ∀ F₁ F₂ : Set (E n), Convex.IsFacet C F₁ → Convex.IsFacet C F₂ →
      F₁ ≠ F₂ → (affineSpan ℝ F₁).direction ≠ (affineSpan ℝ F₂).direction) :
    ∃ U : Set (E n), Bornology.IsBounded U ∧ C ⊆ U ∧
      ∀ O A_star B_star : E n, O ∉ U →
        IsExteriorChordLocalMin C O A_star B_star →
        ¬ (segment ℝ A_star B_star ∩ interior C).Nonempty := by
  obtain ⟨m, hm_pos, hm_le⟩ := facets_normal_sin_min_pos hC hC_int hnopar
  set M : ℝ := (1 + 1 / m) / 2
  have hM_nonneg : 0 ≤ M := by positivity
  let U : Set (E n) := {X : E n | Metric.infDist X C ≤ M * Metric.diam C}
  refine ⟨U, isBounded_infDist_le hC M, subset_infDist_le hM_nonneg,
    fun O A_star B_star hO_U hmin hmeet ↦ ?_⟩
  have hO : O ∉ C := fun hOC ↦ hO_U (subset_infDist_le hM_nonneg hOC)
  have hchord := (isExteriorChordLocalMin_iff.mp hmin).1
  obtain ⟨hA_fr, hB_fr, hB_seg, _⟩ := isExteriorChord_iff.mp hchord
  have hA_C : A_star ∈ C := (hC.isClosed.frontier_eq ▸ hA_fr).1
  have hB_C : B_star ∈ C := (hC.isClosed.frontier_eq ▸ hB_fr).1
  obtain ⟨hAO, hBO⟩ := hchord.ne_origin hC.isClosed hO
  have hAB : A_star ≠ B_star := fun heq ↦ by
    rcases hmeet with ⟨M₀, hM₀_seg, hM₀_int⟩
    rw [heq, segment_same, mem_singleton_iff] at hM₀_seg
    exact hB_fr.2 (hM₀_seg ▸ hM₀_int)
  have hn : 2 ≤ n := by
    by_contra hlt; push Not at hlt
    have h01 : n = 0 ∨ n = 1 := by omega
    rcases h01 with rfl | rfl
    · obtain ⟨y₀, hy₀⟩ := hC_int
      exact hO (Subsingleton.elim O y₀ ▸ interior_subset hy₀)
    · obtain ⟨H₁, hH₁⟩ :=
        exists_isSupportingHyperplane_of_mem_frontier hC.isClosed hC.convex hC_int hA_fr
      obtain ⟨H₂, hH₂⟩ :=
        exists_isSupportingHyperplane_of_mem_frontier hC.isClosed hC.convex hC_int hB_fr
      have huniq1 : ∀ {P : E 1} {H : AffineSubspace ℝ (E 1)},
          IsSupportingHyperplane C P H → ∀ H', IsSupportingHyperplane C P H' → H' = H := by
        intro P H hHP H' hHP'
        have hd1 : H.direction = ⊥ := Submodule.finrank_eq_zero.mp (by
          have := hHP.finrank_direction; omega)
        have hd2 : H'.direction = ⊥ := Submodule.finrank_eq_zero.mp (by
          have := hHP'.finrank_direction; omega)
        exact AffineSubspace.ext_of_direction_eq (hd2.trans hd1.symm)
          ⟨P, hHP'.mem_hyperplane, hHP.mem_hyperplane⟩
      have hF₁ := unique_supporting_hyperplane_implies_isFacet hC hC_int hA_fr hH₁ (huniq1 hH₁)
      have hF₂ := unique_supporting_hyperplane_implies_isFacet hC hC_int hB_fr hH₂ (huniq1 hH₂)
      rcases hmeet with ⟨M₀, hM₀_seg, hM₀_int⟩
      have hB_not₁ : B_star ∉ H₁ := fun hB₁ ↦
        hH₁.not_mem_interior (H₁.convex.segment_subset hH₁.mem_hyperplane hB₁ hM₀_seg) hM₀_int
      have hF_ne : C ∩ H₁ ≠ C ∩ H₂ := fun heq ↦ hB_not₁ (by
        have hm : B_star ∈ C ∩ H₁ := heq ▸ ⟨hB_C, hH₂.mem_hyperplane⟩
        exact hm.2)
      have hdir_eq : (affineSpan ℝ (C ∩ H₁)).direction = (affineSpan ℝ (C ∩ H₂)).direction := by
        rw [← hF₁.2.1, ← hF₂.2.1]
        have hd1 : H₁.direction = ⊥ := Submodule.finrank_eq_zero.mp (by
          have := hH₁.finrank_direction; omega)
        have hd2 : H₂.direction = ⊥ := Submodule.finrank_eq_zero.mp (by
          have := hH₂.finrank_direction; omega)
        exact hd1.trans hd2.symm
      exact hnopar (C ∩ H₁) (C ∩ H₂) hF₁.1 hF₂.1 hF_ne hdir_eq
  obtain ⟨⟨H₁, hH₁, hH₁_uniq⟩, ⟨H₂, hH₂, hH₂_uniq⟩, hcpp_all⟩ :=
    thm_exterior_localMin_cpp hn hC.isClosed hC.convex hC_int hO hmin hmeet
  obtain ⟨hF₁_facet, hH₁_span, _⟩ :=
    unique_supporting_hyperplane_implies_isFacet hC hC_int hA_fr hH₁ hH₁_uniq
  obtain ⟨hF₂_facet, hH₂_span, _⟩ :=
    unique_supporting_hyperplane_implies_isFacet hC hC_int hB_fr hH₂ hH₂_uniq
  rcases hmeet with ⟨M₀, hM₀_seg, hM₀_int⟩
  have hB_not₁ : B_star ∉ H₁ := fun hB₁ ↦
    hH₁.not_mem_interior (H₁.convex.segment_subset hH₁.mem_hyperplane hB₁ hM₀_seg) hM₀_int
  have hA_not₂ : A_star ∉ H₂ := fun hA₂ ↦
    hH₂.not_mem_interior (H₂.convex.segment_subset hA₂ hH₂.mem_hyperplane hM₀_seg) hM₀_int
  have hF₁₂ : C ∩ H₁ ≠ C ∩ H₂ := fun heq ↦ hB_not₁ (by
    have hm : B_star ∈ C ∩ H₁ := heq ▸ ⟨hB_C, hH₂.mem_hyperplane⟩
    exact hm.2)
  have hdir_ne : H₁.direction ≠ H₂.direction := by
    intro heq
    apply hnopar (C ∩ H₁) (C ∩ H₂) hF₁_facet hF₂_facet hF₁₂
    rw [← hH₁_span, ← hH₂_span, heq]
  rcases hH₁.exists_unit_normal with ⟨u₁, hu₁_norm, hH₁_eq, _⟩
  rcases hH₂.exists_unit_normal with ⟨u₂, hu₂_norm, hH₂_eq, _⟩
  have hu₁_orth : u₁ ∈ (affineSpan ℝ (C ∩ H₁)).directionᗮ := by
    rw [← hH₁_span, hH₁_eq, AffineSubspace.direction_mk', Submodule.orthogonal_orthogonal]
    exact Submodule.subset_span (Set.mem_singleton u₁)
  have hu₂_orth : u₂ ∈ (affineSpan ℝ (C ∩ H₂)).directionᗮ := by
    rw [← hH₂_span, hH₂_eq, AffineSubspace.direction_mk', Submodule.orthogonal_orthogonal]
    exact Submodule.subset_span (Set.mem_singleton u₂)
  have hm_sin : m ≤ Real.sqrt (1 - ⟪u₁, u₂⟫_ℝ ^ 2) :=
    hm_le (C ∩ H₁) (C ∩ H₂) hF₁_facet hF₂_facet hF₁₂ u₁ u₂ hu₁_orth hu₂_orth hu₁_norm hu₂_norm
  set α : ℝ := ⟪u₁, u₂⟫_ℝ
  have hα_sq_lt : α ^ 2 < 1 := by
    by_contra hge; push Not at hge
    have h1 : 1 - α ^ 2 ≤ 0 := by linarith
    have hsq : Real.sqrt (1 - α ^ 2) = 0 := Real.sqrt_eq_zero'.mpr h1
    linarith [hm_pos, hm_sin]
  have hden_pos : 0 < 1 - α ^ 2 := sub_pos.mpr hα_sq_lt
  have hden' : 1 - ⟪u₁, u₂⟫_ℝ ^ 2 ≠ 0 := hden_pos.ne'
  set c₁ : ℝ := ⟪u₁, A_star - O⟫_ℝ
  set c₂ : ℝ := ⟪u₂, B_star - O⟫_ℝ
  set a : ℝ := (c₁ - α * c₂) / (1 - α ^ 2)
  set b : ℝ := (c₂ - α * c₁) / (1 - α ^ 2)
  set Ept : E n := O + a • u₁ + b • u₂
  have he1_sq : ⟪u₁, u₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu₁_norm, one_pow]
  have he2_sq : ⟪u₂, u₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu₂_norm, one_pow]
  have hE_H₁ : Ept ∈ H₁ := by
    rw [hH₁_eq, AffineSubspace.mem_mk', Submodule.mem_orthogonal, vsub_eq_sub]
    intro w hw; rcases Submodule.mem_span_singleton.mp hw with ⟨t, rfl⟩
    rw [inner_smul_left, conj_trivial]
    have hE_eq : Ept - A_star = (a • u₁ + b • u₂) - (A_star - O) := by dsimp [Ept]; abel
    have hinner : ⟪u₁, Ept - A_star⟫_ℝ = 0 := by
      rw [hE_eq, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, he1_sq]
      dsimp [a, b, α, c₁, c₂]; field_simp [hden']; ring
    rw [hinner, mul_zero]
  have hE_H₂ : Ept ∈ H₂ := by
    rw [hH₂_eq, AffineSubspace.mem_mk', Submodule.mem_orthogonal, vsub_eq_sub]
    intro w hw; rcases Submodule.mem_span_singleton.mp hw with ⟨t, rfl⟩
    rw [inner_smul_left, conj_trivial]
    have hE_eq : Ept - B_star = (a • u₁ + b • u₂) - (B_star - O) := by dsimp [Ept]; abel
    have hinner : ⟪u₂, Ept - B_star⟫_ℝ = 0 := by
      rw [hE_eq, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, he2_sq,
        real_inner_comm u₁ u₂]
      dsimp [a, b, α, c₁, c₂]; field_simp [hden']; ring
    rw [hinner, mul_zero]
  have hEA : Ept ≠ A_star := fun heq ↦ hA_not₂ (heq ▸ hE_H₂)
  have hEB : Ept ≠ B_star := fun heq ↦ hB_not₁ (heq ▸ hE_H₁)
  obtain ⟨u, hu, hBu⟩ := segment_eq_image ℝ O A_star ▸ hB_seg
  dsimp only at hBu
  have hu0 : u ≠ 0 := by rintro rfl; apply hBO; simpa using hBu.symm
  have hu1 : u ≠ 1 := by rintro rfl; apply hAB; simpa using hBu
  have hBA_vec : B_star - A_star = -(1 - u) • (A_star - O) := by rw [← hBu]; module
  have hEO_not : Ept - O ∉ Submodule.span ℝ {‖A_star - O‖⁻¹ • (A_star - O)} := fun hmem ↦ by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
    have hEA_vec : Ept - A_star = (t * ‖A_star - O‖⁻¹ - 1) • (A_star - O) := by
      rw [show Ept - A_star = (Ept - O) - (A_star - O) by abel, ← ht, smul_smul, sub_smul,
        one_smul]
    have hcoeff : t * ‖A_star - O‖⁻¹ - 1 ≠ 0 := fun h0 ↦ hEA (sub_eq_zero.mp (by
      rw [hEA_vec, h0, zero_smul]))
    have hEA_dir : Ept - A_star ∈ H₁.direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hE_H₁ hH₁.mem_hyperplane
    have hAO_dir : A_star - O ∈ H₁.direction := by
      have h1 : A_star - O = (t * ‖A_star - O‖⁻¹ - 1)⁻¹ • (Ept - A_star) := by
        rw [hEA_vec, inv_smul_smul₀ hcoeff]
      exact h1 ▸ H₁.direction.smul_mem _ hEA_dir
    have hBA_dir : B_star - A_star ∈ H₁.direction := hBA_vec ▸ H₁.direction.smul_mem _ hAO_dir
    exact hB_not₁ (by
      rw [← add_sub_cancel A_star B_star, add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction hBA_dir hH₁.mem_hyperplane)
  obtain ⟨hrB_pos, hrBA, hpA, hpB, hxA, hxB, hpE, hE1⟩ :=
    planeIso_coord_exterior_line_setup hC.isClosed hO hchord hAB hEO_not
  set e₁ : E n := ‖A_star - O‖⁻¹ • (A_star - O)
  have he₁ : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAO))]
  set p := PlaneIso2D.ofUnitAndVec O e₁ (Ept - O) he₁ hEO_not
  set C₂ := p.toFun ⁻¹' C
  set A₂ := p.coord A_star
  set B₂ := p.coord B_star
  set E₂ := p.coord Ept
  have hpA_c : p.toFun A₂ = A_star := by rw [hxA]; exact hpA
  have hpB_c : p.toFun B₂ = B_star := by rw [hxB]; exact hpB
  have hEO_span : Ept - O ∈ Submodule.span ℝ {u₁, u₂} := by
    rw [Submodule.mem_span_pair]
    refine ⟨a, b, ?_⟩
    dsimp [Ept]; abel
  have hL_dim_orth : Module.finrank ℝ (H₁.direction ⊓ H₂.direction)ᗮ = 2 := by
    have hsup_top : H₁.direction ⊔ H₂.direction = ⊤ := by
      by_contra hnot
      have hlt : Module.finrank ℝ ↥(H₁.direction ⊔ H₂.direction) < n := by
        calc Module.finrank ℝ ↥(H₁.direction ⊔ H₂.direction)
            < Module.finrank ℝ (⊤ : Submodule ℝ (E n)) :=
              Submodule.finrank_strictMono (lt_top_iff_ne_top.mpr hnot)
          _ = n := by rw [finrank_top, finrank_euclideanSpace_fin]
      have hle1 : H₁.direction ≤ H₁.direction ⊔ H₂.direction := le_sup_left
      have hdim1 := Submodule.finrank_mono hle1
      have h1 := hH₁.finrank_direction
      have h2 := hH₂.finrank_direction
      have hsup1 : H₁.direction ⊔ H₂.direction = H₁.direction :=
        (Submodule.eq_of_le_of_finrank_eq hle1 (by omega)).symm
      have h2_le_1 : H₂.direction ≤ H₁.direction := le_sup_right.trans hsup1.le
      exact hdir_ne (Submodule.eq_of_le_of_finrank_eq h2_le_1 (by omega)).symm
    have hinf_dim : Module.finrank ℝ ↥(H₁.direction ⊓ H₂.direction) + 2 = n := by
      have hs := Submodule.finrank_sup_add_finrank_inf_eq H₁.direction H₂.direction
      rw [hsup_top, finrank_top, finrank_euclideanSpace_fin] at hs
      have h1 := hH₁.finrank_direction
      have h2 := hH₂.finrank_direction
      omega
    have hsum := Submodule.finrank_add_finrank_orthogonal (H₁.direction ⊓ H₂.direction)
    rw [finrank_euclideanSpace_fin] at hsum
    omega
  have hli_u : LinearIndependent ℝ ![u₁, u₂] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have h1 := congr_arg (⟪u₁, ·⟫_ℝ) hg
    have h2 := congr_arg (⟪u₂, ·⟫_ℝ) hg
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      inner_add_right, inner_smul_right, he1_sq, he2_sq, inner_zero_right] at h1 h2
    rw [real_inner_comm u₁ u₂] at h2
    have h1' : g 0 + α * g 1 = 0 := by dsimp [α]; linarith
    have h2' : α * g 0 + g 1 = 0 := by dsimp [α]; linarith
    have hg0_eq : (1 - α ^ 2) * g 0 = 0 := by linear_combination h1' - α * h2'
    have hg0 : g 0 = 0 := (mul_eq_zero.mp hg0_eq).resolve_left hden_pos.ne'
    have hg1 : g 1 = 0 := by rw [hg0, mul_zero, zero_add] at h2'; exact h2'
    fin_cases i <;> [exact hg0; exact hg1]
  have hsp_u_dim : Module.finrank ℝ (Submodule.span ℝ {u₁, u₂}) = 2 := by
    have hsp : Submodule.span ℝ {u₁, u₂} = Submodule.span ℝ (Set.range ![u₁, u₂]) := by
      congr 1; ext v; simp [or_comm]
    rw [hsp, finrank_span_eq_card hli_u, Fintype.card_fin]
  have hsp_u_eq : Submodule.span ℝ {u₁, u₂} = (H₁.direction ⊓ H₂.direction)ᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ (hsp_u_dim.trans hL_dim_orth.symm)
    rw [Submodule.span_le]
    rintro v (hv | hv) <;> intro w hw
    · rw [hv]
      have hw1 : w ∈ (Submodule.span ℝ {u₁})ᗮ := by
        rw [hH₁_eq, AffineSubspace.direction_mk'] at hw; exact hw.1
      rw [real_inner_comm]
      exact hw1 u₁ (Submodule.subset_span (Set.mem_singleton u₁))
    · rw [hv]
      have hw2 : w ∈ (Submodule.span ℝ {u₂})ᗮ := by
        rw [hH₂_eq, AffineSubspace.direction_mk'] at hw; exact hw.2
      rw [real_inner_comm]
      exact hw2 u₂ (Submodule.subset_span (Set.mem_singleton u₂))
  obtain ⟨P_cpp, hP1, hP2, _⟩ := hcpp_all H₁ H₂ hH₁ hH₂
  have hAO_orth : A_star - O ∈ (H₁.direction ⊓ H₂.direction)ᗮ := by
    intro h hh
    have hp1 := mem_normalLine_iff.mp hP1 h hh.1
    have hp2 := mem_normalLine_iff.mp hP2 h hh.2
    have hBA_orth : ⟪h, B_star - A_star⟫_ℝ = 0 := by
      rw [show B_star - A_star = (P_cpp - A_star) - (P_cpp - B_star) by abel,
        inner_sub_right, hp1, hp2, sub_zero]
    rw [hBA_vec, inner_smul_right, mul_eq_zero] at hBA_orth
    exact hBA_orth.resolve_left (neg_ne_zero.mpr (sub_ne_zero.mpr hu1.symm))
  have he₁_span : e₁ ∈ Submodule.span ℝ {u₁, u₂} :=
    Submodule.smul_mem _ _ (hsp_u_eq ▸ hAO_orth)
  have hp_dir_eq : p.plane.direction = Submodule.span ℝ {u₁, u₂} := by
    have he₁_p : e₁ ∈ p.plane.direction := by
      have h1 : O + e₁ ∈ p.plane := by
        rw [← PlaneIso2D.ofUnitAndVec_e₁ O e₁ (Ept - O) he₁ hEO_not]
        have h2 : p.toFun (unitDir 0) = O + p.e₁ := by
          rw [PlaneIso2D.toFun_def, unitDir_apply_zero, unitDir_apply_one, Real.cos_zero,
            Real.sin_zero, one_smul, zero_smul, add_zero]
        rw [← h2]; exact p.mem_plane_of_toFun (unitDir 0)
      have hsub := AffineSubspace.vsub_mem_direction h1
        (by simpa [p.toFun_zero] using p.mem_plane_of_toFun 0)
      rw [vsub_eq_sub, add_sub_cancel_left] at hsub
      exact hsub
    have hEO_p : Ept - O ∈ p.plane.direction := by
      have hsub := AffineSubspace.vsub_mem_direction
        (PlaneIso2D.add_mem_ofUnitAndVec_plane O e₁ (Ept - O) he₁ hEO_not)
        (by simpa [p.toFun_zero] using p.mem_plane_of_toFun 0)
      rw [vsub_eq_sub, add_sub_cancel_left] at hsub
      exact hsub
    have hsp_le_p : Submodule.span ℝ {e₁, Ept - O} ≤ p.plane.direction := by
      rw [Submodule.span_le]; rintro v (rfl | rfl) <;> assumption
    have hsp_le_u : Submodule.span ℝ {e₁, Ept - O} ≤ Submodule.span ℝ {u₁, u₂} := by
      rw [Submodule.span_le]; rintro v (rfl | rfl) <;> assumption
    have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by simp [h0] at he₁
    have hli_p : LinearIndependent ℝ ![e₁, Ept - O] := by
      rw [Fintype.linearIndependent_iff]; intro g hg i
      have hsum : g 0 • e₁ + g 1 • (Ept - O) = 0 := by simpa [Fin.sum_univ_two] using hg
      have hg1 : g 1 = 0 := by
        by_contra h1
        apply hEO_not
        rw [Submodule.mem_span_singleton]
        refine ⟨-g 0 / g 1, ?_⟩
        have hmul : Ept - O = (-g 0 / g 1) • e₁ := by
          calc Ept - O = (g 1)⁻¹ • (g 1 • (Ept - O)) := by rw [inv_smul_smul₀ h1]
            _ = (g 1)⁻¹ • (-(g 0 • e₁)) := by rw [eq_neg_of_add_eq_zero_right hsum]
            _ = (-g 0 / g 1) • e₁ := by
                rw [smul_neg, smul_smul, ← neg_smul]; congr 1; ring
        exact hmul.symm
      have hg0 : g 0 = 0 := by
        rw [hg1, zero_smul, add_zero, smul_eq_zero] at hsum
        exact hsum.resolve_right he₁_ne
      fin_cases i <;> [exact hg0; exact hg1]
    have hsp_dim : Module.finrank ℝ (Submodule.span ℝ {e₁, Ept - O}) = 2 := by
      have hsp : Submodule.span ℝ {e₁, Ept - O} = Submodule.span ℝ (Set.range ![e₁, Ept - O]) := by
        congr 1; ext v; simp [or_comm]
      rw [hsp, finrank_span_eq_card hli_p, Fintype.card_fin]
    have hp_eq := Submodule.eq_of_le_of_finrank_eq hsp_le_p (hsp_dim.trans p.finrank_plane.symm)
    have hu_eq := Submodule.eq_of_le_of_finrank_eq hsp_le_u (hsp_dim.trans hsp_u_dim.symm)
    exact hp_eq.symm.trans hu_eq
  have hA_p : A_star ∈ p.plane := p.mem_plane_iff.mpr hpA_c.symm
  have hB_p : B_star ∈ p.plane := p.mem_plane_iff.mpr hpB_c.symm
  have hE_p : Ept ∈ p.plane := p.mem_plane_iff.mpr hpE.symm
  have hmeet_plane : ((p.plane : Set (E n)) ∩ interior C).Nonempty :=
    ⟨M₀, p.plane.convex.segment_subset hA_p hB_p hM₀_seg, hM₀_int⟩
  obtain ⟨h0_not, hC₂_int, h0_dom, hfar, hnear, hmin₂⟩ :=
    p.isExteriorChordLocalMin_transfer hC.isClosed hC.convex hO hmin ⟨M₀, hM₀_seg, hM₀_int⟩
      (PlaneIso2D.ofUnitAndVec_e₁ O e₁ (Ept - O) he₁ hEO_not)
  have hC₂_closed : IsClosed C₂ := p.preimage_isClosed hC.isClosed
  have hC₂_conv : Convex ℝ C₂ := p.preimage_convex hC.convex
  obtain ⟨l₁, hl₁_2d, hl₁_pl, hl₁_map⟩ := p.isSupportingLine2D_of_hyperplane hmeet_plane
    (hpA_c.symm ▸ hH₁)
  obtain ⟨l₂, hl₂_2d, hl₂_pl, hl₂_map⟩ := p.isSupportingLine2D_of_hyperplane hmeet_plane
    (hpB_c.symm ▸ hH₂)
  have hcpp₂ := (prop_cpp_exterior_min hC₂_closed hC₂_conv hC₂_int h0_not h0_dom hmin₂).2.2 l₁ l₂
    (hfar ▸ hl₁_pl) (hnear ▸ hl₂_pl)
  have hl_mk_line : ∀ {P_e : E n} {H : AffineSubspace ℝ (E n)} {l : AffineSubspace ℝ E2},
      P_e ∈ H → P_e ∈ p.plane → Ept ∈ H → P_e ≠ Ept →
      Module.finrank ℝ l.direction = 1 → l.map p.toAffineMap = H ⊓ p.plane →
      l = AffineSubspace.mk' E₂ (Submodule.span ℝ {p.coord P_e - E₂}) := by
    intro P_e H l hPH hPp hEH hPE hldim hlmap
    have hmem_P : p.coord P_e ∈ l := by
      have h1 : P_e ∈ (l.map p.toAffineMap : Set (E n)) := hlmap.symm ▸ ⟨hPH, hPp⟩
      rcases h1 with ⟨z, hz, hzeq⟩
      have hzeq0 : p.toFun z = P_e := by simpa [p.coe_toAffineMap] using hzeq
      have hzeq' : p.toFun z = p.toFun (p.coord P_e) := hzeq0.trans (p.mem_plane_iff.mp hPp)
      rwa [p.injective_toFun hzeq'] at hz
    have hmem_E : E₂ ∈ l := by
      have h1 : Ept ∈ (l.map p.toAffineMap : Set (E n)) := hlmap.symm ▸ ⟨hEH, hE_p⟩
      rcases h1 with ⟨z, hz, hzeq⟩
      have hzeq0 : p.toFun z = Ept := by simpa [p.coe_toAffineMap] using hzeq
      have hzeq' : p.toFun z = p.toFun E₂ := hzeq0.trans hpE.symm
      rwa [p.injective_toFun hzeq'] at hz
    have hv_dir : p.coord P_e - E₂ ∈ l.direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hmem_P hmem_E
    have hv_ne : p.coord P_e - E₂ ≠ 0 := fun h0 ↦ hPE (by
      have heq := congr_arg p.toFun (sub_eq_zero.mp h0)
      rwa [← p.mem_plane_iff.mp hPp, hpE] at heq)
    have hdir_sub : Submodule.span ℝ {p.coord P_e - E₂} = l.direction :=
      Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hv_dir)
        (by rw [finrank_span_singleton hv_ne, hldim])
    exact AffineSubspace.ext_of_direction_eq
      (hdir_sub.symm.trans (AffineSubspace.direction_mk' _ _).symm)
      ⟨E₂, hmem_E, AffineSubspace.self_mem_mk' _ _⟩
  have hl₁_eq : l₁ = AffineSubspace.mk' E₂ (Submodule.span ℝ {A₂ - E₂}) :=
    hl_mk_line hH₁.mem_hyperplane hA_p hE_H₁ hEA.symm hl₁_2d.finrank_direction hl₁_map
  have hl₂_eq : l₂ = AffineSubspace.mk' E₂ (Submodule.span ℝ {B₂ - E₂}) :=
    hl_mk_line hH₂.mem_hyperplane hB_p hE_H₂ hEB.symm hl₂_2d.finrank_direction hl₂_map
  have hray_eq : rayLine (0 : E2) 0 = AffineSubspace.mk' 0 (Submodule.span ℝ {A₂ - 0}) := by
    refine AffineSubspace.ext_of_direction_eq ?_
      ⟨0, self_mem_rayLine 0 0, AffineSubspace.self_mem_mk' _ _⟩
    have hdir : (rayLine (0 : E2) 0).direction = Submodule.span ℝ {unitDir 0} := by
      ext v; rw [Submodule.mem_span_singleton, ← AffineSubspace.vadd_mem_iff_mem_direction _
        (self_mem_rayLine 0 0), vadd_eq_add, add_comm, mem_rayLine_iff]
      exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, add_left_cancel hs.symm⟩, fun ⟨s, hs⟩ ↦ ⟨s, by rw [hs]⟩⟩
    rw [hdir, AffineSubspace.direction_mk', sub_zero, hxA, ← smul_unitDir_zero_pb (dist O A_star)]
    exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 (dist O A_star) (by linarith))
      (unitDir 0)).symm
  have hcpp' : ConcurrentPerpendiculars
      (AffineSubspace.mk' E₂ (Submodule.span ℝ {A₂ - E₂}))
      (AffineSubspace.mk' E₂ (Submodule.span ℝ {B₂ - E₂}))
      (AffineSubspace.mk' 0 (Submodule.span ℝ {A₂ - 0})) A₂ B₂ 0 := by
    rwa [hfar, hnear, hl₁_eq, hl₂_eq, hray_eq] at hcpp₂
  have hB₂_seg : B₂ ∈ segment ℝ 0 A₂ := by
    refine ⟨1 - dist O B_star / dist O A_star, dist O B_star / dist O A_star,
      sub_nonneg.mpr ((div_le_one (by linarith)).mpr hrBA.le),
      div_nonneg hrB_pos.le (by linarith), by ring, ?_⟩
    rw [smul_zero, zero_add, hxA, hxB, ← smul_unitDir_zero_pb (dist O A_star),
      ← smul_unitDir_zero_pb (dist O B_star), smul_smul, div_mul_cancel₀ _ (by linarith)]
  have hB₂O : B₂ ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun X : E2 ↦ X 0) h
    rw [hxB] at h0; simp only [PiLp.zero_apply, Matrix.cons_val_zero] at h0; linarith
  have hA₂B₂ : A₂ ≠ B₂ := fun h ↦ by
    have h0 := congr_arg (fun X : E2 ↦ X 0) h
    rw [hxA, hxB] at h0; simp only [Matrix.cons_val_zero] at h0; linarith
  have hE₂_off : E₂ ∉ AffineSubspace.mk' 0 (Submodule.span ℝ {A₂ - 0}) := fun hmem ↦ by
    rw [AffineSubspace.mem_mk', Submodule.mem_span_singleton, vsub_eq_sub, sub_zero,
      sub_zero] at hmem
    rcases hmem with ⟨t, ht⟩
    have h1 := congr_arg (fun X : E2 ↦ X 1) ht
    rw [hxA] at h1
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
      mul_zero] at h1
    exact hE1 h1.symm
  obtain ⟨hθ₂_pos, hθ₂_lt⟩ := angle_exterior_cpp_acute hB₂_seg hB₂O hA₂B₂ hE₂_off hcpp'
  obtain ⟨hθ_pos, hθ_lt, hbound⟩ := lemma_l9_bound_in_plane p hpA_c hpB_c hpE
    hrB_pos hrBA hxA hxB hE1 hθ₂_pos hθ₂_lt hcpp'
  set u₁₂ : E2 := p.coord (O + u₁)
  set u₂₂ : E2 := p.coord (O + u₂)
  have hOu₁_p : O + u₁ ∈ p.plane := by
    have h1 : u₁ ∈ p.plane.direction := hp_dir_eq ▸ Submodule.subset_span (Or.inl rfl)
    rw [add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction h1
      (by simpa [p.toFun_zero] using p.mem_plane_of_toFun 0)
  have hOu₂_p : O + u₂ ∈ p.plane := by
    have h2 : u₂ ∈ p.plane.direction := hp_dir_eq ▸ Submodule.subset_span (Or.inr rfl)
    rw [add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction h2
      (by simpa [p.toFun_zero] using p.mem_plane_of_toFun 0)
  have hpu₁ : p.toFun u₁₂ = O + u₁ := (p.mem_plane_iff.mp hOu₁_p).symm
  have hpu₂ : p.toFun u₂₂ = O + u₂ := (p.mem_plane_iff.mp hOu₂_p).symm
  have hu₁₂_norm : ‖u₁₂‖ = 1 := by
    rw [← dist_zero_left, ← p.dist_toFun, p.toFun_zero, hpu₁, dist_eq_norm, norm_sub_rev,
      add_sub_cancel_left, hu₁_norm]
  have hu₂₂_norm : ‖u₂₂‖ = 1 := by
    rw [← dist_zero_left, ← p.dist_toFun, p.toFun_zero, hpu₂, dist_eq_norm, norm_sub_rev,
      add_sub_cancel_left, hu₂_norm]
  have hu₁₂_in : ⟪u₁₂, u₂₂⟫_ℝ = ⟪u₁, u₂⟫_ℝ := by
    rw [← p.inner_toFun_sub, hpu₁, hpu₂, add_sub_cancel_left, add_sub_cancel_left]
  set v₁₂ : E2 := ‖A₂ - E₂‖⁻¹ • (A₂ - E₂)
  set v₂₂ : E2 := ‖B₂ - E₂‖⁻¹ • (B₂ - E₂)
  have hE₂A₂ : A₂ - E₂ ≠ 0 := fun h0 ↦ hEA (by
    have h1 := congr_arg p.toFun (sub_eq_zero.mp h0)
    rw [hpA_c, hpE] at h1
    exact h1.symm)
  have hE₂B₂ : B₂ - E₂ ≠ 0 := fun h0 ↦ hEB (by
    have h1 := congr_arg p.toFun (sub_eq_zero.mp h0)
    rw [hpB_c, hpE] at h1
    exact h1.symm)
  have hv₁₂_norm : ‖v₁₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hE₂A₂)]
  have hv₂₂_norm : ‖v₂₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hE₂B₂)]
  have hv₁₂_orth : ⟪u₁₂, v₁₂⟫_ℝ = 0 := by
    have hA_sub : p.toFun (A₂ - E₂) - O = A_star - Ept := by
      have h1 : p.toFun A₂ = A_star := hpA_c
      have h2 : p.toFun A₂ - p.toFun E₂ = A_star - Ept := congr_arg₂ (· - ·) h1 hpE
      simp only [PlaneIso2D.toFun_def, PiLp.sub_apply] at h2 ⊢
      rw [← h2]; module
    have horth1 : ⟪u₁, A_star - Ept⟫_ℝ = 0 := by
      have hEH : Ept - A_star ∈ (Submodule.span ℝ {u₁})ᗮ := by
        have := AffineSubspace.vsub_mem_direction hE_H₁ hH₁.mem_hyperplane
        rwa [hH₁_eq, AffineSubspace.direction_mk', vsub_eq_sub] at this
      rw [← neg_sub Ept A_star, inner_neg_right,
        hEH u₁ (Submodule.subset_span (Set.mem_singleton u₁)), neg_zero]
    rw [inner_smul_right, ← p.inner_toFun_sub, hpu₁, add_sub_cancel_left, hA_sub, horth1,
      mul_zero]
  have hv₂₂_orth : ⟪u₂₂, v₂₂⟫_ℝ = 0 := by
    have hB_sub : p.toFun (B₂ - E₂) - O = B_star - Ept := by
      have h1 : p.toFun B₂ = B_star := hpB_c
      have h2 : p.toFun B₂ - p.toFun E₂ = B_star - Ept := congr_arg₂ (· - ·) h1 hpE
      simp only [PlaneIso2D.toFun_def, PiLp.sub_apply] at h2 ⊢
      rw [← h2]; module
    have horth2 : ⟪u₂, B_star - Ept⟫_ℝ = 0 := by
      have hEH : Ept - B_star ∈ (Submodule.span ℝ {u₂})ᗮ := by
        have := AffineSubspace.vsub_mem_direction hE_H₂ hH₂.mem_hyperplane
        rwa [hH₂_eq, AffineSubspace.direction_mk', vsub_eq_sub] at this
      rw [← neg_sub Ept B_star, inner_neg_right,
        hEH u₂ (Submodule.subset_span (Set.mem_singleton u₂)), neg_zero]
    rw [inner_smul_right, ← p.inner_toFun_sub, hpu₂, add_sub_cancel_left, hB_sub, horth2,
      mul_zero]
  have hu₁₂_ne : u₁₂ ≠ 0 := fun h0 ↦ by simp [h0] at hu₁₂_norm
  have hu₂₂_ne : u₂₂ ≠ 0 := fun h0 ↦ by simp [h0] at hu₂₂_norm
  obtain ⟨c₁', hc₁'⟩ := (inner_eq_zero_iff_rot90 hu₁₂_ne).mp hv₁₂_orth
  obtain ⟨c₂', hc₂'⟩ := (inner_eq_zero_iff_rot90 hu₂₂_ne).mp hv₂₂_orth
  have hc₁'_sq : c₁' ^ 2 = 1 := by
    have h1 := hv₁₂_norm
    rw [hc₁', norm_smul, norm_rot90, hu₁₂_norm, mul_one, Real.norm_eq_abs] at h1
    rw [← sq_abs c₁', h1, one_pow]
  have hc₂'_sq : c₂' ^ 2 = 1 := by
    have h2 := hv₂₂_norm
    rw [hc₂', norm_smul, norm_rot90, hu₂₂_norm, mul_one, Real.norm_eq_abs] at h2
    rw [← sq_abs c₂', h2, one_pow]
  have hcos_sq : Real.cos (InnerProductGeometry.angle (A_star - Ept) (B_star - Ept)) ^ 2 =
      ⟪u₁, u₂⟫_ℝ ^ 2 := by
    have hθ_eq : InnerProductGeometry.angle (A_star - Ept) (B_star - Ept) =
        InnerProductGeometry.angle (A₂ - E₂) (B₂ - E₂) := by
      conv_lhs => rw [← hpA_c, ← hpB_c, ← hpE]
      exact p.angle_toFun A₂ B₂ E₂
    have hcs := InnerProductGeometry.cos_angle_mul_norm_mul_norm (A₂ - E₂) (B₂ - E₂)
    have hn1 : 0 < ‖A₂ - E₂‖ := norm_pos_iff.mpr hE₂A₂
    have hn2 : 0 < ‖B₂ - E₂‖ := norm_pos_iff.mpr hE₂B₂
    have h1 : Real.cos (InnerProductGeometry.angle (A₂ - E₂) (B₂ - E₂)) = ⟪v₁₂, v₂₂⟫_ℝ := by
      dsimp [v₁₂, v₂₂]
      rw [inner_smul_left, inner_smul_right, conj_trivial, ← hcs]
      field_simp [hn1.ne', hn2.ne']
    rw [hθ_eq, h1, hc₁', hc₂', inner_smul_left, inner_smul_right, conj_trivial, inner_rot90_rot90,
      hu₁₂_in, mul_pow, mul_pow, hc₁'_sq, hc₂'_sq, one_mul, one_mul]
  have hsin_ge : m ≤ Real.sin (InnerProductGeometry.angle (A_star - Ept) (B_star - Ept)) := by
    have hsin_nn : 0 ≤ Real.sin (InnerProductGeometry.angle (A_star - Ept) (B_star - Ept)) :=
      (Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])).le
    rw [← Real.sqrt_sq hsin_nn]
    have hsc : Real.sin (InnerProductGeometry.angle (A_star - Ept) (B_star - Ept)) ^ 2 =
        1 - ⟪u₁, u₂⟫_ℝ ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq (InnerProductGeometry.angle (A_star - Ept) (B_star - Ept)),
        hcos_sq]
    rw [hsc]
    exact hm_sin
  exact infDist_contradiction_of_angle_bound hC hA_C hB_C hAB hm_pos le_rfl (lt_of_not_ge hO_U)
    hθ_pos hθ_lt hsin_ge hbound

/-- **Proposition 30 (boundary containment)** (`kmn.tex`, lines 1253–1254):
for a convex polytope `C ⊂ ℝⁿ` with nonempty interior and no two distinct parallel facets, there
exists a bounded set `U ⊇ C` such that for any `O ∉ U`, every exterior local minimizer `[A*, B*]`
of `G` is contained in `frontier C`. -/
theorem cor_polytope_no_parallel_facets_exterior_far_subset_frontier {n : ℕ} {C : Set (E n)}
    (hC : Convex.IsCompactPolyhedron C) (hC_int : (interior C).Nonempty)
    (hnopar : ∀ F₁ F₂ : Set (E n), Convex.IsFacet C F₁ → Convex.IsFacet C F₂ →
      F₁ ≠ F₂ → (affineSpan ℝ F₁).direction ≠ (affineSpan ℝ F₂).direction) :
    ∃ U : Set (E n), Bornology.IsBounded U ∧ C ⊆ U ∧
      ∀ O A_star B_star : E n, O ∉ U →
        IsExteriorChordLocalMin C O A_star B_star →
        segment ℝ A_star B_star ⊆ frontier C := by
  obtain ⟨U, hU_bdd, hCU, hno⟩ :=
    prop_polytope_no_parallel_facets_exterior_far_no_localMin hC hC_int hnopar
  refine ⟨U, hU_bdd, hCU, fun O A_star B_star hO_U hmin X hX_seg ↦ ?_⟩
  obtain ⟨hA_fr, hB_fr, _, _⟩ := isExteriorChord_iff.mp (isExteriorChordLocalMin_iff.mp hmin).1
  have hXC : X ∈ C := hC.convex.segment_subset
    (hC.isClosed.frontier_eq ▸ hA_fr).1 (hC.isClosed.frontier_eq ▸ hB_fr).1 hX_seg
  exact hC.isClosed.frontier_eq ▸
    ⟨hXC, fun hX_int ↦ hno O A_star B_star hO_U hmin ⟨X, hX_seg, hX_int⟩⟩

end Prop30ExteriorMinNoParallel

end Papers.arxiv_2506_07252
