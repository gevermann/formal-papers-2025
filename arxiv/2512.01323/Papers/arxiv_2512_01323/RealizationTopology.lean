module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjay Mishra, "Foundations of Simplicial
   Complexes:From Geometric Independence to Realizations", arXiv:2512.01323 (v1),
   https://arxiv.org/abs/2512.01323v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Coherent
public import Mathlib.Topology.Connected.PathConnected
public import Papers.arxiv_2512_01323.SimplicialComplex
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.DiscreteSubset
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
import TauCeti.Analysis.Normed.Affine.AddTorsor.Bases

/-!
# Topological Properties of Geometric Realizations, Stars, Links, and Local Finiteness

This module formalizes the topological properties of geometric realizations of simplicial
complexes from `arXiv:2512.01323v1`, including
closedness and closed embeddings of subcomplexes and simplices, the universal continuity criterion,
coherence of the realization topology, continuous barycentric coordinate functions, Hausdorffness,
open stars, closed stars, links and their path-connectedness properties, compactness and finite
subcomplexes covering compact sets, and the characterizations of locally finite simplicial
complexes via finite closed stars and local compactness. All definitions and theorems are verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `subcomplexSet`, `subcomplexInclusion`, `isClosed_subcomplexSet`,
  `isClosedEmbedding_subcomplexInclusion`, `isClosed_range_simplexInclusion`,
  `isClosedEmbedding_simplexInclusion`: closedness and closed embeddings of subcomplexes and closed
  simplices in `Realization K`.
* `continuous_realization_iff`, `isCoherentWith_realization`: universal continuity criterion and
  coherence of `Realization K` with its closed-simplex subspaces.
* `barycentricCoordComplex`, `continuous_barycentricCoordComplex`,
  `barycentricCoordComplex_pos_iff_mem_carrier`: continuous barycentric coordinates on
  `Realization K`, together with the concrete triangle computation `triangleBaryExample`.
* `instT2SpaceRealization`, `exists_barycentricCoordComplex_ne_of_ne`: Hausdorff separation of
  `Realization K` and point separation by barycentric coordinates.
* `vertexStar`, `openStarRealization`, `closedStarSubcomplex`, `closedStarRealization`,
  `linkSubcomplex`, `linkRealization`: stars, closed stars, and links, with openness, closedness,
  closure identity, path-connectedness of open and closed stars, and a disconnected link witness on
  `natLineComplex`.
* `compactSpace_realization_of_finite`, `exists_finite_subcomplex_of_isCompact`,
  `compactSpace_realization_iff_finite`: compactness of finite realizations and finite-subcomplex
  containment of compact subsets.
* `IsLocallyFiniteComplex`, `isLocallyFiniteComplex_iff_closedStar_finite_subcomplex`,
  `isLocallyFiniteComplex_iff_locallyCompactSpace`: equivalence of local finiteness with finite
  closed-star subcomplexes and local compactness of `Realization K`, witnessed on `natLineComplex`
  and `fanComplex`.

## Source correspondence

Every public declaration in this module corresponds to compiled material in
`SimpliciesAndSimplicialComplex.tex` (`arXiv:2512.01323v1`), Section
`\label{ss:Topological Properties of Geometric Realization of Simplicial Complex}`:

* Subcomplex and simplex closedness (first lemma of Section 4.3): `subcomplexSet`,
  `subcomplexSet_def`, `mem_subcomplexSet_iff`, `subcomplexInclusion`,
  `subcomplexInclusion_toSpace_coe`, `range_subcomplexInclusion`, `isClosed_subcomplexSet`,
  `isClosedEmbedding_subcomplexInclusion`, `isClosed_range_simplexInclusion`,
  `isClosedEmbedding_simplexInclusion`.
* Universal continuity criterion and `\label{eg:Continuity Theorem on Simplicial Complex}`:
  `continuous_realization_iff`, `piecewiseAffine_continuous_example`.
* `\label{d:Coherent Topology}` and `\label{t:Coherent Topology on |K|}`:
  `isCoherentWith_realization`.
* `\label{d:Barycentric Coordinate}` and triangle barycentric coordinate example:
  `barycentricCoordComplex`, `barycentricCoordComplex_nonneg`, `barycentricCoordComplex_le_one`,
  `barycentricCoordComplex_eq_zero_of_notMem`, `sum_barycentricCoordComplex_eq_one`,
  `sum_barycentricCoordComplex_smul`, `barycentricCoordComplex_pos_iff_mem_carrier`,
  `continuous_barycentricCoordComplex`, `triangleBaryExample`.
* `\label{l:Hausdorffness of Simplicial Complex}`: `instT2SpaceRealization`,
  `exists_barycentricCoordComplex_ne_of_ne`.
* `\label{l:Star of vertex in Simplicial Complex}`, and the remark on openness and
  path-connectedness of stars, closed stars, and links: `vertexStar`, `mem_vertexStar_iff`,
  `openStarRealization`, `mem_openStarRealization_iff`,
  `openStarRealization_eq_pos_barycentricCoord`, `isOpen_openStarRealization`,
  `isPathConnected_openStarRealization`, `closedStarSubcomplex`, `mem_closedStarSubcomplex_faces`,
  `closedStarSubcomplex_le`, `closedStarSubcomplex_smallest`, `closedStarRealization`,
  `mem_closedStarRealization_iff`, `closedStarRealization_eq_subcomplexSet`,
  `closedStarRealization_eq_closure_openStar`, `isClosed_closedStarRealization`,
  `isPathConnected_closedStarRealization`, `linkSubcomplex`, `mem_linkSubcomplex_faces`,
  `linkSubcomplex_le_closedStar`, `linkRealization`, `mem_linkRealization_iff`,
  `exists_not_isPathConnected_linkRealization`.
* `\label{l:Compactness of Simplicial Complex}` and
  `\label{l:Existence of compact subspace in Simplicial Complex}`:
  `compactSpace_realization_of_finite`, `exists_finite_subcomplex_of_isCompact`,
  `compactSpace_realization_iff_finite`.
* `\label{d:Locally Finite Simplicial Complex}` and the finite closed-star / local-compactness
  characterizations (`IsLocallyFiniteComplex`, `isLocallyFiniteComplex_iff`,
  `isLocallyFiniteComplex_iff_closedStar_finite`,
  `isLocallyFiniteComplex_iff_closedStar_finite_subcomplex`,
  `isLocallyFiniteComplex_iff_locallyCompactSpace`,
  `isLocallyFiniteComplex_iff_exists_isOpen_isCompact_closure`,
  `isLocallyFiniteComplex_natLineComplex`, `locallyCompactSpace_realization_natLineComplex`,
  `not_compactSpace_realization_natLineComplex`, `not_isLocallyFiniteComplex_fanComplex`,
  `not_locallyCompactSpace_realization_fanComplex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_01323

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Subcomplex Closedness, Embeddings, Continuity, and Coherence -/

/-- The subset of `Realization K` consisting of points whose ambient coordinates lie in
`L.space`. -/
def subcomplexSet (K L : Geometry.SimplicialComplex ℝ E) : Set (Realization K) :=
  {x : Realization K | (x.toSpace : E) ∈ L.space}

/-- Definitional unfolding of `subcomplexSet`. -/
theorem subcomplexSet_def (K L : Geometry.SimplicialComplex ℝ E) :
    subcomplexSet K L = {x : Realization K | (x.toSpace : E) ∈ L.space} := by rfl

/-- Membership criterion for `subcomplexSet K L`. -/
@[simp]
theorem mem_subcomplexSet_iff {K L : Geometry.SimplicialComplex ℝ E} {x : Realization K} :
    x ∈ subcomplexSet K L ↔ (x.toSpace : E) ∈ L.space := by rfl

private theorem space_subset_of_le {K L : Geometry.SimplicialComplex ℝ E} (hLK : L ≤ K) :
    L.space ⊆ K.space := fun _ hx => by
  obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  exact Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s, hLK hs, hxs⟩

/-- Canonical inclusion `Realization L → Realization K` induced by a subcomplex inclusion
`L ≤ K`. -/
def subcomplexInclusion {K L : Geometry.SimplicialComplex ℝ E} (hLK : L ≤ K) :
    Realization L → Realization K :=
  fun x ↦ Realization.ofSpace ⟨(x.toSpace : E), space_subset_of_le hLK x.toSpace.2⟩

/-- Ambient coordinate projection of `subcomplexInclusion hLK x`. -/
@[simp]
theorem subcomplexInclusion_toSpace_coe {K L : Geometry.SimplicialComplex ℝ E} (hLK : L ≤ K)
    (x : Realization L) : ((subcomplexInclusion hLK x).toSpace : E) = (x.toSpace : E) := by rfl

/-- The range of `subcomplexInclusion hLK` is `subcomplexSet K L`. -/
@[simp]
theorem range_subcomplexInclusion {K L : Geometry.SimplicialComplex ℝ E} (hLK : L ≤ K) :
    Set.range (subcomplexInclusion hLK) = subcomplexSet K L := by
  ext x
  refine ⟨?_, fun hx => ⟨Realization.ofSpace ⟨(x.toSpace : E), hx⟩,
    Realization.ext (Subtype.ext rfl)⟩⟩
  rintro ⟨y, rfl⟩
  exact y.toSpace.2

/-- The subset `subcomplexSet K L` of `Realization K` is closed for every subcomplex `L ≤ K`. -/
theorem isClosed_subcomplexSet {K L : Geometry.SimplicialComplex ℝ E} (hLK : L ≤ K) :
    IsClosed (subcomplexSet K L) := by
  classical
  rw [isClosed_realization_iff]
  intro t
  let U : Finset (Finset E) := t.1.powerset.filter (fun u => u ∈ L.faces)
  have hpre : simplexInclusion K t ⁻¹' subcomplexSet K L =
      ⋃ u ∈ (U : Set (Finset E)),
        {y : ↥(convexHull ℝ (t.1 : Set E)) | (y : E) ∈ convexHull ℝ (u : Set E)} := by
    ext y
    simp only [mem_preimage, mem_subcomplexSet_iff, simplexInclusion_toSpace_coe,
      Geometry.SimplicialComplex.mem_space_iff, mem_iUnion, Finset.mem_coe, U, Finset.mem_filter,
      Finset.mem_powerset, mem_ofPred_eq]
    refine ⟨fun ⟨s, hsL, hys⟩ => ?_, fun ⟨u, ⟨_, huL⟩, hyu⟩ => ⟨u, huL, hyu⟩⟩
    have hyinter : (y : E) ∈ convexHull ℝ ((t.1 ∩ s : Finset E) : Set E) := by
      rw [Finset.coe_inter]
      exact K.inter_subset_convexHull t.2 (hLK hsL) ⟨y.2, hys⟩
    have hne : (t.1 ∩ s).Nonempty := by
      simpa [← Finset.coe_inter] using convexHull_nonempty_iff.mp ⟨(y : E), hyinter⟩
    exact ⟨t.1 ∩ s, ⟨Finset.inter_subset_left, L.down_closed hsL Finset.inter_subset_right hne⟩,
      hyinter⟩
  rw [hpre]
  exact U.finite_toSet.isClosed_biUnion fun u _ =>
    (u.finite_toSet.isClosed_convexHull ℝ).preimage continuous_subtype_val

/-- The inclusion `subcomplexInclusion hLK : Realization L → Realization K` is a closed embedding
for every subcomplex `L ≤ K`. -/
theorem isClosedEmbedding_subcomplexInclusion {K L : Geometry.SimplicialComplex ℝ E}
    (hLK : L ≤ K) : Topology.IsClosedEmbedding (subcomplexInclusion hLK) := by
  have hcont : Continuous (subcomplexInclusion hLK) := by
    rw [continuous_def]
    intro U hU
    rw [isOpen_realization_iff] at hU ⊢
    intro s
    have hcomp : subcomplexInclusion hLK ∘ simplexInclusion L s =
        simplexInclusion K ⟨s.1, hLK s.2⟩ := by
      funext x
      exact Realization.ext (Subtype.ext (by simp))
    have hpre : simplexInclusion L s ⁻¹' (subcomplexInclusion hLK ⁻¹' U) =
        simplexInclusion K ⟨s.1, hLK s.2⟩ ⁻¹' U := by
      rw [← preimage_comp, hcomp]
    rw [hpre]
    exact hU ⟨s.1, hLK s.2⟩
  have hinj : Function.Injective (subcomplexInclusion hLK) := fun x y h =>
    Realization.ext (Subtype.ext (congrArg (fun z : Realization K => (z.toSpace : E)) h))
  have hclosedMap : IsClosedMap (subcomplexInclusion hLK) := by
    intro F hF
    rw [isClosed_realization_iff] at hF ⊢
    intro t
    classical
    let U : Finset (Finset E) := t.1.powerset.filter (fun u => u ∈ L.faces)
    have hpre : simplexInclusion K t ⁻¹' (subcomplexInclusion hLK '' F) =
        ⋃ u ∈ (U : Set (Finset E)),
          {y : ↥(convexHull ℝ (t.1 : Set E)) |
            ∃ (hyu : (y : E) ∈ convexHull ℝ (u : Set E)) (huL : u ∈ L.faces),
              ⟨(y : E), hyu⟩ ∈ simplexInclusion L ⟨u, huL⟩ ⁻¹' F} := by
      ext y
      simp only [mem_preimage, mem_image, mem_iUnion, Finset.mem_coe, U, Finset.mem_filter,
        Finset.mem_powerset, mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨z, hzF, hzy⟩
        have hy_eq : (z.toSpace : E) = (y : E) := by
          simpa using congrArg (fun w : Realization K => (w.toSpace : E)) hzy
        obtain ⟨s, hsL, hys⟩ := Geometry.SimplicialComplex.mem_space_iff.mp (hy_eq ▸ z.toSpace.2)
        have hyinter : (y : E) ∈ convexHull ℝ ((t.1 ∩ s : Finset E) : Set E) := by
          rw [Finset.coe_inter]
          exact K.inter_subset_convexHull t.2 (hLK hsL) ⟨y.2, hys⟩
        have hne : (t.1 ∩ s).Nonempty := by
          simpa [← Finset.coe_inter] using convexHull_nonempty_iff.mp ⟨(y : E), hyinter⟩
        have huL : t.1 ∩ s ∈ L.faces := L.down_closed hsL Finset.inter_subset_right hne
        refine ⟨t.1 ∩ s, ⟨Finset.inter_subset_left, huL⟩, hyinter, huL, ?_⟩
        have hzeq : simplexInclusion L ⟨t.1 ∩ s, huL⟩ ⟨(y : E), hyinter⟩ = z :=
          Realization.ext (Subtype.ext (by simp [hy_eq]))
        simpa [hzeq] using hzF
      · rintro ⟨u, ⟨_, huL⟩, hyu, _, hzF⟩
        exact ⟨simplexInclusion L ⟨u, huL⟩ ⟨(y : E), hyu⟩, hzF,
          Realization.ext (Subtype.ext (by simp))⟩
    rw [hpre]
    refine U.finite_toSet.isClosed_biUnion fun u hu => ?_
    have huL : u ∈ L.faces := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
    let Fu : Set E := Subtype.val '' (simplexInclusion L ⟨u, huL⟩ ⁻¹' F)
    have hFu_closed : IsClosed Fu :=
      (u.finite_toSet.isClosed_convexHull ℝ).isClosedEmbedding_subtypeVal.isClosedMap _
        (hF ⟨u, huL⟩)
    have hset : {y : ↥(convexHull ℝ (t.1 : Set E)) |
        ∃ (hyu : (y : E) ∈ convexHull ℝ (u : Set E)) (huL' : u ∈ L.faces),
          ⟨(y : E), hyu⟩ ∈ simplexInclusion L ⟨u, huL'⟩ ⁻¹' F} =
        Subtype.val ⁻¹' Fu := by
      ext y
      simp only [mem_ofPred_eq, mem_preimage, Fu, mem_image]
      refine ⟨fun ⟨hyu, _, hmem⟩ => ⟨⟨(y : E), hyu⟩, hmem, rfl⟩, ?_⟩
      rintro ⟨⟨w, hwu⟩, hmem, rfl⟩
      exact ⟨hwu, huL, hmem⟩
    rw [hset]
    exact hFu_closed.preimage continuous_subtype_val
  exact Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hcont hinj hclosedMap

/-- Every closed simplex inclusion `simplexInclusion K s` is a closed embedding into
`Realization K`. -/
theorem isClosedEmbedding_simplexInclusion (K : Geometry.SimplicialComplex ℝ E) (s : K.faces) :
    Topology.IsClosedEmbedding (simplexInclusion K s) := by
  let S := simplexFaceComplex s.1 (K.indep s.2)
  have hSK : S ≤ K :=
    (simplexFaceComplex_le_iff (K.nonempty_of_mem_faces s.2) (K.indep s.2)).mpr s.2
  have hSfin : S.faces.Finite := simplexFaceComplex_faces_finite s.1 (K.indep s.2)
  let hSpace : ↥(convexHull ℝ (s.1 : Set E)) ≃ₜ ↥S.space :=
    Homeomorph.setCongr (simplexFaceComplex_space s.1 (K.indep s.2)).symm
  let hEquiv : ↥(convexHull ℝ (s.1 : Set E)) ≃ₜ Realization S :=
    hSpace.trans (realizationHomeomorphSpace hSfin).symm
  have hcomp : simplexInclusion K s = subcomplexInclusion hSK ∘ hEquiv := by
    funext x
    apply Realization.ext
    apply Subtype.ext
    change ((simplexInclusion K s x).toSpace : E) =
      ((subcomplexInclusion hSK ((realizationHomeomorphSpace hSfin).symm (hSpace x))).toSpace : E)
    rw [simplexInclusion_toSpace_coe, subcomplexInclusion_toSpace_coe,
      realizationHomeomorphSpace_symm_apply, Realization.toSpace_ofSpace]
    rfl
  rw [hcomp]
  exact (isClosedEmbedding_subcomplexInclusion hSK).comp hEquiv.isClosedEmbedding

/-- Every closed simplex `Set.range (simplexInclusion K s)` is a closed subset of
`Realization K`. -/
theorem isClosed_range_simplexInclusion (K : Geometry.SimplicialComplex ℝ E) (s : K.faces) :
    IsClosed (Set.range (simplexInclusion K s)) :=
  (isClosedEmbedding_simplexInclusion K s).isClosed_range

/-- Universal continuity criterion on `Realization K`: a map `f : Realization K → X` is continuous
if and only if its restriction `f ∘ simplexInclusion K s` to every closed simplex is continuous. -/
theorem continuous_realization_iff {X : Type*} [TopologicalSpace X]
    {K : Geometry.SimplicialComplex ℝ E} {f : Realization K → X} :
    Continuous f ↔ ∀ s : K.faces, Continuous (f ∘ simplexInclusion K s) := by
  refine ⟨fun hf s => hf.comp (continuous_simplexInclusion K s), fun h => ?_⟩
  rw [continuous_def]
  intro U hU
  rw [isOpen_realization_iff]
  intro s
  simpa [preimage_comp] using (h s).isOpen_preimage U hU

/-- The coherent topology on `Realization K` is coherent (`Topology.IsCoherentWith`) with the
collection of its closed-simplex subspaces. -/
theorem isCoherentWith_realization (K : Geometry.SimplicialComplex ℝ E) :
    Topology.IsCoherentWith (Set.range fun s : K.faces ↦ Set.range (simplexInclusion K s)) := by
  refine ⟨fun U hU => ?_⟩
  rw [isOpen_realization_iff]
  intro s
  have hpre := hU (Set.range (simplexInclusion K s)) ⟨s, rfl⟩
  let g : ↥(convexHull ℝ (s.1 : Set E)) → Set.range (simplexInclusion K s) :=
    Set.rangeFactorization (simplexInclusion K s)
  have hg : Continuous g := (continuous_simplexInclusion K s).subtype_mk _
  have hcomp : Subtype.val ∘ g = simplexInclusion K s := rfl
  have hEq : simplexInclusion K s ⁻¹' U = g ⁻¹' (Subtype.val ⁻¹' U) := by
    rw [← preimage_comp, hcomp]
  rw [hEq]
  exact hpre.preimage hg

/-! ### Continuous Barycentric Coordinates and Hausdorff Separation -/

private noncomputable def faceCarrier (K : Geometry.SimplicialComplex ℝ E) (x : Realization K) :
    Finset E :=
  (Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior x.toSpace.2).choose

private theorem faceCarrier_mem_faces (K : Geometry.SimplicialComplex ℝ E) (x : Realization K) :
    faceCarrier K x ∈ K.faces :=
  (Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior x.toSpace.2).choose_spec.1.1

private theorem mem_intrinsicInterior_faceCarrier (K : Geometry.SimplicialComplex ℝ E)
    (x : Realization K) :
    (x.toSpace : E) ∈ intrinsicInterior ℝ (convexHull ℝ (faceCarrier K x : Set E)) :=
  (Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior x.toSpace.2).choose_spec.1.2

private theorem faceCarrier_eq_of_mem_intrinsicInterior {K : Geometry.SimplicialComplex ℝ E}
    {x : Realization K} {s : Finset E} (hs : s ∈ K.faces)
    (hx : (x.toSpace : E) ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) :
    faceCarrier K x = s :=
  Geometry.SimplicialComplex.eq_of_mem_intrinsicInterior (faceCarrier_mem_faces K x) hs
    (mem_intrinsicInterior_faceCarrier K x) hx

private theorem faceCarrier_subset_of_mem_convexHull {K : Geometry.SimplicialComplex ℝ E}
    {x : Realization K} {s : Finset E} (hs : s ∈ K.faces)
    (hx : (x.toSpace : E) ∈ convexHull ℝ (s : Set E)) :
    faceCarrier K x ⊆ s := by
  obtain ⟨t, ht, hts, hxt⟩ :=
    Geometry.SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior hs hx
  exact (faceCarrier_eq_of_mem_intrinsicInterior ht hxt).symm ▸ hts

private theorem mem_intrinsicInterior_finset_iff {s : Finset E}
    (hind : AffineIndependent ℝ ((↑) : s → E)) {x : E} :
    x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ↔
      ∃ w : s → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
        Finset.univ.affineCombination ℝ ((↑) : s → E) w = x := by
  rw [← Finset.setOfPred_mem, ← Subtype.range_coe_subtype,
    hind.mem_intrinsicInterior_convexHull_iff]

private noncomputable def carrierWeights (K : Geometry.SimplicialComplex ℝ E) (x : Realization K) :
    faceCarrier K x → ℝ :=
  ((mem_intrinsicInterior_finset_iff (K.indep (faceCarrier_mem_faces K x))).mp
    (mem_intrinsicInterior_faceCarrier K x)).choose

private theorem carrierWeights_pos (K : Geometry.SimplicialComplex ℝ E) (x : Realization K)
    (i : faceCarrier K x) : 0 < carrierWeights K x i :=
  ((mem_intrinsicInterior_finset_iff (K.indep (faceCarrier_mem_faces K x))).mp
    (mem_intrinsicInterior_faceCarrier K x)).choose_spec.1 i

private theorem sum_carrierWeights (K : Geometry.SimplicialComplex ℝ E) (x : Realization K) :
    ∑ i : faceCarrier K x, carrierWeights K x i = 1 :=
  ((mem_intrinsicInterior_finset_iff (K.indep (faceCarrier_mem_faces K x))).mp
    (mem_intrinsicInterior_faceCarrier K x)).choose_spec.2.1

private theorem affineCombination_carrierWeights (K : Geometry.SimplicialComplex ℝ E)
    (x : Realization K) :
    Finset.univ.affineCombination ℝ ((↑) : faceCarrier K x → E) (carrierWeights K x) =
      (x.toSpace : E) :=
  ((mem_intrinsicInterior_finset_iff (K.indep (faceCarrier_mem_faces K x))).mp
    (mem_intrinsicInterior_faceCarrier K x)).choose_spec.2.2

/-- The barycentric coordinate function `λ_a : Realization K → ℝ` associated to `a : E`: it returns
the unique positive weight of `a` in the open-simplex carrier of `x` when `a` belongs to that
carrier face, and `0` otherwise. -/
noncomputable def barycentricCoordComplex (K : Geometry.SimplicialComplex ℝ E) (a : E)
    (x : Realization K) : ℝ := by
  classical
  exact if ha : a ∈ faceCarrier K x then carrierWeights K x ⟨a, ha⟩ else 0

/-- Every barycentric coordinate is nonnegative. -/
theorem barycentricCoordComplex_nonneg (K : Geometry.SimplicialComplex ℝ E) (a : E)
    (x : Realization K) : 0 ≤ barycentricCoordComplex K a x := by
  classical
  dsimp [barycentricCoordComplex]
  split_ifs with ha
  · exact (carrierWeights_pos K x ⟨a, ha⟩).le
  · exact le_refl 0

/-- Every barycentric coordinate is at most `1`. -/
theorem barycentricCoordComplex_le_one (K : Geometry.SimplicialComplex ℝ E) (a : E)
    (x : Realization K) : barycentricCoordComplex K a x ≤ 1 := by
  classical
  dsimp [barycentricCoordComplex]
  split_ifs with ha
  · rw [← sum_carrierWeights K x]
    exact Finset.single_le_sum (fun i _ => (carrierWeights_pos K x i).le)
      (Finset.mem_univ (⟨a, ha⟩ : faceCarrier K x))
  · exact zero_le_one

/-- `barycentricCoordComplex K a x` is strictly positive if and only if `a` belongs to the unique
face of `K` whose intrinsic interior contains `x`. -/
theorem barycentricCoordComplex_pos_iff_mem_carrier (K : Geometry.SimplicialComplex ℝ E) (a : E)
    (x : Realization K) :
    0 < barycentricCoordComplex K a x ↔
      ∃ s ∈ K.faces, a ∈ s ∧ (x.toSpace : E) ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
  classical
  dsimp [barycentricCoordComplex]
  split_ifs with ha
  · exact ⟨fun _ => ⟨faceCarrier K x, faceCarrier_mem_faces K x, ha,
      mem_intrinsicInterior_faceCarrier K x⟩, fun _ => carrierWeights_pos K x ⟨a, ha⟩⟩
  · refine ⟨fun h => (lt_irrefl (0 : ℝ) h).elim, fun ⟨s, hs, has, hxs⟩ => ?_⟩
    exact (ha (faceCarrier_eq_of_mem_intrinsicInterior hs hxs ▸ has)).elim

/-- If `x` lies in a closed simplex `s` of `K` and `a ∉ s`, then
`barycentricCoordComplex K a x = 0`. -/
theorem barycentricCoordComplex_eq_zero_of_notMem {K : Geometry.SimplicialComplex ℝ E}
    {s : Finset E} (hs : s ∈ K.faces) {x : Realization K}
    (hx : (x.toSpace : E) ∈ convexHull ℝ (s : Set E)) {a : E} (ha : a ∉ s) :
    barycentricCoordComplex K a x = 0 := by
  classical
  dsimp [barycentricCoordComplex]
  exact dite_eq_right_iff.mpr fun hac => (ha (faceCarrier_subset_of_mem_convexHull hs hx hac)).elim

/-- For any face `s ∈ K.faces` containing `x`, the barycentric coordinates of `x` over `s` sum
to `1`. -/
theorem sum_barycentricCoordComplex_eq_one {K : Geometry.SimplicialComplex ℝ E} {s : Finset E}
    (hs : s ∈ K.faces) {x : Realization K} (hx : (x.toSpace : E) ∈ convexHull ℝ (s : Set E)) :
    ∑ v ∈ s, barycentricCoordComplex K v x = 1 := by
  classical
  have hsub : faceCarrier K x ⊆ s := faceCarrier_subset_of_mem_convexHull hs hx
  rw [← Finset.sum_subset hsub (fun v _ hvc => by simp [barycentricCoordComplex, hvc])]
  rw [← Finset.sum_coe_sort (faceCarrier K x)]
  simpa [barycentricCoordComplex] using sum_carrierWeights K x

/-- For any face `s ∈ K.faces` containing `x`, `x` is the convex combination of the vertices of `s`
with weights `barycentricCoordComplex K v x`. -/
theorem sum_barycentricCoordComplex_smul {K : Geometry.SimplicialComplex ℝ E} {s : Finset E}
    (hs : s ∈ K.faces) {x : Realization K} (hx : (x.toSpace : E) ∈ convexHull ℝ (s : Set E)) :
    ∑ v ∈ s, barycentricCoordComplex K v x • v = (x.toSpace : E) := by
  classical
  have hsub : faceCarrier K x ⊆ s := faceCarrier_subset_of_mem_convexHull hs hx
  rw [← Finset.sum_subset hsub (fun v _ hvc => by simp [barycentricCoordComplex, hvc])]
  rw [← Finset.sum_coe_sort (faceCarrier K x) (fun v => barycentricCoordComplex K v x • v)]
  have hcomb := affineCombination_carrierWeights K x
  rw [Finset.affineCombination_eq_linear_combination _ _ _ (sum_carrierWeights K x)] at hcomb
  simpa [barycentricCoordComplex] using hcomb

private theorem continuousAffineMap_eq_barycentricCoord {K : Geometry.SimplicialComplex ℝ E}
    {s : Finset E} (hs : s ∈ K.faces) {f : s → E →ᴬ[ℝ] ℝ}
    (hf : ∀ w : s → ℝ, ∑ j, w j = 1 → ∀ i,
      f i (Finset.univ.affineCombination ℝ ((↑) : s → E) w) = w i)
    {x : Realization K} (hx : (x.toSpace : E) ∈ convexHull ℝ (s : Set E)) (i : s) :
    f i (x.toSpace : E) = barycentricCoordComplex K i.1 x := by
  have hw1 : ∑ v : s, barycentricCoordComplex K v.1 x = 1 := by
    rw [Finset.sum_coe_sort s (fun v => barycentricCoordComplex K v x)]
    exact sum_barycentricCoordComplex_eq_one hs hx
  have hwcomb : Finset.univ.affineCombination ℝ ((↑) : s → E)
      (fun v : s => barycentricCoordComplex K v.1 x) = (x.toSpace : E) := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1,
      Finset.sum_coe_sort s (fun v => barycentricCoordComplex K v x • v)]
    exact sum_barycentricCoordComplex_smul hs hx
  have h := hf (fun v : s => barycentricCoordComplex K v.1 x) hw1 i
  rwa [hwcomb] at h

/-- Every barycentric coordinate function `barycentricCoordComplex K a` is continuous on
`Realization K`. -/
theorem continuous_barycentricCoordComplex (K : Geometry.SimplicialComplex ℝ E) (a : E) :
    Continuous (barycentricCoordComplex K a) := by
  classical
  rw [continuous_realization_iff]
  intro s
  by_cases has : a ∈ s.1
  · obtain ⟨f, hf, -, -⟩ := (K.indep s.2).exists_continuousAffineMap_apply_affineCombination
    have hfun : barycentricCoordComplex K a ∘ simplexInclusion K s =
        fun y : ↥(convexHull ℝ (s.1 : Set E)) ↦ f ⟨a, has⟩ (y : E) := by
      funext y
      have hy : ((simplexInclusion K s y).toSpace : E) ∈ convexHull ℝ (s.1 : Set E) := by simp
      simpa using (continuousAffineMap_eq_barycentricCoord s.2 hf hy ⟨a, has⟩).symm
    rw [hfun]
    exact (f ⟨a, has⟩).continuous.comp continuous_subtype_val
  · have hfun : barycentricCoordComplex K a ∘ simplexInclusion K s = fun _ ↦ (0 : ℝ) := by
      funext y
      exact barycentricCoordComplex_eq_zero_of_notMem s.2 (by simp) has
    rw [hfun]
    exact continuous_const

/-- Distinct points of `Realization K` are separated by at least one barycentric coordinate
function. -/
theorem exists_barycentricCoordComplex_ne_of_ne {K : Geometry.SimplicialComplex ℝ E}
    {x y : Realization K} (hxy : x ≠ y) :
    ∃ a ∈ K.vertices, barycentricCoordComplex K a x ≠ barycentricCoordComplex K a y := by
  classical
  by_contra h
  push Not at h
  have hsub : ∀ v ∈ faceCarrier K x,
      barycentricCoordComplex K v x = barycentricCoordComplex K v y :=
    fun v hv => h v (K.down_closed (faceCarrier_mem_faces K x)
      (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v))
  have hcar_sub : faceCarrier K x ⊆ faceCarrier K y := fun v hv => by
    have hpos : 0 < barycentricCoordComplex K v y := by
      rw [← hsub v hv]
      exact (barycentricCoordComplex_pos_iff_mem_carrier K v x).mpr
        ⟨faceCarrier K x, faceCarrier_mem_faces K x, hv, mem_intrinsicInterior_faceCarrier K x⟩
    obtain ⟨t, ht, hvt, hyt⟩ := (barycentricCoordComplex_pos_iff_mem_carrier K v y).mp hpos
    exact faceCarrier_eq_of_mem_intrinsicInterior ht hyt ▸ hvt
  have hsum_y : ∑ v ∈ faceCarrier K y, barycentricCoordComplex K v y = 1 :=
    sum_barycentricCoordComplex_eq_one (faceCarrier_mem_faces K y)
      (intrinsicInterior_subset (mem_intrinsicInterior_faceCarrier K y))
  have hsum_x : ∑ v ∈ faceCarrier K x, barycentricCoordComplex K v y = 1 := by
    rw [← sum_barycentricCoordComplex_eq_one (faceCarrier_mem_faces K x)
      (intrinsicInterior_subset (mem_intrinsicInterior_faceCarrier K x))]
    exact (Finset.sum_congr rfl fun v hv => hsub v hv).symm
  have hcar_eq : faceCarrier K x = faceCarrier K y := by
    refine Finset.Subset.antisymm hcar_sub fun v hvy => by_contra fun hvx => ?_
    have hpos : 0 < barycentricCoordComplex K v y :=
      (barycentricCoordComplex_pos_iff_mem_carrier K v y).mpr
        ⟨faceCarrier K y, faceCarrier_mem_faces K y, hvy, mem_intrinsicInterior_faceCarrier K y⟩
    have hle : ∑ u ∈ insert v (faceCarrier K x), barycentricCoordComplex K u y ≤
        ∑ u ∈ faceCarrier K y, barycentricCoordComplex K u y :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset hvy hcar_sub)
        fun u _ _ => barycentricCoordComplex_nonneg K u y
    rw [Finset.sum_insert hvx, hsum_x, hsum_y] at hle
    linarith
  have hcoord : (x.toSpace : E) = (y.toSpace : E) := by
    rw [← sum_barycentricCoordComplex_smul (faceCarrier_mem_faces K x)
      (intrinsicInterior_subset (mem_intrinsicInterior_faceCarrier K x)),
      ← sum_barycentricCoordComplex_smul (faceCarrier_mem_faces K y)
      (intrinsicInterior_subset (mem_intrinsicInterior_faceCarrier K y)), ← hcar_eq]
    exact Finset.sum_congr rfl fun v hv => by rw [hsub v hv]
  exact hxy (Realization.ext (Subtype.ext hcoord))

/-- The geometric realization `Realization K` of any geometric simplicial complex is a Hausdorff
space (`T2Space`). -/
instance instT2SpaceRealization (K : Geometry.SimplicialComplex ℝ E) : T2Space (Realization K) :=
  T2Space.of_injective_continuous
    (fun _ _ h => Realization.ext h) (continuous_realization_toSpace K)

/-! ### Concrete Triangle Continuity and Barycentric Coordinate Examples -/

private def baryA0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
private def baryA1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 2]
private def baryA2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 5]
private def baryX : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 3]

private theorem baryA_ne : baryA0 ≠ baryA1 ∧ baryA0 ≠ baryA2 ∧ baryA1 ≠ baryA2 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h0 := congrArg (fun v => v.ofLp 0) h; norm_num [baryA0, baryA1] at h0
  · have h0 := congrArg (fun v => v.ofLp 0) h; norm_num [baryA0, baryA2] at h0
  · have h0 := congrArg (fun v => v.ofLp 0) h; norm_num [baryA1, baryA2] at h0

private def baryTri : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.cons baryA0 (Finset.cons baryA1 {baryA2} (by simp [baryA_ne.2.2]))
    (by simp [baryA_ne.1, baryA_ne.2.1])

private theorem baryTri_indep : AffineIndependent ℝ ((↑) : baryTri → EuclideanSpace ℝ (Fin 2)) := by
  classical
  rw [affineIndependent_iff]
  intro fs w hsum hcomb e he
  let u : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x => if hx : x ∈ baryTri then if (⟨x, hx⟩ : baryTri) ∈ fs then w ⟨x, hx⟩ else 0 else 0
  have hinter : baryTri.attach ∩ fs = fs :=
    Finset.inter_eq_right.mpr fun i _ => Finset.mem_attach baryTri i
  have hu_sum : ∑ x ∈ baryTri, u x = 0 := by
    rw [← Finset.sum_attach]; simpa [u, Finset.sum_ite_mem, hinter] using hsum
  have hu_comb : ∑ x ∈ baryTri, u x • x = 0 := by
    rw [← Finset.sum_attach]; simpa [u, ite_smul, Finset.sum_ite_mem, hinter] using hcomb
  simp only [baryTri, Finset.sum_cons, Finset.sum_singleton] at hu_sum hu_comb
  have hc0 := congrArg (fun v => v.ofLp 0) hu_comb
  have hc1 := congrArg (fun v => v.ofLp 1) hu_comb
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hc0 hc1
  change u baryA0 * 1 + (u baryA1 * 4 + u baryA2 * 2) = 0 at hc0
  change u baryA0 * 1 + (u baryA1 * 2 + u baryA2 * 5) = 0 at hc1
  have hu0 : u e.1 = 0 := by
    rcases (by simpa [baryTri] using e.2 : e.1 = baryA0 ∨ e.1 = baryA1 ∨ e.1 = baryA2) with
      h | h | h <;> rw [h] <;> linarith
  simpa [u, e.2, he] using hu0

private theorem baryX_mem_convexHull : baryX ∈ convexHull ℝ (baryTri : Set _) := by
  have hcomb : (1 / 11 : ℝ) • baryA0 + ((6 / 11 : ℝ) • baryA1 + (4 / 11 : ℝ) • baryA2) =
      baryX := by
    ext i
    fin_cases i <;> norm_num [baryA0, baryA1, baryA2, baryX]
  refine Finset.mem_convexHull'.mpr ⟨fun v => if v = baryA0 then 1 / 11 else
    if v = baryA1 then 6 / 11 else 4 / 11, fun v _ => by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
  · simp only [baryTri, Finset.sum_cons, Finset.sum_singleton, ↓reduceIte, baryA_ne.1.symm,
      baryA_ne.2.1.symm, baryA_ne.2.2.symm]
    norm_num
  · simp only [baryTri, Finset.sum_cons, Finset.sum_singleton, ↓reduceIte, baryA_ne.1.symm,
      baryA_ne.2.1.symm, baryA_ne.2.2.symm]
    exact hcomb

/-- Concrete continuity example on a filled triangle complex in `ℝ²`: there exists a continuous
piecewise-affine function on the realization of the triangle complex spanned by
`a₀ = (1, 1)`, `a₁ = (4, 2)`, `a₂ = (2, 5)` taking the values `0, 1, 2` at the three vertices. -/
theorem piecewiseAffine_continuous_example :
    ∃ (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))) (f : Realization K → ℝ)
      (h0 : WithLp.toLp 2 ![1, 1] ∈ K.space) (h1 : WithLp.toLp 2 ![4, 2] ∈ K.space)
      (h2 : WithLp.toLp 2 ![2, 5] ∈ K.space),
      Continuous f ∧
        f (Realization.ofSpace ⟨WithLp.toLp 2 ![1, 1], h0⟩) = 0 ∧
        f (Realization.ofSpace ⟨WithLp.toLp 2 ![4, 2], h1⟩) = 1 ∧
        f (Realization.ofSpace ⟨WithLp.toLp 2 ![2, 5], h2⟩) = 2 := by
  let K := simplexFaceComplex baryTri baryTri_indep
  let f : Realization K → ℝ := fun x =>
    0 * barycentricCoordComplex K baryA0 x + 1 * barycentricCoordComplex K baryA1 x +
      2 * barycentricCoordComplex K baryA2 x
  have h0 : baryA0 ∈ K.space := by
    rw [simplexFaceComplex_space]; exact subset_convexHull ℝ _ (by simp [baryTri])
  have h1 : baryA1 ∈ K.space := by
    rw [simplexFaceComplex_space]; exact subset_convexHull ℝ _ (by simp [baryTri])
  have h2 : baryA2 ∈ K.space := by
    rw [simplexFaceComplex_space]; exact subset_convexHull ℝ _ (by simp [baryTri])
  have hf : Continuous f :=
    continuous_realization_iff.mpr fun s =>
      ((continuous_const.mul ((continuous_barycentricCoordComplex K baryA0).comp
        (continuous_simplexInclusion K s))).add
        (continuous_const.mul ((continuous_barycentricCoordComplex K baryA1).comp
          (continuous_simplexInclusion K s)))).add
        (continuous_const.mul ((continuous_barycentricCoordComplex K baryA2).comp
          (continuous_simplexInclusion K s)))
  have hval : ∀ (a : EuclideanSpace ℝ (Fin 2)) (ha : a ∈ baryTri),
      let xa : Realization K := Realization.ofSpace
        ⟨a, by rw [simplexFaceComplex_space]; exact subset_convexHull ℝ _ (by simpa using ha)⟩
      ∀ b, barycentricCoordComplex K b xa = if b = a then 1 else 0 := by
    intro a ha xa b
    have hsing : ({a} : Finset _) ∈ K.faces :=
      (mem_simplexFaceComplex_faces baryTri_indep).mpr
        ⟨Finset.singleton_nonempty a, Finset.singleton_subset_iff.mpr ha⟩
    have hmem : (xa.toSpace : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ (({a} : Finset _) : Set _) :=
      by simp [xa]
    by_cases hba : b = a
    · subst hba
      simpa using sum_barycentricCoordComplex_eq_one hsing hmem
    · simp [hba, barycentricCoordComplex_eq_zero_of_notMem hsing hmem (by simpa using hba)]
  refine ⟨K, f, h0, h1, h2, hf, ?_, ?_, ?_⟩
  · change f (Realization.ofSpace ⟨baryA0, h0⟩) = 0
    simp [f, hval baryA0 (by simp [baryTri]), baryA_ne.1.symm, baryA_ne.2.1.symm]
  · change f (Realization.ofSpace ⟨baryA1, h1⟩) = 1
    simp [f, hval baryA1 (by simp [baryTri]), baryA_ne.2.2.symm]
  · change f (Realization.ofSpace ⟨baryA2, h2⟩) = 2
    simp [f, hval baryA2 (by simp [baryTri]), baryA_ne.2.2]

/-- Concrete barycentric coordinate computation on the triangle complex with vertices
`a₀ = (1, 1)`, `a₁ = (4, 2)`, `a₂ = (2, 5)` in `ℝ²`: the point `x = (3, 3)` has barycentric
coordinates `(1 / 11, 6 / 11, 4 / 11)`. -/
theorem triangleBaryExample :
    ∃ (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
      (hx : WithLp.toLp 2 ![3, 3] ∈ K.space),
      ({WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![4, 2], WithLp.toLp 2 ![2, 5]} : Finset _) ∈ K.faces ∧
      let x : Realization K := Realization.ofSpace ⟨WithLp.toLp 2 ![3, 3], hx⟩
      barycentricCoordComplex K (WithLp.toLp 2 ![1, 1]) x = 1 / 11 ∧
        barycentricCoordComplex K (WithLp.toLp 2 ![4, 2]) x = 6 / 11 ∧
        barycentricCoordComplex K (WithLp.toLp 2 ![2, 5]) x = 4 / 11 := by
  let K := simplexFaceComplex baryTri baryTri_indep
  have hx : baryX ∈ K.space := by rw [simplexFaceComplex_space]; exact baryX_mem_convexHull
  let x : Realization K := Realization.ofSpace ⟨baryX, hx⟩
  have hface : baryTri ∈ K.faces :=
    (mem_simplexFaceComplex_faces baryTri_indep).mpr ⟨⟨baryA0, by simp [baryTri]⟩, Subset.rfl⟩
  have htri_eq : ({baryA0, baryA1, baryA2} : Finset _) = baryTri := by
    ext v; simp [baryTri]
  have hsum := sum_barycentricCoordComplex_eq_one hface (x := x) baryX_mem_convexHull
  have hcomb := sum_barycentricCoordComplex_smul hface (x := x) baryX_mem_convexHull
  simp only [baryTri, Finset.sum_cons, Finset.sum_singleton] at hsum hcomb
  have hc0 := congrArg (fun v => v.ofLp 0) hcomb
  have hc1 := congrArg (fun v => v.ofLp 1) hcomb
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hc0 hc1
  change barycentricCoordComplex K baryA0 x * 1 +
      (barycentricCoordComplex K baryA1 x * 4 + barycentricCoordComplex K baryA2 x * 2) = 3 at hc0
  change barycentricCoordComplex K baryA0 x * 1 +
      (barycentricCoordComplex K baryA1 x * 2 + barycentricCoordComplex K baryA2 x * 5) = 3 at hc1
  refine ⟨K, hx, htri_eq ▸ hface, ?_, ?_, ?_⟩
  · change barycentricCoordComplex K baryA0 x = 1 / 11; linarith
  · change barycentricCoordComplex K baryA1 x = 6 / 11; linarith
  · change barycentricCoordComplex K baryA2 x = 4 / 11; linarith

/-! ### Stars, Closed Stars, and Links -/

/-- The combinatorial star `St(a, K)` of a point `a` in a simplicial complex `K`: all faces of `K`
containing `a`. -/
def vertexStar (K : Geometry.SimplicialComplex ℝ E) (a : E) : Set (Finset E) :=
  {s ∈ K.faces | a ∈ s}

/-- Membership criterion for `vertexStar K a`. -/
@[simp]
theorem mem_vertexStar_iff {K : Geometry.SimplicialComplex ℝ E} {a : E} {s : Finset E} :
    s ∈ vertexStar K a ↔ s ∈ K.faces ∧ a ∈ s := by rfl

/-- The geometric realization `|St(a, K)|` of the open star of `a` in `Realization K`, defined as
the union of the open simplices of all faces containing `a`. -/
def openStarRealization (K : Geometry.SimplicialComplex ℝ E) (a : E) : Set (Realization K) :=
  {x : Realization K |
    ∃ s ∈ K.faces, a ∈ s ∧ (x.toSpace : E) ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))}

/-- Membership criterion for `openStarRealization K a`. -/
@[simp]
theorem mem_openStarRealization_iff {K : Geometry.SimplicialComplex ℝ E} {a : E}
    {x : Realization K} :
    x ∈ openStarRealization K a ↔
      ∃ s ∈ K.faces, a ∈ s ∧ (x.toSpace : E) ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
  rfl

/-- The open star `openStarRealization K a` is precisely the set where the barycentric coordinate
`barycentricCoordComplex K a` is strictly positive. -/
theorem openStarRealization_eq_pos_barycentricCoord (K : Geometry.SimplicialComplex ℝ E) (a : E) :
    openStarRealization K a = {x : Realization K | 0 < barycentricCoordComplex K a x} := by
  ext x
  exact (barycentricCoordComplex_pos_iff_mem_carrier K a x).symm

/-- The open star `openStarRealization K a` is an open subset of `Realization K`. -/
theorem isOpen_openStarRealization (K : Geometry.SimplicialComplex ℝ E) (a : E) :
    IsOpen (openStarRealization K a) := by
  rw [openStarRealization_eq_pos_barycentricCoord]
  exact isOpen_Ioi.preimage (continuous_barycentricCoordComplex K a)

private theorem lineMap_mem_openStar_of_mem_convexHull {K : Geometry.SimplicialComplex ℝ E}
    {a : E} {s : Finset E} (hs : s ∈ K.faces) (has : a ∈ s) {x : Realization K}
    (hx : (x.toSpace : E) ∈ convexHull ℝ (s : Set E)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    simplexInclusion K ⟨s, hs⟩ ⟨(1 - t) • a + t • (x.toSpace : E),
      convex_convexHull ℝ (s : Set E) (subset_convexHull ℝ _ has) hx
        (sub_nonneg.mpr ht1.le) ht0 (by ring)⟩ ∈ openStarRealization K a := by
  classical
  have hy_mem : (1 - t) • a + t • (x.toSpace : E) ∈ convexHull ℝ (s : Set E) :=
    convex_convexHull ℝ (s : Set E) (subset_convexHull ℝ _ has) hx
      (sub_nonneg.mpr ht1.le) ht0 (by ring)
  let y : Realization K := simplexInclusion K ⟨s, hs⟩ ⟨(1 - t) • a + t • (x.toSpace : E), hy_mem⟩
  obtain ⟨f, hf, hfa, _⟩ := (K.indep hs).exists_continuousAffineMap_apply_affineCombination
  have hy_conv : (y.toSpace : E) ∈ convexHull ℝ (s : Set E) := by simpa [y] using hy_mem
  have hf_y : f ⟨a, has⟩ (y.toSpace : E) = barycentricCoordComplex K a y :=
    continuousAffineMap_eq_barycentricCoord hs hf hy_conv ⟨a, has⟩
  have hf_x : f ⟨a, has⟩ (x.toSpace : E) = barycentricCoordComplex K a x :=
    continuousAffineMap_eq_barycentricCoord hs hf hx ⟨a, has⟩
  have hline : (y.toSpace : E) = AffineMap.lineMap a (x.toSpace : E) t := by
    simp [y, AffineMap.lineMap_apply_module]
  have hval : barycentricCoordComplex K a y =
      (1 - t) + t * barycentricCoordComplex K a x := by
    rw [← hf_y, hline, ContinuousAffineMap.apply_lineMap, hfa ⟨a, has⟩, hf_x,
      AffineMap.lineMap_apply_ring']
    ring
  rw [openStarRealization_eq_pos_barycentricCoord, mem_ofPred_eq]
  change 0 < barycentricCoordComplex K a y
  rw [hval]
  have hx0 : 0 ≤ barycentricCoordComplex K a x := barycentricCoordComplex_nonneg K a x
  nlinarith

/-- For every vertex `a ∈ K.vertices`, the open star `openStarRealization K a` is path-connected. -/
theorem isPathConnected_openStarRealization {K : Geometry.SimplicialComplex ℝ E} {a : E}
    (ha : a ∈ K.vertices) : IsPathConnected (openStarRealization K a) := by
  let xa : Realization K := Realization.ofSpace ⟨a, K.vertices_subset_space ha⟩
  have hxa : xa ∈ openStarRealization K a :=
    ⟨{a}, ha, Finset.mem_singleton_self a, by simp [xa]⟩
  refine ⟨xa, hxa, fun x hx => ?_⟩
  obtain ⟨s, hs, has, hxs⟩ := hx
  have hx_conv : (x.toSpace : E) ∈ convexHull ℝ (s : Set E) := intrinsicInterior_subset hxs
  let γmap : unitInterval → ↥(convexHull ℝ (s : Set E)) := fun t =>
    ⟨(1 - (t : ℝ)) • a + (t : ℝ) • (x.toSpace : E),
      convex_convexHull ℝ (s : Set E) (subset_convexHull ℝ _ has) hx_conv
        (sub_nonneg.mpr t.2.2) t.2.1 (by ring)⟩
  have hγmap_cont : Continuous γmap :=
    (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)).subtype_mk _
  let γ : Path xa x :=
    { toFun := simplexInclusion K ⟨s, hs⟩ ∘ γmap
      continuous_toFun := (continuous_simplexInclusion K ⟨s, hs⟩).comp hγmap_cont
      source' := Realization.ext (Subtype.ext (by simp [γmap, xa]))
      target' := Realization.ext (Subtype.ext (by simp [γmap])) }
  refine ⟨γ, fun t => ?_⟩
  rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
  · have hγ1 : γ t = x := Realization.ext (Subtype.ext (by simp [γ, γmap, ht1]))
    rw [hγ1]
    exact ⟨s, hs, has, hxs⟩
  · exact lineMap_mem_openStar_of_mem_convexHull hs has hx_conv t.2.1 ht1

/-- The closed star subcomplex `Cl(St(a, K))` of a point `a` in `K`, consisting of all faces of
simplices in `K` that contain `a`. -/
def closedStarSubcomplex (K : Geometry.SimplicialComplex ℝ E) (a : E) :
    Geometry.SimplicialComplex ℝ E where
  faces := {t ∈ K.faces | ∃ s ∈ K.faces, a ∈ s ∧ t ⊆ s}
  indep {_} ht := K.indep ht.1
  isRelLowerSet_faces {_} ht :=
    ⟨K.nonempty_of_mem_faces ht.1, fun {_} htu hu =>
      ⟨K.down_closed ht.1 htu hu,
        let ⟨s, hs, has, hts⟩ := ht.2
        ⟨s, hs, has, htu.trans hts⟩⟩⟩
  inter_subset_convexHull {_ _} hs ht := K.inter_subset_convexHull hs.1 ht.1

/-- Membership criterion for the faces of `closedStarSubcomplex K a`. -/
@[simp]
theorem mem_closedStarSubcomplex_faces {K : Geometry.SimplicialComplex ℝ E} {a : E} {t : Finset E} :
    t ∈ (closedStarSubcomplex K a).faces ↔ t ∈ K.faces ∧ ∃ s ∈ K.faces, a ∈ s ∧ t ⊆ s := by rfl

/-- `closedStarSubcomplex K a` is a subcomplex of `K`. -/
theorem closedStarSubcomplex_le (K : Geometry.SimplicialComplex ℝ E) (a : E) :
    closedStarSubcomplex K a ≤ K :=
  fun _ ht => ht.1

/-- `closedStarSubcomplex K a` is the smallest subcomplex of `K` containing `vertexStar K a`. -/
theorem closedStarSubcomplex_smallest {K L : Geometry.SimplicialComplex ℝ E} {a : E}
    (hstar : vertexStar K a ⊆ L.faces) :
    closedStarSubcomplex K a ≤ L := fun _ ⟨htK, _, hsK, has, hts⟩ =>
  L.down_closed (hstar ⟨hsK, has⟩) hts (K.nonempty_of_mem_faces htK)

/-- The geometric realization `|Cl(St(a, K))|` of the closed star of `a` in `Realization K`,
defined as the union of all closed simplices of `K` containing `a`. -/
def closedStarRealization (K : Geometry.SimplicialComplex ℝ E) (a : E) : Set (Realization K) :=
  {x : Realization K | ∃ s ∈ K.faces, a ∈ s ∧ (x.toSpace : E) ∈ convexHull ℝ (s : Set E)}

/-- Membership criterion for `closedStarRealization K a`. -/
@[simp]
theorem mem_closedStarRealization_iff {K : Geometry.SimplicialComplex ℝ E} {a : E}
    {x : Realization K} :
    x ∈ closedStarRealization K a ↔
      ∃ s ∈ K.faces, a ∈ s ∧ (x.toSpace : E) ∈ convexHull ℝ (s : Set E) := by rfl

/-- `closedStarRealization K a` coincides with the subcomplex realization of
`closedStarSubcomplex K a`. -/
theorem closedStarRealization_eq_subcomplexSet (K : Geometry.SimplicialComplex ℝ E) (a : E) :
    closedStarRealization K a = subcomplexSet K (closedStarSubcomplex K a) := by
  ext x
  simp only [mem_closedStarRealization_iff, mem_subcomplexSet_iff,
    Geometry.SimplicialComplex.mem_space_iff, mem_closedStarSubcomplex_faces]
  refine ⟨fun ⟨s, hs, has, hxs⟩ => ⟨s, ⟨hs, s, hs, has, Subset.rfl⟩, hxs⟩,
    fun ⟨t, ⟨_, s, hs, has, hts⟩, hxt⟩ =>
      ⟨s, hs, has, convexHull_mono (Finset.coe_subset.mpr hts) hxt⟩⟩

/-- The closed star `closedStarRealization K a` is a closed subset of `Realization K`. -/
theorem isClosed_closedStarRealization (K : Geometry.SimplicialComplex ℝ E) (a : E) :
    IsClosed (closedStarRealization K a) := by
  rw [closedStarRealization_eq_subcomplexSet]
  exact isClosed_subcomplexSet (closedStarSubcomplex_le K a)

private theorem tendsto_one_div_add_two_zero :
    Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  ring

/-- The closed star `closedStarRealization K a` is equal to the topological closure of the open
star `openStarRealization K a` in `Realization K`. -/
theorem closedStarRealization_eq_closure_openStar (K : Geometry.SimplicialComplex ℝ E) (a : E) :
    closedStarRealization K a = closure (openStarRealization K a) := by
  refine Subset.antisymm ?_ ?_
  · intro x ⟨s, hs, has, hxs⟩
    let u : ℕ → ↥(convexHull ℝ (s : Set E)) := fun n =>
      ⟨(1 - (1 - 1 / ((n : ℝ) + 2))) • a + (1 - 1 / ((n : ℝ) + 2)) • (x.toSpace : E),
        convex_convexHull ℝ (s : Set E) (subset_convexHull ℝ _ has) hxs
          (sub_nonneg.mpr (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]))
          (by
            have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            linarith)
          (by ring)⟩
    have hu_tendsto : Tendsto u atTop (𝓝 ⟨(x.toSpace : E), hxs⟩) := by
      rw [tendsto_subtype_rng]
      have h1 : Tendsto (fun n : ℕ => (1 - (1 - (1 : ℝ) / ((n : ℝ) + 2))) • a) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_two_zero.smul_const a
      have h2 : Tendsto (fun n : ℕ => (1 - (1 : ℝ) / ((n : ℝ) + 2)) • (x.toSpace : E)) atTop
          (𝓝 (x.toSpace : E)) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
          tendsto_one_div_add_two_zero).smul_const (x.toSpace : E)
      simpa [u] using h1.add h2
    have hseq : Tendsto (fun n => simplexInclusion K ⟨s, hs⟩ (u n)) atTop (𝓝 x) := by
      have hx_eq : simplexInclusion K ⟨s, hs⟩ ⟨(x.toSpace : E), hxs⟩ = x :=
        Realization.ext (Subtype.ext (by simp))
      rw [← hx_eq]
      exact ((continuous_simplexInclusion K ⟨s, hs⟩).tendsto _).comp hu_tendsto
    exact mem_closure_of_tendsto hseq (Eventually.of_forall fun n =>
      lineMap_mem_openStar_of_mem_convexHull hs has hxs
        (by
          have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          linarith)
        (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]))
  · exact closure_minimal
      (fun x ⟨s, hs, has, hxs⟩ => ⟨s, hs, has, intrinsicInterior_subset hxs⟩)
      (isClosed_closedStarRealization K a)

/-- For every vertex `a ∈ K.vertices`, the closed star `closedStarRealization K a` is
path-connected. -/
theorem isPathConnected_closedStarRealization {K : Geometry.SimplicialComplex ℝ E} {a : E}
    (ha : a ∈ K.vertices) : IsPathConnected (closedStarRealization K a) := by
  let xa : Realization K := Realization.ofSpace ⟨a, K.vertices_subset_space ha⟩
  have hxa : xa ∈ closedStarRealization K a :=
    ⟨{a}, ha, Finset.mem_singleton_self a, by simp [xa]⟩
  refine ⟨xa, hxa, fun x ⟨s, hs, has, hxs⟩ => ?_⟩
  let γmap : unitInterval → ↥(convexHull ℝ (s : Set E)) := fun t =>
    ⟨(1 - (t : ℝ)) • a + (t : ℝ) • (x.toSpace : E),
      convex_convexHull ℝ (s : Set E) (subset_convexHull ℝ _ has) hxs
        (sub_nonneg.mpr t.2.2) t.2.1 (by ring)⟩
  have hγmap_cont : Continuous γmap :=
    (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)).subtype_mk _
  let γ : Path xa x :=
    { toFun := simplexInclusion K ⟨s, hs⟩ ∘ γmap
      continuous_toFun := (continuous_simplexInclusion K ⟨s, hs⟩).comp hγmap_cont
      source' := Realization.ext (Subtype.ext (by simp [γmap, xa]))
      target' := Realization.ext (Subtype.ext (by simp [γmap])) }
  exact ⟨γ, fun t => ⟨s, hs, has, by simp [γ]⟩⟩

/-- The link subcomplex `Lk(a, K)` of a point `a` in `K`, consisting of all faces of
`closedStarSubcomplex K a` that do not contain `a`. -/
def linkSubcomplex (K : Geometry.SimplicialComplex ℝ E) (a : E) :
    Geometry.SimplicialComplex ℝ E where
  faces := {t ∈ (closedStarSubcomplex K a).faces | a ∉ t}
  indep {_} ht := K.indep ht.1.1
  isRelLowerSet_faces {_} ht :=
    ⟨K.nonempty_of_mem_faces ht.1.1, fun {_} htu hu =>
      ⟨⟨K.down_closed ht.1.1 htu hu,
        let ⟨s, hs, has, hts⟩ := ht.1.2
        ⟨s, hs, has, htu.trans hts⟩⟩,
        fun ha => ht.2 (htu ha)⟩⟩
  inter_subset_convexHull {_ _} hs ht := K.inter_subset_convexHull hs.1.1 ht.1.1

/-- Membership criterion for the faces of `linkSubcomplex K a`. -/
@[simp]
theorem mem_linkSubcomplex_faces {K : Geometry.SimplicialComplex ℝ E} {a : E} {t : Finset E} :
    t ∈ (linkSubcomplex K a).faces ↔ t ∈ (closedStarSubcomplex K a).faces ∧ a ∉ t := by rfl

/-- `linkSubcomplex K a` is a subcomplex of `closedStarSubcomplex K a`. -/
theorem linkSubcomplex_le_closedStar (K : Geometry.SimplicialComplex ℝ E) (a : E) :
    linkSubcomplex K a ≤ closedStarSubcomplex K a :=
  fun _ ht => ht.1

/-- The geometric realization `|Lk(a, K)|` of the link of `a` in `Realization K`. -/
def linkRealization (K : Geometry.SimplicialComplex ℝ E) (a : E) : Set (Realization K) :=
  subcomplexSet K (linkSubcomplex K a)

/-- Geometric characterization of the link realization `|Lk(a, K)|`: a point lies in
`linkRealization K a` if and only if it belongs to `convexHull ℝ ((s.erase a : Finset E) : Set E)`
for some face `s ∈ K.faces` with `a ∈ s`. -/
theorem mem_linkRealization_iff [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E} {a : E}
    {x : Realization K} :
    x ∈ linkRealization K a ↔
      ∃ s ∈ K.faces, a ∈ s ∧ (x.toSpace : E) ∈ convexHull ℝ ((s.erase a : Finset E) : Set E) := by
  simp only [linkRealization, mem_subcomplexSet_iff, Geometry.SimplicialComplex.mem_space_iff,
    mem_linkSubcomplex_faces, mem_closedStarSubcomplex_faces]
  refine ⟨fun ⟨t, ⟨⟨_, s, hs, has, hts⟩, hat⟩, hxt⟩ => ?_, fun ⟨s, hs, has, hxs⟩ => ?_⟩
  · refine ⟨s, hs, has, convexHull_mono (Finset.coe_subset.mpr ?_) hxt⟩
    intro v hv
    exact Finset.mem_erase.mpr ⟨fun hva => hat (hva ▸ hv), hts hv⟩
  · have hne : (s.erase a).Nonempty :=
      Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨(x.toSpace : E), hxs⟩)
    have herase_K : s.erase a ∈ K.faces := K.down_closed hs (Finset.erase_subset a s) hne
    exact ⟨s.erase a, ⟨⟨herase_K, s, hs, has, Finset.erase_subset a s⟩, Finset.notMem_erase a s⟩,
      hxs⟩

/-- The link of a vertex need not be path-connected: in `natLineComplex`, the link of vertex
`natLinePoint 1` consists of the two isolated points `natLinePoint 0` and `natLinePoint 2`, so it
is not path-connected. -/
theorem exists_not_isPathConnected_linkRealization :
    ¬ IsPathConnected (linkRealization natLineComplex (natLinePoint 1)) := by
  intro hpc
  have h0_mem : natLinePoint 0 ∈ natLineComplex.space :=
    natLineComplex.subset_space (mem_natLineComplex_faces.mpr (Or.inl ⟨0, rfl⟩)) (by simp)
  have h2_mem : natLinePoint 2 ∈ natLineComplex.space :=
    natLineComplex.subset_space (mem_natLineComplex_faces.mpr (Or.inl ⟨2, rfl⟩)) (by simp)
  let x0 : Realization natLineComplex := Realization.ofSpace ⟨natLinePoint 0, h0_mem⟩
  let x2 : Realization natLineComplex := Realization.ofSpace ⟨natLinePoint 2, h2_mem⟩
  have hx0 : x0 ∈ linkRealization natLineComplex (natLinePoint 1) := by
    rw [mem_linkRealization_iff]
    refine ⟨natLineEdge 0, mem_natLineComplex_faces.mpr (Or.inr ⟨0, rfl⟩), by simp, ?_⟩
    exact subset_convexHull ℝ _
      (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨by simp [x0], by simp [x0]⟩))
  have hx2 : x2 ∈ linkRealization natLineComplex (natLinePoint 1) := by
    rw [mem_linkRealization_iff]
    refine ⟨natLineEdge 1, mem_natLineComplex_faces.mpr (Or.inr ⟨1, rfl⟩), by simp, ?_⟩
    exact subset_convexHull ℝ _
      (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨by simp [x2], by simp [x2]⟩))
  have hsub : ∀ x ∈ linkRealization natLineComplex (natLinePoint 1),
      (x.toSpace : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 0 ∨
        (x.toSpace : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 2 := by
    intro x hx
    rw [mem_linkRealization_iff] at hx
    obtain ⟨s, hs, h1s, hxs⟩ := hx
    rcases mem_natLineComplex_faces.mp hs with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · have hn : n = 1 := natLinePoint_inj.mp (Finset.mem_singleton.mp h1s).symm
      subst hn
      simp at hxs
    · rcases mem_natLineEdge.mp h1s with h1n | h1n1
      · have hn : n = 1 := natLinePoint_inj.mp h1n.symm
        subst hn
        have her : natLineEdge 1 \ {natLinePoint 1} = {natLinePoint 2} := by
          ext v
          simp only [Finset.mem_sdiff, mem_natLineEdge, Nat.reduceAdd, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hne⟩
            · exact (hne rfl).elim
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, by simp⟩
        have hconv : ((natLineEdge 1).erase (natLinePoint 1) : Set _) = {natLinePoint 2} := by
          rw [← Finset.sdiff_singleton_eq_erase, her, Finset.coe_singleton]
        rw [hconv, convexHull_singleton, mem_singleton_iff] at hxs
        right
        simp [hxs]
      · have hn : n = 0 := by
          have := natLinePoint_inj.mp h1n1.symm
          omega
        subst hn
        have her : natLineEdge 0 \ {natLinePoint 1} = {natLinePoint 0} := by
          ext v
          simp only [Finset.mem_sdiff, mem_natLineEdge, zero_add, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hne⟩
            · rfl
            · exact (hne rfl).elim
          · rintro rfl; exact ⟨Or.inl rfl, by simp⟩
        have hconv : ((natLineEdge 0).erase (natLinePoint 1) : Set _) = {natLinePoint 0} := by
          rw [← Finset.sdiff_singleton_eq_erase, her, Finset.coe_singleton]
        rw [hconv, convexHull_singleton, mem_singleton_iff] at hxs
        left
        simp [hxs]
  let φ : Realization natLineComplex → ℝ := fun x => (x.toSpace : EuclideanSpace ℝ (Fin 1)).ofLp 0
  have hφ : Continuous φ :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp continuous_subtype_val).comp
      (continuous_realization_toSpace natLineComplex)
  have hconn : IsConnected (φ '' linkRealization natLineComplex (natLinePoint 1)) :=
    (hpc.image hφ).isConnected
  have hmem0 : (0 : ℝ) ∈ φ '' linkRealization natLineComplex (natLinePoint 1) :=
    ⟨x0, hx0, by simp [φ, x0]⟩
  have hmem2 : (2 : ℝ) ∈ φ '' linkRealization natLineComplex (natLinePoint 1) :=
    ⟨x2, hx2, by simp [φ, x2]⟩
  have hmem1 : (1 : ℝ) ∈ φ '' linkRealization natLineComplex (natLinePoint 1) :=
    hconn.Icc_subset hmem0 hmem2 ⟨by norm_num, by norm_num⟩
  obtain ⟨x, hx, hφx⟩ := hmem1
  rcases hsub x hx with h0 | h2 <;> linarith

/-! ### Compactness and Finite Subcomplexes -/

/-- The geometric realization `Realization K` of a finite simplicial complex `K` is compact. -/
theorem compactSpace_realization_of_finite {K : Geometry.SimplicialComplex ℝ E}
    (hfin : K.faces.Finite) : CompactSpace (Realization K) := by
  have hspace : IsCompact K.space := by
    rw [Geometry.SimplicialComplex.space]
    exact hfin.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ
  have : CompactSpace ↥K.space := isCompact_iff_compactSpace.mp hspace
  exact (realizationHomeomorphSpace hfin).symm.compactSpace

/-- Every compact subset `A` of `Realization K` is contained in `subcomplexSet K K₀` for some
finite subcomplex `K₀ ≤ K`. -/
theorem exists_finite_subcomplex_of_isCompact {K : Geometry.SimplicialComplex ℝ E}
    {A : Set (Realization K)} (hA : IsCompact A) :
    ∃ K₀ ≤ K, K₀.faces.Finite ∧ A ⊆ subcomplexSet K K₀ := by
  classical
  let F : Set K.faces :=
    {s : K.faces | ∃ x ∈ A, (x.toSpace : E) ∈ intrinsicInterior ℝ (convexHull ℝ (s.1 : Set E))}
  choose r hrA hrint using fun s : F => s.2
  have hr_inj : Function.Injective r := fun s₁ s₂ h => by
    apply Subtype.ext
    apply Subtype.ext
    exact Geometry.SimplicialComplex.eq_of_mem_intrinsicInterior s₁.1.2 s₂.1.2
      (hrint s₁) (h ▸ hrint s₂)
  have hsub_closed : ∀ T ⊆ Set.range r, IsClosed T := by
    intro T hT
    rw [isClosed_realization_iff]
    intro t
    let pre : Set ↥(convexHull ℝ (t.1 : Set E)) := simplexInclusion K t ⁻¹' T
    have hpre_fin : pre.Finite := by
      refine Set.Finite.of_finite_image (f := fun y : ↥(convexHull ℝ (t.1 : Set E)) =>
        faceCarrier K (simplexInclusion K t y)) ?_ ?_
      · refine (t.1.powerset.finite_toSet).subset ?_
        rintro _ ⟨y, -, rfl⟩
        exact Finset.mem_powerset.mpr (faceCarrier_subset_of_mem_convexHull t.2 (by simp))
      · intro y₁ hy₁ y₂ hy₂ hcar
        obtain ⟨s₁, hs₁⟩ := hT hy₁
        obtain ⟨s₂, hs₂⟩ := hT hy₂
        have hc1 : faceCarrier K (simplexInclusion K t y₁) = s₁.1.1 :=
          faceCarrier_eq_of_mem_intrinsicInterior s₁.1.2 (hs₁ ▸ hrint s₁)
        have hc2 : faceCarrier K (simplexInclusion K t y₂) = s₂.1.1 :=
          faceCarrier_eq_of_mem_intrinsicInterior s₂.1.2 (hs₂ ▸ hrint s₂)
        have hs_eq : s₁ = s₂ := Subtype.ext (Subtype.ext (hc1.symm.trans (hcar.trans hc2)))
        have hy_eq : simplexInclusion K t y₁ = simplexInclusion K t y₂ := by
          rw [← hs₁, ← hs₂, hs_eq]
        exact Subtype.ext (by
          simpa using congrArg (fun z : Realization K => (z.toSpace : E)) hy_eq)
    exact hpre_fin.isClosed
  have hrange_closed : IsClosed (Set.range r) := hsub_closed _ Subset.rfl
  have hrange_compact : IsCompact (Set.range r) :=
    hA.of_isClosed_subset hrange_closed (range_subset_iff.mpr hrA)
  have hrange_discrete : IsDiscrete (Set.range r) :=
    isDiscrete_iff_forall_mem_exists_isClosed.mpr fun T hT =>
      ⟨T, hsub_closed T hT, inter_eq_left.mpr hT⟩
  have : CompactSpace (Set.range r) := isCompact_iff_compactSpace.mp hrange_compact
  have : DiscreteTopology (Set.range r) := isDiscrete_iff_discreteTopology.mp hrange_discrete
  have : Finite (Set.range r) := finite_of_compact_of_discrete
  have hF_fin : F.Finite :=
    Set.finite_coe_iff.mp (Finite.of_injective (Set.rangeFactorization r)
      (fun a b h => hr_inj (congrArg Subtype.val h)))
  let K₀ : Geometry.SimplicialComplex ℝ E :=
    { faces := {u ∈ K.faces | ∃ s ∈ F, u ⊆ s.1}
      indep := fun {_} hu => K.indep hu.1
      isRelLowerSet_faces := fun {_} hu =>
        ⟨K.nonempty_of_mem_faces hu.1, fun {_} hvu hv =>
          ⟨K.down_closed hu.1 hvu hv, let ⟨s, hsF, hus⟩ := hu.2; ⟨s, hsF, hvu.trans hus⟩⟩⟩
      inter_subset_convexHull := fun {_ _} hs ht => K.inter_subset_convexHull hs.1 ht.1 }
  refine ⟨K₀, fun _ hu => hu.1, ?_, fun x hxA => ?_⟩
  · refine (hF_fin.biUnion fun s _ => s.1.powerset.finite_toSet).subset ?_
    rintro u ⟨_, s, hsF, hus⟩
    exact mem_biUnion hsF (Finset.mem_powerset.mpr hus)
  · refine Geometry.SimplicialComplex.mem_space_iff.mpr
      ⟨faceCarrier K x, ⟨faceCarrier_mem_faces K x,
        ⟨⟨faceCarrier K x, faceCarrier_mem_faces K x⟩,
          ⟨x, hxA, mem_intrinsicInterior_faceCarrier K x⟩, Subset.rfl⟩⟩,
        intrinsicInterior_subset (mem_intrinsicInterior_faceCarrier K x)⟩

private theorem exists_centroid_mem_intrinsicInterior {K : Geometry.SimplicialComplex ℝ E}
    {s : Finset E} (hs : s ∈ K.faces) :
    ∃ c : E, c ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
  have hne : Nonempty s := (K.nonempty_of_mem_faces hs).to_subtype
  refine ⟨Finset.univ.centroid ℝ ((↑) : s → E), ?_⟩
  rw [← Finset.setOfPred_mem, ← Subtype.range_coe_subtype]
  exact (K.indep hs).centroid_mem_intrinsicInterior_convexHull

private theorem mem_faces_of_mem_subcomplexSet {K L : Geometry.SimplicialComplex ℝ E}
    (hLK : L ≤ K) {s : Finset E} (hs : s ∈ K.faces) {c : E}
    (hc_int : c ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hxc : Realization.ofSpace ⟨c, K.convexHull_subset_space hs (intrinsicInterior_subset hc_int)⟩ ∈
      subcomplexSet K L) : s ∈ L.faces := by
  obtain ⟨t, htL, hct⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hxc
  obtain ⟨u, huL, -, hcu⟩ :=
    Geometry.SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior htL hct
  exact Geometry.SimplicialComplex.eq_of_mem_intrinsicInterior hs (hLK huL) hc_int hcu ▸ huL

/-- `Realization K` is compact if and only if `K` has finitely many faces. -/
theorem compactSpace_realization_iff_finite (K : Geometry.SimplicialComplex ℝ E) :
    CompactSpace (Realization K) ↔ K.faces.Finite := by
  refine ⟨fun _ => ?_, compactSpace_realization_of_finite⟩
  obtain ⟨K₀, hK₀, hfin, huniv⟩ := exists_finite_subcomplex_of_isCompact (K := K) isCompact_univ
  refine hfin.subset fun s hs => ?_
  obtain ⟨c, hc_int⟩ := exists_centroid_mem_intrinsicInterior hs
  exact mem_faces_of_mem_subcomplexSet hK₀ hs hc_int (huniv (mem_univ _))

/-! ### Local Finiteness and Local Compactness -/

/-- A geometric simplicial complex `K` is locally finite if every vertex belongs to only finitely
many faces of `K`. -/
def IsLocallyFiniteComplex (K : Geometry.SimplicialComplex ℝ E) : Prop :=
  ∀ a ∈ K.vertices, (vertexStar K a).Finite

/-- Definitional characterization of `IsLocallyFiniteComplex K`. -/
theorem isLocallyFiniteComplex_iff (K : Geometry.SimplicialComplex ℝ E) :
    IsLocallyFiniteComplex K ↔ ∀ a ∈ K.vertices, (vertexStar K a).Finite := by rfl

/-- `K` is locally finite if and only if every closed star subcomplex `closedStarSubcomplex K a`
has finitely many faces. -/
theorem isLocallyFiniteComplex_iff_closedStar_finite (K : Geometry.SimplicialComplex ℝ E) :
    IsLocallyFiniteComplex K ↔ ∀ a ∈ K.vertices, (closedStarSubcomplex K a).faces.Finite := by
  refine ⟨fun h a ha => ?_, fun h a ha => (h a ha).subset fun s ⟨hs, has⟩ =>
    ⟨hs, s, hs, has, Subset.rfl⟩⟩
  refine ((h a ha).biUnion fun s _ => s.powerset.finite_toSet).subset ?_
  rintro t ⟨_, s, hs, has, hts⟩
  exact mem_biUnion ⟨hs, has⟩ (Finset.mem_powerset.mpr hts)

/-- A simplicial complex `K` is locally finite if and only if for every vertex `a`, the closed star
realization `closedStarRealization K a` is the realization of a finite subcomplex of `K`. -/
theorem isLocallyFiniteComplex_iff_closedStar_finite_subcomplex
    (K : Geometry.SimplicialComplex ℝ E) :
    IsLocallyFiniteComplex K ↔
      ∀ a ∈ K.vertices,
        ∃ L ≤ K, L.faces.Finite ∧ closedStarRealization K a = subcomplexSet K L := by
  refine ⟨fun h a ha => ⟨closedStarSubcomplex K a, closedStarSubcomplex_le K a,
    (isLocallyFiniteComplex_iff_closedStar_finite K).mp h a ha,
    closedStarRealization_eq_subcomplexSet K a⟩, fun h a ha => ?_⟩
  obtain ⟨L, hLK, hLfin, hEq⟩ := h a ha
  refine hLfin.subset fun s ⟨hs, has⟩ => ?_
  obtain ⟨c, hc_int⟩ := exists_centroid_mem_intrinsicInterior hs
  exact mem_faces_of_mem_subcomplexSet hLK hs hc_int
    (hEq ▸ ⟨s, hs, has, intrinsicInterior_subset hc_int⟩)

/-- A simplicial complex `K` is locally finite if and only if its geometric realization
`Realization K` is a locally compact topological space. -/
theorem isLocallyFiniteComplex_iff_locallyCompactSpace (K : Geometry.SimplicialComplex ℝ E) :
    IsLocallyFiniteComplex K ↔ LocallyCompactSpace (Realization K) := by
  refine ⟨fun hlf => ?_, fun hlc a ha => ?_⟩
  · have hweak : WeaklyLocallyCompactSpace (Realization K) := by
      refine ⟨fun x => ?_⟩
      obtain ⟨a, ha⟩ := K.nonempty_of_mem_faces (faceCarrier_mem_faces K x)
      have ha_vert : a ∈ K.vertices :=
        K.down_closed (faceCarrier_mem_faces K x) (Finset.singleton_subset_iff.mpr ha)
          (Finset.singleton_nonempty a)
      have hfin_star : (closedStarSubcomplex K a).faces.Finite :=
        (isLocallyFiniteComplex_iff_closedStar_finite K).mp hlf a ha_vert
      have : CompactSpace (Realization (closedStarSubcomplex K a)) :=
        compactSpace_realization_of_finite hfin_star
      have hcomp : IsCompact (closedStarRealization K a) := by
        rw [closedStarRealization_eq_subcomplexSet,
          ← range_subcomplexInclusion (closedStarSubcomplex_le K a)]
        exact isCompact_range
          (isClosedEmbedding_subcomplexInclusion (closedStarSubcomplex_le K a)).continuous
      have hx_open : x ∈ openStarRealization K a :=
        ⟨faceCarrier K x, faceCarrier_mem_faces K x, ha, mem_intrinsicInterior_faceCarrier K x⟩
      have hsub : openStarRealization K a ⊆ closedStarRealization K a :=
        fun y ⟨s, hs, has, hys⟩ => ⟨s, hs, has, intrinsicInterior_subset hys⟩
      exact ⟨closedStarRealization K a, hcomp,
        Filter.mem_of_superset ((isOpen_openStarRealization K a).mem_nhds hx_open) hsub⟩
    exact WeaklyLocallyCompactSpace.locallyCompactSpace
  · let xa : Realization K := Realization.ofSpace ⟨a, K.vertices_subset_space ha⟩
    obtain ⟨U, hU_open, hxa_U, hcl_comp⟩ := exists_isOpen_mem_isCompact_closure xa
    obtain ⟨K₀, hK₀, hK₀_fin, hsub⟩ := exists_finite_subcomplex_of_isCompact hcl_comp
    refine hK₀_fin.subset fun s ⟨hs, has⟩ => ?_
    obtain ⟨c, hc_int⟩ := exists_centroid_mem_intrinsicInterior hs
    have hc_conv : c ∈ convexHull ℝ (s : Set E) := intrinsicInterior_subset hc_int
    let u : ℕ → ↥(convexHull ℝ (s : Set E)) := fun n =>
      ⟨(1 - 1 / ((n : ℝ) + 2)) • a + (1 / ((n : ℝ) + 2)) • c,
        convex_convexHull ℝ (s : Set E) (subset_convexHull ℝ _ has) hc_conv
          (by
            have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            linarith)
          (by positivity) (by ring)⟩
    have hu_tendsto : Tendsto u atTop (𝓝 ⟨a, subset_convexHull ℝ _ has⟩) := by
      rw [tendsto_subtype_rng]
      have h1 : Tendsto (fun n : ℕ => (1 - (1 : ℝ) / ((n : ℝ) + 2)) • a) atTop (𝓝 a) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
          tendsto_one_div_add_two_zero).smul_const a
      have h2 : Tendsto (fun n : ℕ => ((1 : ℝ) / ((n : ℝ) + 2)) • c) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_two_zero.smul_const c
      simpa [u] using h1.add h2
    have hseq : Tendsto (fun n => simplexInclusion K ⟨s, hs⟩ (u n)) atTop (𝓝 xa) := by
      have hxa_eq : simplexInclusion K ⟨s, hs⟩ ⟨a, subset_convexHull ℝ _ has⟩ = xa :=
        Realization.ext (Subtype.ext (by simp [xa]))
      rw [← hxa_eq]
      exact ((continuous_simplexInclusion K ⟨s, hs⟩).tendsto _).comp hu_tendsto
    obtain ⟨n, hnU⟩ := (hseq.eventually (hU_open.mem_nhds hxa_U)).exists
    have hun_int : (u n : E) ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
      have hconv := convex_convexHull ℝ (s : Set E)
      have hopen : (u n : E) ∈ openSegment ℝ c a :=
        ⟨1 / ((n : ℝ) + 2), 1 - 1 / ((n : ℝ) + 2), by positivity, by
          have h1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
            rw [div_lt_one (by positivity)]; linarith
          linarith, by ring, by simp [u, add_comm]⟩
      exact hconv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
        hc_int (subset_intrinsicClosure (subset_convexHull ℝ _ has)) hopen
    have hun_K₀ : simplexInclusion K ⟨s, hs⟩ (u n) ∈ subcomplexSet K K₀ :=
      hsub (subset_closure hnU)
    obtain ⟨t, htK₀, hut⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hun_K₀
    obtain ⟨v, hvK₀, -, huv⟩ :=
      Geometry.SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior htK₀ hut
    have huv' : (u n : E) ∈ intrinsicInterior ℝ (convexHull ℝ (v : Set E)) := by
      simpa using huv
    have hsv : s = v :=
      Geometry.SimplicialComplex.eq_of_mem_intrinsicInterior hs (hK₀ hvK₀) hun_int huv'
    exact hsv ▸ hvK₀

/-- Reformulation of local compactness for `Realization K` in terms of open neighborhoods with
compact closure, equivalent to `IsLocallyFiniteComplex K`. -/
theorem isLocallyFiniteComplex_iff_exists_isOpen_isCompact_closure
    (K : Geometry.SimplicialComplex ℝ E) :
    IsLocallyFiniteComplex K ↔
      ∀ x : Realization K, ∃ U : Set (Realization K), IsOpen U ∧ x ∈ U ∧ IsCompact (closure U) := by
  rw [isLocallyFiniteComplex_iff_locallyCompactSpace]
  refine ⟨fun _ x => exists_isOpen_mem_isCompact_closure x, fun h => ?_⟩
  have : WeaklyLocallyCompactSpace (Realization K) :=
    ⟨fun x => let ⟨U, hU, hxU, hcl⟩ := h x;
      ⟨closure U, hcl, Filter.mem_of_superset (hU.mem_nhds hxU) subset_closure⟩⟩
  exact WeaklyLocallyCompactSpace.locallyCompactSpace

/-! ### Non-Vacuity and Sharpness Witnesses on Infinite Complexes -/

/-- The infinite half-line complex `natLineComplex` is locally finite. -/
theorem isLocallyFiniteComplex_natLineComplex : IsLocallyFiniteComplex natLineComplex := by
  intro a ha
  rcases mem_natLineComplex_faces.mp ha with ⟨m, hm⟩ | ⟨m, hm⟩
  · have ha_eq : a = natLinePoint m :=
      Finset.mem_singleton.mp (hm ▸ Finset.mem_singleton_self a)
    subst ha_eq
    let S : Set (Finset (EuclideanSpace ℝ (Fin 1))) :=
      {{natLinePoint m}, natLineEdge m, natLineEdge (m - 1)}
    refine (Set.toFinite S).subset ?_
    rintro s ⟨hs, hms⟩
    rcases mem_natLineComplex_faces.mp hs with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · have hmn : m = n := natLinePoint_inj.mp (Finset.mem_singleton.mp hms)
      subst hmn
      exact Or.inl rfl
    · rcases mem_natLineEdge.mp hms with h1 | h2
      · have hmn : m = n := natLinePoint_inj.mp h1
        subst hmn
        exact Or.inr (Or.inl rfl)
      · have hmn : n = m - 1 := by
          have := natLinePoint_inj.mp h2
          omega
        subst hmn
        exact Or.inr (Or.inr rfl)
  · have h1 : natLinePoint m ∈ ({a} : Finset _) := hm ▸ mem_natLineEdge.mpr (Or.inl rfl)
    have h2 : natLinePoint (m + 1) ∈ ({a} : Finset _) := hm ▸ mem_natLineEdge.mpr (Or.inr rfl)
    have heq := (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm
    have := natLinePoint_inj.mp heq
    omega

/-- `Realization natLineComplex` is locally compact. -/
theorem locallyCompactSpace_realization_natLineComplex :
    LocallyCompactSpace (Realization natLineComplex) :=
  (isLocallyFiniteComplex_iff_locallyCompactSpace natLineComplex).mp
    isLocallyFiniteComplex_natLineComplex

/-- `Realization natLineComplex` is not compact (since `natLineComplex` has infinitely many
faces). -/
theorem not_compactSpace_realization_natLineComplex :
    ¬ CompactSpace (Realization natLineComplex) := fun h =>
  natLineComplex_faces_infinite ((compactSpace_realization_iff_finite natLineComplex).mp h)

/-- The infinite planar fan `fanComplex` is not locally finite (its central vertex `0` belongs to
infinitely many edges `fanEdge n`). -/
theorem not_isLocallyFiniteComplex_fanComplex : ¬ IsLocallyFiniteComplex fanComplex := by
  intro hlf
  have h0_vert : (0 : EuclideanSpace ℝ (Fin 2)) ∈ fanComplex.vertices :=
    mem_fanComplex_faces.mpr (Or.inl rfl)
  have hfin : (vertexStar fanComplex 0).Finite := hlf 0 h0_vert
  have hinj : Function.Injective fanEdge := fun m n h => by
    have hm : fanPoint m ∈ fanEdge n := h ▸ mem_fanEdge.mpr (Or.inr rfl)
    rcases mem_fanEdge.mp hm with h0 | hmn
    · exact (fanPoint_ne_zero m h0).elim
    · exact fanPoint_injective hmn
  exact Set.infinite_of_injective_forall_mem (s := vertexStar fanComplex 0) hinj
    (fun n => ⟨mem_fanComplex_faces.mpr (Or.inr (Or.inr ⟨n, rfl⟩)), mem_fanEdge.mpr (Or.inl rfl)⟩)
    hfin

/-- `Realization fanComplex` is not locally compact. -/
theorem not_locallyCompactSpace_realization_fanComplex :
    ¬ LocallyCompactSpace (Realization fanComplex) := fun h =>
  not_isLocallyFiniteComplex_fanComplex
    ((isLocallyFiniteComplex_iff_locallyCompactSpace fanComplex).mpr h)

end Papers.arxiv_2512_01323
