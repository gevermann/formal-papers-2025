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

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Topology
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Normed.Affine.AddTorsor.Bases

/-!
# Euclidean Simplices, Barycentric Coordinates, and Interior Geometry

This module formalizes the first part of Section 3 of Sanjay Mishra,
*"Foundations of Simplicial Complexes: From Geometric Independence to Realizations"*
(`arXiv:2512.01323v1`), covering geometric `n`-simplices on `Affine.Simplex ℝ E n`, vertex sets,
dimension, unique barycentric coordinates and their continuity, subspace topology, faces,
boundaries (`intrinsicFrontier ℝ (convexHull ℝ (Set.range s.points))`), open simplices
(`intrinsicInterior ℝ (convexHull ℝ (Set.range s.points))`), closures, the unique open-face carrier
partition, conical construction over an opposite `(n - 1)`-face, convexity, compactness,
intersection of containing convex sets, uniqueness of the spanning affinely independent set, and
properties of the interior of a simplex. All results hold under standard Lean axioms.

## Main declarations

* `simplexBarycentricCoord`: canonical `i`-th barycentric coordinate on
  `convexHull ℝ (Set.range s.points)`, with `simplexBarycentricCoord_nonneg`,
  `simplexBarycentricCoord_le_one`, `sum_simplexBarycentricCoord`,
  `sum_simplexBarycentricCoord_smul`, `eq_simplexBarycentricCoord_of_sum_eq_one`,
  `simplexBarycentricCoord_vertex`, and `continuous_simplexBarycentricCoord`.
* `mem_intrinsicInterior_simplex_iff`, `mem_intrinsicFrontier_simplex_iff`, and
  `existsUnique_face_mem_intrinsicInterior`: barycentric characterizations of open simplices and
  boundaries, and the unique open-face carrier partition across all `n ≥ 0`.
* `convexHull_eq_biUnion_segment_faceOpposite`, `segment_faceOpposite_inter_eq_singleton`,
  `eq_of_affineIndependent_convexHull_eq`, `simplex_spanning_set_unique`, and interior properties
  `convex_intrinsicInterior_simplex`, `isOpen_intrinsicInterior_in_affineSpan`,
  `closure_intrinsicInterior_simplex`, and `intrinsicInterior_eq_biUnion_openSegment_faceOpposite`.

## Source correspondence

Every public declaration corresponds to `SimpliciesAndSimplicialComplex.tex` (`arXiv:2512.01323v1`,
Section 3 `\label{s:Simplices}`, lines 1321–2246):

* Definitions 3.1–3.4:
  `closedInterior_eq_convexHull`, `mem_convexHull_simplex_iff`, `ncard_simplex_vertices`,
  `simplex_dim_eq_ncard_sub_one`, `existsUnique_barycentric_weights`, `simplexBarycentricCoord`,
  `simplexBarycentricCoord_nonneg`, `simplexBarycentricCoord_le_one`,
  `sum_simplexBarycentricCoord`, `sum_simplexBarycentricCoord_smul`,
  `eq_simplexBarycentricCoord_of_sum_eq_one`, `simplexBarycentricCoord_vertex`.
* Theorem 3.5: `isOpen_simplex_subspace_iff`,
  `isOpen_simplex_subspace_image_iff`.
* Definitions 3.6–3.9 and Remark 3.10:
  `convexHull_face_eq_image`, `mem_intrinsicFrontier_simplex_iff`,
  `intrinsicFrontier_zero_simplex`, `intrinsicFrontier_eq_iUnion_faceOpposite`,
  `mem_intrinsicInterior_simplex_iff`, `mem_intrinsicInterior_convexHull_simplex_iff`,
  `intrinsicInterior_eq_simplex_interior`, `intrinsicInterior_eq_sdiff_intrinsicFrontier`,
  `intrinsicInterior_zero_simplex`, `closure_convexHull_simplex`,
  `existsUnique_face_mem_intrinsicInterior`.
* Examples 3.1–3.2: `convexHull_zero_simplex`,
  `intrinsicInterior_zero_simplex`, `intrinsicFrontier_zero_simplex`, `convexHull_one_simplex`,
  `intrinsicInterior_one_simplex`, `intrinsicFrontier_one_simplex`.
* Theorem 3.11 and worked Example:
  `continuous_simplexBarycentricCoord`, `exampleTriangle`, `exampleTriangle_point_mem`,
  `exampleTriangle_barycentricCoord`.
* Theorem 3.12:
  `convexHull_eq_biUnion_segment_faceOpposite`, `segment_faceOpposite_inter_eq_singleton`.
* Theorems 3.14–3.18: `convex_simplex`, `isCompact_simplex`,
  `simplex_eq_sInter_convex`, `eq_of_affineIndependent_convexHull_eq`,
  `simplex_spanning_set_unique`, `convex_intrinsicInterior_simplex`,
  `isOpen_intrinsicInterior_in_affineSpan`, `closure_intrinsicInterior_simplex`,
  `intrinsicInterior_eq_biUnion_openSegment_faceOpposite`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_01323

open Set Finset

/-! ### Simplices, vertices, dimension, and barycentric coordinates -/

section Algebraic
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

private theorem affineCombination_univ_eq_sum_smul {ι : Type*} [Fintype ι] (p : ι → E)
    {w : ι → ℝ} (hw : ∑ i, w i = 1) :
    Finset.univ.affineCombination ℝ p w = ∑ i, w i • p i :=
  Finset.affineCombination_eq_linear_combination Finset.univ p w hw

/-- Mathlib's `s.closedInterior` coincides with the convex hull of the vertex set of `s`. -/
theorem closedInterior_eq_convexHull (s : Affine.Simplex ℝ E n) :
    s.closedInterior = convexHull ℝ (Set.range s.points) :=
  s.convexHull_eq_closedInterior.symm

/-- A point lies in the `n`-simplex spanned by `s.points` iff it is a convex linear combination of
the vertices with nonnegative weights summing to `1`. -/
theorem mem_convexHull_simplex_iff (s : Affine.Simplex ℝ E n) (x : E) :
    x ∈ convexHull ℝ (Set.range s.points) ↔
      ∃ t : Fin (n + 1) → ℝ, ∑ i, t i = 1 ∧ (∀ i, 0 ≤ t i) ∧ x = ∑ i, t i • s.points i := by
  refine ⟨fun hx ↦ ?_, fun ⟨t, ht1, ht0, htx⟩ ↦ ?_⟩
  · obtain ⟨t, ht1, rfl⟩ :=
      eq_affineCombination_of_mem_affineSpan_of_fintype (convexHull_subset_affineSpan _ hx)
    have hci : Finset.univ.affineCombination ℝ s.points t ∈ s.closedInterior := by
      rwa [← s.convexHull_eq_closedInterior]
    have ht01 := (s.affineCombination_mem_closedInterior_iff ht1).mp hci
    exact ⟨t, ht1, fun i ↦ (ht01 i).1, affineCombination_univ_eq_sum_smul s.points ht1⟩
  · rw [htx, ← affineCombination_univ_eq_sum_smul s.points ht1]
    exact affineCombination_mem_convexHull (fun i _ ↦ ht0 i) ht1

/-- The vertex set `Set.range s.points` of an `n`-simplex has cardinality `n + 1`. -/
theorem ncard_simplex_vertices (s : Affine.Simplex ℝ E n) :
    Set.ncard (Set.range s.points) = n + 1 := by
  rw [Set.ncard_range_of_injective s.independent.injective, Nat.card_fin]

/-- The dimension `n` of an `n`-simplex is one less than the cardinality of its vertex set. -/
theorem simplex_dim_eq_ncard_sub_one (s : Affine.Simplex ℝ E n) :
    n = Set.ncard (Set.range s.points) - 1 := by
  rw [ncard_simplex_vertices]; omega

/-- Every point of an `n`-simplex admits a unique tuple of nonnegative barycentric weights summing
to `1`. -/
theorem existsUnique_barycentric_weights (s : Affine.Simplex ℝ E n) {x : E}
    (hx : x ∈ convexHull ℝ (Set.range s.points)) :
    ∃! t : Fin (n + 1) → ℝ, ∑ i, t i = 1 ∧ (∀ i, 0 ≤ t i) ∧ x = ∑ i, t i • s.points i := by
  obtain ⟨t, ht1, ht0, htx⟩ := (mem_convexHull_simplex_iff s x).mp hx
  refine ⟨t, ⟨ht1, ht0, htx⟩, fun t' ⟨ht'1, _, ht'x⟩ ↦ ?_⟩
  apply (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ s.points).mp s.independent
    t' t ht'1 ht1
  rw [affineCombination_univ_eq_sum_smul s.points ht'1,
    affineCombination_univ_eq_sum_smul s.points ht1, ← ht'x, ← htx]

/-- The `i`-th barycentric coordinate of a point `x` in the `n`-simplex `s`. -/
noncomputable def simplexBarycentricCoord (s : Affine.Simplex ℝ E n) (i : Fin (n + 1))
    (x : convexHull ℝ (Set.range s.points)) : ℝ :=
  (existsUnique_barycentric_weights s x.2).choose i

/-- Every barycentric coordinate of a point in a simplex is nonnegative. -/
theorem simplexBarycentricCoord_nonneg (s : Affine.Simplex ℝ E n) (i : Fin (n + 1))
    (x : convexHull ℝ (Set.range s.points)) : 0 ≤ simplexBarycentricCoord s i x :=
  (existsUnique_barycentric_weights s x.2).choose_spec.1.2.1 i

/-- The barycentric coordinates of any point in a simplex sum to `1`. -/
@[simp] theorem sum_simplexBarycentricCoord (s : Affine.Simplex ℝ E n)
    (x : convexHull ℝ (Set.range s.points)) : ∑ i, simplexBarycentricCoord s i x = 1 :=
  (existsUnique_barycentric_weights s x.2).choose_spec.1.1

/-- Every barycentric coordinate of a point in a simplex is at most `1`. -/
theorem simplexBarycentricCoord_le_one (s : Affine.Simplex ℝ E n) (i : Fin (n + 1))
    (x : convexHull ℝ (Set.range s.points)) : simplexBarycentricCoord s i x ≤ 1 := by
  rw [← sum_simplexBarycentricCoord s x]
  exact Finset.single_le_sum (fun j _ ↦ simplexBarycentricCoord_nonneg s j x) (Finset.mem_univ i)

/-- Weighting the vertices of a simplex by the barycentric coordinates of `x` recovers `x`. -/
@[simp] theorem sum_simplexBarycentricCoord_smul (s : Affine.Simplex ℝ E n)
    (x : convexHull ℝ (Set.range s.points)) :
    ∑ i, simplexBarycentricCoord s i x • s.points i = (x : E) :=
  (existsUnique_barycentric_weights s x.2).choose_spec.1.2.2.symm

/-- Uniqueness of barycentric coordinates: any affine combination of `s.points` with weights
summing to `1` that equals `x` agrees coordinatewise with `simplexBarycentricCoord s · x`. -/
theorem eq_simplexBarycentricCoord_of_sum_eq_one {s : Affine.Simplex ℝ E n}
    {x : convexHull ℝ (Set.range s.points)} {w : Fin (n + 1) → ℝ}
    (hw : ∑ i, w i = 1) (hx : ∑ i, w i • s.points i = (x : E)) (i : Fin (n + 1)) :
    w i = simplexBarycentricCoord s i x := by
  refine congrFun ((affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ s.points).mp
    s.independent w (fun j ↦ simplexBarycentricCoord s j x) hw
    (sum_simplexBarycentricCoord s x) ?_) i
  rw [affineCombination_univ_eq_sum_smul s.points hw,
    affineCombination_univ_eq_sum_smul s.points (sum_simplexBarycentricCoord s x),
    hx, sum_simplexBarycentricCoord_smul]

/-- The `i`-th barycentric coordinate evaluated at vertex `j` is Kronecker delta `δ_{ij}`. -/
@[simp] theorem simplexBarycentricCoord_vertex (s : Affine.Simplex ℝ E n) (i j : Fin (n + 1)) :
    simplexBarycentricCoord s i ⟨s.points j, subset_convexHull ℝ _ (Set.mem_range_self j)⟩ =
      if i = j then 1 else 0 :=
  (eq_simplexBarycentricCoord_of_sum_eq_one (w := fun k ↦ if k = j then (1 : ℝ) else 0)
    (by simp) (by simp) i).symm

/-- The convex hull of a face `s.face h` equals the convex hull of `s.points '' fs`. -/
theorem convexHull_face_eq_image (s : Affine.Simplex ℝ E n) {fs : Finset (Fin (n + 1))} {m : ℕ}
    (h : #fs = m + 1) :
    convexHull ℝ (Set.range (s.face h).points) =
      convexHull ℝ (s.points '' (fs : Set (Fin (n + 1)))) := by
  rw [s.range_face_points h]

private theorem convexHull_face_subset (s : Affine.Simplex ℝ E n) {fs : Finset (Fin (n + 1))}
    {m : ℕ} (h : #fs = m + 1) :
    convexHull ℝ (Set.range (s.face h).points) ⊆ convexHull ℝ (Set.range s.points) := by
  rw [s.convexHull_eq_closedInterior, (s.face h).convexHull_eq_closedInterior]
  exact s.closedInterior_face_subset_closedInterior h

/-- A `0`-simplex consists solely of its single vertex. -/
theorem convexHull_zero_simplex (s : Affine.Simplex ℝ E 0) :
    convexHull ℝ (Set.range s.points) = {s.points 0} := by
  rw [s.convexHull_eq_closedInterior, s.closedInterior_eq_singleton]

/-- A `1`-simplex equals the closed line segment joining its two vertices. -/
theorem convexHull_one_simplex (s : Affine.Simplex ℝ E 1) :
    convexHull ℝ (Set.range s.points) = segment ℝ (s.points 0) (s.points 1) := by
  have hr : Set.range s.points = {s.points 0, s.points 1} := by
    ext x; simp [Fin.exists_fin_two, eq_comm]
  rw [hr, convexHull_pair]

end Algebraic

/-! ### Subspace topology on a simplex -/

section SubspaceTopology
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {n : ℕ}

/-- In the subspace topology on an `n`-simplex, `V` is open iff it is the preimage of an ambient
open set `U` under the subtype inclusion. -/
theorem isOpen_simplex_subspace_iff (s : Affine.Simplex ℝ E n)
    (V : Set (convexHull ℝ (Set.range s.points))) :
    IsOpen V ↔ ∃ U : Set E, IsOpen U ∧ Subtype.val ⁻¹' U = V :=
  isOpen_induced_iff

/-- Image characterization of the subspace topology on an `n`-simplex: `V` is open in `σ_n` iff its
ambient image equals `U ∩ σ_n` for some open set `U` in `E`. -/
theorem isOpen_simplex_subspace_image_iff (s : Affine.Simplex ℝ E n)
    (V : Set (convexHull ℝ (Set.range s.points))) :
    IsOpen V ↔
      ∃ U : Set E, IsOpen U ∧ Subtype.val '' V = U ∩ convexHull ℝ (Set.range s.points) := by
  rw [isOpen_simplex_subspace_iff]
  refine ⟨fun ⟨U, hU, hpre⟩ ↦ ⟨U, hU, ?_⟩, fun ⟨U, hU, himg⟩ ↦ ⟨U, hU, ?_⟩⟩
  · rw [← hpre, Set.image_preimage_eq_inter_range, Subtype.range_coe]
  · ext y
    rw [Set.mem_preimage, ← Subtype.coe_injective.mem_set_image (s := V), himg, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨h, y.2⟩, fun h ↦ h.1⟩

end SubspaceTopology

/-! ### Continuity of barycentric coordinates, boundary, interior, closure, and open faces -/

section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- Every barycentric coordinate `simplexBarycentricCoord s i` is continuous on `s`. -/
theorem continuous_simplexBarycentricCoord (s : Affine.Simplex ℝ E n) (i : Fin (n + 1)) :
    Continuous (simplexBarycentricCoord s i) := by
  obtain ⟨f, hf, -, -⟩ := s.independent.exists_continuousAffineMap_apply_affineCombination
  suffices simplexBarycentricCoord s i = f i ∘ Subtype.val by
    rw [this]; exact (f i).continuous.comp continuous_subtype_val
  ext x
  have hw := sum_simplexBarycentricCoord s x
  have hcomb : Finset.univ.affineCombination ℝ s.points
      (fun j ↦ simplexBarycentricCoord s j x) = (x : E) := by
    rw [affineCombination_univ_eq_sum_smul s.points hw, sum_simplexBarycentricCoord_smul]
  simpa [hcomb] using (hf (fun j ↦ simplexBarycentricCoord s j x) hw i).symm

/-- Ambient characterization of the open simplex of `s` via strictly positive weights summing to
`1`. -/
theorem mem_intrinsicInterior_convexHull_simplex_iff (s : Affine.Simplex ℝ E n) (x : E) :
    x ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range s.points)) ↔
      ∃ t : Fin (n + 1) → ℝ, ∑ i, t i = 1 ∧ (∀ i, 0 < t i) ∧ x = ∑ i, t i • s.points i := by
  rw [s.independent.mem_intrinsicInterior_convexHull_iff]
  refine ⟨fun ⟨t, ht0, ht1, htx⟩ ↦ ⟨t, ht1, ht0, ?_⟩, fun ⟨t, ht1, ht0, htx⟩ ↦ ⟨t, ht0, ht1, ?_⟩⟩
  · rw [← htx, affineCombination_univ_eq_sum_smul s.points ht1]
  · rw [affineCombination_univ_eq_sum_smul s.points ht1, htx]

/-- A point `x` of a simplex lies in its interior iff all its barycentric coordinates are strictly
positive. -/
theorem mem_intrinsicInterior_simplex_iff (s : Affine.Simplex ℝ E n)
    (x : convexHull ℝ (Set.range s.points)) :
    (x : E) ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range s.points)) ↔
      ∀ i, 0 < simplexBarycentricCoord s i x := by
  rw [mem_intrinsicInterior_convexHull_simplex_iff]
  refine ⟨fun ⟨t, ht1, ht0, htx⟩ i ↦ ?_, fun hpos ↦ ?_⟩
  · rw [← eq_simplexBarycentricCoord_of_sum_eq_one ht1 htx.symm i]; exact ht0 i
  · exact ⟨fun i ↦ simplexBarycentricCoord s i x, sum_simplexBarycentricCoord s x, hpos,
      (sum_simplexBarycentricCoord_smul s x).symm⟩

/-- For positive dimension `[NeZero n]`, `intrinsicInterior ℝ (convexHull ℝ (Set.range s.points))`
agrees with Mathlib's `s.interior`. -/
theorem intrinsicInterior_eq_simplex_interior [NeZero n] (s : Affine.Simplex ℝ E n) :
    intrinsicInterior ℝ (convexHull ℝ (Set.range s.points)) = s.interior := by
  ext x; rw [mem_intrinsicInterior_convexHull_simplex_iff]
  refine ⟨fun ⟨t, ht1, ht0, htx⟩ ↦ ?_, fun ⟨t, ht1, ht01, htx⟩ ↦ ?_⟩
  · rw [htx, ← affineCombination_univ_eq_sum_smul s.points ht1,
      s.affineCombination_mem_interior_iff ht1]
    intro i
    have hcard : 1 < Fintype.card (Fin (n + 1)) := by
      rw [Fintype.card_fin]; exact Nat.succ_lt_succ (NeZero.pos n)
    obtain ⟨j, hji⟩ := Fintype.exists_ne_of_one_lt_card hcard i
    exact ⟨ht0 i, ht1 ▸ Finset.single_lt_sum hji (Finset.mem_univ i) (Finset.mem_univ j) (ht0 j)
      fun k _ _ ↦ (ht0 k).le⟩
  · exact ⟨t, ht1, fun i ↦ (ht01 i).1, htx.symm.trans (affineCombination_univ_eq_sum_smul _ ht1)⟩

private theorem isClosed_simplex (s : Affine.Simplex ℝ E n) :
    IsClosed (convexHull ℝ (Set.range s.points)) :=
  (Set.finite_range s.points).isClosed_convexHull ℝ

/-- The closure of an `n`-simplex in a real normed space is the `n`-simplex itself. -/
theorem closure_convexHull_simplex (s : Affine.Simplex ℝ E n) :
    closure (convexHull ℝ (Set.range s.points)) = convexHull ℝ (Set.range s.points) :=
  (isClosed_simplex s).closure_eq

/-- A point `x` of a simplex lies in its boundary (`intrinsicFrontier`) iff at least one of its
barycentric coordinates is zero. -/
theorem mem_intrinsicFrontier_simplex_iff (s : Affine.Simplex ℝ E n)
    (x : convexHull ℝ (Set.range s.points)) :
    (x : E) ∈ intrinsicFrontier ℝ (convexHull ℝ (Set.range s.points)) ↔
      ∃ i, simplexBarycentricCoord s i x = 0 := by
  rw [← (isClosed_simplex s).sdiff_intrinsicInterior, Set.mem_sdiff,
    and_iff_right x.2, mem_intrinsicInterior_simplex_iff, not_forall]
  exact exists_congr fun i ↦ not_lt.trans
    ⟨fun h ↦ le_antisymm h (simplexBarycentricCoord_nonneg s i x), fun h ↦ h.le⟩

/-- The interior (open simplex) equals the closed simplex minus its boundary. -/
theorem intrinsicInterior_eq_sdiff_intrinsicFrontier (s : Affine.Simplex ℝ E n) :
    intrinsicInterior ℝ (convexHull ℝ (Set.range s.points)) =
      convexHull ℝ (Set.range s.points) \
        intrinsicFrontier ℝ (convexHull ℝ (Set.range s.points)) := by
  rw [← intrinsicClosure_sdiff_intrinsicFrontier,
    ((isClosed_simplex s).preimage continuous_subtype_val).intrinsicClosure]

/-- The interior of a `0`-simplex is the singleton `{s.points 0}`. -/
theorem intrinsicInterior_zero_simplex (s : Affine.Simplex ℝ E 0) :
    intrinsicInterior ℝ (convexHull ℝ (Set.range s.points)) = {s.points 0} := by
  rw [convexHull_zero_simplex, intrinsicInterior_singleton]

/-- A `0`-simplex has empty boundary. -/
theorem intrinsicFrontier_zero_simplex (s : Affine.Simplex ℝ E 0) :
    intrinsicFrontier ℝ (convexHull ℝ (Set.range s.points)) = ∅ := by
  rw [convexHull_zero_simplex, intrinsicFrontier_singleton]

/-- For positive dimension `[NeZero n]`, the boundary of an `n`-simplex is the union of all its
`(n - 1)`-faces obtained by omitting one vertex at a time. -/
theorem intrinsicFrontier_eq_iUnion_faceOpposite [NeZero n] (s : Affine.Simplex ℝ E n) :
    intrinsicFrontier ℝ (convexHull ℝ (Set.range s.points)) =
      ⋃ i : Fin (n + 1), convexHull ℝ (Set.range (s.faceOpposite i).points) := by
  rw [← (isClosed_simplex s).sdiff_intrinsicInterior, intrinsicInterior_eq_simplex_interior,
    s.convexHull_eq_closedInterior, s.closedInterior_sdiff_interior]
  simp_rw [(s.faceOpposite _).convexHull_eq_closedInterior]

/-- The interior of a `1`-simplex is the open line segment joining its two vertices. -/
theorem intrinsicInterior_one_simplex (s : Affine.Simplex ℝ E 1) :
    intrinsicInterior ℝ (convexHull ℝ (Set.range s.points)) =
      openSegment ℝ (s.points 0) (s.points 1) := by
  rw [intrinsicInterior_eq_simplex_interior, s.interior_eq_image_Ioo, openSegment_eq_image_lineMap]

/-- The boundary of a `1`-simplex is the two-point set of its endpoints. -/
theorem intrinsicFrontier_one_simplex (s : Affine.Simplex ℝ E 1) :
    intrinsicFrontier ℝ (convexHull ℝ (Set.range s.points)) = {s.points 0, s.points 1} := by
  rw [intrinsicFrontier_eq_iUnion_faceOpposite]; ext x
  simp only [Set.mem_iUnion, convexHull_zero_simplex, Set.mem_singleton_iff, Set.mem_insert_iff]
  rw [Fin.exists_fin_two, s.faceOpposite_point_eq_point_one 0,
    s.faceOpposite_point_eq_point_zero 0, or_comm]

/-- Open-face carrier partition: every point `x` of an `n`-simplex lies in the open simplex of a
unique nonempty face, spanned by the vertices where `x` has strictly positive barycentric weight. -/
theorem existsUnique_face_mem_intrinsicInterior (s : Affine.Simplex ℝ E n) {x : E}
    (hx : x ∈ convexHull ℝ (Set.range s.points)) :
    ∃! fs : Finset (Fin (n + 1)), fs.Nonempty ∧
      x ∈ intrinsicInterior ℝ (convexHull ℝ (s.points '' (fs : Set (Fin (n + 1))))) := by
  let x' : convexHull ℝ (Set.range s.points) := ⟨x, hx⟩
  let t : Fin (n + 1) → ℝ := fun i ↦ simplexBarycentricCoord s i x'
  let fs : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ 0 < t i
  have ht_out : ∀ i, i ∉ fs → t i = 0 := fun i hi ↦
    le_antisymm (not_lt.mp fun hp ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩))
      (simplexBarycentricCoord_nonneg s i x')
  have hfs_ne : fs.Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hsum : ∑ i, t i = 1 := sum_simplexBarycentricCoord s x'
    have hzero : ∀ i, t i = 0 := fun i ↦ ht_out i (by simp [hne])
    simp [hzero] at hsum
  have hcard : #fs = (#fs - 1) + 1 := (Nat.sub_add_cancel hfs_ne.card_pos).symm
  refine ⟨fs, ⟨hfs_ne, ?_⟩, ?_⟩
  · rw [← s.range_face_points hcard, mem_intrinsicInterior_convexHull_simplex_iff]
    let e := fs.orderEmbOfFin hcard
    refine ⟨fun j ↦ t (e j), ?_,
      fun j ↦ (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem fs hcard j)).2, ?_⟩
    · rw [Fintype.sum_of_injective e e.injective (fun j ↦ t (e j)) t
        (fun i hi ↦ ht_out i (by rwa [← Finset.mem_coe, ← fs.range_orderEmbOfFin hcard]))
        (fun _ ↦ rfl)]
      exact sum_simplexBarycentricCoord s x'
    · symm
      rw [Fintype.sum_of_injective e e.injective (fun j ↦ t (e j) • (s.face hcard).points j)
        (fun i ↦ t i • s.points i) (fun i hi ↦ by
          have hi' : i ∉ fs := by rwa [← Finset.mem_coe, ← fs.range_orderEmbOfFin hcard]
          simp [ht_out i hi']) (fun _ ↦ rfl)]
      exact sum_simplexBarycentricCoord_smul s x'
  · rintro fs' ⟨hfs'_ne, hx'⟩
    have hcard' : #fs' = (#fs' - 1) + 1 := (Nat.sub_add_cancel hfs'_ne.card_pos).symm
    rw [← s.range_face_points hcard', mem_intrinsicInterior_convexHull_simplex_iff] at hx'
    obtain ⟨w', hw'1, hw'pos, hw'x⟩ := hx'
    let e' := fs'.orderEmbOfFin hcard'
    let v : Fin (n + 1) → ℝ := fun i ↦ ∑ j, if e' j = i then w' j else 0
    have hv1 : ∑ i, v i = 1 := by simp_rw [v]; rw [Finset.sum_comm]; simp [hw'1]
    have hvx : ∑ i, v i • s.points i = (x' : E) := by
      simp_rw [v, Finset.sum_smul]; rw [Finset.sum_comm]
      simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact hw'x.symm
    have hvt : ∀ i, v i = t i := fun i ↦ eq_simplexBarycentricCoord_of_sum_eq_one hv1 hvx i
    ext i; simp only [fs, Finset.mem_filter, Finset.mem_univ, true_and, ← hvt i]
    refine ⟨fun hi ↦ ?_, fun hvpos ↦ ?_⟩
    · obtain ⟨j, rfl⟩ : i ∈ Set.range e' := by rwa [Finset.range_orderEmbOfFin fs' hcard']
      have hvj : v (e' j) = w' j := by simp [v, e'.injective.eq_iff]
      exact hvj ▸ hw'pos j
    · by_contra hi
      have h0 : v i = 0 := Finset.sum_eq_zero fun j _ ↦
        ite_eq_right_iff.mpr fun heq ↦ (hi (heq ▸ Finset.orderEmbOfFin_mem fs' hcard' j)).elim
      linarith

end Normed

/-! ### Worked coordinate example in Euclidean `2`-space -/

section ConcreteExample

/-- Concrete `2`-simplex in `ℝ²` with vertices `a₀ = (0, 0)`, `a₁ = (2, 0)`, `a₂ = (0, 2)`. -/
noncomputable def exampleTriangle : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 where
  points := ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![0, 2]]
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3), Fintype.linearIndependent_iff]
    intro g hg j
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    rw [huniv, Finset.sum_pair (by decide)] at hg
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hg
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hg
    simp only [vsub_eq_sub, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_zero,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at h0 h1
    rcases j with ⟨j, hj⟩
    fin_cases j
    · exact absurd rfl hj
    · norm_num at h0; exact h0
    · norm_num at h1; exact h1

/-- The point `x = (1, 1)` belongs to `exampleTriangle`. -/
theorem exampleTriangle_point_mem :
    WithLp.toLp 2 ![(1 : ℝ), 1] ∈ convexHull ℝ (Set.range exampleTriangle.points) := by
  rw [mem_convexHull_simplex_iff]
  refine ⟨![0, 1 / 2, 1 / 2], by rw [Fin.sum_univ_three]; norm_num,
    fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  rw [Fin.sum_univ_three]; ext k; fin_cases k <;> simp [exampleTriangle]

/-- Barycentric coordinates of `(1, 1)` in `exampleTriangle` are `(0, 1/2, 1/2)`. -/
theorem exampleTriangle_barycentricCoord (i : Fin 3) :
    simplexBarycentricCoord exampleTriangle i ⟨WithLp.toLp 2 ![1, 1], exampleTriangle_point_mem⟩ =
      ![0, 1 / 2, 1 / 2] i := by
  symm
  refine eq_simplexBarycentricCoord_of_sum_eq_one (by rw [Fin.sum_univ_three]; norm_num) ?_ i
  rw [Fin.sum_univ_three]; ext k; fin_cases k <;> simp [exampleTriangle]

end ConcreteExample

/-! ### Conical construction of an `n`-simplex over an opposite `(n - 1)`-face -/

section ConicalConstruction
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} [NeZero n]

private theorem faceOpposite_zero_point_eq_succ (s : Affine.Simplex ℝ E n)
    (j : Fin (n - 1 + 1)) :
    (s.faceOpposite 0).points j =
      s.points (Fin.cast (Nat.sub_one_add_one (NeZero.ne n)) j).succ := by
  simpa using s.faceOpposite_point_eq_point_succAbove 0 j

private theorem simplexBarycentricCoord_zero_of_mem_faceOpposite (s : Affine.Simplex ℝ E n)
    {y : E} (hy : y ∈ convexHull ℝ (Set.range (s.faceOpposite 0).points)) :
    simplexBarycentricCoord s 0 ⟨y, convexHull_face_subset s _ hy⟩ = 0 := by
  let y' : convexHull ℝ (Set.range s.points) := ⟨y, convexHull_face_subset s _ hy⟩
  have hw := sum_simplexBarycentricCoord s y'
  refine (s.affineCombination_mem_affineSpan_faceOpposite_iff hw).mp ?_
  rw [affineCombination_univ_eq_sum_smul s.points hw, sum_simplexBarycentricCoord_smul]
  exact convexHull_subset_affineSpan _ hy

/-- Conical construction of an `n`-simplex (`n ≥ 1`): `σ_n` equals the union of all closed line
segments joining `s.points 0` to points of the opposite `(n - 1)`-face `s.faceOpposite 0`. -/
theorem convexHull_eq_biUnion_segment_faceOpposite (s : Affine.Simplex ℝ E n) :
    convexHull ℝ (Set.range s.points) =
      ⋃ y ∈ convexHull ℝ (Set.range (s.faceOpposite 0).points), segment ℝ (s.points 0) y := by
  have hr : Set.range s.points = insert (s.points 0) (Set.range (s.faceOpposite 0).points) := by
    ext x
    simp only [s.range_faceOpposite_points 0, Set.mem_range, Set.mem_insert_iff, Set.mem_image,
      Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨w, hw⟩ ↦ by
      rcases eq_or_ne w 0 with rfl | h0; exacts [.inl hw.symm, .inr ⟨w, h0, hw⟩],
      by rintro (rfl | ⟨w, -, rfl⟩); exacts [⟨0, rfl⟩, ⟨w, rfl⟩]⟩
  rw [hr, convexHull_insert (Set.range_nonempty _), convexJoin_singleton_left]

/-- In the conical construction of an `n`-simplex, two segments from `s.points 0` to distinct
points `y₁ ≠ y₂` of the opposite `(n - 1)`-face intersect solely at `s.points 0`. -/
theorem segment_faceOpposite_inter_eq_singleton (s : Affine.Simplex ℝ E n) {y₁ y₂ : E}
    (hy₁ : y₁ ∈ convexHull ℝ (Set.range (s.faceOpposite 0).points))
    (hy₂ : y₂ ∈ convexHull ℝ (Set.range (s.faceOpposite 0).points)) (hne : y₁ ≠ y₂) :
    segment ℝ (s.points 0) y₁ ∩ segment ℝ (s.points 0) y₂ = {s.points 0} := by
  refine Set.Subset.antisymm (fun x ⟨hx₁, hx₂⟩ ↦ ?_)
    (Set.singleton_subset_iff.mpr ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩)
  obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩ := hx₁
  obtain ⟨a₂, b₂, -, -, hab₂, heq⟩ := hx₂
  have hx_mem : a₁ • s.points 0 + b₁ • y₁ ∈ convexHull ℝ (Set.range s.points) :=
    (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (Set.mem_range_self 0))
      (convexHull_face_subset s _ hy₁) ⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩
  let x' : convexHull ℝ (Set.range s.points) := ⟨a₁ • s.points 0 + b₁ • y₁, hx_mem⟩
  have hcoord : ∀ (a b : ℝ) (y' : convexHull ℝ (Set.range s.points)),
      a + b = 1 → simplexBarycentricCoord s 0 y' = 0 →
      a • s.points 0 + b • (y' : E) = (x' : E) → a = simplexBarycentricCoord s 0 x' := by
    intro a b y' hab hy0 hxy
    let w : Fin (n + 1) → ℝ := fun k ↦
      a * (if k = 0 then 1 else 0) + b * simplexBarycentricCoord s k y'
    have hw : ∑ k, w k = 1 := by simp_rw [w, Finset.sum_add_distrib, ← Finset.mul_sum]; simp [hab]
    have hwx : ∑ k, w k • s.points k = (x' : E) := by
      simp_rw [w, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]; simp [hxy]
    simpa [w, hy0] using eq_simplexBarycentricCoord_of_sum_eq_one hw hwx 0
  have ha₁_eq := hcoord a₁ b₁ ⟨y₁, convexHull_face_subset s _ hy₁⟩ hab₁
    (simplexBarycentricCoord_zero_of_mem_faceOpposite s hy₁) rfl
  have ha₂_eq := hcoord a₂ b₂ ⟨y₂, convexHull_face_subset s _ hy₂⟩ hab₂
    (simplexBarycentricCoord_zero_of_mem_faceOpposite s hy₂) heq
  have ha : a₁ = a₂ := ha₁_eq.trans ha₂_eq.symm
  have hb : b₁ = b₂ := by linarith
  by_cases hb0 : b₁ = 0
  · have ha1 : a₁ = 1 := by linarith
    simp [hb0, ha1]
  · subst ha hb
    exact absurd ((smul_right_inj hb0).mp (add_left_cancel heq.symm)) hne

end ConicalConstruction

/-! ### Convexity, convex-intersection, and spanning-set uniqueness -/

section ConvexityAndUniqueness
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n m : ℕ}

/-- Every `n`-simplex is a convex subset of the ambient vector space. -/
theorem convex_simplex (s : Affine.Simplex ℝ E n) :
    Convex ℝ (convexHull ℝ (Set.range s.points)) :=
  convex_convexHull ℝ (Set.range s.points)

/-- An `n`-simplex equals the intersection of all convex sets in the ambient space containing its
vertices. -/
theorem simplex_eq_sInter_convex (s : Affine.Simplex ℝ E n) :
    convexHull ℝ (Set.range s.points) =
      ⋂ (C : Set E) (_ : Convex ℝ C ∧ Set.range s.points ⊆ C), C := by
  ext x; rw [mem_convexHull_iff]; simp only [Set.mem_iInter, and_imp]
  exact ⟨fun h C hC hsub ↦ h C hsub hC, fun h C hsub hC ↦ h C hC hsub⟩

private theorem subset_of_affineIndependent_convexHull_eq {A B : Set E} (hBf : B.Finite)
    (hAi : AffineIndependent ℝ ((↑) : A → E)) (hconv : convexHull ℝ A = convexHull ℝ B) :
    A ⊆ B := by
  intro a ha; by_contra haB
  have hext : IsExtreme ℝ (convexHull ℝ A) {a} := by
    simpa using hAi.isExtreme_convexHull ({⟨a, ha⟩} : Set A)
  have hsub := hext.convexHull_inter_subset (s := (hBf.toFinset : Set E))
    (by rw [hBf.coe_toFinset, hconv])
  have ha_mem : a ∈ convexHull ℝ (hBf.toFinset : Set E) ∩ {a} := by
    rw [hBf.coe_toFinset, ← hconv]; exact ⟨subset_convexHull ℝ A ha, Set.mem_singleton a⟩
  have hempty : (hBf.toFinset : Set E) ∩ {a} = ∅ := by
    rw [hBf.coe_toFinset]; ext z
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
      not_and]
    rintro hz rfl; exact haB hz
  have hmem := hsub ha_mem
  rw [hempty, convexHull_empty] at hmem; exact hmem

/-- Any two finite geometrically (affinely) independent sets spanning the same convex hull are
identical. -/
theorem eq_of_affineIndependent_convexHull_eq {A B : Set E} (hAf : A.Finite) (hBf : B.Finite)
    (hAi : AffineIndependent ℝ ((↑) : A → E)) (hBi : AffineIndependent ℝ ((↑) : B → E))
    (hconv : convexHull ℝ A = convexHull ℝ B) : A = B :=
  Set.Subset.antisymm (subset_of_affineIndependent_convexHull_eq hBf hAi hconv)
    (subset_of_affineIndependent_convexHull_eq hAf hBi hconv.symm)

/-- Uniqueness of the geometrically independent vertex set spanning a simplex: if two simplices `s`
and `t` have the same convex hull, they have the exact same vertex set and dimension. -/
theorem simplex_spanning_set_unique (s : Affine.Simplex ℝ E n) (t : Affine.Simplex ℝ E m)
    (h : convexHull ℝ (Set.range s.points) = convexHull ℝ (Set.range t.points)) :
    Set.range s.points = Set.range t.points ∧ n = m := by
  have hrange : Set.range s.points = Set.range t.points :=
    eq_of_affineIndependent_convexHull_eq (Set.finite_range s.points) (Set.finite_range t.points)
      (s.independent.range (k := ℝ)) (t.independent.range (k := ℝ)) h
  have hcard := congrArg Set.ncard hrange
  rw [ncard_simplex_vertices, ncard_simplex_vertices] at hcard
  exact ⟨hrange, by omega⟩

end ConvexityAndUniqueness

/-! ### Compactness and properties of the interior of a simplex -/

section CompactnessAndInteriorProperties
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- Every `n`-simplex in a real normed space is compact. -/
theorem isCompact_simplex (s : Affine.Simplex ℝ E n) :
    IsCompact (convexHull ℝ (Set.range s.points)) :=
  (Set.finite_range s.points).isCompact_convexHull ℝ

/-- The interior (open simplex) of an `n`-simplex is convex. -/
theorem convex_intrinsicInterior_simplex (s : Affine.Simplex ℝ E n) :
    Convex ℝ (intrinsicInterior ℝ (convexHull ℝ (Set.range s.points))) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨t, ht1, htpos, rfl⟩ := (mem_intrinsicInterior_convexHull_simplex_iff s x).mp hx
  obtain ⟨u, hu1, hupos, rfl⟩ := (mem_intrinsicInterior_convexHull_simplex_iff s y).mp hy
  rw [mem_intrinsicInterior_convexHull_simplex_iff]
  refine ⟨fun i ↦ a * t i + b * u i, ?_, fun i ↦ ?_, ?_⟩
  · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ht1, hu1]; linarith
  · rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa using hupos i
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (htpos i)) (mul_nonneg hb (hupos i).le)
  · simp_rw [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]

/-- The interior (open simplex) of an `n`-simplex is open in the affine plane spanned by its
vertices. -/
theorem isOpen_intrinsicInterior_in_affineSpan (s : Affine.Simplex ℝ E n) :
    IsOpen ((Subtype.val : affineSpan ℝ (Set.range s.points) → E) ⁻¹'
      intrinsicInterior ℝ (convexHull ℝ (Set.range s.points))) := by
  obtain ⟨f, hf, -, -⟩ := s.independent.exists_continuousAffineMap_apply_affineCombination
  have hpre : ((Subtype.val : affineSpan ℝ (Set.range s.points) → E) ⁻¹'
      intrinsicInterior ℝ (convexHull ℝ (Set.range s.points))) =
      ⋂ i : Fin (n + 1), {y : affineSpan ℝ (Set.range s.points) | 0 < f i (y : E)} := by
    ext y
    simp only [Set.mem_preimage, s.independent.mem_intrinsicInterior_convexHull_iff, Set.mem_iInter]
    refine ⟨fun ⟨w, hw0, hw1, hwy⟩ i ↦ ?_, fun hpos ↦ ?_⟩
    · change 0 < f i (y : E); rw [← hwy, hf w hw1 i]; exact hw0 i
    · obtain ⟨w, hw1, hwy⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype y.2
      refine ⟨w, fun i ↦ ?_, hw1, hwy.symm⟩
      have hi : 0 < f i (y : E) := hpos i
      rwa [hwy, hf w hw1 i] at hi
  rw [hpre]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const ((f i).continuous.comp continuous_subtype_val)

/-- The closure of the interior (open simplex) of an `n`-simplex equals the `n`-simplex itself. -/
theorem closure_intrinsicInterior_simplex (s : Affine.Simplex ℝ E n) :
    closure (intrinsicInterior ℝ (convexHull ℝ (Set.range s.points))) =
      convexHull ℝ (Set.range s.points) := by
  refine Set.Subset.antisymm
    ((closure_mono intrinsicInterior_subset).trans (closure_convexHull_simplex s).le) fun x hx ↦ ?_
  have hc := s.independent.centroid_mem_intrinsicInterior_convexHull
  have hseg :=
    (convex_simplex s).openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hc (subset_intrinsicClosure hx)
  exact closure_mono hseg (segment_subset_closure_openSegment (right_mem_segment ℝ _ _))

/-- For positive dimension `[NeZero n]`, the interior of an `n`-simplex equals the union of all
open line segments joining `s.points 0` to points in the interior of `s.faceOpposite 0`. -/
theorem intrinsicInterior_eq_biUnion_openSegment_faceOpposite [NeZero n]
    (s : Affine.Simplex ℝ E n) :
    intrinsicInterior ℝ (convexHull ℝ (Set.range s.points)) =
      ⋃ y ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range (s.faceOpposite 0).points)),
        openSegment ℝ (s.points 0) y := by
  let e : Fin (n - 1 + 1) ≃ Fin n := (Fin.castOrderIso (Nat.sub_one_add_one (NeZero.ne n))).toEquiv
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.iUnion₂_subset fun y hy x hx ↦ ?_)
  · obtain ⟨t, ht1, htpos, rfl⟩ := (mem_intrinsicInterior_convexHull_simplex_iff s x).mp hx
    have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := by
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n); exact Finset.univ_nonempty
    let b : ℝ := ∑ m : Fin n, t m.succ
    have hb_pos : 0 < b := Finset.sum_pos (fun m _ ↦ htpos m.succ) hne_fin
    have hab : t 0 + b = 1 := by simpa [b] using (Fin.sum_univ_succ t).symm.trans ht1
    let u : Fin (n - 1 + 1) → ℝ := fun j ↦ t (e j).succ / b
    have hu1 : ∑ j, u j = 1 := by
      simp_rw [u, ← Finset.sum_div]; rw [Equiv.sum_comp e fun m ↦ t m.succ, div_self hb_pos.ne']
    let y : E := ∑ j, u j • (s.faceOpposite 0).points j
    have hy : y ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range (s.faceOpposite 0).points)) :=
      (mem_intrinsicInterior_convexHull_simplex_iff (s.faceOpposite 0) y).mpr
        ⟨u, hu1, fun _ ↦ div_pos (htpos _) hb_pos, rfl⟩
    refine Set.mem_iUnion₂.mpr ⟨y, hy, ⟨t 0, b, htpos 0, hb_pos, hab, ?_⟩⟩
    rw [Fin.sum_univ_succ]; congr 1
    simp_rw [y, Finset.smul_sum, smul_smul, u, faceOpposite_zero_point_eq_succ,
      mul_div_cancel₀ _ hb_pos.ne']
    exact Equiv.sum_comp e fun m ↦ t m.succ • s.points m.succ
  · obtain ⟨u, hu1, hupos, rfl⟩ :=
      (mem_intrinsicInterior_convexHull_simplex_iff (s.faceOpposite 0) y).mp hy
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
    rw [mem_intrinsicInterior_convexHull_simplex_iff]
    refine ⟨Fin.cases a (fun m : Fin n ↦ b * u (e.symm m)), ?_,
      fun k ↦ Fin.cases ha (fun m ↦ mul_pos hb (hupos (e.symm m))) k, ?_⟩
    · rw [Fin.sum_univ_succ, Fin.cases_zero]; simp_rw [Fin.cases_succ, ← Finset.mul_sum]
      rw [Equiv.sum_comp e.symm u, hu1, mul_one, hab]
    · symm; rw [Fin.sum_univ_succ]; dsimp only; rw [Fin.cases_zero]; simp_rw [Fin.cases_succ]
      congr 1; simp_rw [Finset.smul_sum, smul_smul, faceOpposite_zero_point_eq_succ]
      convert Equiv.sum_comp e.symm
        (fun j : Fin (n - 1 + 1) ↦ (b * u j) • s.points (e j).succ) using 2 with m
      · rw [Equiv.apply_symm_apply]
      · rfl

end CompactnessAndInteriorProperties

end Papers.arxiv_2512_01323
