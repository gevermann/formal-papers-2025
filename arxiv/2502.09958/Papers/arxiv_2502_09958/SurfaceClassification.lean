module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Prishlyak, "Algorithms and
   topological invariants for dynamic systems. III. Algorithms for Recognition and
   Classification of 2-Dimensional Surfaces", arXiv:2502.09958 (v1),
   https://arxiv.org/abs/2502.09958v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import PaperLib.Combinatorics.SurfaceEmbedding.SphereOrientability
public import PaperLib.Combinatorics.SurfaceEmbedding.SurfaceGenus
public import PaperLib.Topology.Surface.SphereRecognition
public import Papers.arxiv_2502_09958.BoundaryCapping
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic

/-!
# Genus, Topological Type of Surfaces, and 3-Dimensional Simplicial Algorithms

This module formalizes Sections 4 and 5 of Alexandr Prishlyak, *"Algorithms and topological
invariants for dynamic systems. III. Algorithms for Recognition and Classification of 2-Dimensional
Surfaces"* (`arXiv:2502.09958v1`, `atids3.tex:210-279`):

## Main declarations

1. **Genus with boundary and topological type (`atids3.tex:210-245`)**:
   - `surfaceEulerWithBoundary_bound`: `χ(S) + b ≤ 2`.
   - `genusWithBoundary`: `g = (2 - χ(S) - b) / 2` in the orientable case and `g = 2 - χ(S) - b`
     in the non-orientable case, recovering `2g = 2 - χ(S) - b` and `g = 2 - χ(S) - b`.
   - `SurfaceTopologicalType`, `surfaceTopologicalType`.
2. **`2`-sphere and `2`-disk recognition (`atids3.tex:247-258`)**:
   - `sphereRecognition_polygonal`: a connected locally planar polygonal `2`-complex has `χ = 2`
     iff it is closed, orientable, and of genus `0`.
   - `nonempty_homeomorph_sphere_two_iff_oriented_genus_zero`: topological `2`-sphere recognition.
   - `diskRecognition_polygonal_boundary_cap`, `diskRecognition_polygonal_iff`: a connected locally
     planar polygonal `2`-complex with nonempty boundary has `χ = 1` iff it is orientable of genus
     `0` with `1` boundary component (so capping yields a closed `2`-complex with `χ = 2`).
3. **Algorithms for `3`-dimensional simplicial complexes (`atids3.tex:265-279`)**:
   - `simplicial3DVertexLink` (aliasing `PreAbstractSimplicialComplex.link`),
     `IsSimplicial2SphereLink`, `IsSimplicial2DiskLink`, `IsLocallyEuclidean3DAtVertex` (reducing
     local `3`-manifold checks to the Section 4 `2`-sphere / `2`-disk criteria on vertex links).
   - `IsSimplicial3DBoundaryTriangle` (`2`-simplices incident to a single `3`-simplex).
   - `OrientedTetrahedron`, `AreTetrahedraConsistent`, `IsSimplicial3DOrientable` (orientation
     propagation across shared `2`-faces).
   - Positive models: `simplex3` (`Δ³`, with `2`-disk links, all `4` boundary triangles, and
     orientability) and `sphere3Boundary` (`∂Δ⁴ ≅ S³`, with `2`-sphere links, empty boundary, and
     alternating orientability).
   - Negative soundness witnesses: `not_isLocallyEuclidean3DAtVertex_isolated` (isolated vertex
     with empty link), and `triangulatedCylinder6` / `coneOverCylinder` (locally planar connected
     cylinder link with `χ = 0`, rejected by the Euler characteristic criterion).

## Source correspondence

* `atids3.tex`, Sections 4–5:
  - Genus formulas (`atids3.tex:218-232`): `surfaceEulerWithBoundary_bound`, `genusWithBoundary`,
    `two_mul_genusWithBoundary_of_isOrientable`, `genusWithBoundary_of_not_isOrientable`,
    `genusWithBoundary_eq_genus_of_isClosed`.
  - Section 4 Theorem (`atids3.tex:247-248`): `sphereRecognition_polygonal`,
    `nonempty_homeomorph_sphere_two_iff_oriented_genus_zero`.
  - Section 4 Corollary (`atids3.tex:253`): `diskRecognition_polygonal_boundary_cap`,
    `diskRecognition_polygonal_iff`.
  - Section 5 higher-dimensional algorithms (`atids3.tex:265-273`): `simplicial3DVertexLink`,
    `IsSimplicial2SphereLink`, `IsSimplicial2DiskLink`, `IsLocallyEuclidean3DAtVertex`,
    `IsSimplicial3DBoundaryTriangle`, `OrientedTetrahedron`, `AreTetrahedraConsistent`,
    `IsSimplicial3DOrientable`, `simplex3`, `simplex3_link_isSimplicial2DiskLink`,
    `simplex3_isLocallyEuclidean3DAtVertex`, `simplex3_boundary_triangle`,
    `simplex3_isSimplicial3DOrientable`, `sphere3Boundary`,
    `sphere3Boundary_link_isSimplicial2SphereLink`,
    `sphere3Boundary_isLocallyEuclidean3DAtVertex`, `sphere3Boundary_no_boundary_triangle`,
    `sphere3Boundary_isSimplicial3DOrientable`, `not_isLocallyEuclidean3DAtVertex_isolated`,
    `triangulatedCylinder6`, `triangulatedCylinder6_connected_and_locallyPlanar2D`,
    `coneOverCylinder`, `coneOverCylinder_link_eulerChar`,
    `not_isLocallyEuclidean3DAtVertex_coneOverCylinder`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_09958

open TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel

/-! ### 1. Genus with Boundary, Topological Type, and `2`-Sphere / `2`-Disk Recognition
(`atids3.tex:210-258`) -/

section GenusAndRecognition

variable (S : SurfaceModel)

/-- **Euler-boundary inequality (`atids3.tex:226-231`)**: For every polygonal surface model `S`
with `b` boundary components, `χ(S) + b ≤ 2`. -/
theorem surfaceEulerWithBoundary_bound :
    S.eulerChar + (boundaryComponentCount S : ℤ) ≤ 2 := by
  rw [← capBoundary_eulerChar S]
  exact (capBoundary S).eulerChar_le_two (capBoundary_isClosed S)

/-- **Genus of a compact connected surface with boundary (`atids3.tex:228, 231`)**:
- `g = (2 - χ(S) - b) / 2` when `S` is orientable,
- `g = 2 - χ(S) - b` when `S` is non-orientable. -/
noncomputable def genusWithBoundary : ℕ :=
  @ite _ S.IsOrientable (Classical.propDecidable _)
    ((2 - S.eulerChar - (boundaryComponentCount S : ℤ)).toNat / 2)
    (2 - S.eulerChar - (boundaryComponentCount S : ℤ)).toNat

/-- **Orientable genus-Euler-boundary identity (`atids3.tex:228`)**:
For an orientable surface model `S` with `b` boundary components, `2g = 2 - χ(S) - b`. -/
theorem two_mul_genusWithBoundary_of_isOrientable (ho : S.IsOrientable) :
    2 * (genusWithBoundary S : ℤ) = 2 - S.eulerChar - (boundaryComponentCount S : ℤ) := by
  have ho_cap : (capBoundary S).IsOrientable := (capBoundary_isOrientable_iff S).mpr ho
  have heven := IsOrientable.even_eulerChar (capBoundary S) (capBoundary_isClosed S) ho_cap
  have hle := (capBoundary S).eulerChar_le_two (capBoundary_isClosed S)
  rw [capBoundary_eulerChar S] at heven hle
  obtain ⟨k, hk⟩ := heven
  rw [genusWithBoundary, ite_eq_left ho]
  omega

/-- **Non-orientable genus-Euler-boundary identity (`atids3.tex:231`)**:
For a non-orientable surface model `S` with `b` boundary components, `g = 2 - χ(S) - b`. -/
theorem genusWithBoundary_of_not_isOrientable (hno : ¬ S.IsOrientable) :
    (genusWithBoundary S : ℤ) = 2 - S.eulerChar - (boundaryComponentCount S : ℤ) := by
  have hle := surfaceEulerWithBoundary_bound S
  rw [genusWithBoundary, ite_eq_right hno]
  omega

/-- On a closed polygonal surface model (`b = 0`), `genusWithBoundary S` agrees with the closed
combinatorial genus `S.genus` (`atids3.tex:220, 224`). -/
theorem genusWithBoundary_eq_genus_of_isClosed (hS : S.IsClosed) :
    genusWithBoundary S = S.genus := by
  rw [genusWithBoundary, genus_def, boundaryComponentCount_eq_zero_of_isClosed hS]
  simp

/-- **Complete topological invariant triplet (`atids3.tex:245`)**:
`(isOrientable, genus, boundaryComponents)` of a compact connected surface. -/
structure SurfaceTopologicalType where
  /-- `true` if the surface is orientable, `false` if non-orientable. -/
  isOrientable : Bool
  /-- Genus `g` of the surface. -/
  genus : ℕ
  /-- Number `b` of boundary components. -/
  boundaryComponents : ℕ
  deriving DecidableEq, Repr

/-- The topological type triplet `(orientability, genus, boundaryComponents)` computed by the
Section 4 classification algorithm (`atids3.tex:234-245`). -/
noncomputable def surfaceTopologicalType : SurfaceTopologicalType where
  isOrientable := @decide S.IsOrientable (Classical.propDecidable _)
  genus := genusWithBoundary S
  boundaryComponents := boundaryComponentCount S

/-- **Section 4 Sphere Recognition Theorem (`atids3.tex:247`)**:
A connected, locally planar polygonal `2`-complex `S` has `χ(S) = 2` if and only if it is closed,
orientable, and of genus `0` (so its topological type is the combinatorial `2`-sphere). -/
theorem sphereRecognition_polygonal :
    S.eulerChar = 2 ↔ S.IsClosed ∧ S.IsOrientable ∧ genusWithBoundary S = 0 := by
  constructor
  · intro hχ
    have hbound := surfaceEulerWithBoundary_bound S
    have hb0 : boundaryComponentCount S = 0 := by omega
    have hS : S.IsClosed := by
      rw [isClosed_iff]
      by_contra hne
      have hpos := one_le_boundaryComponentCount_of_nonempty
        (Set.nonempty_iff_ne_empty.mpr hne)
      omega
    have ho : S.IsOrientable := isOrientable_of_eulerChar_eq_two S hS hχ
    have hg := two_mul_genusWithBoundary_of_isOrientable S ho
    exact ⟨hS, ho, by omega⟩
  · rintro ⟨hS, ho, hg0⟩
    have hb0 := boundaryComponentCount_eq_zero_of_isClosed hS
    have hg := two_mul_genusWithBoundary_of_isOrientable S ho
    omega

/-- **Topological `2`-Sphere Recognition (`atids3.tex:247`)**:
A compact connected Hausdorff topological `2`-manifold `M` is homeomorphic to `S²` if and only if
it is orientable and has genus `0` (`χ(M) = 2`). -/
theorem nonempty_homeomorph_sphere_two_iff_oriented_genus_zero
    {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    (hE : Module.finrank ℝ E = 2) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↔
      Nonempty (TauCeti.HomologicalOrientation M E 2) ∧ TauCeti.surfaceGenus M = 0 :=
  TopologicalSpace.nonempty_homeomorph_sphere_two_iff_oriented_surfaceGenus_eq_zero hE

/-- **Section 4 `2`-Disk Recognition Corollary (`atids3.tex:253`)**:
For a connected, locally planar polygonal `2`-complex `S` with nonempty boundary (`b ≥ 1`):
if `χ(S) = 1`, then `S` has `1` boundary component (`b = 1`) and capping that boundary circle
with a `2`-disk produces a closed `2`-complex with Euler characteristic `2`. -/
theorem diskRecognition_polygonal_boundary_cap (hb : S.boundaryDarts.Nonempty)
    (hχ : S.eulerChar = 1) :
    boundaryComponentCount S = 1 ∧ (capBoundary S).eulerChar = 2 := by
  have hb_pos : 1 ≤ boundaryComponentCount S := one_le_boundaryComponentCount_of_nonempty hb
  have hbound := surfaceEulerWithBoundary_bound S
  have hb1 : boundaryComponentCount S = 1 := by omega
  refine ⟨hb1, ?_⟩
  rw [capBoundary_eulerChar S, hχ, hb1]
  norm_num

/-- **Section 4 `2`-Disk Recognition Characterization (`atids3.tex:253`)**:
A connected, locally planar polygonal `2`-complex `S` with nonempty boundary has `χ(S) = 1` if and
only if it is orientable of genus `0` with `1` boundary component (the combinatorial `2`-disk). -/
theorem diskRecognition_polygonal_iff (hb : S.boundaryDarts.Nonempty) :
    S.eulerChar = 1 ↔
      S.IsOrientable ∧ genusWithBoundary S = 0 ∧ boundaryComponentCount S = 1 := by
  constructor
  · intro hχ
    obtain ⟨hb1, hcapχ⟩ := diskRecognition_polygonal_boundary_cap S hb hχ
    have ho_cap : (capBoundary S).IsOrientable :=
      isOrientable_of_eulerChar_eq_two (capBoundary S) (capBoundary_isClosed S) hcapχ
    have ho : S.IsOrientable := (capBoundary_isOrientable_iff S).mp ho_cap
    have hg := two_mul_genusWithBoundary_of_isOrientable S ho
    exact ⟨ho, by omega, hb1⟩
  · rintro ⟨ho, hg0, hb1⟩
    have hg := two_mul_genusWithBoundary_of_isOrientable S ho
    omega

end GenusAndRecognition

/-! ### 2. Algorithms for `3`-Dimensional Simplicial Complexes (`atids3.tex:265-279`) -/

section HigherDimManifolds

variable {α : Type*} [DecidableEq α]

/-- **Section 5 Vertex Link of a `3`-Dimensional Simplicial Complex (`atids3.tex:267`)**:
Canonical simplicial link `K.link {v₀}` of a vertex `v₀` in `K`. -/
abbrev simplicial3DVertexLink (K : PreAbstractSimplicialComplex α) (v₀ : α) :
    PreAbstractSimplicialComplex α :=
  K.link {v₀}

/-- A finite 2D simplicial complex `L` satisfies the Section 4 combinatorial `2`-sphere
recognition criterion (`atids3.tex:247, 267`): connected, locally planar 2D, no boundary edges,
and `χ(L) = 2`. -/
def IsSimplicial2SphereLink (L : PreAbstractSimplicialComplex α) : Prop :=
  L.faces.Finite ∧ (activeOneSkeleton L).Connected ∧ IsLocallyPlanar2D L ∧
    (∀ e, ¬ IsBoundaryEdge L e) ∧ L.eulerChar = 2

/-- A finite 2D simplicial complex `L` satisfies the Section 4 combinatorial `2`-disk
recognition criterion (`atids3.tex:253, 267`): connected, locally planar 2D, nonempty boundary,
and `χ(L) = 1`. -/
def IsSimplicial2DiskLink (L : PreAbstractSimplicialComplex α) : Prop :=
  L.faces.Finite ∧ (activeOneSkeleton L).Connected ∧ IsLocallyPlanar2D L ∧
    (∃ e, IsBoundaryEdge L e) ∧ L.eulerChar = 1

/-- **Section 5 Local Euclidean Criterion at a `3`-Complex Vertex (`atids3.tex:267`)**:
A `3`-dimensional simplicial complex `K` is locally Euclidean at `v₀` iff its link
`K.link {v₀}` satisfies the Section 4 `2`-sphere or `2`-disk recognition criterion. -/
def IsLocallyEuclidean3DAtVertex (K : PreAbstractSimplicialComplex α) (v₀ : α) : Prop :=
  IsSimplicial2SphereLink (K.link {v₀}) ∨ IsSimplicial2DiskLink (K.link {v₀})

/-- The `3`-simplices (tetrahedra) of `K` incident to a `2`-simplex `t` (`atids3.tex:269`). -/
def incidentTetrahedra (K : PreAbstractSimplicialComplex α) (t : Finset α) : Set (Finset α) :=
  { τ ∈ K.faces | τ.card = 4 ∧ t ⊆ τ }

/-- **Section 5 Boundary of a `3`-Manifold (`atids3.tex:269`)**:
A `2`-simplex `t` (`t.card = 3`) lies on the boundary of a `3`-dimensional simplicial complex `K`
if it is a face of a unique `3`-simplex of `K`. -/
def IsSimplicial3DBoundaryTriangle (K : PreAbstractSimplicialComplex α) (t : Finset α) : Prop :=
  t ∈ K.faces ∧ t.card = 3 ∧ (incidentTetrahedra K t).ncard = 1

/-- An oriented `3`-simplex (tetrahedron) `[v₀, v₁, v₂, v₃]` (`atids3.tex:271`). -/
structure OrientedTetrahedron (α : Type*) where
  /-- Ordered `4`-tuple of distinct vertices `[v₀, v₁, v₂, v₃]`. -/
  vertices : Fin 4 → α
  /-- The four vertices are pairwise distinct. -/
  nodup : Function.Injective vertices

/-- Underlying `4`-element vertex set of an oriented tetrahedron. -/
def OrientedTetrahedron.support (T : OrientedTetrahedron α) : Finset α :=
  Finset.univ.image T.vertices

/-- The four induced oriented boundary `2`-faces of `[v₀, v₁, v₂, v₃]` with alternating signs
`+[v₁, v₂, v₃]`, `-[v₀, v₂, v₃] = [v₀, v₃, v₂]`, `+[v₀, v₁, v₃]`, `-[v₀, v₁, v₂] = [v₀, v₂, v₁]`. -/
def OrientedTetrahedron.boundaryFaces (T : OrientedTetrahedron α) : Fin 4 → OrientedTriangle α
  | 0 => ⟨T.vertices 1, T.vertices 2, T.vertices 3,
      ⟨fun h ↦ by have := T.nodup h; omega,
       fun h ↦ by have := T.nodup h; omega,
       fun h ↦ by have := T.nodup h; omega⟩⟩
  | 1 => ⟨T.vertices 0, T.vertices 3, T.vertices 2,
      ⟨fun h ↦ by have := T.nodup h; omega,
       fun h ↦ by have := T.nodup h; omega,
       fun h ↦ by have := T.nodup h; omega⟩⟩
  | 2 => ⟨T.vertices 0, T.vertices 1, T.vertices 3,
      ⟨fun h ↦ by have := T.nodup h; omega,
       fun h ↦ by have := T.nodup h; omega,
       fun h ↦ by have := T.nodup h; omega⟩⟩
  | 3 => ⟨T.vertices 0, T.vertices 2, T.vertices 1,
      ⟨fun h ↦ by have := T.nodup h; omega,
       fun h ↦ by have := T.nodup h; omega,
       fun h ↦ by have := T.nodup h; omega⟩⟩

/-- Two oriented `2`-triangles on the same `3` vertices have opposite cyclic orientations when
they induce opposite directed edges along their shared boundary (`atids3.tex:271`). -/
def AreTrianglesOpposite (F₁ F₂ : OrientedTriangle α) : Prop :=
  F₁.support = F₂.support →
    ∀ e ∈ F₁.directedEdges, (e.2, e.1) ∈ F₂.directedEdges

/-- **Section 5 Adjacent Tetrahedra Orientation Consistency (`atids3.tex:271`)**:
Two oriented `3`-simplices `T₁, T₂` sharing a `2`-face induce opposite orientations on that shared
`2`-face. -/
def AreTetrahedraConsistent (T₁ T₂ : OrientedTetrahedron α) : Prop :=
  ∀ i j : Fin 4, AreTrianglesOpposite (T₁.boundaryFaces i) (T₂.boundaryFaces j)

/-- **Section 5 `3`-Dimensional Simplicial Orientability (`atids3.tex:271`)**:
A `3`-dimensional simplicial complex `K` is orientable if its `3`-simplices admit pairwise
consistent orientations across all shared `2`-faces. -/
def IsSimplicial3DOrientable (K : PreAbstractSimplicialComplex α) : Prop :=
  ∃ T : { τ : Finset α // τ ∈ K.faces ∧ τ.card = 4 } → OrientedTetrahedron α,
    (∀ τ, (T τ).support = τ.1) ∧
    (∀ τ₁ τ₂, τ₁ ≠ τ₂ → AreTetrahedraConsistent (T τ₁) (T τ₂))

private lemma link_simplex_eq (V : Finset α) {v : α} (hv : v ∈ V) :
    (PreAbstractSimplicialComplex.simplex V).link {v} =
      PreAbstractSimplicialComplex.simplex (V.erase v) := by
  ext σ
  change σ ∈ (PreAbstractSimplicialComplex.simplex V).link {v} ↔
    σ ∈ PreAbstractSimplicialComplex.simplex (V.erase v)
  simp only [PreAbstractSimplicialComplex.mem_link_nonempty,
    PreAbstractSimplicialComplex.mem_simplex, Finset.disjoint_singleton_right]
  constructor
  · rintro ⟨hne, hvσ, _, hsub⟩
    refine ⟨hne, fun x hx ↦ Finset.mem_erase.mpr ⟨fun hxv ↦ hvσ (hxv ▸ hx), hsub ?_⟩⟩
    exact Finset.mem_union_left _ hx
  · rintro ⟨hne, hsub⟩
    have hvσ : v ∉ σ := fun h ↦ (Finset.mem_erase.mp (hsub h)).1 rfl
    refine ⟨hne, hvσ, hne.mono Finset.subset_union_left, ?_⟩
    intro x hx
    rcases Finset.mem_union.mp hx with hxσ | hxv
    · exact Finset.mem_of_mem_erase (hsub hxσ)
    · rw [Finset.mem_singleton.mp hxv]; exact hv

private lemma link_simplexBoundary_eq (V : Finset α) {v : α} (hv : v ∈ V) :
    (PreAbstractSimplicialComplex.simplexBoundary V).link {v} =
      PreAbstractSimplicialComplex.simplexBoundary (V.erase v) := by
  ext σ
  change σ ∈ (PreAbstractSimplicialComplex.simplexBoundary V).link {v} ↔
    σ ∈ PreAbstractSimplicialComplex.simplexBoundary (V.erase v)
  simp only [PreAbstractSimplicialComplex.mem_link_nonempty,
    PreAbstractSimplicialComplex.mem_simplexBoundary, Finset.disjoint_singleton_right]
  constructor
  · rintro ⟨hne, hvσ, _, hss⟩
    refine ⟨hne, Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦
      Finset.mem_erase.mpr ⟨fun hxv ↦ hvσ (hxv ▸ hx), hss.1 (Finset.mem_union_left _ hx)⟩, ?_⟩⟩
    intro heq
    apply hss.2
    have hV : σ ∪ {v} = V := by
      rw [heq]
      ext x
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      by_cases hxv : x = v
      · subst hxv; simp [hv]
      · simp [hxv]
    exact hV.symm.subset
  · rintro ⟨hne, hss⟩
    have hvσ : v ∉ σ := fun h ↦ (Finset.mem_erase.mp (hss.1 h)).1 rfl
    refine ⟨hne, hvσ, hne.mono Finset.subset_union_left, Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hxσ | hxv
      · exact Finset.mem_of_mem_erase (hss.1 hxσ)
      · rw [Finset.mem_singleton.mp hxv]; exact hv
    · intro heq
      apply hss.2
      have hσ : σ = V.erase v := by
        ext x
        simp only [Finset.mem_erase]
        constructor
        · intro hx
          exact ⟨fun hxv ↦ hvσ (hxv ▸ hx), heq ▸ Finset.mem_union_left _ hx⟩
        · rintro ⟨hxv, hxV⟩
          have hx' : x ∈ σ ∪ {v} := heq.symm ▸ hxV
          rcases Finset.mem_union.mp hx' with hxσ | hx1
          · exact hxσ
          · exact absurd (Finset.mem_singleton.mp hx1) hxv
      exact hσ.symm.subset

private lemma isSimplicial2DiskLink_simplex_of_card_three {W : Finset α} (hW : W.card = 3) :
    IsSimplicial2DiskLink (PreAbstractSimplicialComplex.simplex W) := by
  have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
  have hmem_face : ∀ {s : Finset α}, s ∈ PreAbstractSimplicialComplex.simplex W ↔
      s.Nonempty ∧ s ⊆ W := fun {_} ↦ PreAbstractSimplicialComplex.mem_simplex
  have htri_eq : ∀ {e : Finset α}, e ∈ PreAbstractSimplicialComplex.simplex W → e.card = 2 →
      incidentTriangles (PreAbstractSimplicialComplex.simplex W) e = {W} := by
    intro e he _
    ext t
    simp only [mem_incidentTriangles_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ht, htcard, _⟩
      exact Finset.eq_of_subset_of_card_le (hmem_face.mp ht).2 (by omega)
    · rintro rfl
      exact ⟨hmem_face.mpr ⟨hWne, Finset.Subset.rfl⟩, hW, (hmem_face.mp he).2⟩
  refine ⟨PreAbstractSimplicialComplex.finite_faces_simplex W, ?_, ⟨?_, ?_, ?_⟩, ?_,
    PreAbstractSimplicialComplex.eulerChar_simplex hWne⟩
  · obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
    have hw₀_act : w₀ ∈ activeVertices (PreAbstractSimplicialComplex.simplex W) := by
      rw [mem_activeVertices_iff, hmem_face]
      exact ⟨Finset.singleton_nonempty w₀, Finset.singleton_subset_iff.mpr hw₀⟩
    have _ : Nonempty (activeVertices (PreAbstractSimplicialComplex.simplex W)) := ⟨⟨w₀, hw₀_act⟩⟩
    refine ⟨fun u v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl _
    · refine SimpleGraph.Adj.reachable (activeOneSkeleton_adj_iff.mpr ⟨huv, W,
        hmem_face.mpr ⟨hWne, Finset.Subset.rfl⟩, ?_, ?_⟩)
      · exact (hmem_face.mp u.2).2 (Finset.mem_singleton_self u.1)
      · exact (hmem_face.mp v.2).2 (Finset.mem_singleton_self v.1)
  · intro s hs
    exact (Finset.card_le_card (hmem_face.mp hs).2).trans (by omega)
  · intro e he hcard
    left
    rw [edgeFaceCount_def, htri_eq he hcard]
    exact Nat.card_unique
  · rintro ⟨v₀, hv₀⟩
    have hv₀W : v₀ ∈ W := (hmem_face.mp hv₀).2 (Finset.mem_singleton_self v₀)
    have hcard_er : (W.erase v₀).card = 2 := by rw [Finset.card_erase_of_mem hv₀W, hW]
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (W.erase v₀).card by omega)
    have ha_ne : a ≠ v₀ := (Finset.mem_erase.mp ha).1
    have haW : a ∈ W := Finset.mem_of_mem_erase ha
    have ha_link : ({v₀, a} : Finset α) ∈ PreAbstractSimplicialComplex.simplex W :=
      hmem_face.mpr ⟨Finset.insert_nonempty _ _, Finset.insert_subset_iff.mpr
        ⟨hv₀W, Finset.singleton_subset_iff.mpr haW⟩⟩
    have _ : Nonempty { u : α // u ≠ v₀ ∧ ({v₀, u} : Finset α) ∈
        PreAbstractSimplicialComplex.simplex W } := ⟨⟨a, ha_ne, ha_link⟩⟩
    refine ⟨fun u w ↦ ?_⟩
    by_cases huw : u = w
    · subst huw; exact SimpleGraph.Reachable.refl _
    · refine SimpleGraph.Adj.reachable ⟨huw, hmem_face.mpr ⟨Finset.insert_nonempty _ _, ?_⟩⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hv₀W
      · exact (hmem_face.mp u.2.2).2 (by simp)
      · exact (hmem_face.mp w.2.2).2 (by simp)
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
    have hcard_er : (W.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, hW]
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (W.erase a).card by omega)
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hbW : b ∈ W := Finset.mem_of_mem_erase hb
    have hab_mem : ({a, b} : Finset α) ∈ PreAbstractSimplicialComplex.simplex W :=
      hmem_face.mpr ⟨Finset.insert_nonempty _ _, Finset.insert_subset_iff.mpr
        ⟨ha, Finset.singleton_subset_iff.mpr hbW⟩⟩
    have hab_card : ({a, b} : Finset α).card = 2 := Finset.card_pair hba.symm
    refine ⟨{a, b}, hab_mem, hab_card, ?_⟩
    rw [edgeFaceCount_def, htri_eq hab_mem hab_card]
    exact Nat.card_unique

private lemma isSimplicial2SphereLink_simplexBoundary_of_card_four {W : Finset α}
    (hW : W.card = 4) :
    IsSimplicial2SphereLink (PreAbstractSimplicialComplex.simplexBoundary W) := by
  have hmem_bd : ∀ {s : Finset α}, s ∈ PreAbstractSimplicialComplex.simplexBoundary W ↔
      s.Nonempty ∧ s ⊂ W := fun {_} ↦ PreAbstractSimplicialComplex.mem_simplexBoundary
  have hcard_edge : ∀ {e : Finset α}, e ∈ PreAbstractSimplicialComplex.simplexBoundary W →
      e.card = 2 → edgeFaceCount (PreAbstractSimplicialComplex.simplexBoundary W) e = 2 := by
    intro e he hcard
    have heW : e ⊆ W := (hmem_bd.mp he).2.1
    have hdiff : (W \ e).card = 2 := by rw [Finset.card_sdiff_of_subset heW, hW, hcard]
    obtain ⟨a, b, hab, hdiff_eq⟩ := Finset.card_eq_two.mp hdiff
    have haW : a ∈ W := (Finset.mem_sdiff.mp (hdiff_eq ▸ Finset.mem_insert_self a {b})).1
    have hae : a ∉ e := (Finset.mem_sdiff.mp (hdiff_eq ▸ Finset.mem_insert_self a {b})).2
    have hbW : b ∈ W :=
      (Finset.mem_sdiff.mp (hdiff_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1
    have hbe : b ∉ e :=
      (Finset.mem_sdiff.mp (hdiff_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
    have hinc : incidentTriangles (PreAbstractSimplicialComplex.simplexBoundary W) e =
        {insert a e, insert b e} := by
      ext t
      simp only [mem_incidentTriangles_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨ht, htcard, het⟩
        have hts : (t \ e).card = 1 := by rw [Finset.card_sdiff_of_subset het, htcard, hcard]
        obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hts
        have hxt : x ∈ t := (Finset.mem_sdiff.mp (hx_eq ▸ Finset.mem_singleton_self x)).1
        have hxe : x ∉ e := (Finset.mem_sdiff.mp (hx_eq ▸ Finset.mem_singleton_self x)).2
        have hxW : x ∈ W := (hmem_bd.mp ht).2.1 hxt
        have hxab : x ∈ ({a, b} : Finset α) := hdiff_eq ▸ Finset.mem_sdiff.mpr ⟨hxW, hxe⟩
        have ht_eq : t = insert x e := by
          ext y
          simp only [Finset.mem_insert]
          constructor
          · intro hyt
            by_cases hye : y ∈ e
            · exact Or.inr hye
            · left
              have hyx : y ∈ ({x} : Finset α) := hx_eq ▸ Finset.mem_sdiff.mpr ⟨hyt, hye⟩
              exact Finset.mem_singleton.mp hyx
          · rintro (rfl | hye)
            · exact hxt
            · exact het hye
        rcases Finset.mem_insert.mp hxab with rfl | hxb
        · exact Or.inl ht_eq
        · rw [Finset.mem_singleton.mp hxb] at ht_eq; exact Or.inr ht_eq
      · rintro (rfl | rfl)
        · have hc : (insert a e).card = 3 := by rw [Finset.card_insert_of_notMem hae, hcard]
          refine ⟨hmem_bd.mpr ⟨Finset.insert_nonempty _ _, Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.insert_subset_iff.mpr ⟨haW, heW⟩, fun h ↦ by rw [h, hW] at hc; omega⟩⟩,
            hc, Finset.subset_insert a e⟩
        · have hc : (insert b e).card = 3 := by rw [Finset.card_insert_of_notMem hbe, hcard]
          refine ⟨hmem_bd.mpr ⟨Finset.insert_nonempty _ _, Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.insert_subset_iff.mpr ⟨hbW, heW⟩, fun h ↦ by rw [h, hW] at hc; omega⟩⟩,
            hc, Finset.subset_insert b e⟩
    have hne : insert a e ≠ insert b e := by
      intro heq
      have ha_in : a ∈ insert b e := heq ▸ Finset.mem_insert_self a e
      rcases Finset.mem_insert.mp ha_in with h1 | h2
      · exact hab h1
      · exact hae h2
    rw [edgeFaceCount_def, hinc]
    exact Set.ncard_pair hne
  have hdim : ∀ s ∈ (PreAbstractSimplicialComplex.simplexBoundary W).faces, s.card ≤ 3 := by
    intro s hs
    have hlt := Finset.card_lt_card (hmem_bd.mp hs).2
    omega
  refine ⟨PreAbstractSimplicialComplex.finite_faces_simplexBoundary W, ?_, ⟨hdim, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
    have hw₀_act : w₀ ∈ activeVertices (PreAbstractSimplicialComplex.simplexBoundary W) := by
      rw [mem_activeVertices_iff, hmem_bd]
      refine ⟨Finset.singleton_nonempty w₀, Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.singleton_subset_iff.mpr hw₀, fun h ↦ by
          have := congrArg Finset.card h; simp at this; omega⟩⟩
    have _ : Nonempty (activeVertices (PreAbstractSimplicialComplex.simplexBoundary W)) :=
      ⟨⟨w₀, hw₀_act⟩⟩
    refine ⟨fun u v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl _
    · have huW : u.1 ∈ W := (hmem_bd.mp u.2).2.1 (Finset.mem_singleton_self u.1)
      have hvW : v.1 ∈ W := (hmem_bd.mp v.2).2.1 (Finset.mem_singleton_self v.1)
      have huv_ne : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
      refine SimpleGraph.Adj.reachable (activeOneSkeleton_adj_iff.mpr ⟨huv, {u.1, v.1},
        hmem_bd.mpr ⟨Finset.insert_nonempty _ _, Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨huW, Finset.singleton_subset_iff.mpr hvW⟩, fun h ↦ by
            have := congrArg Finset.card h
            rw [Finset.card_pair huv_ne] at this; omega⟩⟩, by simp, by simp⟩)
  · intro e he hcard
    exact Or.inr (hcard_edge he hcard)
  · rintro ⟨v₀, hv₀⟩
    have hv₀W : v₀ ∈ W := (hmem_bd.mp hv₀).2.1 (Finset.mem_singleton_self v₀)
    have hcard_er : (W.erase v₀).card = 3 := by rw [Finset.card_erase_of_mem hv₀W, hW]
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (W.erase v₀).card by omega)
    have ha_ne : a ≠ v₀ := (Finset.mem_erase.mp ha).1
    have haW : a ∈ W := Finset.mem_of_mem_erase ha
    have ha_link : ({v₀, a} : Finset α) ∈ PreAbstractSimplicialComplex.simplexBoundary W := by
      refine hmem_bd.mpr ⟨Finset.insert_nonempty _ _, Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.insert_subset_iff.mpr ⟨hv₀W, Finset.singleton_subset_iff.mpr haW⟩, fun h ↦ by
          have := congrArg Finset.card h
          rw [Finset.card_pair ha_ne.symm] at this; omega⟩⟩
    have _ : Nonempty { u : α // u ≠ v₀ ∧ ({v₀, u} : Finset α) ∈
        PreAbstractSimplicialComplex.simplexBoundary W } := ⟨⟨a, ha_ne, ha_link⟩⟩
    refine ⟨fun u w ↦ ?_⟩
    by_cases huw : u = w
    · subst huw; exact SimpleGraph.Reachable.refl _
    · have huW : u.1 ∈ W := (hmem_bd.mp u.2.2).2.1 (by simp)
      have hwW : w.1 ∈ W := (hmem_bd.mp w.2.2).2.1 (by simp)
      have hsub : ({v₀, u.1, w.1} : Finset α) ⊆ W := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hv₀W
        · exact huW
        · exact hwW
      have hcard3 : ({v₀, u.1, w.1} : Finset α).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
      refine SimpleGraph.Adj.reachable ⟨huw, hmem_bd.mpr ⟨Finset.insert_nonempty _ _,
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ by rw [h, hW] at hcard3; omega⟩⟩⟩
  · rintro e ⟨he, hcard, h1⟩
    have h2 := hcard_edge he hcard
    omega
  · rw [PreAbstractSimplicialComplex.eulerChar_eq_sum_faceCount
      (PreAbstractSimplicialComplex.finite_faces_simplexBoundary W) hdim]
    have hfc : ∀ k < 3, (PreAbstractSimplicialComplex.simplexBoundary W).faceCount k =
        (PreAbstractSimplicialComplex.simplex W).faceCount k := by
      intro k hk
      rw [PreAbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
      congr 1
      ext σ
      simp only [Set.mem_ofPred_eq, PreAbstractSimplicialComplex.mem_simplexBoundary,
        PreAbstractSimplicialComplex.mem_simplex, Finset.ssubset_iff_subset_ne]
      constructor
      · rintro ⟨⟨hne, hsub, _⟩, hkc⟩; exact ⟨⟨hne, hsub⟩, hkc⟩
      · rintro ⟨⟨hne, hsub⟩, hkc⟩
        refine ⟨⟨hne, hsub, fun h ↦ by rw [h, hW] at hkc; omega⟩, hkc⟩
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hfc 0 (by omega), hfc 1 (by omega), hfc 2 (by omega),
      PreAbstractSimplicialComplex.faceCount_simplex,
      PreAbstractSimplicialComplex.faceCount_simplex,
      PreAbstractSimplicialComplex.faceCount_simplex, hW]
    norm_num [Nat.choose]

/-! ### 3. Section 5 Positive Models and Negative Soundness Witnesses (`atids3.tex:265-273`) -/

/-- The standard closed `3`-simplex `Δ³` on `Fin 4`. -/
def simplex3 : PreAbstractSimplicialComplex (Fin 4) :=
  PreAbstractSimplicialComplex.simplex (Finset.univ : Finset (Fin 4))

/-- Every vertex link of `Δ³` satisfies the Section 4 `2`-disk criterion (`atids3.tex:267`). -/
theorem simplex3_link_isSimplicial2DiskLink (v : Fin 4) :
    IsSimplicial2DiskLink (simplex3.link {v}) := by
  rw [simplex3, link_simplex_eq Finset.univ (Finset.mem_univ v)]
  exact isSimplicial2DiskLink_simplex_of_card_three (by simp)

/-- Every vertex of `Δ³` is locally Euclidean (boundary `3`-manifold vertex, `atids3.tex:267`). -/
theorem simplex3_isLocallyEuclidean3DAtVertex (v : Fin 4) :
    IsLocallyEuclidean3DAtVertex simplex3 v :=
  Or.inr (simplex3_link_isSimplicial2DiskLink v)

/-- All four `2`-faces of `Δ³` are boundary triangles (`atids3.tex:269`). -/
theorem simplex3_boundary_triangle (t : Finset (Fin 4)) (ht : t.card = 3) :
    IsSimplicial3DBoundaryTriangle simplex3 t := by
  refine ⟨PreAbstractSimplicialComplex.mem_simplex.mpr
    ⟨Finset.card_pos.mp (by omega), Finset.subset_univ t⟩, ht, ?_⟩
  have hinc : incidentTetrahedra simplex3 t = {Finset.univ} := by
    ext τ
    simp only [incidentTetrahedra, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hcard, _⟩
      exact Finset.eq_univ_of_card τ (by simpa using hcard)
    · rintro rfl
      exact ⟨PreAbstractSimplicialComplex.mem_simplex.mpr ⟨Finset.univ_nonempty, Finset.Subset.rfl⟩,
        by decide, Finset.subset_univ t⟩
  rw [hinc, Set.ncard_singleton]

/-- The closed `3`-simplex `Δ³` is orientable (`atids3.tex:271`). -/
theorem simplex3_isSimplicial3DOrientable : IsSimplicial3DOrientable simplex3 := by
  refine ⟨fun _ ↦ ⟨id, Function.injective_id⟩, fun τ ↦ ?_, fun τ₁ τ₂ hne ↦ ?_⟩
  · have huniv : τ.1 = Finset.univ := Finset.eq_univ_of_card τ.1 (by simpa using τ.2.2)
    rw [OrientedTetrahedron.support, huniv]
    simp
  · exfalso
    apply hne
    apply Subtype.ext
    rw [Finset.eq_univ_of_card τ₁.1 (by simpa using τ₁.2.2),
      Finset.eq_univ_of_card τ₂.1 (by simpa using τ₂.2.2)]

/-- The boundary `∂Δ⁴ ≅ S³` of the standard `4`-simplex on `Fin 5`. -/
def sphere3Boundary : PreAbstractSimplicialComplex (Fin 5) :=
  PreAbstractSimplicialComplex.simplexBoundary (Finset.univ : Finset (Fin 5))

/-- Every vertex link of `∂Δ⁴ ≅ S³` satisfies the Section 4 `2`-sphere criterion
(`atids3.tex:267`). -/
theorem sphere3Boundary_link_isSimplicial2SphereLink (v : Fin 5) :
    IsSimplicial2SphereLink (sphere3Boundary.link {v}) := by
  rw [sphere3Boundary, link_simplexBoundary_eq Finset.univ (Finset.mem_univ v)]
  exact isSimplicial2SphereLink_simplexBoundary_of_card_four (by simp)

/-- Every vertex of `∂Δ⁴ ≅ S³` is locally Euclidean (interior `3`-manifold vertex,
`atids3.tex:267`). -/
theorem sphere3Boundary_isLocallyEuclidean3DAtVertex (v : Fin 5) :
    IsLocallyEuclidean3DAtVertex sphere3Boundary v :=
  Or.inl (sphere3Boundary_link_isSimplicial2SphereLink v)

/-- The closed `3`-sphere `∂Δ⁴` has no boundary triangles: every `2`-simplex lies in `2`
tetrahedra (`atids3.tex:269`). -/
theorem sphere3Boundary_no_boundary_triangle (t : Finset (Fin 5)) :
    ¬ IsSimplicial3DBoundaryTriangle sphere3Boundary t := by
  rintro ⟨_, htcard, hncard⟩
  have hcomp : (Finset.univ \ t).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ t), Finset.card_univ, Fintype.card_fin,
      htcard]
  obtain ⟨a, b, hab, hcomp_eq⟩ := Finset.card_eq_two.mp hcomp
  have ha : a ∉ t := (Finset.mem_sdiff.mp (hcomp_eq ▸ Finset.mem_insert_self a {b})).2
  have hb : b ∉ t :=
    (Finset.mem_sdiff.mp (hcomp_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
  have hmem : ∀ x : Fin 5, x ∉ t →
      (Finset.univ : Finset (Fin 5)).erase x ∈ incidentTetrahedra sphere3Boundary t := by
    intro x hx
    refine ⟨PreAbstractSimplicialComplex.mem_simplexBoundary.mpr
      ⟨Finset.card_pos.mp (by simp), Finset.erase_ssubset (Finset.mem_univ x)⟩, by simp, ?_⟩
    intro y hy
    exact Finset.mem_erase.mpr ⟨fun h ↦ hx (h ▸ hy), Finset.mem_univ y⟩
  have hne : (Finset.univ : Finset (Fin 5)).erase a ≠ (Finset.univ : Finset (Fin 5)).erase b := by
    intro h
    have hb_in : b ∈ (Finset.univ : Finset (Fin 5)).erase a :=
      Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    exact (Finset.mem_erase.mp (h ▸ hb_in)).1 rfl
  have hsub : ({Finset.univ.erase a, Finset.univ.erase b} : Set (Finset (Fin 5))) ⊆
      incidentTetrahedra sphere3Boundary t := by
    rintro τ (rfl | rfl)
    · exact hmem a ha
    · exact hmem b hb
  have hle : 2 ≤ (incidentTetrahedra sphere3Boundary t).ncard := by
    calc 2 = ({Finset.univ.erase a, Finset.univ.erase b} : Set (Finset (Fin 5))).ncard :=
          (Set.ncard_pair hne).symm
      _ ≤ (incidentTetrahedra sphere3Boundary t).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

/-- Alternating boundary orientations on the five `3`-simplices of `∂Δ⁴`, indexed by the unique
omitted vertex `k : Fin 5`. -/
private def sphere3Orient (k : Fin 5) : OrientedTetrahedron (Fin 5) :=
  match k with
  | 0 => ⟨![1, 2, 3, 4], by decide⟩
  | 1 => ⟨![0, 2, 4, 3], by decide⟩
  | 2 => ⟨![0, 1, 3, 4], by decide⟩
  | 3 => ⟨![0, 1, 4, 2], by decide⟩
  | 4 => ⟨![0, 1, 2, 3], by decide⟩

private lemma sphere3Orient_support (k : Fin 5) :
    (sphere3Orient k).support = (Finset.univ : Finset (Fin 5)).erase k := by
  fin_cases k <;> decide

private lemma sphere3Orient_consistent :
    ∀ k₁ k₂ : Fin 5, k₁ ≠ k₂ →
      AreTetrahedraConsistent (sphere3Orient k₁) (sphere3Orient k₂) := by
  have hdec : ∀ k₁ k₂ : Fin 5, k₁ ≠ k₂ → ∀ i j : Fin 4,
      (((sphere3Orient k₁).boundaryFaces i).support ==
        ((sphere3Orient k₂).boundaryFaces j).support) = true →
      ((sphere3Orient k₁).boundaryFaces i).directedEdges.all
        (fun e ↦ decide ((e.2, e.1) ∈ ((sphere3Orient k₂).boundaryFaces j).directedEdges)) =
        true := by
    decide
  intro k₁ k₂ hne i j hsupp e he
  have hall := hdec k₁ k₂ hne i j (beq_iff_eq.mpr hsupp)
  exact of_decide_eq_true (List.all_eq_true.mp hall e he)

/-- The closed `3`-sphere `∂Δ⁴` is orientable (`atids3.tex:271`), witnessed by the alternating
boundary orientations on its five `3`-simplices. -/
theorem sphere3Boundary_isSimplicial3DOrientable : IsSimplicial3DOrientable sphere3Boundary := by
  have homit : ∀ τ : { τ : Finset (Fin 5) // τ ∈ sphere3Boundary.faces ∧ τ.card = 4 },
      ∃ k : Fin 5, τ.1 = (Finset.univ : Finset (Fin 5)).erase k := by
    intro τ
    have hcomp : (Finset.univ \ τ.1).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ τ.1), Finset.card_univ, Fintype.card_fin,
        τ.2.2]
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcomp
    refine ⟨k, ?_⟩
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hx hxk
      subst hxk
      exact (Finset.mem_sdiff.mp (hk ▸ Finset.mem_singleton_self x)).2 hx
    · intro hxk
      by_contra hx
      have hx' : x ∈ ({k} : Finset (Fin 5)) := hk ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      exact hxk (Finset.mem_singleton.mp hx')
  choose omitted homit_spec using homit
  refine ⟨fun τ ↦ sphere3Orient (omitted τ), fun τ ↦ ?_, fun τ₁ τ₂ hne ↦ ?_⟩
  · rw [sphere3Orient_support, homit_spec τ]
  · refine sphere3Orient_consistent (omitted τ₁) (omitted τ₂) fun heq ↦ hne ?_
    apply Subtype.ext
    rw [homit_spec τ₁, homit_spec τ₂, heq]

/-- **Negative soundness witness (isolated vertex)**: A single isolated `0`-simplex has empty link,
which is not connected, so it fails `IsLocallyEuclidean3DAtVertex`. -/
theorem not_isLocallyEuclidean3DAtVertex_isolated :
    ¬ IsLocallyEuclidean3DAtVertex
      (PreAbstractSimplicialComplex.simplex ({0} : Finset (Fin 1))) 0 := by
  have hlink : (PreAbstractSimplicialComplex.simplex ({0} : Finset (Fin 1))).link {0} = ⊥ := by
    rw [link_simplex_eq ({0} : Finset (Fin 1)) (Finset.mem_singleton_self 0)]
    simp [PreAbstractSimplicialComplex.simplex_empty]
  rintro (h | h)
  · rw [hlink] at h
    obtain ⟨⟨_, hv⟩⟩ := h.2.1.nonempty
    exact hv
  · rw [hlink] at h
    obtain ⟨⟨_, hv⟩⟩ := h.2.1.nonempty
    exact hv

/-- A `6`-vertex triangulated cylinder (lateral surface of a triangular prism, `χ = 0`). -/
def triangulatedCylinder6 : PreAbstractSimplicialComplex (Fin 6) :=
  simplicialClosure ({
    ({0, 1, 3} : Finset (Fin 6)), {1, 3, 4}, {1, 2, 4},
    {2, 4, 5}, {2, 0, 5}, {0, 5, 3} })

private def cylinderTris6 : Finset (Finset (Fin 6)) :=
  { ({0, 1, 3} : Finset (Fin 6)), {1, 3, 4}, {1, 2, 4}, {2, 4, 5}, {2, 0, 5}, {0, 5, 3} }

private def cylinderFaces6 : Finset (Finset (Fin 6)) :=
  cylinderTris6.biUnion fun t ↦ t.powerset.erase ∅

private lemma mem_triangulatedCylinder6_iff (σ : Finset (Fin 6)) :
    σ ∈ triangulatedCylinder6 ↔ σ ∈ cylinderFaces6 := by
  simp only [triangulatedCylinder6, mem_simplicialClosure_iff, cylinderFaces6, Finset.mem_biUnion,
    Finset.mem_erase, Finset.mem_powerset, cylinderTris6, Finset.mem_insert, Finset.mem_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff, Finset.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨hne, s, hs, hsub⟩; exact ⟨s, hs, hne, hsub⟩
  · rintro ⟨s, hs, hne, hsub⟩; exact ⟨hne, s, hs, hsub⟩

/-- The triangulated cylinder `triangulatedCylinder6` is connected and combinatorially locally
planar 2D (`IsLocallyPlanar2D`), showing why the Euler characteristic condition in
`IsLocallyEuclidean3DAtVertex` is indispensable. -/
theorem triangulatedCylinder6_connected_and_locallyPlanar2D :
    (activeOneSkeleton triangulatedCylinder6).Connected ∧
      IsLocallyPlanar2D triangulatedCylinder6 := by
  have hmem : ∀ s : Finset (Fin 6), s ∈ cylinderFaces6 → s ∈ triangulatedCylinder6 :=
    fun s hs ↦ (mem_triangulatedCylinder6_iff s).mpr hs
  have hv_act : ∀ v : Fin 6, v ∈ activeVertices triangulatedCylinder6 := by
    intro v
    rw [mem_activeVertices_iff, mem_triangulatedCylinder6_iff]
    fin_cases v <;> decide
  have hadj : ∀ a b : Fin 6, a ≠ b → ({a, b} : Finset (Fin 6)) ∈ cylinderFaces6 →
      (activeOneSkeleton triangulatedCylinder6).Adj ⟨a, hv_act a⟩ ⟨b, hv_act b⟩ := by
    intro a b hab hpair
    exact activeOneSkeleton_adj_iff.mpr
      ⟨fun h ↦ hab (congrArg Subtype.val h), {a, b}, hmem _ hpair, by simp, by simp⟩
  have hconn : (activeOneSkeleton triangulatedCylinder6).Connected := by
    have _ : Nonempty (activeVertices triangulatedCylinder6) := ⟨⟨0, hv_act 0⟩⟩
    have hreach : ∀ x : activeVertices triangulatedCylinder6,
        (activeOneSkeleton triangulatedCylinder6).Reachable ⟨0, hv_act 0⟩ x := by
      rintro ⟨x, hx⟩
      have h01 := (hadj 0 1 (by decide) (by decide)).reachable
      have h12 := (hadj 1 2 (by decide) (by decide)).reachable
      have h03 := (hadj 0 3 (by decide) (by decide)).reachable
      have h14 := (hadj 1 4 (by decide) (by decide)).reachable
      have h05 := (hadj 0 5 (by decide) (by decide)).reachable
      fin_cases x
      · exact SimpleGraph.Reachable.refl _
      · exact h01
      · exact h01.trans h12
      · exact h03
      · exact h01.trans h14
      · exact h05
    exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩
  have hdim : ∀ s ∈ triangulatedCylinder6.faces, s.card ≤ 3 := by
    intro s hs
    have hs' : s ∈ cylinderFaces6 := (mem_triangulatedCylinder6_iff s).mp hs
    have hdec : ∀ t ∈ cylinderFaces6, t.card ≤ 3 := by decide
    exact hdec s hs'
  have hedge : IsEdgeLocallyPlanar triangulatedCylinder6 := by
    intro e he hcard
    have he' : e ∈ cylinderFaces6 := (mem_triangulatedCylinder6_iff e).mp he
    have hinc : incidentTriangles triangulatedCylinder6 e =
        ((cylinderTris6.filter fun t ↦ e ⊆ t) : Set (Finset (Fin 6))) := by
      ext t
      simp only [mem_incidentTriangles_iff, Finset.mem_coe, Finset.mem_filter,
        mem_triangulatedCylinder6_iff]
      have htri : ∀ x : Finset (Fin 6), x ∈ cylinderFaces6 ∧ x.card = 3 ↔ x ∈ cylinderTris6 := by
        decide
      rw [← and_assoc, htri t]
    rw [edgeFaceCount_def, hinc, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hdec : ∀ f ∈ cylinderFaces6, f.card = 2 →
        (cylinderTris6.filter fun t ↦ f ⊆ t).card = 1 ∨
          (cylinderTris6.filter fun t ↦ f ⊆ t).card = 2 := by decide
    exact hdec e he' hcard
  have hvert : ∀ v₀ : activeVertices triangulatedCylinder6,
      IsVertexLocallyPlanar triangulatedCylinder6 v₀.1 := by
    let linkSeq : Fin 6 → List (Fin 6)
      | 0 => [1, 3, 5, 2]
      | 1 => [0, 3, 4, 2]
      | 2 => [1, 4, 5, 0]
      | 3 => [5, 0, 1, 4]
      | 4 => [3, 1, 2, 5]
      | 5 => [4, 2, 0, 3]
    have hcover : ∀ v u : Fin 6, u ≠ v → ({v, u} : Finset (Fin 6)) ∈ cylinderFaces6 →
        u ∈ linkSeq v := by decide
    have hpair_mem : ∀ {a b : Fin 6}, ({a, b} : Finset (Fin 6)) ∈ cylinderFaces6 →
        ({a, b} : Finset (Fin 6)) ∈ triangulatedCylinder6 := fun h ↦ hmem _ h
    have htri_mem : ∀ {a b c : Fin 6}, ({a, b, c} : Finset (Fin 6)) ∈ cylinderFaces6 →
        ({a, b, c} : Finset (Fin 6)) ∈ triangulatedCylinder6 := fun h ↦ hmem _ h
    rintro ⟨v, _⟩
    refine isVertexLocallyPlanar_of_isLinkPathOrCycle ?_
    dsimp only
    fin_cases v
    · refine ⟨[⟨1, by decide, hpair_mem (by decide)⟩, ⟨3, by decide, hpair_mem (by decide)⟩,
        ⟨5, by decide, hpair_mem (by decide)⟩, ⟨2, by decide, hpair_mem (by decide)⟩],
        List.cons_ne_nil _ _, by simp, fun ⟨u, hu, huK⟩ ↦ ?_, ?_⟩
      · have hmemL := hcover 0 u hu ((mem_triangulatedCylinder6_iff _).mp huK)
        simp only [linkSeq, List.mem_cons, List.not_mem_nil, or_false] at hmemL
        rcases hmemL with rfl | rfl | rfl | rfl <;> simp
      · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true,
          simplicialVertexLink_adj_iff, ne_eq, Subtype.mk.injEq]
        exact ⟨⟨by decide, htri_mem (by decide)⟩, ⟨by decide, htri_mem (by decide)⟩,
          ⟨by decide, htri_mem (by decide)⟩⟩
    · refine ⟨[⟨0, by decide, hpair_mem (by decide)⟩, ⟨3, by decide, hpair_mem (by decide)⟩,
        ⟨4, by decide, hpair_mem (by decide)⟩, ⟨2, by decide, hpair_mem (by decide)⟩],
        List.cons_ne_nil _ _, by simp, fun ⟨u, hu, huK⟩ ↦ ?_, ?_⟩
      · have hmemL := hcover 1 u hu ((mem_triangulatedCylinder6_iff _).mp huK)
        simp only [linkSeq, List.mem_cons, List.not_mem_nil, or_false] at hmemL
        rcases hmemL with rfl | rfl | rfl | rfl <;> simp
      · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true,
          simplicialVertexLink_adj_iff, ne_eq, Subtype.mk.injEq]
        exact ⟨⟨by decide, htri_mem (by decide)⟩, ⟨by decide, htri_mem (by decide)⟩,
          ⟨by decide, htri_mem (by decide)⟩⟩
    · refine ⟨[⟨1, by decide, hpair_mem (by decide)⟩, ⟨4, by decide, hpair_mem (by decide)⟩,
        ⟨5, by decide, hpair_mem (by decide)⟩, ⟨0, by decide, hpair_mem (by decide)⟩],
        List.cons_ne_nil _ _, by simp, fun ⟨u, hu, huK⟩ ↦ ?_, ?_⟩
      · have hmemL := hcover 2 u hu ((mem_triangulatedCylinder6_iff _).mp huK)
        simp only [linkSeq, List.mem_cons, List.not_mem_nil, or_false] at hmemL
        rcases hmemL with rfl | rfl | rfl | rfl <;> simp
      · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true,
          simplicialVertexLink_adj_iff, ne_eq, Subtype.mk.injEq]
        exact ⟨⟨by decide, htri_mem (by decide)⟩, ⟨by decide, htri_mem (by decide)⟩,
          ⟨by decide, htri_mem (by decide)⟩⟩
    · refine ⟨[⟨5, by decide, hpair_mem (by decide)⟩, ⟨0, by decide, hpair_mem (by decide)⟩,
        ⟨1, by decide, hpair_mem (by decide)⟩, ⟨4, by decide, hpair_mem (by decide)⟩],
        List.cons_ne_nil _ _, by simp, fun ⟨u, hu, huK⟩ ↦ ?_, ?_⟩
      · have hmemL := hcover 3 u hu ((mem_triangulatedCylinder6_iff _).mp huK)
        simp only [linkSeq, List.mem_cons, List.not_mem_nil, or_false] at hmemL
        rcases hmemL with rfl | rfl | rfl | rfl <;> simp
      · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true,
          simplicialVertexLink_adj_iff, ne_eq, Subtype.mk.injEq]
        exact ⟨⟨by decide, htri_mem (by decide)⟩, ⟨by decide, htri_mem (by decide)⟩,
          ⟨by decide, htri_mem (by decide)⟩⟩
    · refine ⟨[⟨3, by decide, hpair_mem (by decide)⟩, ⟨1, by decide, hpair_mem (by decide)⟩,
        ⟨2, by decide, hpair_mem (by decide)⟩, ⟨5, by decide, hpair_mem (by decide)⟩],
        List.cons_ne_nil _ _, by simp, fun ⟨u, hu, huK⟩ ↦ ?_, ?_⟩
      · have hmemL := hcover 4 u hu ((mem_triangulatedCylinder6_iff _).mp huK)
        simp only [linkSeq, List.mem_cons, List.not_mem_nil, or_false] at hmemL
        rcases hmemL with rfl | rfl | rfl | rfl <;> simp
      · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true,
          simplicialVertexLink_adj_iff, ne_eq, Subtype.mk.injEq]
        exact ⟨⟨by decide, htri_mem (by decide)⟩, ⟨by decide, htri_mem (by decide)⟩,
          ⟨by decide, htri_mem (by decide)⟩⟩
    · refine ⟨[⟨4, by decide, hpair_mem (by decide)⟩, ⟨2, by decide, hpair_mem (by decide)⟩,
        ⟨0, by decide, hpair_mem (by decide)⟩, ⟨3, by decide, hpair_mem (by decide)⟩],
        List.cons_ne_nil _ _, by simp, fun ⟨u, hu, huK⟩ ↦ ?_, ?_⟩
      · have hmemL := hcover 5 u hu ((mem_triangulatedCylinder6_iff _).mp huK)
        simp only [linkSeq, List.mem_cons, List.not_mem_nil, or_false] at hmemL
        rcases hmemL with rfl | rfl | rfl | rfl <;> simp
      · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true,
          simplicialVertexLink_adj_iff, ne_eq, Subtype.mk.injEq]
        exact ⟨⟨by decide, htri_mem (by decide)⟩, ⟨by decide, htri_mem (by decide)⟩,
          ⟨by decide, htri_mem (by decide)⟩⟩
  exact ⟨hconn, hdim, hedge, hvert⟩

/-- The `3`-dimensional cone over `triangulatedCylinder6` with apex `6 : Fin 7`, obtained by
coning each of the six cylinder triangles with `6`. -/
def coneOverCylinder : PreAbstractSimplicialComplex (Fin 7) :=
  simplicialClosure ({
    ({0, 1, 3, 6} : Finset (Fin 7)), {1, 3, 4, 6}, {1, 2, 4, 6},
    {2, 4, 5, 6}, {2, 0, 5, 6}, {0, 5, 3, 6} })

private def cylinderTris7 : Finset (Finset (Fin 7)) :=
  { ({0, 1, 3} : Finset (Fin 7)), {1, 3, 4}, {1, 2, 4}, {2, 4, 5}, {2, 0, 5}, {0, 5, 3} }

private def cylinderFaces7 : Finset (Finset (Fin 7)) :=
  cylinderTris7.biUnion fun t ↦ t.powerset.erase ∅

private lemma mem_coneOverCylinder_link_iff (σ : Finset (Fin 7)) :
    σ ∈ coneOverCylinder.link {6} ↔ σ ∈ cylinderFaces7 := by
  have hsub_ins : ∀ (t : Finset (Fin 7)), (6 : Fin 7) ∉ t →
      (((6 : Fin 7) ∉ σ ∧ σ ∪ {6} ⊆ insert 6 t) ↔ σ ⊆ t) := by
    intro t h6t
    constructor
    · rintro ⟨h6σ, hsub⟩ x hx
      have hx' := hsub (Finset.mem_union_left _ hx)
      rcases Finset.mem_insert.mp hx' with rfl | hxt
      · exact absurd hx h6σ
      · exact hxt
    · intro hsub
      refine ⟨fun h6 ↦ h6t (hsub h6), ?_⟩
      intro x hx
      rcases Finset.mem_union.mp hx with hxσ | hx6
      · exact Finset.mem_insert_of_mem (hsub hxσ)
      · rw [Finset.mem_singleton.mp hx6]; exact Finset.mem_insert_self _ _
  have hlink_iff : σ ∈ coneOverCylinder.link {6} ↔
      σ.Nonempty ∧ ∃ t ∈ cylinderTris7, σ ⊆ t := by
    simp only [PreAbstractSimplicialComplex.mem_link_nonempty, Finset.disjoint_singleton_right,
      coneOverCylinder, mem_simplicialClosure_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      cylinderTris7, Finset.mem_insert, Finset.mem_singleton]
    have h1 : ({0, 1, 3, 6} : Finset (Fin 7)) = insert 6 {0, 1, 3} := by decide
    have h2 : ({1, 3, 4, 6} : Finset (Fin 7)) = insert 6 {1, 3, 4} := by decide
    have h3 : ({1, 2, 4, 6} : Finset (Fin 7)) = insert 6 {1, 2, 4} := by decide
    have h4 : ({2, 4, 5, 6} : Finset (Fin 7)) = insert 6 {2, 4, 5} := by decide
    have h5 : ({2, 0, 5, 6} : Finset (Fin 7)) = insert 6 {2, 0, 5} := by decide
    have h6 : ({0, 5, 3, 6} : Finset (Fin 7)) = insert 6 {0, 5, 3} := by decide
    rw [h1, h2, h3, h4, h5, h6]
    constructor
    · rintro ⟨hne, h6σ, _, s, hs, hsub⟩
      refine ⟨hne, ?_⟩
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨{0, 1, 3}, by simp, (hsub_ins {0, 1, 3} (by decide)).mp ⟨h6σ, hsub⟩⟩
      · exact ⟨{1, 3, 4}, by simp, (hsub_ins {1, 3, 4} (by decide)).mp ⟨h6σ, hsub⟩⟩
      · exact ⟨{1, 2, 4}, by simp, (hsub_ins {1, 2, 4} (by decide)).mp ⟨h6σ, hsub⟩⟩
      · exact ⟨{2, 4, 5}, by simp, (hsub_ins {2, 4, 5} (by decide)).mp ⟨h6σ, hsub⟩⟩
      · exact ⟨{2, 0, 5}, by simp, (hsub_ins {2, 0, 5} (by decide)).mp ⟨h6σ, hsub⟩⟩
      · exact ⟨{0, 5, 3}, by simp, (hsub_ins {0, 5, 3} (by decide)).mp ⟨h6σ, hsub⟩⟩
    · rintro ⟨hne, t, ht, hsub⟩
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨h6σ, hins⟩ := (hsub_ins {0, 1, 3} (by decide)).mpr hsub
        exact ⟨hne, h6σ, hne.mono Finset.subset_union_left, insert 6 {0, 1, 3}, by simp, hins⟩
      · obtain ⟨h6σ, hins⟩ := (hsub_ins {1, 3, 4} (by decide)).mpr hsub
        exact ⟨hne, h6σ, hne.mono Finset.subset_union_left, insert 6 {1, 3, 4}, by simp, hins⟩
      · obtain ⟨h6σ, hins⟩ := (hsub_ins {1, 2, 4} (by decide)).mpr hsub
        exact ⟨hne, h6σ, hne.mono Finset.subset_union_left, insert 6 {1, 2, 4}, by simp, hins⟩
      · obtain ⟨h6σ, hins⟩ := (hsub_ins {2, 4, 5} (by decide)).mpr hsub
        exact ⟨hne, h6σ, hne.mono Finset.subset_union_left, insert 6 {2, 4, 5}, by simp, hins⟩
      · obtain ⟨h6σ, hins⟩ := (hsub_ins {2, 0, 5} (by decide)).mpr hsub
        exact ⟨hne, h6σ, hne.mono Finset.subset_union_left, insert 6 {2, 0, 5}, by simp, hins⟩
      · obtain ⟨h6σ, hins⟩ := (hsub_ins {0, 5, 3} (by decide)).mpr hsub
        exact ⟨hne, h6σ, hne.mono Finset.subset_union_left, insert 6 {0, 5, 3}, by simp, hins⟩
  rw [hlink_iff]
  simp only [cylinderFaces7, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_powerset,
    Finset.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨hne, t, ht, hsub⟩; exact ⟨t, ht, hne, hsub⟩
  · rintro ⟨t, ht, hne, hsub⟩; exact ⟨hne, t, ht, hsub⟩

/-- The vertex link at apex `6` of `coneOverCylinder` has Euler characteristic `0`
(`6` vertices, `12` edges, `6` triangles). -/
theorem coneOverCylinder_link_eulerChar :
    (coneOverCylinder.link {6}).eulerChar = 0 := by
  have hfaces : (coneOverCylinder.link {6}).faces = (cylinderFaces7 : Set (Finset (Fin 7))) := by
    ext σ; exact mem_coneOverCylinder_link_iff σ
  have hfin : (coneOverCylinder.link {6}).faces.Finite := hfaces ▸ cylinderFaces7.finite_toSet
  rw [PreAbstractSimplicialComplex.eulerChar_eq_sum_toFinset hfin]
  have hto : hfin.toFinset = cylinderFaces7 := by
    ext σ; rw [Set.Finite.mem_toFinset, hfaces, Finset.mem_coe]
  rw [hto]
  decide

/-- **Negative soundness witness (cone over cylinder)**: Although the link at apex `6` of
`coneOverCylinder` is connected and locally planar 2D, its Euler characteristic is `0 ∉ {1, 2}`,
so `coneOverCylinder` is not locally Euclidean at `6`. -/
theorem not_isLocallyEuclidean3DAtVertex_coneOverCylinder :
    ¬ IsLocallyEuclidean3DAtVertex coneOverCylinder 6 := by
  rintro (h | h)
  · have hχ := h.2.2.2.2
    rw [coneOverCylinder_link_eulerChar] at hχ
    omega
  · have hχ := h.2.2.2.2
    rw [coneOverCylinder_link_eulerChar] at hχ
    omega

end HigherDimManifolds

end Papers.arxiv_2502_09958
