module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Lupton, Nicholas A. Scoville, P.
   Christopher Staecker, "The Face Group of a Simplicial Complex", arXiv:2503.23651,
   https://arxiv.org/abs/2503.23651v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gregory Lupton, Nicholas A. Scoville,
and P. Christopher Staecker, "The Face Group of a Simplicial Complex",
arXiv:2503.23651 (v2, 2025-05-21), https://arxiv.org/abs/2503.23651v2.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2503_23651/README.md.
-/

public import Papers.arxiv_2503_23651.RectRealization
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Simplicial Approximation, Rectangle Subdivision, and Homotopy-to-Contiguity

Formalizes Section 6 (`\label{sec: simp approx}`, `main.tex`,
lines 1086–1252) of Lupton, Scoville, and Staecker (`arXiv:2503.23651v2`) under standard Lean
axioms on arbitrary based abstract simplicial complexes `(X, x₀)` (with zero finiteness
restrictions on `X`): relative simplicial approximations, straight-line relative homotopy,
existence of approximations on `I_{m, m}` via Lebesgue covering and boundary thickening,
contiguity of approximations to a common map, grid subdivision `ρ_k : I_{km, kn} → I_{m, n}` and
its identity-carrier property, and relative homotopy-to-contiguity.

## Source correspondence

- `\label{rem: simplicial approximation to self}` and straight-line relative homotopy
  (lines 1121–1134): `IsSimplicialApproximation`, `isSimplicialApproximation_self`,
  `IsSimplicialApproximation.homotopic`,
  `TriangulatedSphere.homotopic_toGenLoop_of_areContiguous`,
  `TriangulatedSphere.homotopic_toGenLoop_of_sameContiguityClassPair`.
- `\label{thm: simp approx}` (lines 1153–1170): `exists_simplicialApproximation`.
- `\label{lem: same map contig}` (lines 1173–1182):
  `areContiguous_of_isSimplicialApproximation`, `areContiguousPair_of_isSimplicialApproximation`.
- `\label{def: subdivision}`, `\label{lem: rho approx id}` (lines 1186–1216):
  `intervalSubdivide`, `subdivisionMap`, `mapsSubcomplex_rectBoundary_subdivisionMap`,
  `TriangulatedSphere.subdivide`, `memClosedCarrier_subdivisionMap`,
  `isSimplicialApproximation_subdivide`.
- `\label{thm: homotopy implies contiguity}` (lines 1220–1251):
  `exists_subdivide_sameContiguityClassPair_of_homotopic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_23651

open scoped unitInterval Topology
open Topology.Homotopy PreAbstractSimplicialComplex AbstractSimplicialComplex

noncomputable section

/-! ### 1. Simplicial Approximation and Relative Homotopy -/

section BasicApprox
variable {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}

/-- A triangulated sphere `g : (I_{m, n}, ∂I_{m, n}) → (X, x₀)` is a **simplicial approximation**
to a generalized loop `f : (I², ∂I²) → (|X|, x₀)` when `|g|(y) ∈ \mathrm{carr}_X(f(y))` for all
`y ∈ I^(Fin 2)`. -/
def IsSimplicialApproximation (g : TriangulatedSphere X x₀ m n)
    (f : Ω^ (Fin 2) (Realization X) (X.vertex x₀)) : Prop :=
  ∀ y : I^(Fin 2), MemClosedCarrier X (g.toGenLoop y) (f y)

theorem isSimplicialApproximation_def (g : TriangulatedSphere X x₀ m n)
    (f : Ω^ (Fin 2) (Realization X) (X.vertex x₀)) :
    IsSimplicialApproximation g f ↔ ∀ y : I^(Fin 2), MemClosedCarrier X (g.toGenLoop y) (f y) :=
  Iff.rfl

/-- Support characterization of `IsSimplicialApproximation`. -/
theorem isSimplicialApproximation_iff_support_subset (g : TriangulatedSphere X x₀ m n)
    (f : Ω^ (Fin 2) (Realization X) (X.vertex x₀)) :
    IsSimplicialApproximation g f ↔
      ∀ y : I^(Fin 2), (g.toGenLoop y).1.support ⊆ (f y).1.support := by
  simp only [isSimplicialApproximation_def, memClosedCarrier_iff_support_subset]

/-- Every triangulated sphere `g` is a simplicial approximation to its own realization `|g|`. -/
theorem isSimplicialApproximation_self (g : TriangulatedSphere X x₀ m n) :
    IsSimplicialApproximation g g.toGenLoop := fun y ↦ MemClosedCarrier.refl (g.toGenLoop y)

/-- If `g` is a simplicial approximation to `f`, then `|g|` and `f` are homotopic rel `∂I²`. -/
theorem IsSimplicialApproximation.homotopic {g : TriangulatedSphere X x₀ m n}
    {f : Ω^ (Fin 2) (Realization X) (X.vertex x₀)} (hg : IsSimplicialApproximation g f) :
    GenLoop.Homotopic g.toGenLoop f := by
  refine genLoop_homotopic_of_support_union_mem fun y ↦ ?_
  rw [Finset.union_eq_right.mpr (memClosedCarrier_iff_support_subset.mp (hg y))]
  exact support_mem X (f y)

/-- Contiguous triangulated spheres induce boundary-relative homotopic generalized loops. -/
theorem TriangulatedSphere.homotopic_toGenLoop_of_areContiguous
    {g₁ g₂ : TriangulatedSphere X x₀ m n}
    (h : AreContiguous g₁.toSimplicialMap g₂.toSimplicialMap) :
    GenLoop.Homotopic g₁.toGenLoop g₂.toGenLoop := by
  refine genLoop_homotopic_of_support_union_mem fun y ↦ ?_
  rw [TriangulatedSphere.toGenLoop_apply, TriangulatedSphere.toGenLoop_apply,
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap,
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
  exact h (support_mem (rectTriangulation m n) (cubeToRectTriangulation m n y))

/-- Pair-contiguity equivalent triangulated spheres induce boundary-relative homotopic loops. -/
theorem TriangulatedSphere.homotopic_toGenLoop_of_sameContiguityClassPair
    {g₁ g₂ : TriangulatedSphere X x₀ m n}
    (h : SameContiguityClassPair (rectBoundary m n) (ofVertex x₀)
      g₁.toSimplicialMap g₂.toSimplicialMap) :
    GenLoop.Homotopic g₁.toGenLoop g₂.toGenLoop := by
  suffices ∀ {φ ψ : SimplicialMap (rectTriangulation m n).toPreAbstractSimplicialComplex
      X.toPreAbstractSimplicialComplex}
      (hφ : φ.MapsSubcomplex (rectBoundary m n) (ofVertex x₀))
      (hψ : ψ.MapsSubcomplex (rectBoundary m n) (ofVertex x₀)),
      Relation.ReflTransGen (AreContiguousPair (rectBoundary m n) (ofVertex x₀)) φ ψ →
      GenLoop.Homotopic (TriangulatedSphere.ofMapsSubcomplex φ hφ).toGenLoop
        (TriangulatedSphere.ofMapsSubcomplex ψ hψ).toGenLoop by
    have hg₁ : TriangulatedSphere.ofMapsSubcomplex g₁.toSimplicialMap
        g₁.mapsSubcomplex_rectBoundary = g₁ := by ext p; simp
    have hg₂ : TriangulatedSphere.ofMapsSubcomplex g₂.toSimplicialMap
        g₂.mapsSubcomplex_rectBoundary = g₂ := by ext p; simp
    simpa only [hg₁, hg₂] using
      this g₁.mapsSubcomplex_rectBoundary g₂.mapsSubcomplex_rectBoundary h.2
  intro φ ψ hφ hψ hrt
  induction hrt with
  | refl => exact GenLoop.Homotopic.refl _
  | tail _ hbc ih =>
    refine (ih hbc.1).trans (TriangulatedSphere.homotopic_toGenLoop_of_areContiguous ?_)
    simpa only [TriangulatedSphere.toSimplicialMap_ofMapsSubcomplex] using hbc.2.2.1

/-- Contiguity of triangulated spheres upgrades automatically to pair contiguity on
`(rectBoundary m n, ofVertex x₀)`. -/
theorem TriangulatedSphere.areContiguousPair_of_areContiguous
    {g₁ g₂ : TriangulatedSphere X x₀ m n}
    (h : AreContiguous g₁.toSimplicialMap g₂.toSimplicialMap) :
    AreContiguousPair (rectBoundary m n) (ofVertex x₀)
      g₁.toSimplicialMap g₂.toSimplicialMap := by
  refine ⟨g₁.mapsSubcomplex_rectBoundary, g₂.mapsSubcomplex_rectBoundary, h, fun τ hτ ↦ ?_⟩
  rw [mem_ofVertex_iff, mem_ofVertex_iff.mp (g₁.mapsSubcomplex_rectBoundary.map_face hτ),
    mem_ofVertex_iff.mp (g₂.mapsSubcomplex_rectBoundary.map_face hτ), Finset.union_idempotent]
end BasicApprox

/-! ### 2. Star-Inclusion Criterion, Existence of Approximations, and Contiguity -/

private lemma isCompact_boundary_fin_two : IsCompact (Cube.boundary (Fin 2)) := by
  have heq : Cube.boundary (Fin 2) = ⋃ i : Fin 2, (fun y : I^(Fin 2) ↦ y i) ⁻¹' ({0} ∪ {1}) := by
    ext y; simp [Cube.boundary]; tauto
  rw [heq]; exact (isClosed_iUnion_of_finite fun i ↦
    (isClosed_singleton.union isClosed_singleton).preimage (continuous_apply i)).isCompact
private lemma vertex_mem_boundary_of_mem_vertices_rectBoundary {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) {p : Fin (m + 1) × Fin (n + 1)} (hp : p ∈ (rectBoundary m n).vertices) :
    rectTriangulationHomeomorph hm hn ((rectTriangulation m n).vertex p) ∈
      Cube.boundary (Fin 2) :=
  (rectTriangulationHomeomorph_mem_boundary_iff hm hn _).mpr
    (by rw [support_vertex]; exact mem_vertices.mp hp)
private lemma exists_nat_ge_two_one_div_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 2 ≤ N ∧ 0 < N ∧ 1 / (N : ℝ) < δ := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (1 / δ); let N : ℕ := max (n₀ + 1) 2
  have hN₂ : 2 ≤ N := le_max_right _ _; have hN_pos : 0 < N := Nat.zero_lt_two.trans_le hN₂
  refine ⟨N, hN₂, hN_pos, (one_div_lt (Nat.cast_pos.mpr hN_pos) hδ).mpr ?_⟩
  have h1 : (n₀ : ℝ) < ((n₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n₀
  have h2 : ((n₀ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left (n₀ + 1) 2
  exact (hn₀.trans h1).trans_le h2
private def familySliceLoop {ι : Type*} {X : AbstractSimplicialComplex ι} {x₀ : ι}
    (F : C(unitInterval × (I^(Fin 2)), Realization X))
    (hF : ∀ (t : unitInterval) {y : I^(Fin 2)}, y ∈ Cube.boundary (Fin 2) →
      F (t, y) = X.vertex x₀)
    (t : unitInterval) : Ω^ (Fin 2) (Realization X) (X.vertex x₀) :=
  ⟨F.comp ((ContinuousMap.const (I^(Fin 2)) t).prodMk (ContinuousMap.id _)),
    fun _ hy ↦ hF t hy⟩

section ExistenceAndContiguity

variable {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι} {x₀ : ι}

private def triangulatedSphereOfOpenStarSubset {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (g₀ : Fin (m + 1) × Fin (n + 1) → ι)
    (hb : ∀ ⦃p : Fin (m + 1) × Fin (n + 1)⦄, p ∈ (rectBoundary m n).vertices → g₀ p = x₀)
    {f : Ω^ (Fin 2) (Realization X) (X.vertex x₀)}
    (hstar : ∀ p : Fin (m + 1) × Fin (n + 1),
      rectTriangulationHomeomorph hm hn '' (rectTriangulation m n).openStarRealization p ⊆
        f ⁻¹' X.openStarRealization (g₀ p)) :
    TriangulatedSphere X x₀ m n where
  toSimplicialMap :=
    { toFun := g₀
      map_face' := fun τ hτ ↦ by
        obtain ⟨z, hz_supp⟩ := exists_realization_support_eq hτ
        let y : I^(Fin 2) := rectTriangulationHomeomorph hm hn z
        have hsub : τ.image g₀ ⊆ (f y).1.support := fun v hv ↦ by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
          have hz_star : z ∈ (rectTriangulation m n).openStarRealization p :=
            ((rectTriangulation m n).mem_openStarRealization_iff_mem_support).mpr
              (hz_supp.symm ▸ hp)
          exact (X.mem_openStarRealization_iff_mem_support).mp (hstar p ⟨z, hz_star, rfl⟩)
        exact (X.isRelLowerSet_faces (support_mem X (f y))).2 hsub
          ((((rectTriangulation m n).isRelLowerSet_faces hτ).1).image g₀) }
  map_boundary := hb

private lemma isSimplicialApproximation_of_openStarRealization_image_subset {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) {g : TriangulatedSphere X x₀ m n}
    {f : Ω^ (Fin 2) (Realization X) (X.vertex x₀)}
    (hstar : ∀ p : Fin (m + 1) × Fin (n + 1),
      rectTriangulationHomeomorph hm hn '' (rectTriangulation m n).openStarRealization p ⊆
        f ⁻¹' X.openStarRealization (g p)) :
    IsSimplicialApproximation g f := by
  rw [isSimplicialApproximation_iff_support_subset]; intro y v hv
  rw [TriangulatedSphere.toGenLoop_apply,
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap] at hv
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
  exact (X.mem_openStarRealization_iff_mem_support).mp (hstar p
    ⟨cubeToRectTriangulation m n y,
      ((rectTriangulation m n).mem_openStarRealization_iff_mem_support).mpr hp,
      rectTriangulationHomeomorph_cubeToRectTriangulation hm hn y⟩)

private lemma exists_family_slice_approximations {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (F : C(unitInterval × (I^(Fin 2)), Realization X))
    (hF : ∀ (t : unitInterval) {y : I^(Fin 2)}, y ∈ Cube.boundary (Fin 2) →
      F (t, y) = X.vertex x₀) :
    ∃ (N k : ℕ) (_ : 0 < N) (_ : 0 < k), 2 ≤ k ∧
      ∃ tStep : ∀ s : ℕ, s ≤ N → unitInterval,
        tStep 0 (Nat.zero_le N) = 0 ∧ tStep N le_rfl = 1 ∧
        ∀ (s : ℕ) (hs : s < N),
          ∃ G : TriangulatedSphere X x₀ (k * m) (k * n),
            IsSimplicialApproximation G (familySliceLoop F hF (tStep s hs.le)) ∧
            IsSimplicialApproximation G (familySliceLoop F hF (tStep (s + 1) hs)) := by
  classical
  have hcov : (Set.univ : Set (unitInterval × (I^(Fin 2)))) ⊆
      ⋃ v : ι, F ⁻¹' X.openStarRealization v := by
    rw [← Set.preimage_iUnion, X.iUnion_openStarRealization, Set.preimage_univ]
  obtain ⟨δ₁, hδ₁_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun v ↦ (X.isOpen_openStarRealization v).preimage F.continuous) hcov
  let B : Set (unitInterval × (I^(Fin 2))) :=
    (Set.univ : Set unitInterval) ×ˢ Cube.boundary (Fin 2)
  have hB_sub : B ⊆ F ⁻¹' X.openStarRealization x₀ := by
    rintro ⟨t, y⟩ ⟨_, hy⟩; dsimp only at hy; change F (t, y) ∈ X.openStarRealization x₀
    rw [hF t hy, X.mem_openStarRealization_iff_mem_support, support_vertex]
    exact Finset.mem_singleton_self x₀
  obtain ⟨δ₀, hδ₀_pos, hthick⟩ :=
    (isCompact_univ.prod isCompact_boundary_fin_two).exists_thickening_subset_open
      ((X.isOpen_openStarRealization x₀).preimage F.continuous) hB_sub
  let δ : ℝ := min δ₁ δ₀ / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hδ₁_pos hδ₀_pos)
  have hδ_lt_δ₁ : δ < δ₁ := (half_lt_self (lt_min hδ₁_pos hδ₀_pos)).trans_le (min_le_left _ _)
  have hδ_lt_δ₀ : δ < δ₀ := (half_lt_self (lt_min hδ₁_pos hδ₀_pos)).trans_le (min_le_right _ _)
  obtain ⟨N, _, hN_pos, hN_lt⟩ := exists_nat_ge_two_one_div_lt hδ_pos
  obtain ⟨k, hk₂, hk, hk_lt⟩ := exists_nat_ge_two_one_div_lt hδ_pos
  have hkm : 0 < k * m := Nat.mul_pos hk hm; have hkn : 0 < k * n := Nat.mul_pos hk hn
  have hmesh_lt : max (1 / ((k * m : ℕ) : ℝ)) (1 / ((k * n : ℕ) : ℝ)) < δ :=
    max_lt ((one_div_le_one_div_of_le (Nat.cast_pos.mpr hk)
        (by exact_mod_cast Nat.le_mul_of_pos_right k hm)).trans_lt hk_lt)
      ((one_div_le_one_div_of_le (Nat.cast_pos.mpr hk)
        (by exact_mod_cast Nat.le_mul_of_pos_right k hn)).trans_lt hk_lt)
  let tStep : ∀ s : ℕ, s ≤ N → unitInterval := fun s hs ↦
    ⟨(s : ℝ) / N, div_nonneg (Nat.cast_nonneg s) (Nat.cast_nonneg N),
      (div_le_one (Nat.cast_pos.mpr hN_pos)).mpr (by exact_mod_cast hs)⟩
  let yVert : Fin (k * m + 1) × Fin (k * n + 1) → I^(Fin 2) := fun p ↦
    rectTriangulationHomeomorph hkm hkn ((rectTriangulation (k * m) (k * n)).vertex p)
  refine ⟨N, k, hN_pos, hk, hk₂, tStep, by ext; simp [tStep],
    by ext; simp [tStep, (Nat.cast_pos.mpr hN_pos).ne'], fun s hs ↦ ?_⟩
  let t₀ := tStep s hs.le; let t₁ := tStep (s + 1) hs
  let g₀ : Fin (k * m + 1) × Fin (k * n + 1) → ι := fun p ↦
    if p ∈ (rectBoundary (k * m) (k * n)).vertices then x₀
    else Classical.choose (hleb (t₀, yVert p) (Set.mem_univ _))
  have hb : ∀ ⦃p : Fin (k * m + 1) × Fin (k * n + 1)⦄,
      p ∈ (rectBoundary (k * m) (k * n)).vertices → g₀ p = x₀ :=
    fun _ hp ↦ by simp only [g₀, hp, ↓reduceIte]
  have hstar_at (t : unitInterval) (ht : dist t t₀ < δ)
      (p : Fin (k * m + 1) × Fin (k * n + 1)) :
      rectTriangulationHomeomorph hkm hkn ''
        (rectTriangulation (k * m) (k * n)).openStarRealization p ⊆
        familySliceLoop F hF t ⁻¹' X.openStarRealization (g₀ p) := by
    rintro _ ⟨z, hz, rfl⟩
    change F (t, rectTriangulationHomeomorph hkm hkn z) ∈ X.openStarRealization (g₀ p)
    have hdist_y : dist (rectTriangulationHomeomorph hkm hkn z) (yVert p) < δ :=
      (dist_rectTriangulationHomeomorph_vertex_le_of_mem_openStarRealization
        hkm hkn hz).trans_lt hmesh_lt
    by_cases hp : p ∈ (rectBoundary (k * m) (k * n)).vertices
    · simp only [g₀, hp, ↓reduceIte]
      refine hthick (Metric.mem_thickening_iff.mpr ⟨(t, yVert p),
        ⟨Set.mem_univ t, vertex_mem_boundary_of_mem_vertices_rectBoundary hkm hkn hp⟩, ?_⟩)
      rw [Prod.dist_eq]
      exact (max_lt (by rw [dist_self]; exact hδ_pos) hdist_y).trans hδ_lt_δ₀
    · simp only [g₀, hp, ↓reduceIte]
      refine Classical.choose_spec (hleb (t₀, yVert p) (Set.mem_univ _)) ?_
      rw [Metric.mem_ball, Prod.dist_eq]; exact (max_lt ht hdist_y).trans hδ_lt_δ₁
  have ht₀_dist : dist t₀ t₀ < δ := by rw [dist_self]; exact hδ_pos
  have ht₁_dist : dist t₁ t₀ < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have hdiff : (t₁ : ℝ) - (t₀ : ℝ) = 1 / (N : ℝ) := by
      change ((s + 1 : ℕ) : ℝ) / N - (s : ℝ) / N = 1 / (N : ℝ); push_cast; ring
    rw [hdiff, abs_of_pos (by positivity)]; exact hN_lt
  exact ⟨triangulatedSphereOfOpenStarSubset hkm hkn g₀ hb (hstar_at t₀ ht₀_dist),
    isSimplicialApproximation_of_openStarRealization_image_subset hkm hkn
      (hstar_at t₀ ht₀_dist),
    isSimplicialApproximation_of_openStarRealization_image_subset hkm hkn
      (hstar_at t₁ ht₁_dist)⟩

/-- Simplicial approximation theorem for based maps `(I², ∂I²) → (|X|, x₀)` on an arbitrary
abstract simplicial complex `X`: for every generalized loop `f`, there exists `m > 0` and a
triangulated sphere `g : (I_{m, m}, ∂I_{m, m}) → (X, x₀)` approximating `f` and hence homotopic
to `f` relative to `∂I²`. -/
theorem exists_simplicialApproximation (f : Ω^ (Fin 2) (Realization X) (X.vertex x₀)) :
    ∃ (m : ℕ) (_ : 0 < m) (g : TriangulatedSphere X x₀ m m),
      IsSimplicialApproximation g f ∧ GenLoop.Homotopic g.toGenLoop f := by
  let F : C(unitInterval × (I^(Fin 2)), Realization X) := f.1.comp ContinuousMap.snd
  have hF : ∀ (t : unitInterval) {y : I^(Fin 2)}, y ∈ Cube.boundary (Fin 2) →
      F (t, y) = X.vertex x₀ := fun _ _ hy ↦ GenLoop.boundary f _ hy
  obtain ⟨N, k, hN, hk, _, tStep, _, _, hexists⟩ :=
    exists_family_slice_approximations Nat.one_pos Nat.one_pos F hF
  obtain ⟨G, hG, _⟩ := hexists 0 hN
  have hslice : familySliceLoop F hF (tStep 0 hN.le) = f :=
    Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)
  rw [hslice] at hG
  exact ⟨k * 1, Nat.mul_pos hk Nat.one_pos, G, hG, hG.homotopic⟩

/-- Any two triangulated spheres `g₁, g₂ : (I_{m, n}, ∂I_{m, n}) → (X, x₀)` that are simplicial
approximations to the same continuous map `f` are contiguous. -/
theorem areContiguous_of_isSimplicialApproximation {m n : ℕ}
    {g₁ g₂ : TriangulatedSphere X x₀ m n} {f : Ω^ (Fin 2) (Realization X) (X.vertex x₀)}
    (h₁ : IsSimplicialApproximation g₁ f) (h₂ : IsSimplicialApproximation g₂ f) :
    AreContiguous g₁.toSimplicialMap g₂.toSimplicialMap := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [g₁.eq_const_of_zero_left, g₂.eq_const_of_zero_left]; exact .refl _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [g₁.eq_const_of_zero_right, g₂.eq_const_of_zero_right]; exact .refl _
  intro τ hτ; obtain ⟨z, hz_supp⟩ := exists_realization_support_eq hτ
  let y : I^(Fin 2) := rectTriangulationHomeomorph hm hn z
  have hzy := cubeToRectTriangulation_rectTriangulationHomeomorph hm hn z
  have hsub : ∀ {g : TriangulatedSphere X x₀ m n}, IsSimplicialApproximation g f →
      τ.image g.toSimplicialMap ⊆ (f y).1.support := fun {g} hg ↦ by
    have h := memClosedCarrier_iff_support_subset.mp (hg y)
    rwa [TriangulatedSphere.toGenLoop_apply, hzy,
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap, hz_supp] at h
  have hne : τ.Nonempty := ((rectTriangulation m n).isRelLowerSet_faces hτ).1
  exact (X.isRelLowerSet_faces (support_mem X (f y))).2 (Finset.union_subset (hsub h₁) (hsub h₂))
    ((hne.image g₁.toSimplicialMap).mono Finset.subset_union_left)

/-- Pair-contiguity form of `areContiguous_of_isSimplicialApproximation` relative to
`(rectBoundary m n, ofVertex x₀)`. -/
theorem areContiguousPair_of_isSimplicialApproximation {m n : ℕ}
    {g₁ g₂ : TriangulatedSphere X x₀ m n} {f : Ω^ (Fin 2) (Realization X) (X.vertex x₀)}
    (h₁ : IsSimplicialApproximation g₁ f) (h₂ : IsSimplicialApproximation g₂ f) :
    AreContiguousPair (rectBoundary m n) (ofVertex x₀)
      g₁.toSimplicialMap g₂.toSimplicialMap :=
  TriangulatedSphere.areContiguousPair_of_areContiguous
    (areContiguous_of_isSimplicialApproximation h₁ h₂)

end ExistenceAndContiguity

/-! ### 3. Grid Subdivision `ρ_k` and Identity Carrier Approximation -/

/-- One-dimensional subdivision simplicial map `I_{km} → I_m` sending `a ↦ ⌊a / k⌋` (`0 < k`). -/
def intervalSubdivide (k m : ℕ) (hk : 0 < k) :
    SimplicialMap (intervalComplex (k * m)) (intervalComplex m) where
  toFun a := ⟨a.val / k, Nat.lt_succ_of_le
    ((Nat.div_le_div_right (Nat.lt_succ_iff.mp a.isLt)).trans_eq (Nat.mul_div_cancel_left m hk))⟩
  map_face' τ hτ := by
    obtain ⟨hne, hstep⟩ := mem_intervalComplex.mp hτ
    refine mem_intervalComplex.mpr ⟨hne.image _, ?_⟩
    simp only [Finset.forall_mem_image]; intro a ha b hb; have hab := hstep a ha b hb
    exact ⟨(Nat.div_le_div_right (show a.val ≤ b.val + k by omega)).trans_eq
        (Nat.add_div_right b.val hk),
      (Nat.div_le_div_right (show b.val ≤ a.val + k by omega)).trans_eq
        (Nat.add_div_right a.val hk)⟩

@[simp] theorem val_intervalSubdivide (k m : ℕ) (hk : 0 < k) (a : Fin (k * m + 1)) :
    (intervalSubdivide k m hk a : ℕ) = a.val / k := by rfl

/-- The one-dimensional subdivision map `intervalSubdivide k m hk` is monotone. -/
theorem monotone_intervalSubdivide (k m : ℕ) (hk : 0 < k) :
    Monotone (intervalSubdivide k m hk) :=
  fun _ _ hab ↦ Fin.le_def.mpr (Nat.div_le_div_right (Fin.le_def.mp hab))

/-- The grid subdivision simplicial map `ρ_k : I_{km, kn} → I_{m, n}` sending
`(a, b) ↦ (⌊a / k⌋, ⌊b / k⌋)` for `0 < k`. -/
def subdivisionMap (k m n : ℕ) (hk : 0 < k) :
    SimplicialMap (rectTriangulation (k * m) (k * n)).toPreAbstractSimplicialComplex
      (rectTriangulation m n).toPreAbstractSimplicialComplex where
  toFun p := (intervalSubdivide k m hk p.1, intervalSubdivide k n hk p.2)
  map_face' τ hτ := by
    rw [toPreAbstractSimplicialComplex_rectTriangulation] at hτ ⊢
    simpa using (SimplicialMap.orderedProdMap (intervalSubdivide k m hk)
      (intervalSubdivide k n hk) (monotone_intervalSubdivide k m hk)
      (monotone_intervalSubdivide k n hk)).map_face hτ

@[simp] theorem subdivisionMap_apply (k m n : ℕ) (hk : 0 < k)
    (p : Fin (k * m + 1) × Fin (k * n + 1)) :
    subdivisionMap k m n hk p =
      (intervalSubdivide k m hk p.1, intervalSubdivide k n hk p.2) := by rfl

/-- The subdivision map `ρ_k : I_{km, kn} → I_{m, n}` maps `rectBoundary (k * m) (k * n)` into
`rectBoundary m n`. -/
theorem mapsSubcomplex_rectBoundary_subdivisionMap (k m n : ℕ) (hk : 0 < k) :
    (subdivisionMap k m n hk).MapsSubcomplex
      (rectBoundary (k * m) (k * n)) (rectBoundary m n) := by
  rw [SimplicialMap.mapsSubcomplex_iff]; intro τ hτ
  have hstep := (mem_rectTriangulation.mp ((subdivisionMap k m n hk).map_face
    (rectBoundary_le_rectTriangulation (k * m) (k * n) hτ))).1.2
  obtain ⟨hne, hbd⟩ := mem_rectBoundary.mp hτ
  refine mem_rectBoundary.mpr ⟨hne.image _, ?_⟩
  rcases hbd with ⟨h0last, _⟩ | ⟨_, h0last⟩
  · left; refine ⟨?_, fun p hp q hq ↦ (hstep p hp q hq).2⟩
    rcases h0last with h0 | hlast
    · left; simp only [Finset.forall_mem_image]; exact fun p hp ↦ Fin.ext (by simp [h0 p hp])
    · right; simp only [Finset.forall_mem_image]
      exact fun p hp ↦ Fin.ext (by simp [hlast p hp, Nat.mul_div_cancel_left m hk])
  · right; refine ⟨fun p hp q hq ↦ (hstep p hp q hq).1, ?_⟩
    rcases h0last with h0 | hlast
    · left; simp only [Finset.forall_mem_image]; exact fun p hp ↦ Fin.ext (by simp [h0 p hp])
    · right; simp only [Finset.forall_mem_image]
      exact fun p hp ↦ Fin.ext (by simp [hlast p hp, Nat.mul_div_cancel_left n hk])

private lemma weighted_sub_sum {α : Type*} [Fintype α] {K : AbstractSimplicialComplex α}
    (z : Realization K) (w : α → ℝ) (c : ℝ) :
    ∑ p : α, z.1 p * (w p - c) = (∑ p : α, z.1 p * w p) - c := by
  have h1 : ∑ p : α, z.1 p = 1 := by
    have hs := Realization.sum_eq_one K z; rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hs
  have h : ∑ p : α, z.1 p * (w p - c) = (∑ p, z.1 p * w p) - (∑ p, z.1 p) * c := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_sub _ _ _
  rw [h, h1, one_mul]
private lemma interval_coord_weighted_sum {m : ℕ} (hm : 0 < m) (t : unitInterval) :
    ∑ i : Fin (m + 1), (unitToIntervalRealization m t).1 i * (i : ℝ) = (m : ℝ) * (t : ℝ) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h := congrArg (fun u : unitInterval ↦ (m : ℝ) * (u : ℝ))
    (intervalRealizationHomeomorph_unitToIntervalRealization hm t)
  simp only [intervalRealizationHomeomorph_apply_coe, Finset.mul_sum] at h
  rw [← h]; exact Finset.sum_congr rfl fun _ _ ↦ by field_simp
private lemma rect_shifted_fst_sum {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (y : I^(Fin 2)) (c : ℝ) :
    ∑ p : Fin (m + 1) × Fin (n + 1), (cubeToRectTriangulation m n y).1 p * ((p.1 : ℝ) - c) =
      (m : ℝ) * (y 0 : ℝ) - c := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h := congrArg (fun u : unitInterval ↦ (m : ℝ) * (u : ℝ))
    (congrFun (rectTriangulationHomeomorph_cubeToRectTriangulation hm hn y) 0)
  simp only [rectTriangulationHomeomorph_apply_zero_coe, Finset.mul_sum] at h
  rw [weighted_sub_sum, ← h]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by field_simp
private lemma rect_shifted_snd_sum {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (y : I^(Fin 2)) (c : ℝ) :
    ∑ p : Fin (m + 1) × Fin (n + 1), (cubeToRectTriangulation m n y).1 p * ((p.2 : ℝ) - c) =
      (n : ℝ) * (y 1 : ℝ) - c := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h := congrArg (fun u : unitInterval ↦ (n : ℝ) * (u : ℝ))
    (congrFun (rectTriangulationHomeomorph_cubeToRectTriangulation hm hn y) 1)
  simp only [rectTriangulationHomeomorph_apply_one_coe, Finset.mul_sum] at h
  rw [weighted_sub_sum, ← h]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by field_simp

private lemma interval_subdivide_grid {m k : ℕ} (hm : 0 < m) (hk : 0 < k) {t : unitInterval}
    (i : Fin (m + 1)) (hi : (m : ℝ) * (t : ℝ) = (i : ℝ))
    (hx : (unitToIntervalRealization m t).1.support = {i}) :
    (unitToIntervalRealization m t).1.support = {i} ∧
      ∀ a ∈ (unitToIntervalRealization (k * m) t).1.support, intervalSubdivide k m hk a = i := by
  have hkm : 0 < k * m := Nat.mul_pos hk hm
  let a₀ : Fin (k * m + 1) :=
    ⟨k * i.val, Nat.lt_succ_of_le (Nat.mul_le_mul_left k (Nat.lt_succ_iff.mp i.isLt))⟩
  have hxf : unitToIntervalRealization (k * m) t = (intervalAsc (k * m)).vertex a₀ := by
    apply (intervalRealizationHomeomorph hkm).injective; ext
    rw [intervalRealizationHomeomorph_unitToIntervalRealization hkm,
      intervalRealizationHomeomorph_vertex_coe hkm]
    have ha₀ : (a₀ : ℝ) = (k : ℝ) * (i : ℝ) := by simp [a₀]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    rw [ha₀, Nat.cast_mul, ← hi]; field_simp
  refine ⟨hx, fun a ha ↦ ?_⟩
  rw [hxf, support_vertex, Finset.mem_singleton] at ha
  subst ha; exact Fin.ext (Nat.mul_div_cancel_left i.val hk)

private lemma interval_subdivide_dichotomy {m k : ℕ} (hk : 0 < k) (t : unitInterval) :
    (∃ i : Fin (m + 1), (unitToIntervalRealization m t).1.support = {i} ∧
      ∀ a ∈ (unitToIntervalRealization (k * m) t).1.support, intervalSubdivide k m hk a = i) ∨
    ∃ i : Fin m, (unitToIntervalRealization m t).1.support = {i.castSucc, i.succ} ∧
      ∀ a ∈ (unitToIntervalRealization (k * m) t).1.support,
        k * i.val ≤ a.val ∧ a.val ≤ k * (i.val + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Or.inl ⟨0, by simp, fun _ _ ↦ Fin.eq_zero _⟩
  let x := unitToIntervalRealization m t; have hsum_x := interval_coord_weighted_sum hm t
  rcases intervalAsc_realization_decomp x with
      ⟨hx, hsx⟩ | ⟨i, hi0_pos, hi1_nn, hi_sum, hi_sub, hsx⟩
  · exact Or.inl ⟨Fin.last m,
      interval_subdivide_grid hm hk (Fin.last m) (by simpa using hsum_x.symm.trans hsx)
        (by change x.1.support = {Fin.last m}; rw [hx, support_vertex])⟩
  · rcases eq_or_lt_of_le hi1_nn with hi1_zero | hi1_pos
    · have hsupp : x.1.support = {i.castSucc} := Finset.Subset.antisymm
        (fun r hr ↦ (Finset.mem_insert.mp (hi_sub hr)).elim Finset.mem_singleton.mpr
          fun h ↦ absurd ((Finset.mem_singleton.mp h) ▸ hr)
            (Finsupp.notMem_support_iff.mpr hi1_zero.symm))
        (Finset.singleton_subset_iff.mpr (Finsupp.mem_support_iff.mpr hi0_pos.ne'))
      exact Or.inl ⟨i.castSucc, interval_subdivide_grid hm hk i.castSucc
        (by simpa [← hi1_zero] using hsum_x.symm.trans hsx) hsupp⟩
    · right
      have hsupp : x.1.support = {i.castSucc, i.succ} := Finset.Subset.antisymm hi_sub
        (Finset.insert_subset_iff.mpr ⟨Finsupp.mem_support_iff.mpr hi0_pos.ne',
          Finset.singleton_subset_iff.mpr (Finsupp.mem_support_iff.mpr hi1_pos.ne')⟩)
      have hkm : 0 < k * m := Nat.mul_pos hk hm; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      let xf := unitToIntervalRealization (k * m) t
      have hsum_xf :
          ∑ r : Fin (k * m + 1), xf.1 r * (r : ℝ) = (k : ℝ) * ((i : ℝ) + x.1 i.succ) := by
        rw [interval_coord_weighted_sum hkm t, Nat.cast_mul, mul_assoc, ← hsum_x, hsx]
      rcases intervalAsc_realization_decomp xf with
          ⟨_, hsxf⟩ | ⟨a₀, ha0_pos, ha1_nn, ha_sum, ha_sub, hsxf⟩
      · exfalso
        have him : (i : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt i.isLt
        have hcast : ((k * m : ℕ) : ℝ) = (k : ℝ) * (m : ℝ) := Nat.cast_mul k m
        linarith [mul_lt_mul_of_pos_left (show (i : ℝ) + x.1 i.succ < m by linarith) hk_pos]
      · refine ⟨i, hsupp, fun a ha ↦ ?_⟩
        have hlo_r : ((k * i.val : ℕ) : ℝ) < ((a₀.val + 1 : ℕ) : ℝ) := by
          have h1 : ((k * i.val : ℕ) : ℝ) = (k : ℝ) * (i : ℝ) := Nat.cast_mul k i.val
          have h2 : ((a₀.val + 1 : ℕ) : ℝ) = (a₀ : ℝ) + 1 := by push_cast; ring
          linarith [mul_lt_mul_of_pos_left
            (show (i : ℝ) < (i : ℝ) + x.1 i.succ by linarith) hk_pos]
        have hhi_r : ((a₀.val : ℕ) : ℝ) < ((k * (i.val + 1) : ℕ) : ℝ) := by
          have h1 : ((k * (i.val + 1) : ℕ) : ℝ) = (k : ℝ) * ((i : ℝ) + 1) := by push_cast; ring
          linarith [mul_lt_mul_of_pos_left
            (show (i : ℝ) + x.1 i.succ < (i : ℝ) + 1 by linarith) hk_pos]
        have ha₀_lo : k * i.val ≤ a₀.val := Nat.le_of_lt_succ (by exact_mod_cast hlo_r)
        have ha₀_hi : a₀.val + 1 ≤ k * (i.val + 1) := Nat.succ_le_of_lt (by exact_mod_cast hhi_r)
        rcases Finset.mem_insert.mp (ha_sub ha) with rfl | ha'
        · exact ⟨ha₀_lo, by simp; omega⟩
        · rw [Finset.mem_singleton.mp ha']; exact ⟨by simp; omega, ha₀_hi⟩

private lemma div_mem_step_pair {m k : ℕ} (hk : 0 < k) {i : Fin m} {a : Fin (k * m + 1)}
    (hb : k * i.val ≤ a.val ∧ a.val ≤ k * (i.val + 1)) :
    intervalSubdivide k m hk a = i.castSucc ∨ intervalSubdivide k m hk a = i.succ := by
  have hlo : i.val ≤ a.val / k := (Nat.mul_div_cancel_left i.val hk) ▸ Nat.div_le_div_right hb.1
  have hhi : a.val / k ≤ i.val + 1 :=
    (Nat.mul_div_cancel_left (i.val + 1) hk) ▸ Nat.div_le_div_right hb.2
  rcases (show a.val / k = i.val ∨ a.val / k = i.val + 1 by omega) with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)
private lemma lt_mul_succ_of_subdivide_eq_castSucc {m k : ℕ} (hk : 0 < k) {i : Fin m}
    {a : Fin (k * m + 1)} (ha : intervalSubdivide k m hk a = i.castSucc) :
    a.val < k * (i.val + 1) := by
  have h : a.val / k = i.val := by simpa using congrArg Fin.val ha
  exact ((Nat.div_lt_iff_lt_mul hk).mp (by omega : a.val / k < i.val + 1)).trans_eq
    (Nat.mul_comm _ _)
private lemma eq_mul_succ_of_subdivide_eq_succ {m k : ℕ} (hk : 0 < k) {i : Fin m}
    {a : Fin (k * m + 1)} (hi : a.val ≤ k * (i.val + 1))
    (ha : intervalSubdivide k m hk a = i.succ) :
    a.val = k * (i.val + 1) := by
  have h : a.val / k = i.val + 1 := by simpa using congrArg Fin.val ha
  by_contra hne
  have hlt : a.val < (i.val + 1) * k := (lt_of_le_of_ne hi hne).trans_eq (Nat.mul_comm _ _)
  exact absurd ((Nat.div_lt_iff_lt_mul hk).mpr hlt) (by omega)

private lemma fine_shifted_sum_lt {α : Type*} [Fintype α] {K : AbstractSimplicialComplex α}
    (z : Realization K) (u v : α → ℕ) {A B : ℕ}
    (hu_hi : ∀ p ∈ z.1.support, u p ≤ A) (hv_hi : ∀ p ∈ z.1.support, v p ≤ B)
    (hstep_u : ∀ p ∈ z.1.support, ∀ q ∈ z.1.support, u p ≤ u q + 1)
    (hcomp : ∀ p ∈ z.1.support, ∀ q ∈ z.1.support, p ≠ q → (u p ≤ u q ∧ v p ≤ v q) ∨
      (u q ≤ u p ∧ v q ≤ v p))
    {p₀ : α} (hp₀ : p₀ ∈ z.1.support) (hp₀_u : u p₀ = A) (hp₀_v : v p₀ < B) :
    ∑ p : α, z.1 p * ((v p : ℝ) - B) < ∑ p : α, z.1 p * ((u p : ℝ) - A) := by
  have hle_pt : ∀ p ∈ z.1.support, z.1 p * ((v p : ℝ) - B) ≤ z.1 p * ((u p : ℝ) - A) := by
    intro p hp; refine mul_le_mul_of_nonneg_left ?_ (Realization.nonneg _ z p)
    have hpu_hi := hu_hi p hp; have hpv_hi := hv_hi p hp
    have hpu_lo : A ≤ u p + 1 := hp₀_u ▸ hstep_u p₀ hp₀ p hp
    rcases (show u p = A ∨ u p + 1 = A by omega) with hu_eq | hu_pred
    · have hv : (v p : ℝ) ≤ B := by exact_mod_cast hpv_hi
      have hu : (u p : ℝ) = A := by exact_mod_cast hu_eq
      linarith
    · have hpv_lt : v p < B := by
        by_contra hnot; have hne : p₀ ≠ p := fun h ↦ by subst h; omega
        rcases hcomp p₀ hp₀ p hp hne with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have hv : (v p : ℝ) + 1 ≤ B := by exact_mod_cast Nat.succ_le_of_lt hpv_lt
      have hu : (u p : ℝ) + 1 = A := by exact_mod_cast hu_pred
      linarith
  have hlt_p₀ : z.1 p₀ * ((v p₀ : ℝ) - B) < z.1 p₀ * ((u p₀ : ℝ) - A) := by
    refine mul_lt_mul_of_pos_left ?_ (Realization.pos_of_mem_support _ z hp₀)
    have hv : (v p₀ : ℝ) < B := by exact_mod_cast hp₀_v
    have hu : (u p₀ : ℝ) = A := by exact_mod_cast hp₀_u
    linarith
  have hsum := Finset.sum_lt_sum hle_pt ⟨p₀, hp₀, hlt_p₀⟩
  have hext (f : α → ℝ) : ∑ p ∈ z.1.support, z.1 p * f p = ∑ p : α, z.1 p * f p :=
    Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ by
      simp [Finsupp.notMem_support_iff.mp hp]
  rwa [hext _, hext _] at hsum
private lemma coarse_shifted_sum_le {α : Type*} [Fintype α] {K : AbstractSimplicialComplex α}
    (z : Realization K) (f g : α → ℝ) (hfg : ∀ r ∈ z.1.support, f r ≤ g r) :
    ∑ r : α, z.1 r * f r ≤ ∑ r : α, z.1 r * g r :=
  Finset.sum_le_sum fun r _ ↦ by
    by_cases hr : r ∈ z.1.support
    · exact mul_le_mul_of_nonneg_left (hfg r hr) (Realization.nonneg _ z r)
    · simp [Finsupp.notMem_support_iff.mp hr]

/-- Each subdivision map `ρ_k : I_{km, kn} → I_{m, n}` (`0 < k`) is a simplicial approximation to
the identity on `I²`: for every `y ∈ I^(Fin 2)`, `|ρ_k|(y) ∈ \mathrm{carr}_{I_{m, n}}(y)`. -/
theorem memClosedCarrier_subdivisionMap {m n k : ℕ} (hk : 0 < k) (y : I^(Fin 2)) :
    MemClosedCarrier (rectTriangulation m n)
      ((subdivisionMap k m n hk).realizationMap (cubeToRectTriangulation (k * m) (k * n) y))
      (cubeToRectTriangulation m n y) := by
  let zf := cubeToRectTriangulation (k * m) (k * n) y
  let zc := cubeToRectTriangulation m n y
  have hsupp_fst (M N : ℕ) : (cubeToRectTriangulation M N y).1.support.image Prod.fst =
      (unitToIntervalRealization M (y 0)).1.support := by
    rw [← support_fst_rectTriangulationProdHomeomorph,
      rectTriangulationProdHomeomorph_cubeToRectTriangulation]
  have hsupp_snd (M N : ℕ) : (cubeToRectTriangulation M N y).1.support.image Prod.snd =
      (unitToIntervalRealization N (y 1)).1.support := by
    rw [← support_snd_rectTriangulationProdHomeomorph,
      rectTriangulationProdHomeomorph_cubeToRectTriangulation]
  have hzf_fst := hsupp_fst (k * m) (k * n); have hzf_snd := hsupp_snd (k * m) (k * n)
  have hzc_fst := hsupp_fst m n; have hzc_snd := hsupp_snd m n
  rw [memClosedCarrier_iff_support_subset,
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
  intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  have hp₁ : p.1 ∈ (unitToIntervalRealization (k * m) (y 0)).1.support :=
    hzf_fst ▸ Finset.mem_image_of_mem Prod.fst hp
  have hp₂ : p.2 ∈ (unitToIntervalRealization (k * n) (y 1)).1.support :=
    hzf_snd ▸ Finset.mem_image_of_mem Prod.snd hp
  rcases interval_subdivide_dichotomy hk (y 0) with ⟨i, hi_supp, hi_map⟩ | ⟨i, hi_supp, hi_bd⟩
  · have hj_mem : intervalSubdivide k n hk p.2 ∈ zc.1.support.image Prod.snd := by
      rw [hzc_snd]
      rcases interval_subdivide_dichotomy hk (y 1) with ⟨j, hj_s, hj_m⟩ | ⟨j, hj_s, hj_b⟩
      · rw [hj_s, hj_m p.2 hp₂]; exact Finset.mem_singleton_self j
      · rw [hj_s, Finset.mem_insert, Finset.mem_singleton]
        exact div_mem_step_pair hk (hj_b p.2 hp₂)
    obtain ⟨r, hr, hr₂⟩ := Finset.mem_image.mp hj_mem
    have hr₁ : r.1 = i := Finset.mem_singleton.mp
      (by rw [← hi_supp, ← hzc_fst]; exact Finset.mem_image_of_mem Prod.fst hr)
    rw [subdivisionMap_apply, hi_map p.1 hp₁]
    exact (Prod.ext hr₁ hr₂ : r = (i, intervalSubdivide k n hk p.2)) ▸ hr
  · rcases interval_subdivide_dichotomy hk (y 1) with ⟨j, hj_supp, hj_map⟩ | ⟨j, hj_supp, hj_bd⟩
    · have hi_mem : intervalSubdivide k m hk p.1 ∈ zc.1.support.image Prod.fst := by
        rw [hzc_fst, hi_supp, Finset.mem_insert, Finset.mem_singleton]
        exact div_mem_step_pair hk (hi_bd p.1 hp₁)
      obtain ⟨r, hr, hr₁⟩ := Finset.mem_image.mp hi_mem
      have hr₂ : r.2 = j := Finset.mem_singleton.mp
        (by rw [← hj_supp, ← hzc_snd]; exact Finset.mem_image_of_mem Prod.snd hr)
      rw [subdivisionMap_apply, hj_map p.2 hp₂]
      exact (Prod.ext hr₁ hr₂ : r = (intervalSubdivide k m hk p.1, j)) ▸ hr
    · have hm : 0 < m := i.pos; have hn : 0 < n := j.pos
      have hkm : 0 < k * m := Nat.mul_pos hk hm; have hkn : 0 < k * n := Nat.mul_pos hk hn
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hzf_tri := mem_rectTriangulation.mp (support_mem _ zf)
      have hzc_chain := (mem_rectTriangulation.mp (support_mem _ zc)).2
      have hzc_box : ∀ r ∈ zc.1.support,
          (r.1 = i.castSucc ∨ r.1 = i.succ) ∧ (r.2 = j.castSucc ∨ r.2 = j.succ) := fun r hr ↦ by
        have h1 : r.1 ∈ ({i.castSucc, i.succ} : Finset _) := by
          rw [← hi_supp, ← hzc_fst]; exact Finset.mem_image_of_mem Prod.fst hr
        have h2 : r.2 ∈ ({j.castSucc, j.succ} : Finset _) := by
          rw [← hj_supp, ← hzc_snd]; exact Finset.mem_image_of_mem Prod.snd hr
        exact ⟨by simpa using h1, by simpa using h2⟩
      have hscale (M c : ℕ) (t : ℝ) : ((k * M : ℕ) : ℝ) * t - (k * (c + 1) : ℕ) =
          (k : ℝ) * ((M : ℝ) * t - c - 1) := by push_cast; ring
      rw [subdivisionMap_apply]
      rcases div_mem_step_pair hk (hi_bd p.1 hp₁) with ha_eq | ha_eq <;>
        rcases div_mem_step_pair hk (hj_bd p.2 hp₂) with hb_eq | hb_eq <;> rw [ha_eq, hb_eq]
      · obtain ⟨r₁, hr₁, hr₁_fst⟩ := Finset.mem_image.mp
          (by rw [hzc_fst, hi_supp]; exact Finset.mem_insert_self _ _)
        obtain ⟨r₂, hr₂, hr₂_snd⟩ := Finset.mem_image.mp
          (by rw [hzc_snd, hj_supp]; exact Finset.mem_insert_self _ _)
        rcases eq_or_ne r₁ r₂ with rfl | hne
        · exact (Prod.ext hr₁_fst hr₂_snd : r₁ = (i.castSucc, j.castSucc)) ▸ hr₁
        · rcases hzc_chain hr₁ hr₂ hne with hle | hle
          · have h2 := (hzc_box r₁ hr₁).2.resolve_right fun h ↦
              not_lt_of_ge (h ▸ hr₂_snd ▸ hle.2) j.castSucc_lt_succ
            exact (Prod.ext hr₁_fst h2 : r₁ = (i.castSucc, j.castSucc)) ▸ hr₁
          · have h1 := (hzc_box r₂ hr₂).1.resolve_right fun h ↦
              not_lt_of_ge (h ▸ hr₁_fst ▸ hle.1) i.castSucc_lt_succ
            exact (Prod.ext h1 hr₂_snd : r₂ = (i.castSucc, j.castSucc)) ▸ hr₂
      · have hdiag := fine_shifted_sum_lt zf (fun r ↦ r.2.val) (fun r ↦ r.1.val)
          (fun r hr ↦ (hj_bd r.2 (hzf_snd ▸ Finset.mem_image_of_mem Prod.snd hr)).2)
          (fun r hr ↦ (hi_bd r.1 (hzf_fst ▸ Finset.mem_image_of_mem Prod.fst hr)).2)
          (fun r hr q hq ↦ (hzf_tri.1.2 r hr q hq).2.1)
          (fun r hr q hq hne ↦ (hzf_tri.2 hr hq hne).imp
            (fun h ↦ ⟨Fin.le_def.mp h.2, Fin.le_def.mp h.1⟩)
            (fun h ↦ ⟨Fin.le_def.mp h.2, Fin.le_def.mp h.1⟩))
          hp (eq_mul_succ_of_subdivide_eq_succ hk (hj_bd p.2 hp₂).2 hb_eq)
          (lt_mul_succ_of_subdivide_eq_castSucc hk ha_eq)
        rw [rect_shifted_fst_sum hkm hkn y, rect_shifted_snd_sum hkm hkn y,
          hscale m i.val, hscale n j.val] at hdiag
        by_contra hnot
        have hsum := coarse_shifted_sum_le zc (fun r ↦ (r.2 : ℝ) - j.val)
          (fun r ↦ (r.1 : ℝ) - i.val) fun ⟨r₁, r₂⟩ hr ↦ by
            rcases hzc_box (r₁, r₂) hr with ⟨rfl | rfl, rfl | rfl⟩ <;> simp_all [zc]
        rw [rect_shifted_snd_sum hm hn y, rect_shifted_fst_sum hm hn y] at hsum
        linarith [lt_of_mul_lt_mul_left hdiag hk_pos.le]
      · have hdiag := fine_shifted_sum_lt zf (fun r ↦ r.1.val) (fun r ↦ r.2.val)
          (fun r hr ↦ (hi_bd r.1 (hzf_fst ▸ Finset.mem_image_of_mem Prod.fst hr)).2)
          (fun r hr ↦ (hj_bd r.2 (hzf_snd ▸ Finset.mem_image_of_mem Prod.snd hr)).2)
          (fun r hr q hq ↦ (hzf_tri.1.2 r hr q hq).1.1)
          (fun r hr q hq hne ↦ (hzf_tri.2 hr hq hne).imp
            (fun h ↦ ⟨Fin.le_def.mp h.1, Fin.le_def.mp h.2⟩)
            (fun h ↦ ⟨Fin.le_def.mp h.1, Fin.le_def.mp h.2⟩))
          hp (eq_mul_succ_of_subdivide_eq_succ hk (hi_bd p.1 hp₁).2 ha_eq)
          (lt_mul_succ_of_subdivide_eq_castSucc hk hb_eq)
        rw [rect_shifted_snd_sum hkm hkn y, rect_shifted_fst_sum hkm hkn y,
          hscale m i.val, hscale n j.val] at hdiag
        by_contra hnot
        have hsum := coarse_shifted_sum_le zc (fun r ↦ (r.1 : ℝ) - i.val)
          (fun r ↦ (r.2 : ℝ) - j.val) fun ⟨r₁, r₂⟩ hr ↦ by
            rcases hzc_box (r₁, r₂) hr with ⟨rfl | rfl, rfl | rfl⟩ <;> simp_all [zc]
        rw [rect_shifted_fst_sum hm hn y, rect_shifted_snd_sum hm hn y] at hsum
        linarith [lt_of_mul_lt_mul_left hdiag hk_pos.le]
      · obtain ⟨r₁, hr₁, hr₁_fst⟩ := Finset.mem_image.mp
          (by rw [hzc_fst, hi_supp]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        obtain ⟨r₂, hr₂, hr₂_snd⟩ := Finset.mem_image.mp
          (by rw [hzc_snd, hj_supp]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rcases eq_or_ne r₁ r₂ with rfl | hne
        · exact (Prod.ext hr₁_fst hr₂_snd : r₁ = (i.succ, j.succ)) ▸ hr₁
        · rcases hzc_chain hr₁ hr₂ hne with hle | hle
          · have h1 := (hzc_box r₂ hr₂).1.resolve_left fun h ↦
              not_lt_of_ge (hr₁_fst ▸ h ▸ hle.1) i.castSucc_lt_succ
            exact (Prod.ext h1 hr₂_snd : r₂ = (i.succ, j.succ)) ▸ hr₂
          · have h2 := (hzc_box r₁ hr₁).2.resolve_left fun h ↦
              not_lt_of_ge (hr₂_snd ▸ h ▸ hle.2) j.castSucc_lt_succ
            exact (Prod.ext hr₁_fst h2 : r₁ = (i.succ, j.succ)) ▸ hr₁

/-! ### 4. Subdivision Precomposition and Relative Homotopy-to-Contiguity -/

section SubdivideSphere
variable {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}

/-- Precompose a triangulated sphere `g` on `I_{m, n}` with `ρ_k` (`g ∘ ρ_k`). -/
def TriangulatedSphere.subdivide (g : TriangulatedSphere X x₀ m n) (k : ℕ) (hk : 0 < k) :
    TriangulatedSphere X x₀ (k * m) (k * n) :=
  TriangulatedSphere.ofMapsSubcomplex (g.toSimplicialMap.comp (subdivisionMap k m n hk))
    (g.mapsSubcomplex_rectBoundary.comp (mapsSubcomplex_rectBoundary_subdivisionMap k m n hk))

@[simp] theorem TriangulatedSphere.toSimplicialMap_subdivide (g : TriangulatedSphere X x₀ m n)
    (k : ℕ) (hk : 0 < k) :
    (g.subdivide k hk).toSimplicialMap = g.toSimplicialMap.comp (subdivisionMap k m n hk) := by
  simp [TriangulatedSphere.subdivide]

@[simp] theorem TriangulatedSphere.subdivide_apply (g : TriangulatedSphere X x₀ m n)
    (k : ℕ) (hk : 0 < k) (p : Fin (k * m + 1) × Fin (k * n + 1)) :
    g.subdivide k hk p = g (subdivisionMap k m n hk p) := by simp [TriangulatedSphere.subdivide]

/-- For any triangulated sphere `g : (I_{m, n}, ∂I_{m, n}) → (X, x₀)` and `0 < k`, the subdivided
sphere `g ∘ ρ_k` is a simplicial approximation to `|g|`. -/
theorem isSimplicialApproximation_subdivide (g : TriangulatedSphere X x₀ m n) (k : ℕ)
    (hk : 0 < k) : IsSimplicialApproximation (g.subdivide k hk) g.toGenLoop := fun y ↦ by
  rw [TriangulatedSphere.toGenLoop_apply, TriangulatedSphere.toGenLoop_apply,
    TriangulatedSphere.toSimplicialMap_subdivide, SimplicialMap.realizationMap_comp,
    ContinuousMap.comp_apply]
  exact MemClosedCarrier.realizationMap g.toSimplicialMap (memClosedCarrier_subdivisionMap hk y)

/-- Relative homotopy-to-contiguity theorem for triangulated spheres on an arbitrary abstract
simplicial complex `X`: if `|g|` and `|g'|` are homotopic relative to `∂I²`, then there exists
`k ≥ 2` such that `g ∘ ρ_k` and `g' ∘ ρ_k` belong to the same pair contiguity class relative to
`(rectBoundary (k * m) (k * n), ofVertex x₀)`. -/
theorem exists_subdivide_sameContiguityClassPair_of_homotopic
    {g g' : TriangulatedSphere X x₀ m n} (hH : GenLoop.Homotopic g.toGenLoop g'.toGenLoop) :
    ∃ (k : ℕ) (hk : 0 < k), 2 ≤ k ∧
      SameContiguityClassPair (rectBoundary (k * m) (k * n)) (ofVertex x₀)
        (g.subdivide k hk).toSimplicialMap (g'.subdivide k hk).toSimplicialMap := by
  have hrefl_of_eq {M N : ℕ} {a b : TriangulatedSphere X x₀ M N} (hab : a = b) :
      SameContiguityClassPair (rectBoundary M N) (ofVertex x₀)
        a.toSimplicialMap b.toSimplicialMap :=
    hab ▸ SameContiguityClassPair.of_areContiguousPair
      (TriangulatedSphere.areContiguousPair_of_areContiguous (.refl _))
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨2, Nat.zero_lt_two, le_rfl, hrefl_of_eq
      ((g.subdivide 2 Nat.zero_lt_two).eq_const_of_zero_left.trans
        (g'.subdivide 2 Nat.zero_lt_two).eq_const_of_zero_left.symm)⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨2, Nat.zero_lt_two, le_rfl, hrefl_of_eq
      ((g.subdivide 2 Nat.zero_lt_two).eq_const_of_zero_right.trans
        (g'.subdivide 2 Nat.zero_lt_two).eq_const_of_zero_right.symm)⟩
  obtain ⟨H⟩ := hH
  have hF : ∀ (t : unitInterval) {y : I^(Fin 2)}, y ∈ Cube.boundary (Fin 2) →
      H.toContinuousMap (t, y) = X.vertex x₀ :=
    fun t _ hy ↦ (H.eq_fst t hy).trans (GenLoop.boundary g.toGenLoop _ hy)
  obtain ⟨N, k, _, hk, hk₂, tStep, ht0, htN, hexists_common⟩ :=
    exists_family_slice_approximations hm hn H.toContinuousMap hF
  have hslice_zero : familySliceLoop H.toContinuousMap hF 0 = g.toGenLoop :=
    Subtype.ext (ContinuousMap.ext fun y ↦ H.apply_zero y)
  have hslice_one : familySliceLoop H.toContinuousMap hF 1 = g'.toGenLoop :=
    Subtype.ext (ContinuousMap.ext fun y ↦ H.apply_one y)
  have hchain (s : ℕ) : ∀ (hs : s ≤ N) (h : TriangulatedSphere X x₀ (k * m) (k * n)),
      IsSimplicialApproximation h (familySliceLoop H.toContinuousMap hF (tStep s hs)) →
      SameContiguityClassPair (rectBoundary (k * m) (k * n)) (ofVertex x₀)
        (g.subdivide k hk).toSimplicialMap h.toSimplicialMap := by
    induction s with
    | zero =>
      intro hs h hh; have ht0' : tStep 0 hs = 0 := ht0; rw [ht0', hslice_zero] at hh
      exact SameContiguityClassPair.of_areContiguousPair
        (areContiguousPair_of_isSimplicialApproximation
          (isSimplicialApproximation_subdivide g k hk) hh)
    | succ s ih =>
      intro hs h hh; have hs_lt : s < N := Nat.lt_of_succ_le hs
      obtain ⟨G, hG₀, hG₁⟩ := hexists_common s hs_lt
      exact (ih hs_lt.le G hG₀).trans (SameContiguityClassPair.of_areContiguousPair
        (areContiguousPair_of_isSimplicialApproximation hG₁ hh))
  refine ⟨k, hk, hk₂, hchain N le_rfl (g'.subdivide k hk) ?_⟩
  rw [htN, hslice_one]; exact isSimplicialApproximation_subdivide g' k hk
end SubdivideSphere

end
end Papers.arxiv_2503_23651
