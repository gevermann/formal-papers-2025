module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sanjay Mishra, "Simplicial Homology Groups", arXiv:2511.03326, https://arxiv.org/abs/2511.03326.
Original paper copyright (c) 2025 Sanjay Mishra, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import TauCeti.AlgebraicTopology.SimplicialComplex.Cell

import Mathlib.Data.Fintype.Powerset

/-!
# Concrete Simplicial Complexes for Simplicial Homology (`arXiv:2511.03326`)

Concrete finite abstract simplicial complexes on `Fin 2`, `Fin 3`, and `Fin 4` appearing in the
worked examples of *Simplicial Homology Groups*
(`5HomologyGroups.tex`), together with face-membership
characterizations, finiteness witnesses, exact cell-vanishing bounds, explicit face enumerations,
and subcomplex inclusions.

## Main declarations

- **One-simplex on `Fin 2`**:
  - `Papers.arxiv_2511_03326.oneSimplexComplex`,
    `Papers.arxiv_2511_03326.oneSimplexComplex_def`,
    `Papers.arxiv_2511_03326.mem_oneSimplexComplex_iff`,
    `Papers.arxiv_2511_03326.oneSimplexComplex_faces_finite`,
    `Papers.arxiv_2511_03326.isEmpty_realizationCell_oneSimplexComplex`.
- **Triangle complexes and two-edge subcomplex on `Fin 3`**:
  - `Papers.arxiv_2511_03326.triangleBoundaryComplex`,
    `Papers.arxiv_2511_03326.triangleBoundaryComplex_def`,
    `Papers.arxiv_2511_03326.mem_triangleBoundaryComplex_iff`,
    `Papers.arxiv_2511_03326.triangleBoundaryComplex_faces_finite`,
    `Papers.arxiv_2511_03326.isEmpty_realizationCell_triangleBoundaryComplex`.
  - `Papers.arxiv_2511_03326.filledTriangleComplex`,
    `Papers.arxiv_2511_03326.filledTriangleComplex_def`,
    `Papers.arxiv_2511_03326.mem_filledTriangleComplex_iff`,
    `Papers.arxiv_2511_03326.filledTriangleComplex_faces_finite`,
    `Papers.arxiv_2511_03326.isEmpty_realizationCell_filledTriangleComplex`,
    `Papers.arxiv_2511_03326.triangleBoundaryComplex_le_filledTriangleComplex`.
  - `Papers.arxiv_2511_03326.twoEdgeSubcomplex`,
    `Papers.arxiv_2511_03326.twoEdgeSubcomplex_def`,
    `Papers.arxiv_2511_03326.mem_twoEdgeSubcomplex_iff`,
    `Papers.arxiv_2511_03326.twoEdgeSubcomplex_faces_finite`,
    `Papers.arxiv_2511_03326.isEmpty_realizationCell_twoEdgeSubcomplex`,
    `Papers.arxiv_2511_03326.twoEdgeSubcomplex_le_triangleBoundaryComplex`.
- **Tetrahedron, square boundary, and triangulated square on `Fin 4`**:
  - `Papers.arxiv_2511_03326.tetrahedronComplex`,
    `Papers.arxiv_2511_03326.tetrahedronComplex_def`,
    `Papers.arxiv_2511_03326.mem_tetrahedronComplex_iff`,
    `Papers.arxiv_2511_03326.tetrahedronComplex_faces_finite`,
    `Papers.arxiv_2511_03326.isEmpty_realizationCell_tetrahedronComplex`.
  - `Papers.arxiv_2511_03326.squareBoundaryComplex`,
    `Papers.arxiv_2511_03326.squareBoundaryComplex_def`,
    `Papers.arxiv_2511_03326.mem_squareBoundaryComplex_iff`,
    `Papers.arxiv_2511_03326.squareBoundaryComplex_faces_finite`,
    `Papers.arxiv_2511_03326.isEmpty_realizationCell_squareBoundaryComplex`.
  - `Papers.arxiv_2511_03326.triangulatedSquareComplex`,
    `Papers.arxiv_2511_03326.triangulatedSquareComplex_def`,
    `Papers.arxiv_2511_03326.mem_triangulatedSquareComplex_iff`,
    `Papers.arxiv_2511_03326.triangulatedSquareComplex_faces_finite`,
    `Papers.arxiv_2511_03326.isEmpty_realizationCell_triangulatedSquareComplex`,
    `Papers.arxiv_2511_03326.squareBoundaryComplex_le_triangulatedSquareComplex`,
    `Papers.arxiv_2511_03326.triangulatedSquareComplex_le_tetrahedronComplex`.

## Source correspondence

- `5HomologyGroups.tex`:
  - Example 2.6 (*Oriented 1-Simplex*) and Example 4.1
    (*Computation of Boundary Operator for 1-simplex*): `oneSimplexComplex`.
  - Example 3.2 (*Elementary 1-chains and Basis of $C_1(K)$*) and Example 6.4
    (for Definition 6.1, *Chain carried by Subcomplex*): `triangleBoundaryComplex`,
    `twoEdgeSubcomplex`, `twoEdgeSubcomplex_le_triangleBoundaryComplex`.
  - Example 2.7 (*Oriented 2-Simplex*), Example 5.3 (*1-Boundary on a Triangle*),
    and Example 6.7 (*Chain Homologous to Zero*): `filledTriangleComplex`.
  - Example 3.1 (*$p$-chain on Simplicial Complex*) and Example 5.4
    (*2-Boundaries of a Tetrahedron*): `tetrahedronComplex`.
  - Example 6.2 (*Homology Group of Boundary of Square*): `squareBoundaryComplex`.
  - Example 6.3 (*Homology Group of Triangulated Boundary of Square*):
    `triangulatedSquareComplex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_03326

open AbstractSimplicialComplex

/-! ### 1. One-simplex on two vertices (`Fin 2`) -/

section OneSimplex

/-- The standard `1`-simplex complex on `Fin 2`, consisting of the two vertices `{0}`, `{1}` and
the single edge `{0, 1}`. -/
@[expose, nolint defsWithUnderscore]
def oneSimplexComplex : AbstractSimplicialComplex (Fin 2) := ⊤

/-- Definitional equation for `oneSimplexComplex`. -/
theorem oneSimplexComplex_def :
    oneSimplexComplex = (⊤ : AbstractSimplicialComplex (Fin 2)) := rfl

/-- Membership characterization for `oneSimplexComplex`: a finite set `σ : Finset (Fin 2)` is a
face iff it is nonempty. -/
@[simp, grind =]
theorem mem_oneSimplexComplex_iff {σ : Finset (Fin 2)} :
    σ ∈ oneSimplexComplex ↔ σ.Nonempty := Iff.rfl

/-- `oneSimplexComplex` has finitely many faces. -/
theorem oneSimplexComplex_faces_finite : oneSimplexComplex.faces.Finite :=
  Set.toFinite _

/-- `oneSimplexComplex` has no `n`-cells for `n ≥ 2`. -/
theorem isEmpty_realizationCell_oneSimplexComplex {n : ℕ} (hn : 2 ≤ n) :
    IsEmpty (RealizationCell oneSimplexComplex n) :=
  ⟨fun c ↦ by have := (Finset.card_le_univ c.1.1).trans_eq (Fintype.card_fin 2); have := c.2; omega⟩

/-- The edge `{0, 1}` is a face of `oneSimplexComplex`. -/
theorem pair_zero_one_mem_oneSimplexComplex :
    ({0, 1} : Finset (Fin 2)) ∈ oneSimplexComplex := by
  rw [mem_oneSimplexComplex_iff]; decide

/-- The `0`-faces of `oneSimplexComplex` are `{0}` and `{1}`. -/
theorem mem_oneSimplexComplex_card_one_iff {σ : Finset (Fin 2)} :
    (σ ∈ oneSimplexComplex ∧ σ.card = 1) ↔ σ = {0} ∨ σ = {1} := by
  rw [mem_oneSimplexComplex_iff]; revert σ; decide

/-- The unique `1`-face of `oneSimplexComplex` is `{0, 1}`. -/
theorem mem_oneSimplexComplex_card_two_iff {σ : Finset (Fin 2)} :
    (σ ∈ oneSimplexComplex ∧ σ.card = 2) ↔ σ = {0, 1} := by
  rw [mem_oneSimplexComplex_iff]; revert σ; decide

end OneSimplex

/-! ### 2. Triangle boundary, filled triangle, and two-edge subcomplex (`Fin 3`) -/

section Triangle

/-- The boundary of a triangle on `Fin 3`, consisting of the three vertices `{0}`, `{1}`, `{2}`
and the three edges `{0, 1}`, `{1, 2}`, `{0, 2}`, with no `2`-simplices. -/
@[expose, nolint defsWithUnderscore]
def triangleBoundaryComplex : AbstractSimplicialComplex (Fin 3) where
  faces := {σ : Finset (Fin 3) | σ.Nonempty ∧ σ.card ≤ 2}
  isRelLowerSet_faces := fun {_} ⟨hne, hcard⟩ ↦
    ⟨hne, fun {_} hsub hτne ↦ ⟨hτne, (Finset.card_le_card hsub).trans hcard⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by simp⟩

/-- Definitional equation for `triangleBoundaryComplex`. -/
theorem triangleBoundaryComplex_def :
    triangleBoundaryComplex.faces = {σ : Finset (Fin 3) | σ.Nonempty ∧ σ.card ≤ 2} := rfl

/-- Membership characterization for `triangleBoundaryComplex`: a finite
set `σ : Finset (Fin 3)` is a face iff it is nonempty and has cardinality at most `2`. -/
@[simp, grind =]
theorem mem_triangleBoundaryComplex_iff {σ : Finset (Fin 3)} :
    σ ∈ triangleBoundaryComplex ↔ σ.Nonempty ∧ σ.card ≤ 2 := Iff.rfl

/-- `triangleBoundaryComplex` has finitely many faces. -/
theorem triangleBoundaryComplex_faces_finite : triangleBoundaryComplex.faces.Finite :=
  Set.toFinite _

/-- Every face of `triangleBoundaryComplex` has cardinality at most `2`. -/
theorem card_le_two_of_mem_triangleBoundaryComplex {σ : Finset (Fin 3)}
    (hσ : σ ∈ triangleBoundaryComplex) : σ.card ≤ 2 :=
  (mem_triangleBoundaryComplex_iff.mp hσ).2

/-- `triangleBoundaryComplex` has no `n`-cells for `n ≥ 2`. -/
theorem isEmpty_realizationCell_triangleBoundaryComplex {n : ℕ} (hn : 2 ≤ n) :
    IsEmpty (RealizationCell triangleBoundaryComplex n) :=
  ⟨fun c ↦ by have := card_le_two_of_mem_triangleBoundaryComplex c.1.2; have := c.2; omega⟩

/-- The edge `{0, 1}` belongs to `triangleBoundaryComplex`. -/
theorem pair_zero_one_mem_triangleBoundaryComplex :
    ({0, 1} : Finset (Fin 3)) ∈ triangleBoundaryComplex := by
  rw [mem_triangleBoundaryComplex_iff]; decide

/-- The edge `{1, 2}` belongs to `triangleBoundaryComplex`. -/
theorem pair_one_two_mem_triangleBoundaryComplex :
    ({1, 2} : Finset (Fin 3)) ∈ triangleBoundaryComplex := by
  rw [mem_triangleBoundaryComplex_iff]; decide

/-- The edge `{0, 2}` belongs to `triangleBoundaryComplex`. -/
theorem pair_zero_two_mem_triangleBoundaryComplex :
    ({0, 2} : Finset (Fin 3)) ∈ triangleBoundaryComplex := by
  rw [mem_triangleBoundaryComplex_iff]; decide

/-- The `2`-simplex `{0, 1, 2}` does not belong to `triangleBoundaryComplex`. -/
theorem triple_notMem_triangleBoundaryComplex :
    ({0, 1, 2} : Finset (Fin 3)) ∉ triangleBoundaryComplex := by
  rw [mem_triangleBoundaryComplex_iff]; decide

/-- Facet-inclusion characterization of `triangleBoundaryComplex`: a nonempty subset of `Fin 3` is
a face iff it is contained in `{0, 1}`, `{1, 2}`, or `{0, 2}`. -/
theorem mem_triangleBoundaryComplex_iff_subset {σ : Finset (Fin 3)} :
    σ ∈ triangleBoundaryComplex ↔
      σ.Nonempty ∧ (σ ⊆ {0, 1} ∨ σ ⊆ {1, 2} ∨ σ ⊆ {0, 2}) := by
  rw [mem_triangleBoundaryComplex_iff]; revert σ; decide

/-- The `0`-faces of `triangleBoundaryComplex` are `{0}`, `{1}`, and `{2}`. -/
theorem mem_triangleBoundaryComplex_card_one_iff {σ : Finset (Fin 3)} :
    (σ ∈ triangleBoundaryComplex ∧ σ.card = 1) ↔ σ = {0} ∨ σ = {1} ∨ σ = {2} := by
  rw [mem_triangleBoundaryComplex_iff]; revert σ; decide

/-- The `1`-faces of `triangleBoundaryComplex` are `{0, 1}`, `{1, 2}`, and `{0, 2}`. -/
theorem mem_triangleBoundaryComplex_card_two_iff {σ : Finset (Fin 3)} :
    (σ ∈ triangleBoundaryComplex ∧ σ.card = 2) ↔
      σ = {0, 1} ∨ σ = {1, 2} ∨ σ = {0, 2} := by
  rw [mem_triangleBoundaryComplex_iff]; revert σ; decide

/-- The filled triangle (`2`-simplex) on `Fin 3`, consisting of all nonempty subsets of
`{0, 1, 2}` (three vertices, three edges, and one triangle). -/
@[expose, nolint defsWithUnderscore]
def filledTriangleComplex : AbstractSimplicialComplex (Fin 3) := ⊤

/-- Definitional equation for `filledTriangleComplex`. -/
theorem filledTriangleComplex_def :
    filledTriangleComplex = (⊤ : AbstractSimplicialComplex (Fin 3)) := rfl

/-- Membership characterization for `filledTriangleComplex`: a finite set `σ : Finset (Fin 3)` is
a face iff it is nonempty. -/
@[simp, grind =]
theorem mem_filledTriangleComplex_iff {σ : Finset (Fin 3)} :
    σ ∈ filledTriangleComplex ↔ σ.Nonempty := Iff.rfl

/-- `filledTriangleComplex` has finitely many faces. -/
theorem filledTriangleComplex_faces_finite : filledTriangleComplex.faces.Finite :=
  Set.toFinite _

/-- `filledTriangleComplex` has no `n`-cells for `n ≥ 3`. -/
theorem isEmpty_realizationCell_filledTriangleComplex {n : ℕ} (hn : 3 ≤ n) :
    IsEmpty (RealizationCell filledTriangleComplex n) :=
  ⟨fun c ↦ by have := (Finset.card_le_univ c.1.1).trans_eq (Fintype.card_fin 3); have := c.2; omega⟩

/-- The edge `{0, 1}` belongs to `filledTriangleComplex`. -/
theorem pair_zero_one_mem_filledTriangleComplex :
    ({0, 1} : Finset (Fin 3)) ∈ filledTriangleComplex := by
  rw [mem_filledTriangleComplex_iff]; decide

/-- The edge `{1, 2}` belongs to `filledTriangleComplex`. -/
theorem pair_one_two_mem_filledTriangleComplex :
    ({1, 2} : Finset (Fin 3)) ∈ filledTriangleComplex := by
  rw [mem_filledTriangleComplex_iff]; decide

/-- The edge `{0, 2}` belongs to `filledTriangleComplex`. -/
theorem pair_zero_two_mem_filledTriangleComplex :
    ({0, 2} : Finset (Fin 3)) ∈ filledTriangleComplex := by
  rw [mem_filledTriangleComplex_iff]; decide

/-- The `2`-simplex `{0, 1, 2}` belongs to `filledTriangleComplex`. -/
theorem triple_mem_filledTriangleComplex :
    ({0, 1, 2} : Finset (Fin 3)) ∈ filledTriangleComplex := by
  rw [mem_filledTriangleComplex_iff]; decide

/-- The `0`-faces of `filledTriangleComplex` are `{0}`, `{1}`, and `{2}`. -/
theorem mem_filledTriangleComplex_card_one_iff {σ : Finset (Fin 3)} :
    (σ ∈ filledTriangleComplex ∧ σ.card = 1) ↔ σ = {0} ∨ σ = {1} ∨ σ = {2} := by
  rw [mem_filledTriangleComplex_iff]; revert σ; decide

/-- The `1`-faces of `filledTriangleComplex` are `{0, 1}`, `{1, 2}`, and `{0, 2}`. -/
theorem mem_filledTriangleComplex_card_two_iff {σ : Finset (Fin 3)} :
    (σ ∈ filledTriangleComplex ∧ σ.card = 2) ↔
      σ = {0, 1} ∨ σ = {1, 2} ∨ σ = {0, 2} := by
  rw [mem_filledTriangleComplex_iff]; revert σ; decide

/-- The unique `2`-face of `filledTriangleComplex` is `{0, 1, 2}`. -/
theorem mem_filledTriangleComplex_card_three_iff {σ : Finset (Fin 3)} :
    (σ ∈ filledTriangleComplex ∧ σ.card = 3) ↔ σ = {0, 1, 2} := by
  rw [mem_filledTriangleComplex_iff]; revert σ; decide

/-- `triangleBoundaryComplex` is a subcomplex of `filledTriangleComplex`. -/
theorem triangleBoundaryComplex_le_filledTriangleComplex :
    triangleBoundaryComplex ≤ filledTriangleComplex :=
  fun _ hσ ↦ mem_filledTriangleComplex_iff.mpr (mem_triangleBoundaryComplex_iff.mp hσ).1

/-- `triangleBoundaryComplex` is a strict subcomplex of `filledTriangleComplex`. -/
theorem triangleBoundaryComplex_lt_filledTriangleComplex :
    triangleBoundaryComplex < filledTriangleComplex :=
  lt_of_le_of_ne triangleBoundaryComplex_le_filledTriangleComplex fun h ↦
    triple_notMem_triangleBoundaryComplex (h ▸ triple_mem_filledTriangleComplex)

/-- The two-edge subcomplex of `triangleBoundaryComplex` on `Fin 3`, consisting of the three
vertices `{0}`, `{1}`, `{2}` and the two edges `{0, 1}`, `{1, 2}`. -/
@[expose, nolint defsWithUnderscore]
def twoEdgeSubcomplex : AbstractSimplicialComplex (Fin 3) where
  faces := {σ : Finset (Fin 3) | σ.Nonempty ∧ (σ ⊆ {0, 1} ∨ σ ⊆ {1, 2})}
  isRelLowerSet_faces := fun {_} ⟨hne, hsub⟩ ↦
    ⟨hne, fun {_} hτσ hτne ↦
      ⟨hτne, hsub.elim (fun h ↦ Or.inl (hτσ.trans h)) (fun h ↦ Or.inr (hτσ.trans h))⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by
    simpa only [Finset.singleton_subset_iff] using
      (by decide : ∀ x : Fin 3, x ∈ ({0, 1} : Finset (Fin 3)) ∨ x ∈ ({1, 2} : Finset (Fin 3))) v⟩

/-- Definitional equation for `twoEdgeSubcomplex`. -/
theorem twoEdgeSubcomplex_def :
    twoEdgeSubcomplex.faces =
      {σ : Finset (Fin 3) | σ.Nonempty ∧ (σ ⊆ {0, 1} ∨ σ ⊆ {1, 2})} := rfl

/-- Membership characterization for `twoEdgeSubcomplex`: a finite set `σ : Finset (Fin 3)` is a
face iff it is nonempty and contained in `{0, 1}` or `{1, 2}`. -/
@[simp, grind =]
theorem mem_twoEdgeSubcomplex_iff {σ : Finset (Fin 3)} :
    σ ∈ twoEdgeSubcomplex ↔ σ.Nonempty ∧ (σ ⊆ {0, 1} ∨ σ ⊆ {1, 2}) := Iff.rfl

/-- `twoEdgeSubcomplex` has finitely many faces. -/
theorem twoEdgeSubcomplex_faces_finite : twoEdgeSubcomplex.faces.Finite :=
  Set.toFinite _

/-- Every face of `twoEdgeSubcomplex` has cardinality at most `2`. -/
theorem card_le_two_of_mem_twoEdgeSubcomplex {σ : Finset (Fin 3)}
    (hσ : σ ∈ twoEdgeSubcomplex) : σ.card ≤ 2 := by
  rcases (mem_twoEdgeSubcomplex_iff.mp hσ).2 with h | h <;>
    exact (Finset.card_le_card h).trans (by decide)

/-- `twoEdgeSubcomplex` has no `n`-cells for `n ≥ 2`. -/
theorem isEmpty_realizationCell_twoEdgeSubcomplex {n : ℕ} (hn : 2 ≤ n) :
    IsEmpty (RealizationCell twoEdgeSubcomplex n) :=
  ⟨fun c ↦ by have := card_le_two_of_mem_twoEdgeSubcomplex c.1.2; have := c.2; omega⟩

/-- The edge `{0, 1}` belongs to `twoEdgeSubcomplex`. -/
theorem pair_zero_one_mem_twoEdgeSubcomplex :
    ({0, 1} : Finset (Fin 3)) ∈ twoEdgeSubcomplex := by
  rw [mem_twoEdgeSubcomplex_iff]; decide

/-- The edge `{1, 2}` belongs to `twoEdgeSubcomplex`. -/
theorem pair_one_two_mem_twoEdgeSubcomplex :
    ({1, 2} : Finset (Fin 3)) ∈ twoEdgeSubcomplex := by
  rw [mem_twoEdgeSubcomplex_iff]; decide

/-- The edge `{0, 2}` does not belong to `twoEdgeSubcomplex`. -/
theorem pair_zero_two_notMem_twoEdgeSubcomplex :
    ({0, 2} : Finset (Fin 3)) ∉ twoEdgeSubcomplex := by
  rw [mem_twoEdgeSubcomplex_iff]; decide

/-- The `2`-simplex `{0, 1, 2}` does not belong to `twoEdgeSubcomplex`. -/
theorem triple_notMem_twoEdgeSubcomplex :
    ({0, 1, 2} : Finset (Fin 3)) ∉ twoEdgeSubcomplex := by
  rw [mem_twoEdgeSubcomplex_iff]; decide

/-- The `0`-faces of `twoEdgeSubcomplex` are `{0}`, `{1}`, and `{2}`. -/
theorem mem_twoEdgeSubcomplex_card_one_iff {σ : Finset (Fin 3)} :
    (σ ∈ twoEdgeSubcomplex ∧ σ.card = 1) ↔ σ = {0} ∨ σ = {1} ∨ σ = {2} := by
  rw [mem_twoEdgeSubcomplex_iff]; revert σ; decide

/-- The `1`-faces of `twoEdgeSubcomplex` are `{0, 1}` and `{1, 2}`. -/
theorem mem_twoEdgeSubcomplex_card_two_iff {σ : Finset (Fin 3)} :
    (σ ∈ twoEdgeSubcomplex ∧ σ.card = 2) ↔ σ = {0, 1} ∨ σ = {1, 2} := by
  rw [mem_twoEdgeSubcomplex_iff]; revert σ; decide

/-- `twoEdgeSubcomplex` is a subcomplex of `triangleBoundaryComplex`. -/
theorem twoEdgeSubcomplex_le_triangleBoundaryComplex :
    twoEdgeSubcomplex ≤ triangleBoundaryComplex := fun _ hσ ↦
  mem_triangleBoundaryComplex_iff.mpr
    ⟨(mem_twoEdgeSubcomplex_iff.mp hσ).1, card_le_two_of_mem_twoEdgeSubcomplex hσ⟩

/-- `twoEdgeSubcomplex` is a strict subcomplex of `triangleBoundaryComplex`. -/
theorem twoEdgeSubcomplex_lt_triangleBoundaryComplex :
    twoEdgeSubcomplex < triangleBoundaryComplex :=
  lt_of_le_of_ne twoEdgeSubcomplex_le_triangleBoundaryComplex fun h ↦
    pair_zero_two_notMem_twoEdgeSubcomplex (h ▸ pair_zero_two_mem_triangleBoundaryComplex)

end Triangle

/-! ### 3. Tetrahedron, square boundary, and triangulated square (`Fin 4`) -/

section TetrahedronAndSquare

/-- The full tetrahedron (`3`-simplex) complex on `Fin 4`, consisting of all `15` nonempty
subsets of `{0, 1, 2, 3}` (`4` vertices, `6` edges, `4` triangles, and `1` tetrahedron). -/
@[expose, nolint defsWithUnderscore]
def tetrahedronComplex : AbstractSimplicialComplex (Fin 4) := ⊤

/-- Definitional equation for `tetrahedronComplex`. -/
theorem tetrahedronComplex_def :
    tetrahedronComplex = (⊤ : AbstractSimplicialComplex (Fin 4)) := rfl

/-- Membership characterization for `tetrahedronComplex`: a finite set `σ : Finset (Fin 4)` is a
face iff it is nonempty. -/
@[simp, grind =]
theorem mem_tetrahedronComplex_iff {σ : Finset (Fin 4)} :
    σ ∈ tetrahedronComplex ↔ σ.Nonempty := Iff.rfl

/-- `tetrahedronComplex` has finitely many faces. -/
theorem tetrahedronComplex_faces_finite : tetrahedronComplex.faces.Finite :=
  Set.toFinite _

/-- `tetrahedronComplex` has no `n`-cells for `n ≥ 4`. -/
theorem isEmpty_realizationCell_tetrahedronComplex {n : ℕ} (hn : 4 ≤ n) :
    IsEmpty (RealizationCell tetrahedronComplex n) :=
  ⟨fun c ↦ by have := (Finset.card_le_univ c.1.1).trans_eq (Fintype.card_fin 4); have := c.2; omega⟩

/-- Every pair `{a, b}` of vertices in `Fin 4` spans a face of `tetrahedronComplex`. -/
theorem pair_mem_tetrahedronComplex (a b : Fin 4) :
    ({a, b} : Finset (Fin 4)) ∈ tetrahedronComplex :=
  mem_tetrahedronComplex_iff.mpr (Finset.insert_nonempty a {b})

/-- Every triple `{a, b, c}` of vertices in `Fin 4` spans a face of `tetrahedronComplex`. -/
theorem triple_mem_tetrahedronComplex (a b c : Fin 4) :
    ({a, b, c} : Finset (Fin 4)) ∈ tetrahedronComplex :=
  mem_tetrahedronComplex_iff.mpr (Finset.insert_nonempty a {b, c})

/-- The `3`-simplex `{0, 1, 2, 3}` belongs to `tetrahedronComplex`. -/
theorem quad_mem_tetrahedronComplex :
    ({0, 1, 2, 3} : Finset (Fin 4)) ∈ tetrahedronComplex := by
  rw [mem_tetrahedronComplex_iff]; decide

/-- The `0`-faces of `tetrahedronComplex` are `{0}`, `{1}`, `{2}`, and `{3}`. -/
theorem mem_tetrahedronComplex_card_one_iff {σ : Finset (Fin 4)} :
    (σ ∈ tetrahedronComplex ∧ σ.card = 1) ↔
      σ = {0} ∨ σ = {1} ∨ σ = {2} ∨ σ = {3} := by
  rw [mem_tetrahedronComplex_iff]; revert σ; decide

/-- The `1`-faces of `tetrahedronComplex` are the six edges `{0, 1}`, `{0, 2}`, `{0, 3}`,
`{1, 2}`, `{1, 3}`, `{2, 3}`. -/
theorem mem_tetrahedronComplex_card_two_iff {σ : Finset (Fin 4)} :
    (σ ∈ tetrahedronComplex ∧ σ.card = 2) ↔
      σ = {0, 1} ∨ σ = {0, 2} ∨ σ = {0, 3} ∨ σ = {1, 2} ∨ σ = {1, 3} ∨ σ = {2, 3} := by
  rw [mem_tetrahedronComplex_iff]; revert σ; decide

/-- The `2`-faces of `tetrahedronComplex` are the four triangles `{0, 1, 2}`, `{0, 1, 3}`,
`{0, 2, 3}`, `{1, 2, 3}`. -/
theorem mem_tetrahedronComplex_card_three_iff {σ : Finset (Fin 4)} :
    (σ ∈ tetrahedronComplex ∧ σ.card = 3) ↔
      σ = {0, 1, 2} ∨ σ = {0, 1, 3} ∨ σ = {0, 2, 3} ∨ σ = {1, 2, 3} := by
  rw [mem_tetrahedronComplex_iff]; revert σ; decide

/-- The unique `3`-face of `tetrahedronComplex` is `{0, 1, 2, 3}`. -/
theorem mem_tetrahedronComplex_card_four_iff {σ : Finset (Fin 4)} :
    (σ ∈ tetrahedronComplex ∧ σ.card = 4) ↔ σ = {0, 1, 2, 3} := by
  rw [mem_tetrahedronComplex_iff]; revert σ; decide

/-- The boundary of a square on `Fin 4`, consisting of the four vertices `{0}`, `{1}`, `{2}`,
`{3}` and the four edges `{0, 1}`, `{1, 2}`, `{2, 3}`, `{0, 3}`, with no `2`-simplices. -/
@[expose, nolint defsWithUnderscore]
def squareBoundaryComplex : AbstractSimplicialComplex (Fin 4) where
  faces := {σ : Finset (Fin 4) |
    σ.Nonempty ∧ (σ ⊆ {0, 1} ∨ σ ⊆ {1, 2} ∨ σ ⊆ {2, 3} ∨ σ ⊆ {0, 3})}
  isRelLowerSet_faces := fun {_} ⟨hne, hsub⟩ ↦
    ⟨hne, fun {_} hτσ hτne ↦ ⟨hτne, by
      rcases hsub with h | h | h | h
      · exact Or.inl (hτσ.trans h)
      · exact Or.inr (Or.inl (hτσ.trans h))
      · exact Or.inr (Or.inr (Or.inl (hτσ.trans h)))
      · exact Or.inr (Or.inr (Or.inr (hτσ.trans h)))⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by
    simpa only [Finset.singleton_subset_iff] using
      (by decide : ∀ x : Fin 4, x ∈ ({0, 1} : Finset (Fin 4)) ∨ x ∈ ({1, 2} : Finset (Fin 4)) ∨
        x ∈ ({2, 3} : Finset (Fin 4)) ∨ x ∈ ({0, 3} : Finset (Fin 4))) v⟩

/-- Definitional equation for `squareBoundaryComplex`. -/
theorem squareBoundaryComplex_def :
    squareBoundaryComplex.faces = {σ : Finset (Fin 4) |
      σ.Nonempty ∧ (σ ⊆ {0, 1} ∨ σ ⊆ {1, 2} ∨ σ ⊆ {2, 3} ∨ σ ⊆ {0, 3})} := rfl

/-- Membership characterization for `squareBoundaryComplex`: a finite set `σ : Finset (Fin 4)` is
a face iff it is nonempty and contained in `{0, 1}`, `{1, 2}`, `{2, 3}`, or `{0, 3}`. -/
@[simp, grind =]
theorem mem_squareBoundaryComplex_iff {σ : Finset (Fin 4)} :
    σ ∈ squareBoundaryComplex ↔
      σ.Nonempty ∧ (σ ⊆ {0, 1} ∨ σ ⊆ {1, 2} ∨ σ ⊆ {2, 3} ∨ σ ⊆ {0, 3}) := Iff.rfl

/-- `squareBoundaryComplex` has finitely many faces. -/
theorem squareBoundaryComplex_faces_finite : squareBoundaryComplex.faces.Finite :=
  Set.toFinite _

/-- Every face of `squareBoundaryComplex` has cardinality at most `2`. -/
theorem card_le_two_of_mem_squareBoundaryComplex {σ : Finset (Fin 4)}
    (hσ : σ ∈ squareBoundaryComplex) : σ.card ≤ 2 := by
  rcases (mem_squareBoundaryComplex_iff.mp hσ).2 with h | h | h | h <;>
    exact (Finset.card_le_card h).trans (by decide)

/-- `squareBoundaryComplex` has no `n`-cells for `n ≥ 2`. -/
theorem isEmpty_realizationCell_squareBoundaryComplex {n : ℕ} (hn : 2 ≤ n) :
    IsEmpty (RealizationCell squareBoundaryComplex n) :=
  ⟨fun c ↦ by have := card_le_two_of_mem_squareBoundaryComplex c.1.2; have := c.2; omega⟩

/-- The edge `{0, 1}` belongs to `squareBoundaryComplex`. -/
theorem pair_zero_one_mem_squareBoundaryComplex :
    ({0, 1} : Finset (Fin 4)) ∈ squareBoundaryComplex := by
  rw [mem_squareBoundaryComplex_iff]; decide

/-- The edge `{1, 2}` belongs to `squareBoundaryComplex`. -/
theorem pair_one_two_mem_squareBoundaryComplex :
    ({1, 2} : Finset (Fin 4)) ∈ squareBoundaryComplex := by
  rw [mem_squareBoundaryComplex_iff]; decide

/-- The edge `{2, 3}` belongs to `squareBoundaryComplex`. -/
theorem pair_two_three_mem_squareBoundaryComplex :
    ({2, 3} : Finset (Fin 4)) ∈ squareBoundaryComplex := by
  rw [mem_squareBoundaryComplex_iff]; decide

/-- The edge `{0, 3}` belongs to `squareBoundaryComplex`. -/
theorem pair_zero_three_mem_squareBoundaryComplex :
    ({0, 3} : Finset (Fin 4)) ∈ squareBoundaryComplex := by
  rw [mem_squareBoundaryComplex_iff]; decide

/-- The diagonal `{0, 2}` does not belong to `squareBoundaryComplex`. -/
theorem pair_zero_two_notMem_squareBoundaryComplex :
    ({0, 2} : Finset (Fin 4)) ∉ squareBoundaryComplex := by
  rw [mem_squareBoundaryComplex_iff]; decide

/-- The diagonal `{1, 3}` does not belong to `squareBoundaryComplex`. -/
theorem pair_one_three_notMem_squareBoundaryComplex :
    ({1, 3} : Finset (Fin 4)) ∉ squareBoundaryComplex := by
  rw [mem_squareBoundaryComplex_iff]; decide

/-- The `0`-faces of `squareBoundaryComplex` are `{0}`, `{1}`, `{2}`, and `{3}`. -/
theorem mem_squareBoundaryComplex_card_one_iff {σ : Finset (Fin 4)} :
    (σ ∈ squareBoundaryComplex ∧ σ.card = 1) ↔
      σ = {0} ∨ σ = {1} ∨ σ = {2} ∨ σ = {3} := by
  rw [mem_squareBoundaryComplex_iff]; revert σ; decide

/-- The `1`-faces of `squareBoundaryComplex` are `{0, 1}`, `{1, 2}`, `{2, 3}`, and `{0, 3}`. -/
theorem mem_squareBoundaryComplex_card_two_iff {σ : Finset (Fin 4)} :
    (σ ∈ squareBoundaryComplex ∧ σ.card = 2) ↔
      σ = {0, 1} ∨ σ = {1, 2} ∨ σ = {2, 3} ∨ σ = {0, 3} := by
  rw [mem_squareBoundaryComplex_iff]; revert σ; decide

/-- The triangulated filled square on `Fin 4` subdivided by the diagonal `{0, 2}`, consisting
of the four vertices, the five edges `{0, 1}`, `{1, 2}`, `{2, 3}`, `{0, 3}`, `{0, 2}`, and the
two triangles `{0, 1, 2}`, `{0, 2, 3}`, with no `3`-simplices. -/
@[expose, nolint defsWithUnderscore]
def triangulatedSquareComplex : AbstractSimplicialComplex (Fin 4) where
  faces := {σ : Finset (Fin 4) | σ.Nonempty ∧ (σ ⊆ {0, 1, 2} ∨ σ ⊆ {0, 2, 3})}
  isRelLowerSet_faces := fun {_} ⟨hne, hsub⟩ ↦
    ⟨hne, fun {_} hτσ hτne ↦
      ⟨hτne, hsub.elim (fun h ↦ Or.inl (hτσ.trans h)) (fun h ↦ Or.inr (hτσ.trans h))⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by
    simpa only [Finset.singleton_subset_iff] using
      (by decide : ∀ x : Fin 4,
        x ∈ ({0, 1, 2} : Finset (Fin 4)) ∨ x ∈ ({0, 2, 3} : Finset (Fin 4))) v⟩

/-- Definitional equation for `triangulatedSquareComplex`. -/
theorem triangulatedSquareComplex_def :
    triangulatedSquareComplex.faces =
      {σ : Finset (Fin 4) | σ.Nonempty ∧ (σ ⊆ {0, 1, 2} ∨ σ ⊆ {0, 2, 3})} := rfl

/-- Membership characterization for `triangulatedSquareComplex`: a finite set `σ : Finset (Fin 4)`
is a face iff it is nonempty and contained in `{0, 1, 2}` or `{0, 2, 3}`. -/
@[simp, grind =]
theorem mem_triangulatedSquareComplex_iff {σ : Finset (Fin 4)} :
    σ ∈ triangulatedSquareComplex ↔ σ.Nonempty ∧ (σ ⊆ {0, 1, 2} ∨ σ ⊆ {0, 2, 3}) := Iff.rfl

/-- `triangulatedSquareComplex` has finitely many faces. -/
theorem triangulatedSquareComplex_faces_finite : triangulatedSquareComplex.faces.Finite :=
  Set.toFinite _

/-- Every face of `triangulatedSquareComplex` has cardinality at most `3`. -/
theorem card_le_three_of_mem_triangulatedSquareComplex {σ : Finset (Fin 4)}
    (hσ : σ ∈ triangulatedSquareComplex) : σ.card ≤ 3 := by
  rcases (mem_triangulatedSquareComplex_iff.mp hσ).2 with h | h <;>
    exact (Finset.card_le_card h).trans (by decide)

/-- `triangulatedSquareComplex` has no `n`-cells for `n ≥ 3`. -/
theorem isEmpty_realizationCell_triangulatedSquareComplex {n : ℕ} (hn : 3 ≤ n) :
    IsEmpty (RealizationCell triangulatedSquareComplex n) :=
  ⟨fun c ↦ by have := card_le_three_of_mem_triangulatedSquareComplex c.1.2; have := c.2; omega⟩

/-- The edge `{0, 1}` belongs to `triangulatedSquareComplex`. -/
theorem pair_zero_one_mem_triangulatedSquareComplex :
    ({0, 1} : Finset (Fin 4)) ∈ triangulatedSquareComplex := by
  rw [mem_triangulatedSquareComplex_iff]; decide

/-- The edge `{1, 2}` belongs to `triangulatedSquareComplex`. -/
theorem pair_one_two_mem_triangulatedSquareComplex :
    ({1, 2} : Finset (Fin 4)) ∈ triangulatedSquareComplex := by
  rw [mem_triangulatedSquareComplex_iff]; decide

/-- The edge `{2, 3}` belongs to `triangulatedSquareComplex`. -/
theorem pair_two_three_mem_triangulatedSquareComplex :
    ({2, 3} : Finset (Fin 4)) ∈ triangulatedSquareComplex := by
  rw [mem_triangulatedSquareComplex_iff]; decide

/-- The edge `{0, 3}` belongs to `triangulatedSquareComplex`. -/
theorem pair_zero_three_mem_triangulatedSquareComplex :
    ({0, 3} : Finset (Fin 4)) ∈ triangulatedSquareComplex := by
  rw [mem_triangulatedSquareComplex_iff]; decide

/-- The diagonal edge `{0, 2}` belongs to `triangulatedSquareComplex`. -/
theorem pair_zero_two_mem_triangulatedSquareComplex :
    ({0, 2} : Finset (Fin 4)) ∈ triangulatedSquareComplex := by
  rw [mem_triangulatedSquareComplex_iff]; decide

/-- The triangle `{0, 1, 2}` belongs to `triangulatedSquareComplex`. -/
theorem triple_zero_one_two_mem_triangulatedSquareComplex :
    ({0, 1, 2} : Finset (Fin 4)) ∈ triangulatedSquareComplex := by
  rw [mem_triangulatedSquareComplex_iff]; decide

/-- The triangle `{0, 2, 3}` belongs to `triangulatedSquareComplex`. -/
theorem triple_zero_two_three_mem_triangulatedSquareComplex :
    ({0, 2, 3} : Finset (Fin 4)) ∈ triangulatedSquareComplex := by
  rw [mem_triangulatedSquareComplex_iff]; decide

/-- The opposite diagonal `{1, 3}` does not belong to `triangulatedSquareComplex`. -/
theorem pair_one_three_notMem_triangulatedSquareComplex :
    ({1, 3} : Finset (Fin 4)) ∉ triangulatedSquareComplex := by
  rw [mem_triangulatedSquareComplex_iff]; decide

/-- The triangle `{0, 1, 3}` does not belong to `triangulatedSquareComplex`. -/
theorem triple_zero_one_three_notMem_triangulatedSquareComplex :
    ({0, 1, 3} : Finset (Fin 4)) ∉ triangulatedSquareComplex := by
  rw [mem_triangulatedSquareComplex_iff]; decide

/-- The triangle `{1, 2, 3}` does not belong to `triangulatedSquareComplex`. -/
theorem triple_one_two_three_notMem_triangulatedSquareComplex :
    ({1, 2, 3} : Finset (Fin 4)) ∉ triangulatedSquareComplex := by
  rw [mem_triangulatedSquareComplex_iff]; decide

/-- The `3`-simplex `{0, 1, 2, 3}` does not belong to `triangulatedSquareComplex`. -/
theorem quad_notMem_triangulatedSquareComplex :
    ({0, 1, 2, 3} : Finset (Fin 4)) ∉ triangulatedSquareComplex := by
  rw [mem_triangulatedSquareComplex_iff]; decide

/-- The `0`-faces of `triangulatedSquareComplex` are `{0}`, `{1}`, `{2}`, and `{3}`. -/
theorem mem_triangulatedSquareComplex_card_one_iff {σ : Finset (Fin 4)} :
    (σ ∈ triangulatedSquareComplex ∧ σ.card = 1) ↔
      σ = {0} ∨ σ = {1} ∨ σ = {2} ∨ σ = {3} := by
  rw [mem_triangulatedSquareComplex_iff]; revert σ; decide

/-- The `1`-faces of `triangulatedSquareComplex` are `{0, 1}`, `{1, 2}`, `{2, 3}`, `{0, 3}`, and
`{0, 2}`. -/
theorem mem_triangulatedSquareComplex_card_two_iff {σ : Finset (Fin 4)} :
    (σ ∈ triangulatedSquareComplex ∧ σ.card = 2) ↔
      σ = {0, 1} ∨ σ = {1, 2} ∨ σ = {2, 3} ∨ σ = {0, 3} ∨ σ = {0, 2} := by
  rw [mem_triangulatedSquareComplex_iff]; revert σ; decide

/-- The `2`-faces of `triangulatedSquareComplex` are `{0, 1, 2}` and `{0, 2, 3}`. -/
theorem mem_triangulatedSquareComplex_card_three_iff {σ : Finset (Fin 4)} :
    (σ ∈ triangulatedSquareComplex ∧ σ.card = 3) ↔ σ = {0, 1, 2} ∨ σ = {0, 2, 3} := by
  rw [mem_triangulatedSquareComplex_iff]; revert σ; decide

/-- `squareBoundaryComplex` is a subcomplex of `triangulatedSquareComplex`. -/
theorem squareBoundaryComplex_le_triangulatedSquareComplex :
    squareBoundaryComplex ≤ triangulatedSquareComplex := fun σ hσ ↦ by
  change σ ∈ squareBoundaryComplex at hσ
  change σ ∈ triangulatedSquareComplex
  rw [mem_squareBoundaryComplex_iff] at hσ
  rw [mem_triangulatedSquareComplex_iff]
  revert σ hσ; decide

/-- `squareBoundaryComplex` is a strict subcomplex of `triangulatedSquareComplex`. -/
theorem squareBoundaryComplex_lt_triangulatedSquareComplex :
    squareBoundaryComplex < triangulatedSquareComplex :=
  lt_of_le_of_ne squareBoundaryComplex_le_triangulatedSquareComplex fun h ↦
    pair_zero_two_notMem_squareBoundaryComplex (h ▸ pair_zero_two_mem_triangulatedSquareComplex)

/-- `triangulatedSquareComplex` is a subcomplex of `tetrahedronComplex`. -/
theorem triangulatedSquareComplex_le_tetrahedronComplex :
    triangulatedSquareComplex ≤ tetrahedronComplex := fun _ hσ ↦
  mem_tetrahedronComplex_iff.mpr (mem_triangulatedSquareComplex_iff.mp hσ).1

/-- `triangulatedSquareComplex` is a strict subcomplex of `tetrahedronComplex`. -/
theorem triangulatedSquareComplex_lt_tetrahedronComplex :
    triangulatedSquareComplex < tetrahedronComplex :=
  lt_of_le_of_ne triangulatedSquareComplex_le_tetrahedronComplex fun h ↦
    quad_notMem_triangulatedSquareComplex (h ▸ quad_mem_tetrahedronComplex)

/-- `squareBoundaryComplex` is a subcomplex of `tetrahedronComplex`. -/
theorem squareBoundaryComplex_le_tetrahedronComplex :
    squareBoundaryComplex ≤ tetrahedronComplex :=
  squareBoundaryComplex_le_triangulatedSquareComplex.trans
    triangulatedSquareComplex_le_tetrahedronComplex

/-- `squareBoundaryComplex` is a strict subcomplex of `tetrahedronComplex`. -/
theorem squareBoundaryComplex_lt_tetrahedronComplex :
    squareBoundaryComplex < tetrahedronComplex :=
  lt_of_le_of_ne squareBoundaryComplex_le_tetrahedronComplex fun h ↦
    pair_zero_two_notMem_squareBoundaryComplex (h ▸ pair_mem_tetrahedronComplex 0 2)

end TetrahedronAndSquare

end Papers.arxiv_2511_03326
