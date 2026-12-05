module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sudip Bera, "A graph-theoretic proof of Cramer's rule", arXiv:2509.04789 (v1),
https://arxiv.org/abs/2509.04789v1 (DOI: 10.22049/cco.2025.30706.2586). Original paper copyright (c)
2025 Sudip Bera, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Network.GesselViennot

/-!
# Path Systems and Lindström–Gessel–Viennot Path-Matrix Identities

This module formalizes the bundled path-system collections, full determinant expansions prior to
involution cancellation, vertex-disjoint path-system determinant formulas, and empty-path-system
vanishing properties used in Sudip Bera's graph-theoretic proof of Cramer's rule
(`arXiv:2509.04789v1`), all within `namespace Papers.arxiv_2509_04789`.

1. **Bundled path-system finsets on acyclic arrow families**:
   - `allPathSystemFinset` packages all signed `r`-tuple path configurations
     `(σ, P) : TauCeti.SignedPathTuple Q A B` on a finite acyclic arrow family `Q` as a single
     `Finset`.
   - `vdPathSystemFinset` packages the vertex-disjoint signed path configurations (`VD(Γ)`),
     characterized via `TauCeti.IsNonIntersecting`.
   - `det_pathWeightMatrix_eq_sum_pathTupleFinset` and
     `det_pathWeightMatrix_eq_sum_allPathSystemFinset` express `(TauCeti.pathWeightMatrix ...).det`
     as the full signed sum over all path systems before tail-swapping cancellation.
   - `det_pathWeightMatrix_eq_sum_vdPathSystemFinset` expresses `(TauCeti.pathWeightMatrix ...).det`
     as the single bundled signed sum over `vdPathSystemFinset`, together with the empty-path-system
     vanishing results `det_pathWeightMatrix_eq_zero_of_isEmpty_pathTuple` and
     `det_pathWeightMatrix_eq_zero_of_vdPathSystemFinset_eq_empty`.
2. **Acyclic digraph path matrices (`Digraph`)**:
   - `digraphPathMatrix` defines the `r × r` path matrix $M_{AB}$ of a finite acyclic digraph
     `D : Digraph V`, accompanied by `digraphAllPathSystemFinset`, `digraphVdPathSystemFinset`,
     and the corresponding full-sum, vertex-disjoint Lindström–Gessel–Viennot, and vanishing
     determinant identities on `D`.

## Main declarations

* `Papers.arxiv_2509_04789.allPathSystemFinset`,
  `Papers.arxiv_2509_04789.vdPathSystemFinset`
* `Papers.arxiv_2509_04789.det_pathWeightMatrix_eq_sum_pathTupleFinset`,
  `Papers.arxiv_2509_04789.det_pathWeightMatrix_eq_sum_allPathSystemFinset`,
  `Papers.arxiv_2509_04789.det_pathWeightMatrix_eq_sum_vdPathSystemFinset`
* `Papers.arxiv_2509_04789.det_pathWeightMatrix_eq_zero_of_isEmpty_pathTuple`,
  `Papers.arxiv_2509_04789.det_pathWeightMatrix_eq_zero_of_vdPathSystemFinset_eq_empty`
* `Papers.arxiv_2509_04789.digraphPathMatrix`,
  `Papers.arxiv_2509_04789.digraphAllPathSystemFinset`,
  `Papers.arxiv_2509_04789.digraphVdPathSystemFinset`
* `Papers.arxiv_2509_04789.det_digraphPathMatrix_eq_sum_pathTupleFinset`,
  `Papers.arxiv_2509_04789.det_digraphPathMatrix_eq_sum_allPathSystemFinset`,
  `Papers.arxiv_2509_04789.det_digraphPathMatrix_eq_sum_nonIntersecting`,
  `Papers.arxiv_2509_04789.det_digraphPathMatrix_eq_sum_vdPathSystemFinset`
* `Papers.arxiv_2509_04789.det_digraphPathMatrix_eq_zero_of_isEmpty_pathTuple`,
  `Papers.arxiv_2509_04789.det_digraphPathMatrix_eq_zero_of_vdPathSystemFinset_eq_empty`

## Source correspondence

* `Cramers-1.tex` (`arXiv:2509.04789v1`):
  * Line 57 (path matrix $M_{AB}$, path systems $\mathcal{P}$, vertex-disjoint collection
    $VD(\Gamma)$, and full determinant expansion
    $\det(M_{AB}) = \sum_{\mathcal{P}} \mathrm{sgn}(\mathcal{P}) w(\mathcal{P})$):
    `allPathSystemFinset`, `vdPathSystemFinset`, `vdPathSystemFinset_eq_filter`,
    `vdPathSystemFinset_subset_allPathSystemFinset`,
    `det_pathWeightMatrix_eq_sum_pathTupleFinset`,
    `det_pathWeightMatrix_eq_sum_allPathSystemFinset`, `digraphPathMatrix`,
    `digraphAllPathSystemFinset`, `digraphVdPathSystemFinset`,
    `det_digraphPathMatrix_eq_sum_pathTupleFinset`,
    `det_digraphPathMatrix_eq_sum_allPathSystemFinset`.
  * Lines 59–61 (`\label{Lemma:LGV-lemma}`, Lemma 1.1:
    $\det(M_{AB}) = \sum_{\mathcal{P} \in VD(\Gamma)} \mathrm{sgn}(\mathcal{P}) w(\mathcal{P})$):
    `det_pathWeightMatrix_eq_sum_vdPathSystemFinset`,
    `det_digraphPathMatrix_eq_sum_nonIntersecting`,
    `det_digraphPathMatrix_eq_sum_vdPathSystemFinset`.
  * Line 62 (vanishing of the sum and determinant when no path system exists from $A$ to $B$):
    `allPathSystemFinset_eq_empty_of_isEmpty_pathTuple`,
    `vdPathSystemFinset_eq_empty_of_isEmpty_pathTuple`,
    `det_pathWeightMatrix_eq_zero_of_isEmpty_pathTuple`,
    `det_pathWeightMatrix_eq_zero_of_vdPathSystemFinset_eq_empty`,
    `digraphAllPathSystemFinset_eq_empty_of_isEmpty_pathTuple`,
    `digraphVdPathSystemFinset_eq_empty_of_isEmpty_pathTuple`,
    `det_digraphPathMatrix_eq_zero_of_isEmpty_pathTuple`,
    `det_digraphPathMatrix_eq_zero_of_vdPathSystemFinset_eq_empty`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_04789

open Finset TauCeti

universe u v w

/-! ### Bundled path systems on finite acyclic arrow families -/

section PathSystemFinsets

variable {V : Type u} {Q : V → V → Type v} {r : ℕ}

/-- Finite set of all signed path systems `(σ, P)` from sources `A : Fin r → V` to targets
`B : Fin r → V` in a finite acyclic arrow family `Q`. -/
noncomputable def allPathSystemFinset [Finite V] [∀ x y, Finite (Q x y)]
    (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) (A B : Fin r → V) : Finset (SignedPathTuple Q A B) :=
  Finset.univ.sigma fun σ : Equiv.Perm (Fin r) ↦ pathTupleFinset hacyc A B σ

/-- Definitional unfolding of `allPathSystemFinset` as a `Finset.sigma` over permutations
`σ : Equiv.Perm (Fin r)`. -/
theorem allPathSystemFinset_def [Finite V] [∀ x y, Finite (Q x y)]
    (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) (A B : Fin r → V) :
    allPathSystemFinset hacyc A B =
      Finset.univ.sigma fun σ : Equiv.Perm (Fin r) ↦ pathTupleFinset hacyc A B σ := by rfl

@[simp]
theorem mem_allPathSystemFinset [Finite V] [∀ x y, Finite (Q x y)]
    (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) {A B : Fin r → V} (x : SignedPathTuple Q A B) :
    x ∈ allPathSystemFinset hacyc A B :=
  Finset.mem_sigma.mpr ⟨Finset.mem_univ x.1, mem_pathTupleFinset hacyc x.2⟩

/-- Finite set of all vertex-disjoint signed path systems `(σ, P)` from sources `A : Fin r → V` to
targets `B : Fin r → V` in a finite acyclic arrow family `Q`. -/
noncomputable def vdPathSystemFinset [Finite V] [∀ x y, Finite (Q x y)]
    (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) (A B : Fin r → V) : Finset (SignedPathTuple Q A B) :=
  Finset.univ.sigma fun σ : Equiv.Perm (Fin r) ↦ nonIntersectingFinset hacyc A B σ

/-- Definitional unfolding of `vdPathSystemFinset` as a `Finset.sigma` of
`TauCeti.nonIntersectingFinset` over all permutations `σ : Equiv.Perm (Fin r)`. -/
theorem vdPathSystemFinset_def [Finite V] [∀ x y, Finite (Q x y)]
    (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) (A B : Fin r → V) :
    vdPathSystemFinset hacyc A B =
      Finset.univ.sigma fun σ : Equiv.Perm (Fin r) ↦ nonIntersectingFinset hacyc A B σ := by rfl

@[simp, grind =]
theorem mem_vdPathSystemFinset [Finite V] [∀ x y, Finite (Q x y)]
    (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) {A B : Fin r → V} {x : SignedPathTuple Q A B} :
    x ∈ vdPathSystemFinset hacyc A B ↔ IsNonIntersecting x.2 := by
  rw [vdPathSystemFinset_def, Finset.mem_sigma]
  simp only [Finset.mem_univ, mem_nonIntersectingFinset, true_and]

/-- The vertex-disjoint path-system finset `vdPathSystemFinset` coincides with the subset of
`allPathSystemFinset` filtered by `TauCeti.IsNonIntersecting`. -/
theorem vdPathSystemFinset_eq_filter [Finite V] [∀ x y, Finite (Q x y)]
    (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) (A B : Fin r → V) :
    vdPathSystemFinset hacyc A B =
      (by classical
        exact (allPathSystemFinset hacyc A B).filter fun x ↦ IsNonIntersecting x.2) := by
  classical
  ext x
  simp only [mem_vdPathSystemFinset, Finset.mem_filter, mem_allPathSystemFinset, true_and]

/-- Every vertex-disjoint signed path system belongs to `allPathSystemFinset`. -/
theorem vdPathSystemFinset_subset_allPathSystemFinset [Finite V] [∀ x y, Finite (Q x y)]
    (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) (A B : Fin r → V) :
    vdPathSystemFinset hacyc A B ⊆ allPathSystemFinset hacyc A B :=
  fun x _ ↦ mem_allPathSystemFinset hacyc x

/-- If no `r`-tuple of directed walks exists from `A` to `B ∘ σ` for any permutation `σ`, then
`allPathSystemFinset hacyc A B` is empty. -/
theorem allPathSystemFinset_eq_empty_of_isEmpty_pathTuple [Finite V] [∀ x y, Finite (Q x y)]
    (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) {A B : Fin r → V}
    (hempty : ∀ σ : Equiv.Perm (Fin r), IsEmpty (PathTuple Q A B σ)) :
    allPathSystemFinset hacyc A B = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun x _ ↦ (hempty x.1).false x.2

/-- If no `r`-tuple of directed walks exists from `A` to `B ∘ σ` for any permutation `σ`, then
`vdPathSystemFinset hacyc A B` is empty. -/
theorem vdPathSystemFinset_eq_empty_of_isEmpty_pathTuple [Finite V] [∀ x y, Finite (Q x y)]
    (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) {A B : Fin r → V}
    (hempty : ∀ σ : Equiv.Perm (Fin r), IsEmpty (PathTuple Q A B σ)) :
    vdPathSystemFinset hacyc A B = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun x _ ↦ (hempty x.1).false x.2

end PathSystemFinsets

/-! ### Full and vertex-disjoint determinant expansions on `TauCeti.pathWeightMatrix` -/

section PathSystemDeterminant

variable {V : Type u} {Q : V → V → Type v} {R : Type w} {r : ℕ}

/-- Full multilinear expansion of `(TauCeti.pathWeightMatrix hacyc w A B).det` over all
permutations `σ : Equiv.Perm (Fin r)` and all path tuples `P ∈ pathTupleFinset hacyc A B σ`
(prior to involution cancellation of intersecting path systems). -/
theorem det_pathWeightMatrix_eq_sum_pathTupleFinset [Finite V] [∀ x y, Finite (Q x y)]
    [CommRing R] (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) (w : ∀ x y, Q x y → R) (A B : Fin r → V) :
    (pathWeightMatrix hacyc w A B).det =
      ∑ σ : Equiv.Perm (Fin r),
        Equiv.Perm.sign σ • ∑ P ∈ pathTupleFinset hacyc A B σ, pathTupleWeight w P := by
  classical
  rw [pathWeightMatrix_def, ← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1
  simp only [Matrix.transpose_apply, Matrix.of_apply, totalPathWeight_def, pathTupleWeight_def]
  rw [Finset.prod_univ_sum]
  exact Finset.sum_congr (by ext P; simp [Fintype.mem_piFinset]) fun _ _ ↦ rfl

/-- Full determinant expansion of `(TauCeti.pathWeightMatrix hacyc w A B).det` as a single signed
sum over `allPathSystemFinset hacyc A B`. -/
theorem det_pathWeightMatrix_eq_sum_allPathSystemFinset [Finite V] [∀ x y, Finite (Q x y)]
    [CommRing R] (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) (w : ∀ x y, Q x y → R) (A B : Fin r → V) :
    (pathWeightMatrix hacyc w A B).det =
      ∑ x ∈ allPathSystemFinset hacyc A B, Equiv.Perm.sign x.1 • pathTupleWeight w x.2 := by
  rw [det_pathWeightMatrix_eq_sum_pathTupleFinset hacyc w A B, allPathSystemFinset_def,
    Finset.sum_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.smul_sum

/-- **Bundled Lindström–Gessel–Viennot determinant identity**: for any finite acyclic arrow family
`Q` and edge weights `w` in a commutative ring `R`, `(TauCeti.pathWeightMatrix hacyc w A B).det`
equals the signed sum of path-system weights over `vdPathSystemFinset hacyc A B`. -/
theorem det_pathWeightMatrix_eq_sum_vdPathSystemFinset [Finite V] [∀ x y, Finite (Q x y)]
    [CommRing R] (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) (w : ∀ x y, Q x y → R) (A B : Fin r → V) :
    (pathWeightMatrix hacyc w A B).det =
      ∑ x ∈ vdPathSystemFinset hacyc A B, Equiv.Perm.sign x.1 • pathTupleWeight w x.2 := by
  rw [det_pathWeightMatrix hacyc w A B, vdPathSystemFinset_def, Finset.sum_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.smul_sum

/-- When `vdPathSystemFinset hacyc A B` is empty, the determinant of
`TauCeti.pathWeightMatrix hacyc w A B` vanishes. -/
theorem det_pathWeightMatrix_eq_zero_of_vdPathSystemFinset_eq_empty [Finite V]
    [∀ x y, Finite (Q x y)] [CommRing R] (hacyc : @Quiver.IsAcyclic V ⟨Q⟩)
    (w : ∀ x y, Q x y → R) {A B : Fin r → V} (hempty : vdPathSystemFinset hacyc A B = ∅) :
    (pathWeightMatrix hacyc w A B).det = 0 := by
  rw [det_pathWeightMatrix_eq_sum_vdPathSystemFinset hacyc w A B, hempty, Finset.sum_empty]

/-- When no path system exists from `A` to `B` (`∀ σ, IsEmpty (PathTuple Q A B σ)`), both the
signed sum over `vdPathSystemFinset hacyc A B` and `(TauCeti.pathWeightMatrix hacyc w A B).det`
equal `0`. -/
theorem det_pathWeightMatrix_eq_zero_of_isEmpty_pathTuple [Finite V] [∀ x y, Finite (Q x y)]
    [CommRing R] (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) (w : ∀ x y, Q x y → R) {A B : Fin r → V}
    (hempty : ∀ σ : Equiv.Perm (Fin r), IsEmpty (PathTuple Q A B σ)) :
    (∑ x ∈ vdPathSystemFinset hacyc A B, Equiv.Perm.sign x.1 • pathTupleWeight w x.2) = 0 ∧
      (pathWeightMatrix hacyc w A B).det = 0 := by
  have hvd : vdPathSystemFinset hacyc A B = ∅ :=
    vdPathSystemFinset_eq_empty_of_isEmpty_pathTuple hacyc hempty
  exact ⟨by rw [hvd, Finset.sum_empty],
    det_pathWeightMatrix_eq_zero_of_vdPathSystemFinset_eq_empty hacyc w hvd⟩

end PathSystemDeterminant

/-! ### Path matrices and path systems on finite acyclic digraphs -/

section DigraphPathSystems

variable {V : Type u} {D : Digraph V} {r : ℕ}

/-- Finite set of all signed path systems `(σ, P)` from `A` to `B` in a finite acyclic digraph `D`.
-/
noncomputable def digraphAllPathSystemFinset [Finite V] (hD : D.IsAcyclic)
    (A B : Fin r → V) : Finset (SignedPathTuple D.AdjHom A B) :=
  allPathSystemFinset (D.isAcyclic_iff_quiverIsAcyclic.mp hD) A B

/-- Definitional unfolding of `digraphAllPathSystemFinset`. -/
theorem digraphAllPathSystemFinset_def [Finite V] (hD : D.IsAcyclic) (A B : Fin r → V) :
    digraphAllPathSystemFinset hD A B =
      allPathSystemFinset (D.isAcyclic_iff_quiverIsAcyclic.mp hD) A B := by rfl

@[simp]
theorem mem_digraphAllPathSystemFinset [Finite V] (hD : D.IsAcyclic) {A B : Fin r → V}
    (x : SignedPathTuple D.AdjHom A B) :
    x ∈ digraphAllPathSystemFinset hD A B :=
  mem_allPathSystemFinset (D.isAcyclic_iff_quiverIsAcyclic.mp hD) x

/-- Finite set of all vertex-disjoint signed path systems `(σ, P)` from `A` to `B` in a finite
acyclic digraph `D`. -/
noncomputable def digraphVdPathSystemFinset [Finite V] (hD : D.IsAcyclic)
    (A B : Fin r → V) : Finset (SignedPathTuple D.AdjHom A B) :=
  vdPathSystemFinset (D.isAcyclic_iff_quiverIsAcyclic.mp hD) A B

/-- Definitional unfolding of `digraphVdPathSystemFinset`. -/
theorem digraphVdPathSystemFinset_def [Finite V] (hD : D.IsAcyclic) (A B : Fin r → V) :
    digraphVdPathSystemFinset hD A B =
      vdPathSystemFinset (D.isAcyclic_iff_quiverIsAcyclic.mp hD) A B := by rfl

@[simp, grind =]
theorem mem_digraphVdPathSystemFinset [Finite V] (hD : D.IsAcyclic) {A B : Fin r → V}
    {x : SignedPathTuple D.AdjHom A B} :
    x ∈ digraphVdPathSystemFinset hD A B ↔ IsNonIntersecting x.2 :=
  mem_vdPathSystemFinset (D.isAcyclic_iff_quiverIsAcyclic.mp hD)

/-- On a finite acyclic digraph `D`, `digraphVdPathSystemFinset hD A B` equals the filter of
`digraphAllPathSystemFinset hD A B` by `TauCeti.IsNonIntersecting`. -/
theorem digraphVdPathSystemFinset_eq_filter [Finite V] (hD : D.IsAcyclic) (A B : Fin r → V) :
    digraphVdPathSystemFinset hD A B =
      (by
        classical
        exact (digraphAllPathSystemFinset hD A B).filter fun x ↦ IsNonIntersecting x.2) :=
  vdPathSystemFinset_eq_filter (D.isAcyclic_iff_quiverIsAcyclic.mp hD) A B

/-- Every vertex-disjoint signed path system in `D` belongs to
`digraphAllPathSystemFinset hD A B`. -/
theorem digraphVdPathSystemFinset_subset_allPathSystemFinset [Finite V] (hD : D.IsAcyclic)
    (A B : Fin r → V) :
    digraphVdPathSystemFinset hD A B ⊆ digraphAllPathSystemFinset hD A B :=
  vdPathSystemFinset_subset_allPathSystemFinset (D.isAcyclic_iff_quiverIsAcyclic.mp hD) A B

/-- If no path tuple exists from `A` to `B ∘ σ` in `D` for any permutation `σ`, then
`digraphAllPathSystemFinset hD A B` is empty. -/
theorem digraphAllPathSystemFinset_eq_empty_of_isEmpty_pathTuple [Finite V] (hD : D.IsAcyclic)
    {A B : Fin r → V} (hempty : ∀ σ : Equiv.Perm (Fin r), IsEmpty (PathTuple D.AdjHom A B σ)) :
    digraphAllPathSystemFinset hD A B = ∅ :=
  allPathSystemFinset_eq_empty_of_isEmpty_pathTuple
    (D.isAcyclic_iff_quiverIsAcyclic.mp hD) hempty

/-- If no path tuple exists from `A` to `B ∘ σ` in `D` for any permutation `σ`, then
`digraphVdPathSystemFinset hD A B` is empty. -/
theorem digraphVdPathSystemFinset_eq_empty_of_isEmpty_pathTuple [Finite V] (hD : D.IsAcyclic)
    {A B : Fin r → V} (hempty : ∀ σ : Equiv.Perm (Fin r), IsEmpty (PathTuple D.AdjHom A B σ)) :
    digraphVdPathSystemFinset hD A B = ∅ :=
  vdPathSystemFinset_eq_empty_of_isEmpty_pathTuple
    (D.isAcyclic_iff_quiverIsAcyclic.mp hD) hempty

end DigraphPathSystems

section DigraphPathMatrix

variable {V : Type u} {D : Digraph V} {R : Type w} {r : ℕ}

/-- Path matrix of a finite acyclic digraph `D` from initial vertices `A : Fin r → V` to terminal
vertices `B : Fin r → V`, with `(i, j)`-entry equal to the sum of weights of all directed paths
from `A i` to `B j`. -/
noncomputable def digraphPathMatrix [Finite V] (hD : D.IsAcyclic) [CommSemiring R]
    (w : ∀ x y, D.AdjHom x y → R) (A B : Fin r → V) : Matrix (Fin r) (Fin r) R :=
  pathWeightMatrix (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w A B

/-- Definitional unfolding of `digraphPathMatrix`. -/
theorem digraphPathMatrix_def [Finite V] (hD : D.IsAcyclic) [CommSemiring R]
    (w : ∀ x y, D.AdjHom x y → R) (A B : Fin r → V) :
    digraphPathMatrix hD w A B =
      pathWeightMatrix (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w A B := by rfl

@[simp, grind =]
theorem digraphPathMatrix_apply [Finite V] (hD : D.IsAcyclic) [CommSemiring R]
    (w : ∀ x y, D.AdjHom x y → R) (A B : Fin r → V) (i j : Fin r) :
    digraphPathMatrix hD w A B i j =
      totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (A i) (B j) := by rfl

/-- Full multilinear expansion of `(digraphPathMatrix hD w A B).det` over permutations `σ` and
path tuples `P ∈ pathTupleFinset ... A B σ` on a finite acyclic digraph `D`. -/
theorem det_digraphPathMatrix_eq_sum_pathTupleFinset [Finite V] (hD : D.IsAcyclic)
    [CommRing R] (w : ∀ x y, D.AdjHom x y → R) (A B : Fin r → V) :
    (digraphPathMatrix hD w A B).det =
      ∑ σ : Equiv.Perm (Fin r),
        Equiv.Perm.sign σ •
          ∑ P ∈ pathTupleFinset (D.isAcyclic_iff_quiverIsAcyclic.mp hD) A B σ,
            pathTupleWeight w P :=
  det_pathWeightMatrix_eq_sum_pathTupleFinset
    (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w A B

/-- Full determinant expansion of `(digraphPathMatrix hD w A B).det` over all signed path systems
in `digraphAllPathSystemFinset hD A B` on a finite acyclic digraph `D`. -/
theorem det_digraphPathMatrix_eq_sum_allPathSystemFinset [Finite V] (hD : D.IsAcyclic)
    [CommRing R] (w : ∀ x y, D.AdjHom x y → R) (A B : Fin r → V) :
    (digraphPathMatrix hD w A B).det =
      ∑ x ∈ digraphAllPathSystemFinset hD A B, Equiv.Perm.sign x.1 • pathTupleWeight w x.2 :=
  det_pathWeightMatrix_eq_sum_allPathSystemFinset
    (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w A B

/-- **Lindström–Gessel–Viennot Lemma on `digraphPathMatrix` (indexed by permutations)**: the
determinant of the path matrix `digraphPathMatrix hD w A B` of a finite acyclic digraph `D` equals
the signed sum of path-tuple weights over non-intersecting path tuples for each permutation `σ`. -/
theorem det_digraphPathMatrix_eq_sum_nonIntersecting [Finite V] (hD : D.IsAcyclic)
    [CommRing R] (w : ∀ x y, D.AdjHom x y → R) (A B : Fin r → V) :
    (digraphPathMatrix hD w A B).det =
      ∑ σ : Equiv.Perm (Fin r),
        Equiv.Perm.sign σ •
          ∑ P ∈ nonIntersectingFinset (D.isAcyclic_iff_quiverIsAcyclic.mp hD) A B σ,
            pathTupleWeight w P :=
  det_pathWeightMatrix (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w A B

/-- **Lindström–Gessel–Viennot Lemma on `digraphPathMatrix` (bundled over vertex-disjoint path
systems)**: for any finite acyclic digraph `D` with edge weights `w` in a commutative ring `R`, the
determinant of `digraphPathMatrix hD w A B` equals the signed sum of weights over
`digraphVdPathSystemFinset hD A B`. -/
theorem det_digraphPathMatrix_eq_sum_vdPathSystemFinset [Finite V] (hD : D.IsAcyclic)
    [CommRing R] (w : ∀ x y, D.AdjHom x y → R) (A B : Fin r → V) :
    (digraphPathMatrix hD w A B).det =
      ∑ x ∈ digraphVdPathSystemFinset hD A B, Equiv.Perm.sign x.1 • pathTupleWeight w x.2 :=
  det_pathWeightMatrix_eq_sum_vdPathSystemFinset
    (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w A B

/-- When `digraphVdPathSystemFinset hD A B` is empty on a finite acyclic digraph `D`, the
determinant of `digraphPathMatrix hD w A B` vanishes. -/
theorem det_digraphPathMatrix_eq_zero_of_vdPathSystemFinset_eq_empty [Finite V]
    (hD : D.IsAcyclic) [CommRing R] (w : ∀ x y, D.AdjHom x y → R) {A B : Fin r → V}
    (hempty : digraphVdPathSystemFinset hD A B = ∅) :
    (digraphPathMatrix hD w A B).det = 0 :=
  det_pathWeightMatrix_eq_zero_of_vdPathSystemFinset_eq_empty
    (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w hempty

/-- When no path system exists from `A` to `B` in a finite acyclic digraph `D`
(`∀ σ, IsEmpty (PathTuple D.AdjHom A B σ)`), both the signed sum over
`digraphVdPathSystemFinset hD A B` and `(digraphPathMatrix hD w A B).det` equal `0`. -/
theorem det_digraphPathMatrix_eq_zero_of_isEmpty_pathTuple [Finite V] (hD : D.IsAcyclic)
    [CommRing R] (w : ∀ x y, D.AdjHom x y → R) {A B : Fin r → V}
    (hempty : ∀ σ : Equiv.Perm (Fin r), IsEmpty (PathTuple D.AdjHom A B σ)) :
    (∑ x ∈ digraphVdPathSystemFinset hD A B, Equiv.Perm.sign x.1 • pathTupleWeight w x.2) = 0 ∧
      (digraphPathMatrix hD w A B).det = 0 :=
  det_pathWeightMatrix_eq_zero_of_isEmpty_pathTuple
    (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w hempty

end DigraphPathMatrix

end Papers.arxiv_2509_04789
