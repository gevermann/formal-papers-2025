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
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.LocallyFinite
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier

/-!
# Geometric Simplicial Complexes, Skeletons, and Coherent Realization Topologies

This module formalizes the first two parts of the geometric simplicial complex theory in
`arXiv:2512.01323v1`, covering face and complex dimensions,
the disjoint-intrinsic-interiors criterion for simplicial complexes, subcomplexes, $p$-skeletons,
vertex sets, geometric realizations, and the comparison between the coherent realization topology
and the ambient Euclidean subspace topology. All definitions and theorems are verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `faceDim`, `complexDim`: dimension of a finite vertex set (`s.card - 1`) and supremum dimension
  of the faces of a `Geometry.SimplicialComplex ℝ E`.
* `skeleton`: the $p$-skeleton subcomplex `K^{(p)}` of faces of dimension at most `p`.
* `IsGeometricSimplicialCollection`, `mkOfDisjointInteriors`, `simplexFaceComplex`: textbook
  two-condition simplicial collection predicate, its equivalence with pairwise disjoint intrinsic
  interiors, direct construction of a complex from disjoint open simplices, and the face complex of
  a single simplex.
* `spaceSimplexInclusion`, `coherentTopology`, `Realization`, `simplexInclusion`: the coherent
  topology on `↥K.space` and its dedicated carrier `Realization K`.
* `coherentTopology_le_subspace`, `coherentTopology_eq_subspace_of_locallyFinite`,
  `coherentTopology_eq_subspace_of_finite`, `realizationHomeomorphSpace`: comparison and finite /
  locally finite coincidence of the coherent and subspace topologies.
* `unitIntervalComplex`, `natLineComplex`, `fanComplex`: concrete Euclidean complexes witnessing
  source discrepancies and sharp infinite-complex behavior.

## Source correspondence

Every public declaration in this module corresponds to compiled material in
`SimpliciesAndSimplicialComplex.tex` (`arXiv:2512.01323v1`):

* `\label{d:Dimension of Simplicial Complex}`: `faceDim`, `faceDim_def`,
  `card_eq_faceDim_add_one`, `faceDim_singleton`, `faceDim_mono`, `complexDim`, `complexDim_def`,
  `faceDim_le_complexDim_of_finite`, `exists_mem_faces_faceDim_eq_complexDim`,
  `complexDim_le_iff_of_finite`.
* `\label{d:Simplicial Complex in RN}`, and
  `\label{l:Necessary and sufficient conditions for any collection to be simplicial complex}`:
  `IsGeometricSimplicialCollection`, `isGeometricSimplicialCollection_def`,
  `isGeometricSimplicialCollection_iff`, `isGeometricSimplicialCollection_faces`,
  `isGeometricSimplicialCollection_iff_disjoint_intrinsicInterior`, `mkOfDisjointInteriors`,
  `mkOfDisjointInteriors_faces`, `simplexFaceComplex`, `simplexFaceComplex_faces`,
  `mem_simplexFaceComplex_faces`, `simplexFaceComplex_faces_finite`, `simplexFaceComplex_space`,
  `simplexFaceComplex_le_iff`, `complexDim_simplexFaceComplex`, `nonSimplicialExample`,
  `nonSimplicialExample_indep`, `not_isGeometricSimplicialCollection_nonSimplicialExample`.
* `\label{d:Sub-complex of Simplicial Complex}`, and
  `\label{d:Vertices of Simplicial Complex}`: `skeleton`, `mem_skeleton_faces`, `skeleton_le`,
  `skeleton_mono`, `zero_skeleton_faces_eq_vertices`.
* `\label{d:Geometric Realization of Simplicial Complex}` and
  `\label{d:Underlying space as Topological Space}`: `spaceSimplexInclusion`,
  `coe_spaceSimplexInclusion_apply`, `coherentTopology`, `isOpen_coherentTopology_iff`,
  `isClosed_coherentTopology_iff`, `continuous_spaceSimplexInclusion_coherentTopology`,
  `coherentTopology_le_of_continuous_inclusion`, `Realization`, `Realization.toSpace_ofSpace`,
  `Realization.ofSpace_toSpace`, `Realization.spaceEquiv`, `instTopologicalSpaceRealization`,
  `simplexInclusion`, `simplexInclusion_toSpace`, `simplexInclusion_toSpace_coe`,
  `isOpen_realization_iff`, `isClosed_realization_iff`, `continuous_simplexInclusion`,
  `unitIntervalComplex`, `complexDim_unitIntervalComplex`,
  `not_coarsest_coherentTopology_unitInterval`.
* `\label{t:Topology of underlying space finer than subspace topology}` and
  `\label{t:Two topologies on underlying space}`: `coherentTopology_le_subspace`,
  `continuous_realization_toSpace`, `coherentTopology_eq_subspace_of_locallyFinite`,
  `coherentTopology_eq_subspace_of_finite`, `realizationHomeomorphSpace`,
  `realizationHomeomorphSpace_apply`, `realizationHomeomorphSpace_symm_apply`, `natLinePoint`,
  `natLinePoint_apply_zero`, `natLinePoint_inj`, `natLineEdge`, `coe_natLineEdge`,
  `mem_natLineEdge`, `natLineComplex`, `mem_natLineComplex_faces`, `natLineComplex_faces_infinite`,
  `coherentTopology_natLineComplex_eq_subspace`, `fanPoint`, `fanPoint_apply_zero`,
  `fanPoint_apply_one`, `fanPoint_ne_zero`, `fanPoint_injective`, `fanEdge`, `coe_fanEdge`,
  `mem_fanEdge`, `fanComplex`, `mem_fanComplex_faces`, `fanComplex_faces_infinite`,
  `coherentTopology_fanComplex_lt_subspace`.

## Formalization Notes

1. In `\label{d:Underlying space as Topological Space}` (`arXiv:2512.01323v1`), the topology
   $\mathcal{T} = \{U \subseteq |\mathcal{K}| : \forall \sigma \in \mathcal{K},\, U \cap \sigma
   \text{ is open in } \sigma\}$ is called the "weakest (coarse) topology" on $|\mathcal{K}|$
   making all simplex inclusions continuous. In open-set inclusion order, $\mathcal{T}$ is the
   **finest** topology making all simplex inclusions continuous
   (`coherentTopology_le_of_continuous_inclusion`), whereas the indiscrete topology makes every
   inclusion continuous with strictly fewer open sets
   (`not_coarsest_coherentTopology_unitInterval`).
2. In `\label{t:Two topologies on underlying space}` (`arXiv:2512.01323v1`), the statement and
   infinite-chain proof claim that $\mathcal{T}$ is strictly finer than the Euclidean subspace
   topology whenever $\mathcal{K}$ is infinite, using $\mathcal{K} = \{\{a_n\}\} \cup
   \{\{a_n, a_{n+1}\}\}$. When the family of closed simplices is locally finite in the ambient
   space—such as `natLineComplex` with $a_n = n \in \mathbb{R}$—the two topologies coincide
   (`coherentTopology_natLineComplex_eq_subspace`). Strict refinement holds on infinite complexes
   failing local finiteness, such as the planar fan `fanComplex`
   (`coherentTopology_fanComplex_lt_subspace`).
-/

public section

namespace Papers.arxiv_2512_01323

open Set Filter Topology

/-! ### Dimension, Skeletons, and Simplicial Collections over Modules -/

section ModuleTheory

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The geometric dimension of a nonempty finite vertex set `s`, equal to `s.card - 1`. -/
def faceDim {α : Type*} (s : Finset α) : ℕ := s.card - 1

/-- Definitional unfolding of `faceDim`. -/
theorem faceDim_def {α : Type*} (s : Finset α) : faceDim s = s.card - 1 := by rfl

/-- The cardinality of a nonempty finite vertex set is one more than its `faceDim`. -/
theorem card_eq_faceDim_add_one {α : Type*} {s : Finset α} (hs : s.Nonempty) :
    s.card = faceDim s + 1 :=
  (Nat.sub_add_cancel hs.card_pos).symm

/-- A singleton vertex set has dimension `0`. -/
@[simp]
theorem faceDim_singleton {α : Type*} (x : α) : faceDim ({x} : Finset α) = 0 := by
  rw [faceDim_def, Finset.card_singleton]

/-- Inclusion of finite vertex sets is monotone with respect to `faceDim`. -/
theorem faceDim_mono {α : Type*} {s t : Finset α} (hst : s ⊆ t) : faceDim s ≤ faceDim t :=
  Nat.sub_le_sub_right (Finset.card_le_card hst) 1

/-- The dimension of a geometric simplicial complex, defined as `sSup (faceDim '' K.faces)`. -/
noncomputable def complexDim (K : Geometry.SimplicialComplex ℝ E) : ℕ :=
  sSup (faceDim '' K.faces)

/-- Definitional unfolding of `complexDim`. -/
theorem complexDim_def (K : Geometry.SimplicialComplex ℝ E) :
    complexDim K = sSup (faceDim '' K.faces) := by rfl

/-- In a finite geometric simplicial complex, every face has dimension at most `complexDim K`. -/
theorem faceDim_le_complexDim_of_finite {K : Geometry.SimplicialComplex ℝ E}
    (hfin : K.faces.Finite) {s : Finset E} (hs : s ∈ K.faces) : faceDim s ≤ complexDim K :=
  le_csSup (hfin.image faceDim).bddAbove ⟨s, hs, rfl⟩

/-- Every finite nonempty geometric simplicial complex contains a face attaining `complexDim K`. -/
theorem exists_mem_faces_faceDim_eq_complexDim {K : Geometry.SimplicialComplex ℝ E}
    (hfin : K.faces.Finite) (hne : K.faces.Nonempty) :
    ∃ s ∈ K.faces, faceDim s = complexDim K :=
  Nat.sSup_mem (hne.image faceDim) (hfin.image faceDim).bddAbove

/-- Upper-bound characterization of `complexDim` on finite simplicial complexes. -/
theorem complexDim_le_iff_of_finite {K : Geometry.SimplicialComplex ℝ E}
    (hfin : K.faces.Finite) {n : ℕ} :
    complexDim K ≤ n ↔ ∀ s ∈ K.faces, faceDim s ≤ n := by
  rcases K.faces.eq_empty_or_nonempty with hemp | hne
  · simp [complexDim, hemp]
  · rw [complexDim, csSup_le_iff (hfin.image faceDim).bddAbove (hne.image faceDim)]
    simp

/-- The `p`-skeleton `K^{(p)}` of a geometric simplicial complex `K`, consisting of all faces of
`K` whose dimension is at most `p`. -/
def skeleton (K : Geometry.SimplicialComplex ℝ E) (p : ℕ) : Geometry.SimplicialComplex ℝ E where
  faces := {s ∈ K.faces | faceDim s ≤ p}
  indep {_} hs := K.indep hs.1
  isRelLowerSet_faces {_} hs :=
    ⟨K.nonempty_of_mem_faces hs.1, fun {_} hts ht =>
      ⟨K.down_closed hs.1 hts ht, (faceDim_mono hts).trans hs.2⟩⟩
  inter_subset_convexHull {_ _} hs ht := K.inter_subset_convexHull hs.1 ht.1

/-- Membership in the face set of `skeleton K p`. -/
@[simp]
theorem mem_skeleton_faces {K : Geometry.SimplicialComplex ℝ E} {p : ℕ} {s : Finset E} :
    s ∈ (skeleton K p).faces ↔ s ∈ K.faces ∧ faceDim s ≤ p := by rfl

/-- The `p`-skeleton of `K` is a subcomplex of `K`. -/
theorem skeleton_le (K : Geometry.SimplicialComplex ℝ E) (p : ℕ) : skeleton K p ≤ K :=
  fun _ hs => hs.1

/-- Taking skeletons is monotone in both the simplicial complex and the dimension bound. -/
theorem skeleton_mono {K L : Geometry.SimplicialComplex ℝ E} (hKL : K ≤ L) {p q : ℕ}
    (hpq : p ≤ q) : skeleton K p ≤ skeleton L q :=
  fun _ hs => ⟨hKL hs.1, hs.2.trans hpq⟩

/-- The faces of the `0`-skeleton of `K` are the singletons `{v}` for `v ∈ K.vertices`. -/
theorem zero_skeleton_faces_eq_vertices (K : Geometry.SimplicialComplex ℝ E) :
    (skeleton K 0).faces = (fun v : E ↦ ({v} : Finset E)) '' K.vertices := by
  ext s
  simp only [mem_skeleton_faces, Nat.le_zero, mem_image, Geometry.SimplicialComplex.mem_vertices]
  refine ⟨fun ⟨hs, hdim⟩ => ?_, fun ⟨v, hv, heq⟩ => heq ▸ ⟨hv, faceDim_singleton v⟩⟩
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp
    ((card_eq_faceDim_add_one (K.nonempty_of_mem_faces hs)).trans (by rw [hdim]))
  exact ⟨v, hs, rfl⟩

/-- Textbook two-condition characterization of a geometric simplicial collection: closure under
nonempty subsets and intersection of geometric simplices in either `∅` or the simplex of common
vertices. -/
def IsGeometricSimplicialCollection (S : Set (Finset E)) : Prop :=
  (∀ s ∈ S, ∀ t ⊆ s, t.Nonempty → t ∈ S) ∧
    ∀ s ∈ S, ∀ t ∈ S,
      Disjoint (convexHull ℝ (s : Set E)) (convexHull ℝ (t : Set E)) ∨
        ∃ u ∈ S, (u : Set E) = (s : Set E) ∩ (t : Set E) ∧
          convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) = convexHull ℝ (u : Set E)

/-- Definitional unfolding of `IsGeometricSimplicialCollection`. -/
theorem isGeometricSimplicialCollection_def {S : Set (Finset E)} :
    IsGeometricSimplicialCollection S ↔
      (∀ s ∈ S, ∀ t ⊆ s, t.Nonempty → t ∈ S) ∧
        ∀ s ∈ S, ∀ t ∈ S,
          Disjoint (convexHull ℝ (s : Set E)) (convexHull ℝ (t : Set E)) ∨
            ∃ u ∈ S, (u : Set E) = (s : Set E) ∩ (t : Set E) ∧
              convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) =
                convexHull ℝ (u : Set E) := by rfl

/-- Characterization of `IsGeometricSimplicialCollection` using `s ∩ t : Finset E`. -/
theorem isGeometricSimplicialCollection_iff [DecidableEq E] {S : Set (Finset E)} :
    IsGeometricSimplicialCollection S ↔
      (∀ s ∈ S, ∀ t ⊆ s, t.Nonempty → t ∈ S) ∧
        ∀ s ∈ S, ∀ t ∈ S,
          Disjoint (convexHull ℝ (s : Set E)) (convexHull ℝ (t : Set E)) ∨
            (s ∩ t ∈ S ∧
              convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) =
                convexHull ℝ ((s ∩ t : Finset E) : Set E)) := by
  refine and_congr_right' <| forall₄_congr fun s _ t _ => or_congr_right ?_
  refine ⟨fun ⟨u, huS, hu_eq, hconv⟩ => ?_, fun ⟨hst, hconv⟩ =>
    ⟨s ∩ t, hst, Finset.coe_inter s t, hconv⟩⟩
  have hu : u = s ∩ t := Finset.coe_inj.mp (hu_eq.trans (Finset.coe_inter s t).symm)
  exact hu ▸ ⟨huS, hconv⟩

/-- Every `Geometry.SimplicialComplex ℝ E` satisfies `IsGeometricSimplicialCollection`. -/
theorem isGeometricSimplicialCollection_faces (K : Geometry.SimplicialComplex ℝ E) :
    IsGeometricSimplicialCollection K.faces := by
  classical
  rw [isGeometricSimplicialCollection_iff]
  refine ⟨fun _ hs _ hts ht => K.down_closed hs hts ht, fun s hs t ht => ?_⟩
  by_cases hdisj : Disjoint (convexHull ℝ (s : Set E)) (convexHull ℝ (t : Set E))
  · exact Or.inl hdisj
  · right
    rw [not_disjoint_iff_nonempty_inter] at hdisj
    have hne : (s ∩ t).Nonempty := by
      simpa [← Finset.coe_inter] using
        convexHull_nonempty_iff.mp (hdisj.mono (K.inter_subset_convexHull hs ht))
    exact ⟨K.down_closed hs Finset.inter_subset_left hne,
      by rw [Finset.coe_inter, K.convexHull_inter_convexHull hs ht]⟩

/-- The geometric simplicial complex consisting of an affinely independent simplex `V` together
with all of its nonempty faces. -/
def simplexFaceComplex (V : Finset E)
    (hInd : AffineIndependent ℝ ((↑) : V → E)) : Geometry.SimplicialComplex ℝ E where
  faces := {t : Finset E | t.Nonempty ∧ t ⊆ V}
  indep {_} ht :=
    hInd.comp_embedding ⟨fun x => ⟨x.1, ht.2 x.2⟩, fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
  isRelLowerSet_faces {_} ht := ⟨ht.1, fun {_} hut hu => ⟨hu, hut.trans ht.2⟩⟩
  inter_subset_convexHull {_ _} hs ht := by rw [← hInd.convexHull_inter hs.2 ht.2]

/-- The face set of `simplexFaceComplex V hInd`. -/
@[simp]
theorem simplexFaceComplex_faces (V : Finset E) (hInd : AffineIndependent ℝ ((↑) : V → E)) :
    (simplexFaceComplex V hInd).faces = {t : Finset E | t.Nonempty ∧ t ⊆ V} := by rfl

/-- Membership in `simplexFaceComplex V hInd`. -/
theorem mem_simplexFaceComplex_faces {V : Finset E} (hInd : AffineIndependent ℝ ((↑) : V → E))
    {t : Finset E} : t ∈ (simplexFaceComplex V hInd).faces ↔ t.Nonempty ∧ t ⊆ V := by rfl

/-- The face set of `simplexFaceComplex V hInd` is finite. -/
theorem simplexFaceComplex_faces_finite (V : Finset E)
    (hInd : AffineIndependent ℝ ((↑) : V → E)) : (simplexFaceComplex V hInd).faces.Finite :=
  V.powerset.finite_toSet.subset fun _ ht => Finset.mem_powerset.mpr ht.2

/-- The underlying space of `simplexFaceComplex V hInd` is `convexHull ℝ (V : Set E)`. -/
@[simp]
theorem simplexFaceComplex_space (V : Finset E) (hInd : AffineIndependent ℝ ((↑) : V → E)) :
    (simplexFaceComplex V hInd).space = convexHull ℝ (V : Set E) := by
  refine Subset.antisymm
    (iUnion₂_subset fun t ht => convexHull_mono (Finset.coe_subset.mpr ht.2)) ?_
  rcases V.eq_empty_or_nonempty with rfl | hV
  · simp
  · exact (simplexFaceComplex V hInd).convexHull_subset_space ⟨hV, Subset.rfl⟩

/-- For nonempty `V`, `simplexFaceComplex V hInd ≤ K` iff `V ∈ K.faces`. -/
theorem simplexFaceComplex_le_iff {K : Geometry.SimplicialComplex ℝ E} {V : Finset E}
    (hV : V.Nonempty) (hInd : AffineIndependent ℝ ((↑) : V → E)) :
    simplexFaceComplex V hInd ≤ K ↔ V ∈ K.faces :=
  ⟨fun h => h ⟨hV, Subset.rfl⟩, fun hV_mem _ ht => K.down_closed hV_mem ht.2 ht.1⟩

/-- The dimension of `simplexFaceComplex V hInd` for nonempty `V` equals `faceDim V`. -/
theorem complexDim_simplexFaceComplex {V : Finset E} (hV : V.Nonempty)
    (hInd : AffineIndependent ℝ ((↑) : V → E)) :
    complexDim (simplexFaceComplex V hInd) = faceDim V :=
  le_antisymm
    ((complexDim_le_iff_of_finite (simplexFaceComplex_faces_finite V hInd)).mpr
      fun _ ht => faceDim_mono ht.2)
    (faceDim_le_complexDim_of_finite (simplexFaceComplex_faces_finite V hInd) ⟨hV, Subset.rfl⟩)

/-- Canonical inclusion of a closed geometric simplex `↥(convexHull ℝ (s.1 : Set E))` into
`↥K.space`. -/
def spaceSimplexInclusion (K : Geometry.SimplicialComplex ℝ E) (s : K.faces) :
    ↥(convexHull ℝ (s.1 : Set E)) → ↥K.space :=
  Set.inclusion (K.convexHull_subset_space s.2)

/-- Ambient coordinate projection of `spaceSimplexInclusion K s x`. -/
@[simp]
theorem coe_spaceSimplexInclusion_apply (K : Geometry.SimplicialComplex ℝ E) (s : K.faces)
    (x : ↥(convexHull ℝ (s.1 : Set E))) : (spaceSimplexInclusion K s x : E) = (x : E) := by rfl

/-- Dedicated carrier type for the geometric realization `|K|` of `K`, carrying the coherent
gluing topology while keeping `↥K.space` equipped with the ambient subspace topology. -/
@[ext]
structure Realization (K : Geometry.SimplicialComplex ℝ E) where
  /-- Construct a point of `Realization K` from a point of `↥K.space`. -/
  ofSpace ::
  /-- Underlying point in `↥K.space`. -/
  toSpace : ↥K.space

namespace Realization

/-- Round-trip simplification `(ofSpace x).toSpace = x`. -/
@[simp]
theorem toSpace_ofSpace {K : Geometry.SimplicialComplex ℝ E} (x : ↥K.space) :
    (ofSpace x).toSpace = x := by rfl

/-- Round-trip simplification `ofSpace x.toSpace = x`. -/
@[simp]
theorem ofSpace_toSpace {K : Geometry.SimplicialComplex ℝ E} (x : Realization K) :
    ofSpace x.toSpace = x := by rfl

/-- Canonical bijection between `Realization K` and `↥K.space`. -/
def spaceEquiv (K : Geometry.SimplicialComplex ℝ E) : Realization K ≃ ↥K.space where
  toFun := @toSpace _ _ _ K
  invFun := @ofSpace _ _ _ K
  left_inv _ := rfl
  right_inv _ := rfl

end Realization

/-- Canonical inclusion of a closed geometric simplex into `Realization K`. -/
def simplexInclusion (K : Geometry.SimplicialComplex ℝ E) (s : K.faces) :
    ↥(convexHull ℝ (s.1 : Set E)) → Realization K :=
  fun x ↦ Realization.ofSpace (spaceSimplexInclusion K s x)

/-- Underlying space projection of `simplexInclusion K s x`. -/
@[simp]
theorem simplexInclusion_toSpace (K : Geometry.SimplicialComplex ℝ E) (s : K.faces)
    (x : ↥(convexHull ℝ (s.1 : Set E))) :
    (simplexInclusion K s x).toSpace = spaceSimplexInclusion K s x := by rfl

/-- Ambient coordinate projection of `simplexInclusion K s x`. -/
theorem simplexInclusion_toSpace_coe (K : Geometry.SimplicialComplex ℝ E) (s : K.faces)
    (x : ↥(convexHull ℝ (s.1 : Set E))) : ((simplexInclusion K s x).toSpace : E) = (x : E) := by
  rfl

end ModuleTheory

/-! ### Disjoint Intrinsic Interiors and Coherent Realization Topologies -/

section NormedTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exists_subset_mem_intrinsicInterior_of_down_closed {S : Set (Finset E)}
    (h_ind : ∀ s ∈ S, AffineIndependent ℝ ((↑) : s → E))
    (h_down : ∀ s ∈ S, ∀ t ⊆ s, t.Nonempty → t ∈ S)
    {s : Finset E} (hs : s ∈ S) {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∃ t ∈ S, t ⊆ s ∧ x ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set E)) := by
  classical
  obtain ⟨w, hw₀, hw₁, rfl⟩ := Finset.mem_convexHull'.1 hx
  set t := s.filter fun y => w y ≠ 0
  have ht₁ : ∑ y ∈ t, w y = 1 := by rw [Finset.sum_filter_ne_zero, hw₁]
  have hts : t ⊆ s := Finset.filter_subset _ _
  have ht : t ∈ S := h_down s hs t hts (Finset.nonempty_of_sum_ne_zero (ht₁ ▸ one_ne_zero))
  refine ⟨t, ht, hts, ?_⟩
  rw [← Finset.setOfPred_mem, ← Subtype.range_coe_subtype,
    (h_ind t ht).mem_intrinsicInterior_convexHull_iff]
  have ht₁' : ∑ y : t, w y = 1 := by rw [Finset.sum_coe_sort t w, ht₁]
  refine ⟨fun y => w y, fun y => (hw₀ _ (Finset.mem_filter.1 y.2).1).lt_of_ne'
    (Finset.mem_filter.1 y.2).2, ht₁', ?_⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ ht₁',
    Finset.sum_coe_sort t fun y => w y • y]
  exact Finset.sum_filter_of_ne fun _ _ hy => left_ne_zero_of_smul hy

/-- Construct a `Geometry.SimplicialComplex ℝ E` directly from nonempty affinely independent
vertex sets closed under nonempty subsets and having pairwise disjoint intrinsic interiors. -/
def mkOfDisjointInteriors (S : Set (Finset E)) (h_ne : ∀ s ∈ S, s.Nonempty)
    (h_ind : ∀ s ∈ S, AffineIndependent ℝ ((↑) : s → E))
    (h_down : ∀ s ∈ S, ∀ t ⊆ s, t.Nonempty → t ∈ S)
    (h_disj : ∀ s ∈ S, ∀ t ∈ S, s ≠ t →
      Disjoint (intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
        (intrinsicInterior ℝ (convexHull ℝ (t : Set E)))) :
    Geometry.SimplicialComplex ℝ E where
  faces := S
  indep {s} hs := h_ind s hs
  isRelLowerSet_faces {s} hs := ⟨h_ne s hs, fun {t} hts ht => h_down s hs t hts ht⟩
  inter_subset_convexHull {_ _} hs ht _ hx := by
    obtain ⟨s', hs'S, hs's, hxs'⟩ :=
      exists_subset_mem_intrinsicInterior_of_down_closed h_ind h_down hs hx.1
    obtain ⟨t', ht'S, ht't, hxt'⟩ :=
      exists_subset_mem_intrinsicInterior_of_down_closed h_ind h_down ht hx.2
    have hst_eq : s' = t' := by_contra fun hne =>
      Set.disjoint_left.mp (h_disj s' hs'S t' ht'S hne) hxs' hxt'
    exact convexHull_mono (subset_inter (Finset.coe_subset.mpr hs's)
      (hst_eq ▸ Finset.coe_subset.mpr ht't)) (intrinsicInterior_subset hxs')

/-- The faces of `mkOfDisjointInteriors S ...` are `S`. -/
@[simp]
theorem mkOfDisjointInteriors_faces (S : Set (Finset E)) (h_ne : ∀ s ∈ S, s.Nonempty)
    (h_ind : ∀ s ∈ S, AffineIndependent ℝ ((↑) : s → E))
    (h_down : ∀ s ∈ S, ∀ t ⊆ s, t.Nonempty → t ∈ S)
    (h_disj : ∀ s ∈ S, ∀ t ∈ S, s ≠ t →
      Disjoint (intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
        (intrinsicInterior ℝ (convexHull ℝ (t : Set E)))) :
    (mkOfDisjointInteriors S h_ne h_ind h_down h_disj).faces = S := by rfl

/-- Necessary and sufficient condition for a collection of nonempty affinely independent vertex
sets in a real normed space to form a geometric simplicial complex: closure under nonempty faces
and pairwise disjoint intrinsic interiors of distinct simplices. -/
theorem isGeometricSimplicialCollection_iff_disjoint_intrinsicInterior {S : Set (Finset E)}
    (h_ne : ∀ s ∈ S, s.Nonempty) (h_ind : ∀ s ∈ S, AffineIndependent ℝ ((↑) : s → E)) :
    IsGeometricSimplicialCollection S ↔
      (∀ s ∈ S, ∀ t ⊆ s, t.Nonempty → t ∈ S) ∧
        ∀ s ∈ S, ∀ t ∈ S, s ≠ t →
          Disjoint (intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
            (intrinsicInterior ℝ (convexHull ℝ (t : Set E))) := by
  refine ⟨fun ⟨h_down, h_inter⟩ => ⟨h_down, ?_⟩, fun ⟨h_down, h_disj⟩ =>
    isGeometricSimplicialCollection_faces (mkOfDisjointInteriors S h_ne h_ind h_down h_disj)⟩
  let K : Geometry.SimplicialComplex ℝ E :=
    { faces := S
      indep := fun {s} hs => h_ind s hs
      isRelLowerSet_faces := fun {s} hs => ⟨h_ne s hs, fun {t} hts ht => h_down s hs t hts ht⟩
      inter_subset_convexHull := fun {s t} hs ht => by
        rcases h_inter s hs t ht with hdisj | ⟨_, _, hu_eq, hconv⟩
        · exact hdisj.inter_eq ▸ empty_subset _
        · rw [hconv, hu_eq] }
  exact fun s hs t ht hst => Set.disjoint_left.mpr fun _ hxs hxt =>
    hst (Geometry.SimplicialComplex.eq_of_mem_intrinsicInterior (K := K) hs ht hxs hxt)

/-- The coherent topology on `↥K.space`, defined as the supremum of the topologies coinduced by
all closed-simplex inclusions `spaceSimplexInclusion K s`. -/
@[instance_reducible]
def coherentTopology (K : Geometry.SimplicialComplex ℝ E) : TopologicalSpace ↥K.space :=
  ⨆ s : K.faces, TopologicalSpace.coinduced (spaceSimplexInclusion K s) inferInstance

/-- Open sets in `coherentTopology K` are those with open preimages in all closed simplices. -/
theorem isOpen_coherentTopology_iff (K : Geometry.SimplicialComplex ℝ E) (U : Set ↥K.space) :
    (coherentTopology K).IsOpen U ↔ ∀ s : K.faces, IsOpen (spaceSimplexInclusion K s ⁻¹' U) :=
  isOpen_iSup_iff

/-- Closed sets in `coherentTopology K` are those with closed preimages in all closed simplices. -/
theorem isClosed_coherentTopology_iff (K : Geometry.SimplicialComplex ℝ E) (F : Set ↥K.space) :
    @IsClosed ↥K.space (coherentTopology K) F ↔
      ∀ s : K.faces, IsClosed (spaceSimplexInclusion K s ⁻¹' F) := by
  rw [coherentTopology, isClosed_iSup_iff]
  exact forall_congr' fun _ => isClosed_coinduced

/-- Every simplex inclusion `spaceSimplexInclusion K s` is continuous into `coherentTopology K`. -/
theorem continuous_spaceSimplexInclusion_coherentTopology
    (K : Geometry.SimplicialComplex ℝ E) (s : K.faces) :
    @Continuous _ _ _ (coherentTopology K) (spaceSimplexInclusion K s) :=
  continuous_iSup_rng continuous_coinduced_rng

/-- Finest-topology universal property of `coherentTopology K`: if `t'` makes every simplex
inclusion continuous, then `coherentTopology K ≤ t'`. -/
theorem coherentTopology_le_of_continuous_inclusion (K : Geometry.SimplicialComplex ℝ E)
    (t' : TopologicalSpace ↥K.space)
    (h : ∀ s : K.faces, @Continuous _ _ _ t' (spaceSimplexInclusion K s)) :
    coherentTopology K ≤ t' :=
  iSup_le fun s => continuous_iff_coinduced_le.mp (h s)

/-- The coherent topology on `↥K.space` is finer than (or equal to) the subspace topology. -/
theorem coherentTopology_le_subspace (K : Geometry.SimplicialComplex ℝ E) :
    coherentTopology K ≤ (inferInstance : TopologicalSpace ↥K.space) :=
  coherentTopology_le_of_continuous_inclusion K inferInstance fun s =>
    continuous_inclusion (K.convexHull_subset_space s.2)

/-- Canonical coherent `TopologicalSpace` instance on `Realization K`. -/
instance instTopologicalSpaceRealization (K : Geometry.SimplicialComplex ℝ E) :
    TopologicalSpace (Realization K) :=
  TopologicalSpace.induced Realization.toSpace (coherentTopology K)

/-- Open sets of `Realization K` are characterized by open preimages in all closed simplices. -/
theorem isOpen_realization_iff (K : Geometry.SimplicialComplex ℝ E) (U : Set (Realization K)) :
    IsOpen U ↔ ∀ s : K.faces, IsOpen (simplexInclusion K s ⁻¹' U) := by
  rw [@isOpen_induced_iff (Realization K) ↥K.space (coherentTopology K) U Realization.toSpace]
  refine ⟨fun ⟨V, hV, hpre⟩ s => hpre ▸ (isOpen_coherentTopology_iff K V).mp hV s, fun h => ?_⟩
  exact ⟨Realization.ofSpace ⁻¹' U, (isOpen_coherentTopology_iff K _).mpr h, rfl⟩

/-- Closed sets of `Realization K` are characterized by closed preimages in all closed simplices. -/
theorem isClosed_realization_iff (K : Geometry.SimplicialComplex ℝ E) (F : Set (Realization K)) :
    IsClosed F ↔ ∀ s : K.faces, IsClosed (simplexInclusion K s ⁻¹' F) := by
  simp only [← isOpen_compl_iff, isOpen_realization_iff, preimage_compl]

/-- Every closed-simplex inclusion `simplexInclusion K s` is continuous into `Realization K`. -/
theorem continuous_simplexInclusion (K : Geometry.SimplicialComplex ℝ E) (s : K.faces) :
    Continuous (simplexInclusion K s) :=
  continuous_def.mpr fun U hU => (isOpen_realization_iff K U).mp hU s

/-- The comparison map `Realization.toSpace : Realization K → ↥K.space` is continuous. -/
theorem continuous_realization_toSpace (K : Geometry.SimplicialComplex ℝ E) :
    Continuous (Realization.toSpace : Realization K → ↥K.space) :=
  continuous_iff_le_induced.mpr (induced_mono (coherentTopology_le_subspace K))

/-- Whenever the closed geometric simplices of `K` form a locally finite family in `E`, the
coherent topology on `↥K.space` coincides with the ambient subspace topology. -/
theorem coherentTopology_eq_subspace_of_locallyFinite {K : Geometry.SimplicialComplex ℝ E}
    (hlf : LocallyFinite (fun s : K.faces ↦ convexHull ℝ (s.1 : Set E))) :
    coherentTopology K = (inferInstance : TopologicalSpace ↥K.space) := by
  apply le_antisymm (coherentTopology_le_subspace K)
  intro U hU
  rw [← isClosed_compl_iff]
  set F : Set ↥K.space := Uᶜ
  have hFs : ∀ s : K.faces, IsClosed (spaceSimplexInclusion K s ⁻¹' F) :=
    (isClosed_coherentTopology_iff K F).mp
      ((@isOpen_compl_iff ↥K.space F (coherentTopology K)).mp (by simpa [F] using hU))
  let G : K.faces → Set E := fun s ↦ Subtype.val '' (spaceSimplexInclusion K s ⁻¹' F)
  have hG_sub : ∀ s : K.faces, G s ⊆ convexHull ℝ (s.1 : Set E) := by
    rintro s _ ⟨y, -, rfl⟩; exact y.2
  have hUnion_closed : IsClosed (⋃ s : K.faces, G s) :=
    (hlf.subset hG_sub).isClosed_iUnion fun s =>
      (s.1.finite_toSet.isClosed_convexHull ℝ).isClosedEmbedding_subtypeVal.isClosedMap _ (hFs s)
  have hpre : (Subtype.val : ↥K.space → E) ⁻¹' (⋃ s : K.faces, G s) = F := by
    ext x
    simp only [mem_preimage, mem_iUnion, G, mem_image]
    refine ⟨fun ⟨s, y, hyF, hyx⟩ =>
      (Subtype.ext hyx : spaceSimplexInclusion K s y = x) ▸ hyF, fun hxF => ?_⟩
    obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp x.2
    exact ⟨⟨s, hs⟩, ⟨x.1, hxs⟩, hxF, rfl⟩
  exact hpre ▸ hUnion_closed.preimage continuous_subtype_val

/-- For every finite geometric simplicial complex `K`, the coherent topology on `↥K.space`
coincides with the ambient subspace topology. -/
theorem coherentTopology_eq_subspace_of_finite {K : Geometry.SimplicialComplex ℝ E}
    (hfin : K.faces.Finite) :
    coherentTopology K = (inferInstance : TopologicalSpace ↥K.space) := by
  have : Finite K.faces := hfin.to_subtype
  exact coherentTopology_eq_subspace_of_locallyFinite (locallyFinite_of_finite _)

/-- For a finite geometric simplicial complex `K`, `Realization K` is canonically homeomorphic to
`↥K.space` equipped with the ambient subspace topology. -/
def realizationHomeomorphSpace {K : Geometry.SimplicialComplex ℝ E} (hfin : K.faces.Finite) :
    Realization K ≃ₜ ↥K.space where
  toEquiv := Realization.spaceEquiv K
  continuous_toFun := continuous_realization_toSpace K
  continuous_invFun := by
    rw [continuous_iff_le_induced]
    change (inferInstance : TopologicalSpace ↥K.space) ≤
      TopologicalSpace.induced Realization.ofSpace
        (TopologicalSpace.induced Realization.toSpace (coherentTopology K))
    rw [induced_compose, show Realization.toSpace ∘ Realization.ofSpace = id from rfl,
      @induced_id ↥K.space (coherentTopology K), coherentTopology_eq_subspace_of_finite hfin]

/-- Forward application of `realizationHomeomorphSpace` is `Realization.toSpace`. -/
@[simp]
theorem realizationHomeomorphSpace_apply {K : Geometry.SimplicialComplex ℝ E}
    (hfin : K.faces.Finite) (x : Realization K) :
    realizationHomeomorphSpace hfin x = x.toSpace := by rfl

/-- Inverse application of `realizationHomeomorphSpace` is `Realization.ofSpace`. -/
@[simp]
theorem realizationHomeomorphSpace_symm_apply {K : Geometry.SimplicialComplex ℝ E}
    (hfin : K.faces.Finite) (y : ↥K.space) :
    (realizationHomeomorphSpace hfin).symm y = Realization.ofSpace y := by rfl

end NormedTheory

/-! ### Private Combinatorial and Affine Helpers for Concrete Euclidean Complexes -/

private theorem affineIndependent_finset_of_sum_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {t : Finset E}
    (h : ∀ u : E → ℝ, ∑ x ∈ t, u x = 0 → ∑ x ∈ t, u x • x = 0 → ∀ x ∈ t, u x = 0) :
    AffineIndependent ℝ ((↑) : t → E) := by
  classical
  rw [affineIndependent_iff]
  intro fs w hsum hcomb e he
  let u : E → ℝ := fun x => if hx : x ∈ t then if (⟨x, hx⟩ : t) ∈ fs then w ⟨x, hx⟩ else 0 else 0
  have h_inter : t.attach ∩ fs = fs := Finset.inter_eq_right.mpr fun i _ => Finset.mem_attach t i
  have hu_sum : ∑ x ∈ t, u x = 0 := by
    rw [← Finset.sum_attach]
    simpa [u, Finset.sum_ite_mem, h_inter] using hsum
  have hu_comb : ∑ x ∈ t, u x • x = 0 := by
    rw [← Finset.sum_attach]
    simpa [u, ite_smul, Finset.sum_ite_mem, h_inter] using hcomb
  simpa [u, e.2, he] using h u hu_sum hu_comb e.1 e.2

private theorem affineIndependent_singleton_finset {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : E) : AffineIndependent ℝ ((↑) : ({p} : Finset E) → E) := by
  have : Subsingleton ({p} : Finset E) := ⟨fun a b =>
    Subtype.ext ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)⟩
  exact affineIndependent_of_subsingleton ℝ _

private theorem affineIndependent_pair_finset {E : Type*} [AddCommGroup E] [Module ℝ E]
    [NoZeroSMulDivisors ℝ E] {p q : E} (hpq : p ≠ q) {s : Finset E} (hs : (s : Set E) = {p, q}) :
    AffineIndependent ℝ ((↑) : s → E) := by
  classical
  have hs_eq : s = {p, q} := Finset.coe_inj.mp (hs.trans (by simp))
  subst hs_eq
  refine affineIndependent_finset_of_sum_eq_zero fun u hsum hcomb x hx => ?_
  rw [Finset.sum_pair hpq] at hsum hcomb
  have huq : u q = -u p := eq_neg_of_add_eq_zero_right hsum
  rw [huq, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hcomb
  have hup : u p = 0 := (smul_eq_zero.mp hcomb).resolve_right (sub_ne_zero.mpr hpq)
  rcases Finset.mem_insert.mp hx with rfl | hxq
  · exact hup
  · rw [Finset.mem_singleton.mp hxq, huq, hup, neg_zero]

private theorem mem_openSegment_of_mem_intrinsicInterior_pair {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p q : E} (hpq : p ≠ q) {s : Finset E} (hs : (s : Set E) = {p, q}) {x : E}
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧ a • p + b • q = x := by
  classical
  have hs_eq : s = {p, q} := Finset.coe_inj.mp (hs.trans (by simp))
  subst hs_eq
  have hind := affineIndependent_pair_finset hpq (s := {p, q}) (by simp)
  rw [← Finset.setOfPred_mem, ← Subtype.range_coe_subtype,
    hind.mem_intrinsicInterior_convexHull_iff] at hx
  obtain ⟨w, hw_pos, hw_sum, hw_comb⟩ := hx
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum] at hw_comb
  let u : E → ℝ := fun y => if hy : y ∈ ({p, q} : Finset E) then w ⟨y, hy⟩ else 0
  have hu_eq : ∀ i : ({p, q} : Finset E), u i.1 = w i := fun i => by
    dsimp [u]
    split_ifs with h
    · rfl
    · exact (h i.2).elim
  have hu_sum : u p + u q = 1 := by
    rw [← Finset.sum_pair hpq, ← Finset.sum_attach, Finset.attach_eq_univ]
    simpa only [hu_eq] using hw_sum
  have hu_comb : u p • p + u q • q = x := by
    rw [← Finset.sum_pair (f := fun y => u y • y) hpq, ← Finset.sum_attach, Finset.attach_eq_univ]
    simpa only [hu_eq] using hw_comb
  exact ⟨w ⟨p, by simp⟩, w ⟨q, by simp⟩, hw_pos _, hw_pos _,
    by simpa [u] using hu_sum, by simpa [u] using hu_comb⟩

private theorem eq_singleton_of_nonempty_subset {α : Type*} {p : α} {t : Finset α}
    (ht : t.Nonempty) (hts : t ⊆ {p}) : t = {p} :=
  let ⟨_, hx⟩ := ht
  Finset.Subset.antisymm hts
    (Finset.singleton_subset_iff.mpr (Finset.mem_singleton.mp (hts hx) ▸ hx))

private theorem eq_of_nonempty_subset_cons {α : Type*} {p q : α} {h : p ∉ ({q} : Finset α)}
    {t : Finset α} (ht : t.Nonempty) (hte : t ⊆ Finset.cons p {q} h) :
    t = {p} ∨ t = {q} ∨ t = Finset.cons p {q} h := by
  by_cases hp : p ∈ t <;> by_cases hq : q ∈ t
  · refine Or.inr (Or.inr (Finset.Subset.antisymm hte fun x hx => ?_))
    rcases Finset.mem_cons.mp hx with rfl | hxq
    · exact hp
    · exact Finset.mem_singleton.mp hxq ▸ hq
  · refine Or.inl (Finset.Subset.antisymm (fun x hx => ?_) (Finset.singleton_subset_iff.mpr hp))
    rcases Finset.mem_cons.mp (hte hx) with rfl | hxq
    · exact Finset.mem_singleton_self _
    · exact (hq (Finset.mem_singleton.mp hxq ▸ hx)).elim
  · refine Or.inr (Or.inl (Finset.Subset.antisymm (fun x hx => ?_)
      (Finset.singleton_subset_iff.mpr hq)))
    rcases Finset.mem_cons.mp (hte hx) with rfl | hxq
    · exact (hp hx).elim
    · exact hxq
  · obtain ⟨x, hx⟩ := ht
    rcases Finset.mem_cons.mp (hte hx) with rfl | hxq
    · exact (hp hx).elim
    · exact (hq (Finset.mem_singleton.mp hxq ▸ hx)).elim

/-! ### Concrete Euclidean Complexes and Source-Errata Witnesses -/

private def exA0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
private def exA1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 0]
private def exA2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
private def exA3 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![6, 3]

private theorem exA_ne :
    exA0 ≠ exA1 ∧ exA0 ≠ exA2 ∧ exA1 ≠ exA2 ∧ exA1 ≠ exA3 ∧ exA2 ≠ exA3 ∧ exA0 ≠ exA3 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h0 := congrArg (fun v => v.ofLp 0) h; norm_num [exA0, exA1] at h0
  · have h0 := congrArg (fun v => v.ofLp 0) h; norm_num [exA0, exA2] at h0
  · have h0 := congrArg (fun v => v.ofLp 0) h; norm_num [exA1, exA2] at h0
  · have h0 := congrArg (fun v => v.ofLp 0) h; norm_num [exA1, exA3] at h0
  · have h0 := congrArg (fun v => v.ofLp 0) h; norm_num [exA2, exA3] at h0
  · have h0 := congrArg (fun v => v.ofLp 0) h; norm_num [exA0, exA3] at h0

private def exTri1 : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.cons exA0 (Finset.cons exA1 {exA2} (by simp [exA_ne.2.2.1]))
    (by simp [exA_ne.1, exA_ne.2.1])

private def exTri2 : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.cons exA1 (Finset.cons exA2 {exA3} (by simp [exA_ne.2.2.2.2.1]))
    (by simp [exA_ne.2.2.1, exA_ne.2.2.2.1])

private def exEdge03 : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.cons exA0 {exA3} (by simp [exA_ne.2.2.2.2.2])

/-- Concrete three-element collection `{{a₀, a₁, a₂}, {a₁, a₂, a₃}, {a₀, a₃}}` in `ℝ²` with
`a₀ = (0, 0)`, `a₁ = (4, 0)`, `a₂ = (2, 3)`, `a₃ = (6, 3)` illustrating a collection of genuine
simplices that fails to be a simplicial complex. -/
def nonSimplicialExample : Set (Finset (EuclideanSpace ℝ (Fin 2))) :=
  {exTri1, exTri2, exEdge03}

/-- Each member of `nonSimplicialExample` is nonempty and affinely independent in `ℝ²`. -/
theorem nonSimplicialExample_indep :
    ∀ s ∈ nonSimplicialExample,
      s.Nonempty ∧ AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 2)) := by
  rintro s (rfl | rfl | rfl)
  · refine ⟨⟨exA0, by simp [exTri1]⟩,
      affineIndependent_finset_of_sum_eq_zero fun u hs hc x hx => ?_⟩
    simp only [exTri1, Finset.sum_cons, Finset.sum_singleton] at hs hc
    have hc0 := congrArg (fun v => v.ofLp 0) hc
    have hc1 := congrArg (fun v => v.ofLp 1) hc
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hc0 hc1
    change u exA0 * 0 + (u exA1 * 4 + u exA2 * 2) = 0 at hc0
    change u exA0 * 0 + (u exA1 * 0 + u exA2 * 3) = 0 at hc1
    rcases (by simpa [exTri1] using hx : x = exA0 ∨ x = exA1 ∨ x = exA2) with rfl | rfl | rfl <;>
      linarith
  · refine ⟨⟨exA1, by simp [exTri2]⟩,
      affineIndependent_finset_of_sum_eq_zero fun u hs hc x hx => ?_⟩
    simp only [exTri2, Finset.sum_cons, Finset.sum_singleton] at hs hc
    have hc0 := congrArg (fun v => v.ofLp 0) hc
    have hc1 := congrArg (fun v => v.ofLp 1) hc
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hc0 hc1
    change u exA1 * 4 + (u exA2 * 2 + u exA3 * 6) = 0 at hc0
    change u exA1 * 0 + (u exA2 * 3 + u exA3 * 3) = 0 at hc1
    rcases (by simpa [exTri2] using hx : x = exA1 ∨ x = exA2 ∨ x = exA3) with rfl | rfl | rfl <;>
      linarith
  · exact ⟨⟨exA0, by simp [exEdge03]⟩,
      affineIndependent_pair_finset exA_ne.2.2.2.2.2 (by simp [exEdge03])⟩

/-- The collection `nonSimplicialExample` is not a geometric simplicial collection. -/
theorem not_isGeometricSimplicialCollection_nonSimplicialExample :
    ¬ IsGeometricSimplicialCollection nonSimplicialExample := by
  rintro ⟨h_down, _⟩
  have hmem : {exA0} ∈ nonSimplicialExample :=
    h_down exTri1 (by simp [nonSimplicialExample]) {exA0}
      (Finset.singleton_subset_iff.mpr (by simp [exTri1])) (Finset.singleton_nonempty _)
  rcases hmem with h1 | h2 | h3
  · exact exA_ne.1 (Finset.mem_singleton.mp (h1 ▸ by simp [exTri1])).symm
  · exact exA_ne.1 (Finset.mem_singleton.mp (h2 ▸ by simp [exTri2])).symm
  · exact exA_ne.2.2.2.2.2 (Finset.mem_singleton.mp (h3 ▸ by simp [exEdge03])).symm

/-- Point `n` along the standard real line `EuclideanSpace ℝ (Fin 1)`. -/
def natLinePoint (n : ℕ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(n : ℝ)]

/-- Coordinate `0` of `natLinePoint n` is `(n : ℝ)`. -/
@[simp]
theorem natLinePoint_apply_zero (n : ℕ) : (natLinePoint n).ofLp 0 = (n : ℝ) := by rfl

/-- Injectivity simp-lemma for `natLinePoint`. -/
@[simp]
theorem natLinePoint_inj {m n : ℕ} : natLinePoint m = natLinePoint n ↔ m = n :=
  ⟨fun h => Nat.cast_injective (congrArg (fun v => v.ofLp 0) h), fun h => h ▸ rfl⟩

/-- The `1`-simplex `[n, n + 1]` in `EuclideanSpace ℝ (Fin 1)` as a two-element `Finset`. -/
def natLineEdge (n : ℕ) : Finset (EuclideanSpace ℝ (Fin 1)) :=
  Finset.cons (natLinePoint n) {natLinePoint (n + 1)} (by simp)

/-- Set coercion of `natLineEdge n`. -/
@[simp]
theorem coe_natLineEdge (n : ℕ) :
    (natLineEdge n : Set (EuclideanSpace ℝ (Fin 1))) = {natLinePoint n, natLinePoint (n + 1)} := by
  simp [natLineEdge]

/-- Membership in `natLineEdge n`. -/
@[simp]
theorem mem_natLineEdge {n : ℕ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ natLineEdge n ↔ x = natLinePoint n ∨ x = natLinePoint (n + 1) := by
  simp [natLineEdge]

private theorem unitInterval_indep :
    AffineIndependent ℝ ((↑) : natLineEdge 0 → EuclideanSpace ℝ (Fin 1)) :=
  affineIndependent_pair_finset (by simp) (coe_natLineEdge 0)

/-- Standard `1`-simplex complex on `[0, 1]` in `EuclideanSpace ℝ (Fin 1)`. -/
def unitIntervalComplex : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 1)) :=
  simplexFaceComplex (natLineEdge 0) unitInterval_indep

/-- The unit interval complex has dimension `1`. -/
theorem complexDim_unitIntervalComplex : complexDim unitIntervalComplex = 1 := by
  rw [unitIntervalComplex,
    complexDim_simplexFaceComplex ⟨natLinePoint 0, by simp⟩ unitInterval_indep, faceDim_def,
    natLineEdge, Finset.card_cons, Finset.card_singleton]

/-- Counterexample showing `coherentTopology` is not the coarsest topology making all simplex
inclusions continuous: on `unitIntervalComplex`, the indiscrete topology `⊤` makes every simplex
inclusion continuous while omitting open subsets of `coherentTopology`. -/
theorem not_coarsest_coherentTopology_unitInterval :
    (∀ s : unitIntervalComplex.faces,
      @Continuous _ _ _ (⊤ : TopologicalSpace ↥unitIntervalComplex.space)
        (spaceSimplexInclusion unitIntervalComplex s)) ∧
      ∃ U : Set ↥unitIntervalComplex.space,
        (coherentTopology unitIntervalComplex).IsOpen U ∧
          ¬ (⊤ : TopologicalSpace ↥unitIntervalComplex.space).IsOpen U := by
  refine ⟨fun _ => continuous_top, ?_⟩
  have h0_mem : natLinePoint 0 ∈ unitIntervalComplex.space := by
    rw [unitIntervalComplex, simplexFaceComplex_space]; exact subset_convexHull ℝ _ (by simp)
  have h1_mem : natLinePoint 1 ∈ unitIntervalComplex.space := by
    rw [unitIntervalComplex, simplexFaceComplex_space]; exact subset_convexHull ℝ _ (by simp)
  let x0 : ↥unitIntervalComplex.space := ⟨natLinePoint 0, h0_mem⟩
  let x1 : ↥unitIntervalComplex.space := ⟨natLinePoint 1, h1_mem⟩
  refine ⟨{x0}ᶜ, coherentTopology_le_subspace _ _ isClosed_singleton.isOpen_compl, ?_⟩
  change ¬ IsOpen[⊤] {x0}ᶜ
  rw [TopologicalSpace.isOpen_top_iff]
  rintro (hemp | huniv)
  · have hx1 : x1 ∈ ({x0}ᶜ : Set _) := by simp [x0, x1]
    rw [hemp] at hx1
    exact hx1
  · have hx0 : x0 ∉ ({x0}ᶜ : Set _) := by simp
    rw [huniv] at hx0
    exact hx0 trivial

private theorem natLineEdge_injective : Function.Injective natLineEdge := fun m n h => by
  have hm : natLinePoint m ∈ natLineEdge n := h ▸ mem_natLineEdge.mpr (Or.inl rfl)
  have hm1 : natLinePoint (m + 1) ∈ natLineEdge n := h ▸ mem_natLineEdge.mpr (Or.inr rfl)
  simp only [mem_natLineEdge, natLinePoint_inj] at hm hm1
  omega

private theorem natLinePoint_notMem_intrinsicInterior_edge (m n : ℕ) :
    natLinePoint m ∉ intrinsicInterior ℝ (convexHull ℝ (natLineEdge n : Set _)) := fun hx => by
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ :=
    mem_openSegment_of_mem_intrinsicInterior_pair (by simp) (coe_natLineEdge n) hx
  have hc := congrArg (fun v => v.ofLp 0) hcomb
  simp only [PiLp.add_apply, PiLp.smul_apply, natLinePoint_apply_zero, smul_eq_mul,
    Nat.cast_add, Nat.cast_one] at hc
  have hm1 : n < m := by exact_mod_cast (by nlinarith : (n : ℝ) < (m : ℝ))
  have hm2 : m < n + 1 := by exact_mod_cast (by nlinarith : (m : ℝ) < (n : ℝ) + 1)
  omega

/-- Infinite `1`-dimensional simplicial complex on `[0, ∞) ⊆ ℝ` (`EuclideanSpace ℝ (Fin 1)`) with
vertices `{n}` and edges `{n, n + 1}` for all `n : ℕ`. -/
noncomputable def natLineComplex : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 1)) :=
  mkOfDisjointInteriors {s | (∃ n : ℕ, s = {natLinePoint n}) ∨ ∃ n : ℕ, s = natLineEdge n}
    (by rintro s (⟨n, rfl⟩ | ⟨n, rfl⟩)
        exacts [Finset.singleton_nonempty _, ⟨natLinePoint n, by simp⟩])
    (by rintro s (⟨n, rfl⟩ | ⟨n, rfl⟩)
        exacts [affineIndependent_singleton_finset _,
          affineIndependent_pair_finset (by simp) (coe_natLineEdge n)])
    (by rintro s (⟨n, rfl⟩ | ⟨n, rfl⟩) t hts ht
        · exact Or.inl ⟨n, eq_singleton_of_nonempty_subset ht hts⟩
        · rcases eq_of_nonempty_subset_cons ht hts with rfl | rfl | rfl
          exacts [Or.inl ⟨n, rfl⟩, Or.inl ⟨n + 1, rfl⟩, Or.inr ⟨n, rfl⟩])
    (by
      rintro s hs t ht hst
      rw [Set.disjoint_left]
      intro x hxs hxt
      rcases hs with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> rcases ht with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · simp only [Finset.coe_singleton, convexHull_singleton, intrinsicInterior_singleton,
          mem_singleton_iff] at hxs hxt
        exact hst (hxs.symm.trans hxt ▸ rfl)
      · simp only [Finset.coe_singleton, convexHull_singleton, intrinsicInterior_singleton,
          mem_singleton_iff] at hxs
        exact natLinePoint_notMem_intrinsicInterior_edge m n (hxs ▸ hxt)
      · simp only [Finset.coe_singleton, convexHull_singleton, intrinsicInterior_singleton,
          mem_singleton_iff] at hxt
        exact natLinePoint_notMem_intrinsicInterior_edge n m (hxt ▸ hxs)
      · obtain ⟨a1, b1, ha1, hb1, hab1, hcomb1⟩ :=
          mem_openSegment_of_mem_intrinsicInterior_pair (by simp) (coe_natLineEdge m) hxs
        obtain ⟨a2, b2, ha2, hb2, hab2, hcomb2⟩ :=
          mem_openSegment_of_mem_intrinsicInterior_pair (by simp) (coe_natLineEdge n) hxt
        have hc := congrArg (fun v => v.ofLp 0) (hcomb1.trans hcomb2.symm)
        simp only [PiLp.add_apply, PiLp.smul_apply, natLinePoint_apply_zero, smul_eq_mul,
          Nat.cast_add, Nat.cast_one] at hc
        rcases lt_or_gt_of_ne (fun h : m = n => hst (h ▸ rfl)) with hlt | hgt
        · have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          nlinarith
        · have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          nlinarith)

/-- Characterization of faces of `natLineComplex`. -/
@[simp]
theorem mem_natLineComplex_faces {s : Finset (EuclideanSpace ℝ (Fin 1))} :
    s ∈ natLineComplex.faces ↔
      (∃ n : ℕ, s = {natLinePoint n}) ∨ ∃ n : ℕ, s = natLineEdge n := by rfl

/-- `natLineComplex` has infinitely many faces. -/
theorem natLineComplex_faces_infinite : natLineComplex.faces.Infinite :=
  Set.infinite_of_injective_forall_mem natLineEdge_injective fun n =>
    mem_natLineComplex_faces.mpr (Or.inr ⟨n, rfl⟩)

/-- Despite having infinitely many faces, `natLineComplex` is locally finite in `ℝ`, so its
coherent topology coincides with the Euclidean subspace topology. -/
theorem coherentTopology_natLineComplex_eq_subspace :
    coherentTopology natLineComplex =
      (inferInstance : TopologicalSpace ↥natLineComplex.space) := by
  apply coherentTopology_eq_subspace_of_locallyFinite
  intro x
  let N : ℕ := Nat.ceil (x.ofLp 0 + 2)
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, ?_⟩
  let f : Fin N ⊕ Fin N → Finset (EuclideanSpace ℝ (Fin 1)) :=
    Sum.elim (fun k => {natLinePoint k.1}) (fun k => natLineEdge k.1)
  refine ((Set.finite_range f).preimage Subtype.val_injective.injOn).subset ?_
  rintro ⟨s, hs⟩ ⟨y, hy_conv, hy_ball⟩
  have hN_gt : y.ofLp 0 < (N : ℝ) := by
    have hnorm : ‖y - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
    have hcoord : |y.ofLp 0 - x.ofLp 0| ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) 0
    linarith [le_abs_self (y.ofLp 0 - x.ofLp 0), Nat.le_ceil (x.ofLp 0 + 2)]
  rcases mem_natLineComplex_faces.mp hs with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · simp only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hy_conv
    subst hy_conv
    rw [natLinePoint_apply_zero] at hN_gt
    exact ⟨Sum.inl ⟨n, Nat.cast_lt.mp hN_gt⟩, rfl⟩
  · dsimp only at hy_conv
    rw [coe_natLineEdge] at hy_conv
    have hn_le : (n : ℝ) ≤ y.ofLp 0 := by
      refine convexHull_min (t := {z : EuclideanSpace ℝ (Fin 1) | (n : ℝ) ≤ z.ofLp 0})
        (by rintro z (rfl | rfl) <;> simp) ?_ hy_conv
      intro u hu v hv a b ha hb hab
      simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
      nlinarith
    exact ⟨Sum.inr ⟨n, Nat.cast_lt.mp (lt_of_le_of_lt hn_le hN_gt)⟩, rfl⟩

/-- Disproof of the claim that every infinite
simplicial complex has coherent topology strictly finer than the ambient subspace topology. -/
theorem not_forall_infinite_coherentTopology_lt_subspace :
    ¬ ∀ K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 1)),
      K.faces.Infinite → coherentTopology K < (inferInstance : TopologicalSpace ↥K.space) :=
  fun h => (h natLineComplex natLineComplex_faces_infinite).ne
    coherentTopology_natLineComplex_eq_subspace

/-- The `n`-th outer vertex `(1 / (n + 1), 1 / (n + 1)²)` of `fanComplex` in `ℝ²`. -/
noncomputable def fanPoint (n : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / ((n : ℝ) + 1), 1 / ((n : ℝ) + 1) ^ 2]

/-- First coordinate of `fanPoint n`. -/
@[simp]
theorem fanPoint_apply_zero (n : ℕ) : (fanPoint n).ofLp 0 = 1 / ((n : ℝ) + 1) := by rfl

/-- Second coordinate of `fanPoint n`. -/
@[simp]
theorem fanPoint_apply_one (n : ℕ) : (fanPoint n).ofLp 1 = 1 / ((n : ℝ) + 1) ^ 2 := by rfl

/-- Every `fanPoint n` is nonzero. -/
theorem fanPoint_ne_zero (n : ℕ) : fanPoint n ≠ 0 := fun h => by
  have h0 := congrArg (fun v => v.ofLp 0) h
  simp only [fanPoint_apply_zero, PiLp.zero_apply] at h0
  linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]

/-- `fanPoint` is injective. -/
theorem fanPoint_injective : Function.Injective fanPoint := fun m n h => by
  have h0 := congrArg (fun v => v.ofLp 0) h
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [fanPoint_apply_zero] at h0
  field_simp at h0
  exact Nat.cast_injective (R := ℝ) (by linarith)

/-- The `n`-th edge `{0, fanPoint n}` of `fanComplex` as a two-element `Finset`. -/
noncomputable def fanEdge (n : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.cons 0 {fanPoint n} (by simp [fanPoint_ne_zero n, Ne.symm])

/-- Set coercion of `fanEdge n`. -/
@[simp]
theorem coe_fanEdge (n : ℕ) :
    (fanEdge n : Set (EuclideanSpace ℝ (Fin 2))) = {0, fanPoint n} := by
  simp [fanEdge]

/-- Membership in `fanEdge n`. -/
@[simp]
theorem mem_fanEdge {n : ℕ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ fanEdge n ↔ x = 0 ∨ x = fanPoint n := by
  simp [fanEdge]

private theorem eq_of_smul_fanPoint_eq {m n : ℕ} {b1 b2 : ℝ} (hb1 : 0 < b1)
    (h : b1 • fanPoint m = b2 • fanPoint n) : m = n ∧ b1 = b2 := by
  have hc0 := congrArg (fun v => v.ofLp 0) h
  have hc1 := congrArg (fun v => v.ofLp 1) h
  simp only [PiLp.smul_apply, fanPoint_apply_zero, fanPoint_apply_one, smul_eq_mul] at hc0 hc1
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  field_simp at hc0 hc1
  have hbn_pos : 0 < b1 * ((n : ℝ) + 1) := by positivity
  have hmn : m = n := Nat.cast_injective (R := ℝ) (by nlinarith)
  subst hmn
  exact ⟨rfl, by nlinarith⟩

private theorem zero_notMem_intrinsicInterior_fanEdge (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ intrinsicInterior ℝ (convexHull ℝ (fanEdge n : Set _)) :=
  fun hx => by
    obtain ⟨_, b, -, hb, -, hcomb⟩ :=
      mem_openSegment_of_mem_intrinsicInterior_pair (fanPoint_ne_zero n).symm (coe_fanEdge n) hx
    rw [smul_zero, zero_add] at hcomb
    exact fanPoint_ne_zero n ((smul_eq_zero.mp hcomb).resolve_left hb.ne')

private theorem fanPoint_notMem_intrinsicInterior_fanEdge (m n : ℕ) :
    fanPoint m ∉ intrinsicInterior ℝ (convexHull ℝ (fanEdge n : Set _)) := fun hx => by
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ :=
    mem_openSegment_of_mem_intrinsicInterior_pair (fanPoint_ne_zero n).symm (coe_fanEdge n) hx
  rw [smul_zero, zero_add] at hcomb
  have ⟨_, hb1⟩ := eq_of_smul_fanPoint_eq hb (hcomb.trans (one_smul ℝ (fanPoint m)).symm)
  linarith

/-- Infinite planar fan complex in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`) with central vertex `{0}`,
ray endpoints `{fanPoint n}`, and edges `{0, fanPoint n}` for all `n : ℕ`. -/
noncomputable def fanComplex : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)) :=
  mkOfDisjointInteriors {s | s = {0} ∨ (∃ n : ℕ, s = {fanPoint n}) ∨ ∃ n : ℕ, s = fanEdge n}
    (by rintro s (rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩)
        exacts [Finset.singleton_nonempty _, Finset.singleton_nonempty _, ⟨0, by simp⟩])
    (by rintro s (rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩)
        exacts [affineIndependent_singleton_finset _, affineIndependent_singleton_finset _,
          affineIndependent_pair_finset (fanPoint_ne_zero n).symm (coe_fanEdge n)])
    (by rintro s (rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩) t hts ht
        · exact Or.inl (eq_singleton_of_nonempty_subset ht hts)
        · exact Or.inr (Or.inl ⟨n, eq_singleton_of_nonempty_subset ht hts⟩)
        · rcases eq_of_nonempty_subset_cons ht hts with rfl | rfl | rfl
          exacts [Or.inl rfl, Or.inr (Or.inl ⟨n, rfl⟩), Or.inr (Or.inr ⟨n, rfl⟩)])
    (by
      rintro s hs t ht hst
      rw [Set.disjoint_left]
      intro x hxs hxt
      rcases hs with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> rcases ht with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
      · exact hst rfl
      · simp only [Finset.coe_singleton, convexHull_singleton, intrinsicInterior_singleton,
          mem_singleton_iff] at hxs hxt
        exact fanPoint_ne_zero n (hxt.symm.trans hxs)
      · simp only [Finset.coe_singleton, convexHull_singleton, intrinsicInterior_singleton,
          mem_singleton_iff] at hxs
        exact zero_notMem_intrinsicInterior_fanEdge n (hxs ▸ hxt)
      · simp only [Finset.coe_singleton, convexHull_singleton, intrinsicInterior_singleton,
          mem_singleton_iff] at hxs hxt
        exact fanPoint_ne_zero m (hxs.symm.trans hxt)
      · simp only [Finset.coe_singleton, convexHull_singleton, intrinsicInterior_singleton,
          mem_singleton_iff] at hxs hxt
        exact hst (hxs.symm.trans hxt ▸ rfl)
      · simp only [Finset.coe_singleton, convexHull_singleton, intrinsicInterior_singleton,
          mem_singleton_iff] at hxs
        exact fanPoint_notMem_intrinsicInterior_fanEdge m n (hxs ▸ hxt)
      · simp only [Finset.coe_singleton, convexHull_singleton, intrinsicInterior_singleton,
          mem_singleton_iff] at hxt
        exact zero_notMem_intrinsicInterior_fanEdge m (hxt ▸ hxs)
      · simp only [Finset.coe_singleton, convexHull_singleton, intrinsicInterior_singleton,
          mem_singleton_iff] at hxt
        exact fanPoint_notMem_intrinsicInterior_fanEdge n m (hxt ▸ hxs)
      · obtain ⟨_, b1, -, hb1, -, hcomb1⟩ :=
          mem_openSegment_of_mem_intrinsicInterior_pair (fanPoint_ne_zero m).symm (coe_fanEdge m)
            hxs
        obtain ⟨_, b2, -, _, -, hcomb2⟩ :=
          mem_openSegment_of_mem_intrinsicInterior_pair (fanPoint_ne_zero n).symm (coe_fanEdge n)
            hxt
        rw [smul_zero, zero_add] at hcomb1 hcomb2
        have ⟨hmn, _⟩ := eq_of_smul_fanPoint_eq hb1 (hcomb1.trans hcomb2.symm)
        exact hst (hmn ▸ rfl))

/-- Characterization of faces of `fanComplex`. -/
@[simp]
theorem mem_fanComplex_faces {s : Finset (EuclideanSpace ℝ (Fin 2))} :
    s ∈ fanComplex.faces ↔
      s = {0} ∨ (∃ n : ℕ, s = {fanPoint n}) ∨ ∃ n : ℕ, s = fanEdge n := by rfl

/-- `fanComplex` has infinitely many faces. -/
theorem fanComplex_faces_infinite : fanComplex.faces.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fanEdge) (fun m n h => ?_)
    fun n => mem_fanComplex_faces.mpr (Or.inr (Or.inr ⟨n, rfl⟩))
  have hm : fanPoint m ∈ fanEdge n := h ▸ mem_fanEdge.mpr (Or.inr rfl)
  rcases mem_fanEdge.mp hm with h0 | hmn
  · exact (fanPoint_ne_zero m h0).elim
  · exact fanPoint_injective hmn

private theorem tendsto_fanPoint_zero : Tendsto fanPoint atTop (𝓝 0) := by
  have hpi : Tendsto (fun n : ℕ => ![1 / ((n : ℝ) + 1), 1 / ((n : ℝ) + 1) ^ 2]) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [sq, one_div_mul_one_div] using h
  have hfn : (WithLp.toLp 2 ∘ fun n : ℕ => ![1 / ((n : ℝ) + 1), 1 / ((n : ℝ) + 1) ^ 2]) =
      fanPoint := rfl
  rw [← hfn]
  exact ((PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).tendsto 0).comp hpi

/-- For the infinite planar fan `fanComplex`, the coherent topology on `↥fanComplex.space` is
strictly finer (`<`) than the Euclidean subspace topology. -/
theorem coherentTopology_fanComplex_lt_subspace :
    coherentTopology fanComplex < (inferInstance : TopologicalSpace ↥fanComplex.space) := by
  refine lt_of_le_of_ne (coherentTopology_le_subspace fanComplex) fun heq => ?_
  let F : Set ↥fanComplex.space := {x | ∃ n : ℕ, (x : EuclideanSpace ℝ (Fin 2)) = fanPoint n}
  have hF_coh : @IsClosed ↥fanComplex.space (coherentTopology fanComplex) F := by
    rw [isClosed_coherentTopology_iff]
    rintro ⟨s, hs⟩
    rcases mem_fanComplex_faces.mp hs with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
    · convert isClosed_empty
      ext ⟨y, hy⟩
      simp only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hy
      subst hy
      simp [F, fanPoint_ne_zero, eq_comm]
    · convert isClosed_univ
      ext ⟨y, hy⟩
      simp only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hy
      subst hy
      simp [F]
    · let ym : ↥(convexHull ℝ (fanEdge m : Set _)) :=
        ⟨fanPoint m, subset_convexHull ℝ _ (by simp)⟩
      convert (isClosed_singleton : IsClosed ({ym} : Set _))
      ext y
      simp only [mem_preimage, F, mem_ofPred_eq, coe_spaceSimplexInclusion_apply, mem_singleton_iff]
      refine ⟨fun ⟨n, hy_eq⟩ => ?_, fun h => h ▸ ⟨m, rfl⟩⟩
      have hy_conv : (y : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ ({0, fanPoint m} : Set _) := by
        simpa using y.2
      rw [convexHull_pair] at hy_conv
      obtain ⟨_, b, _, hb, _, hcomb⟩ := hy_conv
      rw [smul_zero, zero_add] at hcomb
      have hb_pos : 0 < b := hb.lt_of_ne' fun hb0 => by
        rw [hb0, zero_smul] at hcomb
        exact fanPoint_ne_zero n (hy_eq.symm.trans hcomb.symm)
      have ⟨hmn, _⟩ :=
        eq_of_smul_fanPoint_eq hb_pos (hcomb.trans (hy_eq.trans (one_smul ℝ _).symm))
      exact Subtype.ext (hy_eq.trans (hmn ▸ rfl))
  have hF_sub : IsClosed F := by
    exact @Eq.ndrec _ (coherentTopology fanComplex) (fun t => @IsClosed _ t F) hF_coh _ heq
  let x0 : ↥fanComplex.space :=
    ⟨0, fanComplex.subset_space (mem_fanComplex_faces.mpr (Or.inl rfl)) (by simp)⟩
  let xn : ℕ → ↥fanComplex.space := fun n =>
    ⟨fanPoint n, fanComplex.subset_space (mem_fanComplex_faces.mpr (Or.inr (Or.inl ⟨n, rfl⟩)))
      (by simp)⟩
  obtain ⟨n, hn⟩ := hF_sub.mem_of_tendsto (tendsto_subtype_rng.mpr tendsto_fanPoint_zero :
    Tendsto xn atTop (𝓝 x0)) (Eventually.of_forall fun n => ⟨n, rfl⟩)
  exact fanPoint_ne_zero n hn.symm

end Papers.arxiv_2512_01323
