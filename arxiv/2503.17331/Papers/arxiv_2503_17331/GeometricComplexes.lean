module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Tellez, Enrique Torres-Giese, "A
   Topological Data Analysis Framework for Quantifying Necrosis in Glioblastomas",
   arXiv:2503.17331, https://arxiv.org/abs/2503.17331. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Constructive Geometric Simplicial Complexes in $\mathbb{R}^2$

This module constructs concrete finite geometric simplicial complexes in
$\mathbb{R}^2 = \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ 2)$ used in the sharpness
examples for `arXiv:2503.17331v1`, together with their geometric realizations (`.space`),
topological interiors, complement distance functions, and integral positivity properties under
standard Lean axioms:

- `ptA`, `ptB`, `ptC`: the vertices $A = (-1, 0)$, $B = (0, 1)$, $C = (1, 0)$ in $[-1, 1]^2$,
  together with `affineIndependent_ptABC` and `affineIndependent_subset_ptABC`.
- `singleVertexComplex2`: the single-vertex complex $E = \{\{A\}\}$ with realization $\{A\}$,
  empty interior, and vanishing distance to its complement.
- `pathComplex2`: the two-edge path complex $K_{\mathrm{path}} = \{\{A\}, \{B\}, \{C\}, \{A, B\},
  \{B, C\}\}$ with realization $[A, B] \cup [B, C]$, empty interior, and vanishing distance to its
  complement.
- `filledTriangleComplex2`: the filled $2$-simplex $\Delta(A, B, C)$ with realization
  $\mathrm{conv}\{A, B, C\}$, nonempty interior containing $(0, 1/3)$, strictly positive distance
  to its complement at $(0, 1/3)$, and strictly positive Lebesgue integral of
  $x \mapsto \mathrm{dist}(x, |\Delta(A, B, C)|^c)$.
- Subcomplex inclusion and face/space union lemmas relating `singleVertexComplex2`,
  `pathComplex2`, and `filledTriangleComplex2`.
-/

public section

namespace Papers.arxiv_2503_17331

section GeometricComplexes

/-- Helper constructor for points in $\mathbb{R}^2 = \mathrm{EuclideanSpace}\ \mathbb{R}\
(\mathrm{Fin}\ 2)$. -/
noncomputable def mkPt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

/-- Definitional unfolding of `mkPt2`. -/
lemma mkPt2_def (x y : ℝ) :
    mkPt2 x y = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y] := by rfl

/-- Coordinate evaluation of `mkPt2`. -/
@[simp] lemma mkPt2_apply (x y : ℝ) (i : Fin 2) : mkPt2 x y i = ![x, y] i := by rfl

/-- First coordinate of `mkPt2`. -/
lemma mkPt2_apply_zero (x y : ℝ) : mkPt2 x y 0 = x := by rfl

/-- Second coordinate of `mkPt2`. -/
lemma mkPt2_apply_one (x y : ℝ) : mkPt2 x y 1 = y := by rfl

/-- Vertex $A = (-1, 0) \in [-1, 1]^2$. -/
noncomputable def ptA : EuclideanSpace ℝ (Fin 2) := mkPt2 (-1) 0

/-- Definitional unfolding of `ptA`. -/
lemma ptA_def : ptA = mkPt2 (-1) 0 := by rfl

/-- Vertex $B = (0, 1) \in [-1, 1]^2$. -/
noncomputable def ptB : EuclideanSpace ℝ (Fin 2) := mkPt2 0 1

/-- Definitional unfolding of `ptB`. -/
lemma ptB_def : ptB = mkPt2 0 1 := by rfl

/-- Vertex $C = (1, 0) \in [-1, 1]^2$. -/
noncomputable def ptC : EuclideanSpace ℝ (Fin 2) := mkPt2 1 0

/-- Definitional unfolding of `ptC`. -/
lemma ptC_def : ptC = mkPt2 1 0 := by rfl

/-- Distinctness of `ptA` and `ptB`. -/
lemma ptA_ne_ptB : ptA ≠ ptB := by
  intro h; have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
  norm_num [ptA_def, ptB_def, mkPt2_apply_zero] at this

/-- Distinctness of `ptA` and `ptC`. -/
lemma ptA_ne_ptC : ptA ≠ ptC := by
  intro h; have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
  norm_num [ptA_def, ptC_def, mkPt2_apply_zero] at this

/-- Distinctness of `ptB` and `ptC`. -/
lemma ptB_ne_ptC : ptB ≠ ptC := by
  intro h; have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
  norm_num [ptB_def, ptC_def, mkPt2_apply_zero] at this

/-- The three vertices $A = (-1, 0)$, $B = (0, 1)$, $C = (1, 0)$ are affinely independent in
$\mathbb{R}^2$. -/
theorem affineIndependent_ptABC : AffineIndependent ℝ ![ptA, ptB, ptC] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![ptA, ptB, ptC] (0 : Fin 3)]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : (∑ i : {x : Fin 3 // x ≠ 0},
      g i • (![ptA, ptB, ptC] i.1 -ᵥ ![ptA, ptB, ptC] 0)).ofLp = 0 :=
    congrArg WithLp.ofLp hg
  rw [WithLp.ofLp_sum] at hg'
  have h0 := congrFun hg' 0
  have h1 := congrFun hg' 1
  simp only [Finset.sum_apply, Pi.zero_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul] at h0 h1
  let i1 : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
  let i2 : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
  have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {i1, i2} := by
    ext ⟨x, hx⟩
    fin_cases x <;> simp [i1, i2] at hx ⊢
  rw [huniv, Finset.sum_pair (by decide : i1 ≠ i2)] at h0 h1
  simp only [i1, i2, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero,
    vsub_eq_sub, WithLp.ofLp_sub, Pi.sub_apply] at h0 h1
  change g i1 * (ptB 0 - ptA 0) + g i2 * (ptC 0 - ptA 0) = 0 at h0
  change g i1 * (ptB 1 - ptA 1) + g i2 * (ptC 1 - ptA 1) = 0 at h1
  simp only [ptA_def, ptB_def, ptC_def, mkPt2_apply_zero, mkPt2_apply_one] at h0 h1
  have hg1 : g i1 = 0 := by linarith
  have hg2 : g i2 = 0 := by linarith
  intro i
  rcases i with ⟨x, hx⟩
  fin_cases x
  · exact (hx rfl).elim
  · exact hg1
  · exact hg2

/-- Any subset $U \subseteq \{A, B, C\}$ is affinely independent in $\mathbb{R}^2$. -/
lemma affineIndependent_subset_ptABC (U : Set (EuclideanSpace ℝ (Fin 2)))
    (hU : U ⊆ ({ptA, ptB, ptC} : Set (EuclideanSpace ℝ (Fin 2)))) :
    AffineIndependent ℝ (Subtype.val : U → EuclideanSpace ℝ (Fin 2)) := by
  let idx : EuclideanSpace ℝ (Fin 2) → Fin 3 :=
    fun p ↦ if p = ptA then 0 else if p = ptB then 1 else 2
  have hval : ∀ p ∈ ({ptA, ptB, ptC} : Set (EuclideanSpace ℝ (Fin 2))),
      ![ptA, ptB, ptC] (idx p) = p := by
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · simp [idx]
    · simp [idx, ptA_ne_ptB.symm]
    · simp [idx, ptA_ne_ptC.symm, ptB_ne_ptC.symm]
  have hinj : Function.Injective (fun x : U ↦ idx x.1) := by
    intro x y hxy
    apply Subtype.ext
    rw [← hval x.1 (hU x.2), ← hval y.1 (hU y.2)]
    exact congrArg ![ptA, ptB, ptC] hxy
  have hcomp := affineIndependent_ptABC.comp_embedding ⟨fun x : U ↦ idx x.1, hinj⟩
  have heq : (![ptA, ptB, ptC] ∘ (⟨fun x : U ↦ idx x.1, hinj⟩ : U ↪ Fin 3)) =
      (Subtype.val : U → EuclideanSpace ℝ (Fin 2)) := by
    funext x
    exact hval x.1 (hU x.2)
  rwa [heq] at hcomp

/-- Single-vertex geometric simplicial complex $E = \{\{A\}\}$ in $\mathbb{R}^2$. -/
noncomputable def singleVertexComplex2 : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Geometry.SimplicialComplex.ofAffineIndependent
    { faces := {({ptA} : Finset (EuclideanSpace ℝ (Fin 2)))}
      isRelLowerSet_faces := by
        intro σ hσ
        rw [Set.mem_singleton_iff] at hσ
        subst hσ
        refine ⟨Finset.singleton_nonempty ptA, fun τ hτσ hτ ↦ ?_⟩
        rcases Finset.subset_singleton_iff.mp hτσ with rfl | rfl
        · exact (Finset.not_nonempty_empty hτ).elim
        · exact Set.mem_singleton _ }
    (affineIndependent_subset_ptABC _ (by
      intro p hp
      simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left,
        Finset.mem_coe, Finset.mem_singleton] at hp
      exact Or.inl hp))

/-- Definitional unfolding of `singleVertexComplex2`. -/
lemma singleVertexComplex2_def :
    singleVertexComplex2 =
      Geometry.SimplicialComplex.ofAffineIndependent
        { faces := {({ptA} : Finset (EuclideanSpace ℝ (Fin 2)))}
          isRelLowerSet_faces := by
            intro σ hσ
            rw [Set.mem_singleton_iff] at hσ
            subst hσ
            refine ⟨Finset.singleton_nonempty ptA, fun τ hτσ hτ ↦ ?_⟩
            rcases Finset.subset_singleton_iff.mp hτσ with rfl | rfl
            · exact (Finset.not_nonempty_empty hτ).elim
            · exact Set.mem_singleton _ }
        (affineIndependent_subset_ptABC _ (by
          intro p hp
          simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left,
            Finset.mem_coe, Finset.mem_singleton] at hp
          exact Or.inl hp)) := by rfl

/-- Face-membership characterization of `singleVertexComplex2`. -/
@[simp]
lemma mem_singleVertexComplex2_faces_iff {σ : Finset (EuclideanSpace ℝ (Fin 2))} :
    σ ∈ singleVertexComplex2.faces ↔ σ = {ptA} := by
  dsimp only [singleVertexComplex2, Geometry.SimplicialComplex.ofAffineIndependent]
  exact Set.mem_singleton_iff

/-- Finiteness of the faces of `singleVertexComplex2`. -/
lemma singleVertexComplex2_faces_finite : singleVertexComplex2.faces.Finite :=
  Set.finite_singleton _

/-- Exhaustive case split for a nonempty subset of a two-element finset. -/
lemma subset_pair_eq_cases {α : Type*} [DecidableEq α] {a b : α}
    {τ : Finset α} (hτσ : τ ⊆ {a, b}) (hτ : τ.Nonempty) :
    τ = {a} ∨ τ = {b} ∨ τ = {a, b} := by
  by_cases ha : a ∈ τ
  · by_cases hb : b ∈ τ
    · right; right
      exact Finset.Subset.antisymm hτσ
        (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
    · left
      refine Finset.Subset.antisymm (fun x hx ↦ ?_) (Finset.singleton_subset_iff.mpr ha)
      have := hτσ hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact Finset.mem_singleton_self _
      · exact (hb hx).elim
  · right; left
    refine Finset.Subset.antisymm (fun x hx ↦ ?_) ?_
    · have := hτσ hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact (ha hx).elim
      · exact Finset.mem_singleton_self _
    · rcases hτ with ⟨x, hx⟩
      have := hτσ hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact (ha hx).elim
      · exact Finset.singleton_subset_iff.mpr hx

/-- Two-edge path (horn) geometric simplicial complex
$K_{\mathrm{path}} = \{\{A\}, \{B\}, \{C\}, \{A, B\}, \{B, C\}\}$ in $\mathbb{R}^2$. -/
noncomputable def pathComplex2 : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Geometry.SimplicialComplex.ofAffineIndependent
    { faces := {({ptA} : Finset _), {ptB}, {ptC}, {ptA, ptB}, {ptB, ptC}}
      isRelLowerSet_faces := by
        intro σ hσ
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
        rcases hσ with rfl | rfl | rfl | rfl | rfl
        · refine ⟨Finset.singleton_nonempty _, fun τ hτσ hτ ↦ ?_⟩
          rcases Finset.subset_singleton_iff.mp hτσ with rfl | rfl
          · exact (Finset.not_nonempty_empty hτ).elim
          · simp
        · refine ⟨Finset.singleton_nonempty _, fun τ hτσ hτ ↦ ?_⟩
          rcases Finset.subset_singleton_iff.mp hτσ with rfl | rfl
          · exact (Finset.not_nonempty_empty hτ).elim
          · simp
        · refine ⟨Finset.singleton_nonempty _, fun τ hτσ hτ ↦ ?_⟩
          rcases Finset.subset_singleton_iff.mp hτσ with rfl | rfl
          · exact (Finset.not_nonempty_empty hτ).elim
          · simp
        · refine ⟨by simp, fun τ hτσ hτ ↦ ?_⟩
          rcases subset_pair_eq_cases hτσ hτ with rfl | rfl | rfl <;> simp
        · refine ⟨by simp, fun τ hτσ hτ ↦ ?_⟩
          rcases subset_pair_eq_cases hτσ hτ with rfl | rfl | rfl <;> simp }
    (affineIndependent_subset_ptABC _ (by
      intro p hp
      simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, exists_prop,
        Finset.mem_coe] at hp
      rcases hp with ⟨σ, rfl | rfl | rfl | rfl | rfl, hpσ⟩ <;> simp at hpσ ⊢ <;> tauto))

/-- Face-membership characterization of `pathComplex2`. -/
@[simp]
lemma mem_pathComplex2_faces_iff {σ : Finset (EuclideanSpace ℝ (Fin 2))} :
    σ ∈ pathComplex2.faces ↔
      σ = {ptA} ∨ σ = {ptB} ∨ σ = {ptC} ∨ σ = {ptA, ptB} ∨ σ = {ptB, ptC} := by
  dsimp only [pathComplex2, Geometry.SimplicialComplex.ofAffineIndependent]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Finiteness of the faces of `pathComplex2`. -/
lemma pathComplex2_faces_finite : pathComplex2.faces.Finite := by
  dsimp only [pathComplex2, Geometry.SimplicialComplex.ofAffineIndependent]
  exact Set.toFinite _

/-- Filled $2$-simplex geometric simplicial complex $\Delta(A, B, C)$ in $\mathbb{R}^2$. -/
noncomputable def filledTriangleComplex2 :
    Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Geometry.SimplicialComplex.ofAffineIndependent
    { faces := {σ : Finset (EuclideanSpace ℝ (Fin 2)) |
        σ.Nonempty ∧ σ ⊆ ({ptA, ptB, ptC} : Finset (EuclideanSpace ℝ (Fin 2)))}
      isRelLowerSet_faces := fun {_} ⟨hσ, hsub⟩ ↦ ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, hτσ.trans hsub⟩⟩ }
    (affineIndependent_subset_ptABC _ (by
      intro p hp
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_coe] at hp
      rcases hp with ⟨σ, ⟨_, hsub⟩, hpσ⟩
      have hmem := hsub hpσ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact hmem))

/-- Face-membership characterization of `filledTriangleComplex2`. -/
@[simp]
lemma mem_filledTriangleComplex2_faces_iff {σ : Finset (EuclideanSpace ℝ (Fin 2))} :
    σ ∈ filledTriangleComplex2.faces ↔
      σ.Nonempty ∧ σ ⊆ ({ptA, ptB, ptC} : Finset (EuclideanSpace ℝ (Fin 2))) := by
  dsimp only [filledTriangleComplex2, Geometry.SimplicialComplex.ofAffineIndependent]
  exact Iff.rfl

/-- Finiteness of the faces of `filledTriangleComplex2`. -/
lemma filledTriangleComplex2_faces_finite : filledTriangleComplex2.faces.Finite := by
  refine (Finset.powerset ({ptA, ptB, ptC} : Finset (EuclideanSpace ℝ (Fin 2)))).finite_toSet.subset
    fun σ hσ ↦ ?_
  rw [mem_filledTriangleComplex2_faces_iff] at hσ
  exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr hσ.2)

/-- Subcomplex inclusion `singleVertexComplex2 ≤ pathComplex2`. -/
lemma singleVertexComplex2_le_pathComplex2 : singleVertexComplex2 ≤ pathComplex2 := by
  intro σ hσ
  rw [mem_singleVertexComplex2_faces_iff] at hσ
  rw [mem_pathComplex2_faces_iff]
  exact Or.inl hσ

/-- Subcomplex inclusion `pathComplex2 ≤ filledTriangleComplex2`. -/
lemma pathComplex2_le_filledTriangleComplex2 : pathComplex2 ≤ filledTriangleComplex2 := by
  intro σ hσ
  rw [mem_pathComplex2_faces_iff] at hσ
  rw [mem_filledTriangleComplex2_faces_iff]
  rcases hσ with rfl | rfl | rfl | rfl | rfl <;> refine ⟨by simp, fun x hx ↦ ?_⟩ <;>
    simp at hx ⊢ <;> tauto

/-- Subcomplex inclusion `singleVertexComplex2 ≤ filledTriangleComplex2`. -/
lemma singleVertexComplex2_le_filledTriangleComplex2 :
    singleVertexComplex2 ≤ filledTriangleComplex2 :=
  singleVertexComplex2_le_pathComplex2.trans pathComplex2_le_filledTriangleComplex2

/-- The faces of `singleVertexComplex2` and `pathComplex2` union to `pathComplex2.faces`. -/
lemma singleVertexComplex2_union_pathComplex2 :
    singleVertexComplex2.faces ∪ pathComplex2.faces = pathComplex2.faces :=
  Set.union_eq_right.mpr singleVertexComplex2_le_pathComplex2

/-- The faces of `singleVertexComplex2` and `filledTriangleComplex2` union to
`filledTriangleComplex2.faces`. -/
lemma singleVertexComplex2_union_filledTriangleComplex2 :
    singleVertexComplex2.faces ∪ filledTriangleComplex2.faces = filledTriangleComplex2.faces :=
  Set.union_eq_right.mpr singleVertexComplex2_le_filledTriangleComplex2

/-- The faces of `pathComplex2` and `filledTriangleComplex2` union to
`filledTriangleComplex2.faces`. -/
lemma pathComplex2_union_filledTriangleComplex2 :
    pathComplex2.faces ∪ filledTriangleComplex2.faces = filledTriangleComplex2.faces :=
  Set.union_eq_right.mpr pathComplex2_le_filledTriangleComplex2

private lemma space_mono {K L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    (hKL : K ≤ L) : K.space ⊆ L.space := by
  intro x hx
  simp only [Geometry.SimplicialComplex.space, Set.mem_iUnion, exists_prop] at hx ⊢
  rcases hx with ⟨σ, hσ, hxσ⟩
  exact ⟨σ, hKL hσ, hxσ⟩

/-- The geometric realizations of `singleVertexComplex2` and `pathComplex2` union to
`pathComplex2.space`. -/
lemma singleVertexComplex2_space_union_pathComplex2_space :
    singleVertexComplex2.space ∪ pathComplex2.space = pathComplex2.space :=
  Set.union_eq_right.mpr (space_mono singleVertexComplex2_le_pathComplex2)

/-- The geometric realizations of `singleVertexComplex2` and `filledTriangleComplex2` union to
`filledTriangleComplex2.space`. -/
lemma singleVertexComplex2_space_union_filledTriangleComplex2_space :
    singleVertexComplex2.space ∪ filledTriangleComplex2.space = filledTriangleComplex2.space :=
  Set.union_eq_right.mpr (space_mono singleVertexComplex2_le_filledTriangleComplex2)

/-- The geometric realizations of `pathComplex2` and `filledTriangleComplex2` union to
`filledTriangleComplex2.space`. -/
lemma pathComplex2_space_union_filledTriangleComplex2_space :
    pathComplex2.space ∪ filledTriangleComplex2.space = filledTriangleComplex2.space :=
  Set.union_eq_right.mpr (space_mono pathComplex2_le_filledTriangleComplex2)

/-- The geometric realization of `singleVertexComplex2` is the singleton $\{A\}$. -/
theorem singleVertexComplex2_space_eq : singleVertexComplex2.space = {ptA} := by
  ext p
  simp only [Geometry.SimplicialComplex.space, Set.mem_iUnion, exists_prop,
    mem_singleVertexComplex2_faces_iff, exists_eq_left, Finset.coe_singleton,
    convexHull_singleton]

/-- The geometric realization of `pathComplex2` is the union of the two segments
$[A, B] \cup [B, C]$. -/
theorem pathComplex2_space_eq :
    pathComplex2.space = segment ℝ ptA ptB ∪ segment ℝ ptB ptC := by
  ext p
  simp only [Geometry.SimplicialComplex.space, Set.mem_iUnion, exists_prop,
    mem_pathComplex2_faces_iff, Set.mem_union]
  constructor
  · rintro ⟨σ, hσ, hp⟩
    rcases hσ with rfl | rfl | rfl | rfl | rfl
    · simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hp
      subst hp
      exact Or.inl (left_mem_segment ℝ ptA ptB)
    · simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hp
      subst hp
      exact Or.inl (right_mem_segment ℝ ptA ptB)
    · simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hp
      subst hp
      exact Or.inr (right_mem_segment ℝ ptB ptC)
    · simp only [Finset.coe_insert, Finset.coe_singleton, convexHull_pair] at hp
      exact Or.inl hp
    · simp only [Finset.coe_insert, Finset.coe_singleton, convexHull_pair] at hp
      exact Or.inr hp
  · rintro (hp | hp)
    · refine ⟨{ptA, ptB}, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
      simpa only [Finset.coe_insert, Finset.coe_singleton, convexHull_pair] using hp
    · refine ⟨{ptB, ptC}, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ?_⟩
      simpa only [Finset.coe_insert, Finset.coe_singleton, convexHull_pair] using hp

/-- The geometric realization of `pathComplex2` is contained in $[A, B] \cup [B, C]$. -/
theorem pathComplex2_space_subset :
    pathComplex2.space ⊆ segment ℝ ptA ptB ∪ segment ℝ ptB ptC :=
  pathComplex2_space_eq.subset

private lemma eq_line_of_mem_segment_ptA_ptB {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ segment ℝ ptA ptB) : q 1 = q 0 + 1 := by
  rcases hq with ⟨a, b, _, _, hab, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ptA_def, ptB_def,
    mkPt2_apply_zero, mkPt2_apply_one]
  linarith

private lemma eq_line_of_mem_segment_ptB_ptC {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ segment ℝ ptB ptC) : q 1 = 1 - q 0 := by
  rcases hq with ⟨a, b, _, _, hab, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ptB_def, ptC_def,
    mkPt2_apply_zero, mkPt2_apply_one]
  linarith

private lemma eq_lines_of_mem_pathComplex2_space {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ pathComplex2.space) : q 1 = q 0 + 1 ∨ q 1 = 1 - q 0 := by
  rcases pathComplex2_space_subset hq with h | h
  · exact Or.inl (eq_line_of_mem_segment_ptA_ptB h)
  · exact Or.inr (eq_line_of_mem_segment_ptB_ptC h)

private lemma dist_mkPt2_shift_y (p : EuclideanSpace ℝ (Fin 2)) (δ : ℝ) :
    dist (mkPt2 (p 0) (p 1 + δ)) p = |δ| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [mkPt2_apply_zero, mkPt2_apply_one, Real.dist_eq, sub_self, abs_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, add_sub_cancel_left,
    sq_abs, Real.sqrt_sq_eq_abs]

/-- The geometric realization of `pathComplex2` has empty interior in $\mathbb{R}^2$. -/
theorem interior_pathComplex2_space : interior pathComplex2.space = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro p hp
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp) with ⟨ε, hε, hball⟩
  have hmem : ∀ t : ℝ, 0 < t → t < ε → mkPt2 (p 0) (p 1 + t) ∈ pathComplex2.space := by
    intro t ht0 htε
    apply hball
    rw [Metric.mem_ball, dist_mkPt2_shift_y, abs_of_pos ht0]
    exact htε
  have h1 := eq_lines_of_mem_pathComplex2_space (hmem (ε / 4) (by linarith) (by linarith))
  have h2 := eq_lines_of_mem_pathComplex2_space (hmem (ε / 2) (by linarith) (by linarith))
  have h3 := eq_lines_of_mem_pathComplex2_space (hmem (3 * ε / 4) (by linarith) (by linarith))
  simp only [mkPt2_apply_zero, mkPt2_apply_one] at h1 h2 h3
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> linarith

/-- The geometric realization of `singleVertexComplex2` has empty interior in $\mathbb{R}^2$. -/
theorem interior_singleVertexComplex2_space : interior singleVertexComplex2.space = ∅ :=
  Set.eq_empty_of_subset
    (interior_mono (space_mono singleVertexComplex2_le_pathComplex2))
    interior_pathComplex2_space

private lemma infDist_compl_eq_zero_of_interior_eq_empty
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : interior S = ∅)
    (x : EuclideanSpace ℝ (Fin 2)) : Metric.infDist x Sᶜ = 0 := by
  apply Metric.infDist_zero_of_mem_closure
  rw [closure_compl, hS, Set.compl_empty]
  trivial

/-- Every point of $\mathbb{R}^2$ has distance $0$ to the complement of
`singleVertexComplex2.space`. -/
theorem infDist_singleVertexComplex2_space_compl (x : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist x singleVertexComplex2.spaceᶜ = 0 :=
  infDist_compl_eq_zero_of_interior_eq_empty interior_singleVertexComplex2_space x

/-- Every point of $\mathbb{R}^2$ has distance $0$ to the complement of `pathComplex2.space`. -/
theorem infDist_pathComplex2_space_compl (x : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist x pathComplex2.spaceᶜ = 0 :=
  infDist_compl_eq_zero_of_interior_eq_empty interior_pathComplex2_space x

/-- The geometric realization of `filledTriangleComplex2` is the convex hull of $\{A, B, C\}$. -/
theorem filledTriangleComplex2_space_eq :
    filledTriangleComplex2.space =
      convexHull ℝ ({ptA, ptB, ptC} : Set (EuclideanSpace ℝ (Fin 2))) := by
  apply Set.Subset.antisymm
  · intro p hp
    simp only [Geometry.SimplicialComplex.space, Set.mem_iUnion, exists_prop,
      mem_filledTriangleComplex2_faces_iff] at hp
    rcases hp with ⟨σ, ⟨_, hsub⟩, hpσ⟩
    refine convexHull_mono ?_ hpσ
    intro x hx
    have hmem := hsub (Finset.mem_coe.mp hx)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact hmem
  · intro p hp
    simp only [Geometry.SimplicialComplex.space, Set.mem_iUnion, exists_prop,
      mem_filledTriangleComplex2_faces_iff]
    refine ⟨{ptA, ptB, ptC}, ⟨by simp, Finset.Subset.refl _⟩, ?_⟩
    simpa only [Finset.coe_insert, Finset.coe_singleton] using hp

/-- Any point $p = (x, y) \in \mathbb{R}^2$ satisfying $0 \le y$, $y \le 1 + x$, and
$y \le 1 - x$ lies in `filledTriangleComplex2.space`. -/
theorem mem_filledTriangleComplex2_space_of_ineq {p : EuclideanSpace ℝ (Fin 2)}
    (h0 : 0 ≤ p 1) (h1 : p 1 ≤ 1 + p 0) (h2 : p 1 ≤ 1 - p 0) :
    p ∈ filledTriangleComplex2.space := by
  rw [filledTriangleComplex2_space_eq]
  set wA : ℝ := (1 - p 0 - p 1) / 2
  set wB : ℝ := p 1
  set wC : ℝ := (1 + p 0 - p 1) / 2
  have hwA : 0 ≤ wA := by dsimp only [wA]; linarith
  have hwB : 0 ≤ wB := h0
  have hwC : 0 ≤ wC := by dsimp only [wC]; linarith
  have hsum : wA + wB + wC = 1 := by ring
  have hp_eq : wA • ptA + wB • ptB + wC • ptC = p := by
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        ptA_def, ptB_def, ptC_def, mkPt2_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        wA, wB, wC] <;>
      ring
  have hA : ptA ∈ convexHull ℝ ({ptA, ptB, ptC} : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (by simp)
  have hB : ptB ∈ convexHull ℝ ({ptA, ptB, ptC} : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (by simp)
  have hC : ptC ∈ convexHull ℝ ({ptA, ptB, ptC} : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (by simp)
  rw [← hp_eq]
  by_cases hAC : wA + wC = 0
  · have hwA0 : wA = 0 := by linarith
    have hwC0 : wC = 0 := by linarith
    have hwB1 : wB = 1 := by linarith
    simp [hwA0, hwB1, hwC0, hB]
  · have hAC_pos : 0 < wA + wC := lt_of_le_of_ne (add_nonneg hwA hwC) (Ne.symm hAC)
    have hq : (wA / (wA + wC)) • ptA + (wC / (wA + wC)) • ptC ∈
        convexHull ℝ ({ptA, ptB, ptC} : Set (EuclideanSpace ℝ (Fin 2))) := by
      refine (convex_convexHull ℝ _) hA hC (div_nonneg hwA hAC_pos.le)
        (div_nonneg hwC hAC_pos.le) ?_
      field_simp [hAC]
    have hcomb := (convex_convexHull ℝ _) hq hB hAC_pos.le hwB (by linarith)
    have heq : (wA + wC) • ((wA / (wA + wC)) • ptA + (wC / (wA + wC)) • ptC) + wB • ptB =
        wA • ptA + wB • ptB + wC • ptC := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hAC, mul_div_cancel₀ _ hAC]
      abel
    rwa [heq] at hcomb

private lemma ball_mkPt2_zero_third_subset_filledTriangleComplex2_space :
    Metric.ball (mkPt2 0 (1 / 3)) (1 / 6) ⊆ filledTriangleComplex2.space := by
  intro p hp
  rw [Metric.mem_ball, dist_eq_norm] at hp
  have h0 : |p 0 - 0| < 1 / 6 := by
    have hle := PiLp.norm_apply_le (p - mkPt2 0 (1 / 3)) (0 : Fin 2)
    simp only [PiLp.sub_apply, mkPt2_apply_zero, Real.norm_eq_abs] at hle
    exact lt_of_le_of_lt hle hp
  have h1 : |p 1 - 1 / 3| < 1 / 6 := by
    have hle := PiLp.norm_apply_le (p - mkPt2 0 (1 / 3)) (1 : Fin 2)
    simp only [PiLp.sub_apply, mkPt2_apply_one, Real.norm_eq_abs] at hle
    exact lt_of_le_of_lt hle hp
  rw [abs_lt] at h0 h1
  exact mem_filledTriangleComplex2_space_of_ineq (by linarith) (by linarith) (by linarith)

/-- The point $(0, 1/3)$ lies in the interior of `filledTriangleComplex2.space`. -/
theorem mkPt2_zero_third_mem_interior_filledTriangleComplex2_space :
    mkPt2 0 (1 / 3) ∈ interior filledTriangleComplex2.space :=
  mem_interior_iff_mem_nhds.mpr
    (Metric.mem_nhds_iff.mpr ⟨1 / 6, by norm_num,
      ball_mkPt2_zero_third_subset_filledTriangleComplex2_space⟩)

private lemma filledTriangleComplex2_space_subset_closedBall :
    filledTriangleComplex2.space ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [filledTriangleComplex2_space_eq]
  refine convexHull_min ?_ (convex_closedBall 0 1)
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rcases hp with rfl | rfl | rfl <;> simp [ptA_def, ptB_def, ptC_def]

private lemma filledTriangleComplex2_space_compl_nonempty :
    filledTriangleComplex2.spaceᶜ.Nonempty := by
  refine ⟨mkPt2 0 2, fun h ↦ ?_⟩
  have hmem := filledTriangleComplex2_space_subset_closedBall h
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two] at hmem
  simp only [mkPt2_apply_zero, mkPt2_apply_one, Real.norm_eq_abs] at hmem
  norm_num at hmem

/-- The distance from $(0, 1/3)$ to the complement of `filledTriangleComplex2.space` is strictly
positive. -/
theorem infDist_mkPt2_zero_third_filledTriangleComplex2_space_compl_pos :
    0 < Metric.infDist (mkPt2 0 (1 / 3)) filledTriangleComplex2.spaceᶜ := by
  have hle : (1 / 6 : ℝ) ≤ Metric.infDist (mkPt2 0 (1 / 3)) filledTriangleComplex2.spaceᶜ := by
    refine (Metric.le_infDist filledTriangleComplex2_space_compl_nonempty).mpr fun y hy ↦ ?_
    by_contra hlt
    push Not at hlt
    rw [dist_comm] at hlt
    exact hy (ball_mkPt2_zero_third_subset_filledTriangleComplex2_space hlt)
  linarith

/-- The Lebesgue integral of $x \mapsto \mathrm{dist}(x, |\Delta(A, B, C)|^c)$ over $\mathbb{R}^2$
is strictly positive. -/
theorem integral_infDist_filledTriangleComplex2_space_compl_pos :
    0 < ∫ x : EuclideanSpace ℝ (Fin 2), Metric.infDist x filledTriangleComplex2.spaceᶜ := by
  have hsupp : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Metric.infDist x filledTriangleComplex2.spaceᶜ) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : _) 1) ?_
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    have hxc : x ∈ filledTriangleComplex2.spaceᶜ := fun h ↦
      hnot (filledTriangleComplex2_space_subset_closedBall h)
    exact hx (Metric.infDist_zero_of_mem hxc)
  exact (Metric.continuous_infDist_pt _).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hsupp (fun _ ↦ Metric.infDist_nonneg)
    infDist_mkPt2_zero_third_filledTriangleComplex2_space_compl_pos.ne'

end GeometricComplexes

end Papers.arxiv_2503_17331

end
