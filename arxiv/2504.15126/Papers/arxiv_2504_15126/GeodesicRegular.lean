module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, "Topological persistence of
   configuration spaces and independence complexes for digraphs", arXiv:2504.15126,
   https://arxiv.org/abs/2504.15126. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Maps.Basic
public import Papers.arxiv_2504_15126.ConfigurationPersistence
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton

/-!
# Affinely Regular Embeddings, Geometric Realizations, and Geodesic Pullbacks

Formalization of Section 3.4 (`\label{s-7}`, Proposition 3.23 `\label{pr-geo-1}`, Corollary 3.24
`\label{co-bofij-1}`, and geodesic immersion/embedding pullback Corollaries 3.25–3.26) of Shiquan
Ren, *Topological persistence of configuration spaces and independence complexes for digraphs*
(`arXiv:2504.15126`), under standard Lean axioms on canonical `EuclideanSpace`,
`Geometry.SimplicialComplex`, `AbstractSimplicialComplex`, `Digraph`, and `SimpleGraph` carriers.

## Main declarations

- `Papers.«arxiv-2504.15126».IsAffinelyKRegular`,
  `Papers.«arxiv-2504.15126».IsMetricAffinelyKRegular`,
  `Papers.«arxiv-2504.15126».IsConstraintAffinelyKRegular`,
  `Papers.«arxiv-2504.15126».isConstraintAffinelyKRegular_iff_lt`,
  `Papers.«arxiv-2504.15126».isConstraintAffinelyKRegular_iff_metric`,
  `Papers.«arxiv-2504.15126».isEmbedding_iff_injective_of_discrete_finite`
- `Papers.«arxiv-2504.15126».IsGeometricRealization`,
  `Papers.«arxiv-2504.15126».HasGeometricRealization`,
  `Papers.«arxiv-2504.15126».forall_isConstraintAffinelyKRegular_digraph_iff`,
  `Papers.«arxiv-2504.15126».forall_isConstraintAffinelyKRegular_graph_iff`,
  `Papers.«arxiv-2504.15126».exists_constraintRegular_of_hasGeometricRealization_digraph`,
  `Papers.«arxiv-2504.15126».exists_constraintRegular_of_hasGeometricRealization_graph`,
  `Papers.«arxiv-2504.15126».exists_isGeometricRealization_of_union_affineIndependent`,
  `Papers.«arxiv-2504.15126».hasGeometricRealization_skeleton_of_isAffinelyKRegular`,
  `Papers.«arxiv-2504.15126».not_hasGeometricRealization_skeleton_bot_finThree_graph`,
  `Papers.«arxiv-2504.15126».not_hasGeometricRealization_skeleton_bot_finThree_digraph`,
  `Papers.«arxiv-2504.15126».vacuous_constraintRegular_not_simplexwise_finThree_graph`,
  `Papers.«arxiv-2504.15126».vacuous_constraintRegular_not_simplexwise_finThree_digraph`
- `Papers.«arxiv-2504.15126».isConstraintAffinelyKRegular_symmEdist_of_underlying`,
  `Papers.«arxiv-2504.15126».isConstraintAffinelyKRegular_underlying_of_symmEdist_top`,
  `Papers.«arxiv-2504.15126».isConstraintAffinelyKRegular_symmEdist_iff_of_eq`,
  `Papers.«arxiv-2504.15126».directedThreeStarFinFour`,
  `Papers.«arxiv-2504.15126».directedThreeStarFinFour_underlyingGraph_counterexamples`
- `Papers.«arxiv-2504.15126».DigraphMorphism.isConstraintAffinelyKRegular_comp_of_embedding`,
  `Papers.«arxiv-2504.15126».DigraphMorphism.affineIndependent_comp_of_immersion`,
  `Papers.«arxiv-2504.15126».DigraphMorphism.simplexwise_affineIndependent_comp_of_immersion`,
  `Papers.«arxiv-2504.15126».DigraphMorphism.isConstraintAffinelyKRegular_comp_of_immersion`,
  `Papers.«arxiv-2504.15126».GraphMorphism.isConstraintAffinelyKRegular_comp_of_embedding`,
  `Papers.«arxiv-2504.15126».GraphMorphism.affineIndependent_comp_of_immersion`,
  `Papers.«arxiv-2504.15126».GraphMorphism.simplexwise_affineIndependent_comp_of_immersion`,
  `Papers.«arxiv-2504.15126».GraphMorphism.isConstraintAffinelyKRegular_comp_of_immersion`,
  `Papers.«arxiv-2504.15126».lineToCyclicMorphism_six_immersion_regular_counterexample`

## Source correspondence

- `independence_complex_for_digraphs_2025may.tex`
  (`arXiv:2504.15126`):
  - Section 3.4 (`\label{s-7}`, L1869–1883): affinely `k`-regular and constraint affinely
    `k`-regular embeddings.
  - Proposition 3.23 (`\label{pr-geo-1}`, L1885–1935): forward direction, low-dimensional and
    fixed-map lower-arity counterexamples to the literal converse, and sharp repairs.
  - Corollary 3.24 (`\label{co-bofij-1}`, L1937–1960): sharp valid cases (`n ≤ 1`, `m = ⊤`, and
    equal distances) and `directedThreeStarFinFour` counterexamples for general `(n, m)`.
  - Corollaries 3.25–3.26 (L1963–1996): pullbacks along strong totally geodesic embeddings
    and immersions, plus the `lineToCyclicMorphism 6` non-injective immersion counterexample.
-/

public section

namespace Papers.arxiv_2504_15126

open Function

/-! ### 1. Affinely `k`-Regular Embeddings -/

section AffinelyRegular
variable {X : Type*}

/-- A map `f : X → EuclideanSpace ℝ (Fin N)` is affinely `k`-regular if it is injective and sends
every injective `k`-tuple of points to an affinely independent family. -/
def IsAffinelyKRegular (k N : ℕ) (f : X → EuclideanSpace ℝ (Fin N)) : Prop :=
  Injective f ∧ ∀ x : Fin k → X, Injective x → AffineIndependent ℝ (f ∘ x)
lemma isAffinelyKRegular_def (k N : ℕ) (f : X → EuclideanSpace ℝ (Fin N)) :
    IsAffinelyKRegular k N f =
      (Injective f ∧ ∀ x : Fin k → X, Injective x → AffineIndependent ℝ (f ∘ x)) := by
  rw [IsAffinelyKRegular]
@[simp, grind =] theorem isAffinelyKRegular_iff {k N : ℕ} {f : X → EuclideanSpace ℝ (Fin N)} :
    IsAffinelyKRegular k N f ↔
      Injective f ∧ ∀ x : Fin k → X, Injective x → AffineIndependent ℝ (f ∘ x) := by
  rw [isAffinelyKRegular_def]

/-- A map `f : X → EuclideanSpace ℝ (Fin N)` is affinely `k`-regular with respect to a metric
window `(r, s]` if it is injective and sends every injective `k`-tuple with all pairwise distances
in `(2r, 2s]` to an affinely independent family. -/
def IsMetricAffinelyKRegular (d : X → X → ENNReal) (k N : ℕ) (r s : ENNReal)
    (f : X → EuclideanSpace ℝ (Fin N)) : Prop :=
  Injective f ∧ ∀ x : Fin k → X, Injective x →
    (∀ i j : Fin k, i ≠ j → 2 * r < d (x i) (x j) ∧ d (x i) (x j) ≤ 2 * s) →
    AffineIndependent ℝ (f ∘ x)
lemma isMetricAffinelyKRegular_def (d : X → X → ENNReal) (k N : ℕ) (r s : ENNReal)
    (f : X → EuclideanSpace ℝ (Fin N)) :
    IsMetricAffinelyKRegular d k N r s f =
      (Injective f ∧ ∀ x : Fin k → X, Injective x →
        (∀ i j : Fin k, i ≠ j → 2 * r < d (x i) (x j) ∧ d (x i) (x j) ≤ 2 * s) →
        AffineIndependent ℝ (f ∘ x)) := by
  rw [IsMetricAffinelyKRegular]
@[simp, grind =] theorem isMetricAffinelyKRegular_iff {d : X → X → ENNReal} {k N : ℕ}
    {r s : ENNReal} {f : X → EuclideanSpace ℝ (Fin N)} :
    IsMetricAffinelyKRegular d k N r s f ↔
      Injective f ∧ ∀ x : Fin k → X, Injective x →
        (∀ i j : Fin k, i ≠ j → 2 * r < d (x i) (x j) ∧ d (x i) (x j) ≤ 2 * s) →
        AffineIndependent ℝ (f ∘ x) := by
  rw [isMetricAffinelyKRegular_def]

/-- A map `f : X → EuclideanSpace ℝ (Fin N)` is affinely `k`-regular with respect to the integer
distance window `(n, m]` (corresponding to `(n / 2, m / 2]`) if it is injective and sends every
injective `k`-tuple with all pairwise `ℕ∞`-distances in `(n, m]` to an affinely independent family.
-/
def IsConstraintAffinelyKRegular (d : X → X → ℕ∞) (k N n : ℕ) (m : ℕ∞)
    (f : X → EuclideanSpace ℝ (Fin N)) : Prop :=
  Injective f ∧ ∀ x : Fin k → X, Injective x →
    (∀ i j : Fin k, i ≠ j → (n : ℕ∞) < d (x i) (x j) ∧ d (x i) (x j) ≤ m) →
    AffineIndependent ℝ (f ∘ x)
lemma isConstraintAffinelyKRegular_def (d : X → X → ℕ∞) (k N n : ℕ) (m : ℕ∞)
    (f : X → EuclideanSpace ℝ (Fin N)) :
    IsConstraintAffinelyKRegular d k N n m f =
      (Injective f ∧ ∀ x : Fin k → X, Injective x →
        (∀ i j : Fin k, i ≠ j → (n : ℕ∞) < d (x i) (x j) ∧ d (x i) (x j) ≤ m) →
        AffineIndependent ℝ (f ∘ x)) := by
  rw [IsConstraintAffinelyKRegular]
@[simp, grind =] theorem isConstraintAffinelyKRegular_iff {d : X → X → ℕ∞} {k N n : ℕ} {m : ℕ∞}
    {f : X → EuclideanSpace ℝ (Fin N)} :
    IsConstraintAffinelyKRegular d k N n m f ↔
      Injective f ∧ ∀ x : Fin k → X, Injective x →
        (∀ i j : Fin k, i ≠ j → (n : ℕ∞) < d (x i) (x j) ∧ d (x i) (x j) ≤ m) →
        AffineIndependent ℝ (f ∘ x) := by
  rw [isConstraintAffinelyKRegular_def]

/-- Every affinely `k`-regular map is constraint affinely `k`-regular for any distance function and
window `(n, m]`. -/
theorem IsAffinelyKRegular.isConstraintAffinelyKRegular {d : X → X → ℕ∞} {k N n : ℕ} {m : ℕ∞}
    {f : X → EuclideanSpace ℝ (Fin N)} (hf : IsAffinelyKRegular k N f) :
    IsConstraintAffinelyKRegular d k N n m f :=
  ⟨hf.1, fun x hx _ ↦ hf.2 x hx⟩

/-- For a symmetric `ℕ∞`-valued distance, quantifying over `i ≠ j` in
`IsConstraintAffinelyKRegular` is equivalent to quantifying over strictly ordered pairs `i < j`. -/
theorem isConstraintAffinelyKRegular_iff_lt {d : X → X → ℕ∞} (hd : ∀ u v : X, d u v = d v u)
    {k N n : ℕ} {m : ℕ∞} {f : X → EuclideanSpace ℝ (Fin N)} :
    IsConstraintAffinelyKRegular d k N n m f ↔
      Injective f ∧ ∀ x : Fin k → X, Injective x →
        (∀ i j : Fin k, i < j → (n : ℕ∞) < d (x i) (x j) ∧ d (x i) (x j) ≤ m) →
        AffineIndependent ℝ (f ∘ x) := by
  rw [isConstraintAffinelyKRegular_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ imp_congr_left ?_
  refine ⟨fun h i j hij ↦ h i j hij.ne, fun h i j hij ↦ ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h i j hlt
  · rw [hd (x i) (x j)]; exact h j i hgt

/-- `IsConstraintAffinelyKRegular` with integer thresholds `(n, m]` coincides with
`IsMetricAffinelyKRegular` on `(n / 2, m / 2]` in `ENNReal`, including `m = ⊤`. -/
theorem isConstraintAffinelyKRegular_iff_metric {d : X → X → ℕ∞} {k N n : ℕ} {m : ℕ∞}
    {f : X → EuclideanSpace ℝ (Fin N)} :
    IsConstraintAffinelyKRegular d k N n m f ↔
      IsMetricAffinelyKRegular (fun u v ↦ (d u v : ENNReal)) k N
        ((n : ENNReal) / 2) ((m : ENNReal) / 2) f := by
  have h2n : (2 : ENNReal) * ((n : ENNReal) / 2) = (n : ENNReal) :=
    ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top
  have h2m : (2 : ENNReal) * ((m : ENNReal) / 2) = (m : ENNReal) :=
    ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top
  rw [isConstraintAffinelyKRegular_iff, isMetricAffinelyKRegular_iff]
  simp only [h2n, h2m, ENat.natCast_lt_toENNReal, ENat.toENNReal_le]

/-- Every topological embedding into Euclidean space is injective. -/
theorem injective_of_isEmbedding [TopologicalSpace X] {N : ℕ}
    {f : X → EuclideanSpace ℝ (Fin N)} (hf : Topology.IsEmbedding f) : Injective f :=
  hf.injective

/-- On a finite discrete space, topological embeddings into Euclidean space coincide with
injective maps. -/
theorem isEmbedding_iff_injective_of_discrete_finite [TopologicalSpace X] [DiscreteTopology X]
    [Finite X] {N : ℕ} {f : X → EuclideanSpace ℝ (Fin N)} :
    Topology.IsEmbedding f ↔ Injective f := by
  refine ⟨Topology.IsEmbedding.injective, fun hinj ↦
    ⟨⟨TopologicalSpace.ext_iff.mpr fun s ↦ ?_⟩, hinj⟩⟩
  simp only [isOpen_discrete, true_iff, isOpen_induced_iff]
  refine ⟨(f '' sᶜ)ᶜ, ((Set.toFinite sᶜ).image f).isClosed.isOpen_compl, ?_⟩
  ext x; simp [hinj.eq_iff]

end AffinelyRegular

/-! ### 2. Geometric Realizations, Obstructions, and Sharp Repairs -/

section GeometricRealization
variable {V : Type*}

/-- A map `f : V → EuclideanSpace ℝ (Fin N)` and a Euclidean simplicial complex `K_geom` form a
geometric realization of an abstract simplicial complex `K` if `f` is injective and the faces of
`K_geom` are precisely the `f`-images of the faces of `K`. -/
def IsGeometricRealization (K : AbstractSimplicialComplex V) (N : ℕ)
    (f : V → EuclideanSpace ℝ (Fin N))
    (K_geom : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))) : Prop :=
  Injective f ∧ K_geom.faces = Finset.image f '' K.faces
lemma isGeometricRealization_def (K : AbstractSimplicialComplex V) (N : ℕ)
    (f : V → EuclideanSpace ℝ (Fin N))
    (K_geom : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))) :
    IsGeometricRealization K N f K_geom =
      (Injective f ∧ K_geom.faces = Finset.image f '' K.faces) := by rw [IsGeometricRealization]
@[simp, grind =] theorem isGeometricRealization_iff {K : AbstractSimplicialComplex V} {N : ℕ}
    {f : V → EuclideanSpace ℝ (Fin N)}
    {K_geom : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))} :
    IsGeometricRealization K N f K_geom ↔
      Injective f ∧ K_geom.faces = Finset.image f '' K.faces := by rw [isGeometricRealization_def]

/-- An abstract simplicial complex `K` has a geometric realization in `EuclideanSpace ℝ (Fin N)` if
there exist a vertex map `f` and a Euclidean simplicial complex `K_geom` realizing `K`. -/
def HasGeometricRealization (K : AbstractSimplicialComplex V) (N : ℕ) : Prop :=
  ∃ (f : V → EuclideanSpace ℝ (Fin N))
    (K_geom : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))),
    IsGeometricRealization K N f K_geom
lemma hasGeometricRealization_def (K : AbstractSimplicialComplex V) (N : ℕ) :
    HasGeometricRealization K N =
      ∃ (f : V → EuclideanSpace ℝ (Fin N))
        (K_geom : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))),
        IsGeometricRealization K N f K_geom := by rw [HasGeometricRealization]
@[simp, grind =] theorem hasGeometricRealization_iff {K : AbstractSimplicialComplex V} {N : ℕ} :
    HasGeometricRealization K N ↔
      ∃ (f : V → EuclideanSpace ℝ (Fin N))
        (K_geom : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))),
        IsGeometricRealization K N f K_geom := by rw [hasGeometricRealization_def]

/-- Every geometric realization of an abstract simplicial complex sends each face to an affinely
independent vertex family. -/
theorem IsGeometricRealization.affineIndependent_face {K : AbstractSimplicialComplex V} {N : ℕ}
    {f : V → EuclideanSpace ℝ (Fin N)}
    {K_geom : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    (hreal : IsGeometricRealization K N f K_geom) {σ : Finset V} (hσ : σ ∈ K) :
    AffineIndependent ℝ (fun v : σ ↦ f v.1) := by
  classical
  have hmem : σ.image f ∈ K_geom.faces := by rw [hreal.2]; exact ⟨σ, hσ, rfl⟩
  let e : σ ↪ (σ.image f : Set (EuclideanSpace ℝ (Fin N))) :=
    ⟨fun v ↦ ⟨f v.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem f v.2)⟩,
      fun _ _ h ↦ Subtype.ext (hreal.1 (congrArg Subtype.val h))⟩
  exact (K_geom.indep hmem).comp_embedding e

private lemma forall_isConstraintAffinelyKRegular_iff_simplexwise {d : V → V → ℕ∞} {k N n : ℕ}
    {m : ℕ∞} {K : AbstractSimplicialComplex V}
    (hK : ∀ σ : Finset V, σ ∈ K ↔ σ.Nonempty ∧
      ∀ u ∈ σ, ∀ v ∈ σ, u ≠ v → (n : ℕ∞) < d u v ∧ d u v ≤ m)
    (hk : 1 ≤ k) {f : V → EuclideanSpace ℝ (Fin N)} :
    (∀ ℓ, 1 ≤ ℓ → ℓ ≤ k → IsConstraintAffinelyKRegular d ℓ N n m f) ↔
      Injective f ∧ ∀ σ ∈ K.skeleton (k - 1), AffineIndependent ℝ (fun v : σ ↦ f v.1) := by
  classical
  refine ⟨fun h ↦ ⟨(h 1 le_rfl hk).1, fun σ hσ ↦ ?_⟩,
    fun ⟨hf, hσ⟩ ℓ hℓ1 hℓk ↦ ⟨hf, fun x hx hd ↦ ?_⟩⟩
  · obtain ⟨hσK, hcard⟩ := AbstractSimplicialComplex.mem_skeleton.mp hσ
    obtain ⟨hne, hdist⟩ := (hK σ).mp hσK
    let e : σ ≃ Fin σ.card := Finset.equivFin σ
    let x : Fin σ.card → V := fun i ↦ (e.symm i).1
    have hx : Injective x := fun _ _ hij ↦ e.symm.injective (Subtype.ext hij)
    have hind : AffineIndependent ℝ (f ∘ x) :=
      (h σ.card (Finset.card_pos.mpr hne) (by omega)).2 x hx fun i j hij ↦
        hdist _ (e.symm i).2 _ (e.symm j).2 (hx.ne hij)
    have hcomp : (f ∘ x) ∘ e = fun v : σ ↦ f v.1 := funext fun v ↦ by simp [x]
    exact hcomp ▸ (affineIndependent_equiv e).mpr hind
  · let σ : Finset V := Finset.univ.image x
    have hcard : σ.card = ℓ := by rw [Finset.card_image_of_injective _ hx, Finset.card_fin]
    have hmem : σ ∈ K.skeleton (k - 1) := by
      rw [AbstractSimplicialComplex.mem_skeleton, hK]
      refine ⟨⟨⟨x ⟨0, by omega⟩, Finset.mem_image_of_mem x (Finset.mem_univ _)⟩,
        fun u hu v hv huv ↦ ?_⟩, by omega⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      exact hd i j fun e ↦ huv (congrArg x e)
    let e : Fin ℓ ↪ σ :=
      ⟨fun i ↦ ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩,
        fun _ _ h ↦ hx (congrArg Subtype.val h)⟩
    exact (hσ σ hmem).comp_embedding e

/-- Simplexwise affine independence on the `(k - 1)`-skeleton of a digraph constraint independence
complex is equivalent to `IsConstraintAffinelyKRegular` for all arities `1 ≤ ℓ ≤ k`. -/
theorem forall_isConstraintAffinelyKRegular_digraph_iff {D : Digraph V} {k N n : ℕ} {m : ℕ∞}
    (hk : 1 ≤ k) {f : V → EuclideanSpace ℝ (Fin N)} :
    (∀ ℓ, 1 ≤ ℓ → ℓ ≤ k → IsConstraintAffinelyKRegular (symmEdist D) ℓ N n m f) ↔
      Injective f ∧ ∀ σ ∈ (digraphConstraintIndepComplex D n m).skeleton (k - 1),
        AffineIndependent ℝ (fun v : σ ↦ f v.1) :=
  forall_isConstraintAffinelyKRegular_iff_simplexwise
    (fun _ ↦ mem_digraphConstraintIndepComplex_iff) hk

/-- Simplexwise affine independence on the `(k - 1)`-skeleton of a graph constraint independence
complex is equivalent to `IsConstraintAffinelyKRegular` for all arities `1 ≤ ℓ ≤ k`. -/
theorem forall_isConstraintAffinelyKRegular_graph_iff {G : SimpleGraph V} {k N n : ℕ} {m : ℕ∞}
    (hk : 1 ≤ k) {f : V → EuclideanSpace ℝ (Fin N)} :
    (∀ ℓ, 1 ≤ ℓ → ℓ ≤ k → IsConstraintAffinelyKRegular G.edist ℓ N n m f) ↔
      Injective f ∧ ∀ σ ∈ (graphConstraintIndepComplex G n m).skeleton (k - 1),
        AffineIndependent ℝ (fun v : σ ↦ f v.1) :=
  forall_isConstraintAffinelyKRegular_iff_simplexwise
    (fun _ ↦ mem_graphConstraintIndepComplex_iff) hk

/-- A geometric realization of the `(k - 1)`-skeleton of `digraphConstraintIndepComplex D n m`
induces a constraint affinely `ℓ`-regular map for all `1 ≤ ℓ ≤ k`. -/
theorem exists_forall_constraintRegular_of_hasGeometricRealization_digraph
    {D : Digraph V} {k N n : ℕ} {m : ℕ∞} (hk : 1 ≤ k)
    (hreal : HasGeometricRealization ((digraphConstraintIndepComplex D n m).skeleton (k - 1)) N) :
    ∃ f : V → EuclideanSpace ℝ (Fin N),
      ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k → IsConstraintAffinelyKRegular (symmEdist D) ℓ N n m f := by
  obtain ⟨f, _, hf⟩ := hreal
  exact ⟨f, (forall_isConstraintAffinelyKRegular_digraph_iff hk).mpr
    ⟨hf.1, fun _ hσ ↦ hf.affineIndependent_face hσ⟩⟩

/-- A geometric realization of the `(k - 1)`-skeleton of `digraphConstraintIndepComplex D n m`
induces a constraint affinely `k`-regular map. -/
theorem exists_constraintRegular_of_hasGeometricRealization_digraph
    {D : Digraph V} {k N n : ℕ} {m : ℕ∞} (hk : 1 ≤ k)
    (hreal : HasGeometricRealization ((digraphConstraintIndepComplex D n m).skeleton (k - 1)) N) :
    ∃ f : V → EuclideanSpace ℝ (Fin N), IsConstraintAffinelyKRegular (symmEdist D) k N n m f :=
  let ⟨f, hf⟩ := exists_forall_constraintRegular_of_hasGeometricRealization_digraph hk hreal
  ⟨f, hf k hk le_rfl⟩

/-- A geometric realization of the `(k - 1)`-skeleton of `graphConstraintIndepComplex G n m`
induces a constraint affinely `ℓ`-regular map for all `1 ≤ ℓ ≤ k`. -/
theorem exists_forall_constraintRegular_of_hasGeometricRealization_graph
    {G : SimpleGraph V} {k N n : ℕ} {m : ℕ∞} (hk : 1 ≤ k)
    (hreal : HasGeometricRealization ((graphConstraintIndepComplex G n m).skeleton (k - 1)) N) :
    ∃ f : V → EuclideanSpace ℝ (Fin N),
      ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k → IsConstraintAffinelyKRegular G.edist ℓ N n m f := by
  obtain ⟨f, _, hf⟩ := hreal
  exact ⟨f, (forall_isConstraintAffinelyKRegular_graph_iff hk).mpr
    ⟨hf.1, fun _ hσ ↦ hf.affineIndependent_face hσ⟩⟩

/-- A geometric realization of the `(k - 1)`-skeleton of `graphConstraintIndepComplex G n m`
induces a constraint affinely `k`-regular map. -/
theorem exists_constraintRegular_of_hasGeometricRealization_graph
    {G : SimpleGraph V} {k N n : ℕ} {m : ℕ∞} (hk : 1 ≤ k)
    (hreal : HasGeometricRealization ((graphConstraintIndepComplex G n m).skeleton (k - 1)) N) :
    ∃ f : V → EuclideanSpace ℝ (Fin N), IsConstraintAffinelyKRegular G.edist k N n m f :=
  let ⟨f, hf⟩ := exists_forall_constraintRegular_of_hasGeometricRealization_graph hk hreal
  ⟨f, hf k hk le_rfl⟩

/-- Sufficient condition for a genuine Euclidean geometric realization: if `f` is injective and the
image of every pairwise union `σ ∪ τ` of faces is affinely independent, then `f` induces a
`Geometry.SimplicialComplex` realizing `K`. -/
theorem exists_isGeometricRealization_of_union_affineIndependent
    {K : AbstractSimplicialComplex V} {N : ℕ} {f : V → EuclideanSpace ℝ (Fin N)}
    (hf : Injective f)
    (hunion : ∀ σ ∈ K, ∀ τ ∈ K,
      AffineIndependent ℝ ((↑) : (f '' ((σ : Set V) ∪ (τ : Set V))) → EuclideanSpace ℝ (Fin N))) :
    ∃ K_geom : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)),
      IsGeometricRealization K N f K_geom := by
  classical
  refine ⟨{
    faces := Finset.image f '' K.faces
    isRelLowerSet_faces := by
      rintro _ ⟨σ, hσ, rfl⟩
      refine ⟨(K.isRelLowerSet_faces hσ).1.image f, fun t ht hne ↦ ?_⟩
      let τ : Finset V := σ.filter fun v ↦ f v ∈ t
      have hτne : τ.Nonempty := by
        obtain ⟨y, hy⟩ := hne
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (ht hy)
        exact ⟨v, Finset.mem_filter.mpr ⟨hv, hy⟩⟩
      refine ⟨τ, (K.isRelLowerSet_faces hσ).2 (Finset.filter_subset _ σ) hτne, ?_⟩
      ext y; simp only [Finset.mem_image, Finset.mem_filter, τ]
      refine ⟨fun ⟨v, ⟨_, hfv⟩, heq⟩ ↦ heq ▸ hfv, fun hy ↦ ?_⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (ht hy); exact ⟨v, ⟨hv, hy⟩, rfl⟩
    indep := by
      rintro _ ⟨σ, hσ, rfl⟩
      let e : ↥(σ.image f) ≃ ↥(f '' ((σ : Set V) ∪ (σ : Set V))) :=
        Equiv.subtypeEquivRight fun _ ↦ by simp
      exact (affineIndependent_equiv e).mpr (hunion σ hσ σ hσ)
    inter_subset_convexHull := by
      rintro _ _ ⟨σ, hσ, rfl⟩ ⟨τ, hτ, rfl⟩
      have hcast : ((σ.image f ∪ τ.image f : Finset (EuclideanSpace ℝ (Fin N))) :
          Set (EuclideanSpace ℝ (Fin N))) = f '' ((σ : Set V) ∪ (τ : Set V)) := by
        ext y; simp only [Finset.coe_union, Finset.coe_image, Set.image_union]
      have hind : AffineIndependent ℝ
          ((↑) : ((σ.image f ∪ τ.image f : Finset (EuclideanSpace ℝ (Fin N))) :
            Set (EuclideanSpace ℝ (Fin N))) → EuclideanSpace ℝ (Fin N)) := by
        rw [hcast]; exact hunion σ hσ τ hτ
      exact (AffineIndependent.convexHull_inter' hind).ge
  }, hf, rfl⟩

/-- Any map that is affinely `ℓ`-regular for all `1 ≤ ℓ ≤ 2 * k` (`1 ≤ k`) induces a genuine
geometric realization of the `(k - 1)`-skeleton of every abstract simplicial complex. -/
theorem hasGeometricRealization_skeleton_of_isAffinelyKRegular {K : AbstractSimplicialComplex V}
    {k N : ℕ} (hk : 1 ≤ k) {f : V → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ 2 * k → IsAffinelyKRegular ℓ N f) :
    HasGeometricRealization (K.skeleton (k - 1)) N := by
  classical
  obtain ⟨K_geom, hreal⟩ := exists_isGeometricRealization_of_union_affineIndependent
    (K := K.skeleton (k - 1)) (hf 1 le_rfl (by omega)).1 fun σ hσ τ hτ ↦ by
    obtain ⟨hσK, hσc⟩ := AbstractSimplicialComplex.mem_skeleton.mp hσ
    obtain ⟨_, hτc⟩ := AbstractSimplicialComplex.mem_skeleton.mp hτ
    let u : Finset V := σ ∪ τ
    have hu1 : 1 ≤ u.card :=
      Finset.card_pos.mpr ((K.isRelLowerSet_faces hσK).1.mono Finset.subset_union_left)
    have hu2k : u.card ≤ 2 * k := (Finset.card_union_le σ τ).trans (by omega)
    let e : u ≃ Fin u.card := Finset.equivFin u
    let x : Fin u.card → V := fun i ↦ (e.symm i).1
    have hx : Injective x := fun _ _ h ↦ e.symm.injective (Subtype.ext h)
    have hrange : Set.range (f ∘ x) = f '' ((σ : Set V) ∪ (τ : Set V)) := by
      ext y; simp only [Set.mem_range, comp_apply, Set.mem_image, Set.mem_union, Finset.mem_coe, x]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨(e.symm i).1, Finset.mem_union.mp (e.symm i).2, hi⟩,
        fun ⟨v, hv, hy⟩ ↦ ⟨e ⟨v, Finset.mem_union.mpr hv⟩, by simpa using hy⟩⟩
    exact hrange ▸ ((hf u.card hu1 hu2k).2 x hx).range
  exact ⟨f, K_geom, hreal⟩

/-- Specialization of `hasGeometricRealization_skeleton_of_isAffinelyKRegular` to digraph
constraint independence complexes. -/
theorem hasGeometricRealization_digraphIndep_skeleton_of_isAffinelyKRegular
    {D : Digraph V} {k N n : ℕ} {m : ℕ∞} (hk : 1 ≤ k) {f : V → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ 2 * k → IsAffinelyKRegular ℓ N f) :
    HasGeometricRealization ((digraphConstraintIndepComplex D n m).skeleton (k - 1)) N :=
  hasGeometricRealization_skeleton_of_isAffinelyKRegular hk hf

/-- Specialization of `hasGeometricRealization_skeleton_of_isAffinelyKRegular` to simple-graph
constraint independence complexes. -/
theorem hasGeometricRealization_graphIndep_skeleton_of_isAffinelyKRegular
    {G : SimpleGraph V} {k N n : ℕ} {m : ℕ∞} (hk : 1 ≤ k) {f : V → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ 2 * k → IsAffinelyKRegular ℓ N f) :
    HasGeometricRealization ((graphConstraintIndepComplex G n m).skeleton (k - 1)) N :=
  hasGeometricRealization_skeleton_of_isAffinelyKRegular hk hf

private lemma edist_bot_eq_top_of_ne {W : Type*} {u v : W} (huv : u ≠ v) :
    (⊥ : SimpleGraph W).edist u v = ⊤ :=
  by_contra fun hne ↦ by
    obtain ⟨w⟩ := SimpleGraph.edist_ne_top_iff_reachable.mp hne
    cases w with
    | nil => exact huv rfl
    | cons hadj _ => exact hadj

private lemma toDigraph_bot (W : Type*) : (⊥ : SimpleGraph W).toDigraph = (⊥ : Digraph W) := by
  ext u v; rfl

private lemma exists_ordered_triple_finThree (r : Fin 3 → ℝ) (hr : Injective r) :
    ∃ a b c : Fin 3, r a < r b ∧ r b < r c := by
  rcases lt_or_gt_of_ne (hr.ne (by decide : (0 : Fin 3) ≠ 1)) with h01 | h10 <;>
    rcases lt_or_gt_of_ne (hr.ne (by decide : (0 : Fin 3) ≠ 2)) with h02 | h20 <;>
    rcases lt_or_gt_of_ne (hr.ne (by decide : (1 : Fin 3) ≠ 2)) with h12 | h21
  · exact ⟨0, 1, 2, h01, h12⟩
  · exact ⟨0, 2, 1, h02, h21⟩
  · exact absurd (h01.trans h12) (not_lt.mpr h20.le)
  · exact ⟨2, 0, 1, h20, h01⟩
  · exact ⟨1, 0, 2, h10, h02⟩
  · exact absurd (h10.trans h02) (not_lt.mpr h21.le)
  · exact ⟨1, 2, 0, h12, h20⟩
  · exact ⟨2, 1, 0, h21, h10⟩

private lemma bot_finThree_mem_indep (σ : Finset (Fin 3)) (hσ : σ.Nonempty) :
    σ ∈ graphConstraintIndepComplex (⊥ : SimpleGraph (Fin 3)) 1 ⊤ :=
  mem_graphConstraintIndepComplex_iff.mpr
    ⟨hσ, fun _ _ _ _ huv ↦ by
      rw [edist_bot_eq_top_of_ne huv]; exact ⟨ENat.natCast_lt_top 1, le_top⟩⟩

/-- Low-dimensional self-intersection counterexample on `⊥ : SimpleGraph (Fin 3)`: there is a map
into `ℝ¹` that is affinely `ℓ`-regular for all `1 ≤ ℓ ≤ 2`, yet the `1`-skeleton of the constraint
independence complex admits no geometric realization in `ℝ¹`. -/
theorem not_hasGeometricRealization_skeleton_bot_finThree_graph :
    (∃ f : Fin 3 → EuclideanSpace ℝ (Fin 1),
      ∀ ℓ, 1 ≤ ℓ → ℓ ≤ 2 →
        IsConstraintAffinelyKRegular (⊥ : SimpleGraph (Fin 3)).edist ℓ 1 1 ⊤ f) ∧
    ¬ HasGeometricRealization
        ((graphConstraintIndepComplex (⊥ : SimpleGraph (Fin 3)) 1 ⊤).skeleton 1) 1 := by
  classical
  let f : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
    fun i ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ (i.val : ℝ))
  have hinj : Injective f := fun i j hij ↦ Fin.ext <|
    Nat.cast_injective (congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hij)
  refine ⟨⟨f, fun ℓ h1 h2 ↦ ⟨hinj, fun x hx _ ↦ ?_⟩⟩, ?_⟩
  · interval_cases ℓ
    · exact affineIndependent_of_subsingleton ℝ _
    · have heq : f ∘ x = ![f (x 0), f (x 1)] := funext fun i ↦ by fin_cases i <;> rfl
      exact heq ▸ affineIndependent_of_ne ℝ (hinj.ne (hx.ne (by decide)))
  · rintro ⟨g, K_geom, hginj, hfaces⟩
    have hr : Injective (fun i : Fin 3 ↦ g i 0) := fun i j hij ↦ hginj <| by
      ext k; fin_cases k; exact hij
    obtain ⟨a, b, c, hab, hbc⟩ := exists_ordered_triple_finThree (fun i ↦ g i 0) hr
    have hmem_ac : ({g a, g c} : Finset (EuclideanSpace ℝ (Fin 1))) ∈ K_geom.faces := by
      rw [hfaces]
      exact ⟨{a, c}, AbstractSimplicialComplex.mem_skeleton.mpr
        ⟨bot_finThree_mem_indep {a, c} ⟨a, by simp⟩, Finset.card_le_two⟩, by simp⟩
    have hmem_b : g b ∈ K_geom.vertices := by
      rw [Geometry.SimplicialComplex.mem_vertices, hfaces]
      exact ⟨{b}, AbstractSimplicialComplex.mem_skeleton.mpr
        ⟨bot_finThree_mem_indep {b} (Finset.singleton_nonempty b), by simp⟩, by simp⟩
    let t : ℝ := (g b 0 - g a 0) / (g c 0 - g a 0)
    have hden : 0 < g c 0 - g a 0 := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
    have ht1 : 0 ≤ 1 - t := by rw [sub_nonneg, div_le_one hden]; linarith
    have hcomb : (1 - t) • g a + t • g c = g b := by
      ext k; fin_cases k; change (1 - t) * g a 0 + t * g c 0 = g b 0
      dsimp only [t]; field_simp [hden.ne']; ring
    have hconv : g b ∈ convexHull ℝ (({g a, g c} : Finset (EuclideanSpace ℝ (Fin 1))) :
        Set (EuclideanSpace ℝ (Fin 1))) := by
      rw [← hcomb]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) ht1 ht0 (by ring)
    rcases Finset.mem_insert.mp ((K_geom.vertex_mem_convexHull_iff hmem_b hmem_ac).mp hconv) with
      hba | hbc'
    · exact hab.ne' (congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hba)
    · exact hbc.ne (congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
        (Finset.mem_singleton.mp hbc'))

/-- Low-dimensional self-intersection counterexample on `⊥ : Digraph (Fin 3)`. -/
theorem not_hasGeometricRealization_skeleton_bot_finThree_digraph :
    (∃ f : Fin 3 → EuclideanSpace ℝ (Fin 1),
      ∀ ℓ, 1 ≤ ℓ → ℓ ≤ 2 →
        IsConstraintAffinelyKRegular (symmEdist (⊥ : Digraph (Fin 3))) ℓ 1 1 ⊤ f) ∧
    ¬ HasGeometricRealization
        ((digraphConstraintIndepComplex (⊥ : Digraph (Fin 3)) 1 ⊤).skeleton 1) 1 := by
  rw [← toDigraph_bot (Fin 3), digraphConstraintIndepComplex_toDigraph,
    show symmEdist (⊥ : SimpleGraph (Fin 3)).toDigraph = (⊥ : SimpleGraph (Fin 3)).edist from
      funext fun u ↦ funext fun v ↦ symmEdist_toDigraph _ u v]
  exact not_hasGeometricRealization_skeleton_bot_finThree_graph

/-- Fixed-map lower-arity counterexample on `⊥ : SimpleGraph (Fin 3)`: a collinear injective map
into `ℝ²` satisfies `IsConstraintAffinelyKRegular` vacuously at `k = 4`, yet fails affine
independence on the 2-simplex `{0, 1, 2}` of the `3`-skeleton. -/
theorem vacuous_constraintRegular_not_simplexwise_finThree_graph :
    ∃ f : Fin 3 → EuclideanSpace ℝ (Fin 2),
      IsConstraintAffinelyKRegular (⊥ : SimpleGraph (Fin 3)).edist 4 2 1 ⊤ f ∧
      ({0, 1, 2} : Finset (Fin 3)) ∈
        (graphConstraintIndepComplex (⊥ : SimpleGraph (Fin 3)) 1 ⊤).skeleton 3 ∧
      ¬ AffineIndependent ℝ (fun v : ({0, 1, 2} : Finset (Fin 3)) ↦ f v.1) := by
  let f : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![((i.val : ℕ) : ℝ), 0]
  have hinj : Injective f := fun i j hij ↦ Fin.ext <|
    Nat.cast_injective (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij)
  refine ⟨f, ⟨hinj, fun x hx _ ↦ ?_⟩, AbstractSimplicialComplex.mem_skeleton.mpr
    ⟨bot_finThree_mem_indep {0, 1, 2} ⟨0, by simp⟩, by decide⟩, fun hind ↦ ?_⟩
  · exfalso; have hcard := Fintype.card_le_of_injective x hx; simp at hcard
  · let w : ({0, 1, 2} : Finset (Fin 3)) → ℝ := fun v ↦
      if v.1 = 0 then 1 else if v.1 = 1 then -2 else 1
    have hattach : ({0, 1, 2} : Finset (Fin 3)).attach =
        {⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩} := by decide
    have hsumw : ∑ v : ({0, 1, 2} : Finset (Fin 3)), w v = 0 := by
      rw [Finset.sum_coe_sort_eq_attach, hattach]; simp [w]; ring
    have hsumv : ∑ v : ({0, 1, 2} : Finset (Fin 3)), w v • f v.1 = 0 := by
      rw [Finset.sum_coe_sort_eq_attach, hattach]; ext j; fin_cases j <;> simp [w, f]
    have hzero := hind.eq_zero_of_sum_eq_zero hsumw hsumv ⟨0, by simp⟩ (Finset.mem_univ _)
    simp [w] at hzero

/-- Fixed-map lower-arity counterexample on `⊥ : Digraph (Fin 3)`. -/
theorem vacuous_constraintRegular_not_simplexwise_finThree_digraph :
    ∃ f : Fin 3 → EuclideanSpace ℝ (Fin 2),
      IsConstraintAffinelyKRegular (symmEdist (⊥ : Digraph (Fin 3))) 4 2 1 ⊤ f ∧
      ({0, 1, 2} : Finset (Fin 3)) ∈
        (digraphConstraintIndepComplex (⊥ : Digraph (Fin 3)) 1 ⊤).skeleton 3 ∧
      ¬ AffineIndependent ℝ (fun v : ({0, 1, 2} : Finset (Fin 3)) ↦ f v.1) := by
  rw [← toDigraph_bot (Fin 3), digraphConstraintIndepComplex_toDigraph,
    show symmEdist (⊥ : SimpleGraph (Fin 3)).toDigraph = (⊥ : SimpleGraph (Fin 3)).edist from
      funext fun u ↦ funext fun v ↦ symmEdist_toDigraph _ u v]
  exact vacuous_constraintRegular_not_simplexwise_finThree_graph

end GeometricRealization

/-! ### 3. Comparison Between a Digraph and Its Underlying Graph -/

section UnderlyingGraphComparison
variable {V : Type*}

private lemma lt_edist_toSimpleGraphInclusive_of_le_one {D : Digraph V} {n : ℕ} (hn : n ≤ 1)
    {u v : V} (h : (n : ℕ∞) < symmEdist D u v) :
    (n : ℕ∞) < D.toSimpleGraphInclusive.edist u v := by
  interval_cases n
  · exact SimpleGraph.edist_pos_of_ne fun heq ↦ by subst heq; simp at h
  · obtain ⟨hne, hnadj⟩ := one_lt_symmEdist_iff.mp (by simpa using h)
    exact lt_of_le_of_ne (Order.one_le_iff_pos.mpr (SimpleGraph.edist_pos_of_ne hne))
      fun heq ↦ hnadj (SimpleGraph.edist_eq_one_iff_adj.mp heq.symm)

/-- For `n ≤ 1` (in particular `n = 1`), constraint affine `k`-regularity with respect to the
underlying simple graph implies constraint affine `k`-regularity with respect to the digraph. -/
theorem isConstraintAffinelyKRegular_symmEdist_of_underlying {D : Digraph V}
    {k N n : ℕ} {m : ℕ∞} (hn : n ≤ 1) {f : V → EuclideanSpace ℝ (Fin N)}
    (hf : IsConstraintAffinelyKRegular D.toSimpleGraphInclusive.edist k N n m f) :
    IsConstraintAffinelyKRegular (symmEdist D) k N n m f :=
  ⟨hf.1, fun x hx hd ↦ hf.2 x hx fun i j hij ↦
    ⟨lt_edist_toSimpleGraphInclusive_of_le_one hn (hd i j hij).1,
      (edist_toSimpleGraphInclusive_le_symmEdist D (x i) (x j)).trans (hd i j hij).2⟩⟩

/-- At `m = ⊤`, constraint affine `k`-regularity with respect to the digraph implies constraint
affine `k`-regularity with respect to its underlying simple graph. -/
theorem isConstraintAffinelyKRegular_underlying_of_symmEdist_top {D : Digraph V}
    {k N n : ℕ} {f : V → EuclideanSpace ℝ (Fin N)}
    (hf : IsConstraintAffinelyKRegular (symmEdist D) k N n ⊤ f) :
    IsConstraintAffinelyKRegular D.toSimpleGraphInclusive.edist k N n ⊤ f :=
  ⟨hf.1, fun x hx hd ↦ hf.2 x hx fun i j hij ↦
    ⟨(hd i j hij).1.trans_le (edist_toSimpleGraphInclusive_le_symmEdist D (x i) (x j)), le_top⟩⟩

/-- When `symmEdist D` agrees with `D.toSimpleGraphInclusive.edist`, constraint affine
`k`-regularity for `D` and for its underlying simple graph are equivalent for all `(n, m)`. -/
theorem isConstraintAffinelyKRegular_symmEdist_iff_of_eq {D : Digraph V}
    (hd : ∀ u v : V, symmEdist D u v = D.toSimpleGraphInclusive.edist u v)
    {k N n : ℕ} {m : ℕ∞} {f : V → EuclideanSpace ℝ (Fin N)} :
    IsConstraintAffinelyKRegular (symmEdist D) k N n m f ↔
      IsConstraintAffinelyKRegular D.toSimpleGraphInclusive.edist k N n m f := by
  rw [show symmEdist D = D.toSimpleGraphInclusive.edist from funext fun u ↦ funext fun v ↦ hd u v]

/-- At `(n, m) = (1, ⊤)`, constraint affine `k`-regularity for any digraph and for its underlying
simple graph are always equivalent. -/
theorem isConstraintAffinelyKRegular_symmEdist_iff_one_top {D : Digraph V} {k N : ℕ}
    {f : V → EuclideanSpace ℝ (Fin N)} :
    IsConstraintAffinelyKRegular (symmEdist D) k N 1 ⊤ f ↔
      IsConstraintAffinelyKRegular D.toSimpleGraphInclusive.edist k N 1 ⊤ f :=
  ⟨isConstraintAffinelyKRegular_underlying_of_symmEdist_top,
    isConstraintAffinelyKRegular_symmEdist_of_underlying le_rfl⟩

/-- Directed 3-star on `Fin 4` with center `0` and outgoing arcs `0 → 1`, `0 → 2`, `0 → 3`. -/
def directedThreeStarFinFour : Digraph (Fin 4) where
  Adj u v := u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)
lemma directedThreeStarFinFour_def :
    directedThreeStarFinFour = ⟨fun u v : Fin 4 ↦ u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)⟩ := by
  rw [directedThreeStarFinFour]
@[simp] theorem directedThreeStarFinFour_adj (u v : Fin 4) :
    directedThreeStarFinFour.Adj u v ↔ u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3) := by
  rw [directedThreeStarFinFour_def]

/-- `directedThreeStarFinFour` is loopless. -/
theorem isLoopless_directedThreeStarFinFour : directedThreeStarFinFour.IsLoopless := by
  intro u; fin_cases u <;> simp

private lemma directedThreeStarFinFour_toSimpleGraph_edist_le_two (u v : Fin 4) :
    directedThreeStarFinFour.toSimpleGraphInclusive.edist u v ≤ 2 := by
  have h0 : ∀ w : Fin 4, directedThreeStarFinFour.toSimpleGraphInclusive.edist 0 w ≤ 1 := by
    intro w; fin_cases w
    · simp
    all_goals
      refine (SimpleGraph.edist_eq_one_iff_adj.mpr ?_).le
      exact ⟨by decide, .inl (by simp)⟩
  have htr : directedThreeStarFinFour.toSimpleGraphInclusive.edist u v ≤
      directedThreeStarFinFour.toSimpleGraphInclusive.edist u 0 +
        directedThreeStarFinFour.toSimpleGraphInclusive.edist 0 v := SimpleGraph.edist_triangle
  rw [SimpleGraph.edist_comm (u := u) (v := 0)] at htr
  exact htr.trans (by simpa [one_add_one_eq_two] using add_le_add (h0 u) (h0 v))

private lemma directedThreeStarFinFour_toSimpleGraph_edist_leaves {u v : Fin 4}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    directedThreeStarFinFour.toSimpleGraphInclusive.edist u v = 2 := by
  refine le_antisymm (directedThreeStarFinFour_toSimpleGraph_edist_le_two u v) ?_
  have hnadj : ¬ directedThreeStarFinFour.toSimpleGraphInclusive.Adj u v := fun h ↦
    h.2.elim (fun h1 ↦ hu ((directedThreeStarFinFour_adj u v).mp h1).1)
      fun h2 ↦ hv ((directedThreeStarFinFour_adj v u).mp h2).1
  have hgt1 : (1 : ℕ∞) < directedThreeStarFinFour.toSimpleGraphInclusive.edist u v :=
    lt_of_le_of_ne (Order.one_le_iff_pos.mpr (SimpleGraph.edist_pos_of_ne huv))
      fun heq ↦ hnadj (SimpleGraph.edist_eq_one_iff_adj.mp heq.symm)
  cases hd : directedThreeStarFinFour.toSimpleGraphInclusive.edist u v with
  | top => exact le_top
  | coe k =>
    rw [hd] at hgt1
    have hk : 1 < k := Nat.cast_lt.mp hgt1
    exact_mod_cast (by omega : 2 ≤ k)

private lemma directedThreeStarFinFour_symmEdist_leaves {u v : Fin 4}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    symmEdist directedThreeStarFinFour u v = ⊤ := by
  have hsink : ∀ {a b : Fin 4}, a ≠ 0 →
      Relation.ReflTransGen directedThreeStarFinFour.Adj a b → b = a := by
    intro a b ha hab; induction hab with
    | refl => rfl
    | @tail x y _ hxy ih => subst ih; exact (ha ((directedThreeStarFinFour_adj _ _).mp hxy).1).elim
  have h1 : directedThreeStarFinFour.edist u v = ⊤ :=
    Digraph.edist_eq_top_iff_not_reflTransGen.mpr fun h ↦ huv (hsink hu h).symm
  have h2 : directedThreeStarFinFour.edist v u = ⊤ :=
    Digraph.edist_eq_top_iff_not_reflTransGen.mpr fun h ↦ huv (hsink hv h)
  simp [symmEdist_def, h1, h2]

/-- Sharp counterexamples on `directedThreeStarFinFour` (`k = 3, N = 1`) refuting both implications
between digraph and underlying-graph constraint affine regularity for general `(n, m)`: at
`(n, m) = (2, ⊤)` the underlying-graph property holds vacuously while the digraph property fails,
and at `(n, m) = (1, 2)` the digraph property holds vacuously while the underlying-graph property
fails. -/
theorem directedThreeStarFinFour_underlyingGraph_counterexamples :
    directedThreeStarFinFour.IsLoopless ∧
    ∃ f : Fin 4 → EuclideanSpace ℝ (Fin 1),
      (IsConstraintAffinelyKRegular directedThreeStarFinFour.toSimpleGraphInclusive.edist
          3 1 2 ⊤ f ∧
        ¬ IsConstraintAffinelyKRegular (symmEdist directedThreeStarFinFour) 3 1 2 ⊤ f) ∧
      (IsConstraintAffinelyKRegular (symmEdist directedThreeStarFinFour) 3 1 1 2 f ∧
        ¬ IsConstraintAffinelyKRegular directedThreeStarFinFour.toSimpleGraphInclusive.edist
          3 1 1 2 f) := by
  let f : Fin 4 → EuclideanSpace ℝ (Fin 1) :=
    fun i ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ (i.val : ℝ))
  have hinj : Injective f := fun i j hij ↦ Fin.ext <|
    Nat.cast_injective (congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hij)
  let x : Fin 3 → Fin 4 := ![1, 2, 3]
  have hx : Injective x := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
  have hnotind : ¬ AffineIndependent ℝ (f ∘ x) := fun hind ↦ by
    let w : Fin 3 → ℝ := ![1, -2, 1]
    have hsw : ∑ i : Fin 3, w i = 0 := by simp [Fin.sum_univ_three, w]; ring
    have hsv : ∑ i : Fin 3, w i • (f ∘ x) i = 0 := by
      ext k; fin_cases k; simp [Fin.sum_univ_three, w, f, x]; ring
    have h0 := hind.eq_zero_of_sum_eq_zero hsw hsv 0 (Finset.mem_univ 0); simp [w] at h0
  refine ⟨isLoopless_directedThreeStarFinFour, f, ⟨⟨hinj, fun y _ hd ↦ ?_⟩, fun hf ↦ ?_⟩,
    ⟨⟨hinj, fun y hy hd ↦ ?_⟩, fun hf ↦ ?_⟩⟩
  · exact absurd (hd 0 1 (by decide)).1
      (not_lt_of_ge (directedThreeStarFinFour_toSimpleGraph_edist_le_two (y 0) (y 1)))
  · refine hnotind (hf.2 x hx fun i j hij ↦ ?_)
    rw [directedThreeStarFinFour_symmEdist_leaves (by fin_cases i <;> decide)
      (by fin_cases j <;> decide) (hx.ne hij)]
    exact ⟨ENat.natCast_lt_top 2, le_top⟩
  · exfalso
    have h01 := hd 0 1 (by decide)
    have hne : y 0 ≠ y 1 := hy.ne (by decide)
    by_cases h0 : y 0 = 0
    · have hadj : directedThreeStarFinFour.Adj (y 0) (y 1) := by
        rw [directedThreeStarFinFour_adj]; generalize hy1 : y 1 = z at *; fin_cases z <;> simp_all
      have hd1 := (symmEdist_eq_one_iff_adj_or_adj isLoopless_directedThreeStarFinFour).mpr
        (.inl hadj)
      exact (lt_irrefl (1 : ℕ∞)) (by simpa [hd1] using h01.1)
    · by_cases h1 : y 1 = 0
      · have hadj : directedThreeStarFinFour.Adj (y 1) (y 0) := by
          rw [directedThreeStarFinFour_adj]; generalize hy0 : y 0 = z at *; fin_cases z <;> simp_all
        have hd1 := (symmEdist_eq_one_iff_adj_or_adj isLoopless_directedThreeStarFinFour).mpr
          (.inr hadj)
        exact (lt_irrefl (1 : ℕ∞)) (by simpa [hd1] using h01.1)
      · rw [directedThreeStarFinFour_symmEdist_leaves h0 h1 hne] at h01
        exact not_le_of_gt (ENat.natCast_lt_top 2) h01.2
  · refine hnotind (hf.2 x hx fun i j hij ↦ ?_)
    rw [directedThreeStarFinFour_toSimpleGraph_edist_leaves (by fin_cases i <;> decide)
      (by fin_cases j <;> decide) (hx.ne hij)]
    exact ⟨by decide, le_rfl⟩

end UnderlyingGraphComparison

/-! ### 4. Geodesic Pullbacks and Non-Injective Immersion Obstruction -/

section GeodesicPullbacks
variable {V V' : Type*}

private lemma affineIndependent_comp_of_local_isom {d : V → V → ℕ∞} {d' : V' → V' → ℕ∞}
    {m₀ k N n : ℕ} {m : ℕ∞} {φ : V → V'} {f : V' → EuclideanSpace ℝ (Fin N)}
    (hd'0 : ∀ w : V', d' w w = 0)
    (hφ : ∀ u v : V, d u v ≤ m₀ → d u v = d' (φ u) (φ v)) (hm : m ≤ m₀)
    (hf : IsConstraintAffinelyKRegular d' k N n m f) {x : Fin k → V}
    (hd : ∀ i j : Fin k, i ≠ j → (n : ℕ∞) < d (x i) (x j) ∧ d (x i) (x j) ≤ m) :
    AffineIndependent ℝ ((f ∘ φ) ∘ x) := by
  have hφx : Injective (φ ∘ x) := fun i j heq ↦ by
    by_contra hij
    have hdist := hd i j hij
    have hpres := hφ (x i) (x j) (hdist.2.trans hm)
    rw [show φ (x i) = φ (x j) from heq, hd'0] at hpres
    exact not_lt_zero (hpres ▸ hdist.1)
  exact hf.2 (φ ∘ x) hφx fun i j hij ↦ by
    simp only [comp_apply]; rw [← hφ (x i) (x j) ((hd i j hij).2.trans hm)]; exact hd i j hij

private lemma simplexwise_affineIndependent_comp_of_local_isom {d : V → V → ℕ∞} {d' : V' → V' → ℕ∞}
    {m₀ k N n : ℕ} {m : ℕ∞} {φ : V → V'} {f : V' → EuclideanSpace ℝ (Fin N)}
    {K : AbstractSimplicialComplex V}
    (hK : ∀ σ : Finset V, σ ∈ K ↔ σ.Nonempty ∧
      ∀ u ∈ σ, ∀ v ∈ σ, u ≠ v → (n : ℕ∞) < d u v ∧ d u v ≤ m)
    (hd'0 : ∀ w : V', d' w w = 0) (hφ : ∀ u v : V, d u v ≤ m₀ → d u v = d' (φ u) (φ v))
    (hm : m ≤ m₀) (hf : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k → IsConstraintAffinelyKRegular d' ℓ N n m f)
    {σ : Finset V} (hσ : σ ∈ K.skeleton (k - 1)) (hk : 1 ≤ k) :
    AffineIndependent ℝ (fun v : σ ↦ f (φ v.1)) := by
  obtain ⟨hσK, hcard⟩ := AbstractSimplicialComplex.mem_skeleton.mp hσ
  obtain ⟨hne, hdist⟩ := (hK σ).mp hσK
  let e : σ ≃ Fin σ.card := Finset.equivFin σ
  let x : Fin σ.card → V := fun i ↦ (e.symm i).1
  have hx : Injective x := fun _ _ h ↦ e.symm.injective (Subtype.ext h)
  have hind := affineIndependent_comp_of_local_isom hd'0 hφ hm
    (hf σ.card (Finset.card_pos.mpr hne) (by omega))
    fun i j hij ↦ hdist _ (e.symm i).2 _ (e.symm j).2 (hx.ne hij)
  have hcomp : ((f ∘ φ) ∘ x) ∘ e = fun v : σ ↦ f (φ v.1) := funext fun v ↦ by simp [x]
  exact hcomp ▸ (affineIndependent_equiv e).mpr hind

namespace DigraphMorphism
variable {D : Digraph V} {D' : Digraph V'} {φ : DigraphMorphism D D'}
variable {m₀ k N n : ℕ} {m : ℕ∞} {f : V' → EuclideanSpace ℝ (Fin N)}

/-- A strong totally geodesic embedding of digraphs pulls back constraint affinely `k`-regular
embeddings. -/
theorem isConstraintAffinelyKRegular_comp_of_embedding (hφ : φ.IsStrongTotallyGeodesicEmbedding)
    (hf : IsConstraintAffinelyKRegular (symmEdist D') k N n m f) :
    IsConstraintAffinelyKRegular (symmEdist D) k N n m (f ∘ φ) :=
  ⟨hf.1.comp hφ.injective, fun x hx hd ↦ hf.2 (φ ∘ x) (hφ.injective.comp hx) fun i j hij ↦ by
    simp only [Function.comp_apply]; rw [← hφ (x i) (x j)]; exact hd i j hij⟩

/-- A strong totally geodesic immersion of digraphs of radius `m₀ / 2` pulls back `k`-tuple affine
independence for every upper threshold `m ≤ m₀`, without requiring global injectivity of `φ`. -/
theorem affineIndependent_comp_of_immersion (hφ : φ.IsStrongTotallyGeodesicImmersion m₀)
    (hm : m ≤ m₀) (hf : IsConstraintAffinelyKRegular (symmEdist D') k N n m f) {x : Fin k → V}
    (hd : ∀ i j : Fin k, i ≠ j →
      (n : ℕ∞) < symmEdist D (x i) (x j) ∧ symmEdist D (x i) (x j) ≤ m) :
    AffineIndependent ℝ ((f ∘ φ) ∘ x) :=
  affineIndependent_comp_of_local_isom (symmEdist_self D') hφ hm hf hd

/-- A strong totally geodesic immersion of digraphs of radius `m₀ / 2` pulls back simplexwise affine
independence on the `(k - 1)`-skeleton of `digraphConstraintIndepComplex D n m` for `m ≤ m₀`. -/
theorem simplexwise_affineIndependent_comp_of_immersion
    (hφ : φ.IsStrongTotallyGeodesicImmersion m₀) (hm : m ≤ m₀)
    (hf : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k → IsConstraintAffinelyKRegular (symmEdist D') ℓ N n m f)
    {σ : Finset V} (hσ : σ ∈ (digraphConstraintIndepComplex D n m).skeleton (k - 1))
    (hk : 1 ≤ k) :
    AffineIndependent ℝ (fun v : σ ↦ f (φ v.1)) :=
  simplexwise_affineIndependent_comp_of_local_isom
    (fun _ ↦ mem_digraphConstraintIndepComplex_iff) (symmEdist_self D') hφ hm hf hσ hk

/-- An injective strong totally geodesic immersion of digraphs of radius `m₀ / 2` pulls back
constraint affinely `k`-regular embeddings for `m ≤ m₀`. -/
theorem isConstraintAffinelyKRegular_comp_of_immersion
    (hφ : φ.IsStrongTotallyGeodesicImmersion m₀) (hm : m ≤ m₀) (hinj : Injective φ)
    (hf : IsConstraintAffinelyKRegular (symmEdist D') k N n m f) :
    IsConstraintAffinelyKRegular (symmEdist D) k N n m (f ∘ φ) :=
  ⟨hf.1.comp hinj, fun _ _ hd ↦ affineIndependent_comp_of_immersion hφ hm hf hd⟩

end DigraphMorphism

namespace GraphMorphism
variable {G : SimpleGraph V} {G' : SimpleGraph V'} {ψ : GraphMorphism G G'}
variable {m₀ k N n : ℕ} {m : ℕ∞} {f : V' → EuclideanSpace ℝ (Fin N)}

/-- A strong totally geodesic embedding of simple graphs pulls back constraint affinely `k`-regular
embeddings. -/
theorem isConstraintAffinelyKRegular_comp_of_embedding (hψ : ψ.IsStrongTotallyGeodesicEmbedding)
    (hf : IsConstraintAffinelyKRegular G'.edist k N n m f) :
    IsConstraintAffinelyKRegular G.edist k N n m (f ∘ ψ) :=
  ⟨hf.1.comp hψ.injective, fun x hx hd ↦ hf.2 (ψ ∘ x) (hψ.injective.comp hx) fun i j hij ↦ by
    simp only [Function.comp_apply]; rw [← hψ (x i) (x j)]; exact hd i j hij⟩

/-- A strong totally geodesic immersion of simple graphs of radius `m₀ / 2` pulls back `k`-tuple
affine independence for every `m ≤ m₀`, without requiring global injectivity of `ψ`. -/
theorem affineIndependent_comp_of_immersion (hψ : ψ.IsStrongTotallyGeodesicImmersion m₀)
    (hm : m ≤ m₀) (hf : IsConstraintAffinelyKRegular G'.edist k N n m f) {x : Fin k → V}
    (hd : ∀ i j : Fin k, i ≠ j → (n : ℕ∞) < G.edist (x i) (x j) ∧ G.edist (x i) (x j) ≤ m) :
    AffineIndependent ℝ ((f ∘ ψ) ∘ x) :=
  affineIndependent_comp_of_local_isom (fun _ ↦ SimpleGraph.edist_self) hψ hm hf hd

/-- A strong totally geodesic immersion of simple graphs of radius `m₀ / 2` pulls back simplexwise
affine independence on the `(k - 1)`-skeleton of `graphConstraintIndepComplex G n m` for
`m ≤ m₀`. -/
theorem simplexwise_affineIndependent_comp_of_immersion
    (hψ : ψ.IsStrongTotallyGeodesicImmersion m₀) (hm : m ≤ m₀)
    (hf : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k → IsConstraintAffinelyKRegular G'.edist ℓ N n m f)
    {σ : Finset V} (hσ : σ ∈ (graphConstraintIndepComplex G n m).skeleton (k - 1))
    (hk : 1 ≤ k) :
    AffineIndependent ℝ (fun v : σ ↦ f (ψ v.1)) :=
  simplexwise_affineIndependent_comp_of_local_isom
    (fun _ ↦ mem_graphConstraintIndepComplex_iff) (fun _ ↦ SimpleGraph.edist_self) hψ hm hf hσ hk

/-- An injective strong totally geodesic immersion of simple graphs of radius `m₀ / 2` pulls back
constraint affinely `k`-regular embeddings for `m ≤ m₀`. -/
theorem isConstraintAffinelyKRegular_comp_of_immersion
    (hψ : ψ.IsStrongTotallyGeodesicImmersion m₀) (hm : m ≤ m₀) (hinj : Injective ψ)
    (hf : IsConstraintAffinelyKRegular G'.edist k N n m f) :
    IsConstraintAffinelyKRegular G.edist k N n m (f ∘ ψ) :=
  ⟨hf.1.comp hinj, fun _ _ hd ↦ affineIndependent_comp_of_immersion hψ hm hf hd⟩

end GraphMorphism

/-- Counterexample on `lineToCyclicMorphism 6` (`m₀ = 3, n = 1, m = 2`): the standard basis
embedding `f : ZMod 6 → EuclideanSpace ℝ (Fin 6)` is constraint affinely `k`-regular on
`cyclicDigraph 6` and `cyclicGraph 6` for every `k`, and `f ∘ lineToCyclicMorphism 6` is
simplexwise affinely independent on `digraphConstraintIndepComplex lineDigraph 1 2` (and
`graphConstraintIndepComplex lineGraph 1 2`), yet `f ∘ lineToCyclicMorphism 6` is not injective
and therefore fails `IsConstraintAffinelyKRegular` on `lineDigraph` and `lineGraph`. -/
theorem lineToCyclicMorphism_six_immersion_regular_counterexample (k : ℕ) :
    (lineToCyclicMorphism 6).IsStrongTotallyGeodesicImmersion 3 ∧
    (lineToCyclicMorphism 6).toGraphMorphism.IsStrongTotallyGeodesicImmersion 3 ∧
    ∃ f : ZMod 6 → EuclideanSpace ℝ (Fin 6),
      (∀ ℓ, IsConstraintAffinelyKRegular (symmEdist (cyclicDigraph 6)) ℓ 6 1 2 f) ∧
      (∀ ℓ, IsConstraintAffinelyKRegular (cyclicGraph 6).edist ℓ 6 1 2 f) ∧
      ¬ Injective (f ∘ lineToCyclicMorphism 6) ∧
      ¬ IsConstraintAffinelyKRegular (symmEdist lineDigraph) k 6 1 2
          (f ∘ lineToCyclicMorphism 6) ∧
      ¬ IsConstraintAffinelyKRegular lineGraph.edist k 6 1 2
          (f ∘ (lineToCyclicMorphism 6).toGraphMorphism) ∧
      (∀ σ ∈ digraphConstraintIndepComplex lineDigraph 1 2,
        AffineIndependent ℝ (fun v : σ ↦ f (lineToCyclicMorphism 6 v.1))) ∧
      (∀ σ ∈ graphConstraintIndepComplex lineGraph 1 2,
        AffineIndependent ℝ (fun v : σ ↦ f ((lineToCyclicMorphism 6).toGraphMorphism v.1))) := by
  have himm : (lineToCyclicMorphism 6).IsStrongTotallyGeodesicImmersion 3 :=
    (isStrongTotallyGeodesicImmersion_lineToCyclicMorphism_iff (by decide)).mpr (by decide)
  have himmG : (lineToCyclicMorphism 6).toGraphMorphism.IsStrongTotallyGeodesicImmersion 3 :=
    (isStrongTotallyGeodesicImmersion_lineToCyclicGraphMorphism_iff (by decide)).mpr (by decide)
  let idx : ZMod 6 ↪ Fin 6 :=
    ⟨fun z ↦ ⟨z.val, ZMod.val_lt z⟩, fun _ _ h ↦ ZMod.val_injective 6 (congrArg Fin.val h)⟩
  let f : ZMod 6 → EuclideanSpace ℝ (Fin 6) := fun z ↦ EuclideanSpace.single (idx z) (1 : ℝ)
  have hfind : AffineIndependent ℝ f :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 6)).linearIndependent
      |>.affineIndependent.comp_embedding idx
  have hfreg : ∀ ℓ, IsAffinelyKRegular ℓ 6 f := fun _ ↦
    ⟨hfind.injective, fun x hx ↦ hfind.comp_embedding ⟨x, hx⟩⟩
  have hnotinj : ¬ Injective (f ∘ lineToCyclicMorphism 6) := fun hinj ↦ by
    have h06 : (0 : ℤ) = 6 := hinj <| by
      simp only [comp_apply, lineToCyclicMorphism_apply, Int.cast_zero, Int.cast_ofNat]; rfl
    omega
  have hsimp : ∀ σ ∈ digraphConstraintIndepComplex lineDigraph 1 2,
      AffineIndependent ℝ (fun v : σ ↦ f (lineToCyclicMorphism 6 v.1)) := fun σ hσ ↦ by
    have h1 : 1 ≤ σ.card := Finset.card_pos.mpr (mem_digraphConstraintIndepComplex_iff.mp hσ).1
    have hsk : σ ∈ (digraphConstraintIndepComplex lineDigraph 1 2).skeleton (σ.card - 1) :=
      AbstractSimplicialComplex.mem_skeleton.mpr ⟨hσ, by omega⟩
    exact DigraphMorphism.simplexwise_affineIndependent_comp_of_immersion himm
      (by decide : (2 : ℕ∞) ≤ (3 : ℕ))
      (fun ℓ _ _ ↦ (hfreg ℓ).isConstraintAffinelyKRegular) hsk h1
  refine ⟨himm, himmG, f, fun ℓ ↦ (hfreg ℓ).isConstraintAffinelyKRegular,
    fun ℓ ↦ (hfreg ℓ).isConstraintAffinelyKRegular, hnotinj, fun h ↦ hnotinj h.1,
    fun h ↦ hnotinj h.1, hsimp, fun σ hσ ↦ ?_⟩
  rw [graphConstraintIndepComplex_lineGraph] at hσ
  simpa only [DigraphMorphism.toGraphMorphism_apply] using hsimp σ hσ

end GeodesicPullbacks

end Papers.arxiv_2504_15126
