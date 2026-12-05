module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Stargalla, Friedrich Wagner,
   "Optimized Qubit Routing for Commuting Gates via Integer Programming", arXiv:2507.12199 (v1),
   https://arxiv.org/abs/2507.12199. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2507_12199.ImplicationGammaTwo
public import Papers.arxiv_2507_12199.PartitionPolytope

/-!
# Connection Polytopes, Biclique Descriptions, and $Z$-Linearization Hulls

This module formalizes the connection polytopes $C_{XY}(G)$ and $C_{XY}^{\le}(G)$, their affine
embedding into two-outcome bipartite implication polytopes $BIP(M_G)$, their linear descriptions
via inclusion-maximal bicliques and antibicliques, explicit counterexamples and sharp repairs for
the implicit-equality conditions, and the $Z$-linearization sub-polytope descriptions $P_{pqt}$
and $P_{pqt}^{\le}$ from Section 4.4 and Appendix B.2 of `arXiv:2507.12199v1`.

## Main declarations

- `Papers.arxiv_2507_12199.connectionPolytopeEq`, `connectionPolytopeLe`,
  `connectionPolytopeEq_empty`, `connectionPolytopeEq_univ`, `bipartiteImplicationMap`,
  `mem_connectionPolytopeEq_iff_mem_bipartiteImplicationPolytope`: $C_{XY}(G)$, $C_{XY}^{\le}(G)$,
  boundary descriptions, and affine embedding into $BIP(M_G)$.
- `Papers.arxiv_2507_12199.IsBiclique`, `IsAntibiclique`, `IsMaximalBiclique`,
  `IsMaximalAntibiclique`: bicliques $B(G)$, antibicliques $AB(G)$, and $1$-block equivalences.
- `Papers.arxiv_2507_12199.connectionPolytopeEq_eq_linear`,
  `mem_connectionPolytopeEq_iff_maximal`, `counterexample_connectionPolytopeEq`,
  `connectionPolytopeLe_eq_linear`, `connectionPolytopeLe_eq_linear_guarded`,
  `counterexample_connectionPolytopeLe`: sharp linear descriptions and counterexamples.
- `Papers.arxiv_2507_12199.directedEdges_eq_product_iff_empty`, `subPolytopeZEq`,
  `subPolytopeZLe`, `subPolytopeZEq_eq_linear`, `subPolytopeZLe_eq_linear`,
  `subPolytopeZEq_eq_linear_of_ne_bot`, `subPolytopeZLe_eq_linear_of_ne_bot`,
  `subPolytopeZ_pathGraph_three_nonempty`: $Z$-linearization hulls and `pathGraph 3` witnesses.

## Source correspondence

- Definition of $C_{XY}(G)$, $C_{XY}^{\le}(G)$, boundary cases, and $BIP(M_G)$ embedding
  (`content.tex` lines 1426–1463): `connectionPolytopeEq`, `connectionPolytopeLe`,
  `connectionPolytopeEq_empty`, `connectionPolytopeEq_univ`, `bipartiteImplicationMap`,
  `mem_connectionPolytopeEq_iff_mem_bipartiteImplicationPolytope`.
- Bicliques and `thm:CXY=`, `thm:CXY<=` (`content.tex` lines 1516–1555): `IsMaximalBiclique`,
  `IsMaximalAntibiclique`, `connectionPolytopeEq_eq_linear`, `connectionPolytopeLe_eq_linear`.
- `convexhull_Zlinearization` (`content.tex` lines 787–817): `directedEdges_eq_product_iff_empty`,
  `subPolytopeZEq_eq_linear`, `subPolytopeZLe_eq_linear`.

## Formalization Notes

1. Theorem B.8 (`thm:CXY=`, `content.tex` lines 1520–1534) imposes $x(I) + y(J) = 1 + z$ whenever
   $(I, J) \in B(G)$ satisfies $E = I \times J$. When $I \neq X$ and $J \neq Y$, this equation
   fails (e.g. $X = Y = \mathrm{Fin}\,2$, $E = \{(0, 0)\} = \{0\} \times \{0\}$ at
   $(e_1, e_1, 0) \in C_{XY}(G)$ in `counterexample_connectionPolytopeEq`, and on $E = \emptyset$
   for empty-product pairs with $I \neq X, J \neq Y$). Adding $I = X \lor J = Y$ gives the sharp
   description (`connectionPolytopeEq_eq_linear`).
2. Theorem B.9 (`thm:CXY<=`, `content.tex` lines 1541–1545) retains $x(I) + y(J) = 1 + z$ when
   $E = I \times J$. On $K_{2, 2}$ ($E = X \times Y$ on $\mathrm{Fin}\,2$), $(X, Y) \in B(G)$
   satisfies $E = X \times Y$ and $I = X \land J = Y$, yet $(e_0, e_0, 0) \in C_{XY}^{\le}(G)$
   violates $1 + 1 = 1 + 0$ (`counterexample_connectionPolytopeLe`). Imposing all maximal
   antibiclique inequalities $x(I) + y(J) \le 2 - z$ (or restricting the biclique equation to
   $E = \emptyset$ with $I = X \lor J = Y$) repairs the description
   (`connectionPolytopeLe_eq_linear`, `connectionPolytopeLe_eq_linear_guarded`). For $H \neq \bot$,
   `directedEdges_eq_product_iff_empty` rules out $E(G_{pqt}) = I \times J$, so Corollary 4.2
   holds verbatim (`subPolytopeZEq_eq_linear_of_ne_bot`, `subPolytopeZLe_eq_linear_of_ne_bot`).
   All declarations in this module are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_12199

open scoped Matrix

/-! ### Connection Polytopes $C_{XY}(G)$ and $C_{XY}^{\le}(G)$ and $BIP(M_G)$ Embedding -/

section ConnectionPolytopes

variable {X Y : Type*}

section MapAndBicliques

/-- Two-outcome implication map $M_G : X \times Y \to \mathrm{Fin}\,2$ associated with a bipartite
cross-edge set `E : Finset (X × Y)`, mapping edges in `E` to `0` and non-edges to `1`. -/
noncomputable def bipartiteImplicationMap (E : Finset (X × Y)) (ij : X × Y) : Fin 2 :=
  @ite (Fin 2) (ij ∈ E) (Classical.propDecidable _) 0 1

theorem bipartiteImplicationMap_def [DecidableEq X] [DecidableEq Y] (E : Finset (X × Y)) :
    bipartiteImplicationMap E = fun ij : X × Y ↦ if ij ∈ E then 0 else 1 := by
  ext ij; simp only [bipartiteImplicationMap]; split_ifs <;> rfl

@[simp, grind =]
theorem bipartiteImplicationMap_apply [DecidableEq X] [DecidableEq Y]
    (E : Finset (X × Y)) (ij : X × Y) :
    bipartiteImplicationMap E ij = if ij ∈ E then 0 else 1 := by
  simp only [bipartiteImplicationMap]; split_ifs <;> rfl

@[simp, grind =]
theorem bipartiteImplicationMap_eq_zero_iff {E : Finset (X × Y)} {ij : X × Y} :
    bipartiteImplicationMap E ij = 0 ↔ ij ∈ E := by classical simp

@[simp, grind =]
theorem bipartiteImplicationMap_eq_one_iff {E : Finset (X × Y)} {ij : X × Y} :
    bipartiteImplicationMap E ij = 1 ↔ ij ∉ E := by classical simp

/-- A pair `(I, J)` of shore subsets is a **biclique** of `(X ⊎ Y, E)` if `I ×ˢ J ⊆ E`. -/
def IsBiclique (E : Finset (X × Y)) (I : Finset X) (J : Finset Y) : Prop := I ×ˢ J ⊆ E

theorem isBiclique_def (E : Finset (X × Y)) (I : Finset X) (J : Finset Y) :
    IsBiclique E I J = (I ×ˢ J ⊆ E) := by rfl

@[simp, grind =]
theorem isBiclique_iff {E : Finset (X × Y)} {I : Finset X} {J : Finset Y} :
    IsBiclique E I J ↔ I ×ˢ J ⊆ E := by rfl

/-- A pair `(I, J)` of shore subsets is an **antibiclique** of `(X ⊎ Y, E)` if no pair in
`I × J` belongs to `E`. -/
def IsAntibiclique (E : Finset (X × Y)) (I : Finset X) (J : Finset Y) : Prop :=
  ∀ i ∈ I, ∀ j ∈ J, (i, j) ∉ E

theorem isAntibiclique_def (E : Finset (X × Y)) (I : Finset X) (J : Finset Y) :
    IsAntibiclique E I J = (∀ i ∈ I, ∀ j ∈ J, (i, j) ∉ E) := by rfl

@[simp, grind =]
theorem isAntibiclique_iff {E : Finset (X × Y)} {I : Finset X} {J : Finset Y} :
    IsAntibiclique E I J ↔ ∀ i ∈ I, ∀ j ∈ J, (i, j) ∉ E := by rfl

/-- A pair `(I, J)` belongs to $B(G)$ (**inclusion-maximal biclique**) if `I ×ˢ J ⊆ E` and no
biclique `(I', J')` strictly contains `I ×ˢ J`. -/
def IsMaximalBiclique (E : Finset (X × Y)) (I : Finset X) (J : Finset Y) : Prop :=
  IsBiclique E I J ∧
    ∀ I' J', IsBiclique E I' J' → I ×ˢ J ⊆ I' ×ˢ J' → I' ×ˢ J' = I ×ˢ J

theorem isMaximalBiclique_def (E : Finset (X × Y)) (I : Finset X) (J : Finset Y) :
    IsMaximalBiclique E I J = (IsBiclique E I J ∧
      ∀ I' J', IsBiclique E I' J' → I ×ˢ J ⊆ I' ×ˢ J' → I' ×ˢ J' = I ×ˢ J) := by rfl

@[simp, grind =]
theorem isMaximalBiclique_iff {E : Finset (X × Y)} {I : Finset X} {J : Finset Y} :
    IsMaximalBiclique E I J ↔ IsBiclique E I J ∧
      ∀ I' J', IsBiclique E I' J' → I ×ˢ J ⊆ I' ×ˢ J' → I' ×ˢ J' = I ×ˢ J := by rfl

/-- A pair `(I, J)` belongs to $AB(G)$ (**inclusion-maximal antibiclique**) if `(I, J)` is an
antibiclique and no antibiclique `(I', J')` strictly contains `I ×ˢ J`. -/
def IsMaximalAntibiclique (E : Finset (X × Y)) (I : Finset X) (J : Finset Y) : Prop :=
  IsAntibiclique E I J ∧
    ∀ I' J', IsAntibiclique E I' J' → I ×ˢ J ⊆ I' ×ˢ J' → I' ×ˢ J' = I ×ˢ J

theorem isMaximalAntibiclique_def (E : Finset (X × Y)) (I : Finset X) (J : Finset Y) :
    IsMaximalAntibiclique E I J = (IsAntibiclique E I J ∧
      ∀ I' J', IsAntibiclique E I' J' → I ×ˢ J ⊆ I' ×ˢ J' → I' ×ˢ J' = I ×ˢ J) := by rfl

@[simp, grind =]
theorem isMaximalAntibiclique_iff {E : Finset (X × Y)} {I : Finset X} {J : Finset Y} :
    IsMaximalAntibiclique E I J ↔ IsAntibiclique E I J ∧
      ∀ I' J', IsAntibiclique E I' J' → I ×ˢ J ⊆ I' ×ˢ J' → I' ×ˢ J' = I ×ˢ J := by rfl

/-- Bicliques of `E` correspond to $1$-blocks of `bipartiteImplicationMap E` for outcome `0`. -/
theorem isBiclique_iff_isOneBlock {E : Finset (X × Y)} {I : Finset X} {J : Finset Y} :
    IsBiclique E I J ↔ IsOneBlock (bipartiteImplicationMap E) 0 I J := by
  rw [isBiclique_iff, isOneBlock_iff]
  exact ⟨fun h i hi j hj ↦ bipartiteImplicationMap_eq_zero_iff.mpr (h (Finset.mem_product.mpr
    ⟨hi, hj⟩)), fun h ⟨_, _⟩ hij ↦ let ⟨hi, hj⟩ := Finset.mem_product.mp hij
    bipartiteImplicationMap_eq_zero_iff.mp (h _ hi _ hj)⟩

/-- Antibicliques of `E` correspond to $1$-blocks of `bipartiteImplicationMap E` for outcome
`1`. -/
theorem isAntibiclique_iff_isOneBlock {E : Finset (X × Y)} {I : Finset X} {J : Finset Y} :
    IsAntibiclique E I J ↔ IsOneBlock (bipartiteImplicationMap E) 1 I J := by
  simp [isAntibiclique_iff, isOneBlock_iff]

/-- Inclusion-maximal bicliques $B(G)$ correspond to inclusion-maximal $1$-blocks of
`bipartiteImplicationMap E` for outcome `0`. -/
theorem isMaximalBiclique_iff_isMaximalOneBlock
    {E : Finset (X × Y)} {I : Finset X} {J : Finset Y} :
    IsMaximalBiclique E I J ↔ IsMaximalOneBlock (bipartiteImplicationMap E) 0 I J := by
  simp_rw [isMaximalBiclique_iff, isMaximalOneBlock_iff, isBiclique_iff_isOneBlock]

/-- Inclusion-maximal antibicliques $AB(G)$ correspond to inclusion-maximal $1$-blocks of
`bipartiteImplicationMap E` for outcome `1`. -/
theorem isMaximalAntibiclique_iff_isMaximalOneBlock
    {E : Finset (X × Y)} {I : Finset X} {J : Finset Y} :
    IsMaximalAntibiclique E I J ↔ IsMaximalOneBlock (bipartiteImplicationMap E) 1 I J := by
  simp_rw [isMaximalAntibiclique_iff, isMaximalOneBlock_iff, isAntibiclique_iff_isOneBlock]

private def connectionToBipAffine :
    ((X → ℝ) × (Y → ℝ) × ℝ) →ᵃ[ℝ] ((X → ℝ) × (Y → ℝ) × (Fin 2 → ℝ)) where
  toFun p := (p.1, p.2.1, ![p.2.2, 1 - p.2.2])
  linear :=
    { toFun := fun v ↦ (v.1, v.2.1, ![v.2.2, -v.2.2])
      map_add' := fun _ _ ↦
        Prod.ext rfl (Prod.ext rfl (funext (Fin.forall_fin_two.mpr ⟨rfl, by simp; ring⟩)))
      map_smul' := fun _ _ ↦
        Prod.ext rfl (Prod.ext rfl (funext (Fin.forall_fin_two.mpr ⟨rfl, by simp⟩))) }
  map_vadd' _ _ :=
    Prod.ext rfl (Prod.ext rfl (funext (Fin.forall_fin_two.mpr ⟨rfl, by simp; ring⟩)))

private lemma connectionToBipAffine_injective :
    Function.Injective (connectionToBipAffine (X := X) (Y := Y)) := by
  rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h
  rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, hz⟩
  exact Prod.ext rfl (Prod.ext rfl (congrFun hz 0))

end MapAndBicliques

variable [Fintype X] [Fintype Y]

/-- Binary generator points `(x, y, z)` of the equality connection polytope $C_{XY}(G)$ satisfying
unit shore sums `∑ x_i = 1`, `∑ y_j = 1`, and `z = ∑_{(i, j) ∈ E} x_i * y_j`. -/
def connectionEqGenerators (E : Finset (X × Y)) : Set ((X → ℝ) × (Y → ℝ) × ℝ) :=
  {p | (∀ i, p.1 i ∈ ({0, 1} : Set ℝ)) ∧ (∀ j, p.2.1 j ∈ ({0, 1} : Set ℝ)) ∧
    p.2.2 ∈ ({0, 1} : Set ℝ) ∧ (∑ i, p.1 i = 1) ∧ (∑ j, p.2.1 j = 1) ∧
    p.2.2 = ∑ ij ∈ E, p.1 ij.1 * p.2.1 ij.2}

theorem connectionEqGenerators_def (E : Finset (X × Y)) :
    connectionEqGenerators E = {p | (∀ i, p.1 i ∈ ({0, 1} : Set ℝ)) ∧
      (∀ j, p.2.1 j ∈ ({0, 1} : Set ℝ)) ∧ p.2.2 ∈ ({0, 1} : Set ℝ) ∧
      (∑ i, p.1 i = 1) ∧ (∑ j, p.2.1 j = 1) ∧ p.2.2 = ∑ ij ∈ E, p.1 ij.1 * p.2.1 ij.2} := by rfl

@[simp, grind =]
theorem mem_connectionEqGenerators_iff {E : Finset (X × Y)} {p : (X → ℝ) × (Y → ℝ) × ℝ} :
    p ∈ connectionEqGenerators E ↔
      (∀ i, p.1 i ∈ ({0, 1} : Set ℝ)) ∧ (∀ j, p.2.1 j ∈ ({0, 1} : Set ℝ)) ∧
      p.2.2 ∈ ({0, 1} : Set ℝ) ∧ (∑ i, p.1 i = 1) ∧ (∑ j, p.2.1 j = 1) ∧
      p.2.2 = ∑ ij ∈ E, p.1 ij.1 * p.2.1 ij.2 := by rfl

/-- The equality **connection polytope** $C_{XY}(G)$, defined as the real convex hull of
`connectionEqGenerators E`. -/
def connectionPolytopeEq (E : Finset (X × Y)) : Set ((X → ℝ) × (Y → ℝ) × ℝ) :=
  convexHull ℝ (connectionEqGenerators E)

theorem connectionPolytopeEq_def (E : Finset (X × Y)) :
    connectionPolytopeEq E = convexHull ℝ (connectionEqGenerators E) := by rfl

theorem convex_connectionPolytopeEq (E : Finset (X × Y)) : Convex ℝ (connectionPolytopeEq E) :=
  convex_convexHull ℝ (connectionEqGenerators E)

/-- Binary generator points `(x, y, z)` of the inequality connection polytope $C_{XY}^{\le}(G)$
satisfying unit shore sums `∑ x_i = 1`, `∑ y_j = 1`, and `z ≤ ∑_{(i, j) ∈ E} x_i * y_j`. -/
def connectionLeGenerators (E : Finset (X × Y)) : Set ((X → ℝ) × (Y → ℝ) × ℝ) :=
  {p | (∀ i, p.1 i ∈ ({0, 1} : Set ℝ)) ∧ (∀ j, p.2.1 j ∈ ({0, 1} : Set ℝ)) ∧
    p.2.2 ∈ ({0, 1} : Set ℝ) ∧ (∑ i, p.1 i = 1) ∧ (∑ j, p.2.1 j = 1) ∧
    p.2.2 ≤ ∑ ij ∈ E, p.1 ij.1 * p.2.1 ij.2}

theorem connectionLeGenerators_def (E : Finset (X × Y)) :
    connectionLeGenerators E = {p | (∀ i, p.1 i ∈ ({0, 1} : Set ℝ)) ∧
      (∀ j, p.2.1 j ∈ ({0, 1} : Set ℝ)) ∧ p.2.2 ∈ ({0, 1} : Set ℝ) ∧
      (∑ i, p.1 i = 1) ∧ (∑ j, p.2.1 j = 1) ∧ p.2.2 ≤ ∑ ij ∈ E, p.1 ij.1 * p.2.1 ij.2} := by rfl

@[simp, grind =]
theorem mem_connectionLeGenerators_iff {E : Finset (X × Y)} {p : (X → ℝ) × (Y → ℝ) × ℝ} :
    p ∈ connectionLeGenerators E ↔
      (∀ i, p.1 i ∈ ({0, 1} : Set ℝ)) ∧ (∀ j, p.2.1 j ∈ ({0, 1} : Set ℝ)) ∧
      p.2.2 ∈ ({0, 1} : Set ℝ) ∧ (∑ i, p.1 i = 1) ∧ (∑ j, p.2.1 j = 1) ∧
      p.2.2 ≤ ∑ ij ∈ E, p.1 ij.1 * p.2.1 ij.2 := by rfl

/-- The inequality **connection polytope** $C_{XY}^{\le}(G)$, defined as the real convex hull of
`connectionLeGenerators E`. -/
def connectionPolytopeLe (E : Finset (X × Y)) : Set ((X → ℝ) × (Y → ℝ) × ℝ) :=
  convexHull ℝ (connectionLeGenerators E)

theorem connectionPolytopeLe_def (E : Finset (X × Y)) :
    connectionPolytopeLe E = convexHull ℝ (connectionLeGenerators E) := by rfl

theorem convex_connectionPolytopeLe (E : Finset (X × Y)) : Convex ℝ (connectionPolytopeLe E) :=
  convex_convexHull ℝ (connectionLeGenerators E)

theorem connectionEqGenerators_subset_connectionLeGenerators (E : Finset (X × Y)) :
    connectionEqGenerators E ⊆ connectionLeGenerators E :=
  fun _ ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6.le⟩

theorem connectionPolytopeEq_subset_connectionPolytopeLe (E : Finset (X × Y)) :
    connectionPolytopeEq E ⊆ connectionPolytopeLe E :=
  convexHull_mono (connectionEqGenerators_subset_connectionLeGenerators E)

private lemma sum_prod_mul_eq_one {x : X → ℝ} {y : Y → ℝ}
    (hxs : ∑ i, x i = 1) (hys : ∑ j, y j = 1) : ∑ ij : X × Y, x ij.1 * y ij.2 = 1 := by
  rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, hys, mul_one, hxs]

/-- **Affine Embedding of $C_{XY}(G)$ into $BIP(M_G)$**: a triple `(x, y, z)` belongs to
`connectionPolytopeEq E` if and only if `(x, y, ![z, 1 - z])` belongs to
`bipartiteImplicationPolytope (bipartiteImplicationMap E)`. -/
theorem mem_connectionPolytopeEq_iff_mem_bipartiteImplicationPolytope
    {E : Finset (X × Y)} {x : X → ℝ} {y : Y → ℝ} {z : ℝ} :
    (x, y, z) ∈ connectionPolytopeEq E ↔
      (x, y, ![z, 1 - z]) ∈ bipartiteImplicationPolytope (bipartiteImplicationMap E) := by
  classical
  have hf0 : (Finset.univ.filter fun ij : X × Y ↦ bipartiteImplicationMap E ij = 0) = E := by
    ext ij; simp
  have hf1 : (Finset.univ.filter fun ij : X × Y ↦ bipartiteImplicationMap E ij = 1) =
      Finset.univ \ E := by ext ij; simp
  have himg : connectionToBipAffine '' connectionEqGenerators E =
      bipBilinearGenerators (bipartiteImplicationMap E) := by
    ext q; constructor
    · rintro ⟨⟨px, py, pz⟩, ⟨hx01, hy01, hz01, hxs, hys, hzeq⟩, rfl⟩
      dsimp only at hx01 hy01 hz01 hxs hys hzeq; rw [mem_bipBilinearGenerators_iff]
      refine ⟨hx01, hy01, Fin.forall_fin_two.mpr ⟨hz01, ?_⟩, hxs, hys,
        Fin.forall_fin_two.mpr ⟨by simpa [connectionToBipAffine, hf0] using hzeq, ?_⟩⟩
      · change (1 - pz) ∈ ({0, 1} : Set ℝ)
        rcases hz01 with h0 | h1
        · simp [h0]
        · rw [Set.mem_singleton_iff.mp h1]; simp
      · change 1 - pz = ∑ ij ∈ Finset.univ.filter
            (fun ij : X × Y ↦ bipartiteImplicationMap E ij = 1), px ij.1 * py ij.2
        rw [hf1]; linarith [sum_prod_mul_eq_one hxs hys,
          Finset.sum_sdiff (Finset.subset_univ E) (f := fun ij ↦ px ij.1 * py ij.2)]
    · rcases q with ⟨qx, qy, qz⟩; rw [mem_bipBilinearGenerators_iff]
      rintro ⟨hx01, hy01, hz01, hxs, hys, hzbil⟩
      dsimp only at hx01 hy01 hz01 hxs hys hzbil
      have hz0 : qz 0 = ∑ ij ∈ E, qx ij.1 * qy ij.2 := by have h0 := hzbil 0; rwa [hf0] at h0
      have hz1 : qz 1 = 1 - qz 0 := by
        have h1 := hzbil 1; rw [hf1] at h1
        linarith [sum_prod_mul_eq_one hxs hys,
          Finset.sum_sdiff (Finset.subset_univ E) (f := fun ij ↦ qx ij.1 * qy ij.2)]
      refine ⟨(qx, qy, qz 0), ⟨hx01, hy01, hz01 0, hxs, hys, hz0⟩, Prod.ext rfl (Prod.ext rfl
        (funext (Fin.forall_fin_two.mpr ⟨rfl, by simp [connectionToBipAffine, hz1]⟩)))⟩
  rw [bipartiteImplicationPolytope_eq_convexHull_bilinear, ← himg,
    ← AffineMap.image_convexHull, ← connectionPolytopeEq_def]
  exact (connectionToBipAffine_injective.mem_set_image).symm

private lemma bilinear_mem_connectionPolytopeEq {E : Finset (X × Y)} {x : X → ℝ} {y : Y → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (hxs : ∑ i, x i = 1) (hys : ∑ j, y j = 1) :
    (x, y, ∑ ij ∈ E, x ij.1 * y ij.2) ∈ connectionPolytopeEq E := by
  classical
  rw [mem_connectionPolytopeEq_iff_mem_bipartiteImplicationPolytope,
    mem_bipartiteImplicationPolytope_iff_exists_weights]
  let w : X × Y → ℝ := fun ij ↦ x ij.1 * y ij.2
  refine ⟨w, fun ij ↦ mul_nonneg (hx ij.1) (hy ij.2), sum_prod_mul_eq_one hxs hys,
    Prod.ext (funext fun k ↦ ?_) (Prod.ext (funext fun k ↦ ?_)
      (funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)))⟩
  · simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      bipVertex_fst_apply, w, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [Ne.symm hik])
      (fun hk ↦ False.elim (hk (Finset.mem_univ k)))]
    simp only [↓reduceIte, mul_one]; rw [← Finset.mul_sum, hys, mul_one]
  · simp only [Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, bipVertex_snd_fst_apply, w, Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Ne.symm hjk])
      (fun hk ↦ False.elim (hk (Finset.mem_univ k)))]
    simp only [↓reduceIte, mul_one]; rw [← Finset.sum_mul, hxs, one_mul]
  · simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      bipVertex_snd_snd_apply, Matrix.cons_val_zero, mul_ite, mul_one, mul_zero,
      ← Finset.sum_filter]
    exact (Finset.sum_congr (by ext ij; simp) fun _ _ ↦ rfl).symm
  · simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      bipVertex_snd_snd_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    have hflt : (Finset.univ.filter fun ij : X × Y ↦ 1 = bipartiteImplicationMap E ij) =
        Finset.univ \ E := by ext ij; simp [eq_comm]
    rw [hflt]
    linarith [sum_prod_mul_eq_one hxs hys, Finset.sum_sdiff (Finset.subset_univ E) (f := w)]

/-- Linear description of $C_{XY}(\emptyset)$: when `G` has no edges, `z = 0` together with the
unit-simplex constraints on `x` and `y` characterizes `connectionPolytopeEq ∅`. -/
theorem connectionPolytopeEq_empty :
    connectionPolytopeEq (∅ : Finset (X × Y)) =
      {p | (∀ i, p.1 i ∈ Set.Icc 0 1) ∧ (∀ j, p.2.1 j ∈ Set.Icc 0 1) ∧
        p.2.2 = 0 ∧ (∑ i, p.1 i = 1) ∧ (∑ j, p.2.1 j = 1)} := by
  ext ⟨x, y, z⟩; constructor
  · intro hp
    have hp' := mem_connectionPolytopeEq_iff_mem_bipartiteImplicationPolytope.mp hp
    rcases coords_of_mem_bipartiteImplicationPolytope hp' with ⟨hx, hy, hz, hxs, hys, _⟩
    have hle := oneBlock_le_of_mem_bipartiteImplicationPolytope
      (isOneBlock_iff.mpr fun _ _ _ _ ↦ by simp :
        IsOneBlock (bipartiteImplicationMap (∅ : Finset (X × Y))) 1 Finset.univ Finset.univ) hp'
    simp only [hxs, hys, Matrix.cons_val_one, Matrix.cons_val_zero] at hle
    exact ⟨fun i ↦ ⟨hx i, hxs ▸ Finset.single_le_sum (fun i' _ ↦ hx i') (Finset.mem_univ i)⟩,
      fun j ↦ ⟨hy j, hys ▸ Finset.single_le_sum (fun j' _ ↦ hy j') (Finset.mem_univ j)⟩,
      le_antisymm (by linarith) (by simpa using hz 0), hxs, hys⟩
  · rintro ⟨hx, hy, rfl, hxs, hys⟩
    simpa using bilinear_mem_connectionPolytopeEq (E := ∅)
      (fun i ↦ (hx i).1) (fun j ↦ (hy j).1) hxs hys

/-- Linear description of $C_{XY}(X \times Y)$: when `G` is the complete bipartite graph, `z = 1`
together with the unit-simplex constraints on `x` and `y` characterizes
`connectionPolytopeEq Finset.univ`. -/
theorem connectionPolytopeEq_univ :
    connectionPolytopeEq (Finset.univ : Finset (X × Y)) =
      {p | (∀ i, p.1 i ∈ Set.Icc 0 1) ∧ (∀ j, p.2.1 j ∈ Set.Icc 0 1) ∧
        p.2.2 = 1 ∧ (∑ i, p.1 i = 1) ∧ (∑ j, p.2.1 j = 1)} := by
  ext ⟨x, y, z⟩; constructor
  · intro hp
    have hp' := mem_connectionPolytopeEq_iff_mem_bipartiteImplicationPolytope.mp hp
    rcases coords_of_mem_bipartiteImplicationPolytope hp' with ⟨hx, hy, hz, hxs, hys, _⟩
    have hle := oneBlock_le_of_mem_bipartiteImplicationPolytope
      (isOneBlock_iff.mpr fun _ _ _ _ ↦ by simp : IsOneBlock
        (bipartiteImplicationMap (Finset.univ : Finset (X × Y))) 0 Finset.univ Finset.univ) hp'
    simp only [hxs, hys, Matrix.cons_val_zero] at hle
    have h1 : 0 ≤ 1 - z := by simpa using hz 1
    exact ⟨fun i ↦ ⟨hx i, hxs ▸ Finset.single_le_sum (fun i' _ ↦ hx i') (Finset.mem_univ i)⟩,
      fun j ↦ ⟨hy j, hys ▸ Finset.single_le_sum (fun j' _ ↦ hy j') (Finset.mem_univ j)⟩,
      le_antisymm (by linarith) (by linarith), hxs, hys⟩
  · rintro ⟨hx, hy, rfl, hxs, hys⟩
    simpa [sum_prod_mul_eq_one hxs hys] using bilinear_mem_connectionPolytopeEq
      (E := Finset.univ) (fun i ↦ (hx i).1) (fun j ↦ (hy j).1) hxs hys

/-! ### Biclique and Antibiclique Linear Descriptions of $C_{XY}(G)$ and $C_{XY}^{\le}(G)$ -/

/-- **Uniform Maximal Biclique/Antibiclique Characterization of $C_{XY}(G)$**: for any finite
index types `X, Y` and `E : Finset (X × Y)`, a point `p = (x, y, z)` belongs to
`connectionPolytopeEq E` if and only if it lies in `[0, 1]^{|X| + |Y| + 1}` with unit shore sums
and satisfies all inclusion-maximal biclique and antibiclique inequalities. -/
theorem mem_connectionPolytopeEq_iff_maximal
    {E : Finset (X × Y)} {p : (X → ℝ) × (Y → ℝ) × ℝ} :
    p ∈ connectionPolytopeEq E ↔
      (∀ i, p.1 i ∈ Set.Icc 0 1) ∧ (∀ j, p.2.1 j ∈ Set.Icc 0 1) ∧
        p.2.2 ∈ Set.Icc 0 1 ∧ (∑ i, p.1 i = 1) ∧ (∑ j, p.2.1 j = 1) ∧
        (∀ I J, IsMaximalBiclique E I J → (∑ i ∈ I, p.1 i) + (∑ j ∈ J, p.2.1 j) ≤ 1 + p.2.2) ∧
        (∀ I J, IsMaximalAntibiclique E I J →
          (∑ i ∈ I, p.1 i) + (∑ j ∈ J, p.2.1 j) ≤ 2 - p.2.2) := by
  rcases p with ⟨x, y, z⟩
  by_cases hXY : Nonempty X ∧ Nonempty Y
  · obtain ⟨hX, hY⟩ := hXY
    rw [mem_connectionPolytopeEq_iff_mem_bipartiteImplicationPolytope,
      mem_bipartiteImplicationPolytope_fin_two_iff_maximal_oneBlock]
    constructor
    · rintro ⟨hx, hy, hz, hxs, hys, _, hmax⟩
      have hz0 : 0 ≤ z := by simpa using hz 0
      have hz1 : z ≤ 1 := by have h := hz 1; simp at h; linarith
      refine ⟨fun i ↦ ⟨hx i, hxs ▸ Finset.single_le_sum (fun i' _ ↦ hx i') (Finset.mem_univ i)⟩,
        fun j ↦ ⟨hy j, hys ▸ Finset.single_le_sum (fun j' _ ↦ hy j') (Finset.mem_univ j)⟩,
        ⟨hz0, hz1⟩, hxs, hys, fun I J hB ↦ ?_, fun I J hAB ↦ ?_⟩
      · simpa using hmax 0 I J (isMaximalBiclique_iff_isMaximalOneBlock.mp hB)
      · have h := hmax 1 I J (isMaximalAntibiclique_iff_isMaximalOneBlock.mp hAB)
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h; linarith
    · rintro ⟨hx, hy, hz, hxs, hys, hB, hAB⟩
      refine ⟨fun i ↦ (hx i).1, fun j ↦ (hy j).1,
        Fin.forall_fin_two.mpr ⟨hz.1, by simp; linarith [hz.2]⟩, hxs, hys,
        by simp [Fin.sum_univ_two], Fin.forall_fin_two.mpr ⟨fun I J h0 ↦ ?_, fun I J h1 ↦ ?_⟩⟩
      · simpa using hB I J (isMaximalBiclique_iff_isMaximalOneBlock.mpr h0)
      · have h := hAB I J (isMaximalAntibiclique_iff_isMaximalOneBlock.mpr h1)
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; linarith
  · rw [not_and_or, not_nonempty_iff, not_nonempty_iff] at hXY
    have hempty : connectionEqGenerators E = ∅ := by rcases hXY with hX | hY <;> { ext q; simp }
    rcases hXY with hX | hY <;> simp [connectionPolytopeEq_def, hempty]

private lemma antibiclique_le_of_guarded [DecidableEq X] [DecidableEq Y]
    {E : Finset (X × Y)} {x : X → ℝ} {y : Y → ℝ} {z : ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) (hy : ∀ j, y j ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1)
    (hxs : ∑ i, x i = 1) (hys : ∑ j, y j = 1) (hz0 : E = ∅ → z = 0)
    (hABieq : ∀ I J, IsMaximalAntibiclique E I J →
      E ≠ (Finset.univ \ I) ×ˢ (Finset.univ \ J) → (∑ i ∈ I, x i) + (∑ j ∈ J, y j) ≤ 2 - z)
    {I : Finset X} {J : Finset Y} (hmax : IsMaximalAntibiclique E I J) :
    (∑ i ∈ I, x i) + (∑ j ∈ J, y j) ≤ 2 - z := by
  by_cases hEcompl : E ≠ (Finset.univ \ I) ×ˢ (Finset.univ \ J)
  · exact hABieq I J hmax hEcompl
  · push Not at hEcompl
    by_cases hboth : I.Nonempty ∧ J.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hboth.1
      have hanti_univ : IsAntibiclique E I Finset.univ := fun i hi j _ hij ↦ by
        rw [hEcompl, Finset.mem_product] at hij; exact (Finset.mem_sdiff.mp hij.1).2 hi
      have heq := hmax.2 I Finset.univ hanti_univ
        (Finset.product_subset_product_right (Finset.subset_univ J))
      have hJuniv : J = Finset.univ := by
        ext j; refine ⟨fun _ ↦ Finset.mem_univ j, fun hj ↦ ?_⟩
        have hmem : (i₀, j) ∈ I ×ˢ Finset.univ := Finset.mem_product.mpr ⟨hi₀, hj⟩
        rw [heq] at hmem; exact (Finset.mem_product.mp hmem).2
      have hE0 : E = ∅ := by simp [hEcompl, hJuniv]
      have hleI : ∑ i ∈ I, x i ≤ 1 := hxs ▸ Finset.sum_le_univ_sum_of_nonneg fun i ↦ (hx i).1
      have hleJ : ∑ j ∈ J, y j ≤ 1 := hys ▸ Finset.sum_le_univ_sum_of_nonneg fun j ↦ (hy j).1
      linarith [hz0 hE0]
    · rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at hboth
      rcases hboth with rfl | rfl
      · have hleJ : ∑ j ∈ J, y j ≤ 1 := hys ▸ Finset.sum_le_univ_sum_of_nonneg fun j ↦ (hy j).1
        simp only [Finset.sum_empty, zero_add]; linarith [hz.2]
      · have hleI : ∑ i ∈ I, x i ≤ 1 := hxs ▸ Finset.sum_le_univ_sum_of_nonneg fun i ↦ (hx i).1
        simp only [Finset.sum_empty, add_zero]; linarith [hz.2]

/-- **Sharp Linear Description of $C_{XY}(G)$**: `connectionPolytopeEq E` is cut out inside the
unit-simplex box by the guarded biclique equations (`E = I ×ˢ J` with
`I = Finset.univ ∨ J = Finset.univ`), remaining maximal biclique inequalities, and maximal
antibiclique inequalities with `E ≠ (Finset.univ \ I) ×ˢ (Finset.univ \ J)`. -/
theorem connectionPolytopeEq_eq_linear [DecidableEq X] [DecidableEq Y]
    (E : Finset (X × Y)) :
    connectionPolytopeEq E =
      {p | (∀ i, p.1 i ∈ Set.Icc 0 1) ∧ (∀ j, p.2.1 j ∈ Set.Icc 0 1) ∧
        p.2.2 ∈ Set.Icc 0 1 ∧ (∑ i, p.1 i = 1) ∧ (∑ j, p.2.1 j = 1) ∧
        (∀ I J, IsMaximalBiclique E I J → E = I ×ˢ J → (I = Finset.univ ∨ J = Finset.univ) →
          (∑ i ∈ I, p.1 i) + (∑ j ∈ J, p.2.1 j) = 1 + p.2.2) ∧
        (∀ I J, IsMaximalBiclique E I J →
          ¬ (E = I ×ˢ J ∧ (I = Finset.univ ∨ J = Finset.univ)) →
          (∑ i ∈ I, p.1 i) + (∑ j ∈ J, p.2.1 j) ≤ 1 + p.2.2) ∧
        (∀ I J, IsMaximalAntibiclique E I J →
          E ≠ (Finset.univ \ I) ×ˢ (Finset.univ \ J) →
          (∑ i ∈ I, p.1 i) + (∑ j ∈ J, p.2.1 j) ≤ 2 - p.2.2)} := by
  ext ⟨x, y, z⟩; rw [mem_connectionPolytopeEq_iff_maximal]; constructor
  · rintro ⟨hx, hy, hz, hxs, hys, hB, hAB⟩
    refine ⟨hx, hy, hz, hxs, hys, fun I J _ hE hfull ↦ ?_,
      fun I J hmax _ ↦ hB I J hmax, fun I J hmax _ ↦ hAB I J hmax⟩
    have hp := mem_connectionPolytopeEq_iff_mem_bipartiteImplicationPolytope.mp
      (mem_connectionPolytopeEq_iff_maximal.mpr ⟨hx, hy, hz, hxs, hys, hB, hAB⟩)
    have hfib : (Finset.univ.filter fun ij : X × Y ↦ bipartiteImplicationMap E ij = 0) =
        I ×ˢ J := by rw [← hE]; ext ij; simp
    simpa using (oneBlock_eq_on_bipartiteImplicationPolytope_iff.mpr ⟨hfib, hfull⟩) _ hp
  · rintro ⟨hx, hy, hz, hxs, hys, hBeq, hBieq, hABieq⟩
    refine ⟨hx, hy, hz, hxs, hys, fun I J hmax ↦ ?_,
      fun I J hmax ↦ antibiclique_le_of_guarded hx hy hz hxs hys (fun hE0 ↦ ?_) hABieq hmax⟩
    · by_cases hcond : E = I ×ˢ J ∧ (I = Finset.univ ∨ J = Finset.univ)
      · exact (hBeq I J hmax hcond.1 hcond.2).le
      · exact hBieq I J hmax hcond
    · have hmax0 : IsMaximalBiclique E ∅ Finset.univ := by
        rw [hE0]; exact ⟨by simp, fun I' J' h' _ ↦ by simpa using h'⟩
      have hz0_eq := hBeq ∅ Finset.univ hmax0 (by simp [hE0]) (Or.inr rfl)
      simp only [Finset.sum_empty, zero_add, hys] at hz0_eq; linarith

/-- **Counterexample to Unguarded Biclique Equality in $C_{XY}(G)$**: on `X = Y = Fin 2` with
`E = {(0, 0)}`, `({0}, {0})` is an inclusion-maximal biclique satisfying `E = {0} ×ˢ {0}`, and
`(Pi.single 1 1, Pi.single 1 1, 0)` belongs to `connectionPolytopeEq E`, yet
`x({0}) + y({0}) = 0 ≠ 1 = 1 + z`. -/
theorem counterexample_connectionPolytopeEq :
    let E : Finset (Fin 2 × Fin 2) := {(0, 0)}
    let p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ := (Pi.single 1 1, Pi.single 1 1, 0)
    IsMaximalBiclique E {0} {0} ∧ E = ({0} : Finset (Fin 2)) ×ˢ ({0} : Finset (Fin 2)) ∧
      p ∈ connectionPolytopeEq E ∧
      (∑ i ∈ ({0} : Finset (Fin 2)), p.1 i) +
        (∑ j ∈ ({0} : Finset (Fin 2)), p.2.1 j) ≠ 1 + p.2.2 := by
  dsimp only
  refine ⟨⟨isBiclique_iff.mpr (by decide), fun I' J' h' hsub ↦
      Finset.Subset.antisymm ((isBiclique_iff.mp h').trans (by decide)) hsub⟩,
    by decide, subset_convexHull ℝ _ ?_, by simp⟩
  rw [mem_connectionEqGenerators_iff]
  exact ⟨Fin.forall_fin_two.mpr ⟨by simp, by simp⟩,
    Fin.forall_fin_two.mpr ⟨by simp, by simp⟩, by simp, by simp, by simp, by simp⟩

private lemma zero_mem_connectionPolytopeLe
    {E : Finset (X × Y)} {x : X → ℝ} {y : Y → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (hxs : ∑ i, x i = 1) (hys : ∑ j, y j = 1) : (x, y, 0) ∈ connectionPolytopeLe E := by
  have hsub : connectionEqGenerators (∅ : Finset (X × Y)) ⊆ connectionLeGenerators E := by
    rintro ⟨px, py, pz⟩ ⟨hx01, hy01, hz01, hpxs, hpys, hzeq⟩
    refine ⟨hx01, hy01, hz01, hpxs, hpys, ?_⟩
    dsimp only at hx01 hy01 hzeq ⊢; rw [Finset.sum_empty] at hzeq; rw [hzeq]
    refine Finset.sum_nonneg fun ij _ ↦ mul_nonneg ?_ ?_
    · rcases Set.mem_insert_iff.mp (hx01 ij.1) with h | h
      · rw [h]
      · rw [Set.mem_singleton_iff.mp h]; norm_num
    · rcases Set.mem_insert_iff.mp (hy01 ij.2) with h | h
      · rw [h]
      · rw [Set.mem_singleton_iff.mp h]; norm_num
  have hp0 : (x, y, 0) ∈ connectionPolytopeEq (∅ : Finset (X × Y)) := by
    simpa using bilinear_mem_connectionPolytopeEq (E := ∅) hx hy hxs hys
  rw [connectionPolytopeLe_def]; rw [connectionPolytopeEq_def] at hp0
  exact convexHull_mono hsub hp0

private lemma sum_eq_zero_of_eq_one_notMem {ι : Type*} [Fintype ι]
    {v : ι → ℝ} {k₀ : ι} {S : Finset ι} (hv : ∀ k, 0 ≤ v k) (hvs : ∑ k, v k = 1)
    (hk₀ : v k₀ = 1) (hnot : k₀ ∉ S) : ∑ k ∈ S, v k = 0 := by
  classical
  have hs := Finset.add_sum_erase Finset.univ v (Finset.mem_univ k₀)
  have herase : ∑ k ∈ Finset.univ.erase k₀, v k = 0 := by linarith
  have hsub : S ⊆ Finset.univ.erase k₀ := fun k hk ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ hnot (heq ▸ hk), Finset.mem_univ k⟩
  exact le_antisymm (herase ▸ Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hv k)
    (Finset.sum_nonneg fun k _ ↦ hv k)

/-- **Linear Description of $C_{XY}^{\le}(G)$**: for any finite index types `X, Y` and
`E : Finset (X × Y)`, `connectionPolytopeLe E` consists of all triples `(x, y, z)` in the
unit-simplex box `[0, 1]^{|X| + |Y| + 1}` with `∑ x_i = 1`, `∑ y_j = 1`, and
`x(I) + y(J) ≤ 2 - z` for every inclusion-maximal antibiclique `(I, J)`. -/
theorem connectionPolytopeLe_eq_linear (E : Finset (X × Y)) :
    connectionPolytopeLe E =
      {p | (∀ i, p.1 i ∈ Set.Icc 0 1) ∧ (∀ j, p.2.1 j ∈ Set.Icc 0 1) ∧
        p.2.2 ∈ Set.Icc 0 1 ∧ (∑ i, p.1 i = 1) ∧ (∑ j, p.2.1 j = 1) ∧
        ∀ I J, IsMaximalAntibiclique E I J →
          (∑ i ∈ I, p.1 i) + (∑ j ∈ J, p.2.1 j) ≤ 2 - p.2.2} := by
  classical
  have hconv : Convex ℝ
      {p : (X → ℝ) × (Y → ℝ) × ℝ | (∀ i, p.1 i ∈ Set.Icc 0 1) ∧ (∀ j, p.2.1 j ∈ Set.Icc 0 1) ∧
        p.2.2 ∈ Set.Icc 0 1 ∧ (∑ i, p.1 i = 1) ∧ (∑ j, p.2.1 j = 1) ∧
        ∀ I J, IsMaximalAntibiclique E I J →
          (∑ i ∈ I, p.1 i) + (∑ j ∈ J, p.2.1 j) ≤ 2 - p.2.2} := by
    rintro p ⟨hpx, hpy, hpz, hpxs, hpys, hpAB⟩ q ⟨hqx, hqy, hqz, hqxs, hqys, hqAB⟩ a b ha hb hab
    refine ⟨fun i ↦ ⟨add_nonneg (mul_nonneg ha (hpx i).1) (mul_nonneg hb (hqx i).1),
        by change a * p.1 i + b * q.1 i ≤ 1; nlinarith [(hpx i).2, (hqx i).2]⟩,
      fun j ↦ ⟨add_nonneg (mul_nonneg ha (hpy j).1) (mul_nonneg hb (hqy j).1),
        by change a * p.2.1 j + b * q.2.1 j ≤ 1; nlinarith [(hpy j).2, (hqy j).2]⟩,
      ⟨add_nonneg (mul_nonneg ha hpz.1) (mul_nonneg hb hqz.1),
        by change a * p.2.2 + b * q.2.2 ≤ 1; nlinarith [hpz.2, hqz.2]⟩,
      by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hpxs, hqxs, hab],
      by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hpys, hqys, hab],
      fun I J hmax ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        nlinarith [hpAB I J hmax, hqAB I J hmax]⟩
  apply Set.Subset.antisymm
  · refine convexHull_min (fun p ⟨hx01, hy01, hz01, hxs, hys, hzle⟩ ↦ ?_) hconv
    have h01 : ∀ r : ℝ, r ∈ ({0, 1} : Set ℝ) → r ∈ Set.Icc 0 1 := fun r hr ↦ by
      rcases Set.mem_insert_iff.mp hr with h | h
      · simp [h]
      · rw [Set.mem_singleton_iff.mp h]; simp
    have hx := fun i ↦ h01 _ (hx01 i); have hy := fun j ↦ h01 _ (hy01 j)
    refine ⟨hx, hy, h01 _ hz01, hxs, hys, fun I J hmax ↦ ?_⟩
    have hleI : ∑ i ∈ I, p.1 i ≤ 1 := hxs ▸ Finset.sum_le_univ_sum_of_nonneg fun i ↦ (hx i).1
    have hleJ : ∑ j ∈ J, p.2.1 j ≤ 1 := hys ▸ Finset.sum_le_univ_sum_of_nonneg fun j ↦ (hy j).1
    rcases Set.mem_insert_iff.mp hz01 with hz0 | hz1
    · linarith
    · rw [Set.mem_singleton_iff] at hz1
      have hne : ∃ ij ∈ E, 0 < p.1 ij.1 * p.2.1 ij.2 := by
        by_contra hall; push Not at hall
        have h1 : 1 ≤ ∑ ij ∈ E, p.1 ij.1 * p.2.1 ij.2 := hz1 ▸ hzle
        linarith [Finset.sum_nonpos hall]
      obtain ⟨⟨i₀, j₀⟩, hijE, hpos⟩ := hne
      have hxi₀ : p.1 i₀ = 1 := (Set.mem_insert_iff.mp (hx01 i₀)).resolve_left
        fun h ↦ by simp [h] at hpos
      have hyj₀ : p.2.1 j₀ = 1 := (Set.mem_insert_iff.mp (hy01 j₀)).resolve_left
        fun h ↦ by simp [h] at hpos
      rcases not_and_or.mp (fun ⟨hiI, hjJ⟩ ↦ hmax.1 i₀ hiI j₀ hjJ hijE) with hiI | hjJ
      · linarith [sum_eq_zero_of_eq_one_notMem (fun i ↦ (hx i).1) hxs hxi₀ hiI]
      · linarith [sum_eq_zero_of_eq_one_notMem (fun j ↦ (hy j).1) hys hyj₀ hjJ]
  · rintro ⟨x, y, z⟩ ⟨hx, hy, hz, hxs, hys, hAB⟩
    have hp0 := zero_mem_connectionPolytopeLe (E := E)
      (fun i ↦ (hx i).1) (fun j ↦ (hy j).1) hxs hys
    let zStar : ℝ := ∑ ij ∈ E, x ij.1 * y ij.2
    have hpStar_eq : (x, y, zStar) ∈ connectionPolytopeEq E :=
      bilinear_mem_connectionPolytopeEq (fun i ↦ (hx i).1) (fun j ↦ (hy j).1) hxs hys
    by_cases hle : z ≤ zStar
    · by_cases hzStar0 : zStar = 0
      · have hz0 : z = 0 := le_antisymm (hzStar0 ▸ hle) hz.1
        rw [hz0]; exact hp0
      · have hzStar_pos : 0 < zStar := lt_of_le_of_ne
          (Finset.sum_nonneg fun ij _ ↦ mul_nonneg (hx ij.1).1 (hy ij.2).1) (Ne.symm hzStar0)
        have hcomb := convex_connectionPolytopeLe E hp0
          (connectionPolytopeEq_subset_connectionPolytopeLe E hpStar_eq)
          (sub_nonneg.mpr ((div_le_one hzStar_pos).mpr hle))
          (div_nonneg hz.1 hzStar_pos.le) (by ring)
        have heq : (1 - z / zStar) • ((x, y, (0 : ℝ)) : (X → ℝ) × (Y → ℝ) × ℝ) +
            (z / zStar) • (x, y, zStar) = (x, y, z) :=
          Prod.ext (funext fun _ ↦ by simp; ring)
            (Prod.ext (funext fun _ ↦ by simp; ring) (by simp [div_mul_cancel₀ z hzStar0]))
        rwa [heq] at hcomb
    · push Not at hle; apply connectionPolytopeEq_subset_connectionPolytopeLe E
      rw [mem_connectionPolytopeEq_iff_maximal] at hpStar_eq ⊢
      exact ⟨hx, hy, hz, hxs, hys, fun I J hmax ↦ by linarith [hpStar_eq.2.2.2.2.2.1 I J hmax],
        hAB⟩

/-- Equivalent guarded linear description of $C_{XY}^{\le}(G)$ matching the `(16a)/(16c)` pattern
with the biclique equation restricted to `E = ∅` and `I = Finset.univ ∨ J = Finset.univ`. -/
theorem connectionPolytopeLe_eq_linear_guarded [DecidableEq X] [DecidableEq Y]
    (E : Finset (X × Y)) :
    connectionPolytopeLe E =
      {p | (∀ i, p.1 i ∈ Set.Icc 0 1) ∧ (∀ j, p.2.1 j ∈ Set.Icc 0 1) ∧
        p.2.2 ∈ Set.Icc 0 1 ∧ (∑ i, p.1 i = 1) ∧ (∑ j, p.2.1 j = 1) ∧
        (∀ I J, IsMaximalBiclique E I J → E = ∅ → (I = Finset.univ ∨ J = Finset.univ) →
          (∑ i ∈ I, p.1 i) + (∑ j ∈ J, p.2.1 j) = 1 + p.2.2) ∧
        (∀ I J, IsMaximalAntibiclique E I J →
          E ≠ (Finset.univ \ I) ×ˢ (Finset.univ \ J) →
          (∑ i ∈ I, p.1 i) + (∑ j ∈ J, p.2.1 j) ≤ 2 - p.2.2)} := by
  rw [connectionPolytopeLe_eq_linear]; ext ⟨x, y, z⟩; constructor
  · rintro ⟨hx, hy, hz, hxs, hys, hAB⟩
    have hX : Nonempty X := by by_contra h; rw [not_nonempty_iff] at h; simp at hxs
    have hY : Nonempty Y := by by_contra h; rw [not_nonempty_iff] at h; simp at hys
    refine ⟨hx, hy, hz, hxs, hys, fun I J hB hE0 hfull ↦ ?_, fun I J hmax _ ↦ hAB I J hmax⟩
    subst hE0
    have hz_le0 := hAB Finset.univ Finset.univ
      ⟨fun _ _ _ _ ↦ by simp, fun I' J' _ hsub ↦ Finset.Subset.antisymm
        (fun ⟨i, j⟩ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩) hsub⟩
    simp only [hxs, hys] at hz_le0
    have hz0 : z = 0 := le_antisymm (by linarith) hz.1
    rcases hfull with rfl | rfl
    · have hJ0 : J = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j₀ hj₀ ↦
        Finset.notMem_empty (Classical.arbitrary X, j₀)
          (hB.1 (Finset.mem_product.mpr ⟨Finset.mem_univ _, hj₀⟩))
      simp [hJ0, hxs, hz0]
    · have hI0 : I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i₀ hi₀ ↦
        Finset.notMem_empty (i₀, Classical.arbitrary Y)
          (hB.1 (Finset.mem_product.mpr ⟨hi₀, Finset.mem_univ _⟩))
      simp [hI0, hys, hz0]
  · rintro ⟨hx, hy, hz, hxs, hys, hBeq, hABieq⟩
    refine ⟨hx, hy, hz, hxs, hys,
      fun I J hmax ↦ antibiclique_le_of_guarded hx hy hz hxs hys (fun hE0 ↦ ?_) hABieq hmax⟩
    have hmax0 : IsMaximalBiclique E ∅ Finset.univ := by
      rw [hE0]; exact ⟨by simp, fun I' J' h' _ ↦ by simpa using h'⟩
    have hz0_eq := hBeq ∅ Finset.univ hmax0 hE0 (Or.inr rfl)
    simp only [Finset.sum_empty, zero_add, hys] at hz0_eq; linarith

/-- **Counterexample to Retaining Biclique Equality in $C_{XY}^{\le}(G)$**: on `X = Y = Fin 2`
with `E = Finset.univ` ($K_{2, 2}$), `(Finset.univ, Finset.univ)` is an inclusion-maximal biclique
satisfying `E = Finset.univ ×ˢ Finset.univ` (and `I = Finset.univ ∧ J = Finset.univ`), yet
`(Pi.single 0 1, Pi.single 0 1, 0) ∈ connectionPolytopeLe E` yields `1 + 1 = 2 ≠ 1 = 1 + 0`. -/
theorem counterexample_connectionPolytopeLe :
    let E : Finset (Fin 2 × Fin 2) := Finset.univ
    let p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ := (Pi.single 0 1, Pi.single 0 1, 0)
    IsMaximalBiclique E Finset.univ Finset.univ ∧
      E = (Finset.univ : Finset (Fin 2)) ×ˢ (Finset.univ : Finset (Fin 2)) ∧
      p ∈ connectionPolytopeLe E ∧
      (∑ i ∈ (Finset.univ : Finset (Fin 2)), p.1 i) +
        (∑ j ∈ (Finset.univ : Finset (Fin 2)), p.2.1 j) ≠ 1 + p.2.2 := by
  dsimp only
  refine ⟨⟨isBiclique_iff.mpr (by decide), fun I' J' _ hsub ↦ Finset.Subset.antisymm
      (fun ⟨i, j⟩ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩) hsub⟩,
    by decide, subset_convexHull ℝ _ ?_, by simp⟩
  rw [mem_connectionLeGenerators_iff]
  refine ⟨Fin.forall_fin_two.mpr ⟨by simp, by simp⟩,
    Fin.forall_fin_two.mpr ⟨by simp, by simp⟩, by simp, by simp, by simp, ?_⟩
  refine Finset.sum_nonneg fun ij _ ↦ mul_nonneg ?_ ?_
  · rcases Fin.exists_fin_two.mp ⟨ij.1, rfl⟩ with h | h <;> rw [h] <;> simp
  · rcases Fin.exists_fin_two.mp ⟨ij.2, rfl⟩ with h | h <;> rw [h] <;> simp

end ConnectionPolytopes

/-! ### Section 4.4: $Z$-Linearization Sub-Polytopes $P_{pqt}$ and $P_{pqt}^{\le}$ -/

section ZLinearization

variable {V : Type*} [Fintype V]

/-- **Loopless Symmetry Obstruction**: for any simple graph `H : SimpleGraph V`, the directed arc
set `directedEdges H` equals a Cartesian product `I ×ˢ J` if and only if both `I ×ˢ J` and
`directedEdges H` are empty. -/
theorem directedEdges_eq_product_iff_empty (H : SimpleGraph V) (I J : Finset V) :
    directedEdges H = I ×ˢ J ↔ I ×ˢ J = ∅ ∧ directedEdges H = ∅ := by
  constructor
  · intro h
    have hempty : directedEdges H = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun ⟨i, j⟩ hij ↦ ?_
      have hij_prod : (i, j) ∈ I ×ˢ J := h ▸ hij
      have hji_prod : (j, i) ∈ I ×ˢ J :=
        h ▸ mem_directedEdges_iff.mpr (mem_directedEdges_iff.mp hij).symm
      exact diag_notMem_directedEdges H i (h.symm ▸ Finset.mem_product.mpr
        ⟨(Finset.mem_product.mp hij_prod).1, (Finset.mem_product.mp hji_prod).2⟩)
    exact ⟨h.symm.trans hempty, hempty⟩
  · rintro ⟨hIJ, hE⟩; rw [hE, hIJ]

/-- Equality $Z$-linearization sub-polytope $P_{pqt}$ on hardware graph `H`, defined as
`connectionPolytopeEq (directedEdges H)`. -/
noncomputable def subPolytopeZEq (H : SimpleGraph V) : Set ((V → ℝ) × (V → ℝ) × ℝ) :=
  connectionPolytopeEq (directedEdges H)

theorem subPolytopeZEq_def (H : SimpleGraph V) :
    subPolytopeZEq H = connectionPolytopeEq (directedEdges H) := by rfl

theorem convex_subPolytopeZEq (H : SimpleGraph V) : Convex ℝ (subPolytopeZEq H) :=
  convex_connectionPolytopeEq (directedEdges H)

/-- Inequality $Z$-linearization sub-polytope $P_{pqt}^{\le}$ on hardware graph `H`, defined as
`connectionPolytopeLe (directedEdges H)`. -/
noncomputable def subPolytopeZLe (H : SimpleGraph V) : Set ((V → ℝ) × (V → ℝ) × ℝ) :=
  connectionPolytopeLe (directedEdges H)

theorem subPolytopeZLe_def (H : SimpleGraph V) :
    subPolytopeZLe H = connectionPolytopeLe (directedEdges H) := by rfl

theorem convex_subPolytopeZLe (H : SimpleGraph V) : Convex ℝ (subPolytopeZLe H) :=
  convex_connectionPolytopeLe (directedEdges H)

/-- Unconditional linear description of $P_{pqt}$ (`subPolytopeZEq H`) for every finite simple
graph `H` (including `H = ⊥`), together with `convexHull ℝ` equality. -/
theorem subPolytopeZEq_eq_linear [DecidableEq V] (H : SimpleGraph V) :
    let S : Set ((V → ℝ) × (V → ℝ) × ℝ) :=
      {p | (∀ i, p.1 i ∈ Set.Icc 0 1) ∧ (∀ j, p.2.1 j ∈ Set.Icc 0 1) ∧
        p.2.2 ∈ Set.Icc 0 1 ∧ (∑ i, p.1 i = 1) ∧ (∑ j, p.2.1 j = 1) ∧
        (∀ I J, IsMaximalBiclique (directedEdges H) I J → directedEdges H = I ×ˢ J →
          (I = Finset.univ ∨ J = Finset.univ) →
          (∑ i ∈ I, p.1 i) + (∑ j ∈ J, p.2.1 j) = 1 + p.2.2) ∧
        (∀ I J, IsMaximalBiclique (directedEdges H) I J →
          ¬ (directedEdges H = I ×ˢ J ∧ (I = Finset.univ ∨ J = Finset.univ)) →
          (∑ i ∈ I, p.1 i) + (∑ j ∈ J, p.2.1 j) ≤ 1 + p.2.2) ∧
        (∀ I J, IsMaximalAntibiclique (directedEdges H) I J →
          directedEdges H ≠ (Finset.univ \ I) ×ˢ (Finset.univ \ J) →
          (∑ i ∈ I, p.1 i) + (∑ j ∈ J, p.2.1 j) ≤ 2 - p.2.2)}
    subPolytopeZEq H = S ∧ subPolytopeZEq H = convexHull ℝ S := by
  intro S
  have heq : subPolytopeZEq H = S := connectionPolytopeEq_eq_linear (directedEdges H)
  exact ⟨heq, heq.trans ((heq ▸ convex_subPolytopeZEq H).convexHull_eq).symm⟩

/-- Unconditional linear description of $P_{pqt}^{\le}$ (`subPolytopeZLe H`) for every finite
simple graph `H` (including `H = ⊥`), showing that loopless symmetry collapses `directedEdges H =
I ×ˢ J` to `directedEdges H = ∅`, together with `convexHull ℝ` equality. -/
theorem subPolytopeZLe_eq_linear [DecidableEq V] (H : SimpleGraph V) :
    let S : Set ((V → ℝ) × (V → ℝ) × ℝ) :=
      {p | (∀ i, p.1 i ∈ Set.Icc 0 1) ∧ (∀ j, p.2.1 j ∈ Set.Icc 0 1) ∧
        p.2.2 ∈ Set.Icc 0 1 ∧ (∑ i, p.1 i = 1) ∧ (∑ j, p.2.1 j = 1) ∧
        (∀ I J, IsMaximalBiclique (directedEdges H) I J → directedEdges H = I ×ˢ J →
          (I = Finset.univ ∨ J = Finset.univ) →
          (∑ i ∈ I, p.1 i) + (∑ j ∈ J, p.2.1 j) = 1 + p.2.2) ∧
        (∀ I J, IsMaximalAntibiclique (directedEdges H) I J →
          directedEdges H ≠ (Finset.univ \ I) ×ˢ (Finset.univ \ J) →
          (∑ i ∈ I, p.1 i) + (∑ j ∈ J, p.2.1 j) ≤ 2 - p.2.2)}
    subPolytopeZLe H = S ∧ subPolytopeZLe H = convexHull ℝ S := by
  intro S
  have heq : subPolytopeZLe H = S := by
    rw [subPolytopeZLe_def, connectionPolytopeLe_eq_linear_guarded]
    ext p; simp only [S, Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
        forall₂_congr fun I J ↦ forall_congr' fun hB ↦ ?_
    have hiff : directedEdges H = ∅ ↔ directedEdges H = I ×ˢ J :=
      ⟨fun h0 ↦ by
        have hsub : I ×ˢ J ⊆ (∅ : Finset (V × V)) := h0 ▸ isBiclique_iff.mp hB.1
        rw [h0, Finset.subset_empty.mp hsub],
       fun hprod ↦ ((directedEdges_eq_product_iff_empty H I J).mp hprod).2⟩
    rw [hiff]
  exact ⟨heq, heq.trans ((heq ▸ convex_subPolytopeZLe H).convexHull_eq).symm⟩

private lemma directedEdges_ne_empty_of_ne_bot {H : SimpleGraph V} (hH : H ≠ ⊥) :
    directedEdges H ≠ ∅ := by
  intro hempty; apply hH; ext u v; simp only [SimpleGraph.bot_adj, iff_false]
  intro hadj
  exact Finset.eq_empty_iff_forall_notMem.mp hempty (u, v) (mem_directedEdges_iff.mpr hadj)

/-- For every non-edgeless simple graph `H ≠ ⊥`, `directedEdges H ≠ I ×ˢ J` for all `I, J`, so the
literal unguarded Corollary 4.2 description of `subPolytopeZEq H` holds verbatim. -/
theorem subPolytopeZEq_eq_linear_of_ne_bot [DecidableEq V] {H : SimpleGraph V} (hH : H ≠ ⊥) :
    let S : Set ((V → ℝ) × (V → ℝ) × ℝ) :=
      {p | (∀ i, p.1 i ∈ Set.Icc 0 1) ∧ (∀ j, p.2.1 j ∈ Set.Icc 0 1) ∧
        p.2.2 ∈ Set.Icc 0 1 ∧ (∑ i, p.1 i = 1) ∧ (∑ j, p.2.1 j = 1) ∧
        (∀ I J, IsMaximalBiclique (directedEdges H) I J → directedEdges H = I ×ˢ J →
          (∑ i ∈ I, p.1 i) + (∑ j ∈ J, p.2.1 j) = 1 + p.2.2) ∧
        (∀ I J, IsMaximalBiclique (directedEdges H) I J → directedEdges H ≠ I ×ˢ J →
          (∑ i ∈ I, p.1 i) + (∑ j ∈ J, p.2.1 j) ≤ 1 + p.2.2) ∧
        (∀ I J, IsMaximalAntibiclique (directedEdges H) I J →
          directedEdges H ≠ (Finset.univ \ I) ×ˢ (Finset.univ \ J) →
          (∑ i ∈ I, p.1 i) + (∑ j ∈ J, p.2.1 j) ≤ 2 - p.2.2)}
    subPolytopeZEq H = S ∧ subPolytopeZEq H = convexHull ℝ S := by
  intro S
  have hne_prod : ∀ I J : Finset V, directedEdges H ≠ I ×ˢ J := fun I J hprod ↦
    directedEdges_ne_empty_of_ne_bot hH ((directedEdges_eq_product_iff_empty H I J).mp hprod).2
  have heq : subPolytopeZEq H = S := by
    rw [(subPolytopeZEq_eq_linear H).1]; ext p; simp [S, hne_prod]
  exact ⟨heq, heq.trans ((heq ▸ convex_subPolytopeZEq H).convexHull_eq).symm⟩

/-- For every non-edgeless simple graph `H ≠ ⊥`, the literal unguarded Corollary 4.2 description of
`subPolytopeZLe H` holds verbatim. -/
theorem subPolytopeZLe_eq_linear_of_ne_bot [DecidableEq V] {H : SimpleGraph V} (hH : H ≠ ⊥) :
    let S : Set ((V → ℝ) × (V → ℝ) × ℝ) :=
      {p | (∀ i, p.1 i ∈ Set.Icc 0 1) ∧ (∀ j, p.2.1 j ∈ Set.Icc 0 1) ∧
        p.2.2 ∈ Set.Icc 0 1 ∧ (∑ i, p.1 i = 1) ∧ (∑ j, p.2.1 j = 1) ∧
        (∀ I J, IsMaximalBiclique (directedEdges H) I J → directedEdges H = I ×ˢ J →
          (∑ i ∈ I, p.1 i) + (∑ j ∈ J, p.2.1 j) = 1 + p.2.2) ∧
        (∀ I J, IsMaximalAntibiclique (directedEdges H) I J →
          directedEdges H ≠ (Finset.univ \ I) ×ˢ (Finset.univ \ J) →
          (∑ i ∈ I, p.1 i) + (∑ j ∈ J, p.2.1 j) ≤ 2 - p.2.2)}
    subPolytopeZLe H = S ∧ subPolytopeZLe H = convexHull ℝ S := by
  intro S
  have hne_prod : ∀ I J : Finset V, directedEdges H ≠ I ×ˢ J := fun I J hprod ↦
    directedEdges_ne_empty_of_ne_bot hH ((directedEdges_eq_product_iff_empty H I J).mp hprod).2
  have heq : subPolytopeZLe H = S := by
    rw [(subPolytopeZLe_eq_linear H).1]; ext p; simp [S, hne_prod]
  exact ⟨heq, heq.trans ((heq ▸ convex_subPolytopeZLe H).convexHull_eq).symm⟩

/-- Non-vacuity on `SimpleGraph.pathGraph 3`: `pathGraph 3 ≠ ⊥` and both `subPolytopeZEq` and
`subPolytopeZLe` on `pathGraph 3` contain an active edge connection point `(e_0, e_1, 1)`. -/
theorem subPolytopeZ_pathGraph_three_nonempty :
    SimpleGraph.pathGraph 3 ≠ ⊥ ∧
      (subPolytopeZEq (SimpleGraph.pathGraph 3)).Nonempty ∧
      (subPolytopeZLe (SimpleGraph.pathGraph 3)).Nonempty := by
  have hadj01 : (SimpleGraph.pathGraph 3).Adj 0 1 := SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
  have hne_bot : SimpleGraph.pathGraph 3 ≠ ⊥ := fun h ↦ by rw [h] at hadj01; exact hadj01
  let p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ := (Pi.single 0 1, Pi.single 1 1, 1)
  have hp_eq : p ∈ subPolytopeZEq (SimpleGraph.pathGraph 3) := by
    refine subset_convexHull ℝ _ ?_; rw [mem_connectionEqGenerators_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp [p],
      fun j ↦ by fin_cases j <;> simp [p], by simp [p], by simp [p], by simp [p], ?_⟩
    dsimp only [p]; rw [Finset.sum_eq_single (0, 1)]
    · simp
    · rintro ⟨i, j⟩ _ hij
      by_cases hi : i = 0
      · have hj : j ≠ 1 := fun hj ↦ hij (Prod.ext hi hj); simp [hj]
      · simp [hi]
    · intro hnot; exact False.elim (hnot (mem_directedEdges_iff.mpr hadj01))
  exact ⟨hne_bot, ⟨p, hp_eq⟩, ⟨p, connectionPolytopeEq_subset_connectionPolytopeLe _ hp_eq⟩⟩

end ZLinearization

end Papers.arxiv_2507_12199
