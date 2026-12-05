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

public import PaperLib.Optimization.IntegerProgramming.EquitableBicoloring
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity

/-!
# Partition-Bipartite Polytopes, Total Unimodularity, and RLT Linearization

This module formalizes the polyhedral and total-unimodularity results for the strengthened
Reformulation–Linearization Technique (RLT) connection model in `arXiv:2507.12199v1` under
standard Lean axioms:

- **Bipartite edge graphs and finite set partitions** (`bipartiteGraphOfEdges`,
  `IsFinsetPartition`) together with the partition-bipartite polytope
  `partitionBipartitePolytope` ($Q_{\mathcal{P}_{XY}}(G)$, Appendix B.1, Definition B.1) and its
  continuous RLT relaxation `partitionBipartiteRelaxation`.
- **Total unimodularity of the partition-incidence matrix** (`partitionIncidenceMatrix`,
  `partitionIncidenceMatrix_hasEquitableRowBicoloring`,
  `partitionIncidenceMatrix_isTotallyUnimodular`,
  `partitionIncidenceMatrix_reindex_isTotallyUnimodular`, Appendix B.1, Lemma B.3), proved via
  Ghouila–Houri equitable row bicoloring splitting on whether the bottom edge-sum row belongs to
  the selected row subset.
- **Exact linear description of $Q_{\mathcal{P}_{XY}}(G)$** (`partitionBipartitePolytope_eq_linear`,
  Appendix B.1, Theorem B.2) when neighborhoods of each shore are contained in single parts of
  the opposite partition, proved by combining RLT inequality validity on binary generators with
  column sign-scaling and Hoffman–Kruskal integer-hull exactness.
- **Exact RLT linear description of the time-expanded connection sub-polytope $P^{\le}_{pq}$**
  (`directedEdges`, `subPolytopeYLe`, `subPolytopeYLeRelaxation`, `subPolytopeYLe_eq_linear`,
  Section 4.4, Corollary 4.1) obtained by instantiating the partition-bipartite hull theorem on
  the time-expanded bipartite graph $G_{pq}$, together with concrete non-vacuity witnesses on
  `SimpleGraph.pathGraph 2`.
-/

public section

namespace Papers.arxiv_2507_12199

open Function
open scoped Matrix

/-! ### Bipartite edge graphs, finite set partitions, and Definition B.1 -/

/-- The canonical bipartite simple graph on `X ⊕ Y` induced by a finite set of cross-edges
`E : Finset (X × Y)`. -/
def bipartiteGraphOfEdges {X Y : Type*} (E : Finset (X × Y)) : SimpleGraph (X ⊕ Y) where
  Adj u v :=
    match u, v with
    | Sum.inl x, Sum.inr y => (x, y) ∈ E
    | Sum.inr y, Sum.inl x => (x, y) ∈ E
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

/-- Definitional equality for `bipartiteGraphOfEdges`. -/
theorem bipartiteGraphOfEdges_def {X Y : Type*} (E : Finset (X × Y)) :
    bipartiteGraphOfEdges E =
      { Adj := fun u v ↦
          match u, v with
          | Sum.inl x, Sum.inr y => (x, y) ∈ E
          | Sum.inr y, Sum.inl x => (x, y) ∈ E
          | Sum.inl _, Sum.inl _ => False
          | Sum.inr _, Sum.inr _ => False
        symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
        loopless := ⟨fun u h ↦ by cases u <;> exact h⟩ } := by
  rfl

/-- Adjacency from left shore `Sum.inl x` to right shore `Sum.inr y` in `bipartiteGraphOfEdges E`
holds if and only if `(x, y) ∈ E`. -/
@[simp, grind =]
theorem bipartiteGraphOfEdges_adj_inl_inr {X Y : Type*} {E : Finset (X × Y)} {x : X} {y : Y} :
    (bipartiteGraphOfEdges E).Adj (Sum.inl x) (Sum.inr y) ↔ (x, y) ∈ E := by
  rfl

/-- Adjacency from right shore `Sum.inr y` to left shore `Sum.inl x` in `bipartiteGraphOfEdges E`
holds if and only if `(x, y) ∈ E`. -/
@[simp, grind =]
theorem bipartiteGraphOfEdges_adj_inr_inl {X Y : Type*} {E : Finset (X × Y)} {y : Y} {x : X} :
    (bipartiteGraphOfEdges E).Adj (Sum.inr y) (Sum.inl x) ↔ (x, y) ∈ E := by
  rfl

/-- No two left-shore vertices are adjacent in `bipartiteGraphOfEdges E`. -/
@[simp]
theorem not_bipartiteGraphOfEdges_adj_inl_inl {X Y : Type*} (E : Finset (X × Y)) (x₁ x₂ : X) :
    ¬ (bipartiteGraphOfEdges E).Adj (Sum.inl x₁) (Sum.inl x₂) := by
  exact id

/-- No two right-shore vertices are adjacent in `bipartiteGraphOfEdges E`. -/
@[simp]
theorem not_bipartiteGraphOfEdges_adj_inr_inr {X Y : Type*} (E : Finset (X × Y)) (y₁ y₂ : Y) :
    ¬ (bipartiteGraphOfEdges E).Adj (Sum.inr y₁) (Sum.inr y₂) := by
  exact id

/-- `bipartiteGraphOfEdges E` is bipartite with respect to the canonical shores
`Set.range Sum.inl` and `Set.range Sum.inr`. -/
theorem bipartiteGraphOfEdges_isBipartiteWith {X Y : Type*} (E : Finset (X × Y)) :
    (bipartiteGraphOfEdges E).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_left.mpr fun _ ⟨_, hx⟩ ⟨_, hy⟩ ↦ Sum.inl_ne_inr (hx.trans hy.symm)
  mem_of_adj u v huv := by
    cases u with
    | inl x =>
      cases v with
      | inl _ => exact False.elim huv
      | inr y => exact Or.inl ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
    | inr y =>
      cases v with
      | inl x => exact Or.inr ⟨⟨y, rfl⟩, ⟨x, rfl⟩⟩
      | inr _ => exact False.elim huv

/-- Every graph constructed via `bipartiteGraphOfEdges E` is bipartite. -/
theorem bipartiteGraphOfEdges_isBipartite {X Y : Type*} (E : Finset (X × Y)) :
    (bipartiteGraphOfEdges E).IsBipartite :=
  (bipartiteGraphOfEdges_isBipartiteWith E).isBipartite

/-- A finite family `PX : Finset (Finset X)` is a partition of `X` if its members are pairwise
disjoint and their union covers `X`. -/
def IsFinsetPartition {X : Type*} (PX : Finset (Finset X)) : Prop :=
  (PX : Set (Finset X)).PairwiseDisjoint id ∧ ∀ x : X, ∃ I ∈ PX, x ∈ I

/-- Definitional equality for `IsFinsetPartition`. -/
theorem isFinsetPartition_def {X : Type*} (PX : Finset (Finset X)) :
    IsFinsetPartition PX =
      ((PX : Set (Finset X)).PairwiseDisjoint id ∧ ∀ x : X, ∃ I ∈ PX, x ∈ I) := by
  rfl

/-- Unfolding equivalence for `IsFinsetPartition`. -/
@[simp, grind =]
theorem isFinsetPartition_iff {X : Type*} {PX : Finset (Finset X)} :
    IsFinsetPartition PX ↔
      (PX : Set (Finset X)).PairwiseDisjoint id ∧ ∀ x : X, ∃ I ∈ PX, x ∈ I := by
  rfl

/-- `IsFinsetPartition PX` holds if and only if every element `x : X` belongs to a unique member
`I ∈ PX`. -/
theorem isFinsetPartition_iff_existsUnique {X : Type*} {PX : Finset (Finset X)} :
    IsFinsetPartition PX ↔ ∀ x : X, ∃! I, I ∈ PX ∧ x ∈ I := by
  rw [isFinsetPartition_iff]
  constructor
  · rintro ⟨hdisj, hcov⟩ x
    obtain ⟨I, hI_mem, hxI⟩ := hcov x
    refine ⟨I, ⟨hI_mem, hxI⟩, fun I' ⟨hI'_mem, hxI'⟩ ↦ ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hI'_mem hI_mem hne) hxI' hxI
  · intro huniq
    refine ⟨fun I₁ hI₁ I₂ hI₂ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_,
      fun x ↦ ?_⟩
    · exact (huniq x).unique ⟨hI₁, hx₁⟩ ⟨hI₂, hx₂⟩
    · obtain ⟨I, ⟨hI, hx⟩, _⟩ := huniq x
      exact ⟨I, hI, hx⟩

/-- Binary generator points `(x, y, z) ∈ {0, 1}^X × {0, 1}^Y × {0, 1}^E` of the
partition-bipartite polytope satisfying partwise unit sums, edge-endpoint upper bounds
`z e ≤ x e.1.1` and `z e ≤ y e.1.2`, and total edge activation `1 ≤ ∑ e, z e`. -/
def partitionBipartiteGenerators {X Y : Type*} (PX : Finset (Finset X)) (PY : Finset (Finset Y))
    (E : Finset (X × Y)) : Set ((X → ℝ) × (Y → ℝ) × (E → ℝ)) :=
  {p | (∀ i : X, p.1 i = 0 ∨ p.1 i = 1) ∧
    (∀ j : Y, p.2.1 j = 0 ∨ p.2.1 j = 1) ∧
    (∀ e : E, p.2.2 e = 0 ∨ p.2.2 e = 1) ∧
    (∀ I ∈ PX, ∑ i ∈ I, p.1 i = 1) ∧
    (∀ J ∈ PY, ∑ j ∈ J, p.2.1 j = 1) ∧
    (∀ e : E, p.2.2 e ≤ p.1 e.1.1) ∧
    (∀ e : E, p.2.2 e ≤ p.2.1 e.1.2) ∧
    1 ≤ ∑ e : E, p.2.2 e}

/-- Definitional equality for `partitionBipartiteGenerators`. -/
theorem partitionBipartiteGenerators_def {X Y : Type*} (PX : Finset (Finset X))
    (PY : Finset (Finset Y)) (E : Finset (X × Y)) :
    partitionBipartiteGenerators PX PY E =
      {p | (∀ i : X, p.1 i = 0 ∨ p.1 i = 1) ∧
        (∀ j : Y, p.2.1 j = 0 ∨ p.2.1 j = 1) ∧
        (∀ e : E, p.2.2 e = 0 ∨ p.2.2 e = 1) ∧
        (∀ I ∈ PX, ∑ i ∈ I, p.1 i = 1) ∧
        (∀ J ∈ PY, ∑ j ∈ J, p.2.1 j = 1) ∧
        (∀ e : E, p.2.2 e ≤ p.1 e.1.1) ∧
        (∀ e : E, p.2.2 e ≤ p.2.1 e.1.2) ∧
        1 ≤ ∑ e : E, p.2.2 e} := by
  rfl

/-- Membership characterization for `partitionBipartiteGenerators`. -/
@[simp, grind =]
theorem mem_partitionBipartiteGenerators_iff {X Y : Type*} {PX : Finset (Finset X)}
    {PY : Finset (Finset Y)} {E : Finset (X × Y)} {p : (X → ℝ) × (Y → ℝ) × (E → ℝ)} :
    p ∈ partitionBipartiteGenerators PX PY E ↔
      (∀ i : X, p.1 i = 0 ∨ p.1 i = 1) ∧
      (∀ j : Y, p.2.1 j = 0 ∨ p.2.1 j = 1) ∧
      (∀ e : E, p.2.2 e = 0 ∨ p.2.2 e = 1) ∧
      (∀ I ∈ PX, ∑ i ∈ I, p.1 i = 1) ∧
      (∀ J ∈ PY, ∑ j ∈ J, p.2.1 j = 1) ∧
      (∀ e : E, p.2.2 e ≤ p.1 e.1.1) ∧
      (∀ e : E, p.2.2 e ≤ p.2.1 e.1.2) ∧
      1 ≤ ∑ e : E, p.2.2 e := by
  rfl

/-- The partition-bipartite polytope $Q_{\mathcal{P}_{XY}}(G)$, defined as the real convex hull of
`partitionBipartiteGenerators PX PY E`. -/
def partitionBipartitePolytope {X Y : Type*} (PX : Finset (Finset X)) (PY : Finset (Finset Y))
    (E : Finset (X × Y)) : Set ((X → ℝ) × (Y → ℝ) × (E → ℝ)) :=
  convexHull ℝ (partitionBipartiteGenerators PX PY E)

/-- Definitional equality for `partitionBipartitePolytope`. -/
theorem partitionBipartitePolytope_def {X Y : Type*} (PX : Finset (Finset X))
    (PY : Finset (Finset Y)) (E : Finset (X × Y)) :
    partitionBipartitePolytope PX PY E = convexHull ℝ (partitionBipartiteGenerators PX PY E) := by
  rfl

/-- Membership in `partitionBipartitePolytope` unfolds to membership in the convex hull of
`partitionBipartiteGenerators`. -/
@[grind =]
theorem mem_partitionBipartitePolytope_iff {X Y : Type*} {PX : Finset (Finset X)}
    {PY : Finset (Finset Y)} {E : Finset (X × Y)} {p : (X → ℝ) × (Y → ℝ) × (E → ℝ)} :
    p ∈ partitionBipartitePolytope PX PY E ↔
      p ∈ convexHull ℝ (partitionBipartiteGenerators PX PY E) := by
  rfl

/-- The continuous RLT linear relaxation of `partitionBipartitePolytope`, consisting of triples
`(x, y, z)` in `[0, 1]^X × [0, 1]^Y × [0, 1]^E` satisfying partwise unit sums, `1 ≤ ∑ e, z e`,
and strengthened star-sum bounds `∑_{e.1 = i} z e ≤ x i` and `∑_{e.2 = j} z e ≤ y j`. -/
def partitionBipartiteRelaxation {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (PX : Finset (Finset X)) (PY : Finset (Finset Y)) (E : Finset (X × Y)) :
    Set ((X → ℝ) × (Y → ℝ) × (E → ℝ)) :=
  {p | (∀ i : X, 0 ≤ p.1 i ∧ p.1 i ≤ 1) ∧
    (∀ j : Y, 0 ≤ p.2.1 j ∧ p.2.1 j ≤ 1) ∧
    (∀ e : E, 0 ≤ p.2.2 e ∧ p.2.2 e ≤ 1) ∧
    (∀ I ∈ PX, ∑ i ∈ I, p.1 i = 1) ∧
    (∀ J ∈ PY, ∑ j ∈ J, p.2.1 j = 1) ∧
    1 ≤ ∑ e : E, p.2.2 e ∧
    (∀ i : X, (∑ e ∈ Finset.univ.filter (fun e : E ↦ e.1.1 = i), p.2.2 e) ≤ p.1 i) ∧
    (∀ j : Y, (∑ e ∈ Finset.univ.filter (fun e : E ↦ e.1.2 = j), p.2.2 e) ≤ p.2.1 j)}

/-- Definitional equality for `partitionBipartiteRelaxation`. -/
theorem partitionBipartiteRelaxation_def {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (PX : Finset (Finset X)) (PY : Finset (Finset Y)) (E : Finset (X × Y)) :
    partitionBipartiteRelaxation PX PY E =
      {p | (∀ i : X, 0 ≤ p.1 i ∧ p.1 i ≤ 1) ∧
        (∀ j : Y, 0 ≤ p.2.1 j ∧ p.2.1 j ≤ 1) ∧
        (∀ e : E, 0 ≤ p.2.2 e ∧ p.2.2 e ≤ 1) ∧
        (∀ I ∈ PX, ∑ i ∈ I, p.1 i = 1) ∧
        (∀ J ∈ PY, ∑ j ∈ J, p.2.1 j = 1) ∧
        1 ≤ ∑ e : E, p.2.2 e ∧
        (∀ i : X, (∑ e ∈ Finset.univ.filter (fun e : E ↦ e.1.1 = i), p.2.2 e) ≤ p.1 i) ∧
        (∀ j : Y, (∑ e ∈ Finset.univ.filter (fun e : E ↦ e.1.2 = j), p.2.2 e) ≤ p.2.1 j)} := by
  rfl

/-- Membership characterization for `partitionBipartiteRelaxation`. -/
@[simp, grind =]
theorem mem_partitionBipartiteRelaxation_iff {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {PX : Finset (Finset X)} {PY : Finset (Finset Y)} {E : Finset (X × Y)}
    {p : (X → ℝ) × (Y → ℝ) × (E → ℝ)} :
    p ∈ partitionBipartiteRelaxation PX PY E ↔
      (∀ i : X, 0 ≤ p.1 i ∧ p.1 i ≤ 1) ∧
      (∀ j : Y, 0 ≤ p.2.1 j ∧ p.2.1 j ≤ 1) ∧
      (∀ e : E, 0 ≤ p.2.2 e ∧ p.2.2 e ≤ 1) ∧
      (∀ I ∈ PX, ∑ i ∈ I, p.1 i = 1) ∧
      (∀ J ∈ PY, ∑ j ∈ J, p.2.1 j = 1) ∧
      1 ≤ ∑ e : E, p.2.2 e ∧
      (∀ i : X, (∑ e ∈ Finset.univ.filter (fun e : E ↦ e.1.1 = i), p.2.2 e) ≤ p.1 i) ∧
      (∀ j : Y, (∑ e ∈ Finset.univ.filter (fun e : E ↦ e.1.2 = j), p.2.2 e) ≤ p.2.1 j) := by
  rfl

/-- `partitionBipartiteRelaxation PX PY E` is convex. -/
theorem convex_partitionBipartiteRelaxation {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (PX : Finset (Finset X)) (PY : Finset (Finset Y)) (E : Finset (X × Y)) :
    Convex ℝ (partitionBipartiteRelaxation PX PY E) := by
  intro p hp q hq a b ha hb hab
  rw [mem_partitionBipartiteRelaxation_iff] at hp hq ⊢
  rcases hp with ⟨hpx, hpy, hpz, hpI, hpJ, hpe, hpsx, hpsy⟩
  rcases hq with ⟨hqx, hqy, hqz, hqI, hqJ, hqe, hqsx, hqsy⟩
  refine ⟨fun i ↦ ⟨?_, ?_⟩, fun j ↦ ⟨?_, ?_⟩, fun e ↦ ⟨?_, ?_⟩,
    fun I hI ↦ ?_, fun J hJ ↦ ?_, ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · exact add_nonneg (mul_nonneg ha (hpx i).1) (mul_nonneg hb (hqx i).1)
  · calc a * p.1 i + b * q.1 i ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hpx i).2 ha)
            (mul_le_mul_of_nonneg_left (hqx i).2 hb)
      _ = 1 := by linarith
  · exact add_nonneg (mul_nonneg ha (hpy j).1) (mul_nonneg hb (hqy j).1)
  · calc a * p.2.1 j + b * q.2.1 j ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hpy j).2 ha)
            (mul_le_mul_of_nonneg_left (hqy j).2 hb)
      _ = 1 := by linarith
  · exact add_nonneg (mul_nonneg ha (hpz e).1) (mul_nonneg hb (hqz e).1)
  · calc a * p.2.2 e + b * q.2.2 e ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hpz e).2 ha)
            (mul_le_mul_of_nonneg_left (hqz e).2 hb)
      _ = 1 := by linarith
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hpI I hI, hqI I hI]
    linarith
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hpJ J hJ, hqJ J hJ]
    linarith
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    calc (1 : ℝ) = a * 1 + b * 1 := by linarith
      _ ≤ a * (∑ e : E, p.2.2 e) + b * (∑ e : E, q.2.2 e) :=
          add_le_add (mul_le_mul_of_nonneg_left hpe ha) (mul_le_mul_of_nonneg_left hqe hb)
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (hpsx i) ha)
      (mul_le_mul_of_nonneg_left (hqsx i) hb)
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (hpsy j) ha)
      (mul_le_mul_of_nonneg_left (hqsy j) hb)

/-! ### Lemma B.3: Partition-incidence block matrix and total unimodularity -/

/-- The integer block matrix $M$ associated with subset families `Xi : Fin k → Finset X` and
`Yj : Fin l → Finset Y` and bipartite edge set `E : Finset (X × Y)`, stacking indicator rows of
`Xi` and `Yj`, the center identity-and-incidence block `(I, I(G))`, and the bottom edge-sum row
`(0, 1_Eᵀ)`. -/
def partitionIncidenceMatrix {X Y : Type*} [DecidableEq X] [DecidableEq Y] {k l : ℕ}
    (Xi : Fin k → Finset X) (Yj : Fin l → Finset Y) (E : Finset (X × Y)) :
    Matrix (((Fin k ⊕ Fin l) ⊕ (X ⊕ Y)) ⊕ Unit) ((X ⊕ Y) ⊕ E) ℤ :=
  Matrix.of fun row col ↦
    match row, col with
    | Sum.inl (Sum.inl (Sum.inl r)), Sum.inl (Sum.inl x) => if x ∈ Xi r then 1 else 0
    | Sum.inl (Sum.inl (Sum.inl _)), Sum.inl (Sum.inr _) => 0
    | Sum.inl (Sum.inl (Sum.inl _)), Sum.inr _ => 0
    | Sum.inl (Sum.inl (Sum.inr _)), Sum.inl (Sum.inl _) => 0
    | Sum.inl (Sum.inl (Sum.inr s)), Sum.inl (Sum.inr y) => if y ∈ Yj s then 1 else 0
    | Sum.inl (Sum.inl (Sum.inr _)), Sum.inr _ => 0
    | Sum.inl (Sum.inr v), Sum.inl v' => if v' = v then 1 else 0
    | Sum.inl (Sum.inr v), Sum.inr e =>
        if v = Sum.inl e.1.1 ∨ v = Sum.inr e.1.2 then 1 else 0
    | Sum.inr (), Sum.inl _ => 0
    | Sum.inr (), Sum.inr _ => 1

/-- Definitional equality for `partitionIncidenceMatrix`. -/
theorem partitionIncidenceMatrix_def {X Y : Type*} [DecidableEq X] [DecidableEq Y] {k l : ℕ}
    (Xi : Fin k → Finset X) (Yj : Fin l → Finset Y) (E : Finset (X × Y)) :
    partitionIncidenceMatrix Xi Yj E =
      Matrix.of fun row col ↦
        match row, col with
        | Sum.inl (Sum.inl (Sum.inl r)), Sum.inl (Sum.inl x) => if x ∈ Xi r then 1 else 0
        | Sum.inl (Sum.inl (Sum.inl _)), Sum.inl (Sum.inr _) => 0
        | Sum.inl (Sum.inl (Sum.inl _)), Sum.inr _ => 0
        | Sum.inl (Sum.inl (Sum.inr _)), Sum.inl (Sum.inl _) => 0
        | Sum.inl (Sum.inl (Sum.inr s)), Sum.inl (Sum.inr y) => if y ∈ Yj s then 1 else 0
        | Sum.inl (Sum.inl (Sum.inr _)), Sum.inr _ => 0
        | Sum.inl (Sum.inr v), Sum.inl v' => if v' = v then 1 else 0
        | Sum.inl (Sum.inr v), Sum.inr e =>
            if v = Sum.inl e.1.1 ∨ v = Sum.inr e.1.2 then 1 else 0
        | Sum.inr (), Sum.inl _ => 0
        | Sum.inr (), Sum.inr _ => 1 := by
  rfl

/-- Entry of `partitionIncidenceMatrix` on an upper `X`-subset row and an `X`-column. -/
@[simp, grind =]
theorem partitionIncidenceMatrix_ux_inl_inl {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {k l : ℕ} (Xi : Fin k → Finset X) (Yj : Fin l → Finset Y) (E : Finset (X × Y))
    (r : Fin k) (x : X) :
    partitionIncidenceMatrix Xi Yj E (Sum.inl (Sum.inl (Sum.inl r))) (Sum.inl (Sum.inl x)) =
      if x ∈ Xi r then 1 else 0 := by
  rfl

/-- Entry of `partitionIncidenceMatrix` on an upper `X`-subset row and a `Y`-column. -/
@[simp, grind =]
theorem partitionIncidenceMatrix_ux_inl_inr {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {k l : ℕ} (Xi : Fin k → Finset X) (Yj : Fin l → Finset Y) (E : Finset (X × Y))
    (r : Fin k) (y : Y) :
    partitionIncidenceMatrix Xi Yj E (Sum.inl (Sum.inl (Sum.inl r))) (Sum.inl (Sum.inr y)) = 0 := by
  rfl

/-- Entry of `partitionIncidenceMatrix` on an upper `X`-subset row and an edge column. -/
@[simp, grind =]
theorem partitionIncidenceMatrix_ux_inr {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {k l : ℕ} (Xi : Fin k → Finset X) (Yj : Fin l → Finset Y) (E : Finset (X × Y))
    (r : Fin k) (e : E) :
    partitionIncidenceMatrix Xi Yj E (Sum.inl (Sum.inl (Sum.inl r))) (Sum.inr e) = 0 := by
  rfl

/-- Entry of `partitionIncidenceMatrix` on an upper `Y`-subset row and an `X`-column. -/
@[simp, grind =]
theorem partitionIncidenceMatrix_uy_inl_inl {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {k l : ℕ} (Xi : Fin k → Finset X) (Yj : Fin l → Finset Y) (E : Finset (X × Y))
    (s : Fin l) (x : X) :
    partitionIncidenceMatrix Xi Yj E (Sum.inl (Sum.inl (Sum.inr s))) (Sum.inl (Sum.inl x)) = 0 := by
  rfl

/-- Entry of `partitionIncidenceMatrix` on an upper `Y`-subset row and a `Y`-column. -/
@[simp, grind =]
theorem partitionIncidenceMatrix_uy_inl_inr {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {k l : ℕ} (Xi : Fin k → Finset X) (Yj : Fin l → Finset Y) (E : Finset (X × Y))
    (s : Fin l) (y : Y) :
    partitionIncidenceMatrix Xi Yj E (Sum.inl (Sum.inl (Sum.inr s))) (Sum.inl (Sum.inr y)) =
      if y ∈ Yj s then 1 else 0 := by
  rfl

/-- Entry of `partitionIncidenceMatrix` on an upper `Y`-subset row and an edge column. -/
@[simp, grind =]
theorem partitionIncidenceMatrix_uy_inr {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {k l : ℕ} (Xi : Fin k → Finset X) (Yj : Fin l → Finset Y) (E : Finset (X × Y))
    (s : Fin l) (e : E) :
    partitionIncidenceMatrix Xi Yj E (Sum.inl (Sum.inl (Sum.inr s))) (Sum.inr e) = 0 := by
  rfl

/-- Entry of `partitionIncidenceMatrix` on a center vertex row and a vertex column. -/
@[simp, grind =]
theorem partitionIncidenceMatrix_center_inl {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {k l : ℕ} (Xi : Fin k → Finset X) (Yj : Fin l → Finset Y) (E : Finset (X × Y))
    (v v' : X ⊕ Y) :
    partitionIncidenceMatrix Xi Yj E (Sum.inl (Sum.inr v)) (Sum.inl v') =
      if v' = v then 1 else 0 := by
  rfl

/-- Entry of `partitionIncidenceMatrix` on a center vertex row and an edge column. -/
@[simp, grind =]
theorem partitionIncidenceMatrix_center_inr {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {k l : ℕ} (Xi : Fin k → Finset X) (Yj : Fin l → Finset Y) (E : Finset (X × Y))
    (v : X ⊕ Y) (e : E) :
    partitionIncidenceMatrix Xi Yj E (Sum.inl (Sum.inr v)) (Sum.inr e) =
      if v = Sum.inl e.1.1 ∨ v = Sum.inr e.1.2 then 1 else 0 := by
  rfl

/-- Entry of `partitionIncidenceMatrix` on the bottom row and a vertex column. -/
@[simp, grind =]
theorem partitionIncidenceMatrix_bottom_inl {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {k l : ℕ} (Xi : Fin k → Finset X) (Yj : Fin l → Finset Y) (E : Finset (X × Y))
    (v : X ⊕ Y) :
    partitionIncidenceMatrix Xi Yj E (Sum.inr ()) (Sum.inl v) = 0 := by
  rfl

/-- Entry of `partitionIncidenceMatrix` on the bottom row and an edge column. -/
@[simp, grind =]
theorem partitionIncidenceMatrix_bottom_inr {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {k l : ℕ} (Xi : Fin k → Finset X) (Yj : Fin l → Finset Y) (E : Finset (X × Y))
    (e : E) :
    partitionIncidenceMatrix Xi Yj E (Sum.inr ()) (Sum.inr e) = 1 := by
  rfl

/-- Signed column-sum evaluation on an `X`-column of `partitionIncidenceMatrix` for a pairwise
disjoint family `Xi`. -/
private lemma abs_sum_col_inl_inl_le_one {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {k l : ℕ} {Xi : Fin k → Finset X} (hXi : Pairwise (Disjoint on Xi))
    (Yj : Fin l → Finset Y) (E : Finset (X × Y))
    (I : Finset (((Fin k ⊕ Fin l) ⊕ (X ⊕ Y)) ⊕ Unit))
    (σ : (((Fin k ⊕ Fin l) ⊕ (X ⊕ Y)) ⊕ Unit) → ℤ)
    (cu cc : ℤ) (hcu_cc : cu + cc = 0 ∧ |cu| = 1 ∧ |cc| = 1)
    (hσ_u : ∀ r : Fin k, σ (Sum.inl (Sum.inl (Sum.inl r))) = cu)
    (hσ_c : ∀ x : X, σ (Sum.inl (Sum.inr (Sum.inl x))) = cc) (x : X) :
    |∑ i ∈ I, σ i * partitionIncidenceMatrix Xi Yj E i (Sum.inl (Sum.inl x))| ≤ 1 := by
  classical
  let U : Finset (((Fin k ⊕ Fin l) ⊕ (X ⊕ Y)) ⊕ Unit) :=
    I.filter fun i ↦ ∃ r : Fin k, i = Sum.inl (Sum.inl (Sum.inl r)) ∧ x ∈ Xi r
  let ic : ((Fin k ⊕ Fin l) ⊕ (X ⊕ Y)) ⊕ Unit := Sum.inl (Sum.inr (Sum.inl x))
  let C : Finset (((Fin k ⊕ Fin l) ⊕ (X ⊕ Y)) ⊕ Unit) := if ic ∈ I then {ic} else ∅
  have hUC_disj : Disjoint U C := by
    refine Finset.disjoint_left.mpr fun i hiU hiC ↦ ?_
    obtain ⟨_, ⟨r, rfl, _⟩⟩ := Finset.mem_filter.mp hiU
    by_cases hic : ic ∈ I <;> simp [C, ic, hic] at hiC
  have hUC_sub : U ∪ C ⊆ I := by
    intro i hi
    rcases Finset.mem_union.mp hi with hiU | hiC
    · exact (Finset.mem_filter.mp hiU).1
    · by_cases hic : ic ∈ I
      · simp only [C, hic, ↓reduceIte, Finset.mem_singleton] at hiC
        exact hiC ▸ hic
      · simp [C, hic] at hiC
  have hzero : ∀ i ∈ I, i ∉ U ∪ C →
      σ i * partitionIncidenceMatrix Xi Yj E i (Sum.inl (Sum.inl x)) = 0 := by
    intro i hiI hiUC
    rcases i with ((r | s) | (x' | y')) | u
    · have hnotx : x ∉ Xi r := fun hx ↦
        hiUC (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiI, r, rfl, hx⟩))
      simp [hnotx]
    · simp
    · have hne : x ≠ x' := by
        intro hxx'
        subst hxx'
        exact hiUC (Finset.mem_union_right _ (by simp [C, ic, hiI]))
      simp [hne]
    · simp
    · cases u; simp
  rw [← Finset.sum_subset hUC_sub hzero, Finset.sum_union hUC_disj]
  have hU_card : U.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ ?_
    obtain ⟨_, r₁, rfl, hx₁⟩ := Finset.mem_filter.mp hi₁
    obtain ⟨_, r₂, rfl, hx₂⟩ := Finset.mem_filter.mp hi₂
    by_contra hne
    have hr : r₁ ≠ r₂ := fun h ↦ hne (by simp [h])
    exact Finset.disjoint_left.mp (hXi hr) hx₁ hx₂
  have hU_sum : (∑ i ∈ U, σ i * partitionIncidenceMatrix Xi Yj E i (Sum.inl (Sum.inl x))) =
      (U.card : ℤ) * cu := by
    have hcongr : ∀ i ∈ U,
        σ i * partitionIncidenceMatrix Xi Yj E i (Sum.inl (Sum.inl x)) = cu := by
      intro i hiU
      obtain ⟨_, r, rfl, hx⟩ := Finset.mem_filter.mp hiU
      simp [hx, hσ_u r]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hC_sum : (∑ i ∈ C, σ i * partitionIncidenceMatrix Xi Yj E i (Sum.inl (Sum.inl x))) =
      if ic ∈ I then cc else 0 := by
    by_cases hic : ic ∈ I <;> simp [C, ic, hic, hσ_c x]
  rw [hU_sum, hC_sum, abs_le]
  have hcu : cu = 1 ∨ cu = -1 := by
    have h := hcu_cc.2.1; rw [abs_eq (by norm_num)] at h; exact h
  have hcc : cc = -cu := by omega
  have hU01 : (U.card : ℤ) = 0 ∨ (U.card : ℤ) = 1 := by omega
  rw [hcc]
  rcases hcu with rfl | rfl <;> rcases hU01 with h0 | h1
  · rw [h0]; split_ifs <;> omega
  · rw [h1]; split_ifs <;> omega
  · rw [h0]; split_ifs <;> omega
  · rw [h1]; split_ifs <;> omega

/-- Signed column-sum evaluation on a `Y`-column of `partitionIncidenceMatrix` for a pairwise
disjoint family `Yj`. -/
private lemma abs_sum_col_inl_inr_le_one {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {k l : ℕ} (Xi : Fin k → Finset X) {Yj : Fin l → Finset Y} (hYj : Pairwise (Disjoint on Yj))
    (E : Finset (X × Y)) (I : Finset (((Fin k ⊕ Fin l) ⊕ (X ⊕ Y)) ⊕ Unit))
    (σ : (((Fin k ⊕ Fin l) ⊕ (X ⊕ Y)) ⊕ Unit) → ℤ)
    (cu cc : ℤ) (hcu_cc : cu + cc = 0 ∧ |cu| = 1 ∧ |cc| = 1)
    (hσ_u : ∀ s : Fin l, σ (Sum.inl (Sum.inl (Sum.inr s))) = cu)
    (hσ_c : ∀ y : Y, σ (Sum.inl (Sum.inr (Sum.inr y))) = cc) (y : Y) :
    |∑ i ∈ I, σ i * partitionIncidenceMatrix Xi Yj E i (Sum.inl (Sum.inr y))| ≤ 1 := by
  classical
  let U : Finset (((Fin k ⊕ Fin l) ⊕ (X ⊕ Y)) ⊕ Unit) :=
    I.filter fun i ↦ ∃ s : Fin l, i = Sum.inl (Sum.inl (Sum.inr s)) ∧ y ∈ Yj s
  let ic : ((Fin k ⊕ Fin l) ⊕ (X ⊕ Y)) ⊕ Unit := Sum.inl (Sum.inr (Sum.inr y))
  let C : Finset (((Fin k ⊕ Fin l) ⊕ (X ⊕ Y)) ⊕ Unit) := if ic ∈ I then {ic} else ∅
  have hUC_disj : Disjoint U C := by
    refine Finset.disjoint_left.mpr fun i hiU hiC ↦ ?_
    obtain ⟨_, ⟨s, rfl, _⟩⟩ := Finset.mem_filter.mp hiU
    by_cases hic : ic ∈ I <;> simp [C, ic, hic] at hiC
  have hUC_sub : U ∪ C ⊆ I := by
    intro i hi
    rcases Finset.mem_union.mp hi with hiU | hiC
    · exact (Finset.mem_filter.mp hiU).1
    · by_cases hic : ic ∈ I
      · simp only [C, hic, ↓reduceIte, Finset.mem_singleton] at hiC
        exact hiC ▸ hic
      · simp [C, hic] at hiC
  have hzero : ∀ i ∈ I, i ∉ U ∪ C →
      σ i * partitionIncidenceMatrix Xi Yj E i (Sum.inl (Sum.inr y)) = 0 := by
    intro i hiI hiUC
    rcases i with ((r | s) | (x' | y')) | u
    · simp
    · have hnoty : y ∉ Yj s := fun hy ↦
        hiUC (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiI, s, rfl, hy⟩))
      simp [hnoty]
    · simp
    · have hne : y ≠ y' := by
        intro hyy'
        subst hyy'
        exact hiUC (Finset.mem_union_right _ (by simp [C, ic, hiI]))
      simp [hne]
    · cases u; simp
  rw [← Finset.sum_subset hUC_sub hzero, Finset.sum_union hUC_disj]
  have hU_card : U.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ ?_
    obtain ⟨_, s₁, rfl, hy₁⟩ := Finset.mem_filter.mp hi₁
    obtain ⟨_, s₂, rfl, hy₂⟩ := Finset.mem_filter.mp hi₂
    by_contra hne
    have hs : s₁ ≠ s₂ := fun h ↦ hne (by simp [h])
    exact Finset.disjoint_left.mp (hYj hs) hy₁ hy₂
  have hU_sum : (∑ i ∈ U, σ i * partitionIncidenceMatrix Xi Yj E i (Sum.inl (Sum.inr y))) =
      (U.card : ℤ) * cu := by
    have hcongr : ∀ i ∈ U,
        σ i * partitionIncidenceMatrix Xi Yj E i (Sum.inl (Sum.inr y)) = cu := by
      intro i hiU
      obtain ⟨_, s, rfl, hy⟩ := Finset.mem_filter.mp hiU
      simp [hy, hσ_u s]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hC_sum : (∑ i ∈ C, σ i * partitionIncidenceMatrix Xi Yj E i (Sum.inl (Sum.inr y))) =
      if ic ∈ I then cc else 0 := by
    by_cases hic : ic ∈ I <;> simp [C, ic, hic, hσ_c y]
  rw [hU_sum, hC_sum, abs_le]
  have hcu : cu = 1 ∨ cu = -1 := by
    have h := hcu_cc.2.1; rw [abs_eq (by norm_num)] at h; exact h
  have hcc : cc = -cu := by omega
  have hU01 : (U.card : ℤ) = 0 ∨ (U.card : ℤ) = 1 := by omega
  rw [hcc]
  rcases hcu with rfl | rfl <;> rcases hU01 with h0 | h1
  · rw [h0]; split_ifs <;> omega
  · rw [h1]; split_ifs <;> omega
  · rw [h0]; split_ifs <;> omega
  · rw [h1]; split_ifs <;> omega

/-- Signed column-sum evaluation on an edge column `Sum.inr e` of `partitionIncidenceMatrix`. -/
private lemma sum_col_inr_eq {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {k l : ℕ} (Xi : Fin k → Finset X) (Yj : Fin l → Finset Y) (E : Finset (X × Y))
    (I : Finset (((Fin k ⊕ Fin l) ⊕ (X ⊕ Y)) ⊕ Unit))
    (σ : (((Fin k ⊕ Fin l) ⊕ (X ⊕ Y)) ⊕ Unit) → ℤ) (e : E) :
    (∑ i ∈ I, σ i * partitionIncidenceMatrix Xi Yj E i (Sum.inr e)) =
      (if Sum.inl (Sum.inr (Sum.inl e.1.1)) ∈ I then
        σ (Sum.inl (Sum.inr (Sum.inl e.1.1))) else 0) +
      (if Sum.inl (Sum.inr (Sum.inr e.1.2)) ∈ I then
        σ (Sum.inl (Sum.inr (Sum.inr e.1.2))) else 0) +
      (if Sum.inr () ∈ I then σ (Sum.inr ()) else 0) := by
  classical
  let r₁ : ((Fin k ⊕ Fin l) ⊕ (X ⊕ Y)) ⊕ Unit := Sum.inl (Sum.inr (Sum.inl e.1.1))
  let r₂ : ((Fin k ⊕ Fin l) ⊕ (X ⊕ Y)) ⊕ Unit := Sum.inl (Sum.inr (Sum.inr e.1.2))
  let r₃ : ((Fin k ⊕ Fin l) ⊕ (X ⊕ Y)) ⊕ Unit := Sum.inr ()
  let S : Finset (((Fin k ⊕ Fin l) ⊕ (X ⊕ Y)) ⊕ Unit) := {r₁, r₂, r₃}
  have hr1_not : r₁ ∉ ({r₂, r₃} : Finset (((Fin k ⊕ Fin l) ⊕ (X ⊕ Y)) ⊕ Unit)) := by
    simp [r₁, r₂, r₃]
  have hr2_ne : r₂ ≠ r₃ := by simp [r₂, r₃]
  have hsub : I ∩ S ⊆ I := Finset.inter_subset_left
  have hzero : ∀ i ∈ I, i ∉ I ∩ S →
      σ i * partitionIncidenceMatrix Xi Yj E i (Sum.inr e) = 0 := by
    intro i hiI hiIS
    have hiS : i ∉ S := fun h ↦ hiIS (Finset.mem_inter.mpr ⟨hiI, h⟩)
    rcases i with ((r | s) | (x' | y')) | ⟨⟩
    · simp
    · simp
    · have hne : x' ≠ e.1.1 := fun h ↦ hiS (by subst h; simp [S, r₁])
      simp [hne]
    · have hne : y' ≠ e.1.2 := fun h ↦ hiS (by subst h; simp [S, r₂])
      simp [hne]
    · exact False.elim (hiS (by simp [S, r₃]))
  rw [← Finset.sum_subset hsub hzero, Finset.inter_comm]
  have hIS : (∑ i ∈ S ∩ I, σ i * partitionIncidenceMatrix Xi Yj E i (Sum.inr e)) =
      ∑ i ∈ S, if i ∈ I then σ i * partitionIncidenceMatrix Xi Yj E i (Sum.inr e) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp
  rw [hIS]
  change (∑ i ∈ insert r₁ (insert r₂ {r₃}),
      if i ∈ I then σ i * partitionIncidenceMatrix Xi Yj E i (Sum.inr e) else 0) = _
  rw [Finset.sum_insert hr1_not, Finset.sum_insert (Finset.notMem_singleton.mpr hr2_ne),
    Finset.sum_singleton]
  simp [r₁, r₂, r₃, add_assoc]

/-- Every finite row subset `I` of `partitionIncidenceMatrix Xi Yj E` admits an equitable row
bicoloring when `Xi` and `Yj` are pairwise disjoint families. -/
theorem partitionIncidenceMatrix_hasEquitableRowBicoloring {X Y : Type*}
    [DecidableEq X] [DecidableEq Y] {k l : ℕ}
    {Xi : Fin k → Finset X} {Yj : Fin l → Finset Y}
    (hXi : Pairwise (Disjoint on Xi)) (hYj : Pairwise (Disjoint on Yj))
    (E : Finset (X × Y)) (I : Finset (((Fin k ⊕ Fin l) ⊕ (X ⊕ Y)) ⊕ Unit)) :
    (partitionIncidenceMatrix Xi Yj E).HasEquitableRowBicoloringOn I := by
  rw [Matrix.hasEquitableRowBicoloringOn_iff_exists_signing_on]
  by_cases hL : (Sum.inr () : ((Fin k ⊕ Fin l) ⊕ (X ⊕ Y)) ⊕ Unit) ∈ I
  · -- Case 2: bottom row belongs to `I`; color center rows `+1` and upper/bottom rows `-1`.
    let σ₂ : (((Fin k ⊕ Fin l) ⊕ (X ⊕ Y)) ⊕ Unit) → ℤ := fun row ↦
      match row with
      | Sum.inl (Sum.inl _) => -1
      | Sum.inl (Sum.inr _) => 1
      | Sum.inr () => -1
    refine ⟨σ₂, fun i _ ↦ by rcases i with ((_ | _) | _) | ⟨⟩ <;> simp [σ₂], fun col ↦ ?_⟩
    rcases col with (x | y) | e
    · exact abs_sum_col_inl_inl_le_one hXi Yj E I σ₂ (-1) 1 (by simp)
        (fun _ ↦ rfl) (fun _ ↦ rfl) x
    · exact abs_sum_col_inl_inr_le_one Xi hYj E I σ₂ (-1) 1 (by simp)
        (fun _ ↦ rfl) (fun _ ↦ rfl) y
    · rw [sum_col_inr_eq, abs_le]
      simp only [σ₂, hL, ↓reduceIte]
      split_ifs <;> omega
  · -- Case 1: bottom row is outside `I`; extend the bipartite incidence signing.
    let σ₁ : (((Fin k ⊕ Fin l) ⊕ (X ⊕ Y)) ⊕ Unit) → ℤ := fun row ↦
      match row with
      | Sum.inl (Sum.inl (Sum.inl _)) => 1
      | Sum.inl (Sum.inl (Sum.inr _)) => -1
      | Sum.inl (Sum.inr (Sum.inl _)) => -1
      | Sum.inl (Sum.inr (Sum.inr _)) => 1
      | Sum.inr () => 1
    refine ⟨σ₁, fun i _ ↦ by rcases i with ((_ | _) | (_ | _)) | ⟨⟩ <;> simp [σ₁], fun col ↦ ?_⟩
    rcases col with (x | y) | e
    · exact abs_sum_col_inl_inl_le_one hXi Yj E I σ₁ 1 (-1) (by simp)
        (fun _ ↦ rfl) (fun _ ↦ rfl) x
    · exact abs_sum_col_inl_inr_le_one Xi hYj E I σ₁ (-1) 1 (by simp)
        (fun _ ↦ rfl) (fun _ ↦ rfl) y
    · rw [sum_col_inr_eq, abs_le]
      simp only [σ₁, hL, ↓reduceIte]
      split_ifs <;> omega

/-- For pairwise disjoint subset families `Xi` of `X` and `Yj` of `Y` and any bipartite edge set
`E : Finset (X × Y)`, `partitionIncidenceMatrix Xi Yj E` is totally unimodular. -/
theorem partitionIncidenceMatrix_isTotallyUnimodular {X Y : Type*}
    [DecidableEq X] [DecidableEq Y] {k l : ℕ}
    {Xi : Fin k → Finset X} {Yj : Fin l → Finset Y}
    (hXi : Pairwise (Disjoint on Xi)) (hYj : Pairwise (Disjoint on Yj))
    (E : Finset (X × Y)) :
    (partitionIncidenceMatrix Xi Yj E).IsTotallyUnimodular :=
  Matrix.isTotallyUnimodular_of_forall_hasEquitableRowBicoloringOn
    (partitionIncidenceMatrix_hasEquitableRowBicoloring hXi hYj E)

/-- Reindexing `partitionIncidenceMatrix Xi Yj E` along any row equivalence `em` and any column
bijection `m : (X ⊕ Y) ⊕ E ≃ Fin (Fintype.card X + Fintype.card Y + E.card)` preserves total
unimodularity. -/
theorem partitionIncidenceMatrix_reindex_isTotallyUnimodular {X Y R' : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {k l : ℕ}
    {Xi : Fin k → Finset X} {Yj : Fin l → Finset Y}
    (hXi : Pairwise (Disjoint on Xi)) (hYj : Pairwise (Disjoint on Yj))
    (E : Finset (X × Y))
    (em : (((Fin k ⊕ Fin l) ⊕ (X ⊕ Y)) ⊕ Unit) ≃ R')
    (m : ((X ⊕ Y) ⊕ E) ≃ Fin (Fintype.card X + Fintype.card Y + E.card)) :
    ((partitionIncidenceMatrix Xi Yj E).reindex em m).IsTotallyUnimodular :=
  (Matrix.reindex_isTotallyUnimodular _ em m).mpr
    (partitionIncidenceMatrix_isTotallyUnimodular hXi hYj E)

/-- Reindexing the columns of `partitionIncidenceMatrix Xi Yj E` along any bijection
`m : (X ⊕ Y) ⊕ E ≃ Fin (Fintype.card X + Fintype.card Y + E.card)` preserves total
unimodularity. -/
theorem partitionIncidenceMatrix_reindex_cols_isTotallyUnimodular {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {k l : ℕ}
    {Xi : Fin k → Finset X} {Yj : Fin l → Finset Y}
    (hXi : Pairwise (Disjoint on Xi)) (hYj : Pairwise (Disjoint on Yj))
    (E : Finset (X × Y))
    (m : ((X ⊕ Y) ⊕ E) ≃ Fin (Fintype.card X + Fintype.card Y + E.card)) :
    ((partitionIncidenceMatrix Xi Yj E).reindex (Equiv.refl _) m).IsTotallyUnimodular :=
  partitionIncidenceMatrix_reindex_isTotallyUnimodular hXi hYj E (Equiv.refl _) m

/-! ### Theorem B.2: Exact linear description of $Q_{\mathcal{P}_{XY}}(G)$ -/

/-- Linear equivalence flattening `(X → ℝ) × (Y → ℝ) × (E → ℝ)` to `((X ⊕ Y) ⊕ E) → ℝ`. -/
private def flatCoordEquiv (X Y : Type*) (E : Finset (X × Y)) :
    ((X → ℝ) × (Y → ℝ) × (E → ℝ)) ≃ₗ[ℝ] (((X ⊕ Y) ⊕ E) → ℝ) where
  toFun p := Sum.elim (Sum.elim p.1 p.2.1) p.2.2
  invFun w := (fun x ↦ w (Sum.inl (Sum.inl x)),
    fun y ↦ w (Sum.inl (Sum.inr y)),
    fun e ↦ w (Sum.inr e))
  left_inv p := by rcases p with ⟨x, y, z⟩; rfl
  right_inv w := by ext c; rcases c with (x | y) | e <;> rfl
  map_add' p q := by ext c; rcases c with (x | y) | e <;> rfl
  map_smul' r p := by ext c; rcases c with (x | y) | e <;> rfl

/-- When every neighbor set $N(i)$ ($i \in X$) is contained in some $J \in \mathcal{P}_Y$ and every
neighbor set $N(j)$ ($j \in Y$) is contained in some $I \in \mathcal{P}_X$, the polytope
`partitionBipartitePolytope PX PY E` is contained in `partitionBipartiteRelaxation PX PY E`. -/
private lemma partitionBipartitePolytope_subset_relaxation {X Y : Type*}
    [DecidableEq X] [DecidableEq Y]
    {PX : Finset (Finset X)} {PY : Finset (Finset Y)} {E : Finset (X × Y)}
    (hNX : ∀ i : X, ∃ J ∈ PY, ∀ j : Y, (i, j) ∈ E → j ∈ J)
    (hNY : ∀ j : Y, ∃ I ∈ PX, ∀ i : X, (i, j) ∈ E → i ∈ I) :
    partitionBipartitePolytope PX PY E ⊆ partitionBipartiteRelaxation PX PY E := by
  refine convexHull_min (fun p hp ↦ ?_) (convex_partitionBipartiteRelaxation PX PY E)
  rw [mem_partitionBipartiteGenerators_iff] at hp
  rcases hp with ⟨hx01, hy01, hz01, hI, hJ, hzx, hzy, hze⟩
  have hx_icc (i : X) : 0 ≤ p.1 i ∧ p.1 i ≤ 1 := by
    rcases hx01 i with h | h <;> rw [h] <;> norm_num
  have hy_icc (j : Y) : 0 ≤ p.2.1 j ∧ p.2.1 j ≤ 1 := by
    rcases hy01 j with h | h <;> rw [h] <;> norm_num
  have hz_icc (e : E) : 0 ≤ p.2.2 e ∧ p.2.2 e ≤ 1 := by
    rcases hz01 e with h | h <;> rw [h] <;> norm_num
  rw [mem_partitionBipartiteRelaxation_iff]
  refine ⟨hx_icc, hy_icc, hz_icc, hI, hJ, hze, fun i ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨J, hJ_mem, hJ_sub⟩ := hNX i
    let S : Finset E := Finset.univ.filter fun e : E ↦ e.1.1 = i
    have hprod : ∀ e ∈ S, p.2.2 e ≤ p.1 i * p.2.1 e.1.2 := by
      intro e he
      have hei : e.1.1 = i := (Finset.mem_filter.mp he).2
      rcases hz01 e with h0 | h1
      · rw [h0]
        exact mul_nonneg (hx_icc i).1 (hy_icc e.1.2).1
      · have hxi : p.1 i = 1 := le_antisymm (hx_icc i).2 (hei ▸ h1 ▸ hzx e)
        have hyj : p.2.1 e.1.2 = 1 := le_antisymm (hy_icc e.1.2).2 (h1 ▸ hzy e)
        rw [h1, hxi, hyj, mul_one]
    have hinj : Set.InjOn (fun e : E ↦ e.1.2) (S : Set E) := by
      intro e₁ he₁ e₂ he₂ heq
      have h1 : e₁.1.1 = i := (Finset.mem_filter.mp he₁).2
      have h2 : e₂.1.1 = i := (Finset.mem_filter.mp he₂).2
      exact Subtype.ext (Prod.ext (h1.trans h2.symm) heq)
    have himg_sub : S.image (fun e : E ↦ e.1.2) ⊆ J := by
      intro j' hj'
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hj'
      have hei : e.1.1 = i := (Finset.mem_filter.mp he).2
      exact hJ_sub e.1.2 (hei ▸ e.2)
    calc
      (∑ e ∈ S, p.2.2 e) ≤ ∑ e ∈ S, p.1 i * p.2.1 e.1.2 := Finset.sum_le_sum hprod
      _ = p.1 i * ∑ e ∈ S, p.2.1 e.1.2 := (Finset.mul_sum S _ _).symm
      _ = p.1 i * ∑ j' ∈ S.image (fun e : E ↦ e.1.2), p.2.1 j' := by
            rw [Finset.sum_image hinj]
      _ ≤ p.1 i * ∑ j' ∈ J, p.2.1 j' :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun j' _ _ ↦ (hy_icc j').1)
              (hx_icc i).1
      _ = p.1 i := by rw [hJ J hJ_mem, mul_one]
  · obtain ⟨I, hI_mem, hI_sub⟩ := hNY j
    let S : Finset E := Finset.univ.filter fun e : E ↦ e.1.2 = j
    have hprod : ∀ e ∈ S, p.2.2 e ≤ p.2.1 j * p.1 e.1.1 := by
      intro e he
      have hej : e.1.2 = j := (Finset.mem_filter.mp he).2
      rcases hz01 e with h0 | h1
      · rw [h0]
        exact mul_nonneg (hy_icc j).1 (hx_icc e.1.1).1
      · have hyj : p.2.1 j = 1 := le_antisymm (hy_icc j).2 (hej ▸ h1 ▸ hzy e)
        have hxi : p.1 e.1.1 = 1 := le_antisymm (hx_icc e.1.1).2 (h1 ▸ hzx e)
        rw [h1, hyj, hxi, mul_one]
    have hinj : Set.InjOn (fun e : E ↦ e.1.1) (S : Set E) := by
      intro e₁ he₁ e₂ he₂ heq
      have h1 : e₁.1.2 = j := (Finset.mem_filter.mp he₁).2
      have h2 : e₂.1.2 = j := (Finset.mem_filter.mp he₂).2
      exact Subtype.ext (Prod.ext heq (h1.trans h2.symm))
    have himg_sub : S.image (fun e : E ↦ e.1.1) ⊆ I := by
      intro i' hi'
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi'
      have hej : e.1.2 = j := (Finset.mem_filter.mp he).2
      exact hI_sub e.1.1 (hej ▸ e.2)
    calc
      (∑ e ∈ S, p.2.2 e) ≤ ∑ e ∈ S, p.2.1 j * p.1 e.1.1 := Finset.sum_le_sum hprod
      _ = p.2.1 j * ∑ e ∈ S, p.1 e.1.1 := (Finset.mul_sum S _ _).symm
      _ = p.2.1 j * ∑ i' ∈ S.image (fun e : E ↦ e.1.1), p.1 i' := by
            rw [Finset.sum_image hinj]
      _ ≤ p.2.1 j * ∑ i' ∈ I, p.1 i' :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun i' _ _ ↦ (hx_icc i').1)
              (hy_icc j).1
      _ = p.2.1 j := by rw [hI I hI_mem, mul_one]

/-- Exact linear description of the partition-bipartite polytope $Q_{\mathcal{P}_{XY}}(G)$: if
`PX` partitions `X`, `PY` partitions `Y`, every left vertex neighborhood is contained in a single
part of `PY`, and every right vertex neighborhood is contained in a single part of `PX`, then
`partitionBipartitePolytope PX PY E = partitionBipartiteRelaxation PX PY E`. -/
theorem partitionBipartitePolytope_eq_linear {X Y : Type*}
    [Finite X] [Finite Y] [DecidableEq X] [DecidableEq Y]
    {PX : Finset (Finset X)} {PY : Finset (Finset Y)} {E : Finset (X × Y)}
    (hPX : IsFinsetPartition PX) (hPY : IsFinsetPartition PY)
    (hNX : ∀ i : X, ∃ J ∈ PY, ∀ j : Y, (i, j) ∈ E → j ∈ J)
    (hNY : ∀ j : Y, ∃ I ∈ PX, ∀ i : X, (i, j) ∈ E → i ∈ I) :
    partitionBipartitePolytope PX PY E = partitionBipartiteRelaxation PX PY E := by
  refine Set.Subset.antisymm (partitionBipartitePolytope_subset_relaxation hNX hNY) ?_
  classical
  cases nonempty_fintype X
  cases nonempty_fintype Y
  let eX : Fin PX.card ≃ ↥PX := PX.equivFin.symm
  let eY : Fin PY.card ≃ ↥PY := PY.equivFin.symm
  let Xi : Fin PX.card → Finset X := fun r ↦ (eX r).1
  let Yj : Fin PY.card → Finset Y := fun s ↦ (eY s).1
  have hXi : Pairwise (Disjoint on Xi) := by
    intro r₁ r₂ hr
    have hne : (eX r₁).1 ≠ (eX r₂).1 := fun h ↦ hr (eX.injective (Subtype.ext h))
    exact hPX.1 (eX r₁).2 (eX r₂).2 hne
  have hYj : Pairwise (Disjoint on Yj) := by
    intro s₁ s₂ hs
    have hne : (eY s₁).1 ≠ (eY s₂).1 := fun h ↦ hs (eY.injective (Subtype.ext h))
    exact hPY.1 (eY s₁).2 (eY s₂).2 hne
  let M := partitionIncidenceMatrix Xi Yj E
  let colSign : (X ⊕ Y) ⊕ E → SignType := Sum.elim (fun _ ↦ -1) (fun _ ↦ 1)
  let A : Matrix (((Fin PX.card ⊕ Fin PY.card) ⊕ (X ⊕ Y)) ⊕ Unit) ((X ⊕ Y) ⊕ E) ℤ :=
    Matrix.of fun r c ↦ M r c * (colSign c : ℤ)
  have hA_tu : A.IsTotallyUnimodular :=
    (partitionIncidenceMatrix_isTotallyUnimodular hXi hYj E).mul_col_sign colSign
  let ℓ : (X ⊕ Y) ⊕ E → ℤ := fun _ ↦ 0
  let u : (X ⊕ Y) ⊕ E → ℤ := fun _ ↦ 1
  let b₁ : (((Fin PX.card ⊕ Fin PY.card) ⊕ (X ⊕ Y)) ⊕ Unit) → ℤ := fun r ↦
    match r with
    | Sum.inl (Sum.inl _) => -1
    | Sum.inl (Sum.inr _) => -1
    | Sum.inr () => 1
  let b₂ : (((Fin PX.card ⊕ Fin PY.card) ⊕ (X ⊕ Y)) ⊕ Unit) → ℤ := fun r ↦
    match r with
    | Sum.inl (Sum.inl _) => -1
    | Sum.inl (Sum.inr _) => 0
    | Sum.inr () => (E.card : ℤ)
  let A_ℝ := A.map (Int.cast : ℤ → ℝ)
  have hmulVec (p : (X → ℝ) × (Y → ℝ) × (E → ℝ))
      (row : ((Fin PX.card ⊕ Fin PY.card) ⊕ (X ⊕ Y)) ⊕ Unit) :
      (A_ℝ *ᵥ flatCoordEquiv X Y E p) row =
        match row with
        | Sum.inl (Sum.inl (Sum.inl r)) => -∑ i ∈ Xi r, p.1 i
        | Sum.inl (Sum.inl (Sum.inr s)) => -∑ j ∈ Yj s, p.2.1 j
        | Sum.inl (Sum.inr (Sum.inl i)) =>
            -p.1 i + ∑ e ∈ Finset.univ.filter (fun e : E ↦ e.1.1 = i), p.2.2 e
        | Sum.inl (Sum.inr (Sum.inr j)) =>
            -p.2.1 j + ∑ e ∈ Finset.univ.filter (fun e : E ↦ e.1.2 = j), p.2.2 e
        | Sum.inr () => ∑ e : E, p.2.2 e := by
    simp only [A_ℝ, A, M, flatCoordEquiv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.map_apply, Matrix.of_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Sum.elim_inl, Sum.elim_inr, colSign]
    rcases row with ((r | s) | (i | j)) | u
    · simp [Finset.sum_ite_mem, Finset.sum_neg_distrib]
    · simp [Finset.sum_ite_mem, Finset.sum_neg_distrib]
    · simp only [partitionIncidenceMatrix_center_inl, partitionIncidenceMatrix_center_inr,
        Sum.inl.injEq, reduceCtorEq, or_false]
      simp [Finset.sum_filter, eq_comm]
    · simp only [partitionIncidenceMatrix_center_inl, partitionIncidenceMatrix_center_inr,
        Sum.inr.injEq, reduceCtorEq, false_or]
      simp [Finset.sum_filter, eq_comm]
    · cases u
      simp
  let Q_box : Set (((X ⊕ Y) ⊕ E) → ℝ) :=
    {w | (fun c ↦ (ℓ c : ℝ)) ≤ w ∧ w ≤ (fun c ↦ (u c : ℝ)) ∧
      (fun r ↦ (b₁ r : ℝ)) ≤ A_ℝ *ᵥ w ∧ A_ℝ *ᵥ w ≤ (fun r ↦ (b₂ r : ℝ))}
  have hmem_Qbox (p : (X → ℝ) × (Y → ℝ) × (E → ℝ)) :
      flatCoordEquiv X Y E p ∈ Q_box ↔ p ∈ partitionBipartiteRelaxation PX PY E := by
    constructor
    · rintro ⟨hlo, hhi, hAlo, hAhi⟩
      rw [mem_partitionBipartiteRelaxation_iff]
      refine ⟨fun i ↦ ⟨by simpa [ℓ, flatCoordEquiv] using hlo (Sum.inl (Sum.inl i)),
          by simpa [u, flatCoordEquiv] using hhi (Sum.inl (Sum.inl i))⟩,
        fun j ↦ ⟨by simpa [ℓ, flatCoordEquiv] using hlo (Sum.inl (Sum.inr j)),
          by simpa [u, flatCoordEquiv] using hhi (Sum.inl (Sum.inr j))⟩,
        fun e ↦ ⟨by simpa [ℓ, flatCoordEquiv] using hlo (Sum.inr e),
          by simpa [u, flatCoordEquiv] using hhi (Sum.inr e)⟩,
        fun I hI ↦ ?_, fun J hJ ↦ ?_, ?_, fun i ↦ ?_, fun j ↦ ?_⟩
      · let r := eX.symm ⟨I, hI⟩
        have hXr : Xi r = I := by simp [Xi, r]
        have h1 := hAlo (Sum.inl (Sum.inl (Sum.inl r)))
        have h2 := hAhi (Sum.inl (Sum.inl (Sum.inl r)))
        rw [hmulVec] at h1 h2
        dsimp only at h1 h2
        rw [hXr] at h1 h2
        simp only [b₁, b₂, Int.cast_neg, Int.cast_one] at h1 h2
        linarith
      · let s := eY.symm ⟨J, hJ⟩
        have hYs : Yj s = J := by simp [Yj, s]
        have h1 := hAlo (Sum.inl (Sum.inl (Sum.inr s)))
        have h2 := hAhi (Sum.inl (Sum.inl (Sum.inr s)))
        rw [hmulVec] at h1 h2
        dsimp only at h1 h2
        rw [hYs] at h1 h2
        simp only [b₁, b₂, Int.cast_neg, Int.cast_one] at h1 h2
        linarith
      · have h1 := hAlo (Sum.inr ())
        rw [hmulVec] at h1
        simpa [b₁] using h1
      · have h2 := hAhi (Sum.inl (Sum.inr (Sum.inl i)))
        rw [hmulVec] at h2
        simp only [b₂, Int.cast_zero] at h2
        linarith
      · have h2 := hAhi (Sum.inl (Sum.inr (Sum.inr j)))
        rw [hmulVec] at h2
        simp only [b₂, Int.cast_zero] at h2
        linarith
    · intro hp
      rw [mem_partitionBipartiteRelaxation_iff] at hp
      rcases hp with ⟨hx, hy, hz, hI, hJ, hze, hsx, hsy⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro ((i | j) | e)
        · simpa [ℓ, flatCoordEquiv] using (hx i).1
        · simpa [ℓ, flatCoordEquiv] using (hy j).1
        · simpa [ℓ, flatCoordEquiv] using (hz e).1
      · rintro ((i | j) | e)
        · simpa [u, flatCoordEquiv] using (hx i).2
        · simpa [u, flatCoordEquiv] using (hy j).2
        · simpa [u, flatCoordEquiv] using (hz e).2
      · intro row
        rw [hmulVec]
        rcases row with ((r | s) | (i | j)) | ⟨⟩
        · simp [b₁, hI (Xi r) (eX r).2]
        · simp [b₁, hJ (Yj s) (eY s).2]
        · simp only [b₁, Int.cast_neg, Int.cast_one]
          have hsum_nn : 0 ≤ ∑ e ∈ Finset.univ.filter (fun e : E ↦ e.1.1 = i), p.2.2 e :=
            Finset.sum_nonneg fun e _ ↦ (hz e).1
          linarith [(hx i).2]
        · simp only [b₁, Int.cast_neg, Int.cast_one]
          have hsum_nn : 0 ≤ ∑ e ∈ Finset.univ.filter (fun e : E ↦ e.1.2 = j), p.2.2 e :=
            Finset.sum_nonneg fun e _ ↦ (hz e).1
          linarith [(hy j).2]
        · simpa [b₁] using hze
      · intro row
        rw [hmulVec]
        rcases row with ((r | s) | (i | j)) | ⟨⟩
        · simp [b₂, hI (Xi r) (eX r).2]
        · simp [b₂, hJ (Yj s) (eY s).2]
        · simp only [b₂, Int.cast_zero]
          linarith [hsx i]
        · simp only [b₂, Int.cast_zero]
          linarith [hsy j]
        · simp only [b₂, Int.cast_natCast]
          calc
            (∑ e : E, p.2.2 e) ≤ ∑ _ : E, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦ (hz e).2
            _ = (E.card : ℝ) := by simp
  have hhull : integerHull Q_box = Q_box := hA_tu.integerHull_box_inter_eq ℓ u b₁ b₂
  have hint_sub : (flatCoordEquiv X Y E).symm '' (Q_box ∩ intPoints ((X ⊕ Y) ⊕ E)) ⊆
      partitionBipartiteGenerators PX PY E := by
    rintro _ ⟨w, ⟨hwQ, hwZ⟩, rfl⟩
    let p := (flatCoordEquiv X Y E).symm w
    have hp_rel : p ∈ partitionBipartiteRelaxation PX PY E := by
      rw [← hmem_Qbox p, LinearEquiv.apply_symm_apply]
      exact hwQ
    rw [mem_partitionBipartiteRelaxation_iff] at hp_rel
    rcases hp_rel with ⟨hx, hy, hz, hI, hJ, hze, hsx, hsy⟩
    have h01_of_int {r : ℝ} (hr : 0 ≤ r ∧ r ≤ 1) (hZ : ∃ n : ℤ, (n : ℝ) = r) :
        r = 0 ∨ r = 1 := by
      obtain ⟨n, rfl⟩ := hZ
      have hn0 : 0 ≤ n := by exact_mod_cast hr.1
      have hn1 : n ≤ 1 := by exact_mod_cast hr.2
      have h01 : n = 0 ∨ n = 1 := by omega
      rcases h01 with rfl | rfl <;> simp
    rw [mem_partitionBipartiteGenerators_iff]
    refine ⟨fun i ↦ h01_of_int (hx i) (mem_intPoints_iff.mp hwZ (Sum.inl (Sum.inl i))),
      fun j ↦ h01_of_int (hy j) (mem_intPoints_iff.mp hwZ (Sum.inl (Sum.inr j))),
      fun e ↦ h01_of_int (hz e) (mem_intPoints_iff.mp hwZ (Sum.inr e)),
      hI, hJ, fun e ↦ ?_, fun e ↦ ?_, hze⟩
    · calc
        p.2.2 e ≤ ∑ e' ∈ Finset.univ.filter (fun e' : E ↦ e'.1.1 = e.1.1), p.2.2 e' :=
          Finset.single_le_sum (fun e' _ ↦ (hz e').1) (by simp)
        _ ≤ p.1 e.1.1 := hsx e.1.1
    · calc
        p.2.2 e ≤ ∑ e' ∈ Finset.univ.filter (fun e' : E ↦ e'.1.2 = e.1.2), p.2.2 e' :=
          Finset.single_le_sum (fun e' _ ↦ (hz e').1) (by simp)
        _ ≤ p.2.1 e.1.2 := hsy e.1.2
  intro p hp
  have hw_mem : flatCoordEquiv X Y E p ∈ convexHull ℝ (Q_box ∩ intPoints ((X ⊕ Y) ⊕ E)) := by
    rw [← integerHull_def, hhull]
    exact (hmem_Qbox p).mpr hp
  have hp_img : p ∈ (flatCoordEquiv X Y E).symm ''
      convexHull ℝ (Q_box ∩ intPoints ((X ⊕ Y) ⊕ E)) :=
    ⟨flatCoordEquiv X Y E p, hw_mem, (flatCoordEquiv X Y E).symm_apply_apply p⟩
  rw [show (flatCoordEquiv X Y E).symm '' convexHull ℝ (Q_box ∩ intPoints ((X ⊕ Y) ⊕ E)) =
      convexHull ℝ ((flatCoordEquiv X Y E).symm '' (Q_box ∩ intPoints ((X ⊕ Y) ⊕ E))) from
      LinearMap.image_convexHull (flatCoordEquiv X Y E).symm.toLinearMap _] at hp_img
  exact convexHull_mono hint_sub hp_img

/-! ### Section 4.4 Corollary 4.1: Time-expanded RLT sub-polytope $P^{\le}_{pq}$ -/

/-- The finite set $\bar{E}$ of directed arcs `(i, j) : V × V` of a finite simple graph
`H : SimpleGraph V`, containing both `(i, j)` and `(j, i)` for every undirected edge of `H`. -/
noncomputable def directedEdges {V : Type*} [Fintype V] (H : SimpleGraph V) : Finset (V × V) :=
  have := Classical.decPred fun ij : V × V ↦ H.Adj ij.1 ij.2
  Finset.univ.filter fun ij : V × V ↦ H.Adj ij.1 ij.2

/-- Definitional equality for `directedEdges`. -/
theorem directedEdges_def {V : Type*} [Fintype V] (H : SimpleGraph V) :
    directedEdges H =
      @Finset.filter (V × V) (fun ij ↦ H.Adj ij.1 ij.2) (Classical.decPred _) Finset.univ := by
  rfl

/-- An ordered pair `ij : V × V` belongs to `directedEdges H` if and only if `H.Adj ij.1 ij.2`. -/
@[simp, grind =]
theorem mem_directedEdges_iff {V : Type*} [Fintype V] {H : SimpleGraph V} {ij : V × V} :
    ij ∈ directedEdges H ↔ H.Adj ij.1 ij.2 := by
  classical
  rw [directedEdges_def]
  exact @Finset.mem_filter _ _ (Classical.decPred _) _ _ |>.trans
    (and_iff_right (Finset.mem_univ ij))

/-- Reversing an ordered pair preserves membership in `directedEdges H`. -/
theorem swap_mem_directedEdges_iff {V : Type*} [Fintype V] {H : SimpleGraph V} {i j : V} :
    (j, i) ∈ directedEdges H ↔ (i, j) ∈ directedEdges H := by
  simp [H.adj_comm]

/-- Self-loops never belong to `directedEdges H`. -/
theorem diag_notMem_directedEdges {V : Type*} [Fintype V] (H : SimpleGraph V) (i : V) :
    (i, i) ∉ directedEdges H := by
  simp

/-- Binary generator triples `(w_p, w_q, y)` of the connection sub-polytope $P^{\le}_{pq}$ over `T`
time steps on hardware graph `H`. -/
def subPolytopeYLeGenerators {V : Type*} [Fintype V] (H : SimpleGraph V) (T : ℕ) :
    Set ((Fin T × V → ℝ) × (Fin T × V → ℝ) × (Fin T × directedEdges H → ℝ)) :=
  {p | (∀ ti : Fin T × V, p.1 ti = 0 ∨ p.1 ti = 1) ∧
    (∀ tj : Fin T × V, p.2.1 tj = 0 ∨ p.2.1 tj = 1) ∧
    (∀ te : Fin T × directedEdges H, p.2.2 te = 0 ∨ p.2.2 te = 1) ∧
    (∀ t : Fin T, ∑ i : V, p.1 (t, i) = 1) ∧
    (∀ t : Fin T, ∑ j : V, p.2.1 (t, j) = 1) ∧
    1 ≤ ∑ te : Fin T × directedEdges H, p.2.2 te ∧
    (∀ (t : Fin T) (e : directedEdges H), p.2.2 (t, e) ≤ p.1 (t, e.1.1)) ∧
    (∀ (t : Fin T) (e : directedEdges H), p.2.2 (t, e) ≤ p.2.1 (t, e.1.2))}

/-- Definitional equality for `subPolytopeYLeGenerators`. -/
theorem subPolytopeYLeGenerators_def {V : Type*} [Fintype V] (H : SimpleGraph V) (T : ℕ) :
    subPolytopeYLeGenerators H T =
      {p | (∀ ti : Fin T × V, p.1 ti = 0 ∨ p.1 ti = 1) ∧
        (∀ tj : Fin T × V, p.2.1 tj = 0 ∨ p.2.1 tj = 1) ∧
        (∀ te : Fin T × directedEdges H, p.2.2 te = 0 ∨ p.2.2 te = 1) ∧
        (∀ t : Fin T, ∑ i : V, p.1 (t, i) = 1) ∧
        (∀ t : Fin T, ∑ j : V, p.2.1 (t, j) = 1) ∧
        1 ≤ ∑ te : Fin T × directedEdges H, p.2.2 te ∧
        (∀ (t : Fin T) (e : directedEdges H), p.2.2 (t, e) ≤ p.1 (t, e.1.1)) ∧
        (∀ (t : Fin T) (e : directedEdges H), p.2.2 (t, e) ≤ p.2.1 (t, e.1.2))} := by
  rfl

/-- Membership characterization for `subPolytopeYLeGenerators`. -/
@[simp, grind =]
theorem mem_subPolytopeYLeGenerators_iff {V : Type*} [Fintype V] {H : SimpleGraph V} {T : ℕ}
    {p : (Fin T × V → ℝ) × (Fin T × V → ℝ) × (Fin T × directedEdges H → ℝ)} :
    p ∈ subPolytopeYLeGenerators H T ↔
      (∀ ti : Fin T × V, p.1 ti = 0 ∨ p.1 ti = 1) ∧
      (∀ tj : Fin T × V, p.2.1 tj = 0 ∨ p.2.1 tj = 1) ∧
      (∀ te : Fin T × directedEdges H, p.2.2 te = 0 ∨ p.2.2 te = 1) ∧
      (∀ t : Fin T, ∑ i : V, p.1 (t, i) = 1) ∧
      (∀ t : Fin T, ∑ j : V, p.2.1 (t, j) = 1) ∧
      1 ≤ ∑ te : Fin T × directedEdges H, p.2.2 te ∧
      (∀ (t : Fin T) (e : directedEdges H), p.2.2 (t, e) ≤ p.1 (t, e.1.1)) ∧
      (∀ (t : Fin T) (e : directedEdges H), p.2.2 (t, e) ≤ p.2.1 (t, e.1.2)) := by
  rfl

/-- The connection sub-polytope $P^{\le}_{pq}$ on hardware graph `H` over `T` steps, defined as the
convex hull of `subPolytopeYLeGenerators H T`. -/
def subPolytopeYLe {V : Type*} [Fintype V] (H : SimpleGraph V) (T : ℕ) :
    Set ((Fin T × V → ℝ) × (Fin T × V → ℝ) × (Fin T × directedEdges H → ℝ)) :=
  convexHull ℝ (subPolytopeYLeGenerators H T)

/-- Definitional equality for `subPolytopeYLe`. -/
theorem subPolytopeYLe_def {V : Type*} [Fintype V] (H : SimpleGraph V) (T : ℕ) :
    subPolytopeYLe H T = convexHull ℝ (subPolytopeYLeGenerators H T) := by
  rfl

/-- Membership in `subPolytopeYLe` unfolds to membership in the convex hull of
`subPolytopeYLeGenerators`. -/
@[grind =]
theorem mem_subPolytopeYLe_iff {V : Type*} [Fintype V] {H : SimpleGraph V} {T : ℕ}
    {p : (Fin T × V → ℝ) × (Fin T × V → ℝ) × (Fin T × directedEdges H → ℝ)} :
    p ∈ subPolytopeYLe H T ↔ p ∈ convexHull ℝ (subPolytopeYLeGenerators H T) := by
  rfl

/-- The continuous RLT relaxation of `subPolytopeYLe H T`, defined by `[0, 1]` box bounds,
per-step token assignment equations, `1 ≤ ∑ te, y te`, and RLT star inequalities
`∑_{e.1 = i} y (t, e) ≤ w_p (t, i)` and `∑_{e.2 = i} y (t, e) ≤ w_q (t, i)`. -/
def subPolytopeYLeRelaxation {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (T : ℕ) :
    Set ((Fin T × V → ℝ) × (Fin T × V → ℝ) × (Fin T × directedEdges H → ℝ)) :=
  {p | (∀ ti : Fin T × V, 0 ≤ p.1 ti ∧ p.1 ti ≤ 1) ∧
    (∀ tj : Fin T × V, 0 ≤ p.2.1 tj ∧ p.2.1 tj ≤ 1) ∧
    (∀ te : Fin T × directedEdges H, 0 ≤ p.2.2 te ∧ p.2.2 te ≤ 1) ∧
    (∀ t : Fin T, ∑ i : V, p.1 (t, i) = 1) ∧
    (∀ t : Fin T, ∑ j : V, p.2.1 (t, j) = 1) ∧
    1 ≤ ∑ te : Fin T × directedEdges H, p.2.2 te ∧
    (∀ (t : Fin T) (i : V),
      (∑ e ∈ Finset.univ.filter (fun e : directedEdges H ↦ e.1.1 = i), p.2.2 (t, e)) ≤
        p.1 (t, i)) ∧
    (∀ (t : Fin T) (i : V),
      (∑ e ∈ Finset.univ.filter (fun e : directedEdges H ↦ e.1.2 = i), p.2.2 (t, e)) ≤
        p.2.1 (t, i))}

/-- Definitional equality for `subPolytopeYLeRelaxation`. -/
theorem subPolytopeYLeRelaxation_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (T : ℕ) :
    subPolytopeYLeRelaxation H T =
      {p | (∀ ti : Fin T × V, 0 ≤ p.1 ti ∧ p.1 ti ≤ 1) ∧
        (∀ tj : Fin T × V, 0 ≤ p.2.1 tj ∧ p.2.1 tj ≤ 1) ∧
        (∀ te : Fin T × directedEdges H, 0 ≤ p.2.2 te ∧ p.2.2 te ≤ 1) ∧
        (∀ t : Fin T, ∑ i : V, p.1 (t, i) = 1) ∧
        (∀ t : Fin T, ∑ j : V, p.2.1 (t, j) = 1) ∧
        1 ≤ ∑ te : Fin T × directedEdges H, p.2.2 te ∧
        (∀ (t : Fin T) (i : V),
          (∑ e ∈ Finset.univ.filter (fun e : directedEdges H ↦ e.1.1 = i), p.2.2 (t, e)) ≤
            p.1 (t, i)) ∧
        (∀ (t : Fin T) (i : V),
          (∑ e ∈ Finset.univ.filter (fun e : directedEdges H ↦ e.1.2 = i), p.2.2 (t, e)) ≤
            p.2.1 (t, i))} := by
  rfl

/-- Membership characterization for `subPolytopeYLeRelaxation`. -/
@[simp, grind =]
theorem mem_subPolytopeYLeRelaxation_iff {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {T : ℕ}
    {p : (Fin T × V → ℝ) × (Fin T × V → ℝ) × (Fin T × directedEdges H → ℝ)} :
    p ∈ subPolytopeYLeRelaxation H T ↔
      (∀ ti : Fin T × V, 0 ≤ p.1 ti ∧ p.1 ti ≤ 1) ∧
      (∀ tj : Fin T × V, 0 ≤ p.2.1 tj ∧ p.2.1 tj ≤ 1) ∧
      (∀ te : Fin T × directedEdges H, 0 ≤ p.2.2 te ∧ p.2.2 te ≤ 1) ∧
      (∀ t : Fin T, ∑ i : V, p.1 (t, i) = 1) ∧
      (∀ t : Fin T, ∑ j : V, p.2.1 (t, j) = 1) ∧
      1 ≤ ∑ te : Fin T × directedEdges H, p.2.2 te ∧
      (∀ (t : Fin T) (i : V),
        (∑ e ∈ Finset.univ.filter (fun e : directedEdges H ↦ e.1.1 = i), p.2.2 (t, e)) ≤
          p.1 (t, i)) ∧
      (∀ (t : Fin T) (i : V),
        (∑ e ∈ Finset.univ.filter (fun e : directedEdges H ↦ e.1.2 = i), p.2.2 (t, e)) ≤
          p.2.1 (t, i)) := by
  rfl

/-- Exact RLT linear description of the time-expanded connection sub-polytope: for any finite
simple graph `H` and horizon `T : ℕ`, `subPolytopeYLe H T = subPolytopeYLeRelaxation H T`. -/
theorem subPolytopeYLe_eq_linear {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (T : ℕ) :
    subPolytopeYLe H T = subPolytopeYLeRelaxation H T := by
  let sliceEmb (t : Fin T) : V ↪ Fin T × V :=
    ⟨fun i ↦ (t, i), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let slice (t : Fin T) : Finset (Fin T × V) := Finset.univ.map (sliceEmb t)
  let PTV : Finset (Finset (Fin T × V)) := Finset.univ.image slice
  have hPTV : IsFinsetPartition PTV := by
    rw [isFinsetPartition_iff]
    refine ⟨fun I₁ hI₁ I₂ hI₂ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp hI₁
      obtain ⟨t₂, _, rfl⟩ := Finset.mem_image.mp hI₂
      obtain ⟨i₁, _, heq₁⟩ := Finset.mem_map.mp hx₁
      obtain ⟨i₂, _, heq₂⟩ := Finset.mem_map.mp hx₂
      have ht : t₁ = t₂ := (congrArg Prod.fst heq₁).trans (congrArg Prod.fst heq₂).symm
      exact hne (ht ▸ rfl)
    · refine ⟨slice x.1, Finset.mem_image_of_mem _ (Finset.mem_univ x.1), ?_⟩
      exact Finset.mem_map.mpr ⟨x.2, Finset.mem_univ x.2, Prod.eta x⟩
  let arcEmb : Fin T × directedEdges H ↪ (Fin T × V) × (Fin T × V) :=
    ⟨fun te ↦ ((te.1, te.2.1.1), (te.1, te.2.1.2)), fun ⟨t₁, e₁⟩ ⟨t₂, e₂⟩ h ↦ by
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      rcases Prod.mk.inj h1 with ⟨rfl, he1⟩
      rcases Prod.mk.inj h2 with ⟨_, he2⟩
      exact Prod.ext rfl (Subtype.ext (Prod.ext he1 he2))⟩
  let Epq : Finset ((Fin T × V) × (Fin T × V)) := Finset.univ.map arcEmb
  have hN_left (ti : Fin T × V) :
      ∃ J ∈ PTV, ∀ tj : Fin T × V, (ti, tj) ∈ Epq → tj ∈ J := by
    refine ⟨slice ti.1, Finset.mem_image_of_mem _ (Finset.mem_univ ti.1), fun tj hmem ↦ ?_⟩
    obtain ⟨⟨t, e⟩, _, heq⟩ := Finset.mem_map.mp hmem
    rcases Prod.mk.inj heq with ⟨hti, htj⟩
    have ht : t = ti.1 := congrArg Prod.fst hti
    rw [← htj, ht]
    exact Finset.mem_map_of_mem (sliceEmb ti.1) (Finset.mem_univ e.1.2)
  have hN_right (tj : Fin T × V) :
      ∃ I ∈ PTV, ∀ ti : Fin T × V, (ti, tj) ∈ Epq → ti ∈ I := by
    refine ⟨slice tj.1, Finset.mem_image_of_mem _ (Finset.mem_univ tj.1), fun ti hmem ↦ ?_⟩
    obtain ⟨⟨t, e⟩, _, heq⟩ := Finset.mem_map.mp hmem
    rcases Prod.mk.inj heq with ⟨hti, htj⟩
    have ht : t = tj.1 := congrArg Prod.fst htj
    rw [← hti, ht]
    exact Finset.mem_map_of_mem (sliceEmb tj.1) (Finset.mem_univ e.1.1)
  let edgeEquiv : Fin T × directedEdges H ≃ ↥Epq :=
    { toFun := fun te ↦ ⟨arcEmb te, Finset.mem_map_of_mem arcEmb (Finset.mem_univ te)⟩
      invFun := fun e ↦
        ⟨e.1.1.1, ⟨(e.1.1.2, e.1.2.2), by
          obtain ⟨⟨t, d⟩, _, heq⟩ := Finset.mem_map.mp e.2
          have h12 : (e.1.1.2, e.1.2.2) = d.1 := by
            rcases Prod.mk.inj heq with ⟨h1, h2⟩
            exact Prod.ext (congrArg Prod.snd h1).symm (congrArg Prod.snd h2).symm
          rw [h12]
          exact d.2⟩⟩
      left_inv := fun ⟨t, e⟩ ↦ rfl
      right_inv := fun e ↦ by
        obtain ⟨⟨t, d⟩, _, heq⟩ := Finset.mem_map.mp e.2
        apply Subtype.ext
        change ((e.1.1.1, e.1.1.2), (e.1.1.1, e.1.2.2)) = e.1
        rw [← heq]
        rfl }
  have hedge_val (e : Epq) :
      (((edgeEquiv.symm e).1, (edgeEquiv.symm e).2.1.1),
        ((edgeEquiv.symm e).1, (edgeEquiv.symm e).2.1.2)) = e.1 :=
    congrArg Subtype.val (edgeEquiv.apply_symm_apply e)
  let iso : ((Fin T × V → ℝ) × (Fin T × V → ℝ) × (Fin T × directedEdges H → ℝ)) ≃ₗ[ℝ]
      ((Fin T × V → ℝ) × (Fin T × V → ℝ) × (Epq → ℝ)) :=
    { toFun := fun p ↦ (p.1, p.2.1, fun e ↦ p.2.2 (edgeEquiv.symm e))
      invFun := fun q ↦ (q.1, q.2.1, fun te ↦ q.2.2 (edgeEquiv te))
      left_inv := fun p ↦ by
        rcases p with ⟨wp, wq, y⟩
        simp
      right_inv := fun q ↦ by
        rcases q with ⟨wp, wq, z⟩
        simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hslice_sum (w : Fin T × V → ℝ) :
      (∀ I ∈ PTV, ∑ x ∈ I, w x = 1) ↔ ∀ t : Fin T, ∑ i : V, w (t, i) = 1 := by
    simp [PTV, slice, sliceEmb]
    rfl
  have hgen_img : iso '' subPolytopeYLeGenerators H T =
      partitionBipartiteGenerators PTV PTV Epq := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [mem_subPolytopeYLeGenerators_iff] at hp
      rcases hp with ⟨hp1, hp2, hp3, hsum1, hsum2, hge1, hle1, hle2⟩
      rw [mem_partitionBipartiteGenerators_iff]
      refine ⟨hp1, hp2, fun e ↦ hp3 (edgeEquiv.symm e),
        (hslice_sum p.1).mpr hsum1, (hslice_sum p.2.1).mpr hsum2,
        fun e ↦ ?_, fun e ↦ ?_, ?_⟩
      · have h := hle1 (edgeEquiv.symm e).1 (edgeEquiv.symm e).2
        have he1 : ((edgeEquiv.symm e).1, (edgeEquiv.symm e).2.1.1) = e.1.1 := by
          rw [← hedge_val e]
        dsimp only [iso, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        rwa [← he1]
      · have h := hle2 (edgeEquiv.symm e).1 (edgeEquiv.symm e).2
        have he2 : ((edgeEquiv.symm e).1, (edgeEquiv.symm e).2.1.2) = e.1.2 := by
          rw [← hedge_val e]
        dsimp only [iso, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        rwa [← he2]
      · dsimp only [iso, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        rwa [Equiv.sum_comp edgeEquiv.symm p.2.2]
    · intro hq
      refine ⟨iso.symm q, ?_, iso.apply_symm_apply q⟩
      rw [mem_partitionBipartiteGenerators_iff] at hq
      rcases hq with ⟨hq1, hq2, hq3, hsum1, hsum2, hle1, hle2, hge1⟩
      rw [mem_subPolytopeYLeGenerators_iff]
      refine ⟨hq1, hq2, fun te ↦ hq3 (edgeEquiv te),
        (hslice_sum q.1).mp hsum1, (hslice_sum q.2.1).mp hsum2, ?_,
        fun t e ↦ hle1 (edgeEquiv (t, e)), fun t e ↦ hle2 (edgeEquiv (t, e))⟩
      dsimp only [iso, LinearEquiv.coe_symm_mk]
      rwa [Equiv.sum_comp edgeEquiv q.2.2]
  have hstar_left (p : (Fin T × V → ℝ) × (Fin T × V → ℝ) × (Fin T × directedEdges H → ℝ))
      (t : Fin T) (i : V) :
      (∑ e ∈ Finset.univ.filter (fun e : Epq ↦ e.1.1 = (t, i)), p.2.2 (edgeEquiv.symm e)) =
        ∑ d ∈ Finset.univ.filter (fun d : directedEdges H ↦ d.1.1 = i), p.2.2 (t, d) := by
    refine Finset.sum_nbij' (fun e ↦ (edgeEquiv.symm e).2) (fun d ↦ edgeEquiv (t, d))
      (fun e he ↦ ?_) (fun d hd ↦ ?_) (fun e he ↦ ?_) (fun d _ ↦ ?_) (fun e he ↦ ?_)
    · have he' : e.1.1 = (t, i) := (Finset.mem_filter.mp he).2
      have h2 : (edgeEquiv.symm e).2.1.1 = e.1.1.2 := by rw [← hedge_val e]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.trans (congrArg Prod.snd he')⟩
    · have hd' : d.1.1 = i := (Finset.mem_filter.mp hd).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change (t, d.1.1) = (t, i)
      rw [hd']
    · have he' : e.1.1 = (t, i) := (Finset.mem_filter.mp he).2
      have h1 : (edgeEquiv.symm e).1 = e.1.1.1 := by rw [← hedge_val e]
      have ht : (edgeEquiv.symm e).1 = t := h1.trans (congrArg Prod.fst he')
      have hpair : (t, (edgeEquiv.symm e).2) = edgeEquiv.symm e := Prod.ext ht.symm rfl
      rw [hpair, edgeEquiv.apply_symm_apply]
    · simp
    · have he' : e.1.1 = (t, i) := (Finset.mem_filter.mp he).2
      have h1 : (edgeEquiv.symm e).1 = e.1.1.1 := by rw [← hedge_val e]
      have ht : (edgeEquiv.symm e).1 = t := h1.trans (congrArg Prod.fst he')
      exact congrArg p.2.2 (Prod.ext ht rfl)
  have hstar_right (p : (Fin T × V → ℝ) × (Fin T × V → ℝ) × (Fin T × directedEdges H → ℝ))
      (t : Fin T) (i : V) :
      (∑ e ∈ Finset.univ.filter (fun e : Epq ↦ e.1.2 = (t, i)), p.2.2 (edgeEquiv.symm e)) =
        ∑ d ∈ Finset.univ.filter (fun d : directedEdges H ↦ d.1.2 = i), p.2.2 (t, d) := by
    refine Finset.sum_nbij' (fun e ↦ (edgeEquiv.symm e).2) (fun d ↦ edgeEquiv (t, d))
      (fun e he ↦ ?_) (fun d hd ↦ ?_) (fun e he ↦ ?_) (fun d _ ↦ ?_) (fun e he ↦ ?_)
    · have he' : e.1.2 = (t, i) := (Finset.mem_filter.mp he).2
      have h2 : (edgeEquiv.symm e).2.1.2 = e.1.2.2 := by rw [← hedge_val e]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.trans (congrArg Prod.snd he')⟩
    · have hd' : d.1.2 = i := (Finset.mem_filter.mp hd).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change (t, d.1.2) = (t, i)
      rw [hd']
    · have he' : e.1.2 = (t, i) := (Finset.mem_filter.mp he).2
      have h1 : (edgeEquiv.symm e).1 = e.1.2.1 := by rw [← hedge_val e]
      have ht : (edgeEquiv.symm e).1 = t := h1.trans (congrArg Prod.fst he')
      have hpair : (t, (edgeEquiv.symm e).2) = edgeEquiv.symm e := Prod.ext ht.symm rfl
      rw [hpair, edgeEquiv.apply_symm_apply]
    · simp
    · have he' : e.1.2 = (t, i) := (Finset.mem_filter.mp he).2
      have h1 : (edgeEquiv.symm e).1 = e.1.2.1 := by rw [← hedge_val e]
      have ht : (edgeEquiv.symm e).1 = t := h1.trans (congrArg Prod.fst he')
      exact congrArg p.2.2 (Prod.ext ht rfl)
  have hrel_iff (p : (Fin T × V → ℝ) × (Fin T × V → ℝ) × (Fin T × directedEdges H → ℝ)) :
      iso p ∈ partitionBipartiteRelaxation PTV PTV Epq ↔ p ∈ subPolytopeYLeRelaxation H T := by
    rw [mem_partitionBipartiteRelaxation_iff, mem_subPolytopeYLeRelaxation_iff]
    dsimp only [iso, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    refine ⟨?_, ?_⟩
    · rintro ⟨h1, h2, h3, hs1, hs2, hge, hst1, hst2⟩
      refine ⟨h1, h2, fun te ↦ ?_, (hslice_sum p.1).mp hs1, (hslice_sum p.2.1).mp hs2, ?_,
        fun t i ↦ ?_, fun t i ↦ ?_⟩
      · simpa using h3 (edgeEquiv te)
      · rwa [Equiv.sum_comp edgeEquiv.symm p.2.2] at hge
      · rw [← hstar_left p t i]
        exact hst1 (t, i)
      · rw [← hstar_right p t i]
        exact hst2 (t, i)
    · rintro ⟨h1, h2, h3, hs1, hs2, hge, hst1, hst2⟩
      refine ⟨h1, h2, fun e ↦ h3 (edgeEquiv.symm e),
        (hslice_sum p.1).mpr hs1, (hslice_sum p.2.1).mpr hs2, ?_,
        fun ⟨t, i⟩ ↦ ?_, fun ⟨t, i⟩ ↦ ?_⟩
      · rwa [Equiv.sum_comp edgeEquiv.symm p.2.2]
      · rw [hstar_left p t i]
        exact hst1 t i
      · rw [hstar_right p t i]
        exact hst2 t i
  have hmain := partitionBipartitePolytope_eq_linear hPTV hPTV hN_left hN_right
  have hiso_hull : convexHull ℝ (iso '' subPolytopeYLeGenerators H T) =
      iso '' convexHull ℝ (subPolytopeYLeGenerators H T) :=
    (LinearMap.image_convexHull iso.toLinearMap (subPolytopeYLeGenerators H T)).symm
  ext p
  rw [← hrel_iff p, ← hmain, partitionBipartitePolytope_def, ← hgen_img,
    hiso_hull, ← subPolytopeYLe_def]
  exact iso.injective.mem_set_image.symm

/-! ### Concrete non-vacuity witness on `SimpleGraph.pathGraph 2` -/

/-- For every positive horizon `T + 1`, the RLT connection sub-polytope
`subPolytopeYLe (SimpleGraph.pathGraph 2) (T + 1)` on the two-vertex path graph is nonempty. -/
theorem subPolytopeYLe_pathGraph_two_nonempty (T : ℕ) :
    (subPolytopeYLe (SimpleGraph.pathGraph 2) (T + 1)).Nonempty := by
  have hadj : (SimpleGraph.pathGraph 2).Adj 0 1 := by
    rw [SimpleGraph.pathGraph_adj]
    exact Or.inl rfl
  let e₀₁ : directedEdges (SimpleGraph.pathGraph 2) :=
    ⟨(0, 1), mem_directedEdges_iff.mpr hadj⟩
  let wp : Fin (T + 1) × Fin 2 → ℝ := fun ti ↦ if ti.2 = 0 then 1 else 0
  let wq : Fin (T + 1) × Fin 2 → ℝ := fun tj ↦ if tj.2 = 1 then 1 else 0
  let y : Fin (T + 1) × directedEdges (SimpleGraph.pathGraph 2) → ℝ :=
    fun te ↦ if te = (0, e₀₁) then 1 else 0
  refine ⟨(wp, wq, y), ?_⟩
  rw [subPolytopeYLe_def]
  refine subset_convexHull ℝ _ ?_
  rw [mem_subPolytopeYLeGenerators_iff]
  refine ⟨fun ti ↦ by simp only [wp]; split_ifs <;> simp,
    fun tj ↦ by simp only [wq]; split_ifs <;> simp,
    fun te ↦ by simp only [y]; split_ifs <;> simp,
    fun t ↦ by simp [wp],
    fun t ↦ by simp [wq],
    ?_,
    fun t e ↦ ?_,
    fun t e ↦ ?_⟩
  · calc
      (1 : ℝ) = y (0, e₀₁) := by simp [y]
      _ ≤ ∑ te : Fin (T + 1) × directedEdges (SimpleGraph.pathGraph 2), y te :=
        Finset.single_le_sum (fun te _ ↦ by simp only [y]; split_ifs <;> norm_num)
          (Finset.mem_univ _)
  · by_cases hte : (t, e) = (0, e₀₁)
    · rcases Prod.mk.inj hte with ⟨rfl, rfl⟩
      simp [y, wp, e₀₁]
    · simp only [y, hte, ↓reduceIte, wp]
      split_ifs <;> norm_num
  · by_cases hte : (t, e) = (0, e₀₁)
    · rcases Prod.mk.inj hte with ⟨rfl, rfl⟩
      simp [y, wq, e₀₁]
    · simp only [y, hte, ↓reduceIte, wq]
      split_ifs <;> norm_num

end Papers.arxiv_2507_12199
