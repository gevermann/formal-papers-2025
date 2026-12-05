module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Abundancy of $z$-\v
   Solt\'es' digraphs", arXiv:2501.00102 (v1), https://arxiv.org/abs/2501.00102v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Boundary
public import PaperLib.Combinatorics.Digraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Foundational Definitions, Circulant Digraphs, and Concrete Šoltés' Digraphs

This module formalizes the foundational definitions, general structural identities, circulant
digraph family, and concrete introductory examples from Stijn Cambie, *"Abundancy of $z$-\v
Solt\'es' digraphs"* (`arXiv:2501.00102v1`), under standard Lean axioms:

1. **Transmissions, total distance, and vertex deletion**:
   out-transmission `outTransmission`, in-transmission `inTransmission`, total distance
   `totalDist`, and vertex-deleted induced subdigraphs `deleteVert`, together with converse
   duality, isomorphism invariance, vertex-transitive balance (`outTransmission D v =
   inTransmission D v` and `totalDist D = |V| * outTransmission D v`), distance monotonicity under
   vertex deletion, and the exact integer detour decomposition `totalDist_sub_totalDist_deleteVert`.
2. **`z`-Šoltés', Šoltés', and negative-Šoltés' digraphs**:
   `IsZSoltesDigraph`, `IsSoltesDigraph`, and `IsNegativeSoltesDigraph` (incorporating looplessness
   and strong connectivity before and after single-vertex deletion so all pairwise shortest-path
   lengths are finite), with converse and isomorphism invariance and single-vertex reduction under
   `Digraph.IsVertexTransitive`.
3. **Circulant digraphs `D(n, S)` and distance certificates**:
   `circulantDigraph n S` on `ZMod n` with arc set `{(i, i - 1)} ∪ {(i, i + k) | k ∈ S}`, shift
   automorphisms `circulantShiftIso`, self-converse negation `circulantNegReverseIso`,
   vertex-transitivity, looplessness, asymmetry (`Digraph.IsOriented`), strong connectivity of
   `D(n, S)` and `D(n, S) \ v` for nonempty `S ⊆ [1, n - 2]`, and the general shortest-path
   certificate `dist_eq_of_step_and_pred`.
4. **Concrete Šoltés' digraphs `D(11, {1})` and `D(85, {4})`**:
   the isomorphism `D(11, {1}) ≅ C_{11}` (`circulant11IsoCycleGraph`), proof that `D(11, {1})` and
   the bidirected 11-cycle are Šoltés' digraphs (`totalDist = 330`), and proof that `D(85, {4})` is
   an oriented Šoltés' digraph (`totalDist = 72250`, `outTransmission 0 = 850`, and distance from
   `1` to `-1` jumping from `2` to `22` upon deleting `0`).

## Main declarations

- `Papers.arxiv_2501_00102.outTransmission`, `Papers.arxiv_2501_00102.inTransmission`,
  `Papers.arxiv_2501_00102.totalDist`, `Papers.arxiv_2501_00102.deleteVert`,
  `Papers.arxiv_2501_00102.totalDist_sub_totalDist_deleteVert`
- `Papers.arxiv_2501_00102.IsZSoltesDigraph`, `Papers.arxiv_2501_00102.IsSoltesDigraph`,
  `Papers.arxiv_2501_00102.IsNegativeSoltesDigraph`
- `Papers.arxiv_2501_00102.circulantDigraph`, `Papers.arxiv_2501_00102.circulantShiftIso`,
  `Papers.arxiv_2501_00102.isVertexTransitive_circulantDigraph`,
  `Papers.arxiv_2501_00102.isStronglyConnected_circulantDigraph`,
  `Papers.arxiv_2501_00102.isStronglyConnected_deleteVert_circulantDigraph`
- `Papers.arxiv_2501_00102.dist_eq_of_step_and_pred`,
  `Papers.arxiv_2501_00102.circulant11IsoCycleGraph`,
  `Papers.arxiv_2501_00102.isSoltesDigraph_circulant_11_1`,
  `Papers.arxiv_2501_00102.isOriented_circulant_85_4`,
  `Papers.arxiv_2501_00102.isSoltesDigraph_circulant_85_4`,
  `Papers.arxiv_2501_00102.dist_circulant_85_4_one_neg_one`,
  `Papers.arxiv_2501_00102.dist_deleteVert_circulant_85_4_one_neg_one`

## Source correspondence

- `SD.tex`:
  - Section 1 (lines 93–96): `IsZSoltesDigraph`, `IsSoltesDigraph`, `IsNegativeSoltesDigraph`.
  - Section 1, Example 3 & Figure 1 (lines 108–158): `circulant11IsoCycleGraph`,
    `isSoltesDigraph_circulant_11_1`, `isOriented_circulant_85_4`, `isSoltesDigraph_circulant_85_4`,
    `dist_circulant_85_4_one_neg_one`, `dist_deleteVert_circulant_85_4_one_neg_one`.
  - Section 2, Preliminaries & Definition 4 (lines 177–188): `outTransmission`, `inTransmission`,
    `totalDist`, `deleteVert`, `totalDist_eq_sum_outTransmission`,
    `totalDist_eq_sum_inTransmission`, `outTransmission_eq_inTransmission_of_isVertexTransitive`,
    `totalDist_sub_totalDist_deleteVert`, `circulantDigraph`.

## Formalization Notes

None in the scope of this module.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2501_00102

/-! ### Section 1: Transmissions, Total Distance, and Vertex Deletion -/

section TransmissionsAndDeletion
variable {V W : Type*}

/-- The out-transmission `σ⁺(v) = ∑ u, d(v, u)` of a vertex `v` in a finite digraph `D`. -/
noncomputable def outTransmission (D : Digraph V) [Fintype V] (v : V) : ℕ := ∑ u : V, D.dist v u

/-- Definitional unfolding of `outTransmission`. -/
lemma outTransmission_def (D : Digraph V) [Fintype V] (v : V) :
    outTransmission D v = ∑ u : V, D.dist v u := rfl

/-- The in-transmission `σ⁻(v) = ∑ u, d(u, v)` of a vertex `v` in a finite digraph `D`. -/
noncomputable def inTransmission (D : Digraph V) [Fintype V] (v : V) : ℕ := ∑ u : V, D.dist u v

/-- Definitional unfolding of `inTransmission`. -/
lemma inTransmission_def (D : Digraph V) [Fintype V] (v : V) :
    inTransmission D v = ∑ u : V, D.dist u v := rfl

/-- The total distance (Wiener index) `W(D) = ∑ (u, v), d(u, v)` of a finite digraph `D`. -/
noncomputable def totalDist (D : Digraph V) [Fintype V] : ℕ := ∑ p : V × V, D.dist p.1 p.2

/-- Definitional unfolding of `totalDist`. -/
lemma totalDist_def (D : Digraph V) [Fintype V] : totalDist D = ∑ p : V × V, D.dist p.1 p.2 := rfl

/-- Total distance equals the sum of out-transmissions over all vertices. -/
theorem totalDist_eq_sum_outTransmission (D : Digraph V) [Fintype V] :
    totalDist D = ∑ v : V, outTransmission D v := by
  simp only [totalDist_def, outTransmission_def, Fintype.sum_prod_type]

/-- Total distance equals the sum of in-transmissions over all vertices. -/
theorem totalDist_eq_sum_inTransmission (D : Digraph V) [Fintype V] :
    totalDist D = ∑ v : V, inTransmission D v := by
  simp only [totalDist_def, inTransmission_def, Fintype.sum_prod_type_right]

/-- Reversing all arcs swaps out-transmission with in-transmission. -/
@[simp] theorem outTransmission_reverse (D : Digraph V) [Fintype V] (v : V) :
    outTransmission D.reverse v = inTransmission D v := by
  simp only [outTransmission_def, inTransmission_def, Digraph.dist_reverse]

/-- Reversing all arcs swaps in-transmission with out-transmission. -/
@[simp] theorem inTransmission_reverse (D : Digraph V) [Fintype V] (v : V) :
    inTransmission D.reverse v = outTransmission D v := by
  simp only [outTransmission_def, inTransmission_def, Digraph.dist_reverse]

/-- Reversing all arcs preserves total distance. -/
@[simp] theorem totalDist_reverse (D : Digraph V) [Fintype V] :
    totalDist D.reverse = totalDist D := by
  rw [totalDist_eq_sum_outTransmission, totalDist_eq_sum_inTransmission]
  simp only [outTransmission_reverse]

/-- Digraph isomorphisms preserve vertex out-transmissions. -/
theorem outTransmission_iso {D : Digraph V} {E : Digraph W} [Fintype V] [Fintype W]
    (φ : D.Iso E) (v : V) : outTransmission E (φ v) = outTransmission D v := by
  rw [outTransmission_def, outTransmission_def, ← φ.toEquiv.sum_comp (fun w ↦ E.dist (φ v) w)]
  exact Finset.sum_congr rfl fun u _ ↦ φ.dist_eq v u

/-- Digraph isomorphisms preserve vertex in-transmissions. -/
theorem inTransmission_iso {D : Digraph V} {E : Digraph W} [Fintype V] [Fintype W]
    (φ : D.Iso E) (v : V) : inTransmission E (φ v) = inTransmission D v := by
  rw [inTransmission_def, inTransmission_def, ← φ.toEquiv.sum_comp (fun w ↦ E.dist w (φ v))]
  exact Finset.sum_congr rfl fun u _ ↦ φ.dist_eq u v

/-- Digraph isomorphisms preserve total distance. -/
theorem totalDist_iso {D : Digraph V} {E : Digraph W} [Fintype V] [Fintype W] (φ : D.Iso E) :
    totalDist E = totalDist D := by
  rw [totalDist_eq_sum_outTransmission, totalDist_eq_sum_outTransmission,
    ← φ.toEquiv.sum_comp (outTransmission E)]
  exact Finset.sum_congr rfl fun v _ ↦ outTransmission_iso φ v

/-- In a vertex-transitive finite digraph, all vertices have equal out-transmission. -/
theorem outTransmission_eq_of_isVertexTransitive {D : Digraph V} [Fintype V]
    (hvt : D.IsVertexTransitive) (u v : V) : outTransmission D u = outTransmission D v := by
  obtain ⟨φ, rfl⟩ := Digraph.isVertexTransitive_iff.mp hvt u v
  exact (outTransmission_iso φ u).symm

/-- In a vertex-transitive finite digraph, all vertices have equal in-transmission. -/
theorem inTransmission_eq_of_isVertexTransitive {D : Digraph V} [Fintype V]
    (hvt : D.IsVertexTransitive) (u v : V) : inTransmission D u = inTransmission D v := by
  obtain ⟨φ, rfl⟩ := Digraph.isVertexTransitive_iff.mp hvt u v
  exact (inTransmission_iso φ u).symm

/-- In a vertex-transitive finite digraph, `W(D) = |V| * σ⁺(v)` for any vertex `v`. -/
theorem totalDist_eq_card_mul_outTransmission {D : Digraph V} [Fintype V]
    (hvt : D.IsVertexTransitive) (v : V) :
    totalDist D = Fintype.card V * outTransmission D v := by
  rw [totalDist_eq_sum_outTransmission]
  calc ∑ u : V, outTransmission D u = ∑ _u : V, outTransmission D v :=
      Finset.sum_congr rfl fun u _ ↦ outTransmission_eq_of_isVertexTransitive hvt u v
    _ = Fintype.card V * outTransmission D v := by simp

/-- In a vertex-transitive finite digraph, `W(D) = |V| * σ⁻(v)` for any vertex `v`. -/
theorem totalDist_eq_card_mul_inTransmission {D : Digraph V} [Fintype V]
    (hvt : D.IsVertexTransitive) (v : V) :
    totalDist D = Fintype.card V * inTransmission D v := by
  rw [totalDist_eq_sum_inTransmission]
  calc ∑ u : V, inTransmission D u = ∑ _u : V, inTransmission D v :=
      Finset.sum_congr rfl fun u _ ↦ inTransmission_eq_of_isVertexTransitive hvt u v
    _ = Fintype.card V * inTransmission D v := by simp

/-- In a vertex-transitive finite digraph, every vertex has equal out-transmission and
in-transmission. -/
theorem outTransmission_eq_inTransmission_of_isVertexTransitive {D : Digraph V} [Fintype V]
    (hvt : D.IsVertexTransitive) (v : V) : outTransmission D v = inTransmission D v :=
  Nat.eq_of_mul_eq_mul_left (Fintype.card_pos_iff.mpr ⟨v⟩)
    ((totalDist_eq_card_mul_outTransmission hvt v).symm.trans
      (totalDist_eq_card_mul_inTransmission hvt v))

/-- The induced subdigraph `D \ v` obtained by deleting a single vertex `v` from `D`. -/
def deleteVert (D : Digraph V) (v : V) : Digraph {u : V // u ≠ v} := D.induce {u : V | u ≠ v}

/-- Definitional unfolding of `deleteVert`. -/
lemma deleteVert_def (D : Digraph V) (v : V) : deleteVert D v = D.induce {u : V | u ≠ v} := rfl

/-- Adjacency in `deleteVert D v` coincides with adjacency in `D` on `{u : V // u ≠ v}`. -/
@[simp, grind =] theorem deleteVert_adj (D : Digraph V) (v : V) (u w : {x : V // x ≠ v}) :
    (deleteVert D v).Adj u w ↔ D.Adj u.1 w.1 := Digraph.induce_adj

/-- Decidability instance for adjacency in `deleteVert D v`. -/
instance instDecidableRelDeleteVertAdj (D : Digraph V) [DecidableRel D.Adj] (v : V) :
    DecidableRel (deleteVert D v).Adj :=
  fun u w ↦ decidable_of_iff (D.Adj u.1 w.1) (deleteVert_adj D v u w).symm

/-- Deleting a vertex commutes with arc reversal. -/
@[simp] theorem reverse_deleteVert (D : Digraph V) (v : V) :
    (deleteVert D v).reverse = deleteVert D.reverse v := Digraph.reverse_induce D {u : V | u ≠ v}

/-- Deleting a vertex preserves looplessness. -/
theorem isLoopless_deleteVert {D : Digraph V} (h : D.IsLoopless) (v : V) :
    (deleteVert D v).IsLoopless := h.induce {u : V | u ≠ v}

/-- Deleting a vertex preserves asymmetry (`Digraph.IsOriented`). -/
theorem isOriented_deleteVert {D : Digraph V} (h : D.IsOriented) (v : V) :
    (deleteVert D v).IsOriented := h.induce {u : V | u ≠ v}

/-- Canonical inclusion embedding `(deleteVert D v).Embedding D`. -/
def deleteVertEmbedding (D : Digraph V) (v : V) : (deleteVert D v).Embedding D where
  toEmbedding := Embedding.subtype _
  map_rel_iff' := by
    intro a b
    exact (deleteVert_adj D v a b).symm

/-- Evaluation of `deleteVertEmbedding` returns the underlying vertex. -/
@[simp] theorem deleteVertEmbedding_apply (D : Digraph V) (v : V) (u : {x : V // x ≠ v}) :
    deleteVertEmbedding D v u = u.1 := rfl

/-- Extended directed distance in `D` never exceeds extended directed distance in `deleteVert D v`.
-/
theorem edist_le_edist_deleteVert (D : Digraph V) (v : V) (u w : {x : V // x ≠ v}) :
    D.edist u.1 w.1 ≤ (deleteVert D v).edist u w :=
  Digraph.Hom.edist_le (deleteVertEmbedding D v).toRelHom u w

/-- When `deleteVert D v` is strongly connected, finite directed distance in `D` is at most finite
directed distance in `deleteVert D v`. -/
theorem dist_le_dist_deleteVert {D : Digraph V} {v : V}
    (hsc : (deleteVert D v).IsStronglyConnected) (u w : {x : V // x ≠ v}) :
    D.dist u.1 w.1 ≤ (deleteVert D v).dist u w := by
  have hle := edist_le_edist_deleteVert D v u w
  have htop : (deleteVert D v).edist u w ≠ ⊤ := hsc.edist_ne_top u w
  rw [Digraph.dist_def, Digraph.dist_def]
  exact ENat.toNat_le_toNat hle htop

/-- Restrict a digraph isomorphism `φ : D.Iso E` to an isomorphism between `deleteVert D v` and
`deleteVert E (φ v)`. -/
def deleteVertIso {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (v : V) :
    (deleteVert D v).Iso (deleteVert E (φ v)) where
  toFun u := ⟨φ u.1, φ.injective.ne u.2⟩
  invFun w := ⟨φ.symm w.1, fun h ↦ w.2 (by simpa [h] using (φ.apply_symm_apply w.1).symm)⟩
  left_inv u := Subtype.ext (φ.symm_apply_apply u.1)
  right_inv w := Subtype.ext (φ.apply_symm_apply w.1)
  map_rel_iff' := by
    intro a b
    simp only [Equiv.coe_fn_mk, deleteVert_adj]
    exact φ.map_rel_iff

/-- Forward evaluation of `deleteVertIso` agrees with `φ` on underlying vertices. -/
@[simp] theorem deleteVertIso_apply_coe {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (v : V)
    (u : {x : V // x ≠ v}) : (deleteVertIso φ v u).1 = φ u.1 := rfl

/-- Inverse evaluation of `deleteVertIso` agrees with `φ.symm` on underlying vertices. -/
@[simp] theorem deleteVertIso_symm_apply_coe {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (v : V)
    (w : {y : W // y ≠ φ v}) : ((deleteVertIso φ v).symm w).1 = φ.symm w.1 := rfl

private theorem reflTransGen_iso {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {u v : V}
    (h : ReflTransGen D.Adj u v) : ReflTransGen E.Adj (φ u) (φ v) := by
  induction h with
  | refl => exact .refl
  | tail _ hadj ih => exact ih.tail (φ.map_rel_iff.mpr hadj)

/-- Digraph isomorphisms preserve and reflect strong connectivity. -/
theorem isStronglyConnected_iff_of_iso {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsStronglyConnected ↔ E.IsStronglyConnected := by
  simp only [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  refine ⟨fun h x y ↦ ?_, fun h u v ↦ ?_⟩
  · simpa using reflTransGen_iso φ (h (φ.symm x) (φ.symm y))
  · simpa using reflTransGen_iso φ.symm (h (φ u) (φ v))

/-- Digraph isomorphisms preserve and reflect strong connectivity of vertex-deleted subdigraphs. -/
theorem isStronglyConnected_deleteVert_iff_of_iso {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (v : V) : (deleteVert D v).IsStronglyConnected ↔ (deleteVert E (φ v)).IsStronglyConnected :=
  isStronglyConnected_iff_of_iso (deleteVertIso φ v)

/-- In a vertex-transitive digraph, strong connectivity of `deleteVert D u` is independent of `u`.
-/
theorem isStronglyConnected_deleteVert_iff_of_isVertexTransitive {D : Digraph V}
    (hvt : D.IsVertexTransitive) (u v : V) :
    (deleteVert D u).IsStronglyConnected ↔ (deleteVert D v).IsStronglyConnected := by
  obtain ⟨φ, rfl⟩ := Digraph.isVertexTransitive_iff.mp hvt u v
  exact isStronglyConnected_deleteVert_iff_of_iso φ u

/-- Digraph isomorphisms preserve total distance of vertex-deleted subdigraphs. -/
theorem totalDist_deleteVert_iso {D : Digraph V} {E : Digraph W} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (φ : D.Iso E) (v : V) :
    totalDist (deleteVert E (φ v)) = totalDist (deleteVert D v) :=
  totalDist_iso (deleteVertIso φ v)

/-- In a vertex-transitive finite digraph, `totalDist (deleteVert D u)` is independent of `u`. -/
theorem totalDist_deleteVert_eq_of_isVertexTransitive {D : Digraph V} [Fintype V] [DecidableEq V]
    (hvt : D.IsVertexTransitive) (u v : V) :
    totalDist (deleteVert D u) = totalDist (deleteVert D v) := by
  obtain ⟨φ, rfl⟩ := Digraph.isVertexTransitive_iff.mp hvt u v
  exact (totalDist_deleteVert_iso φ u).symm

private lemma sum_univ_eq_add_sum_ne [Fintype V] [DecidableEq V] {M : Type*} [AddCommMonoid M]
    (v : V) (f : V → M) :
    ∑ x : V, f x = f v + ∑ u : {x : V // x ≠ v}, f u.1 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ v)]
  congr 1
  exact Finset.sum_subtype (Finset.univ.erase v) (fun _ ↦ by simp) f

/-- Decomposing `totalDist D` around a vertex `v` separates `outTransmission D v`,
`inTransmission D v`, and the sum of `D`-distances over ordered pairs avoiding `v`. -/
theorem totalDist_eq_outTransmission_add_inTransmission_add_sum (D : Digraph V)
    [Fintype V] [DecidableEq V] (v : V) :
    totalDist D = outTransmission D v + inTransmission D v +
      ∑ u : {x : V // x ≠ v}, ∑ w : {x : V // x ≠ v}, D.dist u.1 w.1 := by
  rw [totalDist_eq_sum_outTransmission, sum_univ_eq_add_sum_ne v (outTransmission D)]
  have hsplit : ∀ u : {x : V // x ≠ v},
      outTransmission D u.1 = D.dist u.1 v + ∑ w : {x : V // x ≠ v}, D.dist u.1 w.1 :=
    fun u ↦ sum_univ_eq_add_sum_ne v (D.dist u.1)
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hin : inTransmission D v = ∑ u : {x : V // x ≠ v}, D.dist u.1 v := by
    rw [inTransmission_def, sum_univ_eq_add_sum_ne v (fun u ↦ D.dist u v), Digraph.dist_self,
      zero_add]
  rw [← hin, add_assoc]

/-- **Vertex-deletion detour identity**: for any finite digraph `D` and vertex `v`,
`W(D) - W(D \ v)` equals `σ⁺(v) + σ⁻(v)` minus the sum of pairwise distance increases
`d_{D \ v}(u, w) - d_D(u, w)` over `u, w ≠ v`. -/
theorem totalDist_sub_totalDist_deleteVert (D : Digraph V) [Fintype V] [DecidableEq V] (v : V) :
    (totalDist D : ℤ) - (totalDist (deleteVert D v) : ℤ) =
      (outTransmission D v : ℤ) + (inTransmission D v : ℤ) -
        ∑ u : {x : V // x ≠ v}, ∑ w : {x : V // x ≠ v},
          (((deleteVert D v).dist u w : ℤ) - (D.dist u.1 w.1 : ℤ)) := by
  have hD := totalDist_eq_outTransmission_add_inTransmission_add_sum D v
  have hDel : totalDist (deleteVert D v) =
      ∑ u : {x : V // x ≠ v}, ∑ w : {x : V // x ≠ v}, (deleteVert D v).dist u w := by
    rw [totalDist_def, Fintype.sum_prod_type]
  have hsub : ∑ u : {x : V // x ≠ v}, ∑ w : {x : V // x ≠ v},
        (((deleteVert D v).dist u w : ℤ) - (D.dist u.1 w.1 : ℤ)) =
      (∑ u : {x : V // x ≠ v}, ∑ w : {x : V // x ≠ v}, ((deleteVert D v).dist u w : ℤ)) -
        ∑ u : {x : V // x ≠ v}, ∑ w : {x : V // x ≠ v}, (D.dist u.1 w.1 : ℤ) := by
    simp_rw [Finset.sum_sub_distrib]
  rw [hD, hDel, hsub]
  push_cast
  ring

/-- Vertex-transitive specialization of `totalDist_sub_totalDist_deleteVert`, replacing
`σ⁺(v) + σ⁻(v)` by `2 * σ⁺(v)`. -/
theorem totalDist_sub_totalDist_deleteVert_of_isVertexTransitive {D : Digraph V}
    [Fintype V] [DecidableEq V] (hvt : D.IsVertexTransitive) (v : V) :
    (totalDist D : ℤ) - (totalDist (deleteVert D v) : ℤ) =
      2 * (outTransmission D v : ℤ) -
        ∑ u : {x : V // x ≠ v}, ∑ w : {x : V // x ≠ v},
          (((deleteVert D v).dist u w : ℤ) - (D.dist u.1 w.1 : ℤ)) := by
  rw [totalDist_sub_totalDist_deleteVert,
    ← outTransmission_eq_inTransmission_of_isVertexTransitive hvt v]
  ring

end TransmissionsAndDeletion

/-! ### Section 2: `z`-Šoltés', Šoltés', and Negative-Šoltés' Digraphs -/

section SoltesPredicates
variable {V W : Type*}

/-- A finite digraph `D` is a **`z`-Šoltés' digraph** (`z : ℤ`) if it is loopless, strongly
connected, remains strongly connected upon deleting any single vertex `v`, and satisfies
`W(D) - W(D \ v) = z` for every `v : V`. -/
def IsZSoltesDigraph (D : Digraph V) [Fintype V] [DecidableEq V] (z : ℤ) : Prop :=
  D.IsLoopless ∧ D.IsStronglyConnected ∧ (∀ v : V, (deleteVert D v).IsStronglyConnected) ∧
    ∀ v : V, (totalDist D : ℤ) - (totalDist (deleteVert D v) : ℤ) = z

/-- Definitional unfolding of `IsZSoltesDigraph`. -/
lemma isZSoltesDigraph_def (D : Digraph V) [Fintype V] [DecidableEq V] (z : ℤ) :
    IsZSoltesDigraph D z = (D.IsLoopless ∧ D.IsStronglyConnected ∧
      (∀ v : V, (deleteVert D v).IsStronglyConnected) ∧
      ∀ v : V, (totalDist D : ℤ) - (totalDist (deleteVert D v) : ℤ) = z) := rfl

/-- Logical characterization of `IsZSoltesDigraph`. -/
@[grind =] theorem isZSoltesDigraph_iff {D : Digraph V} [Fintype V] [DecidableEq V] {z : ℤ} :
    IsZSoltesDigraph D z ↔ D.IsLoopless ∧ D.IsStronglyConnected ∧
      (∀ v : V, (deleteVert D v).IsStronglyConnected) ∧
      ∀ v : V, (totalDist D : ℤ) - (totalDist (deleteVert D v) : ℤ) = z := .rfl

/-- Every `z`-Šoltés' digraph is loopless. -/
theorem IsZSoltesDigraph.isLoopless {D : Digraph V} [Fintype V] [DecidableEq V] {z : ℤ}
    (h : IsZSoltesDigraph D z) : D.IsLoopless := h.1

/-- Every `z`-Šoltés' digraph is strongly connected. -/
theorem IsZSoltesDigraph.isStronglyConnected {D : Digraph V} [Fintype V] [DecidableEq V] {z : ℤ}
    (h : IsZSoltesDigraph D z) : D.IsStronglyConnected := h.2.1

/-- Deleting any vertex from a `z`-Šoltés' digraph yields a strongly connected digraph. -/
theorem IsZSoltesDigraph.isStronglyConnected_deleteVert {D : Digraph V} [Fintype V] [DecidableEq V]
    {z : ℤ} (h : IsZSoltesDigraph D z) (v : V) : (deleteVert D v).IsStronglyConnected := h.2.2.1 v

/-- Deleting any vertex from a `z`-Šoltés' digraph decreases total distance by `z`. -/
theorem IsZSoltesDigraph.totalDist_sub_totalDist_deleteVert {D : Digraph V} [Fintype V]
    [DecidableEq V] {z : ℤ} (h : IsZSoltesDigraph D z) (v : V) :
    (totalDist D : ℤ) - (totalDist (deleteVert D v) : ℤ) = z := h.2.2.2 v

/-- A finite digraph `D` is a **Šoltés' digraph** if it is a `0`-Šoltés' digraph (`W(D) = W(D \ v)`
for every vertex `v`). -/
def IsSoltesDigraph (D : Digraph V) [Fintype V] [DecidableEq V] : Prop := IsZSoltesDigraph D 0

/-- Definitional unfolding of `IsSoltesDigraph`. -/
lemma isSoltesDigraph_def (D : Digraph V) [Fintype V] [DecidableEq V] :
    IsSoltesDigraph D = IsZSoltesDigraph D 0 := rfl

/-- Characterization of `IsSoltesDigraph` in terms of equality of `ℕ`-valued total distances. -/
@[simp, grind =] theorem isSoltesDigraph_iff {D : Digraph V} [Fintype V] [DecidableEq V] :
    IsSoltesDigraph D ↔ D.IsLoopless ∧ D.IsStronglyConnected ∧
      (∀ v : V, (deleteVert D v).IsStronglyConnected) ∧
      ∀ v : V, totalDist D = totalDist (deleteVert D v) := by
  simp only [isSoltesDigraph_def, isZSoltesDigraph_iff, sub_eq_zero, Nat.cast_inj]

/-- Deleting any vertex from a Šoltés' digraph preserves total distance. -/
theorem IsSoltesDigraph.totalDist_eq_totalDist_deleteVert {D : Digraph V} [Fintype V]
    [DecidableEq V] (h : IsSoltesDigraph D) (v : V) :
    totalDist D = totalDist (deleteVert D v) := (isSoltesDigraph_iff.mp h).2.2.2 v

/-- A finite digraph `D` is a **negative-Šoltés' digraph** if it is a `z`-Šoltés' digraph for some
`z ≤ 0`. -/
def IsNegativeSoltesDigraph (D : Digraph V) [Fintype V] [DecidableEq V] : Prop :=
  ∃ z : ℤ, z ≤ 0 ∧ IsZSoltesDigraph D z

/-- Definitional unfolding of `IsNegativeSoltesDigraph`. -/
lemma isNegativeSoltesDigraph_def (D : Digraph V) [Fintype V] [DecidableEq V] :
    IsNegativeSoltesDigraph D = ∃ z : ℤ, z ≤ 0 ∧ IsZSoltesDigraph D z := rfl

/-- Logical characterization of `IsNegativeSoltesDigraph`. -/
@[simp, grind =] theorem isNegativeSoltesDigraph_iff {D : Digraph V} [Fintype V] [DecidableEq V] :
    IsNegativeSoltesDigraph D ↔ ∃ z : ℤ, z ≤ 0 ∧ IsZSoltesDigraph D z := .rfl

/-- Every Šoltés' digraph is a negative-Šoltés' digraph (`z = 0`). -/
theorem IsSoltesDigraph.isNegativeSoltesDigraph {D : Digraph V} [Fintype V] [DecidableEq V]
    (h : IsSoltesDigraph D) : IsNegativeSoltesDigraph D := ⟨0, le_rfl, h⟩

/-- Arc reversal preserves the `z`-Šoltés' property. -/
theorem IsZSoltesDigraph.reverse {D : Digraph V} [Fintype V] [DecidableEq V] {z : ℤ}
    (h : IsZSoltesDigraph D z) : IsZSoltesDigraph D.reverse z := by
  refine ⟨Digraph.isLoopless_reverse_iff.mpr h.1, h.2.1.reverse, fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [← reverse_deleteVert]; exact (h.2.2.1 v).reverse
  · rw [totalDist_reverse, ← reverse_deleteVert, totalDist_reverse]; exact h.2.2.2 v

/-- Arc reversal preserves the Šoltés' property. -/
theorem IsSoltesDigraph.reverse {D : Digraph V} [Fintype V] [DecidableEq V]
    (h : IsSoltesDigraph D) : IsSoltesDigraph D.reverse := IsZSoltesDigraph.reverse h

/-- Arc reversal preserves the negative-Šoltés' property. -/
theorem IsNegativeSoltesDigraph.reverse {D : Digraph V} [Fintype V] [DecidableEq V]
    (h : IsNegativeSoltesDigraph D) : IsNegativeSoltesDigraph D.reverse :=
  let ⟨z, hz, hD⟩ := h; ⟨z, hz, hD.reverse⟩

/-- Digraph isomorphisms transport `IsZSoltesDigraph`. -/
theorem IsZSoltesDigraph.iso {D : Digraph V} {E : Digraph W} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {z : ℤ} (h : IsZSoltesDigraph D z) (φ : D.Iso E) :
    IsZSoltesDigraph E z := by
  refine ⟨φ.isLoopless_iff.mp h.1, (isStronglyConnected_iff_of_iso φ).mp h.2.1, fun w ↦ ?_,
    fun w ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := φ.surjective w
    exact (isStronglyConnected_deleteVert_iff_of_iso φ v).mp (h.2.2.1 v)
  · obtain ⟨v, rfl⟩ := φ.surjective w
    rw [totalDist_iso φ, totalDist_deleteVert_iso φ v]; exact h.2.2.2 v

/-- Digraph isomorphisms transport `IsSoltesDigraph`. -/
theorem IsSoltesDigraph.iso {D : Digraph V} {E : Digraph W} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (h : IsSoltesDigraph D) (φ : D.Iso E) :
    IsSoltesDigraph E := IsZSoltesDigraph.iso h φ

/-- Digraph isomorphisms transport `IsNegativeSoltesDigraph`. -/
theorem IsNegativeSoltesDigraph.iso {D : Digraph V} {E : Digraph W} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (h : IsNegativeSoltesDigraph D) (φ : D.Iso E) :
    IsNegativeSoltesDigraph E := let ⟨z, hz, hD⟩ := h; ⟨z, hz, hD.iso φ⟩

/-- On a vertex-transitive finite digraph, checking `IsZSoltesDigraph D z` reduces to verifying
strong connectivity of `deleteVert D v₀` and `W(D) - W(D \ v₀) = z` at a single vertex `v₀`. -/
theorem isZSoltesDigraph_of_isVertexTransitive {D : Digraph V} [Fintype V] [DecidableEq V]
    (hvt : D.IsVertexTransitive) (v₀ : V) {z : ℤ}
    (hloop : D.IsLoopless) (hsc : D.IsStronglyConnected)
    (hscDel : (deleteVert D v₀).IsStronglyConnected)
    (hdiff : (totalDist D : ℤ) - (totalDist (deleteVert D v₀) : ℤ) = z) :
    IsZSoltesDigraph D z := by
  refine ⟨hloop, hsc, fun v ↦ ?_, fun v ↦ ?_⟩
  · exact (isStronglyConnected_deleteVert_iff_of_isVertexTransitive hvt v₀ v).mp hscDel
  · rw [← totalDist_deleteVert_eq_of_isVertexTransitive hvt v₀ v]; exact hdiff

/-- On a vertex-transitive finite digraph, checking `IsSoltesDigraph D` reduces to verifying
strong connectivity of `deleteVert D v₀` and `W(D) = W(D \ v₀)` at a single vertex `v₀`. -/
theorem isSoltesDigraph_of_isVertexTransitive {D : Digraph V} [Fintype V] [DecidableEq V]
    (hvt : D.IsVertexTransitive) (v₀ : V)
    (hloop : D.IsLoopless) (hsc : D.IsStronglyConnected)
    (hscDel : (deleteVert D v₀).IsStronglyConnected)
    (heq : totalDist D = totalDist (deleteVert D v₀)) : IsSoltesDigraph D :=
  isZSoltesDigraph_of_isVertexTransitive hvt v₀ hloop hsc hscDel (by simp [heq])

end SoltesPredicates

/-! ### Section 3: Circulant Digraphs `D(n, S)` and Shortest-Path Certificates -/

section CirculantDigraph

/-- The circulant digraph `D(n, S)` on `ZMod n` with directed arcs `(i, i - 1)` and `(i, i + k)`
for `k ∈ S` (adding `-1` to the positive jump set `S`). -/
def circulantDigraph (n : ℕ) (S : Finset ℕ) : Digraph (ZMod n) where
  Adj i j := j = i - 1 ∨ ∃ k ∈ S, j = i + (k : ZMod n)

/-- Definitional unfolding of `circulantDigraph`. -/
lemma circulantDigraph_def (n : ℕ) (S : Finset ℕ) :
    circulantDigraph n S = ⟨fun i j ↦ j = i - 1 ∨ ∃ k ∈ S, j = i + (k : ZMod n)⟩ := rfl

/-- Adjacency characterization for `circulantDigraph n S`. -/
@[simp, grind =] theorem circulantDigraph_adj (n : ℕ) (S : Finset ℕ) (i j : ZMod n) :
    (circulantDigraph n S).Adj i j ↔ j = i - 1 ∨ ∃ k ∈ S, j = i + (k : ZMod n) := .rfl

/-- Difference-set characterization of adjacency in `circulantDigraph n S`: `j - i ∈ {-1} ∪ S` in
`ZMod n`. -/
theorem circulantDigraph_adj_iff_sub (n : ℕ) (S : Finset ℕ) (i j : ZMod n) :
    (circulantDigraph n S).Adj i j ↔ j - i = -1 ∨ ∃ k ∈ S, j - i = (k : ZMod n) := by
  rw [circulantDigraph_adj]
  refine or_congr ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    (exists_congr fun k ↦ and_congr_right fun _ ↦
      ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩)

/-- Decidability instance for adjacency in `circulantDigraph n S`. -/
instance instDecidableRelCirculantDigraphAdj (n : ℕ) (S : Finset ℕ) :
    DecidableRel (circulantDigraph n S).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (j = i - 1 ∨ ∃ k ∈ S, j = i + (k : ZMod n)))

/-- `circulantDigraph n` is monotone with respect to subset inclusion of jump sets. -/
@[gcongr, mono] theorem circulantDigraph_mono (n : ℕ) {S T : Finset ℕ} (hST : S ⊆ T) :
    circulantDigraph n S ≤ circulantDigraph n T :=
  fun _ _ h ↦ h.imp id fun ⟨k, hk, heq⟩ ↦ ⟨k, hST hk, heq⟩

/-- Additive translation `x ↦ x + a` as an automorphism of `circulantDigraph n S`. -/
def circulantShiftIso (n : ℕ) (S : Finset ℕ) (a : ZMod n) :
    (circulantDigraph n S).Iso (circulantDigraph n S) where
  toFun x := x + a
  invFun x := x - a
  left_inv x := add_sub_cancel_right x a
  right_inv x := sub_add_cancel x a
  map_rel_iff' := by
    intro i j
    simp only [Equiv.coe_fn_mk, circulantDigraph_adj]
    constructor <;> rintro (h | ⟨k, hk, h⟩)
    · left; linear_combination h
    · right; exact ⟨k, hk, by linear_combination h⟩
    · left; linear_combination h
    · right; exact ⟨k, hk, by linear_combination h⟩

/-- Forward evaluation of `circulantShiftIso` acts by `x ↦ x + a`. -/
@[simp] theorem circulantShiftIso_apply (n : ℕ) (S : Finset ℕ) (a x : ZMod n) :
    circulantShiftIso n S a x = x + a := rfl

/-- Inverse evaluation of `circulantShiftIso` acts by `x ↦ x - a`. -/
@[simp] theorem circulantShiftIso_symm_apply (n : ℕ) (S : Finset ℕ) (a x : ZMod n) :
    (circulantShiftIso n S a).symm x = x - a := rfl

/-- Negation `x ↦ -x` gives a digraph isomorphism from `circulantDigraph n S` to its converse. -/
def circulantNegReverseIso (n : ℕ) (S : Finset ℕ) :
    (circulantDigraph n S).Iso (circulantDigraph n S).reverse where
  toEquiv := Equiv.neg (ZMod n)
  map_rel_iff' := by
    intro i j
    simp only [Equiv.neg_apply, Digraph.reverse_adj, circulantDigraph_adj]
    constructor <;> rintro (h | ⟨k, hk, h⟩)
    · left; linear_combination h
    · right; exact ⟨k, hk, by linear_combination h⟩
    · left; linear_combination h
    · right; exact ⟨k, hk, by linear_combination h⟩

/-- Every circulant digraph `circulantDigraph n S` is vertex-transitive. -/
theorem isVertexTransitive_circulantDigraph (n : ℕ) (S : Finset ℕ) :
    (circulantDigraph n S).IsVertexTransitive := fun u v ↦
  ⟨circulantShiftIso n S (v - u), add_sub_cancel u v⟩

/-- `circulantDigraph n S` is loopless whenever `2 ≤ n` and every `k ∈ S` satisfies
`1 ≤ k ≤ n - 1`. -/
theorem isLoopless_circulantDigraph {n : ℕ} {S : Finset ℕ} (hn : 2 ≤ n)
    (hS : ∀ k ∈ S, 1 ≤ k ∧ k ≤ n - 1) :
    (circulantDigraph n S).IsLoopless := by
  rw [Digraph.isLoopless_iff]
  rintro v (h1 | ⟨k, hk, heq⟩)
  · have hzero : ((1 : ℕ) : ZMod n) = 0 := by
      push_cast
      linear_combination h1
    have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp hzero
    exact absurd (Nat.le_of_dvd Nat.one_pos hdvd) (by omega)
  · obtain ⟨hk1, hkn⟩ := hS k hk
    have hzero : (k : ZMod n) = 0 := by linear_combination -heq
    have hdvd : n ∣ k := (ZMod.natCast_eq_zero_iff k n).mp hzero
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)

/-- For `3 ≤ n` and `S ⊆ [1, n - 2]`, `circulantDigraph n S` is oriented (asymmetric) if and only
if `1 ∉ S` and `(k + l) % n ≠ 0` for all `k, l ∈ S`. -/
theorem isOriented_circulantDigraph_iff {n : ℕ} {S : Finset ℕ} (hn : 3 ≤ n)
    (hS : ∀ k ∈ S, 1 ≤ k ∧ k ≤ n - 2) :
    (circulantDigraph n S).IsOriented ↔
      1 ∉ S ∧ ∀ k ∈ S, ∀ l ∈ S, (k + l) % n ≠ 0 := by
  rw [Digraph.isOriented_iff]
  constructor
  · refine fun hor ↦ ⟨fun h1 ↦ ?_, fun k hk l hl hmod ↦ ?_⟩
    · have hadj01 : (circulantDigraph n S).Adj 0 1 := .inr ⟨1, h1, by simp⟩
      have hadj10 : (circulantDigraph n S).Adj 1 0 := .inl (by ring)
      exact hor hadj01 hadj10
    · have hdvd : n ∣ k + l := Nat.dvd_of_mod_eq_zero hmod
      have hzero : ((k + l : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff (k + l) n).mpr hdvd
      have hadj1 : (circulantDigraph n S).Adj 0 (k : ZMod n) := .inr ⟨k, hk, by simp⟩
      have hadj2 : (circulantDigraph n S).Adj (k : ZMod n) 0 :=
        .inr ⟨l, hl, by simpa [Nat.cast_add] using hzero.symm⟩
      exact hor hadj1 hadj2
  · rintro ⟨h1, hsum⟩ i j hij hji
    rcases hij with hij | ⟨k, hk, hij⟩ <;> rcases hji with hji | ⟨l, hl, hji⟩
    · have hzero : ((2 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination hij + hji
      have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp hzero
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    · obtain ⟨hl1, hln⟩ := hS l hl
      have hl2 : 2 ≤ l := by
        by_contra hlt
        have heq1 : l = 1 := by omega
        exact h1 (heq1 ▸ hl)
      have hzero : ((l - 1 : ℕ) : ZMod n) = 0 := by
        rw [Nat.cast_sub (by omega)]; push_cast; linear_combination -(hij + hji)
      have hdvd : n ∣ l - 1 := (ZMod.natCast_eq_zero_iff (l - 1) n).mp hzero
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    · obtain ⟨hk1, hkn⟩ := hS k hk
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have heq1 : k = 1 := by omega
        exact h1 (heq1 ▸ hk)
      have hzero : ((k - 1 : ℕ) : ZMod n) = 0 := by
        rw [Nat.cast_sub (by omega)]; push_cast; linear_combination -(hij + hji)
      have hdvd : n ∣ k - 1 := (ZMod.natCast_eq_zero_iff (k - 1) n).mp hzero
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    · have hzero : ((k + l : ℕ) : ZMod n) = 0 := by push_cast; linear_combination -(hij + hji)
      have hdvd : n ∣ k + l := (ZMod.natCast_eq_zero_iff (k + l) n).mp hzero
      exact hsum k hk l hl (Nat.mod_eq_zero_of_dvd hdvd)

/-- Sufficient conditions for `circulantDigraph n S` to be oriented (asymmetric). -/
theorem isOriented_circulantDigraph {n : ℕ} {S : Finset ℕ} (hn : 3 ≤ n)
    (hS : ∀ k ∈ S, 1 ≤ k ∧ k ≤ n - 2) (h1 : 1 ∉ S)
    (hsum : ∀ k ∈ S, ∀ l ∈ S, (k + l) % n ≠ 0) :
    (circulantDigraph n S).IsOriented :=
  (isOriented_circulantDigraph_iff hn hS).mpr ⟨h1, hsum⟩

/-- Every circulant digraph `circulantDigraph n S` with `n ≠ 0` is strongly connected (even when
`S = ∅`, via the `-1` cycle). -/
theorem isStronglyConnected_circulantDigraph (n : ℕ) [NeZero n] (S : Finset ℕ) :
    (circulantDigraph n S).IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  have hstep : ∀ (u : ZMod n) (m : ℕ),
      ReflTransGen (circulantDigraph n S).Adj u (u - (m : ZMod n)) := by
    intro u m
    induction m with
    | zero => simpa only [Nat.cast_zero, sub_zero] using ReflTransGen.refl
    | succ m ih =>
      refine ih.tail (.inl ?_)
      push_cast
      ring
  intro u v
  simpa [ZMod.natCast_zmod_val, sub_sub_cancel] using hstep u (u - v).val

private lemma natCast_ne_zero_of_Icc {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) :
    (m : ZMod n) ≠ 0 := by
  intro h
  have hdvd : n ∣ m := (ZMod.natCast_eq_zero_iff m n).mp h
  exact absurd (Nat.le_of_dvd hm1 hdvd) (by omega)

private lemma zmod_val_pos_of_ne_zero {n : ℕ} [NeZero n] {x : ZMod n} (hx : x ≠ 0) :
    1 ≤ x.val :=
  Nat.pos_of_ne_zero fun h ↦ hx (ZMod.val_injective n (h.trans ZMod.val_zero.symm))

/-- For `3 ≤ n` and any nonempty jump set `S ⊆ [1, n - 2]`, deleting any vertex `v` from
`circulantDigraph n S` yields a strongly connected digraph. -/
theorem isStronglyConnected_deleteVert_circulantDigraph {n : ℕ} {S : Finset ℕ}
    (hn : 3 ≤ n) (hSne : S.Nonempty) (hS : ∀ k ∈ S, 1 ≤ k ∧ k ≤ n - 2) (v : ZMod n) :
    (deleteVert (circulantDigraph n S) v).IsStronglyConnected := by
  have : NeZero n := ⟨by omega⟩
  suffices h0 : (deleteVert (circulantDigraph n S) 0).IsStronglyConnected by
    have hshift :=
      (isStronglyConnected_deleteVert_iff_of_iso (circulantShiftIso n S v) 0).mp h0
    rw [circulantShiftIso_apply, zero_add] at hshift
    exact hshift
  obtain ⟨k, hkS⟩ := hSne
  obtain ⟨hk1, hkn⟩ := hS k hkS
  let mkPos (m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) : {x : ZMod n // x ≠ 0} :=
    ⟨(m : ZMod n), natCast_ne_zero_of_Icc hm1 (by omega)⟩
  have hdown : ∀ {a b : ℕ} (ha1 : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n - 1),
      ReflTransGen (deleteVert (circulantDigraph n S) 0).Adj
        (mkPos b (by omega) hbn) (mkPos a ha1 (by omega)) := by
    intro a b ha1 hab hbn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact .refl
    | succ d ih =>
      have hadj : (deleteVert (circulantDigraph n S) 0).Adj
          (mkPos (a + d + 1) (by omega) hbn) (mkPos (a + d) (by omega) (by omega)) := by
        rw [deleteVert_adj, circulantDigraph_adj]
        left
        simp only [mkPos, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      exact ReflTransGen.head hadj (ih (by omega) (by omega))
  have hup_high : ∀ r : ℕ, ∀ (hr1 : 1 ≤ r) (hrn : r ≤ n - 1),
      ∃ r' : ℕ, ∃ (hr'1 : n - k ≤ r') (hr'n : r' ≤ n - 1),
        ReflTransGen (deleteVert (circulantDigraph n S) 0).Adj
          (mkPos r hr1 hrn) (mkPos r' (by omega) hr'n) := by
    intro r
    induction hgap : (n - 1) - r using Nat.strongRecOn generalizing r with
    | ind m ih =>
      intro hr1 hrn
      by_cases hrk : n - k ≤ r
      · exact ⟨r, hrk, hrn, .refl⟩
      · have hrk_le : r + k ≤ n - 1 := by omega
        have hadj : (deleteVert (circulantDigraph n S) 0).Adj
            (mkPos r hr1 hrn) (mkPos (r + k) (by omega) hrk_le) := by
          rw [deleteVert_adj, circulantDigraph_adj]
          exact .inr ⟨k, hkS, by simp [mkPos, Nat.cast_add]⟩
        obtain ⟨r', hr'1, hr'n, hwalk⟩ :=
          ih ((n - 1) - (r + k)) (by omega) (r + k) rfl (by omega) hrk_le
        exact ⟨r', hr'1, hr'n, ReflTransGen.head hadj hwalk⟩
  obtain ⟨r', hr'1, hr'n, h1_to_r'⟩ := hup_high 1 (by omega) (by omega)
  have hs_adj : (deleteVert (circulantDigraph n S) 0).Adj
      (mkPos (n - 1 - k) (by omega) (by omega)) (mkPos (n - 1) (by omega) le_rfl) := by
    rw [deleteVert_adj, circulantDigraph_adj]
    refine .inr ⟨k, hkS, ?_⟩
    simp only [mkPos, ← Nat.cast_add]
    congr 1; omega
  have h1_to_top : ReflTransGen (deleteVert (circulantDigraph n S) 0).Adj
      (mkPos 1 (by omega) (by omega)) (mkPos (n - 1) (by omega) le_rfl) :=
    (h1_to_r'.trans (hdown (by omega) (by omega) hr'n)).tail hs_adj
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  intro u w
  have hu1 : 1 ≤ u.1.val := zmod_val_pos_of_ne_zero u.2
  have hun : u.1.val ≤ n - 1 := Nat.le_sub_one_of_lt u.1.val_lt
  have hw1 : 1 ≤ w.1.val := zmod_val_pos_of_ne_zero w.2
  have hwn : w.1.val ≤ n - 1 := Nat.le_sub_one_of_lt w.1.val_lt
  have hu_eq : mkPos u.1.val hu1 hun = u := Subtype.ext (ZMod.natCast_zmod_val u.1)
  have hw_eq : mkPos w.1.val hw1 hwn = w := Subtype.ext (ZMod.natCast_zmod_val w.1)
  rw [← hu_eq, ← hw_eq]
  exact (hdown (by omega) hu1 hun).trans (h1_to_top.trans (hdown hw1 hwn le_rfl))

/-- **Shortest-path distance certificate** (`ℕ∞` form): if `d : V → ℕ` vanishes at `s`, increases
by at most `1` along every arc of `D`, and admits an arc predecessor `d u + 1 = d w` for every
`w ≠ s`, then `D.edist s w = d w` for all `w : V`. -/
theorem edist_eq_of_step_and_pred {V : Type*} {D : Digraph V} {s : V} {d : V → ℕ}
    (hzero : d s = 0)
    (hstep : ∀ u w : V, D.Adj u w → d w ≤ d u + 1)
    (hpred : ∀ w : V, w ≠ s → ∃ u : V, D.Adj u w ∧ d u + 1 = d w) (w : V) :
    D.edist s w = d w := by
  refine le_antisymm ?_ ?_
  · induction hn : d w using Nat.strongRecOn generalizing w with
    | ind m ih =>
      rcases eq_or_ne w s with rfl | hne
      · simp
      · obtain ⟨u, hadj, hdu⟩ := hpred w hne
        have hlt : d u < m := by omega
        have hle := ih (d u) hlt u rfl
        calc
          D.edist s w ≤ D.edist s u + D.edist u w := D.edist_triangle s u w
          _ ≤ (d u : ℕ∞) + 1 := add_le_add hle (Digraph.edist_le_of_adj hadj)
          _ = ((d u + 1 : ℕ) : ℕ∞) := by push_cast; rfl
          _ = m := by rw [hdu, hn]
  · have hwalk : ∀ {x y : V} (p : TauCeti.ArrowWalk D.AdjHom x y), d y ≤ d x + p.length := by
      intro x y p
      induction p with
      | nil => simp
      | @cons a b q e ih =>
        have hab : d b ≤ d a + 1 := hstep a b e.down
        change d b ≤ d x + (TauCeti.ArrowWalk.length q + 1)
        omega
    rw [Digraph.edist_def]
    refine le_iInf fun p ↦ Nat.cast_le.mpr ?_
    have hp := hwalk p
    omega

/-- **Shortest-path distance certificate** (`ℕ` form): under the hypotheses of
`edist_eq_of_step_and_pred`, `D.dist s w = d w` for all `w : V`. -/
theorem dist_eq_of_step_and_pred {V : Type*} {D : Digraph V} {s : V} {d : V → ℕ}
    (hzero : d s = 0)
    (hstep : ∀ u w : V, D.Adj u w → d w ≤ d u + 1)
    (hpred : ∀ w : V, w ≠ s → ∃ u : V, D.Adj u w ∧ d u + 1 = d w) (w : V) :
    D.dist s w = d w := by
  rw [Digraph.dist_def, edist_eq_of_step_and_pred hzero hstep hpred w, ENat.toNat_natCast]

end CirculantDigraph

/-! ### Section 4: Concrete Šoltés' Digraphs `D(11, {1})` and `D(85, {4})` -/

section ConcreteExamples

private lemma zmod_val_sub_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (x : ZMod n) :
    (x - 1).val = if x.val = 0 then n - 1 else x.val - 1 := by
  have hxlt := x.val_lt
  split_ifs with hx0
  · have hx : x = 0 := ZMod.val_injective n (hx0.trans ZMod.val_zero.symm)
    subst hx
    have hcast : (-1 : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
    rw [zero_sub, hcast, ZMod.val_natCast_of_lt (by omega)]
  · have hcast : x - 1 = ((x.val - 1 : ℕ) : ZMod n) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, Nat.cast_one]
    rw [hcast, ZMod.val_natCast_of_lt (by omega)]

private lemma zmod_val_add_nat {n k : ℕ} [NeZero n] (hk : k < n) (x : ZMod n) :
    (x + (k : ZMod n)).val = if x.val + k < n then x.val + k else x.val + k - n := by
  have hxlt := x.val_lt
  have hcast : x + (k : ZMod n) = ((x.val + k : ℕ) : ZMod n) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
  rw [hcast]
  split_ifs with hlt
  · exact ZMod.val_natCast_of_lt hlt
  · have hsub : ((x.val + k : ℕ) : ZMod n) = ((x.val + k - n : ℕ) : ZMod n) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, sub_zero]
    rw [hsub, ZMod.val_natCast_of_lt (by omega)]

private def finEquivNeZero (m : ℕ) : Fin m ≃ {x : ZMod (m + 1) // x ≠ 0} where
  toFun i := ⟨((i.1 + 1 : ℕ) : ZMod (m + 1)), natCast_ne_zero_of_Icc (by omega) (by omega)⟩
  invFun u := ⟨u.1.val - 1, by
    have hu1 := zmod_val_pos_of_ne_zero u.2
    have hult := u.1.val_lt; omega⟩
  left_inv i := by ext; simp only; rw [ZMod.val_natCast_of_lt (by omega)]; omega
  right_inv u := by
    ext1
    have hu1 := zmod_val_pos_of_ne_zero u.2
    simp only; rw [Nat.sub_add_cancel hu1, ZMod.natCast_zmod_val]

private lemma finEquivNeZero_val {m : ℕ} (i : Fin m) :
    (finEquivNeZero m i).1.val = i.1 + 1 :=
  ZMod.val_natCast_of_lt (by omega)

private lemma sum_fin_eq_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    (∑ i : Fin n, f i.1) = ∑ i ∈ Finset.range n, f i :=
  Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ Finset.mem_range.mpr i.2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun i hi ↦ ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- Canonical digraph isomorphism between `circulantDigraph 11 {1}` and the bidirected 11-cycle
`(SimpleGraph.cycleGraph 11).toDigraph`. -/
def circulant11IsoCycleGraph :
    (circulantDigraph 11 {1}).Iso (SimpleGraph.cycleGraph 11).toDigraph where
  toEquiv := (ZMod.finEquiv 11).symm.toEquiv
  map_rel_iff' := by
    intro i j
    let e := (ZMod.finEquiv 11).symm
    change (SimpleGraph.cycleGraph 11).toDigraph.Adj (e i) (e j) ↔
      (circulantDigraph 11 {1}).Adj i j
    rw [SimpleGraph.toDigraph_adj, SimpleGraph.cycleGraph_adj, circulantDigraph_adj]
    simp only [Finset.mem_singleton, exists_eq_left, Nat.cast_one]
    have h1 : e i - e j = 1 ↔ j = i - 1 := by
      rw [← map_sub, ← map_one e, e.injective.eq_iff]
      exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
    have h2 : e j - e i = 1 ↔ j = i + 1 := by
      rw [← map_sub, ← map_one e, e.injective.eq_iff]
      exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    exact or_congr h1 h2

private lemma dist_circulant_11_1_zero (w : ZMod 11) :
    (circulantDigraph 11 {1}).dist 0 w = min w.val (11 - w.val) := by
  apply dist_eq_of_step_and_pred (d := fun x : ZMod 11 ↦ min x.val (11 - x.val))
  · rfl
  · intro u v hadj
    have hult := u.val_lt; have hvlt := v.val_lt
    rcases hadj with rfl | ⟨k, hk, rfl⟩
    · have hval := zmod_val_sub_one (by omega) u
      simp only [min_def]; split_ifs at hval ⊢ <;> omega
    · rw [Finset.mem_singleton.mp hk]
      have hval := zmod_val_add_nat (n := 11) (k := 1) (by omega) u
      simp only [min_def]; split_ifs at hval ⊢ <;> omega
  · intro v hv
    have hv1 := zmod_val_pos_of_ne_zero hv
    have hvlt := v.val_lt
    by_cases hle : v.val ≤ 5
    · refine ⟨v - 1, .inr ⟨1, Finset.mem_singleton_self 1, by ring⟩, ?_⟩
      have hval := zmod_val_sub_one (by omega) v
      simp only [min_def]; split_ifs at hval ⊢ <;> omega
    · refine ⟨v + 1, .inl (by ring), ?_⟩
      have hval := zmod_val_add_nat (n := 11) (k := 1) (by omega) v
      simp only [Nat.cast_one] at hval
      simp only [min_def]; split_ifs at hval ⊢ <;> omega

private lemma dist_deleteVert_circulant_11_1 (u w : {x : ZMod 11 // x ≠ 0}) :
    (deleteVert (circulantDigraph 11 {1}) 0).dist u w =
      Int.natAbs ((u.1.val : ℤ) - (w.1.val : ℤ)) := by
  apply dist_eq_of_step_and_pred
    (d := fun x : {x : ZMod 11 // x ≠ 0} ↦ Int.natAbs ((u.1.val : ℤ) - (x.1.val : ℤ)))
  · simp
  · intro a b hadj
    have ha1 := zmod_val_pos_of_ne_zero a.2
    have hb1 := zmod_val_pos_of_ne_zero b.2
    have halt := a.1.val_lt; have hblt := b.1.val_lt
    rw [deleteVert_adj, circulantDigraph_adj] at hadj
    rcases hadj with h | ⟨k, hk, h⟩
    · have hval := zmod_val_sub_one (by omega) a.1; rw [← h] at hval
      split_ifs at hval <;> omega
    · rw [Finset.mem_singleton.mp hk] at h
      have hval := zmod_val_add_nat (n := 11) (k := 1) (by omega) a.1; rw [← h] at hval
      split_ifs at hval <;> omega
  · intro b hb
    have hu1 := zmod_val_pos_of_ne_zero u.2
    have hb1 := zmod_val_pos_of_ne_zero b.2
    have hult := u.1.val_lt; have hblt := b.1.val_lt
    have hne_val : b.1.val ≠ u.1.val := fun h ↦ hb (Subtype.ext (ZMod.val_injective 11 h))
    by_cases hlt : u.1.val < b.1.val
    · have hpred_ne : b.1 - 1 ≠ 0 := fun h0 ↦ by
        have hval := zmod_val_sub_one (by omega) b.1; rw [h0, ZMod.val_zero] at hval
        split_ifs at hval; omega
      refine ⟨⟨b.1 - 1, hpred_ne⟩, ?_, ?_⟩
      · rw [deleteVert_adj, circulantDigraph_adj]
        exact .inr ⟨1, Finset.mem_singleton_self 1, by ring⟩
      · dsimp only
        have hval := zmod_val_sub_one (by omega) b.1
        split_ifs at hval <;> omega
    · have hpred_ne : b.1 + 1 ≠ 0 := fun h0 ↦ by
        have hval := zmod_val_add_nat (n := 11) (k := 1) (by omega) b.1
        simp only [Nat.cast_one, h0, ZMod.val_zero] at hval
        split_ifs at hval; omega
      refine ⟨⟨b.1 + 1, hpred_ne⟩, ?_, ?_⟩
      · rw [deleteVert_adj, circulantDigraph_adj]; exact .inl (by ring)
      · dsimp only
        have hval := zmod_val_add_nat (n := 11) (k := 1) (by omega) b.1
        simp only [Nat.cast_one] at hval
        split_ifs at hval <;> omega

/-- Every vertex in `circulantDigraph 11 {1}` has out-transmission `30`. -/
theorem outTransmission_circulant_11_1 :
    outTransmission (circulantDigraph 11 {1}) 0 = 30 := by
  rw [outTransmission_def]
  simp_rw [dist_circulant_11_1_zero]
  have heq : (∑ x : ZMod 11, min x.val (11 - x.val)) =
      ∑ i ∈ Finset.range 11, min i (11 - i) :=
    Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ Finset.mem_range.mpr x.val_lt)
      (fun _ _ _ _ h ↦ ZMod.val_injective 11 h)
      (fun i hi ↦ ⟨(i : ZMod 11), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩) (fun _ _ ↦ rfl)
  rw [heq]; rfl

/-- The circulant digraph `circulantDigraph 11 {1}` has total distance `330`. -/
theorem totalDist_circulant_11_1 : totalDist (circulantDigraph 11 {1}) = 330 := by
  rw [totalDist_eq_card_mul_outTransmission (isVertexTransitive_circulantDigraph 11 {1}) 0,
    outTransmission_circulant_11_1, ZMod.card]

/-- Deleting `0` from `circulantDigraph 11 {1}` yields total distance `330`. -/
theorem totalDist_deleteVert_circulant_11_1 :
    totalDist (deleteVert (circulantDigraph 11 {1}) 0) = 330 := by
  rw [totalDist_def, Fintype.sum_prod_type]
  simp_rw [dist_deleteVert_circulant_11_1, ← (finEquivNeZero 10).sum_comp, finEquivNeZero_val]
  have hsum : (∑ i : Fin 10, ∑ j : Fin 10,
        Int.natAbs (((i.1 + 1 : ℕ) : ℤ) - ((j.1 + 1 : ℕ) : ℤ))) =
      ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10,
        Int.natAbs (((i + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) := by
    rw [sum_fin_eq_sum_range 10 (fun i ↦ ∑ j : Fin 10,
      Int.natAbs (((i + 1 : ℕ) : ℤ) - ((j.1 + 1 : ℕ) : ℤ)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact sum_fin_eq_sum_range 10 (fun j ↦ Int.natAbs (((i + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)))
  rw [hsum]; rfl

/-- `circulantDigraph 11 {1}` is a Šoltés' digraph. -/
theorem isSoltesDigraph_circulant_11_1 : IsSoltesDigraph (circulantDigraph 11 {1}) := by
  refine isSoltesDigraph_of_isVertexTransitive
    (isVertexTransitive_circulantDigraph 11 {1}) 0
    (isLoopless_circulantDigraph (by omega) (by simp))
    (isStronglyConnected_circulantDigraph 11 {1})
    (isStronglyConnected_deleteVert_circulantDigraph (by omega) (Finset.singleton_nonempty 1)
      (by simp) 0) ?_
  rw [totalDist_circulant_11_1, totalDist_deleteVert_circulant_11_1]

/-- The bidirected 11-cycle `(SimpleGraph.cycleGraph 11).toDigraph` is a Šoltés' digraph. -/
theorem isSoltesDigraph_cycleGraph_11 :
    IsSoltesDigraph (SimpleGraph.cycleGraph 11).toDigraph :=
  isSoltesDigraph_circulant_11_1.iso circulant11IsoCycleGraph

/-- `circulantDigraph 85 {4}` is an oriented (asymmetric) digraph. -/
theorem isOriented_circulant_85_4 : (circulantDigraph 85 {4}).IsOriented :=
  isOriented_circulantDigraph (by omega) (by simp) (by decide) (by decide)

private def formula85 (x : ℕ) : ℕ :=
  if x = 0 then 0 else if x ≤ 68 then 5 * ((x + 3) / 4) - x else 85 - x

private def formula85Del (u w : ℕ) : ℕ :=
  if u = w then 0
  else if u < w then 5 * ((w - u + 3) / 4) - (w - u)
  else
    let x := 85 + w - u
    min (u - w) (5 * ((x + 3) / 4) - x + if u % 4 = 1 ∧ w % 4 = 0 then 5 else 0)

private lemma formula85_or (x : ℕ) :
    (x = 0 ∧ formula85 x = 0) ∨
      (1 ≤ x ∧ x ≤ 68 ∧ formula85 x = 5 * ((x + 3) / 4) - x) ∨
      (69 ≤ x ∧ formula85 x = 85 - x) := by
  simp only [formula85]
  split_ifs with hx0 hx68
  · exact .inl ⟨hx0, rfl⟩
  · exact .inr (.inl ⟨by omega, hx68, rfl⟩)
  · exact .inr (.inr ⟨by omega, rfl⟩)

private lemma formula85Del_or (u w : ℕ) :
    (u = w ∧ formula85Del u w = 0) ∨
      (u < w ∧ formula85Del u w = 5 * ((w - u + 3) / 4) - (w - u)) ∨
      (w < u ∧ ¬ (u % 4 = 1 ∧ w % 4 = 0) ∧
        u - w ≤ 5 * ((85 + w - u + 3) / 4) - (85 + w - u) ∧ formula85Del u w = u - w) ∨
      (w < u ∧ ¬ (u % 4 = 1 ∧ w % 4 = 0) ∧
        5 * ((85 + w - u + 3) / 4) - (85 + w - u) ≤ u - w ∧
        formula85Del u w = 5 * ((85 + w - u + 3) / 4) - (85 + w - u)) ∨
      (w < u ∧ u % 4 = 1 ∧ w % 4 = 0 ∧
        u - w ≤ 5 * ((85 + w - u + 3) / 4) - (85 + w - u) + 5 ∧ formula85Del u w = u - w) ∨
      (w < u ∧ u % 4 = 1 ∧ w % 4 = 0 ∧
        5 * ((85 + w - u + 3) / 4) - (85 + w - u) + 5 ≤ u - w ∧
        formula85Del u w = 5 * ((85 + w - u + 3) / 4) - (85 + w - u) + 5) := by
  simp only [formula85Del]
  split_ifs with h1 h2 hp
  · exact .inl ⟨h1, rfl⟩
  · exact .inr (.inl ⟨h2, rfl⟩)
  · have hgt : w < u := by omega
    rcases le_total (u - w) (5 * ((85 + w - u + 3) / 4) - (85 + w - u) + 5) with hm | hm
    · exact .inr (.inr (.inr (.inr (.inl ⟨hgt, hp.1, hp.2, hm, min_eq_left hm⟩))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨hgt, hp.1, hp.2, hm, min_eq_right hm⟩))))
  · have hgt : w < u := by omega
    rw [add_zero]
    rcases le_total (u - w) (5 * ((85 + w - u + 3) / 4) - (85 + w - u)) with hm | hm
    · exact .inr (.inr (.inl ⟨hgt, hp, hm, min_eq_left hm⟩))
    · exact .inr (.inr (.inr (.inl ⟨hgt, hp, hm, min_eq_right hm⟩)))

private lemma dist_circulant_85_4_zero (w : ZMod 85) :
    (circulantDigraph 85 {4}).dist 0 w = formula85 w.val := by
  apply dist_eq_of_step_and_pred (d := fun x : ZMod 85 ↦ formula85 x.val)
  · rfl
  · intro u v hadj
    have hult := u.val_lt; have hvlt := v.val_lt
    rcases hadj with rfl | ⟨k, hk, rfl⟩
    · have hval := zmod_val_sub_one (by omega) u
      rcases formula85_or (u - 1).val with ⟨_, hA⟩ | ⟨_, _, hA⟩ | ⟨_, hA⟩ <;>
        rcases formula85_or u.val with ⟨_, hB⟩ | ⟨_, _, hB⟩ | ⟨_, hB⟩ <;>
        (rw [hA, hB]; split_ifs at hval <;> omega)
    · rw [Finset.mem_singleton.mp hk]
      have hval := zmod_val_add_nat (n := 85) (k := 4) (by omega) u
      rcases formula85_or (u + ((4 : ℕ) : ZMod 85)).val with ⟨_, hA⟩ | ⟨_, _, hA⟩ | ⟨_, hA⟩ <;>
        rcases formula85_or u.val with ⟨_, hB⟩ | ⟨_, _, hB⟩ | ⟨_, hB⟩ <;>
        (rw [hA, hB]; split_ifs at hval <;> omega)
  · intro v hv
    have hv1 := zmod_val_pos_of_ne_zero hv
    have hvlt := v.val_lt
    by_cases hhigh : 69 ≤ v.val
    · refine ⟨v + 1, .inl (by ring), ?_⟩
      have hval := zmod_val_add_nat (n := 85) (k := 1) (by omega) v
      simp only [Nat.cast_one] at hval
      rcases formula85_or (v + 1).val with ⟨_, hA⟩ | ⟨_, _, hA⟩ | ⟨_, hA⟩ <;>
        rcases formula85_or v.val with ⟨_, hB⟩ | ⟨_, _, hB⟩ | ⟨_, hB⟩ <;>
        (rw [hA, hB]; split_ifs at hval <;> omega)
    · by_cases hmod : v.val % 4 = 0
      · refine ⟨v - 4, .inr ⟨4, Finset.mem_singleton_self 4, by ring⟩, ?_⟩
        have hsub : v - 4 = ((v.val - 4 : ℕ) : ZMod 85) := by
          rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val]; rfl
        have hval : (v - 4).val = v.val - 4 := by rw [hsub, ZMod.val_natCast_of_lt (by omega)]
        rw [hval]
        rcases formula85_or (v.val - 4) with ⟨_, hA⟩ | ⟨_, _, hA⟩ | ⟨_, hA⟩ <;>
          rcases formula85_or v.val with ⟨_, hB⟩ | ⟨_, _, hB⟩ | ⟨_, hB⟩ <;>
          (rw [hA, hB]; omega)
      · refine ⟨v + 1, .inl (by ring), ?_⟩
        have hval := zmod_val_add_nat (n := 85) (k := 1) (by omega) v
        simp only [Nat.cast_one] at hval
        rcases formula85_or (v + 1).val with ⟨_, hA⟩ | ⟨_, _, hA⟩ | ⟨_, hA⟩ <;>
          rcases formula85_or v.val with ⟨_, hB⟩ | ⟨_, _, hB⟩ | ⟨_, hB⟩ <;>
          (rw [hA, hB]; split_ifs at hval <;> omega)

private lemma dist_circulant_85_4 (u w : ZMod 85) :
    (circulantDigraph 85 {4}).dist u w = formula85 ((85 + w.val - u.val) % 85) := by
  have hiso := (circulantShiftIso 85 {4} (-u)).dist_eq u w
  simp only [circulantShiftIso_apply, add_neg_cancel] at hiso
  rw [← hiso, dist_circulant_85_4_zero]
  congr 1
  have hult := u.val_lt; have hwlt := w.val_lt
  have hcast : w + -u = (((85 + w.val - u.val) % 85 : ℕ) : ZMod 85) := by
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
      zero_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_eq_add_neg]
  rw [hcast, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))]

private lemma formula85Del_gt_or {u w : ℕ} (hgt : w < u) :
    (¬ (u % 4 = 1 ∧ w % 4 = 0) ∧
      u - w ≤ 5 * ((85 + w - u + 3) / 4) - (85 + w - u) ∧ formula85Del u w = u - w) ∨
    (¬ (u % 4 = 1 ∧ w % 4 = 0) ∧
      5 * ((85 + w - u + 3) / 4) - (85 + w - u) ≤ u - w ∧
      formula85Del u w = 5 * ((85 + w - u + 3) / 4) - (85 + w - u)) ∨
    (u % 4 = 1 ∧ w % 4 = 0 ∧
      u - w ≤ 5 * ((85 + w - u + 3) / 4) - (85 + w - u) + 5 ∧ formula85Del u w = u - w) ∨
    (u % 4 = 1 ∧ w % 4 = 0 ∧
      5 * ((85 + w - u + 3) / 4) - (85 + w - u) + 5 ≤ u - w ∧
      formula85Del u w = 5 * ((85 + w - u + 3) / 4) - (85 + w - u) + 5) := by
  rcases formula85Del_or u w with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · omega
  · omega
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

private lemma formula85Del_step_dec {u a : ℕ} (hu1 : 1 ≤ u) (hu84 : u ≤ 84)
    (ha2 : 2 ≤ a) (ha84 : a ≤ 84) :
    formula85Del u (a - 1) ≤ formula85Del u a + 1 := by
  rcases lt_trichotomy u a with hlt | rfl | hgt
  · have hB : formula85Del u a = 5 * ((a - u + 3) / 4) - (a - u) := by
      simp only [formula85Del]; split_ifs <;> omega
    rcases formula85Del_or u (a - 1) with
        ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, _, _, hA⟩ | ⟨_, _, _, hA⟩ | ⟨_, _, _, _, hA⟩ | ⟨_, _, _, _, hA⟩ <;>
      (rw [hA, hB]; omega)
  · have hB : formula85Del u u = 0 := by simp [formula85Del]
    rcases formula85Del_gt_or (by omega : u - 1 < u) with
        ⟨_, _, hA⟩ | ⟨_, _, hA⟩ | ⟨_, _, _, hA⟩ | ⟨_, _, _, hA⟩ <;>
      (rw [hA, hB]; omega)
  · rcases formula85Del_gt_or (by omega : a - 1 < u) with
        ⟨_, _, hA⟩ | ⟨_, _, hA⟩ | ⟨_, _, _, hA⟩ | ⟨_, _, _, hA⟩ <;>
      rcases formula85Del_gt_or hgt with
        ⟨_, _, hB⟩ | ⟨_, _, hB⟩ | ⟨_, _, _, hB⟩ | ⟨_, _, _, hB⟩ <;>
      (rw [hA, hB]; omega)

private lemma formula85Del_step_add4 {u a : ℕ} (hu1 : 1 ≤ u) (hu84 : u ≤ 84)
    (ha1 : 1 ≤ a) (ha80 : a ≤ 80) :
    formula85Del u (a + 4) ≤ formula85Del u a + 1 := by
  rcases le_or_gt u a with hle | hgt
  · have hA : formula85Del u (a + 4) = 5 * ((a + 4 - u + 3) / 4) - (a + 4 - u) := by
      simp only [formula85Del]; split_ifs <;> omega
    rcases eq_or_lt_of_le hle with rfl | hlt
    · have hB : formula85Del u u = 0 := by simp [formula85Del]
      rw [hA, hB]; omega
    · have hB : formula85Del u a = 5 * ((a - u + 3) / 4) - (a - u) := by
        simp only [formula85Del]; split_ifs <;> omega
      rw [hA, hB]; omega
  · rcases le_or_gt u (a + 4) with hle4 | hgt4
    · rcases formula85Del_or u (a + 4) with
          ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · rcases formula85Del_gt_or hgt with
            ⟨_, _, hB⟩ | ⟨_, _, hB⟩ | ⟨_, _, _, hB⟩ | ⟨_, _, _, hB⟩ <;>
          (rw [hA, hB]; omega)
      · rcases formula85Del_gt_or hgt with
            ⟨_, _, hB⟩ | ⟨_, _, hB⟩ | ⟨_, _, _, hB⟩ | ⟨_, _, _, hB⟩ <;>
          (rw [hA, hB]; omega)
      all_goals omega
    · rcases formula85Del_gt_or hgt4 with
          ⟨_, _, hA⟩ | ⟨_, _, hA⟩ | ⟨_, _, _, hA⟩ | ⟨_, _, _, hA⟩ <;>
        rcases formula85Del_gt_or hgt with
          ⟨_, _, hB⟩ | ⟨_, _, hB⟩ | ⟨_, _, _, hB⟩ | ⟨_, _, _, hB⟩ <;>
        (rw [hA, hB]; omega)

private lemma formula85Del_step_wrap {u a : ℕ} (hu1 : 1 ≤ u) (hu84 : u ≤ 84)
    (ha82 : 82 ≤ a) (ha84 : a ≤ 84) :
    formula85Del u (a - 81) ≤ formula85Del u a + 1 := by
  rcases le_or_gt (a - 81) u with hle | hgt_low
  · rcases eq_or_lt_of_le hle with rfl | hgt
    · simp [formula85Del]
    · rcases lt_trichotomy u a with hlt_a | rfl | hgt_a
      · have hB : formula85Del u a = 5 * ((a - u + 3) / 4) - (a - u) := by
          simp only [formula85Del]; split_ifs <;> omega
        rcases formula85Del_gt_or hgt with
            ⟨_, _, hA⟩ | ⟨_, _, hA⟩ | ⟨_, _, _, hA⟩ | ⟨_, _, _, hA⟩ <;>
          (rw [hA, hB]; omega)
      · have hB : formula85Del u u = 0 := by simp [formula85Del]
        rcases formula85Del_gt_or hgt with
            ⟨_, _, hA⟩ | ⟨_, _, hA⟩ | ⟨_, _, _, hA⟩ | ⟨_, _, _, hA⟩ <;>
          (rw [hA, hB]; omega)
      · rcases formula85Del_gt_or hgt with
            ⟨_, _, hA⟩ | ⟨_, _, hA⟩ | ⟨_, _, _, hA⟩ | ⟨_, _, _, hA⟩ <;>
          rcases formula85Del_gt_or hgt_a with
            ⟨_, _, hB⟩ | ⟨_, _, hB⟩ | ⟨_, _, _, hB⟩ | ⟨_, _, _, hB⟩ <;>
          (rw [hA, hB]; omega)
  · have hA : formula85Del u (a - 81) = 5 * ((a - 81 - u + 3) / 4) - (a - 81 - u) := by
      simp only [formula85Del]; split_ifs <;> omega
    have hB : formula85Del u a = 5 * ((a - u + 3) / 4) - (a - u) := by
      simp only [formula85Del]; split_ifs <;> omega
    rw [hA, hB]; omega

private lemma formula85Del_pred_lt {u b : ℕ} (hu1 : 1 ≤ u) (hb84 : b ≤ 84) (hlt : u < b) :
    (b ≤ 83 ∧ formula85Del u (b + 1) + 1 = formula85Del u b) ∨
      (5 ≤ b ∧ formula85Del u (b - 4) + 1 = formula85Del u b) := by
  have hB : formula85Del u b = 5 * ((b - u + 3) / 4) - (b - u) := by
    simp only [formula85Del]; split_ifs <;> omega
  by_cases h4 : (b - u) % 4 = 0 ∨ b = 84
  · refine .inr ⟨by omega, ?_⟩
    rcases formula85Del_or u (b - 4) with
        ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, _, _, hA⟩ | ⟨_, _, _, hA⟩ | ⟨_, _, _, _, hA⟩ | ⟨_, _, _, _, hA⟩ <;>
      (rw [hA, hB]; omega)
  · refine .inl ⟨by omega, ?_⟩
    have hA : formula85Del u (b + 1) = 5 * ((b + 1 - u + 3) / 4) - (b + 1 - u) := by
      simp only [formula85Del]; split_ifs <;> omega
    rw [hA, hB]; omega

private lemma formula85Del_pred_gt_add1 {u b : ℕ} (hu84 : u ≤ 84) (hb1 : 1 ≤ b) (hgt : b < u)
    (hcond : (u - b ≤ 5 * ((85 + b - u + 3) / 4) - (85 + b - u) +
        (if u % 4 = 1 ∧ b % 4 = 0 then 5 else 0) ∨ b = 4) ∨
      (¬ (u - b ≤ 5 * ((85 + b - u + 3) / 4) - (85 + b - u) +
        (if u % 4 = 1 ∧ b % 4 = 0 then 5 else 0) ∨ b = 4) ∧
        ¬ ((u % 4 = 1 ∧ b % 4 = 3) ∨ (85 + b - u) % 4 = 0))) :
    formula85Del u (b + 1) + 1 = formula85Del u b := by
  rcases eq_or_lt_of_le (by omega : b + 1 ≤ u) with heq | hgt1
  · have hA : formula85Del u (b + 1) = 0 := by simp [formula85Del, heq]
    rcases formula85Del_gt_or hgt with
        ⟨_, _, hB⟩ | ⟨_, _, hB⟩ | ⟨_, _, _, hB⟩ | ⟨_, _, _, hB⟩ <;>
      (rw [hA, hB]; split_ifs at hcond <;> omega)
  · rcases formula85Del_gt_or hgt1 with
        ⟨_, _, hA⟩ | ⟨_, _, hA⟩ | ⟨_, _, _, hA⟩ | ⟨_, _, _, hA⟩ <;>
      rcases formula85Del_gt_or hgt with
        ⟨_, _, hB⟩ | ⟨_, _, hB⟩ | ⟨_, _, _, hB⟩ | ⟨_, _, _, hB⟩ <;>
      (rw [hA, hB]; split_ifs at hcond <;> omega)

private lemma formula85Del_pred_gt_sub4 {u b : ℕ} (hu84 : u ≤ 84) (hb5 : 5 ≤ b) (hgt : b < u)
    (hup : ¬ (u - b ≤ 5 * ((85 + b - u + 3) / 4) - (85 + b - u) +
      (if u % 4 = 1 ∧ b % 4 = 0 then 5 else 0) ∨ b = 4)) :
    formula85Del u (b - 4) + 1 = formula85Del u b := by
  rcases formula85Del_gt_or (by omega : b - 4 < u) with
      ⟨_, _, hA⟩ | ⟨_, _, hA⟩ | ⟨_, _, _, hA⟩ | ⟨_, _, _, hA⟩ <;>
    rcases formula85Del_gt_or hgt with
      ⟨_, _, hB⟩ | ⟨_, _, hB⟩ | ⟨_, _, _, hB⟩ | ⟨_, _, _, hB⟩ <;>
    (rw [hA, hB]; split_ifs at hup <;> omega)

private lemma formula85Del_pred_gt_add81 {u b : ℕ} (hu84 : u ≤ 84) (hb1 : 1 ≤ b) (hb3 : b ≤ 3)
    (hgt : b < u)
    (hup : ¬ (u - b ≤ 5 * ((85 + b - u + 3) / 4) - (85 + b - u) +
      (if u % 4 = 1 ∧ b % 4 = 0 then 5 else 0) ∨ b = 4)) :
    formula85Del u (b + 81) + 1 = formula85Del u b := by
  rcases lt_trichotomy u (b + 81) with hlt81 | heq81 | hgt81
  · have hA : formula85Del u (b + 81) = 5 * ((b + 81 - u + 3) / 4) - (b + 81 - u) := by
      simp only [formula85Del]; split_ifs <;> omega
    rcases formula85Del_gt_or hgt with
        ⟨_, _, hB⟩ | ⟨_, _, hB⟩ | ⟨_, _, _, hB⟩ | ⟨_, _, _, hB⟩ <;>
      (rw [hA, hB]; split_ifs at hup <;> omega)
  · have hA : formula85Del u (b + 81) = 0 := by simp [formula85Del, heq81]
    rcases formula85Del_gt_or hgt with
        ⟨_, _, hB⟩ | ⟨_, _, hB⟩ | ⟨_, _, _, hB⟩ | ⟨_, _, _, hB⟩ <;>
      (rw [hA, hB]; split_ifs at hup <;> omega)
  · rcases formula85Del_gt_or hgt81 with
        ⟨_, _, hA⟩ | ⟨_, _, hA⟩ | ⟨_, _, _, hA⟩ | ⟨_, _, _, hA⟩ <;>
      rcases formula85Del_gt_or hgt with
        ⟨_, _, hB⟩ | ⟨_, _, hB⟩ | ⟨_, _, _, hB⟩ | ⟨_, _, _, hB⟩ <;>
      (rw [hA, hB]; split_ifs at hup <;> omega)

private lemma formula85Del_pred_exists {u b : ℕ} (hu1 : 1 ≤ u) (hu84 : u ≤ 84)
    (hb1 : 1 ≤ b) (hb84 : b ≤ 84) (hne : b ≠ u) :
    (b ≤ 83 ∧ formula85Del u (b + 1) + 1 = formula85Del u b) ∨
      (5 ≤ b ∧ formula85Del u (b - 4) + 1 = formula85Del u b) ∨
      (b ≤ 3 ∧ formula85Del u (b + 81) + 1 = formula85Del u b) := by
  by_cases hlt : u < b
  · exact (formula85Del_pred_lt hu1 hb84 hlt).imp id .inl
  · have hgt : b < u := by omega
    by_cases hdown : u - b ≤ 5 * ((85 + b - u + 3) / 4) - (85 + b - u) +
        (if u % 4 = 1 ∧ b % 4 = 0 then 5 else 0) ∨ b = 4
    · exact .inl ⟨by omega, formula85Del_pred_gt_add1 hu84 hb1 hgt (.inl hdown)⟩
    · by_cases hmod : (u % 4 = 1 ∧ b % 4 = 3) ∨ (85 + b - u) % 4 = 0
      · by_cases hb5 : 5 ≤ b
        · exact .inr (.inl ⟨hb5, formula85Del_pred_gt_sub4 hu84 hb5 hgt hdown⟩)
        · exact .inr (.inr ⟨by omega,
            formula85Del_pred_gt_add81 hu84 hb1 (by omega) hgt hdown⟩)
      · exact .inl ⟨by omega, formula85Del_pred_gt_add1 hu84 hb1 hgt (.inr ⟨hdown, hmod⟩)⟩

private lemma dist_deleteVert_circulant_85_4 (u w : {x : ZMod 85 // x ≠ 0}) :
    (deleteVert (circulantDigraph 85 {4}) 0).dist u w = formula85Del u.1.val w.1.val := by
  have hu1 := zmod_val_pos_of_ne_zero u.2
  have hu84 : u.1.val ≤ 84 := Nat.le_sub_one_of_lt u.1.val_lt
  apply dist_eq_of_step_and_pred
    (d := fun x : {x : ZMod 85 // x ≠ 0} ↦ formula85Del u.1.val x.1.val)
  · simp [formula85Del]
  · intro a b hadj
    have ha1 := zmod_val_pos_of_ne_zero a.2
    have ha84 : a.1.val ≤ 84 := Nat.le_sub_one_of_lt a.1.val_lt
    have hb1 := zmod_val_pos_of_ne_zero b.2
    rw [deleteVert_adj, circulantDigraph_adj] at hadj
    rcases hadj with h | ⟨k, hk, h⟩
    · have hval := zmod_val_sub_one (by omega) a.1; rw [← h] at hval
      have hbeq : b.1.val = a.1.val - 1 := by split_ifs at hval <;> omega
      rw [hbeq]; exact formula85Del_step_dec hu1 hu84 (by split_ifs at hval <;> omega) ha84
    · rw [Finset.mem_singleton.mp hk] at h
      have hval := zmod_val_add_nat (n := 85) (k := 4) (by omega) a.1; rw [← h] at hval
      by_cases ha80 : a.1.val ≤ 80
      · have hbeq : b.1.val = a.1.val + 4 := by split_ifs at hval <;> omega
        rw [hbeq]; exact formula85Del_step_add4 hu1 hu84 ha1 ha80
      · have hbeq : b.1.val = a.1.val - 81 := by split_ifs at hval <;> omega
        rw [hbeq]; exact formula85Del_step_wrap hu1 hu84 (by split_ifs at hval <;> omega) ha84
  · intro b hb
    have hb1 := zmod_val_pos_of_ne_zero b.2
    have hb84 : b.1.val ≤ 84 := Nat.le_sub_one_of_lt b.1.val_lt
    have hne : b.1.val ≠ u.1.val := fun h ↦ hb (Subtype.ext (ZMod.val_injective 85 h))
    rcases formula85Del_pred_exists hu1 hu84 hb1 hb84 hne with
        ⟨h83, hd⟩ | ⟨h5, hd⟩ | ⟨h3, hd⟩
    · refine ⟨⟨((b.1.val + 1 : ℕ) : ZMod 85), natCast_ne_zero_of_Icc (by omega) (by omega)⟩,
        ?_, by dsimp only; rwa [ZMod.val_natCast_of_lt (by omega)]⟩
      rw [deleteVert_adj, circulantDigraph_adj]
      exact .inl (by dsimp only; rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one,
        add_sub_cancel_right])
    · refine ⟨⟨((b.1.val - 4 : ℕ) : ZMod 85), natCast_ne_zero_of_Icc (by omega) (by omega)⟩,
        ?_, by dsimp only; rwa [ZMod.val_natCast_of_lt (by omega)]⟩
      rw [deleteVert_adj, circulantDigraph_adj]
      exact .inr ⟨4, Finset.mem_singleton_self 4,
        by dsimp only; rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]⟩
    · refine ⟨⟨((b.1.val + 81 : ℕ) : ZMod 85), natCast_ne_zero_of_Icc (by omega) (by omega)⟩,
        ?_, by dsimp only; rwa [ZMod.val_natCast_of_lt (by omega)]⟩
      rw [deleteVert_adj, circulantDigraph_adj]
      refine .inr ⟨4, Finset.mem_singleton_self 4, ?_⟩
      dsimp only
      have hadd : b.1.val + 81 + 4 = b.1.val + 85 := by omega
      rw [← Nat.cast_add, hadd, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]

/-- In `circulantDigraph 85 {4}`, the distance from `1` to `-1` is `2` (via `1 → 0 → -1`). -/
theorem dist_circulant_85_4_one_neg_one :
    (circulantDigraph 85 {4}).dist 1 (-1) = 2 := by
  have h1 : (1 : ZMod 85).val = 1 := rfl
  have hm1 : (-1 : ZMod 85).val = 84 := rfl
  rw [dist_circulant_85_4, h1, hm1]; rfl

/-- Upon deleting `0` from `circulantDigraph 85 {4}`, the distance from `1` to `-1` increases from
`2` to `22`. -/
theorem dist_deleteVert_circulant_85_4_one_neg_one :
    (deleteVert (circulantDigraph 85 {4}) 0).dist ⟨1, by decide⟩ ⟨-1, by decide⟩ = 22 := by
  have h1 : (1 : ZMod 85).val = 1 := rfl
  have hm1 : (-1 : ZMod 85).val = 84 := rfl
  rw [dist_deleteVert_circulant_85_4, h1, hm1]; rfl

/-- Every vertex in `circulantDigraph 85 {4}` has out-transmission `850`. -/
theorem outTransmission_circulant_85_4 :
    outTransmission (circulantDigraph 85 {4}) 0 = 850 := by
  rw [outTransmission_def]
  simp_rw [dist_circulant_85_4_zero]
  have heq : (∑ x : ZMod 85, formula85 x.val) = ∑ i ∈ Finset.range 85, formula85 i :=
    Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ Finset.mem_range.mpr x.val_lt)
      (fun _ _ _ _ h ↦ ZMod.val_injective 85 h)
      (fun i hi ↦ ⟨(i : ZMod 85), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩) (fun _ _ ↦ rfl)
  rw [heq]; rfl

/-- The circulant digraph `circulantDigraph 85 {4}` has total distance `72250`. -/
theorem totalDist_circulant_85_4 : totalDist (circulantDigraph 85 {4}) = 72250 := by
  rw [totalDist_eq_card_mul_outTransmission (isVertexTransitive_circulantDigraph 85 {4}) 0,
    outTransmission_circulant_85_4, ZMod.card]

private lemma detour85_split {u w : ℕ} (hu1 : 1 ≤ u) (hu84 : u ≤ 84)
    (hw1 : 1 ≤ w) (hw84 : w ≤ 84) :
    (formula85Del u w : ℤ) - (formula85 ((85 + w - u) % 85) : ℤ) =
      (if 69 ≤ w - u then (5 * ((w - u + 3) / 4 : ℕ) - 85 : ℤ) else 0) +
        (if 21 ≤ u - w ∧ u % 4 = 1 ∧ w % 4 = 0 then 5 else 0) := by
  rcases lt_trichotomy u w with hlt | rfl | hgt
  · have hmod : (85 + w - u) % 85 = w - u := by omega
    rw [hmod]
    rcases formula85Del_or u w with
        ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, _, _, hA⟩ | ⟨_, _, _, hA⟩ | ⟨_, _, _, _, hA⟩ | ⟨_, _, _, _, hA⟩ <;>
      rcases formula85_or (w - u) with ⟨_, hB⟩ | ⟨_, _, hB⟩ | ⟨_, hB⟩ <;>
      (rw [hA, hB]; split_ifs <;> omega)
  · have hmod : (85 + u - u) % 85 = 0 := by omega
    rw [hmod]
    simp only [formula85Del, formula85]; split_ifs <;> omega
  · have hmod : (85 + w - u) % 85 = 85 + w - u := by omega
    rw [hmod]
    rcases formula85Del_or u w with
        ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, _, _, hA⟩ | ⟨_, _, _, hA⟩ | ⟨_, _, _, _, hA⟩ | ⟨_, _, _, _, hA⟩ <;>
      rcases formula85_or (85 + w - u) with ⟨_, hB⟩ | ⟨_, _, hB⟩ | ⟨_, hB⟩ <;>
      (rw [hA, hB]; split_ifs <;> omega)

private lemma sum_detour85_part1 :
    (∑ i ∈ Finset.range 84, ∑ j ∈ Finset.range 84,
      (if 69 ≤ (j + 1) - (i + 1) then (5 * (((j + 1) - (i + 1) + 3) / 4 : ℕ) - 85 : ℤ) else 0)) =
      1100 := by
  have hrow : ∀ i ∈ Finset.range 84,
      (∑ j ∈ Finset.range 84,
        (if 69 ≤ (j + 1) - (i + 1) then
          (5 * (((j + 1) - (i + 1) + 3) / 4 : ℕ) - 85 : ℤ) else 0)) =
        ((if i < 15 then
          ∑ k ∈ Finset.range (15 - i), (5 * ((72 + k) / 4) - 85) else 0 : ℕ) : ℤ) := by
    intro i hi
    have hi84 : i < 84 := Finset.mem_range.mp hi
    split_ifs with hi15
    · rw [show 84 = (i + 69) + (15 - i) by omega, Finset.sum_range_add, Nat.cast_sum]
      have hleft : (∑ j ∈ Finset.range (i + 69),
          (if 69 ≤ (j + 1) - (i + 1) then
            (5 * (((j + 1) - (i + 1) + 3) / 4 : ℕ) - 85 : ℤ) else 0)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by have := Finset.mem_range.mp hj; split_ifs <;> omega
      rw [hleft, zero_add]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> [ (push_cast; omega); omega ]
    · rw [Nat.cast_zero]
      exact Finset.sum_eq_zero fun j hj ↦ by have := Finset.mem_range.mp hj; split_ifs <;> omega
  rw [Finset.sum_congr rfl hrow, ← Nat.cast_sum]
  exact congrArg Nat.cast (rfl : _ = 1100)

private lemma sum_detour85_part2 :
    (∑ i ∈ Finset.range 84, ∑ j ∈ Finset.range 84,
      (if 21 ≤ (i + 1) - (j + 1) ∧ (i + 1) % 4 = 1 ∧ (j + 1) % 4 = 0 then (5 : ℤ) else 0)) =
      600 := by
  have hrow : ∀ i ∈ Finset.range 84,
      (∑ j ∈ Finset.range 84,
        (if 21 ≤ (i + 1) - (j + 1) ∧ (i + 1) % 4 = 1 ∧ (j + 1) % 4 = 0 then (5 : ℤ) else 0)) =
        ((if i % 4 = 0 ∧ 24 ≤ i then (i / 4 - 5) * 5 else 0 : ℕ) : ℤ) := by
    intro i hi
    have hi84 : i < 84 := Finset.mem_range.mp hi
    split_ifs with hcond
    · obtain ⟨hmod, hi24⟩ := hcond
      obtain ⟨p, rfl⟩ : ∃ p, i = 4 * p := ⟨i / 4, by omega⟩
      have hp6 : 6 ≤ p := by omega
      have hp21 : p < 21 := by omega
      rw [show 4 * p / 4 - 5 = p - 5 by omega,
        show (84 : ℕ) = 4 * (p - 5) + (84 - 4 * (p - 5)) by omega, Finset.sum_range_add]
      have htail : (∑ k ∈ Finset.range (84 - 4 * (p - 5)),
          (if 21 ≤ (4 * p + 1) - (4 * (p - 5) + k + 1) ∧ (4 * p + 1) % 4 = 1 ∧
            (4 * (p - 5) + k + 1) % 4 = 0 then (5 : ℤ) else 0)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> omega
      rw [htail, add_zero]
      have hblocks : ∀ m : ℕ, m ≤ p - 5 →
          (∑ j ∈ Finset.range (4 * m),
            (if 21 ≤ (4 * p + 1) - (j + 1) ∧ (4 * p + 1) % 4 = 1 ∧ (j + 1) % 4 = 0 then
              (5 : ℤ) else 0)) = ((m * 5 : ℕ) : ℤ) := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          rw [show 4 * (m + 1) = 4 * m + 4 by ring, Finset.sum_range_add, ih (by omega)]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero]; split_ifs <;> omega
      exact hblocks (p - 5) le_rfl
    · rw [Nat.cast_zero]
      exact Finset.sum_eq_zero fun j _ ↦ by split_ifs <;> omega
  rw [Finset.sum_congr rfl hrow, ← Nat.cast_sum]
  exact congrArg Nat.cast (rfl : _ = 600)

private lemma sum_detours_circulant_85_4 :
    (∑ u : {x : ZMod 85 // x ≠ 0}, ∑ w : {x : ZMod 85 // x ≠ 0},
      (((deleteVert (circulantDigraph 85 {4}) 0).dist u w : ℤ) -
        ((circulantDigraph 85 {4}).dist u.1 w.1 : ℤ))) = 1700 := by
  simp_rw [dist_deleteVert_circulant_85_4, dist_circulant_85_4, ← (finEquivNeZero 84).sum_comp,
    finEquivNeZero_val]
  have hrange : (∑ i : Fin 84, ∑ j : Fin 84,
      ((formula85Del (i.1 + 1) (j.1 + 1) : ℤ) -
        (formula85 ((85 + (j.1 + 1) - (i.1 + 1)) % 85) : ℤ))) =
      (∑ i ∈ Finset.range 84, ∑ j ∈ Finset.range 84,
        (if 69 ≤ (j + 1) - (i + 1) then
          (5 * (((j + 1) - (i + 1) + 3) / 4 : ℕ) - 85 : ℤ) else 0)) +
      (∑ i ∈ Finset.range 84, ∑ j ∈ Finset.range 84,
        (if 21 ≤ (i + 1) - (j + 1) ∧ (i + 1) % 4 = 1 ∧ (j + 1) % 4 = 0 then (5 : ℤ) else 0)) := by
    rw [sum_fin_eq_sum_range 84 (fun i ↦ ∑ j : Fin 84,
        ((formula85Del (i + 1) (j.1 + 1) : ℤ) -
          (formula85 ((85 + (j.1 + 1) - (i + 1)) % 85) : ℤ))),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [sum_fin_eq_sum_range 84 (fun j ↦
        ((formula85Del (i + 1) (j + 1) : ℤ) -
          (formula85 ((85 + (j + 1) - (i + 1)) % 85) : ℤ))),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hi84 := Finset.mem_range.mp hi; have hj84 := Finset.mem_range.mp hj
    exact detour85_split (by omega) (by omega) (by omega) (by omega)
  rw [hrange, sum_detour85_part1, sum_detour85_part2]; norm_num

/-- Deleting `0` from `circulantDigraph 85 {4}` yields total distance `72250`. -/
theorem totalDist_deleteVert_circulant_85_4 :
    totalDist (deleteVert (circulantDigraph 85 {4}) 0) = 72250 := by
  have hdiff := totalDist_sub_totalDist_deleteVert_of_isVertexTransitive
    (isVertexTransitive_circulantDigraph 85 {4}) 0
  rw [outTransmission_circulant_85_4, sum_detours_circulant_85_4, totalDist_circulant_85_4]
    at hdiff
  omega

/-- `circulantDigraph 85 {4}` is an oriented Šoltés' digraph. -/
theorem isSoltesDigraph_circulant_85_4 : IsSoltesDigraph (circulantDigraph 85 {4}) := by
  refine isSoltesDigraph_of_isVertexTransitive
    (isVertexTransitive_circulantDigraph 85 {4}) 0
    isOriented_circulant_85_4.isLoopless
    (isStronglyConnected_circulantDigraph 85 {4})
    (isStronglyConnected_deleteVert_circulantDigraph (by omega) (Finset.singleton_nonempty 4)
      (by simp) 0) ?_
  rw [totalDist_circulant_85_4, totalDist_deleteVert_circulant_85_4]

end ConcreteExamples

end Papers.arxiv_2501_00102
