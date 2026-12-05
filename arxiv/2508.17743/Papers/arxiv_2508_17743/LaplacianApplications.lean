module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangshuai Dong, Tingzeng Wu, HongJian Lai,
   "Hook immanantal equalities for linear combination matrices of (di)graphs and their
   applications", arXiv:2508.17743v1, https://arxiv.org/abs/2508.17743v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2508_17743.UndirectedRecursion

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Laplacian, Signless Laplacian, and Bipartite Hook Immanantal Applications

Specializes the undirected vertex-expansion and single-edge-deletion recursions for
`hookImmanantPoly` of `linearCombMatrix` to `G.lapMatrix R` and `G.signlessLapMatrix R`, deduces
the $k = 1$ (`Matrix.charpoly`), $k = 2$, and $k = |V|$ (`permanentPoly`) recursions, refutes the
printed edge-deletion formula for $\Phi_2(L(G), x)$ on `pathGraph 3`, and proves
$\Phi_k(L(G), x) = \Phi_k(Q(G), x)$ and $\psi(L(G), x) = \psi(Q(G), x)$ for bipartite graphs via
strong induction and evenness of bipartite cycles.

## Source correspondence

Corresponds to Section 4.1 (`arXiv:2508.17743v1`, `.tex` lines 703–838) under standard Lean
axioms: `\label{coro4.1}`, Wu et al. $\Phi_2(L(G), x)$ corollaries, Liu and Wu
Laplacian permanental corollaries, Guo et al. signless Laplacian characteristic
corollaries, Liu and Wu signless Laplacian permanental corollaries, `\label{coro4.5}` (Yu and Qu),
and `\label{cor4.13}` (Faria).

## Formalization Notes

In `arXiv:2508.17743v1` Section 4.1 (unnumbered Wu et al. edge-deletion formula, `.tex` lines
751–753), three coefficients differ from `hookImmanantPoly_two_lapMatrix_deleteEdge`: the
subtracted sum over $u_i \notin \{u_j, v_j\}$ prints $(x - d_{u_i} + 1)$ instead of
$(x - d_{u_i})$, the $1$-vertex minors print $+\varphi(L_{v_j}(G-e)) - \varphi(L_{u_j}(G-e))$
instead of canceling, and the $\{u_j, v_j\}$ coefficient prints $-2(x - d(u_j) + 1)$ instead of
$-(2x - d(u_j) - d(v_j))$. This printed equality is refuted over $\mathbb{R}$ on `pathGraph 3`
by `not_wu_hookImmanantPoly_two_lapMatrix_deleteEdge_printed`.
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2508_17743

open SimpleGraph

section Helpers

private theorem lapMatrix_apply_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Type*) [CommRing R] (w : V) :
    G.lapMatrix R w w = (G.degree w : R) := by
  rw [← linearCombMatrix_one_neg_one G R, linearCombMatrix_apply_eq, one_mul]

private theorem cycle_neg_one_pow_mul_sub {V R : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [CommRing R] (M : Matrix V V R) (C : G.SimpleCycle) (k : ℤ) :
    Polynomial.C ((-1 : R) ^ C.length) * ((-1 : R[X]) ^ C.length *
        hookImmanantPoly (k - C.length) (principalSubmatrix M (simpleCycleVerts C)) -
      hookImmanantPoly k (principalSubmatrix M (simpleCycleVerts C))) =
      hookImmanantPoly (k - C.length) (principalSubmatrix M (simpleCycleVerts C)) -
        (-1 : R[X]) ^ C.length *
          hookImmanantPoly k (principalSubmatrix M (simpleCycleVerts C)) := by
  rw [map_pow, map_neg, map_one, mul_sub, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul]

private theorem charpoly_principalSubmatrix_lapMatrix_singleton_eq {V R : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] [CommRing R] {u v : V}
    (huv : G.Adj u v) :
    (principalSubmatrix (G.lapMatrix R) {u}).charpoly =
      (principalSubmatrix ((G.deleteEdges {s(u, v)}).lapMatrix R) {u}).charpoly -
        (principalSubmatrix (G.lapMatrix R) {u, v}).charpoly := by
  have hv_not : v ∉ ({u} : Finset V) := Finset.notMem_singleton.mpr huv.ne.symm
  have hmat := principalSubmatrix_lapMatrix_eq_deleteEdges_add_single R
    (S := {u}) (Finset.mem_singleton_self u) hv_not huv.symm
  rw [Sym2.eq_swap] at hmat; rw [hmat, charpoly_add_single, map_one, one_mul]
  let e : {x : {w : V // w ∉ ({u} : Finset V)} // x ∉ ({⟨v, hv_not⟩} : Finset _)} ≃
      {w : V // w ∉ ({u, v} : Finset V)} :=
    ⟨fun x ↦ ⟨x.1.1, fun h ↦ by
      rcases Finset.mem_insert.mp h with heq | h'
      · exact x.1.2 (Finset.mem_singleton.mpr heq)
      · exact x.2 (Finset.mem_singleton.mpr (Subtype.ext (Finset.mem_singleton.mp h')))⟩,
     fun w ↦ ⟨⟨w.1, fun h ↦ w.2 (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h)))⟩,
      fun h ↦ w.2 (Finset.mem_insert_of_mem
        (Finset.mem_singleton.mpr (congrArg Subtype.val (Finset.mem_singleton.mp h))))⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsub : principalSubmatrix (principalSubmatrix ((G.deleteEdges {s(u, v)}).lapMatrix R) {u})
      ({⟨v, hv_not⟩} : Finset {w : V // w ∉ ({u} : Finset V)}) =
      (principalSubmatrix ((G.deleteEdges {s(u, v)}).lapMatrix R) {u, v}).submatrix e e := by
    ext i j; simp [e]
  rw [hsub, charpoly_submatrix_equiv e _, principalSubmatrix_lapMatrix_deleteEdges_of_subset G R
    (Finset.mem_insert_self u {v}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))]

private theorem one_le_card_simpleCycleVerts {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (C : G.SimpleCycle) : 1 ≤ (simpleCycleVerts C).card := by
  have h := three_le_card_simpleCycleVerts C; omega

private theorem sum_pair_charpoly {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) (s : Finset V) (v : V) :
    ∑ u ∈ s, (hookImmanantPoly (1 - 2) (principalSubmatrix M {u, v}) -
        hookImmanantPoly 1 (principalSubmatrix M {u, v})) =
      -∑ u ∈ s, (principalSubmatrix M {u, v}).charpoly := by
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [show (1 : ℤ) - 2 = -1 by rfl, hookImmanantPoly_neg_one_sub_one_principalSubmatrix_pair]

private theorem sum_cycle_charpoly_lap {V R : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [CommRing R] (M : Matrix V V R) (S : Finset G.SimpleCycle) :
    ∑ C ∈ S, (hookImmanantPoly (1 - C.length) (principalSubmatrix M (simpleCycleVerts C)) -
        (-1 : R[X]) ^ C.length * hookImmanantPoly 1 (principalSubmatrix M (simpleCycleVerts C))) =
      -∑ C ∈ S, (-1 : R[X]) ^ C.length * (principalSubmatrix M (simpleCycleVerts C)).charpoly := by
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun C _ ↦ ?_
  have hsub := hookImmanantPoly_one_sub_card_sub_pow_mul_one M (one_le_card_simpleCycleVerts C)
  rw [card_simpleCycleVerts_eq_length C] at hsub; rw [hsub]; ring

private theorem sum_cycle_charpoly_signless {V R : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [CommRing R] (M : Matrix V V R) (S : Finset G.SimpleCycle) :
    ∑ C ∈ S, ((-1 : R[X]) ^ C.length *
          hookImmanantPoly (1 - C.length) (principalSubmatrix M (simpleCycleVerts C)) -
        hookImmanantPoly 1 (principalSubmatrix M (simpleCycleVerts C))) =
      -∑ C ∈ S, (principalSubmatrix M (simpleCycleVerts C)).charpoly := by
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [← card_simpleCycleVerts_eq_length C,
    hookImmanantPoly_one_sub_card_cycle_sign M (one_le_card_simpleCycleVerts C)]

private theorem expand_card_minors_perm {V R : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [CommRing R] (M : Matrix V V R) (v : V) :
    hookImmanantPoly (Fintype.card V - 1) (principalSubmatrix M {v}) +
        hookImmanantPoly (Fintype.card V) (principalSubmatrix M {v}) =
      permanentPoly (principalSubmatrix M {v}) ∧
    ∑ u ∈ G.neighborFinset v,
        (hookImmanantPoly (Fintype.card V - 2) (principalSubmatrix M {u, v}) -
          hookImmanantPoly (Fintype.card V) (principalSubmatrix M {u, v})) =
      ∑ u ∈ G.neighborFinset v, permanentPoly (principalSubmatrix M {u, v}) :=
  ⟨by rw [add_comm (hookImmanantPoly (Fintype.card V - 1) _), add_comm,
        hookImmanantPoly_card_sub_one_add_card_principalSubmatrix_singleton],
   Finset.sum_congr rfl fun u hu ↦ hookImmanantPoly_card_sub_two_sub_card_principalSubmatrix_pair M
     ((G.mem_neighborFinset v u).mp hu).ne.symm⟩

private theorem sum_cycle_perm_lap {V R : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [CommRing R] (M : Matrix V V R) (S : Finset G.SimpleCycle) :
    ∑ C ∈ S, (hookImmanantPoly (Fintype.card V - C.length)
          (principalSubmatrix M (simpleCycleVerts C)) -
        (-1 : R[X]) ^ C.length *
          hookImmanantPoly (Fintype.card V) (principalSubmatrix M (simpleCycleVerts C))) =
      ∑ C ∈ S, permanentPoly (principalSubmatrix M (simpleCycleVerts C)) :=
  Finset.sum_congr rfl fun C _ ↦ by
    rw [← card_simpleCycleVerts_eq_length C, hookImmanantPoly_card_sub_principalSubmatrix,
      hookImmanantPoly_card_principalSubmatrix_eq_zero M (one_le_card_simpleCycleVerts C),
      mul_zero, sub_zero]

private theorem sum_cycle_perm_signless {V R : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [CommRing R] (M : Matrix V V R) (S : Finset G.SimpleCycle) :
    ∑ C ∈ S, ((-1 : R[X]) ^ C.length *
          hookImmanantPoly (Fintype.card V - C.length)
            (principalSubmatrix M (simpleCycleVerts C)) -
        hookImmanantPoly (Fintype.card V) (principalSubmatrix M (simpleCycleVerts C))) =
      ∑ C ∈ S, (-1 : R[X]) ^ C.length *
        permanentPoly (principalSubmatrix M (simpleCycleVerts C)) :=
  Finset.sum_congr rfl fun C _ ↦ by
    rw [← card_simpleCycleVerts_eq_length C, hookImmanantPoly_card_sub_principalSubmatrix,
      hookImmanantPoly_card_principalSubmatrix_eq_zero M (one_le_card_simpleCycleVerts C), sub_zero]

private theorem deleteEdge_one_minors_charpoly {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (M M' : Matrix V V R) (u v : V) :
    hookImmanantPoly 1 M' - (hookImmanantPoly 1 (principalSubmatrix M' {v}) +
        hookImmanantPoly (1 - 1) (principalSubmatrix M' {v})) -
      (hookImmanantPoly 1 (principalSubmatrix M' {u}) +
        hookImmanantPoly (1 - 1) (principalSubmatrix M' {u})) +
      2 * (hookImmanantPoly (1 - 1) (principalSubmatrix M {u, v}) +
        hookImmanantPoly (1 - 2) (principalSubmatrix M {u, v})) =
      M'.charpoly - (principalSubmatrix M' {u}).charpoly -
        (principalSubmatrix M' {v}).charpoly := by
  have : Nonempty V := ⟨u⟩
  rw [hookImmanantPoly_one_eq_charpoly, show (1 : ℤ) - 1 = 0 by rfl,
    show (1 : ℤ) - 2 = -1 by rfl, add_comm (hookImmanantPoly 1 (principalSubmatrix M' {v})),
    add_comm (hookImmanantPoly 1 (principalSubmatrix M' {u})),
    hookImmanantPoly_zero_add_one_principalSubmatrix_singleton,
    hookImmanantPoly_zero_add_one_principalSubmatrix_singleton,
    hookImmanantPoly_zero_add_neg_one_principalSubmatrix_pair, mul_zero, add_zero]; ring

private theorem deleteEdge_card_minors_perm {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (M M' : Matrix V V R) {u v : V} (hne : u ≠ v) :
    hookImmanantPoly (Fintype.card V) M' -
      (hookImmanantPoly (Fintype.card V) (principalSubmatrix M' {v}) +
        hookImmanantPoly (Fintype.card V - 1) (principalSubmatrix M' {v})) -
      (hookImmanantPoly (Fintype.card V) (principalSubmatrix M' {u}) +
        hookImmanantPoly (Fintype.card V - 1) (principalSubmatrix M' {u})) +
      2 * (hookImmanantPoly (Fintype.card V - 1) (principalSubmatrix M {u, v}) +
        hookImmanantPoly (Fintype.card V - 2) (principalSubmatrix M {u, v})) =
      permanentPoly M' - permanentPoly (principalSubmatrix M' {v}) -
        permanentPoly (principalSubmatrix M' {u}) +
        2 * permanentPoly (principalSubmatrix M {u, v}) := by
  have : Nonempty V := ⟨u⟩
  rw [hookImmanantPoly_card_eq_permanentPoly,
    add_comm (hookImmanantPoly (Fintype.card V) (principalSubmatrix M' {v})),
    add_comm (hookImmanantPoly (Fintype.card V) (principalSubmatrix M' {u})),
    hookImmanantPoly_card_sub_one_add_card_principalSubmatrix_singleton,
    hookImmanantPoly_card_sub_one_add_card_principalSubmatrix_singleton,
    hookImmanantPoly_card_sub_one_add_card_sub_two_principalSubmatrix_pair _ hne]

end Helpers

section LaplacianPolynomials

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {R : Type*} [CommRing R]

/-- **Vertex expansion for the hook immanantal polynomial of the Laplacian matrix**: expresses
`hookImmanantPoly k (G.lapMatrix R)` in terms of vertex-deleted minors at `v`, edge-endpoint minors
`{u, v}` for `u ∈ G.neighborFinset v`, and simple cycles passing through `v`. -/
theorem hookImmanantPoly_lapMatrix_expand_vertex (v : V) (k : ℤ) :
    hookImmanantPoly k (G.lapMatrix R) =
      (Polynomial.X - Polynomial.C (G.degree v : R)) *
        (hookImmanantPoly (k - 1) (principalSubmatrix (G.lapMatrix R) {v}) +
          hookImmanantPoly k (principalSubmatrix (G.lapMatrix R) {v})) +
      ∑ u ∈ G.neighborFinset v,
        (hookImmanantPoly (k - 2) (principalSubmatrix (G.lapMatrix R) {u, v}) -
          hookImmanantPoly k (principalSubmatrix (G.lapMatrix R) {u, v})) +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        (hookImmanantPoly (k - C.length)
            (principalSubmatrix (G.lapMatrix R) (simpleCycleVerts C)) -
          (-1 : R[X]) ^ C.length *
            hookImmanantPoly k (principalSubmatrix (G.lapMatrix R) (simpleCycleVerts C))) := by
  have h := hookImmanantPoly_linearCombMatrix_expand_vertex G (1 : R) (-1) v k
  rw [linearCombMatrix_one_neg_one G R, one_mul] at h
  simpa only [neg_one_sq, map_one, one_mul, cycle_neg_one_pow_mul_sub] using h

/-- **Single-edge-deletion equality for the hook immanantal polynomial of the Laplacian matrix**:
relates `hookImmanantPoly k (G.lapMatrix R)` across deleting an edge `s(u, v)` to `G.deleteEdges
{s(u, v)}`, vertex-deleted minors at `u` and `v`, the `{u, v}` minor, and simple cycles containing
`s(u, v)`. -/
theorem hookImmanantPoly_lapMatrix_deleteEdge {u v : V} (huv : G.Adj u v) (k : ℤ) :
    hookImmanantPoly k (G.lapMatrix R) =
      hookImmanantPoly k ((G.deleteEdges {s(u, v)}).lapMatrix R) -
      (hookImmanantPoly k (principalSubmatrix ((G.deleteEdges {s(u, v)}).lapMatrix R) {v}) +
        hookImmanantPoly (k - 1)
          (principalSubmatrix ((G.deleteEdges {s(u, v)}).lapMatrix R) {v})) -
      (hookImmanantPoly k (principalSubmatrix ((G.deleteEdges {s(u, v)}).lapMatrix R) {u}) +
        hookImmanantPoly (k - 1)
          (principalSubmatrix ((G.deleteEdges {s(u, v)}).lapMatrix R) {u})) +
      2 * (hookImmanantPoly (k - 1) (principalSubmatrix (G.lapMatrix R) {u, v}) +
        hookImmanantPoly (k - 2) (principalSubmatrix (G.lapMatrix R) {u, v})) +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
        (hookImmanantPoly (k - C.length)
            (principalSubmatrix (G.lapMatrix R) (simpleCycleVerts C)) -
          (-1 : R[X]) ^ C.length *
            hookImmanantPoly k (principalSubmatrix (G.lapMatrix R) (simpleCycleVerts C))) := by
  have h := hookImmanantPoly_linearCombMatrix_deleteEdge G (1 : R) (-1) huv k
  rw [linearCombMatrix_one_neg_one G R,
    linearCombMatrix_one_neg_one (G.deleteEdges {s(u, v)}) R] at h
  have h1 : ((1 : R) ^ 2 - (-1 : R) ^ 2 : R) = 0 := by ring
  have h2 : (2 * (1 : R) ^ 2 : R) = 2 := by ring
  have h3 : ((1 : R) ^ 2 + (-1 : R) ^ 2 : R) = 2 := by ring
  simp_rw [h1, h2, h3, map_zero, zero_mul, zero_add, map_one, one_mul, map_ofNat,
    cycle_neg_one_pow_mul_sub] at h; rw [h]; ring

/-- **Vertex expansion for the Laplacian characteristic polynomial**: specializes
`hookImmanantPoly_lapMatrix_expand_vertex` at $k = 1$. -/
theorem charpoly_lapMatrix_expand_vertex (v : V) :
    (G.lapMatrix R).charpoly =
      (Polynomial.X - Polynomial.C (G.degree v : R)) *
        (principalSubmatrix (G.lapMatrix R) {v}).charpoly -
      ∑ u ∈ G.neighborFinset v, (principalSubmatrix (G.lapMatrix R) {u, v}).charpoly -
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        (-1 : R[X]) ^ C.length *
          (principalSubmatrix (G.lapMatrix R) (simpleCycleVerts C)).charpoly := by
  have : Nonempty V := ⟨v⟩
  have h := hookImmanantPoly_lapMatrix_expand_vertex G (R := R) v 1
  rw [hookImmanantPoly_one_eq_charpoly, show (1 : ℤ) - 1 = 0 by rfl,
    hookImmanantPoly_zero_add_one_principalSubmatrix_singleton,
    sum_pair_charpoly, sum_cycle_charpoly_lap] at h; rw [h]; ring

/-- **Single-edge-deletion equality for the Laplacian characteristic polynomial**: specializes
`hookImmanantPoly_lapMatrix_deleteEdge` at $k = 1$. -/
theorem charpoly_lapMatrix_deleteEdge {u v : V} (huv : G.Adj u v) :
    (G.lapMatrix R).charpoly =
      ((G.deleteEdges {s(u, v)}).lapMatrix R).charpoly -
      (principalSubmatrix ((G.deleteEdges {s(u, v)}).lapMatrix R) {u}).charpoly -
      (principalSubmatrix ((G.deleteEdges {s(u, v)}).lapMatrix R) {v}).charpoly -
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
        (-1 : R[X]) ^ C.length *
          (principalSubmatrix (G.lapMatrix R) (simpleCycleVerts C)).charpoly := by
  have : Nonempty V := ⟨u⟩
  have h := hookImmanantPoly_lapMatrix_deleteEdge G (R := R) huv 1
  rw [hookImmanantPoly_one_eq_charpoly, deleteEdge_one_minors_charpoly,
    sum_cycle_charpoly_lap] at h; rw [h]; ring

/-- **Vertex expansion for the second Laplacian hook immanantal polynomial** $\Phi_2(L(G), x)$. -/
theorem hookImmanantPoly_two_lapMatrix_expand_vertex (v : V) :
    hookImmanantPoly 2 (G.lapMatrix R) =
      ∑ w ∈ Finset.univ.erase v,
        (Polynomial.X - Polynomial.C (G.degree w : R)) *
          (principalSubmatrix (G.lapMatrix R) {w}).charpoly +
      ∑ w ∈ G.neighborFinset v, (principalSubmatrix (G.lapMatrix R) {v, w}).charpoly +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        (-1 : R[X]) ^ C.length *
          (principalSubmatrix (G.lapMatrix R) (simpleCycleVerts C)).charpoly := by
  have : Nonempty V := ⟨v⟩
  rw [hookImmanantPoly_two_eq_charpoly (G.lapMatrix R)]; simp_rw [lapMatrix_apply_eq]
  rw [← Finset.add_sum_erase Finset.univ (fun w : V ↦ (Polynomial.X - Polynomial.C
      (G.degree w : R)) * (principalSubmatrix (G.lapMatrix R) {w}).charpoly) (Finset.mem_univ v),
    charpoly_lapMatrix_expand_vertex G v, show ∑ w ∈ G.neighborFinset v,
      (principalSubmatrix (G.lapMatrix R) {w, v}).charpoly = ∑ w ∈ G.neighborFinset v,
      (principalSubmatrix (G.lapMatrix R) {v, w}).charpoly from Finset.sum_congr rfl fun w _ ↦
      charpoly_principalSubmatrix_pair_comm (G.lapMatrix R) w v]; ring

/-- **Repaired single-edge-deletion equality for the second Laplacian hook immanantal polynomial**
$\Phi_2(L(G), x)$ along an edge `s(u, v)`. -/
theorem hookImmanantPoly_two_lapMatrix_deleteEdge {u v : V} (huv : G.Adj u v) :
    hookImmanantPoly 2 (G.lapMatrix R) =
      hookImmanantPoly 2 ((G.deleteEdges {s(u, v)}).lapMatrix R) +
      ∑ w ∈ Finset.univ.filter (fun w ↦ w ≠ u ∧ w ≠ v),
        ((Polynomial.X - Polynomial.C (G.degree w : R)) *
            (principalSubmatrix (G.lapMatrix R) {w}).charpoly -
          (Polynomial.X - Polynomial.C (G.degree w : R)) *
            (principalSubmatrix ((G.deleteEdges {s(u, v)}).lapMatrix R) {w}).charpoly) -
      (2 * Polynomial.X - Polynomial.C ((G.degree u : R) + (G.degree v : R))) *
        (principalSubmatrix (G.lapMatrix R) {u, v}).charpoly +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
        (-1 : R[X]) ^ C.length *
          (principalSubmatrix (G.lapMatrix R) (simpleCycleVerts C)).charpoly := by
  have : Nonempty V := ⟨u⟩; let G' := G.deleteEdges {s(u, v)}
  have h2G := hookImmanantPoly_two_eq_charpoly (G.lapMatrix R)
  have h2G' := hookImmanantPoly_two_eq_charpoly (G'.lapMatrix R)
  simp_rw [lapMatrix_apply_eq] at h2G h2G'
  have hsplit : ∀ f : V → R[X], ∑ w : V, f w =
      f u + f v + ∑ w ∈ Finset.univ.filter (fun w ↦ w ≠ u ∧ w ≠ v), f w := fun f ↦ by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ u), ← Finset.add_sum_erase
      (Finset.univ.erase u) f (Finset.mem_erase.mpr ⟨huv.ne.symm, Finset.mem_univ v⟩), ← add_assoc]
    congr 2; ext w; simp [Finset.mem_erase, Finset.mem_filter]; tauto
  rw [hsplit] at h2G h2G'
  have hrest : ∑ w ∈ Finset.univ.filter (fun w ↦ w ≠ u ∧ w ≠ v),
      (Polynomial.X - Polynomial.C (G'.degree w : R)) *
        (principalSubmatrix (G'.lapMatrix R) {w}).charpoly =
      ∑ w ∈ Finset.univ.filter (fun w ↦ w ≠ u ∧ w ≠ v),
        (Polynomial.X - Polynomial.C (G.degree w : R)) *
          (principalSubmatrix (G'.lapMatrix R) {w}).charpoly := Finset.sum_congr rfl fun w hw ↦ by
    rcases (Finset.mem_filter.mp hw).2 with ⟨hwu, hwv⟩
    rw [degree_deleteEdges_singleton_of_ne G hwu hwv]
  have hdu : (G.degree u : R) = (G'.degree u : R) + 1 := by
    rw [← degree_deleteEdges_singleton_left huv, Nat.cast_add, Nat.cast_one]
  have hdv : (G.degree v : R) = (G'.degree v : R) + 1 := by
    rw [← degree_deleteEdges_singleton_right huv, Nat.cast_add, Nat.cast_one]
  have hPu := charpoly_principalSubmatrix_lapMatrix_singleton_eq (R := R) huv
  have hPv := charpoly_principalSubmatrix_lapMatrix_singleton_eq (R := R) huv.symm
  rw [Sym2.eq_swap, charpoly_principalSubmatrix_pair_comm] at hPv
  rw [hrest] at h2G'
  rw [h2G, h2G', charpoly_lapMatrix_deleteEdge G (R := R) huv, hPu, hPv, hdu, hdv,
    Finset.sum_sub_distrib]
  dsimp only [G']; simp only [map_add, map_one]; ring

omit [Fintype V] [DecidableEq V] G [DecidableRel G.Adj] R [CommRing R] in
private theorem eval_zero_charpoly_fin3_pair (M : Matrix (Fin 3) (Fin 3) ℝ)
    (a b : Fin 3) {S : Finset (Fin 3)} (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b)
    (hall : ∀ w : Fin 3, w ∉ S → w = a ∨ w = b) :
    (principalSubmatrix M S).charpoly.eval 0 = M a a * M b b - M a b * M b a := by
  let e : Fin 2 ≃ {w : Fin 3 // w ∉ S} :=
    ⟨fun i ↦ if i = 0 then ⟨a, ha⟩ else ⟨b, hb⟩, fun w ↦ if w.1 = a then 0 else 1,
     fun i ↦ by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [hab.symm],
     fun w ↦ by rcases hall w.1 w.2 with h | h <;> exact Subtype.ext (by simp [h, hab.symm])⟩
  rw [Matrix.eval_charpoly, Matrix.scalar_apply]
  have hneg : (Matrix.diagonal fun _ : {w : Fin 3 // w ∉ S} ↦ (0 : ℝ)) -
      principalSubmatrix M S = -principalSubmatrix M S := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hneg, ← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]; simp [e]

omit [Fintype V] [DecidableEq V] G [DecidableRel G.Adj] R [CommRing R] in
private theorem eval_zero_charpoly_fin3_single (M : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3)
    {S : Finset (Fin 3)} (hc : c ∉ S) (hall : ∀ w : Fin 3, w ∉ S → w = c) :
    (principalSubmatrix M S).charpoly.eval 0 = -M c c := by
  let e : Fin 1 ≃ {w : Fin 3 // w ∉ S} :=
    ⟨fun _ ↦ ⟨c, hc⟩, fun _ ↦ 0, fun i ↦ (Fin.eq_zero i).symm,
      fun w ↦ Subtype.ext (hall w.1 w.2).symm⟩
  rw [Matrix.eval_charpoly, Matrix.scalar_apply]
  have hneg : (Matrix.diagonal fun _ : {w : Fin 3 // w ∉ S} ↦ (0 : ℝ)) -
      principalSubmatrix M S = -principalSubmatrix M S := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hneg, ← Matrix.det_submatrix_equiv_self e, Matrix.det_unique]; simp [e]

omit [Fintype V] [DecidableEq V] G [DecidableRel G.Adj] R [CommRing R] in
/-- **Counterexample to the printed edge-deletion formula for $\Phi_2(L(G), x)$**: on the path
graph `pathGraph 3` along the edge `s(0, 1)`, `hookImmanantPoly 2 ((pathGraph 3).lapMatrix ℝ)`
does not equal the printed formula of Wu et al. -/
theorem not_wu_hookImmanantPoly_two_lapMatrix_deleteEdge_printed :
    (pathGraph 3).Connected ∧ (pathGraph 3).Adj (0 : Fin 3) 1 ∧
      (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) ∧
    hookImmanantPoly 2 ((pathGraph 3).lapMatrix ℝ) ≠
      hookImmanantPoly 2 (((pathGraph 3).deleteEdges {s((0 : Fin 3), 1)}).lapMatrix ℝ) +
        (∑ w ∈ Finset.univ.filter (fun w : Fin 3 ↦ w ≠ 0 ∧ w ≠ 1),
            (Polynomial.X - Polynomial.C ((pathGraph 3).degree w : ℝ)) *
              (principalSubmatrix ((pathGraph 3).lapMatrix ℝ) {w}).charpoly -
          ∑ w ∈ Finset.univ.filter (fun w : Fin 3 ↦ w ≠ 0 ∧ w ≠ 1),
            (Polynomial.X - Polynomial.C ((pathGraph 3).degree w : ℝ) + 1) *
              (principalSubmatrix
                  (((pathGraph 3).deleteEdges {s((0 : Fin 3), 1)}).lapMatrix ℝ)
                {w}).charpoly) +
        (principalSubmatrix (((pathGraph 3).deleteEdges {s((0 : Fin 3), 1)}).lapMatrix ℝ)
            {1}).charpoly -
        (principalSubmatrix (((pathGraph 3).deleteEdges {s((0 : Fin 3), 1)}).lapMatrix ℝ)
            {0}).charpoly -
        2 * (Polynomial.X - Polynomial.C ((pathGraph 3).degree (0 : Fin 3) : ℝ) + 1) *
          (principalSubmatrix ((pathGraph 3).lapMatrix ℝ) {0, 1}).charpoly +
        2 * ∑ C ∈ (pathGraph 3).allSimpleCycles.filter
            (fun C ↦ s((0 : Fin 3), 1) ∈ C.edges),
          (-1 : ℝ[X]) ^ C.length *
            (principalSubmatrix ((pathGraph 3).lapMatrix ℝ) (simpleCycleVerts C)).charpoly := by
  have hadj01 : (pathGraph 3).Adj (0 : Fin 3) 1 := by decide
  refine ⟨connected_pathGraph_add_one 2, hadj01, by decide, fun heq ↦ ?_⟩
  let G := pathGraph 3; let G' := G.deleteEdges {s((0 : Fin 3), 1)}
  rw [hookImmanantPoly_two_lapMatrix_deleteEdge G (R := ℝ) hadj01] at heq
  have hfilt : Finset.univ.filter (fun w : Fin 3 ↦ w ≠ 0 ∧ w ≠ 1) = {2} := by decide
  rw [hfilt, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton] at heq
  have heval := congrArg (Polynomial.eval 0) heq
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_one] at heval
  have hd0 : G.degree (0 : Fin 3) = 1 := by decide
  have hd1 : G.degree (1 : Fin 3) = 2 := by decide
  have hd2 : G.degree (2 : Fin 3) = 1 := by decide
  have hd0' : G'.degree (0 : Fin 3) = 0 := by
    have h := degree_deleteEdges_singleton_left hadj01; change G'.degree 0 + 1 = G.degree 0 at h
    rw [hd0] at h; omega
  have hd1' : G'.degree (1 : Fin 3) = 1 := by
    have h := degree_deleteEdges_singleton_right hadj01; change G'.degree 1 + 1 = G.degree 1 at h
    rw [hd1] at h; omega
  have hd2' : G'.degree (2 : Fin 3) = 1 := by
    change G'.degree 2 = G.degree 2
    rw [degree_deleteEdges_singleton_of_ne G (by decide) (by decide), hd2]
  have hne : ∀ {a b : Fin 3}, a ≠ b →
      G'.lapMatrix ℝ a b = if G'.Adj a b then -1 else 0 := fun hne ↦ by
    rw [← linearCombMatrix_one_neg_one G' ℝ, linearCombMatrix_apply_ne G' (1 : ℝ) (-1) hne]
  have hn01 : ¬ G'.Adj 0 1 := fun h ↦ by rw [deleteEdges_adj] at h; exact h.2 (Set.mem_singleton _)
  have hn02 : ¬ G'.Adj 0 2 := fun h ↦ by rw [deleteEdges_adj] at h; exact absurd h.1 (by decide)
  have ha12 : G'.Adj 1 2 := by
    rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]; refine ⟨by decide, fun h ↦ ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> revert h1 h2 <;> decide
  have hP2' : (principalSubmatrix (G'.lapMatrix ℝ) {2}).charpoly.eval 0 = 0 := by
    rw [eval_zero_charpoly_fin3_pair _ 0 1 (by decide) (by decide) (by decide) (by decide),
      lapMatrix_apply_eq, lapMatrix_apply_eq, hd0', hd1', hne (by decide),
      ite_eq_right_iff.mpr fun h ↦ (hn01 h).elim]; norm_num
  have hP1' : (principalSubmatrix (G'.lapMatrix ℝ) {1}).charpoly.eval 0 = 0 := by
    rw [eval_zero_charpoly_fin3_pair _ 0 2 (by decide) (by decide) (by decide) (by decide),
      lapMatrix_apply_eq, lapMatrix_apply_eq, hd0', hd2', hne (by decide),
      ite_eq_right_iff.mpr fun h ↦ (hn02 h).elim]; norm_num
  have hP0' : (principalSubmatrix (G'.lapMatrix ℝ) {0}).charpoly.eval 0 = 0 := by
    rw [eval_zero_charpoly_fin3_pair _ 1 2 (by decide) (by decide) (by decide) (by decide),
      lapMatrix_apply_eq, lapMatrix_apply_eq, hd1', hd2', hne (by decide), hne (by decide),
      ite_eq_left_iff.mpr fun h ↦ (h ha12).elim,
      ite_eq_left_iff.mpr fun h ↦ (h ha12.symm).elim]; norm_num
  have hP01 : (principalSubmatrix (G.lapMatrix ℝ) {0, 1}).charpoly.eval 0 = -1 := by
    rw [eval_zero_charpoly_fin3_single _ 2 (by decide) (by decide), lapMatrix_apply_eq, hd2]
    norm_num
  change _ = _ at heval; rw [hP2', hP1', hP0', hP01, hd0, hd1, hd2] at heval
  norm_num at heval; linarith

/-- **Vertex expansion for the Laplacian permanental polynomial** $\psi(L(G), x)$ ($k = |V|$). -/
theorem permanentPoly_lapMatrix_expand_vertex (v : V) :
    permanentPoly (G.lapMatrix R) =
      (Polynomial.X - Polynomial.C (G.degree v : R)) *
        permanentPoly (principalSubmatrix (G.lapMatrix R) {v}) +
      ∑ u ∈ G.neighborFinset v, permanentPoly (principalSubmatrix (G.lapMatrix R) {u, v}) +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        permanentPoly (principalSubmatrix (G.lapMatrix R) (simpleCycleVerts C)) := by
  have : Nonempty V := ⟨v⟩
  have h := hookImmanantPoly_lapMatrix_expand_vertex G (R := R) v (Fintype.card V)
  rw [hookImmanantPoly_card_eq_permanentPoly, (expand_card_minors_perm G (G.lapMatrix R) v).1,
    (expand_card_minors_perm G (G.lapMatrix R) v).2, sum_cycle_perm_lap] at h; exact h

/-- **Single-edge-deletion equality for the Laplacian permanental polynomial** $\psi(L(G), x)$
($k = |V|$). -/
theorem permanentPoly_lapMatrix_deleteEdge {u v : V} (huv : G.Adj u v) :
    permanentPoly (G.lapMatrix R) =
      permanentPoly ((G.deleteEdges {s(u, v)}).lapMatrix R) -
      permanentPoly (principalSubmatrix ((G.deleteEdges {s(u, v)}).lapMatrix R) {v}) -
      permanentPoly (principalSubmatrix ((G.deleteEdges {s(u, v)}).lapMatrix R) {u}) +
      2 * permanentPoly (principalSubmatrix (G.lapMatrix R) {u, v}) +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
        permanentPoly (principalSubmatrix (G.lapMatrix R) (simpleCycleVerts C)) := by
  have : Nonempty V := ⟨u⟩
  have h := hookImmanantPoly_lapMatrix_deleteEdge G (R := R) huv (Fintype.card V)
  rw [hookImmanantPoly_card_eq_permanentPoly, deleteEdge_card_minors_perm _ _ huv.ne,
    sum_cycle_perm_lap] at h; exact h

end LaplacianPolynomials

section SignlessLaplacianPolynomials

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {R : Type*} [CommRing R]

/-- **Vertex expansion for the hook immanantal polynomial of the signless Laplacian matrix**:
expresses `hookImmanantPoly k (G.signlessLapMatrix R)` in terms of vertex-deleted minors at `v`,
edge-endpoint minors `{u, v}` for `u ∈ G.neighborFinset v`, and simple cycles through `v`. -/
theorem hookImmanantPoly_signlessLapMatrix_expand_vertex (v : V) (k : ℤ) :
    hookImmanantPoly k (G.signlessLapMatrix R) =
      (Polynomial.X - Polynomial.C (G.degree v : R)) *
        (hookImmanantPoly (k - 1) (principalSubmatrix (G.signlessLapMatrix R) {v}) +
          hookImmanantPoly k (principalSubmatrix (G.signlessLapMatrix R) {v})) +
      ∑ u ∈ G.neighborFinset v,
        (hookImmanantPoly (k - 2) (principalSubmatrix (G.signlessLapMatrix R) {u, v}) -
          hookImmanantPoly k (principalSubmatrix (G.signlessLapMatrix R) {u, v})) +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        ((-1 : R[X]) ^ C.length *
            hookImmanantPoly (k - C.length)
              (principalSubmatrix (G.signlessLapMatrix R) (simpleCycleVerts C)) -
          hookImmanantPoly k
            (principalSubmatrix (G.signlessLapMatrix R) (simpleCycleVerts C))) := by
  have h := hookImmanantPoly_linearCombMatrix_expand_vertex G (1 : R) 1 v k
  rw [linearCombMatrix_one_one G R, one_mul] at h
  simpa only [one_pow, map_one, one_mul] using h

/-- **Single-edge-deletion equality for the hook immanantal polynomial of the signless Laplacian
matrix**: relates `hookImmanantPoly k (G.signlessLapMatrix R)` across deleting an edge `s(u, v)` to
`G.deleteEdges {s(u, v)}`, vertex-deleted minors at `u` and `v`, the `{u, v}` minor, and simple
cycles containing `s(u, v)`. -/
theorem hookImmanantPoly_signlessLapMatrix_deleteEdge {u v : V} (huv : G.Adj u v) (k : ℤ) :
    hookImmanantPoly k (G.signlessLapMatrix R) =
      hookImmanantPoly k ((G.deleteEdges {s(u, v)}).signlessLapMatrix R) -
      (hookImmanantPoly k
          (principalSubmatrix ((G.deleteEdges {s(u, v)}).signlessLapMatrix R) {v}) +
        hookImmanantPoly (k - 1)
          (principalSubmatrix ((G.deleteEdges {s(u, v)}).signlessLapMatrix R) {v})) -
      (hookImmanantPoly k
          (principalSubmatrix ((G.deleteEdges {s(u, v)}).signlessLapMatrix R) {u}) +
        hookImmanantPoly (k - 1)
          (principalSubmatrix ((G.deleteEdges {s(u, v)}).signlessLapMatrix R) {u})) +
      2 * (hookImmanantPoly (k - 1) (principalSubmatrix (G.signlessLapMatrix R) {u, v}) +
        hookImmanantPoly (k - 2) (principalSubmatrix (G.signlessLapMatrix R) {u, v})) +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
        ((-1 : R[X]) ^ C.length *
            hookImmanantPoly (k - C.length)
              (principalSubmatrix (G.signlessLapMatrix R) (simpleCycleVerts C)) -
          hookImmanantPoly k
            (principalSubmatrix (G.signlessLapMatrix R) (simpleCycleVerts C))) := by
  have h := hookImmanantPoly_linearCombMatrix_deleteEdge G (1 : R) 1 huv k
  rw [linearCombMatrix_one_one G R, linearCombMatrix_one_one (G.deleteEdges {s(u, v)}) R] at h
  have h1 : ((1 : R) ^ 2 - (1 : R) ^ 2 : R) = 0 := by ring
  have h2 : (2 * (1 : R) ^ 2 : R) = 2 := by ring
  have h3 : ((1 : R) ^ 2 + (1 : R) ^ 2 : R) = 2 := by ring
  simp_rw [h1, h2, h3, map_zero, zero_mul, zero_add, map_one, one_mul, map_ofNat, one_pow,
    map_one, one_mul] at h; rw [h]; ring

/-- **Vertex expansion for the signless Laplacian characteristic polynomial**: specializes
`hookImmanantPoly_signlessLapMatrix_expand_vertex` at $k = 1$. -/
theorem charpoly_signlessLapMatrix_expand_vertex (v : V) :
    (G.signlessLapMatrix R).charpoly =
      (Polynomial.X - Polynomial.C (G.degree v : R)) *
        (principalSubmatrix (G.signlessLapMatrix R) {v}).charpoly -
      ∑ u ∈ G.neighborFinset v, (principalSubmatrix (G.signlessLapMatrix R) {u, v}).charpoly -
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        (principalSubmatrix (G.signlessLapMatrix R) (simpleCycleVerts C)).charpoly := by
  have : Nonempty V := ⟨v⟩
  have h := hookImmanantPoly_signlessLapMatrix_expand_vertex G (R := R) v 1
  rw [hookImmanantPoly_one_eq_charpoly, show (1 : ℤ) - 1 = 0 by rfl,
    hookImmanantPoly_zero_add_one_principalSubmatrix_singleton,
    sum_pair_charpoly, sum_cycle_charpoly_signless] at h; rw [h]; ring

/-- **Single-edge-deletion equality for the signless Laplacian characteristic polynomial**:
specializes `hookImmanantPoly_signlessLapMatrix_deleteEdge` at $k = 1$. -/
theorem charpoly_signlessLapMatrix_deleteEdge {u v : V} (huv : G.Adj u v) :
    (G.signlessLapMatrix R).charpoly =
      ((G.deleteEdges {s(u, v)}).signlessLapMatrix R).charpoly -
      (principalSubmatrix ((G.deleteEdges {s(u, v)}).signlessLapMatrix R) {u}).charpoly -
      (principalSubmatrix ((G.deleteEdges {s(u, v)}).signlessLapMatrix R) {v}).charpoly -
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
        (principalSubmatrix (G.signlessLapMatrix R) (simpleCycleVerts C)).charpoly := by
  have : Nonempty V := ⟨u⟩
  have h := hookImmanantPoly_signlessLapMatrix_deleteEdge G (R := R) huv 1
  rw [hookImmanantPoly_one_eq_charpoly, deleteEdge_one_minors_charpoly,
    sum_cycle_charpoly_signless] at h; rw [h]; ring

/-- **Vertex expansion for the signless Laplacian permanental polynomial** $\psi(Q(G), x)$
($k = |V|$). -/
theorem permanentPoly_signlessLapMatrix_expand_vertex (v : V) :
    permanentPoly (G.signlessLapMatrix R) =
      (Polynomial.X - Polynomial.C (G.degree v : R)) *
        permanentPoly (principalSubmatrix (G.signlessLapMatrix R) {v}) +
      ∑ u ∈ G.neighborFinset v,
        permanentPoly (principalSubmatrix (G.signlessLapMatrix R) {u, v}) +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        (-1 : R[X]) ^ C.length *
          permanentPoly (principalSubmatrix (G.signlessLapMatrix R) (simpleCycleVerts C)) := by
  have : Nonempty V := ⟨v⟩
  have h := hookImmanantPoly_signlessLapMatrix_expand_vertex G (R := R) v (Fintype.card V)
  rw [hookImmanantPoly_card_eq_permanentPoly,
    (expand_card_minors_perm G (G.signlessLapMatrix R) v).1,
    (expand_card_minors_perm G (G.signlessLapMatrix R) v).2, sum_cycle_perm_signless] at h; exact h

/-- **Single-edge-deletion equality for the signless Laplacian permanental polynomial**
$\psi(Q(G), x)$ ($k = |V|$). -/
theorem permanentPoly_signlessLapMatrix_deleteEdge {u v : V} (huv : G.Adj u v) :
    permanentPoly (G.signlessLapMatrix R) =
      permanentPoly ((G.deleteEdges {s(u, v)}).signlessLapMatrix R) -
      permanentPoly (principalSubmatrix ((G.deleteEdges {s(u, v)}).signlessLapMatrix R) {v}) -
      permanentPoly (principalSubmatrix ((G.deleteEdges {s(u, v)}).signlessLapMatrix R) {u}) +
      2 * permanentPoly (principalSubmatrix (G.signlessLapMatrix R) {u, v}) +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
        (-1 : R[X]) ^ C.length *
          permanentPoly (principalSubmatrix (G.signlessLapMatrix R) (simpleCycleVerts C)) := by
  have : Nonempty V := ⟨u⟩
  have h := hookImmanantPoly_signlessLapMatrix_deleteEdge G (R := R) huv (Fintype.card V)
  rw [hookImmanantPoly_card_eq_permanentPoly, deleteEdge_card_minors_perm _ _ huv.ne,
    sum_cycle_perm_signless] at h; exact h

end SignlessLaplacianPolynomials

section BipartiteApplications

private theorem coloring_even_length_iff {V : Type*} {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) {a b : V} (p : G.Walk a b) :
    (c b = c a) ↔ Even p.length := by
  have hfin : ∀ x y z : Fin 2, x ≠ y → (z = x ↔ z ≠ y) := by decide
  induction p with
  | nil => simp
  | cons huv p ih =>
    rw [Walk.length_cons, Nat.even_add_one]
    exact (hfin _ _ _ (c.valid huv)).trans ih.not

/-- Every unoriented simple cycle of a bipartite simple graph has even length. -/
theorem even_simpleCycle_length_of_isBipartite
    {V : Type*} {G : SimpleGraph V} (hbip : G.IsBipartite) (C : G.SimpleCycle) :
    Even C.length := by
  obtain ⟨c⟩ := hbip
  obtain ⟨u, w, _, rfl⟩ := C.exists_ofWalk_eq
  rw [SimpleCycle.length_ofWalk]; exact (coloring_even_length_iff c w).mp rfl

private theorem sdiff_card_lt_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {T T' : Finset V} {v : V} (hsub : T ⊆ T') (hv : v ∈ Finset.univ \ T) (hv' : v ∈ T') :
    (Finset.univ \ T').card < (Finset.univ \ T).card :=
  Finset.card_lt_card ⟨fun _ hx ↦ Finset.mem_sdiff.mpr
    ⟨(Finset.mem_sdiff.mp hx).1, fun h ↦ (Finset.mem_sdiff.mp hx).2 (hsub h)⟩,
    fun h ↦ (Finset.mem_sdiff.mp (h hv)).2 hv'⟩

private theorem hookImmanantPoly_principalSubmatrix_lap_eq_signless_card_le_two
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Type*) [CommRing R] {T : Finset V} (hn : (Finset.univ \ T).card ≤ 2) (m : ℤ) :
    hookImmanantPoly m (principalSubmatrix (G.lapMatrix R) T) =
      hookImmanantPoly m (principalSubmatrix (G.signlessLapMatrix R) T) := by
  rcases (by omega : (Finset.univ \ T).card = 0 ∨ (Finset.univ \ T).card = 1 ∨
      (Finset.univ \ T).card = 2) with h0 | h1 | h2
  · have hE : Finset.univ \ T = ∅ := Finset.card_eq_zero.mp h0
    have : IsEmpty {w : V // w ∉ T} := ⟨fun w ↦
      Finset.notMem_empty w.1 (hE ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, w.2⟩)⟩
    rw [hookImmanantPoly_isEmpty, hookImmanantPoly_isEmpty]
  · obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp h1
    have hmat : principalSubmatrix (G.lapMatrix R) T =
        principalSubmatrix (G.signlessLapMatrix R) T := by
      ext i j
      have hi : i.1 = v := Finset.mem_singleton.mp
        (hv_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, i.2⟩)
      have hj : j.1 = v := Finset.mem_singleton.mp
        (hv_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, j.2⟩)
      have hij : i = j := Subtype.ext (hi.trans hj.symm)
      subst hij; simp [principalSubmatrix_apply, lapMatrix_apply_eq]
    rw [hmat]
  · obtain ⟨u, v, huv_ne, huv_eq⟩ := Finset.card_eq_two.mp h2
    let s : {w : V // w ∉ T} → Rˣ := fun w ↦ if w.1 = u then 1 else -1
    have hconj : Matrix.of (fun i j ↦ (s i : R) *
          principalSubmatrix (G.lapMatrix R) T i j * ((s j)⁻¹ : Rˣ)) =
        principalSubmatrix (G.signlessLapMatrix R) T := by
      ext i j; rw [Matrix.of_apply]
      have hmem : ∀ w : {w : V // w ∉ T}, w.1 = u ∨ w.1 = v := fun w ↦ by
        have hw : w.1 ∈ ({u, v} : Finset V) :=
          huv_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ w.1, w.2⟩
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hw
      by_cases hij : i = j
      · subst hij
        simp only [principalSubmatrix_apply, lapMatrix_apply_eq,
          SimpleGraph.signlessLapMatrix_apply_eq]
        by_cases hiu : i.1 = u <;> simp [s, hiu]
      · have hij' : i.1 ≠ j.1 := Subtype.coe_ne_coe.mpr hij
        have hlap : G.lapMatrix R i.1 j.1 = if G.Adj i.1 j.1 then -1 else 0 := by
          rw [← linearCombMatrix_one_neg_one G R, linearCombMatrix_apply_ne G _ _ hij']
        simp only [principalSubmatrix_apply, hlap, SimpleGraph.signlessLapMatrix_apply_ne G R hij']
        rcases hmem i with hi | hi <;> rcases hmem j with hj | hj
        · exact (hij' (hi.trans hj.symm)).elim
        · have hju : j.1 ≠ u := hj.symm ▸ huv_ne.symm
          simp only [s, hi, ↓reduceIte, Units.val_one, one_mul, hju, Units.coe_neg_one, inv_neg,
            inv_one]; split_ifs <;> simp
        · have hiu : i.1 ≠ u := hi.symm ▸ huv_ne.symm
          simp only [s, hiu, ↓reduceIte, Units.coe_neg_one, hj, inv_one, Units.val_one, mul_one]
          split_ifs <;> simp
        · exact (hij' (hi.trans hj.symm)).elim
    rw [← hconj, hookImmanantPoly_diag_conj]

/-- **Inductive equivalence of principal-submatrix hook immanantal polynomials for bipartite
graphs**: proved by strong induction on `(Finset.univ \ S).card` via vertex expansion and
evenness of cycles in bipartite graphs. -/
theorem hookImmanantPoly_principalSubmatrix_lapMatrix_eq_signlessLapMatrix_inductive
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbip : G.IsBipartite) {R : Type*} [CommRing R] (S : Finset V) (k : ℤ) :
    hookImmanantPoly k (principalSubmatrix (G.lapMatrix R) S) =
      hookImmanantPoly k (principalSubmatrix (G.signlessLapMatrix R) S) := by
  have hmain : ∀ n : ℕ, ∀ (T : Finset V) (m : ℤ), (Finset.univ \ T).card = n →
      hookImmanantPoly m (principalSubmatrix (G.lapMatrix R) T) =
        hookImmanantPoly m (principalSubmatrix (G.signlessLapMatrix R) T) := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro T m hn
      by_cases hle : n ≤ 2
      · exact hookImmanantPoly_principalSubmatrix_lap_eq_signless_card_le_two G R (hn ▸ hle) m
      · obtain ⟨v, hv_sdiff⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ T).card)
        have hv : v ∉ T := (Finset.mem_sdiff.mp hv_sdiff).2
        rw [← linearCombMatrix_one_neg_one G R, ← linearCombMatrix_one_one G R,
          hookImmanantPoly_principalSubmatrix_linearCombMatrix_eq G (1 : R) (-1) T hv m,
          hookImmanantPoly_principalSubmatrix_linearCombMatrix_eq G (1 : R) 1 T hv m]
        simp_rw [linearCombMatrix_one_neg_one G R, linearCombMatrix_one_one G R]
        have hlt1 : (Finset.univ \ insert v T).card < n := hn ▸ sdiff_card_lt_of_mem
          (Finset.subset_insert v T) hv_sdiff (Finset.mem_insert_self v T)
        rw [ih _ hlt1 _ (m - 1) rfl, ih _ hlt1 _ m rfl, show (-1 : R) ^ 2 = (1 : R) ^ 2 by ring]
        congr 1
        · congr 2; refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hlt2 : (Finset.univ \ insert u (insert v T)).card < n := hn ▸ sdiff_card_lt_of_mem
            ((Finset.subset_insert v T).trans (Finset.subset_insert u _))
            hv_sdiff (Finset.mem_insert_of_mem (Finset.mem_insert_self v T))
          rw [ih _ hlt2 _ (m - 2) rfl, ih _ hlt2 _ m rfl]
        · congr 1; refine Finset.sum_congr rfl fun C hC ↦ ?_
          have hvC : v ∈ simpleCycleVerts C := (Finset.mem_filter.mp hC).2.1
          have hltC : (Finset.univ \ (T ∪ simpleCycleVerts C)).card < n :=
            hn ▸ sdiff_card_lt_of_mem Finset.subset_union_left hv_sdiff
              (Finset.mem_union_right T hvC)
          rw [(even_simpleCycle_length_of_isBipartite hbip C).neg_one_pow, one_pow,
            ih _ hltC _ (m - C.length) rfl, ih _ hltC _ m rfl]
  exact hmain (Finset.univ \ S).card S k rfl

/-- **Bipartite equivalence of Laplacian and signless Laplacian hook immanantal polynomials**:
for any bipartite graph `G`, `hookImmanantPoly k (G.lapMatrix R)` equals
`hookImmanantPoly k (G.signlessLapMatrix R)`. -/
theorem hookImmanantPoly_lapMatrix_eq_signlessLapMatrix_of_bipartite
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbip : G.IsBipartite) {R : Type*} [CommRing R] (k : ℤ) :
    hookImmanantPoly k (G.lapMatrix R) = hookImmanantPoly k (G.signlessLapMatrix R) := by
  rw [← hookImmanantPoly_principalSubmatrix_empty k (G.lapMatrix R),
    ← hookImmanantPoly_principalSubmatrix_empty k (G.signlessLapMatrix R)]
  exact hookImmanantPoly_principalSubmatrix_lapMatrix_eq_signlessLapMatrix_inductive G hbip ∅ k

/-- **Bipartite equivalence of Laplacian and signless Laplacian permanental polynomials**:
for any bipartite graph `G`, `permanentPoly (G.lapMatrix R) = permanentPoly (G.signlessLapMatrix
R)`. -/
theorem permanentPoly_lapMatrix_eq_signlessLapMatrix_of_bipartite
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbip : G.IsBipartite) {R : Type*} [CommRing R] :
    permanentPoly (G.lapMatrix R) = permanentPoly (G.signlessLapMatrix R) := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp
  · rw [← hookImmanantPoly_card_eq_permanentPoly, ← hookImmanantPoly_card_eq_permanentPoly]
    exact hookImmanantPoly_lapMatrix_eq_signlessLapMatrix_of_bipartite G hbip (Fintype.card V)

/-- Concrete non-vacuity witness on `cycleGraph 4`: connected bipartite graph admitting an
explicit 4-cycle through vertex `0`, whose Laplacian and signless Laplacian hook immanantal and
permanental polynomials agree. -/
theorem cycleGraph_four_bipartite_witness {R : Type*} [CommRing R] (k : ℤ) :
    (cycleGraph 4).Connected ∧ (cycleGraph 4).IsBipartite ∧
      (∃ C : (cycleGraph 4).SimpleCycle,
        C ∈ (cycleGraph 4).allSimpleCycles ∧ (0 : Fin 4) ∈ simpleCycleVerts C ∧
          C.length = 4 ∧ Even C.length) ∧
      hookImmanantPoly k ((cycleGraph 4).lapMatrix R) =
        hookImmanantPoly k ((cycleGraph 4).signlessLapMatrix R) ∧
      permanentPoly ((cycleGraph 4).lapMatrix R) =
        permanentPoly ((cycleGraph 4).signlessLapMatrix R) := by
  have hbip : (cycleGraph 4).IsBipartite := IsBipartite.cycleGraph_of_even (by decide : Even 4)
  let C : (cycleGraph 4).SimpleCycle :=
    SimpleCycle.ofWalk (cycleGraph.cycle 1) cycleGraph.isCycle_cycle
  have h0 : (0 : Fin 4) ∈ simpleCycleVerts C := by
    rw [simpleCycleVerts_ofWalk_eq_toFinset, List.mem_toFinset]; exact Walk.start_mem_support _
  refine ⟨connected_cycleGraph_add_one, hbip,
    ⟨C, mem_allSimpleCycles (cycleGraph 4) C, h0,
      by rw [SimpleCycle.length_ofWalk, cycleGraph.length_cycle],
      even_simpleCycle_length_of_isBipartite hbip C⟩,
    hookImmanantPoly_lapMatrix_eq_signlessLapMatrix_of_bipartite (cycleGraph 4) hbip k,
    permanentPoly_lapMatrix_eq_signlessLapMatrix_of_bipartite (cycleGraph 4) hbip⟩

end BipartiteApplications

end Papers.arxiv_2508_17743
