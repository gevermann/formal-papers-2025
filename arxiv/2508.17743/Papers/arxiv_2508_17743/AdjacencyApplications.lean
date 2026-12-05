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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adjacency, $A_\alpha$, and Boundary-Degree Polynomial Applications

This module formalizes the undirected hook immanantal polynomial applications for the adjacency
matrix $A(G)$ (expressed via induced vertex-deleted subgraphs) and Nikiforov's $A_\alpha(G)$
matrix, together with their $k = 1$ characteristic-polynomial, $k = |V|$ permanental-polynomial,
and $k = 2$ second-immanantal-polynomial specializations for $Q(G)$, $A(G)$, and $A_\alpha(G)$,
and a concrete counterexample over $\mathbb{R}$ refuting a sign typo in the printed
single-edge-deletion coefficient of $A_\alpha(G)$.

## Main declarations

- **Adjacency hook immanantal polynomial recursions**:
  `hookImmanantPoly_adjMatrix_expand_vertex` and `hookImmanantPoly_adjMatrix_deleteEdge`.
- **Adjacency characteristic and permanental polynomial recursions**:
  `charpoly_adjMatrix_expand_vertex`, `charpoly_adjMatrix_deleteEdge`,
  `permanentPoly_adjMatrix_expand_vertex`, and `permanentPoly_adjMatrix_deleteEdge`.
- **$A_\alpha(G)$ hook immanantal polynomial recursions and counterexample**:
  `hookImmanantPoly_aAlphaMatrix_expand_vertex`, `hookImmanantPoly_aAlphaMatrix_deleteEdge`,
  and `not_the4_6_printed_pathGraph_three`.
- **$k = 1$, $k = |V|$, and $k = 2$ polynomial specializations**:
  `charpoly_aAlphaMatrix_expand_vertex`, `charpoly_aAlphaMatrix_deleteEdge`,
  `permanentPoly_aAlphaMatrix_expand_vertex`, `permanentPoly_aAlphaMatrix_deleteEdge`,
  `hookImmanantPoly_two_signlessLapMatrix_expand_vertex`,
  `hookImmanantPoly_two_adjMatrix_expand_vertex`, and
  `hookImmanantPoly_two_aAlphaMatrix_expand_vertex`.

## Source correspondence

Corresponds to the adjacency, $A_\alpha$, and polynomial-table specializations of
`arXiv:2508.17743v1` under standard Lean axioms:
- Section 4.1 (`\label{coro4.7}`, lines 840–882, `\label{equ4.1}`–`\label{equ4.5}`):
  `hookImmanantPoly_adjMatrix_expand_vertex` and `hookImmanantPoly_adjMatrix_deleteEdge`.
- Section 4.1 (Cvetković et al. corollary, lines 884–895):
  `charpoly_adjMatrix_expand_vertex` and `charpoly_adjMatrix_deleteEdge`.
- Section 4.1 (Borowiecki and Jóźwiak corollary, lines 897–908):
  `permanentPoly_adjMatrix_expand_vertex` and `permanentPoly_adjMatrix_deleteEdge`.
- Section 4.1 (`\label{the4.6}`, lines 912–929):
  `hookImmanantPoly_aAlphaMatrix_expand_vertex`, `hookImmanantPoly_aAlphaMatrix_deleteEdge`, and
  `not_the4_6_printed_pathGraph_three`.
- Section 4.1 & `\label{tab1}` (lines 1021–1045, $k \in \{1, 2, n\}$ specializations for
  $Q(G)$, $A(G)$, and $A_\alpha(G)$):
  `charpoly_aAlphaMatrix_expand_vertex`, `charpoly_aAlphaMatrix_deleteEdge`,
  `permanentPoly_aAlphaMatrix_expand_vertex`, `permanentPoly_aAlphaMatrix_deleteEdge`,
  `hookImmanantPoly_two_signlessLapMatrix_expand_vertex`,
  `hookImmanantPoly_two_adjMatrix_expand_vertex`, and
  `hookImmanantPoly_two_aAlphaMatrix_expand_vertex`.

## Formalization Notes

In `arXiv:2508.17743v1` Section 4.1 (`\label{the4.6}`(ii), line 926), the coefficient of
$\Phi_{k-2}((A_\alpha)_{uv}(G))$ in the single-edge-deletion formula is printed as
$2\alpha^2 + 2\alpha + 1$ rather than $\alpha^2 + (1 - \alpha)^2 = 2\alpha^2 - 2\alpha + 1$
(and line 927 writes $H(A_\alpha)_{V(C)}(G)$ for $(A_\alpha)_{V(C)}(G)$). The printed identity
fails over $\mathbb{R}$ on `pathGraph 3` at $k = 3$ and $\alpha = 1 / 2$ under all standing
assumptions (`not_the4_6_printed_pathGraph_three`), while the repaired formula holds universally
(`hookImmanantPoly_aAlphaMatrix_deleteEdge`).
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2508_17743

open SimpleGraph

section PrivateHelpers

private theorem one_le_card_simpleCycleVerts {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (C : G.SimpleCycle) : 1 ≤ (simpleCycleVerts C).card := by
  have h := three_le_card_simpleCycleVerts C
  omega

private theorem charpoly_linearCombMatrix_expand_vertex
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {R : Type*} [CommRing R] (β γ : R) (v : V) :
    (linearCombMatrix G β γ).charpoly =
      (Polynomial.X - Polynomial.C (β * G.degree v)) *
        (principalSubmatrix (linearCombMatrix G β γ) {v}).charpoly -
      Polynomial.C (γ ^ 2) * ∑ u ∈ G.neighborFinset v,
        (principalSubmatrix (linearCombMatrix G β γ) {u, v}).charpoly -
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        Polynomial.C (γ ^ C.length) *
          (principalSubmatrix (linearCombMatrix G β γ) (simpleCycleVerts C)).charpoly := by
  have : Nonempty V := ⟨v⟩
  have h := hookImmanantPoly_linearCombMatrix_expand_vertex G β γ v 1
  rw [hookImmanantPoly_one_eq_charpoly, show (1 : ℤ) - 1 = 0 by rfl,
    hookImmanantPoly_zero_add_one_principalSubmatrix_singleton] at h
  have h2 :
      ∑ u ∈ G.neighborFinset v,
          (hookImmanantPoly (1 - 2) (principalSubmatrix (linearCombMatrix G β γ) {u, v}) -
            hookImmanantPoly 1 (principalSubmatrix (linearCombMatrix G β γ) {u, v})) =
        -∑ u ∈ G.neighborFinset v,
          (principalSubmatrix (linearCombMatrix G β γ) {u, v}).charpoly := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [show (1 : ℤ) - 2 = -1 by rfl,
      hookImmanantPoly_neg_one_sub_one_principalSubmatrix_pair]
  have hcyc :
      ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
          Polynomial.C (γ ^ C.length) *
            ((-1 : R[X]) ^ C.length *
                hookImmanantPoly (1 - C.length)
                  (principalSubmatrix (linearCombMatrix G β γ) (simpleCycleVerts C)) -
              hookImmanantPoly 1
                (principalSubmatrix (linearCombMatrix G β γ) (simpleCycleVerts C))) =
        -∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
          Polynomial.C (γ ^ C.length) *
            (principalSubmatrix (linearCombMatrix G β γ) (simpleCycleVerts C)).charpoly := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [← card_simpleCycleVerts_eq_length C,
      hookImmanantPoly_one_sub_card_cycle_sign _ (one_le_card_simpleCycleVerts C), mul_neg]
  rw [h, h2, hcyc]
  ring

private theorem hookImmanantPoly_two_linearCombMatrix_expand_vertex
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {R : Type*} [CommRing R] (β γ : R) (v : V) :
    hookImmanantPoly 2 (linearCombMatrix G β γ) =
      ∑ w ∈ Finset.univ.erase v,
        (Polynomial.X - Polynomial.C (β * G.degree w)) *
          (principalSubmatrix (linearCombMatrix G β γ) {w}).charpoly +
      Polynomial.C (γ ^ 2) * ∑ u ∈ G.neighborFinset v,
        (principalSubmatrix (linearCombMatrix G β γ) {u, v}).charpoly +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        Polynomial.C (γ ^ C.length) *
          (principalSubmatrix (linearCombMatrix G β γ) (simpleCycleVerts C)).charpoly := by
  have : Nonempty V := ⟨v⟩
  rw [hookImmanantPoly_two_eq_charpoly,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
  have hdiag : ∀ w : V, linearCombMatrix G β γ w w = β * G.degree w := fun w ↦
    linearCombMatrix_apply_eq G β γ w
  simp_rw [hdiag]
  rw [charpoly_linearCombMatrix_expand_vertex G β γ v]
  ring

end PrivateHelpers

section AdjacencyPolynomialApplications

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {R : Type*} [CommRing R]

/-- **Vertex expansion for hook immanantal polynomials of the adjacency matrix**: expresses
`hookImmanantPoly k (G.adjMatrix R)` at vertex `v` in terms of the induced vertex-deleted
subgraphs `G.induce {w : V | w ∉ ...}`, summing over neighbors of `v` and unoriented simple
cycles passing through `v`. -/
theorem hookImmanantPoly_adjMatrix_expand_vertex (v : V) (k : ℤ) :
    hookImmanantPoly k (G.adjMatrix R) =
      Polynomial.X *
        (hookImmanantPoly (k - 1) ((G.induce {w : V | w ∉ ({v} : Finset V)}).adjMatrix R) +
          hookImmanantPoly k ((G.induce {w : V | w ∉ ({v} : Finset V)}).adjMatrix R)) +
      ∑ u ∈ G.neighborFinset v,
        (hookImmanantPoly (k - 2) ((G.induce {w : V | w ∉ ({u, v} : Finset V)}).adjMatrix R) -
          hookImmanantPoly k ((G.induce {w : V | w ∉ ({u, v} : Finset V)}).adjMatrix R)) +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        ((-1 : R[X]) ^ C.length *
            hookImmanantPoly (k - C.length)
              ((G.induce {w : V | w ∉ simpleCycleVerts C}).adjMatrix R) -
          hookImmanantPoly k ((G.induce {w : V | w ∉ simpleCycleVerts C}).adjMatrix R)) := by
  have h := hookImmanantPoly_linearCombMatrix_expand_vertex G (0 : R) 1 v k
  rw [linearCombMatrix_zero_one G R, zero_mul, map_zero, sub_zero, one_pow, map_one, one_mul,
    hookImmanantPoly_principalSubmatrix_adjMatrix,
    hookImmanantPoly_principalSubmatrix_adjMatrix] at h
  rw [h]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hookImmanantPoly_principalSubmatrix_adjMatrix,
      hookImmanantPoly_principalSubmatrix_adjMatrix]
  · congr 1
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [one_pow, map_one, one_mul, hookImmanantPoly_principalSubmatrix_adjMatrix,
      hookImmanantPoly_principalSubmatrix_adjMatrix]

/-- **Single-edge-deletion equality for hook immanantal polynomials of the adjacency matrix**:
relates `hookImmanantPoly k (G.adjMatrix R)` along an edge `huv : G.Adj u v` to the deleted graph
`G.deleteEdges {s(u, v)}`, the vertex-deleted induced subgraph removing `{u, v}`, and simple
cycles of `G` containing `s(u, v)`. -/
theorem hookImmanantPoly_adjMatrix_deleteEdge {u v : V} (huv : G.Adj u v) (k : ℤ) :
    hookImmanantPoly k (G.adjMatrix R) =
      hookImmanantPoly k ((G.deleteEdges {s(u, v)}).adjMatrix R) +
      (hookImmanantPoly (k - 2) ((G.induce {w : V | w ∉ ({u, v} : Finset V)}).adjMatrix R) -
        hookImmanantPoly k ((G.induce {w : V | w ∉ ({u, v} : Finset V)}).adjMatrix R)) +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
        ((-1 : R[X]) ^ C.length *
            hookImmanantPoly (k - C.length)
              ((G.induce {w : V | w ∉ simpleCycleVerts C}).adjMatrix R) -
          hookImmanantPoly k ((G.induce {w : V | w ∉ simpleCycleVerts C}).adjMatrix R)) := by
  have h := hookImmanantPoly_linearCombMatrix_deleteEdge G (0 : R) 1 huv k
  simp only [linearCombMatrix_zero_one, map_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, one_pow, zero_sub, zero_add, mul_zero, map_neg, map_one,
    neg_one_mul, one_mul, hookImmanantPoly_principalSubmatrix_adjMatrix] at h
  rw [h]
  ring

/-- **Cvetković et al. vertex-expansion formula** for the characteristic polynomial
`(G.adjMatrix R).charpoly` ($k = 1$). -/
theorem charpoly_adjMatrix_expand_vertex (v : V) :
    (G.adjMatrix R).charpoly =
      Polynomial.X * ((G.induce {w : V | w ∉ ({v} : Finset V)}).adjMatrix R).charpoly -
      ∑ u ∈ G.neighborFinset v,
        ((G.induce {w : V | w ∉ ({u, v} : Finset V)}).adjMatrix R).charpoly -
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        ((G.induce {w : V | w ∉ simpleCycleVerts C}).adjMatrix R).charpoly := by
  have : Nonempty V := ⟨v⟩
  have h := hookImmanantPoly_adjMatrix_expand_vertex G (R := R) v 1
  rw [hookImmanantPoly_one_eq_charpoly, ← hookImmanantPoly_principalSubmatrix_adjMatrix G R {v},
    ← hookImmanantPoly_principalSubmatrix_adjMatrix G R {v}, show (1 : ℤ) - 1 = 0 by rfl,
    hookImmanantPoly_zero_add_one_principalSubmatrix_singleton,
    charpoly_principalSubmatrix_adjMatrix] at h
  have h2 :
      ∑ u ∈ G.neighborFinset v,
          (hookImmanantPoly (1 - 2) ((G.induce {w : V | w ∉ ({u, v} : Finset V)}).adjMatrix R) -
            hookImmanantPoly 1 ((G.induce {w : V | w ∉ ({u, v} : Finset V)}).adjMatrix R)) =
        -∑ u ∈ G.neighborFinset v,
          ((G.induce {w : V | w ∉ ({u, v} : Finset V)}).adjMatrix R).charpoly := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← hookImmanantPoly_principalSubmatrix_adjMatrix G R {u, v},
      ← hookImmanantPoly_principalSubmatrix_adjMatrix G R {u, v}, show (1 : ℤ) - 2 = -1 by rfl,
      hookImmanantPoly_neg_one_sub_one_principalSubmatrix_pair,
      charpoly_principalSubmatrix_adjMatrix]
  have hcyc :
      ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
          ((-1 : R[X]) ^ C.length *
              hookImmanantPoly (1 - C.length)
                ((G.induce {w : V | w ∉ simpleCycleVerts C}).adjMatrix R) -
            hookImmanantPoly 1 ((G.induce {w : V | w ∉ simpleCycleVerts C}).adjMatrix R)) =
        -∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
          ((G.induce {w : V | w ∉ simpleCycleVerts C}).adjMatrix R).charpoly := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [← hookImmanantPoly_principalSubmatrix_adjMatrix G R (simpleCycleVerts C),
      ← hookImmanantPoly_principalSubmatrix_adjMatrix G R (simpleCycleVerts C),
      ← card_simpleCycleVerts_eq_length C,
      hookImmanantPoly_one_sub_card_cycle_sign _ (one_le_card_simpleCycleVerts C),
      charpoly_principalSubmatrix_adjMatrix]
  rw [h, h2, hcyc]
  ring

/-- **Cvetković et al. single-edge-deletion formula** for the characteristic polynomial
`(G.adjMatrix R).charpoly` ($k = 1$). -/
theorem charpoly_adjMatrix_deleteEdge {u v : V} (huv : G.Adj u v) :
    (G.adjMatrix R).charpoly =
      ((G.deleteEdges {s(u, v)}).adjMatrix R).charpoly -
      ((G.induce {w : V | w ∉ ({u, v} : Finset V)}).adjMatrix R).charpoly -
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
        ((G.induce {w : V | w ∉ simpleCycleVerts C}).adjMatrix R).charpoly := by
  have : Nonempty V := ⟨u⟩
  have h := hookImmanantPoly_adjMatrix_deleteEdge G (R := R) huv 1
  rw [hookImmanantPoly_one_eq_charpoly, hookImmanantPoly_one_eq_charpoly,
    ← hookImmanantPoly_principalSubmatrix_adjMatrix G R {u, v},
    ← hookImmanantPoly_principalSubmatrix_adjMatrix G R {u, v}, show (1 : ℤ) - 2 = -1 by rfl,
    hookImmanantPoly_neg_one_sub_one_principalSubmatrix_pair,
    charpoly_principalSubmatrix_adjMatrix] at h
  have hcyc :
      ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
          ((-1 : R[X]) ^ C.length *
              hookImmanantPoly (1 - C.length)
                ((G.induce {w : V | w ∉ simpleCycleVerts C}).adjMatrix R) -
            hookImmanantPoly 1 ((G.induce {w : V | w ∉ simpleCycleVerts C}).adjMatrix R)) =
        -∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
          ((G.induce {w : V | w ∉ simpleCycleVerts C}).adjMatrix R).charpoly := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [← hookImmanantPoly_principalSubmatrix_adjMatrix G R (simpleCycleVerts C),
      ← hookImmanantPoly_principalSubmatrix_adjMatrix G R (simpleCycleVerts C),
      ← card_simpleCycleVerts_eq_length C,
      hookImmanantPoly_one_sub_card_cycle_sign _ (one_le_card_simpleCycleVerts C),
      charpoly_principalSubmatrix_adjMatrix]
  rw [h, hcyc]
  ring

/-- **Borowiecki and Jóźwiak vertex-expansion formula** for the permanental polynomial
`permanentPoly (G.adjMatrix R)` ($k = |V|$). -/
theorem permanentPoly_adjMatrix_expand_vertex (v : V) :
    permanentPoly (G.adjMatrix R) =
      Polynomial.X *
        permanentPoly ((G.induce {w : V | w ∉ ({v} : Finset V)}).adjMatrix R) +
      ∑ u ∈ G.neighborFinset v,
        permanentPoly ((G.induce {w : V | w ∉ ({u, v} : Finset V)}).adjMatrix R) +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        (-1 : R[X]) ^ C.length *
          permanentPoly ((G.induce {w : V | w ∉ simpleCycleVerts C}).adjMatrix R) := by
  have : Nonempty V := ⟨v⟩
  have h := hookImmanantPoly_adjMatrix_expand_vertex G (R := R) v (Fintype.card V)
  rw [hookImmanantPoly_card_eq_permanentPoly,
    ← hookImmanantPoly_principalSubmatrix_adjMatrix G R {v},
    ← hookImmanantPoly_principalSubmatrix_adjMatrix G R {v},
    hookImmanantPoly_card_sub_one_add_card_principalSubmatrix_singleton,
    permanentPoly_principalSubmatrix_adjMatrix] at h
  rw [h]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have huv : u ≠ v := ((G.mem_neighborFinset v u).mp hu).ne.symm
    rw [← hookImmanantPoly_principalSubmatrix_adjMatrix G R {u, v},
      ← hookImmanantPoly_principalSubmatrix_adjMatrix G R {u, v},
      hookImmanantPoly_card_sub_two_sub_card_principalSubmatrix_pair _ huv,
      permanentPoly_principalSubmatrix_adjMatrix]
  · congr 1
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [← hookImmanantPoly_principalSubmatrix_adjMatrix G R (simpleCycleVerts C),
      ← hookImmanantPoly_principalSubmatrix_adjMatrix G R (simpleCycleVerts C),
      ← card_simpleCycleVerts_eq_length C, hookImmanantPoly_card_sub_principalSubmatrix,
      hookImmanantPoly_card_principalSubmatrix_eq_zero _ (one_le_card_simpleCycleVerts C),
      sub_zero, permanentPoly_principalSubmatrix_adjMatrix]

/-- **Borowiecki and Jóźwiak single-edge-deletion formula** for the permanental polynomial
`permanentPoly (G.adjMatrix R)` ($k = |V|$). -/
theorem permanentPoly_adjMatrix_deleteEdge {u v : V} (huv : G.Adj u v) :
    permanentPoly (G.adjMatrix R) =
      permanentPoly ((G.deleteEdges {s(u, v)}).adjMatrix R) +
      permanentPoly ((G.induce {w : V | w ∉ ({u, v} : Finset V)}).adjMatrix R) +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
        (-1 : R[X]) ^ C.length *
          permanentPoly ((G.induce {w : V | w ∉ simpleCycleVerts C}).adjMatrix R) := by
  have : Nonempty V := ⟨u⟩
  have h := hookImmanantPoly_adjMatrix_deleteEdge G (R := R) huv (Fintype.card V)
  rw [hookImmanantPoly_card_eq_permanentPoly, hookImmanantPoly_card_eq_permanentPoly,
    ← hookImmanantPoly_principalSubmatrix_adjMatrix G R {u, v},
    ← hookImmanantPoly_principalSubmatrix_adjMatrix G R {u, v},
    hookImmanantPoly_card_sub_two_sub_card_principalSubmatrix_pair _ huv.ne,
    permanentPoly_principalSubmatrix_adjMatrix] at h
  rw [h]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [← hookImmanantPoly_principalSubmatrix_adjMatrix G R (simpleCycleVerts C),
    ← hookImmanantPoly_principalSubmatrix_adjMatrix G R (simpleCycleVerts C),
    ← card_simpleCycleVerts_eq_length C, hookImmanantPoly_card_sub_principalSubmatrix,
    hookImmanantPoly_card_principalSubmatrix_eq_zero _ (one_le_card_simpleCycleVerts C),
    sub_zero, permanentPoly_principalSubmatrix_adjMatrix]

end AdjacencyPolynomialApplications

section AAlphaPolynomialApplications

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {R : Type*} [CommRing R]

/-- **Vertex expansion for hook immanantal polynomials of $A_\alpha(G)$**: expands
`hookImmanantPoly k (aAlphaMatrix G α)` at vertex `v` in terms of the vertex-deleted minor `{v}`,
edge-endpoint minors `{u, v}` for `u ∈ G.neighborFinset v`, and simple cycles passing through
`v`. -/
theorem hookImmanantPoly_aAlphaMatrix_expand_vertex (α : R) (v : V) (k : ℤ) :
    hookImmanantPoly k (aAlphaMatrix G α) =
      (Polynomial.X - Polynomial.C (α * G.degree v)) *
        (hookImmanantPoly (k - 1) (principalSubmatrix (aAlphaMatrix G α) {v}) +
          hookImmanantPoly k (principalSubmatrix (aAlphaMatrix G α) {v})) +
      Polynomial.C ((1 - α) ^ 2) * ∑ u ∈ G.neighborFinset v,
        (hookImmanantPoly (k - 2) (principalSubmatrix (aAlphaMatrix G α) {u, v}) -
          hookImmanantPoly k (principalSubmatrix (aAlphaMatrix G α) {u, v})) +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        Polynomial.C ((1 - α) ^ C.length) *
          ((-1 : R[X]) ^ C.length *
              hookImmanantPoly (k - C.length)
                (principalSubmatrix (aAlphaMatrix G α) (simpleCycleVerts C)) -
            hookImmanantPoly k (principalSubmatrix (aAlphaMatrix G α) (simpleCycleVerts C))) := by
  simpa only [aAlphaMatrix_def] using
    hookImmanantPoly_linearCombMatrix_expand_vertex G α (1 - α) v k

/-- **Repaired single-edge-deletion equality for hook immanantal polynomials of $A_\alpha(G)$**:
relates `hookImmanantPoly k (aAlphaMatrix G α)` along an edge `huv : G.Adj u v` to
`G.deleteEdges {s(u, v)}` with `{u, v}` minor coefficients `2 * α - 1`, `2 * α ^ 2`, and
`2 * α ^ 2 - 2 * α + 1`. -/
theorem hookImmanantPoly_aAlphaMatrix_deleteEdge (α : R) {u v : V} (huv : G.Adj u v) (k : ℤ) :
    hookImmanantPoly k (aAlphaMatrix G α) =
      hookImmanantPoly k (aAlphaMatrix (G.deleteEdges {s(u, v)}) α) -
      Polynomial.C α *
        (hookImmanantPoly k (principalSubmatrix (aAlphaMatrix (G.deleteEdges {s(u, v)}) α) {v}) +
          hookImmanantPoly (k - 1)
            (principalSubmatrix (aAlphaMatrix (G.deleteEdges {s(u, v)}) α) {v})) -
      Polynomial.C α *
        (hookImmanantPoly k (principalSubmatrix (aAlphaMatrix (G.deleteEdges {s(u, v)}) α) {u}) +
          hookImmanantPoly (k - 1)
            (principalSubmatrix (aAlphaMatrix (G.deleteEdges {s(u, v)}) α) {u})) +
      (Polynomial.C (2 * α - 1) *
          hookImmanantPoly k (principalSubmatrix (aAlphaMatrix G α) {u, v}) +
        Polynomial.C (2 * α ^ 2) *
          hookImmanantPoly (k - 1) (principalSubmatrix (aAlphaMatrix G α) {u, v}) +
        Polynomial.C (2 * α ^ 2 - 2 * α + 1) *
          hookImmanantPoly (k - 2) (principalSubmatrix (aAlphaMatrix G α) {u, v})) +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
        Polynomial.C ((1 - α) ^ C.length) *
          ((-1 : R[X]) ^ C.length *
              hookImmanantPoly (k - C.length)
                (principalSubmatrix (aAlphaMatrix G α) (simpleCycleVerts C)) -
            hookImmanantPoly k
              (principalSubmatrix (aAlphaMatrix G α) (simpleCycleVerts C))) := by
  have h := hookImmanantPoly_linearCombMatrix_deleteEdge G α (1 - α) huv k
  have h1 : α ^ 2 - (1 - α) ^ 2 = 2 * α - 1 := by ring
  have h2 : α ^ 2 + (1 - α) ^ 2 = 2 * α ^ 2 - 2 * α + 1 := by ring
  simp only [← aAlphaMatrix_def, h1, h2] at h
  exact h

/-- **Counterexample over $\mathbb{R}$ refuting the printed $A_\alpha(G)$ single-edge-deletion
coefficient**: on `pathGraph 3` (`Fin 3`) along the edge `(0, 1)` with $k = 3$ and
$\alpha = 1 / 2$ (satisfying $0 \le \alpha \le 1$, connectedness, and $1 \le k \le |V|$), the
printed coefficient $2 \alpha^2 + 2 \alpha + 1$ on $\Phi_{k-2}((A_\alpha)_{uv}(G))$ produces a
false polynomial equality. -/
theorem not_the4_6_printed_pathGraph_three :
    (pathGraph 3).Connected ∧ (pathGraph 3).Adj 0 1 ∧
      (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
      (1 : ℤ) ≤ 3 ∧ (3 : ℤ) ≤ Fintype.card (Fin 3) ∧
      hookImmanantPoly 3 (aAlphaMatrix (pathGraph 3) (1 / 2 : ℝ)) ≠
        hookImmanantPoly 3
            (aAlphaMatrix ((pathGraph 3).deleteEdges {s((0 : Fin 3), 1)}) (1 / 2 : ℝ)) -
          Polynomial.C (1 / 2 : ℝ) *
            (hookImmanantPoly 3
                (principalSubmatrix
                  (aAlphaMatrix ((pathGraph 3).deleteEdges {s((0 : Fin 3), 1)}) (1 / 2 : ℝ)) {1}) +
              hookImmanantPoly (3 - 1)
                (principalSubmatrix
                  (aAlphaMatrix ((pathGraph 3).deleteEdges {s((0 : Fin 3), 1)}) (1 / 2 : ℝ))
                  {1})) -
          Polynomial.C (1 / 2 : ℝ) *
            (hookImmanantPoly 3
                (principalSubmatrix
                  (aAlphaMatrix ((pathGraph 3).deleteEdges {s((0 : Fin 3), 1)}) (1 / 2 : ℝ)) {0}) +
              hookImmanantPoly (3 - 1)
                (principalSubmatrix
                  (aAlphaMatrix ((pathGraph 3).deleteEdges {s((0 : Fin 3), 1)}) (1 / 2 : ℝ))
                  {0})) +
          (Polynomial.C (2 * (1 / 2 : ℝ) - 1) *
              hookImmanantPoly 3
                (principalSubmatrix (aAlphaMatrix (pathGraph 3) (1 / 2 : ℝ)) {0, 1}) +
            Polynomial.C (2 * (1 / 2 : ℝ) ^ 2) *
              hookImmanantPoly (3 - 1)
                (principalSubmatrix (aAlphaMatrix (pathGraph 3) (1 / 2 : ℝ)) {0, 1}) +
            Polynomial.C (2 * (1 / 2 : ℝ) ^ 2 + 2 * (1 / 2 : ℝ) + 1) *
              hookImmanantPoly (3 - 2)
                (principalSubmatrix (aAlphaMatrix (pathGraph 3) (1 / 2 : ℝ)) {0, 1})) +
          2 * ∑ C ∈ (pathGraph 3).allSimpleCycles.filter (fun C ↦ s((0 : Fin 3), 1) ∈ C.edges),
            Polynomial.C ((1 - (1 / 2 : ℝ)) ^ C.length) *
              ((-1 : ℝ[X]) ^ C.length *
                  hookImmanantPoly (3 - C.length)
                    (principalSubmatrix (aAlphaMatrix (pathGraph 3) (1 / 2 : ℝ))
                      (simpleCycleVerts C)) -
                hookImmanantPoly 3
                  (principalSubmatrix (aAlphaMatrix (pathGraph 3) (1 / 2 : ℝ))
                    (simpleCycleVerts C))) := by
  have hconn : (pathGraph 3).Connected := connected_pathGraph.mpr (by decide)
  have hadj : (pathGraph 3).Adj (0 : Fin 3) 1 := pathGraph_adj.mpr (by decide)
  refine ⟨hconn, hadj, by norm_num, by norm_num, by omega, by decide, fun heq ↦ ?_⟩
  have htrue := hookImmanantPoly_aAlphaMatrix_deleteEdge (pathGraph 3) (1 / 2 : ℝ) hadj 3
  let M : Matrix {w : Fin 3 // w ∉ ({0, 1} : Finset (Fin 3))}
      {w : Fin 3 // w ∉ ({0, 1} : Finset (Fin 3))} ℝ :=
    principalSubmatrix (aAlphaMatrix (pathGraph 3) (1 / 2 : ℝ)) {0, 1}
  have hne : Nonempty {w : Fin 3 // w ∉ ({0, 1} : Finset (Fin 3))} := ⟨⟨2, by decide⟩⟩
  have hsub :
      Polynomial.C (2 : ℝ) * hookImmanantPoly 1 M = 0 := by
    have hcoeff :
        (Polynomial.C (2 * (1 / 2 : ℝ) ^ 2 + 2 * (1 / 2 : ℝ) + 1) : ℝ[X]) -
          Polynomial.C (2 * (1 / 2 : ℝ) ^ 2 - 2 * (1 / 2 : ℝ) + 1) = Polynomial.C (2 : ℝ) := by
      rw [← map_sub]; norm_num
    rw [show (3 : ℤ) - 2 = 1 by rfl] at htrue heq
    have hdiff :
        (Polynomial.C (2 * (1 / 2 : ℝ) ^ 2 + 2 * (1 / 2 : ℝ) + 1) -
            Polynomial.C (2 * (1 / 2 : ℝ) ^ 2 - 2 * (1 / 2 : ℝ) + 1)) *
          hookImmanantPoly 1 M = 0 := by
      dsimp only [M]
      linear_combination heq.symm - htrue.symm
    rwa [hcoeff] at hdiff
  rw [hookImmanantPoly_one_eq_charpoly] at hsub
  rcases mul_eq_zero.mp hsub with hC | hchar
  · simp at hC
  · exact (Matrix.charpoly_monic M).ne_zero hchar

end AAlphaPolynomialApplications

section Table1PolynomialSpecializations

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {R : Type*} [CommRing R]

/-- **Characteristic polynomial vertex expansion for $A_\alpha(G)$** ($k = 1$). -/
theorem charpoly_aAlphaMatrix_expand_vertex (α : R) (v : V) :
    (aAlphaMatrix G α).charpoly =
      (Polynomial.X - Polynomial.C (α * G.degree v)) *
        (principalSubmatrix (aAlphaMatrix G α) {v}).charpoly -
      Polynomial.C ((1 - α) ^ 2) * ∑ u ∈ G.neighborFinset v,
        (principalSubmatrix (aAlphaMatrix G α) {u, v}).charpoly -
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        Polynomial.C ((1 - α) ^ C.length) *
          (principalSubmatrix (aAlphaMatrix G α) (simpleCycleVerts C)).charpoly := by
  simpa only [aAlphaMatrix_def] using charpoly_linearCombMatrix_expand_vertex G α (1 - α) v

/-- **Characteristic polynomial single-edge-deletion equality for $A_\alpha(G)$** ($k = 1$). -/
theorem charpoly_aAlphaMatrix_deleteEdge (α : R) {u v : V} (huv : G.Adj u v) :
    (aAlphaMatrix G α).charpoly =
      (aAlphaMatrix (G.deleteEdges {s(u, v)}) α).charpoly -
      Polynomial.C α *
        (principalSubmatrix (aAlphaMatrix (G.deleteEdges {s(u, v)}) α) {v}).charpoly -
      Polynomial.C α *
        (principalSubmatrix (aAlphaMatrix (G.deleteEdges {s(u, v)}) α) {u}).charpoly +
      Polynomial.C (2 * α - 1) *
        (principalSubmatrix (aAlphaMatrix G α) {u, v}).charpoly -
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
        Polynomial.C ((1 - α) ^ C.length) *
          (principalSubmatrix (aAlphaMatrix G α) (simpleCycleVerts C)).charpoly := by
  have : Nonempty V := ⟨u⟩
  have h := hookImmanantPoly_aAlphaMatrix_deleteEdge G α huv 1
  rw [hookImmanantPoly_one_eq_charpoly, hookImmanantPoly_one_eq_charpoly,
    show (1 : ℤ) - 1 = 0 by rfl, add_comm (hookImmanantPoly 1 _),
    hookImmanantPoly_zero_add_one_principalSubmatrix_singleton,
    add_comm (hookImmanantPoly 1 (principalSubmatrix _ {u})),
    hookImmanantPoly_zero_add_one_principalSubmatrix_singleton] at h
  have huv_eq :
      Polynomial.C (2 * α - 1) * hookImmanantPoly 1 (principalSubmatrix (aAlphaMatrix G α) {u, v}) +
          Polynomial.C (2 * α ^ 2) *
            hookImmanantPoly 0 (principalSubmatrix (aAlphaMatrix G α) {u, v}) +
          Polynomial.C (2 * α ^ 2 - 2 * α + 1) *
            hookImmanantPoly (1 - 2) (principalSubmatrix (aAlphaMatrix G α) {u, v}) =
        Polynomial.C (2 * α - 1) * (principalSubmatrix (aAlphaMatrix G α) {u, v}).charpoly := by
    have ha := hookImmanantPoly_neg_one_sub_one_principalSubmatrix_pair (aAlphaMatrix G α) u v
    have hb := hookImmanantPoly_zero_add_neg_one_principalSubmatrix_pair (aAlphaMatrix G α) u v
    rw [show (1 : ℤ) - 2 = -1 by rfl, show Polynomial.C (2 * α ^ 2 - 2 * α + 1) =
      Polynomial.C (2 * α ^ 2) - Polynomial.C (2 * α - 1) by rw [← map_sub]; congr 1; ring]
    linear_combination -Polynomial.C (2 * α - 1) * ha + Polynomial.C (2 * α ^ 2) * hb
  have hcyc :
      ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
          Polynomial.C ((1 - α) ^ C.length) *
            ((-1 : R[X]) ^ C.length *
                hookImmanantPoly (1 - C.length)
                  (principalSubmatrix (aAlphaMatrix G α) (simpleCycleVerts C)) -
              hookImmanantPoly 1 (principalSubmatrix (aAlphaMatrix G α) (simpleCycleVerts C))) =
        -∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
          Polynomial.C ((1 - α) ^ C.length) *
            (principalSubmatrix (aAlphaMatrix G α) (simpleCycleVerts C)).charpoly := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [← card_simpleCycleVerts_eq_length C,
      hookImmanantPoly_one_sub_card_cycle_sign _ (one_le_card_simpleCycleVerts C), mul_neg]
  rw [h, huv_eq, hcyc]
  ring

/-- **Permanental polynomial vertex expansion for $A_\alpha(G)$** ($k = |V|$). -/
theorem permanentPoly_aAlphaMatrix_expand_vertex (α : R) (v : V) :
    permanentPoly (aAlphaMatrix G α) =
      (Polynomial.X - Polynomial.C (α * G.degree v)) *
        permanentPoly (principalSubmatrix (aAlphaMatrix G α) {v}) +
      Polynomial.C ((1 - α) ^ 2) * ∑ u ∈ G.neighborFinset v,
        permanentPoly (principalSubmatrix (aAlphaMatrix G α) {u, v}) +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        (-1 : R[X]) ^ C.length * Polynomial.C ((1 - α) ^ C.length) *
          permanentPoly (principalSubmatrix (aAlphaMatrix G α) (simpleCycleVerts C)) := by
  have : Nonempty V := ⟨v⟩
  have h := hookImmanantPoly_aAlphaMatrix_expand_vertex G α v (Fintype.card V)
  rw [hookImmanantPoly_card_eq_permanentPoly,
    hookImmanantPoly_card_sub_one_add_card_principalSubmatrix_singleton] at h
  rw [h]
  congr 1
  · congr 1
    congr 1
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    exact hookImmanantPoly_card_sub_two_sub_card_principalSubmatrix_pair _
      ((G.mem_neighborFinset v u).mp hu).ne.symm
  · congr 1
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [← card_simpleCycleVerts_eq_length C, hookImmanantPoly_card_sub_principalSubmatrix,
      hookImmanantPoly_card_principalSubmatrix_eq_zero _ (one_le_card_simpleCycleVerts C),
      sub_zero]
    ring

/-- **Permanental polynomial single-edge-deletion equality for $A_\alpha(G)$** ($k = |V|$). -/
theorem permanentPoly_aAlphaMatrix_deleteEdge (α : R) {u v : V} (huv : G.Adj u v) :
    permanentPoly (aAlphaMatrix G α) =
      permanentPoly (aAlphaMatrix (G.deleteEdges {s(u, v)}) α) -
      Polynomial.C α *
        permanentPoly (principalSubmatrix (aAlphaMatrix (G.deleteEdges {s(u, v)}) α) {v}) -
      Polynomial.C α *
        permanentPoly (principalSubmatrix (aAlphaMatrix (G.deleteEdges {s(u, v)}) α) {u}) +
      Polynomial.C (2 * α ^ 2 - 2 * α + 1) *
        permanentPoly (principalSubmatrix (aAlphaMatrix G α) {u, v}) +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
        (-1 : R[X]) ^ C.length * Polynomial.C ((1 - α) ^ C.length) *
          permanentPoly (principalSubmatrix (aAlphaMatrix G α) (simpleCycleVerts C)) := by
  have : Nonempty V := ⟨u⟩
  have h := hookImmanantPoly_aAlphaMatrix_deleteEdge G α huv (Fintype.card V)
  rw [hookImmanantPoly_card_eq_permanentPoly, hookImmanantPoly_card_eq_permanentPoly,
    add_comm (hookImmanantPoly (Fintype.card V) _),
    hookImmanantPoly_card_sub_one_add_card_principalSubmatrix_singleton,
    add_comm (hookImmanantPoly (Fintype.card V) (principalSubmatrix _ {u})),
    hookImmanantPoly_card_sub_one_add_card_principalSubmatrix_singleton] at h
  have hpair : ({u, v} : Finset V).card = 2 := Finset.card_pair huv.ne
  have h0 : hookImmanantPoly (Fintype.card V) (principalSubmatrix (aAlphaMatrix G α) {u, v}) = 0 :=
    hookImmanantPoly_card_principalSubmatrix_eq_zero _ (by omega)
  have h1 :
      hookImmanantPoly (Fintype.card V - 1) (principalSubmatrix (aAlphaMatrix G α) {u, v}) = 0 := by
    have hsum := hookImmanantPoly_card_sub_one_add_card_sub_two_principalSubmatrix_pair
      (aAlphaMatrix G α) huv.ne
    have h2 := hookImmanantPoly_card_sub_principalSubmatrix (aAlphaMatrix G α) {u, v}
    rw [hpair, show (Fintype.card V : ℤ) - ((2 : ℕ) : ℤ) = Fintype.card V - 2 by rfl] at h2
    linear_combination hsum - h2
  have h2 :
      hookImmanantPoly (Fintype.card V - 2) (principalSubmatrix (aAlphaMatrix G α) {u, v}) =
        permanentPoly (principalSubmatrix (aAlphaMatrix G α) {u, v}) := by
    have hsub := hookImmanantPoly_card_sub_principalSubmatrix (aAlphaMatrix G α) {u, v}
    rwa [hpair, show (Fintype.card V : ℤ) - ((2 : ℕ) : ℤ) = Fintype.card V - 2 by rfl] at hsub
  rw [h, h0, h1, h2, mul_zero, mul_zero, zero_add, zero_add]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [← card_simpleCycleVerts_eq_length C, hookImmanantPoly_card_sub_principalSubmatrix,
    hookImmanantPoly_card_principalSubmatrix_eq_zero _ (one_le_card_simpleCycleVerts C),
    sub_zero]
  ring

/-- **Second immanantal polynomial vertex expansion for the signless Laplacian $Q(G)$**
($k = 2$). -/
theorem hookImmanantPoly_two_signlessLapMatrix_expand_vertex (v : V) :
    hookImmanantPoly 2 (G.signlessLapMatrix R) =
      ∑ w ∈ Finset.univ.erase v,
        (Polynomial.X - Polynomial.C (G.degree w : R)) *
          (principalSubmatrix (G.signlessLapMatrix R) {w}).charpoly +
      ∑ u ∈ G.neighborFinset v,
        (principalSubmatrix (G.signlessLapMatrix R) {u, v}).charpoly +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        (principalSubmatrix (G.signlessLapMatrix R) (simpleCycleVerts C)).charpoly := by
  have h := hookImmanantPoly_two_linearCombMatrix_expand_vertex G (1 : R) 1 v
  rw [linearCombMatrix_one_one G R] at h
  simpa only [one_mul, one_pow, map_one] using h

/-- **Second immanantal polynomial vertex expansion for the adjacency matrix $A(G)$** ($k = 2$),
expressed via characteristic polynomials of induced vertex-deleted subgraphs. -/
theorem hookImmanantPoly_two_adjMatrix_expand_vertex (v : V) :
    hookImmanantPoly 2 (G.adjMatrix R) =
      ∑ w ∈ Finset.univ.erase v,
        Polynomial.X * ((G.induce {x : V | x ∉ ({w} : Finset V)}).adjMatrix R).charpoly +
      ∑ u ∈ G.neighborFinset v,
        ((G.induce {x : V | x ∉ ({u, v} : Finset V)}).adjMatrix R).charpoly +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        ((G.induce {x : V | x ∉ simpleCycleVerts C}).adjMatrix R).charpoly := by
  have h := hookImmanantPoly_two_linearCombMatrix_expand_vertex G (0 : R) 1 v
  rw [linearCombMatrix_zero_one G R] at h
  simp only [zero_mul, map_zero, sub_zero, one_pow, map_one, one_mul,
    charpoly_principalSubmatrix_adjMatrix] at h
  exact h

/-- **Second immanantal polynomial vertex expansion for $A_\alpha(G)$** ($k = 2$). -/
theorem hookImmanantPoly_two_aAlphaMatrix_expand_vertex (α : R) (v : V) :
    hookImmanantPoly 2 (aAlphaMatrix G α) =
      ∑ w ∈ Finset.univ.erase v,
        (Polynomial.X - Polynomial.C (α * G.degree w)) *
          (principalSubmatrix (aAlphaMatrix G α) {w}).charpoly +
      Polynomial.C ((1 - α) ^ 2) * ∑ u ∈ G.neighborFinset v,
        (principalSubmatrix (aAlphaMatrix G α) {u, v}).charpoly +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        Polynomial.C ((1 - α) ^ C.length) *
          (principalSubmatrix (aAlphaMatrix G α) (simpleCycleVerts C)).charpoly := by
  simpa only [aAlphaMatrix_def] using
    hookImmanantPoly_two_linearCombMatrix_expand_vertex G α (1 - α) v

end Table1PolynomialSpecializations

end Papers.arxiv_2508_17743
