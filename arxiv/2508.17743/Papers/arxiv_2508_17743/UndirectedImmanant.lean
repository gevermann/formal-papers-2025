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
public import Papers.arxiv_2508_17743.UndirectedRecursion

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Undirected Graph Hook Immanant Recursions and Boundary Counterexample

This module derives the principal-submatrix vertex expansion, full-graph vertex expansion, and
single-edge-deletion recursive equalities for hook immanants `hookImmanant` of the linear
combination matrix $H(G) = \beta D(G) + \gamma A(G)$ of a finite simple graph $G$ over an
arbitrary commutative ring $R$ by evaluating the polynomial recursions at $x = 0$, together with
their specializations to trees, an intended-domain non-vacuity witness on `cycleGraph 3`, and
compiling counterexamples over $\mathbb{R}$ showing why the $0 \times 0$ Hamiltonian-cycle
principal submatrix requires the Murnaghan–Nakayama empty-matrix convention rather than literal
zero-extension.

## Main declarations

- **Principal-submatrix vertex expansion for `hookImmanant`**:
  `hookImmanant_principalSubmatrix_linearCombMatrix_eq`.
- **Full-graph vertex and single-edge-deletion immanant recursions**:
  `hookImmanant_linearCombMatrix_expand_vertex` and
  `hookImmanant_linearCombMatrix_deleteEdge`.
- **Tree specializations**:
  `hookImmanant_linearCombMatrix_tree_expand_vertex` and
  `hookImmanant_linearCombMatrix_tree_deleteEdge`.
- **Non-vacuity witness**:
  `exists_cycleGraph_three_deleteEdge_nonvacuous`.
- **Literal zero-extension polynomial and $0 \times 0$ Hamiltonian-cycle counterexamples**:
  `hookImmanantPolyLiteral`, `hookImmanantPolyLiteral_def`,
  `hookImmanantPolyLiteral_eq_hookImmanantPoly`, `hookImmanantPolyLiteral_isEmpty`,
  `not_thm1_1_literal_empty_cycleGraph_three`, and `not_thm1_2_literal_empty_cycleGraph_three`.

## Source correspondence

Corresponds to the undirected hook-immanant recursions of `arXiv:2508.17743v1` under standard
Lean axioms:
- Section 1 (`\label{thm1.2}`, lines 318–336):
  `hookImmanant_principalSubmatrix_linearCombMatrix_eq`,
  `hookImmanant_linearCombMatrix_expand_vertex`, and
  `hookImmanant_linearCombMatrix_deleteEdge`.
- Section 1 (`\label{cor1.1}`, lines 338–353):
  `hookImmanant_linearCombMatrix_tree_expand_vertex` and
  `hookImmanant_linearCombMatrix_tree_deleteEdge`.
- Section 1 (line 233 boundary stipulation vs. Hamiltonian-cycle minors):
  `hookImmanantPolyLiteral`, `not_thm1_1_literal_empty_cycleGraph_three`, and
  `not_thm1_2_literal_empty_cycleGraph_three`.

## Formalization Notes

In `arXiv:2508.17743v1` Section 1 (line 233), the authors stipulate that $d_k(M) = 0$ whenever
$k < 1$ or $k > n$. On every nonempty matrix ($n \ge 1$) this agrees identically with
`hookImmanant` (`hookImmanantLiteral_eq_hookImmanant` and
`hookImmanantPolyLiteral_eq_hookImmanantPoly`). However, when $G$ contains a Hamiltonian cycle
$C$ ($V(C) = V(G)$), the cycle-deleted principal submatrix $H_{V(C)}(G)$ has size $0 \times 0$
($n = 0$); enforcing $k < 1$ or $k > 0 \implies d_k = 0$ forces $\Phi_0(H_{V(C)}(G), x) = 0$ and
$d_0(H_{V(C)}(G)) = 0$ instead of $1$, which falsifies `\label{thm1.1}`(i) and `\label{thm1.2}`(i)
on `cycleGraph 3` over $\mathbb{R}$ at $k = 1$, $\beta = 0$, $\gamma = 1$
(`not_thm1_1_literal_empty_cycleGraph_three` and `not_thm1_2_literal_empty_cycleGraph_three`).
With the standard empty-product Murnaghan–Nakayama boundary convention (`hookImmanant_isEmpty` /
`hookImmanantPoly_isEmpty`), and `\label{thm1.2}` hold
unconditionally for all graphs, including Hamiltonian cycles.
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2508_17743

open SimpleGraph

section EvalZeroHelpers

private theorem neg_one_pow_add_sub {R : Type*} [CommRing R] {a b : ℕ} (h : a ≤ b) :
    (-1 : R) ^ b * (-1 : R) ^ (b - a) = (-1 : R) ^ a := by
  have h1 : (-1 : R) ^ b = (-1 : R) ^ (b - a) * (-1 : R) ^ a := by
    rw [← pow_add, Nat.sub_add_cancel h]
  have hsq : (-1 : R) ^ (b - a) * (-1 : R) ^ (b - a) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (-1 : R) ^ b * (-1 : R) ^ (b - a)
      = (-1 : R) ^ a * ((-1 : R) ^ (b - a) * (-1 : R) ^ (b - a)) := by rw [h1]; ring
    _ = (-1 : R) ^ a := by rw [hsq, mul_one]

private theorem neg_one_pow_mul_self {R : Type*} [CommRing R] (n : ℕ) :
    (-1 : R) ^ n * (-1 : R) ^ n = 1 := by
  simpa using neg_one_pow_add_sub (R := R) (a := 0) (b := n) (Nat.zero_le n)

private theorem card_subtype_notMem {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Fintype.card {w : V // w ∉ S} = Fintype.card V - S.card := by
  have h := Fintype.card_subtype_compl (fun w : V ↦ w ∈ S)
  rw [Fintype.card_coe] at h
  exact h

private theorem neg_one_pow_card_mul_eval_zero_principalSubmatrix
    {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) (S : Finset V) (m : ℤ) :
    (-1 : R) ^ Fintype.card V * (hookImmanantPoly m (principalSubmatrix M S)).eval 0 =
      (-1 : R) ^ S.card * hookImmanant m (principalSubmatrix M S) := by
  rw [eval_zero_hookImmanantPoly, card_subtype_notMem S, ← mul_assoc,
    neg_one_pow_add_sub (Finset.card_le_univ S)]

private theorem neg_one_pow_card_mul_eval_zero
    {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R] (M : Matrix V V R) (m : ℤ) :
    (-1 : R) ^ Fintype.card V * (hookImmanantPoly m M).eval 0 = hookImmanant m M := by
  rw [eval_zero_hookImmanantPoly, ← mul_assoc, neg_one_pow_mul_self, one_mul]

private theorem neg_one_pow_mul_pow_add {R : Type*} [CommRing R] (a b : ℕ) :
    (-1 : R) ^ a * (-1 : R) ^ (a + b) = (-1 : R) ^ b := by
  rw [pow_add, ← mul_assoc, neg_one_pow_mul_self, one_mul]

end EvalZeroHelpers

section ImmanantRecursions

/-- **Principal-submatrix vertex expansion for hook immanants** of `linearCombMatrix G β γ`:
derived from `hookImmanantPoly_principalSubmatrix_linearCombMatrix_eq` by evaluating at `0` and
normalizing by the deleted-set parity `(-1 : R) ^ S.card * (-1 : R) ^ Fintype.card V`. -/
theorem hookImmanant_principalSubmatrix_linearCombMatrix_eq
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {R : Type*} [CommRing R] (β γ : R) (S : Finset V) {v : V} (hv : v ∉ S) (k : ℤ) :
    hookImmanant k (principalSubmatrix (linearCombMatrix G β γ) S) =
      (β * G.degree v) *
        (hookImmanant (k - 1)
            (principalSubmatrix (linearCombMatrix G β γ) (insert v S)) +
          hookImmanant k
            (principalSubmatrix (linearCombMatrix G β γ) (insert v S))) +
      γ ^ 2 * ∑ u ∈ (G.neighborFinset v).filter (fun u ↦ u ∉ S),
        (hookImmanant (k - 2)
            (principalSubmatrix (linearCombMatrix G β γ) (insert u (insert v S))) -
          hookImmanant k
            (principalSubmatrix (linearCombMatrix G β γ) (insert u (insert v S)))) +
      2 * ∑ C ∈ G.allSimpleCycles.filter
          (fun C ↦ v ∈ simpleCycleVerts C ∧ Disjoint (simpleCycleVerts C) S),
        γ ^ C.length *
          (hookImmanant (k - C.length)
              (principalSubmatrix (linearCombMatrix G β γ) (S ∪ simpleCycleVerts C)) -
            (-1 : R) ^ C.length *
              hookImmanant k
                (principalSubmatrix (linearCombMatrix G β γ) (S ∪ simpleCycleVerts C))) := by
  let H := linearCombMatrix G β γ
  have hev := congrArg
    (fun p : R[X] ↦ (-1 : R) ^ S.card * ((-1 : R) ^ Fintype.card V * (Polynomial.evalRingHom 0) p))
    (hookImmanantPoly_principalSubmatrix_linearCombMatrix_eq G β γ S hv k)
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, map_sum,
    Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C, zero_sub] at hev
  rw [neg_one_pow_card_mul_eval_zero_principalSubmatrix H S k, ← mul_assoc,
    neg_one_pow_mul_self, one_mul] at hev
  rw [hev]
  rw [mul_add, mul_add, mul_add, mul_add]
  congr 1
  · congr 1
    · have hsign1 : (-1 : R) ^ S.card * (-1 : R) ^ (insert v S).card = -1 := by
        rw [Finset.card_insert_of_notMem hv, neg_one_pow_mul_pow_add, pow_one]
      calc (-1 : R) ^ S.card * ((-1 : R) ^ Fintype.card V *
              (-(β * G.degree v) *
                ((hookImmanantPoly (k - 1) (principalSubmatrix H (insert v S))).eval 0 +
                  (hookImmanantPoly k (principalSubmatrix H (insert v S))).eval 0)))
          = -(β * G.degree v) *
              (((-1 : R) ^ S.card * ((-1 : R) ^ Fintype.card V *
                  (hookImmanantPoly (k - 1) (principalSubmatrix H (insert v S))).eval 0)) +
                ((-1 : R) ^ S.card * ((-1 : R) ^ Fintype.card V *
                  (hookImmanantPoly k (principalSubmatrix H (insert v S))).eval 0))) := by ring
        _ = _ := by
            rw [neg_one_pow_card_mul_eval_zero_principalSubmatrix,
              neg_one_pow_card_mul_eval_zero_principalSubmatrix, ← mul_assoc, ← mul_assoc, hsign1]
            dsimp only [H]; ring
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rcases Finset.mem_filter.mp hu with ⟨hu_nb, huS⟩
      have huv : u ≠ v := ((G.mem_neighborFinset v u).mp hu_nb).ne.symm
      have hu_not_ins : u ∉ insert v S := by simp [huv, huS]
      have hsign2 : (-1 : R) ^ S.card * (-1 : R) ^ (insert u (insert v S)).card = 1 := by
        rw [Finset.card_insert_of_notMem hu_not_ins, Finset.card_insert_of_notMem hv,
          add_assoc, neg_one_pow_mul_pow_add, neg_one_sq]
      calc (-1 : R) ^ S.card * ((-1 : R) ^ Fintype.card V * (γ ^ 2 *
              ((hookImmanantPoly (k - 2) (principalSubmatrix H (insert u (insert v S)))).eval 0 -
                (hookImmanantPoly k (principalSubmatrix H (insert u (insert v S)))).eval 0)))
          = γ ^ 2 * (((-1 : R) ^ S.card * ((-1 : R) ^ Fintype.card V *
                (hookImmanantPoly (k - 2) (principalSubmatrix H (insert u (insert v S)))).eval 0)) -
              ((-1 : R) ^ S.card * ((-1 : R) ^ Fintype.card V *
                (hookImmanantPoly k (principalSubmatrix H (insert u (insert v S)))).eval 0))) := by
            ring
        _ = _ := by
            rw [neg_one_pow_card_mul_eval_zero_principalSubmatrix,
              neg_one_pow_card_mul_eval_zero_principalSubmatrix, ← mul_assoc, ← mul_assoc, hsign2,
              one_mul, one_mul]
  · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun C hC ↦ ?_
    have hdisj : Disjoint S (simpleCycleVerts C) := (Finset.mem_filter.mp hC).2.2.symm
    have hsignC :
        (-1 : R) ^ S.card * (-1 : R) ^ (S ∪ simpleCycleVerts C).card = (-1 : R) ^ C.length := by
      rw [Finset.card_union_of_disjoint hdisj, card_simpleCycleVerts_eq_length,
        neg_one_pow_mul_pow_add]
    calc (-1 : R) ^ S.card * ((-1 : R) ^ Fintype.card V * (2 * (γ ^ C.length *
            ((-1 : R) ^ C.length *
                (hookImmanantPoly (k - C.length)
                  (principalSubmatrix H (S ∪ simpleCycleVerts C))).eval 0 -
              (hookImmanantPoly k (principalSubmatrix H (S ∪ simpleCycleVerts C))).eval 0))))
        = 2 * (γ ^ C.length * ((-1 : R) ^ C.length *
              ((-1 : R) ^ S.card * ((-1 : R) ^ Fintype.card V *
                (hookImmanantPoly (k - C.length)
                  (principalSubmatrix H (S ∪ simpleCycleVerts C))).eval 0)) -
            ((-1 : R) ^ S.card * ((-1 : R) ^ Fintype.card V *
              (hookImmanantPoly k
                (principalSubmatrix H (S ∪ simpleCycleVerts C))).eval 0)))) := by ring
      _ = _ := by
          rw [neg_one_pow_card_mul_eval_zero_principalSubmatrix,
            neg_one_pow_card_mul_eval_zero_principalSubmatrix, ← mul_assoc ((-1 : R) ^ S.card),
            ← mul_assoc ((-1 : R) ^ S.card), hsignC, ← mul_assoc ((-1 : R) ^ C.length),
            neg_one_pow_mul_self, one_mul]

/-- **Vertex expansion for hook immanants** of `linearCombMatrix G β γ`: expresses
`hookImmanant k (linearCombMatrix G β γ)` in terms of the vertex-deleted minors at `v`, the
edge-endpoint minors `{u, v}` for `u ∈ G.neighborFinset v`, and unoriented simple cycles passing
through `v`. -/
theorem hookImmanant_linearCombMatrix_expand_vertex
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {R : Type*} [CommRing R] (β γ : R) (v : V) (k : ℤ) :
    hookImmanant k (linearCombMatrix G β γ) =
      (β * G.degree v) *
        (hookImmanant (k - 1) (principalSubmatrix (linearCombMatrix G β γ) {v}) +
          hookImmanant k (principalSubmatrix (linearCombMatrix G β γ) {v})) +
      γ ^ 2 * ∑ u ∈ G.neighborFinset v,
        (hookImmanant (k - 2) (principalSubmatrix (linearCombMatrix G β γ) {u, v}) -
          hookImmanant k (principalSubmatrix (linearCombMatrix G β γ) {u, v})) +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        γ ^ C.length *
          (hookImmanant (k - C.length)
              (principalSubmatrix (linearCombMatrix G β γ) (simpleCycleVerts C)) -
            (-1 : R) ^ C.length *
              hookImmanant k
                (principalSubmatrix (linearCombMatrix G β γ) (simpleCycleVerts C))) := by
  have h := hookImmanant_principalSubmatrix_linearCombMatrix_eq G β γ ∅
    (Finset.notMem_empty v) k
  rw [hookImmanant_principalSubmatrix_empty,
    show insert v (∅ : Finset V) = {v} from rfl] at h
  rw [h]
  have hnb : (G.neighborFinset v).filter (fun u ↦ u ∉ (∅ : Finset V)) = G.neighborFinset v := by
    ext u; simp
  have hcyc :
      G.allSimpleCycles.filter
          (fun C ↦ v ∈ simpleCycleVerts C ∧ Disjoint (simpleCycleVerts C) ∅) =
        G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C) := by
    ext C; simp
  rw [hnb, hcyc]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [Finset.empty_union]

/-- **Single-edge-deletion equality for hook immanants** of `linearCombMatrix G β γ`: obtained
from `hookImmanantPoly_linearCombMatrix_deleteEdge` by evaluating at `0` and scaling by
`(-1 : R) ^ Fintype.card V`. -/
theorem hookImmanant_linearCombMatrix_deleteEdge
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {R : Type*} [CommRing R] (β γ : R) {u v : V} (huv : G.Adj u v) (k : ℤ) :
    hookImmanant k (linearCombMatrix G β γ) =
      hookImmanant k (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ) +
      β *
        (hookImmanant k
            (principalSubmatrix (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ) {v}) +
          hookImmanant (k - 1)
            (principalSubmatrix (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ) {v})) +
      β *
        (hookImmanant k
            (principalSubmatrix (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ) {u}) +
          hookImmanant (k - 1)
            (principalSubmatrix (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ) {u})) +
      ((β ^ 2 - γ ^ 2) *
          hookImmanant k (principalSubmatrix (linearCombMatrix G β γ) {u, v}) +
        (2 * β ^ 2) *
          hookImmanant (k - 1) (principalSubmatrix (linearCombMatrix G β γ) {u, v}) +
        (β ^ 2 + γ ^ 2) *
          hookImmanant (k - 2) (principalSubmatrix (linearCombMatrix G β γ) {u, v})) +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
        γ ^ C.length *
          (hookImmanant (k - C.length)
              (principalSubmatrix (linearCombMatrix G β γ) (simpleCycleVerts C)) -
            (-1 : R) ^ C.length *
              hookImmanant k
                (principalSubmatrix (linearCombMatrix G β γ) (simpleCycleVerts C))) := by
  let H := linearCombMatrix G β γ
  let H' := linearCombMatrix (G.deleteEdges {s(u, v)}) β γ
  have hev := congrArg (fun p : R[X] ↦ (-1 : R) ^ Fintype.card V * (Polynomial.evalRingHom 0) p)
    (hookImmanantPoly_linearCombMatrix_deleteEdge G β γ huv k)
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, map_sum,
    Polynomial.coe_evalRingHom, Polynomial.eval_C] at hev
  rw [neg_one_pow_card_mul_eval_zero H k] at hev
  rw [hev]
  have h1 : (-1 : R) ^ Fintype.card V * (hookImmanantPoly k H').eval 0 = hookImmanant k H' :=
    neg_one_pow_card_mul_eval_zero H' k
  have hsing : ∀ w : V,
      (-1 : R) ^ Fintype.card V * (β *
          ((hookImmanantPoly k (principalSubmatrix H' {w})).eval 0 +
            (hookImmanantPoly (k - 1) (principalSubmatrix H' {w})).eval 0)) =
        -(β * (hookImmanant k (principalSubmatrix H' {w}) +
          hookImmanant (k - 1) (principalSubmatrix H' {w}))) := fun w ↦ by
    calc (-1 : R) ^ Fintype.card V * (β *
            ((hookImmanantPoly k (principalSubmatrix H' {w})).eval 0 +
              (hookImmanantPoly (k - 1) (principalSubmatrix H' {w})).eval 0))
        = β * ((-1 : R) ^ Fintype.card V *
              (hookImmanantPoly k (principalSubmatrix H' {w})).eval 0 +
            (-1 : R) ^ Fintype.card V *
              (hookImmanantPoly (k - 1) (principalSubmatrix H' {w})).eval 0) := by ring
      _ = β * ((-1 : R) ^ ({w} : Finset V).card *
              hookImmanant k (principalSubmatrix H' {w}) +
            (-1 : R) ^ ({w} : Finset V).card *
              hookImmanant (k - 1) (principalSubmatrix H' {w})) := by
          rw [neg_one_pow_card_mul_eval_zero_principalSubmatrix,
            neg_one_pow_card_mul_eval_zero_principalSubmatrix]
      _ = _ := by rw [Finset.card_singleton]; ring
  have huv_term :
      (-1 : R) ^ Fintype.card V *
          ((β ^ 2 - γ ^ 2) * (hookImmanantPoly k (principalSubmatrix H {u, v})).eval 0 +
            (2 * β ^ 2) * (hookImmanantPoly (k - 1) (principalSubmatrix H {u, v})).eval 0 +
            (β ^ 2 + γ ^ 2) *
              (hookImmanantPoly (k - 2) (principalSubmatrix H {u, v})).eval 0) =
        (β ^ 2 - γ ^ 2) * hookImmanant k (principalSubmatrix H {u, v}) +
          (2 * β ^ 2) * hookImmanant (k - 1) (principalSubmatrix H {u, v}) +
          (β ^ 2 + γ ^ 2) * hookImmanant (k - 2) (principalSubmatrix H {u, v}) := by
    calc (-1 : R) ^ Fintype.card V *
            ((β ^ 2 - γ ^ 2) * (hookImmanantPoly k (principalSubmatrix H {u, v})).eval 0 +
              (2 * β ^ 2) * (hookImmanantPoly (k - 1) (principalSubmatrix H {u, v})).eval 0 +
              (β ^ 2 + γ ^ 2) *
                (hookImmanantPoly (k - 2) (principalSubmatrix H {u, v})).eval 0)
        = (β ^ 2 - γ ^ 2) * ((-1 : R) ^ Fintype.card V *
              (hookImmanantPoly k (principalSubmatrix H {u, v})).eval 0) +
            (2 * β ^ 2) * ((-1 : R) ^ Fintype.card V *
              (hookImmanantPoly (k - 1) (principalSubmatrix H {u, v})).eval 0) +
            (β ^ 2 + γ ^ 2) * ((-1 : R) ^ Fintype.card V *
              (hookImmanantPoly (k - 2) (principalSubmatrix H {u, v})).eval 0) := by ring
      _ = _ := by
          rw [neg_one_pow_card_mul_eval_zero_principalSubmatrix,
            neg_one_pow_card_mul_eval_zero_principalSubmatrix,
            neg_one_pow_card_mul_eval_zero_principalSubmatrix, Finset.card_pair huv.ne]
          ring
  have hcyc_term :
      (-1 : R) ^ Fintype.card V *
          (2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
            γ ^ C.length *
              ((-1 : R) ^ C.length *
                  (hookImmanantPoly (k - C.length)
                    (principalSubmatrix H (simpleCycleVerts C))).eval 0 -
                (hookImmanantPoly k
                  (principalSubmatrix H (simpleCycleVerts C))).eval 0)) =
        2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
          γ ^ C.length *
            (hookImmanant (k - C.length) (principalSubmatrix H (simpleCycleVerts C)) -
              (-1 : R) ^ C.length *
                hookImmanant k (principalSubmatrix H (simpleCycleVerts C))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    calc (-1 : R) ^ Fintype.card V *
            (2 * (γ ^ C.length *
              ((-1 : R) ^ C.length *
                  (hookImmanantPoly (k - C.length)
                    (principalSubmatrix H (simpleCycleVerts C))).eval 0 -
                (hookImmanantPoly k
                  (principalSubmatrix H (simpleCycleVerts C))).eval 0)))
        = 2 * (γ ^ C.length *
            ((-1 : R) ^ C.length * ((-1 : R) ^ Fintype.card V *
                (hookImmanantPoly (k - C.length)
                  (principalSubmatrix H (simpleCycleVerts C))).eval 0) -
              (-1 : R) ^ Fintype.card V *
                (hookImmanantPoly k
                  (principalSubmatrix H (simpleCycleVerts C))).eval 0)) := by ring
      _ = _ := by
          rw [neg_one_pow_card_mul_eval_zero_principalSubmatrix,
            neg_one_pow_card_mul_eval_zero_principalSubmatrix, card_simpleCycleVerts_eq_length,
            ← mul_assoc ((-1 : R) ^ C.length), neg_one_pow_mul_self, one_mul]
  dsimp only [H, H'] at h1 hsing huv_term hcyc_term ⊢
  rw [mul_add, mul_add, mul_sub, mul_sub, h1, hsing v, hsing u, huv_term, hcyc_term]
  ring

/-- **Tree vertex expansion for hook immanants**: specialization of
`hookImmanant_linearCombMatrix_expand_vertex` to an arbitrary tree `G`. -/
theorem hookImmanant_linearCombMatrix_tree_expand_vertex
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) {R : Type*} [CommRing R] (β γ : R) (v : V) (k : ℤ) :
    hookImmanant k (linearCombMatrix G β γ) =
      (β * G.degree v) *
        (hookImmanant (k - 1) (principalSubmatrix (linearCombMatrix G β γ) {v}) +
          hookImmanant k (principalSubmatrix (linearCombMatrix G β γ) {v})) +
      γ ^ 2 * ∑ u ∈ G.neighborFinset v,
        (hookImmanant (k - 2) (principalSubmatrix (linearCombMatrix G β γ) {u, v}) -
          hookImmanant k (principalSubmatrix (linearCombMatrix G β γ) {u, v})) := by
  rw [hookImmanant_linearCombMatrix_expand_vertex G β γ v k,
    hT.isAcyclic.allSimpleCycles_eq_empty]
  simp

/-- **Tree single-edge-deletion equality for hook immanants**: specialization of
`hookImmanant_linearCombMatrix_deleteEdge` to an arbitrary tree `G`. -/
theorem hookImmanant_linearCombMatrix_tree_deleteEdge
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) {R : Type*} [CommRing R] (β γ : R) {u v : V} (huv : G.Adj u v) (k : ℤ) :
    hookImmanant k (linearCombMatrix G β γ) =
      hookImmanant k (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ) +
      β *
        (hookImmanant k
            (principalSubmatrix (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ) {v}) +
          hookImmanant (k - 1)
            (principalSubmatrix (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ) {v})) +
      β *
        (hookImmanant k
            (principalSubmatrix (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ) {u}) +
          hookImmanant (k - 1)
            (principalSubmatrix (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ) {u})) +
      ((β ^ 2 - γ ^ 2) *
          hookImmanant k (principalSubmatrix (linearCombMatrix G β γ) {u, v}) +
        (2 * β ^ 2) *
          hookImmanant (k - 1) (principalSubmatrix (linearCombMatrix G β γ) {u, v}) +
        (β ^ 2 + γ ^ 2) *
          hookImmanant (k - 2) (principalSubmatrix (linearCombMatrix G β γ) {u, v})) := by
  rw [hookImmanant_linearCombMatrix_deleteEdge G β γ huv k,
    hT.isAcyclic.allSimpleCycles_eq_empty]
  simp

end ImmanantRecursions

section WitnessesAndErrata

private theorem exists_simpleCycle_cycleGraph_three_mem_edge :
    ∃ C ∈ (cycleGraph 3).allSimpleCycles, s((0 : Fin 3), 1) ∈ C.edges := by
  let c : Equiv.Perm (Fin 3) := ([0, 1, 2] : List (Fin 3)).formPerm
  have hnodup : ([0, 1, 2] : List (Fin 3)).Nodup := by decide
  have hcyc : c.IsCycle := List.isCycle_formPerm hnodup (by decide)
  have hsupp : c.support = Finset.univ := by decide
  have hcard : 3 ≤ c.support.card := by rw [hsupp]; decide
  have hadj : ∀ x ∈ c.support, (cycleGraph 3).Adj x (c x) := by decide
  let C : (cycleGraph 3).SimpleCycle := simpleCycleOfPerm hcyc hcard hadj
  refine ⟨C, mem_allSimpleCycles (cycleGraph 3) C, ?_⟩
  rw [edges_simpleCycleOfPerm]
  have h0 : (0 : Fin 3) ∈ c.support := by rw [hsupp]; exact Finset.mem_univ 0
  have hc0 : c 0 = 1 := by decide
  simpa only [hc0] using Finset.mem_image_of_mem (fun x ↦ s(x, c x)) h0

/-- Intended-domain non-vacuity witness on `cycleGraph 3`: the connectedness, edge-adjacency,
positive-degree, and nonempty cycle-filter hypotheses hold simultaneously alongside both the
polynomial and immanant single-edge-deletion recursions. -/
theorem exists_cycleGraph_three_deleteEdge_nonvacuous :
    ∃ u v : Fin 3,
      (cycleGraph 3).Connected ∧ (cycleGraph 3).Adj u v ∧ 0 < (cycleGraph 3).degree v ∧
        ((cycleGraph 3).allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges)).Nonempty ∧
        (∀ {R : Type*} [CommRing R] (β γ : R) (k : ℤ),
          hookImmanantPoly k (linearCombMatrix (cycleGraph 3) β γ) =
            hookImmanantPoly k
                (linearCombMatrix ((cycleGraph 3).deleteEdges {s(u, v)}) β γ) -
              Polynomial.C β *
                (hookImmanantPoly k
                    (principalSubmatrix
                      (linearCombMatrix ((cycleGraph 3).deleteEdges {s(u, v)}) β γ) {v}) +
                  hookImmanantPoly (k - 1)
                    (principalSubmatrix
                      (linearCombMatrix ((cycleGraph 3).deleteEdges {s(u, v)}) β γ) {v})) -
              Polynomial.C β *
                (hookImmanantPoly k
                    (principalSubmatrix
                      (linearCombMatrix ((cycleGraph 3).deleteEdges {s(u, v)}) β γ) {u}) +
                  hookImmanantPoly (k - 1)
                    (principalSubmatrix
                      (linearCombMatrix ((cycleGraph 3).deleteEdges {s(u, v)}) β γ) {u})) +
              (Polynomial.C (β ^ 2 - γ ^ 2) *
                  hookImmanantPoly k
                    (principalSubmatrix (linearCombMatrix (cycleGraph 3) β γ) {u, v}) +
                Polynomial.C (2 * β ^ 2) *
                  hookImmanantPoly (k - 1)
                    (principalSubmatrix (linearCombMatrix (cycleGraph 3) β γ) {u, v}) +
                Polynomial.C (β ^ 2 + γ ^ 2) *
                  hookImmanantPoly (k - 2)
                    (principalSubmatrix (linearCombMatrix (cycleGraph 3) β γ) {u, v})) +
              2 * ∑ C ∈ (cycleGraph 3).allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
                Polynomial.C (γ ^ C.length) *
                  ((-1 : R[X]) ^ C.length *
                      hookImmanantPoly (k - C.length)
                        (principalSubmatrix (linearCombMatrix (cycleGraph 3) β γ)
                          (simpleCycleVerts C)) -
                    hookImmanantPoly k
                      (principalSubmatrix (linearCombMatrix (cycleGraph 3) β γ)
                        (simpleCycleVerts C)))) ∧
        (∀ {R : Type*} [CommRing R] (β γ : R) (k : ℤ),
          hookImmanant k (linearCombMatrix (cycleGraph 3) β γ) =
            hookImmanant k
                (linearCombMatrix ((cycleGraph 3).deleteEdges {s(u, v)}) β γ) +
              β *
                (hookImmanant k
                    (principalSubmatrix
                      (linearCombMatrix ((cycleGraph 3).deleteEdges {s(u, v)}) β γ) {v}) +
                  hookImmanant (k - 1)
                    (principalSubmatrix
                      (linearCombMatrix ((cycleGraph 3).deleteEdges {s(u, v)}) β γ) {v})) +
              β *
                (hookImmanant k
                    (principalSubmatrix
                      (linearCombMatrix ((cycleGraph 3).deleteEdges {s(u, v)}) β γ) {u}) +
                  hookImmanant (k - 1)
                    (principalSubmatrix
                      (linearCombMatrix ((cycleGraph 3).deleteEdges {s(u, v)}) β γ) {u})) +
              ((β ^ 2 - γ ^ 2) *
                  hookImmanant k
                    (principalSubmatrix (linearCombMatrix (cycleGraph 3) β γ) {u, v}) +
                (2 * β ^ 2) *
                  hookImmanant (k - 1)
                    (principalSubmatrix (linearCombMatrix (cycleGraph 3) β γ) {u, v}) +
                (β ^ 2 + γ ^ 2) *
                  hookImmanant (k - 2)
                    (principalSubmatrix (linearCombMatrix (cycleGraph 3) β γ) {u, v})) +
              2 * ∑ C ∈ (cycleGraph 3).allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
                γ ^ C.length *
                  (hookImmanant (k - C.length)
                      (principalSubmatrix (linearCombMatrix (cycleGraph 3) β γ)
                        (simpleCycleVerts C)) -
                    (-1 : R) ^ C.length *
                      hookImmanant k
                        (principalSubmatrix (linearCombMatrix (cycleGraph 3) β γ)
                          (simpleCycleVerts C)))) := by
  have hconn : (cycleGraph 3).Connected := ⟨preconnected_cycleGraph⟩
  have hadj : (cycleGraph 3).Adj (0 : Fin 3) 1 := by decide
  have hdeg : 0 < (cycleGraph 3).degree (1 : Fin 3) := by decide
  obtain ⟨C, hC_all, hC_edge⟩ := exists_simpleCycle_cycleGraph_three_mem_edge
  refine ⟨0, 1, hconn, hadj, hdeg, ⟨C, Finset.mem_filter.mpr ⟨hC_all, hC_edge⟩⟩,
    fun β γ k ↦ hookImmanantPoly_linearCombMatrix_deleteEdge (cycleGraph 3) β γ hadj k,
    fun β γ k ↦ hookImmanant_linearCombMatrix_deleteEdge (cycleGraph 3) β γ hadj k⟩

/-- Literal zero-extended hook immanantal polynomial defined by applying `hookImmanantLiteral` to
`M.charmatrix`, so that it vanishes identically on $0 \times 0$ matrices for every
$k \in \mathbb{Z}$. -/
noncomputable def hookImmanantPolyLiteral {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (k : ℤ) (M : Matrix V V R) : R[X] :=
  hookImmanantLiteral k M.charmatrix

/-- Definitional unfolding of `hookImmanantPolyLiteral`. -/
theorem hookImmanantPolyLiteral_def {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (k : ℤ) (M : Matrix V V R) :
    hookImmanantPolyLiteral k M = hookImmanantLiteral k M.charmatrix := by
  rfl

/-- On every nonempty finite vertex type, `hookImmanantPolyLiteral` agrees with
`hookImmanantPoly` for all $k \in \mathbb{Z}$. -/
theorem hookImmanantPolyLiteral_eq_hookImmanantPoly {V R : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] [CommRing R] (k : ℤ) (M : Matrix V V R) :
    hookImmanantPolyLiteral k M = hookImmanantPoly k M := by
  rw [hookImmanantPolyLiteral_def, hookImmanantLiteral_eq_hookImmanant,
    hookImmanantPoly_eq_hookImmanant_charmatrix]

private theorem hookImmanantLiteral_isEmpty_eq_zero {V R : Type*} [Fintype V] [IsEmpty V]
    [CommRing R] (k : ℤ) (M : Matrix V V R) : hookImmanantLiteral k M = 0 := by
  rw [hookImmanantLiteral_def]; simp [Fintype.card_eq_zero]

/-- On an empty vertex type, `hookImmanantPolyLiteral k M` vanishes for every
$k \in \mathbb{Z}$. -/
@[simp]
theorem hookImmanantPolyLiteral_isEmpty {V R : Type*} [Fintype V] [IsEmpty V] [DecidableEq V]
    [CommRing R] (k : ℤ) (M : Matrix V V R) :
    hookImmanantPolyLiteral k M = 0 :=
  hookImmanantLiteral_isEmpty_eq_zero k M.charmatrix

private theorem isEmpty_compl_simpleCycleVerts_cycleGraph_three (C : (cycleGraph 3).SimpleCycle) :
    IsEmpty {w : Fin 3 // w ∉ simpleCycleVerts C} := by
  have huniv : simpleCycleVerts C = Finset.univ :=
    Finset.eq_univ_of_card (simpleCycleVerts C)
      (Nat.le_antisymm (Finset.card_le_univ _) (three_le_card_simpleCycleVerts C))
  exact ⟨fun w ↦ w.2 (Finset.eq_univ_iff_forall.mp huniv w.1)⟩

private theorem length_simpleCycle_cycleGraph_three (C : (cycleGraph 3).SimpleCycle) :
    C.length = 3 :=
  Nat.le_antisymm C.length_le_card C.three_le_length

/-- Hamiltonian-cycle boundary counterexample over $\mathbb{R}$: on the connected 3-vertex simple
graph `cycleGraph 3` with $k = 1$ ($1 \le k \le 3$), $v = 0$, $\beta = 0$, and $\gamma = 1$,
replacing `hookImmanantPoly` by the literal zero-extension `hookImmanantPolyLiteral` (which sets
$0 \times 0$ principal-submatrix evaluations to $0$ instead of $(-1)^m$ for $m \le 0$) falsifies
the vertex-expansion polynomial identity. -/
theorem not_thm1_1_literal_empty_cycleGraph_three :
    (cycleGraph 3).Connected ∧
      (1 : ℤ) ≤ 1 ∧ (1 : ℤ) ≤ Fintype.card (Fin 3) ∧
      hookImmanantPolyLiteral 1 (linearCombMatrix (cycleGraph 3) (0 : ℝ) 1) ≠
        (Polynomial.X - Polynomial.C ((0 : ℝ) * (cycleGraph 3).degree (0 : Fin 3))) *
          (hookImmanantPolyLiteral (1 - 1)
              (principalSubmatrix (linearCombMatrix (cycleGraph 3) (0 : ℝ) 1) {0}) +
            hookImmanantPolyLiteral 1
              (principalSubmatrix (linearCombMatrix (cycleGraph 3) (0 : ℝ) 1) {0})) +
        Polynomial.C ((1 : ℝ) ^ 2) * ∑ u ∈ (cycleGraph 3).neighborFinset (0 : Fin 3),
          (hookImmanantPolyLiteral (1 - 2)
              (principalSubmatrix (linearCombMatrix (cycleGraph 3) (0 : ℝ) 1) {u, 0}) -
            hookImmanantPolyLiteral 1
              (principalSubmatrix (linearCombMatrix (cycleGraph 3) (0 : ℝ) 1) {u, 0})) +
        2 * ∑ C ∈ (cycleGraph 3).allSimpleCycles.filter
            (fun C ↦ (0 : Fin 3) ∈ simpleCycleVerts C),
          Polynomial.C ((1 : ℝ) ^ C.length) *
            ((-1 : ℝ[X]) ^ C.length *
                hookImmanantPolyLiteral (1 - C.length)
                  (principalSubmatrix (linearCombMatrix (cycleGraph 3) (0 : ℝ) 1)
                    (simpleCycleVerts C)) -
              hookImmanantPolyLiteral 1
                (principalSubmatrix (linearCombMatrix (cycleGraph 3) (0 : ℝ) 1)
                  (simpleCycleVerts C))) := by
  refine ⟨⟨preconnected_cycleGraph⟩, le_rfl, by decide, fun heq ↦ ?_⟩
  let G := cycleGraph 3
  let H := linearCombMatrix G (0 : ℝ) 1
  have htrue := hookImmanantPoly_linearCombMatrix_expand_vertex G (0 : ℝ) 1 0 1
  have hne0 : Nonempty {w : Fin 3 // w ∉ ({0} : Finset (Fin 3))} := ⟨⟨1, by decide⟩⟩
  have hne_pair : ∀ u : Fin 3, Nonempty {w : Fin 3 // w ∉ ({u, 0} : Finset (Fin 3))} := fun u ↦
    if hu1 : u = 1 then hu1 ▸ ⟨⟨2, by decide⟩⟩ else ⟨⟨1, by simp [Ne.symm hu1]⟩⟩
  have hlit_lhs : hookImmanantPolyLiteral 1 H = hookImmanantPoly 1 H :=
    hookImmanantPolyLiteral_eq_hookImmanantPoly 1 H
  have hlit_t1 :
      hookImmanantPolyLiteral (1 - 1) (principalSubmatrix H {0}) +
          hookImmanantPolyLiteral 1 (principalSubmatrix H {0}) =
        hookImmanantPoly (1 - 1) (principalSubmatrix H {0}) +
          hookImmanantPoly 1 (principalSubmatrix H {0}) := by
    rw [hookImmanantPolyLiteral_eq_hookImmanantPoly, hookImmanantPolyLiteral_eq_hookImmanantPoly]
  have hlit_t2 :
      ∑ u ∈ G.neighborFinset 0,
          (hookImmanantPolyLiteral (1 - 2) (principalSubmatrix H {u, 0}) -
            hookImmanantPolyLiteral 1 (principalSubmatrix H {u, 0})) =
        ∑ u ∈ G.neighborFinset 0,
          (hookImmanantPoly (1 - 2) (principalSubmatrix H {u, 0}) -
            hookImmanantPoly 1 (principalSubmatrix H {u, 0})) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have := hne_pair u
    rw [hookImmanantPolyLiteral_eq_hookImmanantPoly, hookImmanantPolyLiteral_eq_hookImmanantPoly]
  set F := G.allSimpleCycles.filter (fun C ↦ (0 : Fin 3) ∈ simpleCycleVerts C)
  have hlit_cyc :
      ∑ C ∈ F,
          Polynomial.C ((1 : ℝ) ^ C.length) *
            ((-1 : ℝ[X]) ^ C.length *
                hookImmanantPolyLiteral (1 - C.length)
                  (principalSubmatrix H (simpleCycleVerts C)) -
              hookImmanantPolyLiteral 1
                (principalSubmatrix H (simpleCycleVerts C))) = 0 := by
    refine Finset.sum_eq_zero fun C _ ↦ ?_
    have := isEmpty_compl_simpleCycleVerts_cycleGraph_three C
    rw [hookImmanantPolyLiteral_isEmpty, hookImmanantPolyLiteral_isEmpty]
    ring
  have htrue_cyc :
      ∑ C ∈ F,
          Polynomial.C ((1 : ℝ) ^ C.length) *
            ((-1 : ℝ[X]) ^ C.length *
                hookImmanantPoly (1 - C.length)
                  (principalSubmatrix H (simpleCycleVerts C)) -
              hookImmanantPoly 1
                (principalSubmatrix H (simpleCycleVerts C))) =
        ∑ _C ∈ F, (-1 : ℝ[X]) := by
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    have := isEmpty_compl_simpleCycleVerts_cycleGraph_three C
    rw [length_simpleCycle_cycleGraph_three C, hookImmanantPoly_isEmpty, hookImmanantPoly_isEmpty]
    norm_num
  dsimp only [G, H] at hlit_lhs hlit_t1 hlit_t2 hlit_cyc htrue_cyc htrue
  rw [hlit_lhs, hlit_t1, hlit_t2, hlit_cyc, mul_zero, add_zero] at heq
  rw [htrue_cyc, heq] at htrue
  have hzero : (2 : ℝ[X]) * ∑ _C ∈ F, (-1 : ℝ[X]) = 0 := by linear_combination -htrue
  have hev0 := congrArg (Polynomial.evalRingHom 0) hzero
  simp only [Finset.sum_const, nsmul_eq_mul, map_mul, map_ofNat, map_natCast, map_neg, map_one,
    map_zero] at hev0
  obtain ⟨C₀, hC₀_all, hC₀_edge⟩ := exists_simpleCycle_cycleGraph_three_mem_edge
  have hC₀_mem : C₀ ∈ F := Finset.mem_filter.mpr
    ⟨hC₀_all, mem_simpleCycleVerts_of_mem_edges hC₀_edge (Sym2.mem_mk_left 0 1)⟩
  have hpos : (0 : ℝ) < F.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨C₀, hC₀_mem⟩)
  linarith

/-- Companion Hamiltonian-cycle boundary counterexample over $\mathbb{R}$ for hook immanants: on
`cycleGraph 3` with $k = 1$, $v = 0$, $\beta = 0$, and $\gamma = 1$, replacing `hookImmanant` by
`hookImmanantLiteral` falsifies the vertex-expansion immanant identity. -/
theorem not_thm1_2_literal_empty_cycleGraph_three :
    hookImmanantLiteral 1 (linearCombMatrix (cycleGraph 3) (0 : ℝ) 1) ≠
      ((0 : ℝ) * (cycleGraph 3).degree (0 : Fin 3)) *
        (hookImmanantLiteral (1 - 1)
            (principalSubmatrix (linearCombMatrix (cycleGraph 3) (0 : ℝ) 1) {0}) +
          hookImmanantLiteral 1
            (principalSubmatrix (linearCombMatrix (cycleGraph 3) (0 : ℝ) 1) {0})) +
      (1 : ℝ) ^ 2 * ∑ u ∈ (cycleGraph 3).neighborFinset (0 : Fin 3),
        (hookImmanantLiteral (1 - 2)
            (principalSubmatrix (linearCombMatrix (cycleGraph 3) (0 : ℝ) 1) {u, 0}) -
          hookImmanantLiteral 1
            (principalSubmatrix (linearCombMatrix (cycleGraph 3) (0 : ℝ) 1) {u, 0})) +
      2 * ∑ C ∈ (cycleGraph 3).allSimpleCycles.filter
          (fun C ↦ (0 : Fin 3) ∈ simpleCycleVerts C),
        (1 : ℝ) ^ C.length *
          (hookImmanantLiteral (1 - C.length)
              (principalSubmatrix (linearCombMatrix (cycleGraph 3) (0 : ℝ) 1)
                (simpleCycleVerts C)) -
            (-1 : ℝ) ^ C.length *
              hookImmanantLiteral 1
                (principalSubmatrix (linearCombMatrix (cycleGraph 3) (0 : ℝ) 1)
                  (simpleCycleVerts C))) := by
  intro heq
  let G := cycleGraph 3
  let H := linearCombMatrix G (0 : ℝ) 1
  have htrue := hookImmanant_linearCombMatrix_expand_vertex G (0 : ℝ) 1 0 1
  have hne0 : Nonempty {w : Fin 3 // w ∉ ({0} : Finset (Fin 3))} := ⟨⟨1, by decide⟩⟩
  have hne_pair : ∀ u : Fin 3, Nonempty {w : Fin 3 // w ∉ ({u, 0} : Finset (Fin 3))} := fun u ↦
    if hu1 : u = 1 then hu1 ▸ ⟨⟨2, by decide⟩⟩ else ⟨⟨1, by simp [Ne.symm hu1]⟩⟩
  have hlit_lhs : hookImmanantLiteral 1 H = hookImmanant 1 H :=
    hookImmanantLiteral_eq_hookImmanant 1 H
  have hlit_t1 :
      hookImmanantLiteral (1 - 1) (principalSubmatrix H {0}) +
          hookImmanantLiteral 1 (principalSubmatrix H {0}) =
        hookImmanant (1 - 1) (principalSubmatrix H {0}) +
          hookImmanant 1 (principalSubmatrix H {0}) := by
    rw [hookImmanantLiteral_eq_hookImmanant, hookImmanantLiteral_eq_hookImmanant]
  have hlit_t2 :
      ∑ u ∈ G.neighborFinset 0,
          (hookImmanantLiteral (1 - 2) (principalSubmatrix H {u, 0}) -
            hookImmanantLiteral 1 (principalSubmatrix H {u, 0})) =
        ∑ u ∈ G.neighborFinset 0,
          (hookImmanant (1 - 2) (principalSubmatrix H {u, 0}) -
            hookImmanant 1 (principalSubmatrix H {u, 0})) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have := hne_pair u
    rw [hookImmanantLiteral_eq_hookImmanant, hookImmanantLiteral_eq_hookImmanant]
  set F := G.allSimpleCycles.filter (fun C ↦ (0 : Fin 3) ∈ simpleCycleVerts C)
  have hlit_cyc :
      ∑ C ∈ F,
          (1 : ℝ) ^ C.length *
            (hookImmanantLiteral (1 - C.length)
                (principalSubmatrix H (simpleCycleVerts C)) -
              (-1 : ℝ) ^ C.length *
                hookImmanantLiteral 1
                  (principalSubmatrix H (simpleCycleVerts C))) = 0 := by
    refine Finset.sum_eq_zero fun C _ ↦ ?_
    have := isEmpty_compl_simpleCycleVerts_cycleGraph_three C
    rw [hookImmanantLiteral_isEmpty_eq_zero, hookImmanantLiteral_isEmpty_eq_zero]
    ring
  have htrue_cyc :
      ∑ C ∈ F,
          (1 : ℝ) ^ C.length *
            (hookImmanant (1 - C.length)
                (principalSubmatrix H (simpleCycleVerts C)) -
              (-1 : ℝ) ^ C.length *
                hookImmanant 1
                  (principalSubmatrix H (simpleCycleVerts C))) =
        ∑ _C ∈ F, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    have := isEmpty_compl_simpleCycleVerts_cycleGraph_three C
    rw [length_simpleCycle_cycleGraph_three C, hookImmanant_isEmpty, hookImmanant_isEmpty]
    norm_num
  dsimp only [G, H] at hlit_lhs hlit_t1 hlit_t2 hlit_cyc htrue_cyc htrue
  rw [hlit_lhs, hlit_t1, hlit_t2, hlit_cyc, mul_zero, add_zero] at heq
  rw [htrue_cyc, heq] at htrue
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at htrue
  obtain ⟨C₀, hC₀_all, hC₀_edge⟩ := exists_simpleCycle_cycleGraph_three_mem_edge
  have hC₀_mem : C₀ ∈ F := Finset.mem_filter.mpr
    ⟨hC₀_all, mem_simpleCycleVerts_of_mem_edges hC₀_edge (Sym2.mem_mk_left 0 1)⟩
  have hpos : (0 : ℝ) < F.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨C₀, hC₀_mem⟩)
  linarith

end WitnessesAndErrata

end Papers.arxiv_2508_17743
