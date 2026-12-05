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
public import Papers.arxiv_2508_17743.UndirectedImmanant

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Undirected Graph Matrix Hook Immanant Applications and Specializations

This module derives the Section 4.2 specializations of the undirected hook immanant recursions
for the Laplacian matrix $L(G)$, signless Laplacian matrix $Q(G)$, adjacency matrix $A(G)$, and
$A_\alpha(G)$ matrix of a finite simple graph $G$ over an arbitrary commutative ring $R$, together
with the $k = 1$ determinant, $k = |V|$ permanent, and $k = 2$ second-immanant formulas, a
concrete tree non-vacuity witness on `pathGraph 3`, and a counterexample over $\mathbb{R}$ showing
that the printed $+2\alpha$ sign in the $A_\alpha(G)$ edge-deletion recursion must be $-2\alpha$.

## Main declarations

- **General-$k$ hook immanant recursions**: `hookImmanant_lapMatrix_expand_vertex`,
  `hookImmanant_lapMatrix_deleteEdge`, `hookImmanant_signlessLapMatrix_expand_vertex`,
  `hookImmanant_signlessLapMatrix_deleteEdge`, `hookImmanant_adjMatrix_expand_vertex`,
  `hookImmanant_adjMatrix_deleteEdge`, `hookImmanant_aAlphaMatrix_expand_vertex`, and
  `hookImmanant_aAlphaMatrix_deleteEdge`.
- **Determinant ($k = 1$), permanent ($k = |V|$), and second-immanant ($k = 2$) specializations**:
  `det_*`, `permanent_*`, and `hookImmanant_two_*` for `lapMatrix`, `signlessLapMatrix`,
  `adjMatrix`, and `aAlphaMatrix`.
- **Counterexample and tree witness**: `not_the4_7_printed_pathGraph_three` and
  `exists_pathGraph_three_tree_witness`.

## Source correspondence

Corresponds to Section 4.2 and Table `\label{tab2}` of `arXiv:2508.17743v1` under standard Lean
axioms: `\label{coro4.2.1}`, Wu et al. Laplacian permanent corollary, unlabeled signless Laplacian
corollary, Table `\label{tab2}`, and `\label{cor1.1}`.

## Formalization Notes

In `arXiv:2508.17743v1` Section 4.2 (`\label{the4.7}`(ii), line 1017), the coefficient of
$d_{k-2}((A_\alpha)_{uv}(G))$ is printed as $2\alpha^2 + 2\alpha + 1$. Because $\beta = \alpha$
and $\gamma = 1 - \alpha$ satisfy $\beta^2 + \gamma^2 = \alpha^2 + (1 - \alpha)^2 =
2\alpha^2 - 2\alpha + 1$, the true coefficient is $2\alpha^2 - 2\alpha + 1$
(`hookImmanant_aAlphaMatrix_deleteEdge`), and the printed formula is refuted over $\mathbb{R}$ on
`pathGraph 3` at $\alpha = 1/2$, $k = 3$ (`not_the4_7_printed_pathGraph_three`).
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2508_17743

open SimpleGraph

section Helpers

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]

private theorem neg_one_pow_mul_self_appl (n : ℕ) : (-1 : R) ^ n * (-1 : R) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private theorem neg_one_pow_mul_sub_neg_one_pow (n : ℕ) (a b : R) :
    (-1 : R) ^ n * (a - (-1 : R) ^ n * b) = (-1 : R) ^ n * a - b := by
  rw [mul_sub, ← mul_assoc, neg_one_pow_mul_self_appl, one_mul]

private theorem sum_cycle_det_collapse (G : SimpleGraph V) (M : Matrix V V R) (γ : R)
    (F : Finset G.SimpleCycle) :
    ∑ C ∈ F, γ ^ C.length * (hookImmanant (1 - C.length)
        (principalSubmatrix M (simpleCycleVerts C)) - (-1 : R) ^ C.length *
        hookImmanant 1 (principalSubmatrix M (simpleCycleVerts C))) =
      -∑ C ∈ F, (-1 : R) ^ C.length * γ ^ C.length *
        (principalSubmatrix M (simpleCycleVerts C)).det := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  have h1 : 1 ≤ (simpleCycleVerts C).card := le_trans (by decide) (three_le_card_simpleCycleVerts C)
  have hsub := hookImmanant_one_sub_card_sub_pow_mul_one M h1
  rw [card_simpleCycleVerts_eq_length C] at hsub; rw [hsub]; ring

private theorem sum_cycle_perm_collapse (G : SimpleGraph V) (M : Matrix V V R) (γ : R)
    (F : Finset G.SimpleCycle) :
    ∑ C ∈ F, γ ^ C.length * (hookImmanant ((Fintype.card V : ℤ) - C.length)
        (principalSubmatrix M (simpleCycleVerts C)) - (-1 : R) ^ C.length *
        hookImmanant (Fintype.card V) (principalSubmatrix M (simpleCycleVerts C))) =
      ∑ C ∈ F, γ ^ C.length * (principalSubmatrix M (simpleCycleVerts C)).permanent := by
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  have h1 : 1 ≤ (simpleCycleVerts C).card := le_trans (by decide) (three_le_card_simpleCycleVerts C)
  have hsub := hookImmanant_card_sub_principalSubmatrix M (simpleCycleVerts C)
  rw [card_simpleCycleVerts_eq_length C] at hsub
  rw [hsub, hookImmanant_card_principalSubmatrix_eq_zero M h1, mul_zero, sub_zero]

private theorem det_linearCombMatrix_expand_vertex (G : SimpleGraph V) [DecidableRel G.Adj]
    (β γ : R) (v : V) :
    (linearCombMatrix G β γ).det = (β * G.degree v) *
        (principalSubmatrix (linearCombMatrix G β γ) {v}).det -
      γ ^ 2 * ∑ u ∈ G.neighborFinset v, (principalSubmatrix (linearCombMatrix G β γ) {u, v}).det -
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        (-1 : R) ^ C.length * γ ^ C.length *
          (principalSubmatrix (linearCombMatrix G β γ) (simpleCycleVerts C)).det := by
  have : Nonempty V := ⟨v⟩
  have h := hookImmanant_linearCombMatrix_expand_vertex G β γ v 1
  rw [hookImmanant_one_eq_det, show (1 : ℤ) - 1 = 0 from rfl,
    hookImmanant_zero_add_one_principalSubmatrix_singleton] at h
  have hnb : ∑ u ∈ G.neighborFinset v, (hookImmanant (1 - 2)
        (principalSubmatrix (linearCombMatrix G β γ) {u, v}) -
      hookImmanant 1 (principalSubmatrix (linearCombMatrix G β γ) {u, v})) =
      -∑ u ∈ G.neighborFinset v, (principalSubmatrix (linearCombMatrix G β γ) {u, v}).det := by
    rw [show (1 : ℤ) - 2 = -1 from rfl, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ hookImmanant_neg_one_sub_one_principalSubmatrix_pair _ u v
  rw [h, hnb, sum_cycle_det_collapse]; ring

private theorem det_linearCombMatrix_deleteEdge {G : SimpleGraph V} [DecidableRel G.Adj]
    (β γ : R) {u v : V} (huv : G.Adj u v) :
    (linearCombMatrix G β γ).det = (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ).det +
      β * (principalSubmatrix (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ) {v}).det +
      β * (principalSubmatrix (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ) {u}).det +
      (β ^ 2 - γ ^ 2) * (principalSubmatrix (linearCombMatrix G β γ) {u, v}).det -
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
        (-1 : R) ^ C.length * γ ^ C.length *
          (principalSubmatrix (linearCombMatrix G β γ) (simpleCycleVerts C)).det := by
  have : Nonempty V := ⟨u⟩
  have h := hookImmanant_linearCombMatrix_deleteEdge G β γ huv 1
  rw [hookImmanant_one_eq_det, hookImmanant_one_eq_det, show (1 : ℤ) - 1 = 0 from rfl,
    add_comm (hookImmanant 1 (principalSubmatrix _ {v})),
    hookImmanant_zero_add_one_principalSubmatrix_singleton,
    add_comm (hookImmanant 1 (principalSubmatrix _ {u})),
    hookImmanant_zero_add_one_principalSubmatrix_singleton] at h
  have huv_eq : (β ^ 2 - γ ^ 2) * hookImmanant 1
        (principalSubmatrix (linearCombMatrix G β γ) {u, v}) +
      2 * β ^ 2 * hookImmanant 0 (principalSubmatrix (linearCombMatrix G β γ) {u, v}) +
      (β ^ 2 + γ ^ 2) *
        hookImmanant (1 - 2) (principalSubmatrix (linearCombMatrix G β γ) {u, v}) =
      (β ^ 2 - γ ^ 2) * (principalSubmatrix (linearCombMatrix G β γ) {u, v}).det := by
    rw [show (1 : ℤ) - 2 = -1 from rfl]
    have h01 := hookImmanant_zero_add_neg_one_principalSubmatrix_pair (linearCombMatrix G β γ) u v
    have h11 := hookImmanant_neg_one_sub_one_principalSubmatrix_pair (linearCombMatrix G β γ) u v
    linear_combination 2 * β ^ 2 * h01 - (β ^ 2 - γ ^ 2) * h11
  rw [h, huv_eq, sum_cycle_det_collapse]; ring

private theorem permanent_linearCombMatrix_expand_vertex (G : SimpleGraph V) [DecidableRel G.Adj]
    (β γ : R) (v : V) :
    (linearCombMatrix G β γ).permanent = (β * G.degree v) *
        (principalSubmatrix (linearCombMatrix G β γ) {v}).permanent +
      γ ^ 2 * ∑ u ∈ G.neighborFinset v,
        (principalSubmatrix (linearCombMatrix G β γ) {u, v}).permanent +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        γ ^ C.length *
          (principalSubmatrix (linearCombMatrix G β γ) (simpleCycleVerts C)).permanent := by
  have : Nonempty V := ⟨v⟩
  have h := hookImmanant_linearCombMatrix_expand_vertex G β γ v (Fintype.card V)
  rw [hookImmanant_card_eq_permanent,
    hookImmanant_card_sub_one_add_card_principalSubmatrix_singleton] at h
  have hnb : ∑ u ∈ G.neighborFinset v, (hookImmanant ((Fintype.card V : ℤ) - 2)
        (principalSubmatrix (linearCombMatrix G β γ) {u, v}) -
      hookImmanant (Fintype.card V) (principalSubmatrix (linearCombMatrix G β γ) {u, v})) =
      ∑ u ∈ G.neighborFinset v, (principalSubmatrix (linearCombMatrix G β γ) {u, v}).permanent :=
    Finset.sum_congr rfl fun u hu ↦ hookImmanant_card_sub_two_sub_card_principalSubmatrix_pair _
      ((G.mem_neighborFinset v u).mp hu).ne.symm
  rw [h, hnb, sum_cycle_perm_collapse]

private theorem permanent_linearCombMatrix_deleteEdge {G : SimpleGraph V} [DecidableRel G.Adj]
    (β γ : R) {u v : V} (huv : G.Adj u v) :
    (linearCombMatrix G β γ).permanent =
      (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ).permanent +
      β * (principalSubmatrix (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ) {v}).permanent +
      β * (principalSubmatrix (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ) {u}).permanent +
      (β ^ 2 + γ ^ 2) * (principalSubmatrix (linearCombMatrix G β γ) {u, v}).permanent +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges), γ ^ C.length *
        (principalSubmatrix (linearCombMatrix G β γ) (simpleCycleVerts C)).permanent := by
  have : Nonempty V := ⟨u⟩
  have h := hookImmanant_linearCombMatrix_deleteEdge G β γ huv (Fintype.card V)
  rw [hookImmanant_card_eq_permanent, hookImmanant_card_eq_permanent,
    add_comm (hookImmanant (Fintype.card V) (principalSubmatrix _ {v})),
    hookImmanant_card_sub_one_add_card_principalSubmatrix_singleton,
    add_comm (hookImmanant (Fintype.card V) (principalSubmatrix _ {u})),
    hookImmanant_card_sub_one_add_card_principalSubmatrix_singleton] at h
  have hpair : ({u, v} : Finset V).card = 2 := Finset.card_pair huv.ne
  have hzero_n : hookImmanant (Fintype.card V)
      (principalSubmatrix (linearCombMatrix G β γ) {u, v}) = 0 :=
    hookImmanant_card_principalSubmatrix_eq_zero _ (by omega)
  have hsub2 := hookImmanant_card_sub_two_sub_card_principalSubmatrix_pair
    (linearCombMatrix G β γ) huv.ne
  rw [hzero_n, sub_zero] at hsub2
  have hsub1 := hookImmanant_card_sub_one_add_card_sub_two_principalSubmatrix_pair
    (linearCombMatrix G β γ) huv.ne
  rw [hsub2, add_eq_right] at hsub1
  rw [h, hzero_n, hsub1, hsub2, sum_cycle_perm_collapse]; ring

private theorem hookImmanant_two_linearCombMatrix_expand_vertex (G : SimpleGraph V)
    [DecidableRel G.Adj] (β γ : R) (v : V) :
    hookImmanant 2 (linearCombMatrix G β γ) = ∑ w ∈ Finset.univ.erase v,
        (β * G.degree w) * (principalSubmatrix (linearCombMatrix G β γ) {w}).det +
      γ ^ 2 * ∑ u ∈ G.neighborFinset v, (principalSubmatrix (linearCombMatrix G β γ) {u, v}).det +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        (-1 : R) ^ C.length * γ ^ C.length *
          (principalSubmatrix (linearCombMatrix G β γ) (simpleCycleVerts C)).det := by
  have : Nonempty V := ⟨v⟩
  rw [hookImmanant_two_eq_principalSubmatrix,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
    det_linearCombMatrix_expand_vertex G β γ v, linearCombMatrix_apply_eq]
  have hsum : ∑ w ∈ Finset.univ.erase v,
        linearCombMatrix G β γ w w * (principalSubmatrix (linearCombMatrix G β γ) {w}).det =
      ∑ w ∈ Finset.univ.erase v,
        (β * G.degree w) * (principalSubmatrix (linearCombMatrix G β γ) {w}).det :=
    Finset.sum_congr rfl fun w _ ↦ by rw [linearCombMatrix_apply_eq]
  rw [hsum]; ring

end Helpers

section HookImmanantMatrixSpecializations

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]

/-- **Laplacian vertex-expansion equality for hook immanants**: expresses
`hookImmanant k (G.lapMatrix R)` along vertex `v` via deleted minors and simple cycles. -/
theorem hookImmanant_lapMatrix_expand_vertex (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (k : ℤ) :
    hookImmanant k (G.lapMatrix R) = (G.degree v : R) *
        (hookImmanant (k - 1) (principalSubmatrix (G.lapMatrix R) {v}) +
          hookImmanant k (principalSubmatrix (G.lapMatrix R) {v})) +
      ∑ u ∈ G.neighborFinset v, (hookImmanant (k - 2) (principalSubmatrix (G.lapMatrix R) {u, v}) -
          hookImmanant k (principalSubmatrix (G.lapMatrix R) {u, v})) +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        ((-1 : R) ^ C.length * hookImmanant (k - C.length)
            (principalSubmatrix (G.lapMatrix R) (simpleCycleVerts C)) -
          hookImmanant k (principalSubmatrix (G.lapMatrix R) (simpleCycleVerts C))) := by
  rw [← linearCombMatrix_one_neg_one G R,
    hookImmanant_linearCombMatrix_expand_vertex G (1 : R) (-1) v k, one_mul, neg_one_sq, one_mul]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun C _ ↦ neg_one_pow_mul_sub_neg_one_pow C.length _ _

/-- **Laplacian hook-immanant edge-deletion equality**: expresses `hookImmanant k (G.lapMatrix R)`
along an edge `huv : G.Adj u v`. -/
theorem hookImmanant_lapMatrix_deleteEdge {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) (k : ℤ) :
    hookImmanant k (G.lapMatrix R) = hookImmanant k ((G.deleteEdges {s(u, v)}).lapMatrix R) +
      (hookImmanant k (principalSubmatrix ((G.deleteEdges {s(u, v)}).lapMatrix R) {v}) +
        hookImmanant (k - 1) (principalSubmatrix ((G.deleteEdges {s(u, v)}).lapMatrix R) {v})) +
      (hookImmanant k (principalSubmatrix ((G.deleteEdges {s(u, v)}).lapMatrix R) {u}) +
        hookImmanant (k - 1) (principalSubmatrix ((G.deleteEdges {s(u, v)}).lapMatrix R) {u})) +
      2 * (hookImmanant (k - 1) (principalSubmatrix (G.lapMatrix R) {u, v}) +
        hookImmanant (k - 2) (principalSubmatrix (G.lapMatrix R) {u, v})) +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
        ((-1 : R) ^ C.length * hookImmanant (k - C.length)
            (principalSubmatrix (G.lapMatrix R) (simpleCycleVerts C)) -
          hookImmanant k (principalSubmatrix (G.lapMatrix R) (simpleCycleVerts C))) := by
  have h := hookImmanant_linearCombMatrix_deleteEdge G (1 : R) (-1) huv k
  rw [linearCombMatrix_one_neg_one G R, linearCombMatrix_one_neg_one _ R, one_mul, one_mul] at h
  rw [h]
  have huv_simp : ((1 : R) ^ 2 - (-1 : R) ^ 2) * hookImmanant k
        (principalSubmatrix (G.lapMatrix R) {u, v}) +
      (2 * (1 : R) ^ 2) * hookImmanant (k - 1) (principalSubmatrix (G.lapMatrix R) {u, v}) +
      ((1 : R) ^ 2 + (-1 : R) ^ 2) *
        hookImmanant (k - 2) (principalSubmatrix (G.lapMatrix R) {u, v}) =
      2 * (hookImmanant (k - 1) (principalSubmatrix (G.lapMatrix R) {u, v}) +
        hookImmanant (k - 2) (principalSubmatrix (G.lapMatrix R) {u, v})) := by ring
  rw [huv_simp]; congr 1; congr 1
  exact Finset.sum_congr rfl fun C _ ↦ neg_one_pow_mul_sub_neg_one_pow C.length _ _

/-- **Laplacian permanent vertex-expansion equality**: expresses `(G.lapMatrix R).permanent`
along vertex `v`. -/
theorem permanent_lapMatrix_expand_vertex (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.lapMatrix R).permanent =
      (G.degree v : R) * (principalSubmatrix (G.lapMatrix R) {v}).permanent +
      ∑ u ∈ G.neighborFinset v, (principalSubmatrix (G.lapMatrix R) {u, v}).permanent +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        (-1 : R) ^ C.length *
          (principalSubmatrix (G.lapMatrix R) (simpleCycleVerts C)).permanent := by
  have h := permanent_linearCombMatrix_expand_vertex G (1 : R) (-1) v
  rwa [linearCombMatrix_one_neg_one G R, one_mul, neg_one_sq, one_mul] at h

/-- **Laplacian permanent edge-deletion equality**: expresses `(G.lapMatrix R).permanent` along
an edge `huv : G.Adj u v`. -/
theorem permanent_lapMatrix_deleteEdge {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) :
    (G.lapMatrix R).permanent = ((G.deleteEdges {s(u, v)}).lapMatrix R).permanent +
      (principalSubmatrix ((G.deleteEdges {s(u, v)}).lapMatrix R) {v}).permanent +
      (principalSubmatrix ((G.deleteEdges {s(u, v)}).lapMatrix R) {u}).permanent +
      2 * (principalSubmatrix (G.lapMatrix R) {u, v}).permanent +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
        (-1 : R) ^ C.length *
          (principalSubmatrix (G.lapMatrix R) (simpleCycleVerts C)).permanent := by
  have h := permanent_linearCombMatrix_deleteEdge (R := R) (1 : R) (-1) huv
  rw [linearCombMatrix_one_neg_one G R, linearCombMatrix_one_neg_one _ R, one_mul, one_mul] at h
  rw [h]; norm_num

/-- **Signless Laplacian vertex-expansion equality for hook immanants**: expresses
`hookImmanant k (G.signlessLapMatrix R)` along vertex `v`. -/
theorem hookImmanant_signlessLapMatrix_expand_vertex (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (k : ℤ) :
    hookImmanant k (G.signlessLapMatrix R) = (G.degree v : R) *
        (hookImmanant (k - 1) (principalSubmatrix (G.signlessLapMatrix R) {v}) +
          hookImmanant k (principalSubmatrix (G.signlessLapMatrix R) {v})) +
      ∑ u ∈ G.neighborFinset v,
        (hookImmanant (k - 2) (principalSubmatrix (G.signlessLapMatrix R) {u, v}) -
          hookImmanant k (principalSubmatrix (G.signlessLapMatrix R) {u, v})) +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        (hookImmanant (k - C.length)
            (principalSubmatrix (G.signlessLapMatrix R) (simpleCycleVerts C)) -
          (-1 : R) ^ C.length *
            hookImmanant k (principalSubmatrix (G.signlessLapMatrix R) (simpleCycleVerts C))) := by
  rw [← linearCombMatrix_one_one G R,
    hookImmanant_linearCombMatrix_expand_vertex G (1 : R) 1 v k]
  simp only [one_mul, one_pow]

/-- **Signless Laplacian edge-deletion equality for hook immanants**: expresses
`hookImmanant k (G.signlessLapMatrix R)` along an edge `huv : G.Adj u v`. -/
theorem hookImmanant_signlessLapMatrix_deleteEdge {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) (k : ℤ) :
    hookImmanant k (G.signlessLapMatrix R) =
      hookImmanant k ((G.deleteEdges {s(u, v)}).signlessLapMatrix R) +
      (hookImmanant k (principalSubmatrix ((G.deleteEdges {s(u, v)}).signlessLapMatrix R) {v}) +
        hookImmanant (k - 1)
          (principalSubmatrix ((G.deleteEdges {s(u, v)}).signlessLapMatrix R) {v})) +
      (hookImmanant k (principalSubmatrix ((G.deleteEdges {s(u, v)}).signlessLapMatrix R) {u}) +
        hookImmanant (k - 1)
          (principalSubmatrix ((G.deleteEdges {s(u, v)}).signlessLapMatrix R) {u})) +
      2 * (hookImmanant (k - 1) (principalSubmatrix (G.signlessLapMatrix R) {u, v}) +
        hookImmanant (k - 2) (principalSubmatrix (G.signlessLapMatrix R) {u, v})) +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
        (hookImmanant (k - C.length)
            (principalSubmatrix (G.signlessLapMatrix R) (simpleCycleVerts C)) -
          (-1 : R) ^ C.length *
            hookImmanant k (principalSubmatrix (G.signlessLapMatrix R) (simpleCycleVerts C))) := by
  have h := hookImmanant_linearCombMatrix_deleteEdge G (1 : R) 1 huv k
  rw [linearCombMatrix_one_one G R, linearCombMatrix_one_one _ R, one_mul, one_mul] at h; rw [h]
  simp only [one_pow, mul_one, sub_self, zero_mul, zero_add, one_add_one_eq_two, one_mul]; ring

/-- **Adjacency vertex-expansion equality for hook immanants**: expresses
`hookImmanant k (G.adjMatrix R)` along vertex `v` via induced subgraphs. -/
theorem hookImmanant_adjMatrix_expand_vertex (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (k : ℤ) :
    hookImmanant k (G.adjMatrix R) = ∑ u ∈ G.neighborFinset v,
        (hookImmanant (k - 2) ((G.induce {w : V | w ∉ ({u, v} : Finset V)}).adjMatrix R) -
          hookImmanant k ((G.induce {w : V | w ∉ ({u, v} : Finset V)}).adjMatrix R)) +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        (hookImmanant (k - C.length) ((G.induce {w : V | w ∉ simpleCycleVerts C}).adjMatrix R) -
          (-1 : R) ^ C.length *
            hookImmanant k ((G.induce {w : V | w ∉ simpleCycleVerts C}).adjMatrix R)) := by
  have h := hookImmanant_linearCombMatrix_expand_vertex G (0 : R) 1 v k
  rw [linearCombMatrix_zero_one G R, zero_mul, zero_mul, zero_add, one_pow, one_mul] at h; rw [h]
  simp only [one_pow, one_mul, hookImmanant_principalSubmatrix_adjMatrix]

/-- **Adjacency edge-deletion equality for hook immanants**: expresses
`hookImmanant k (G.adjMatrix R)` along `huv : G.Adj u v` via `G.deleteEdges` and `G.induce`. -/
theorem hookImmanant_adjMatrix_deleteEdge {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) (k : ℤ) :
    hookImmanant k (G.adjMatrix R) = hookImmanant k ((G.deleteEdges {s(u, v)}).adjMatrix R) +
      (hookImmanant (k - 2) ((G.induce {w : V | w ∉ ({u, v} : Finset V)}).adjMatrix R) -
        hookImmanant k ((G.induce {w : V | w ∉ ({u, v} : Finset V)}).adjMatrix R)) +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
        (hookImmanant (k - C.length) ((G.induce {w : V | w ∉ simpleCycleVerts C}).adjMatrix R) -
          (-1 : R) ^ C.length *
            hookImmanant k ((G.induce {w : V | w ∉ simpleCycleVerts C}).adjMatrix R)) := by
  have h := hookImmanant_linearCombMatrix_deleteEdge G (0 : R) 1 huv k
  rw [linearCombMatrix_zero_one G R, linearCombMatrix_zero_one _ R] at h; rw [h]
  simp only [zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    one_pow, zero_sub, neg_mul, one_mul, add_zero, hookImmanant_principalSubmatrix_adjMatrix]; ring

/-- **$A_\alpha$ vertex-expansion equality for hook immanants**: expresses
`hookImmanant k (aAlphaMatrix G α)` along vertex `v`. -/
theorem hookImmanant_aAlphaMatrix_expand_vertex (G : SimpleGraph V) [DecidableRel G.Adj] (α : R)
    (v : V) (k : ℤ) :
    hookImmanant k (aAlphaMatrix G α) = (α * G.degree v) *
        (hookImmanant (k - 1) (principalSubmatrix (aAlphaMatrix G α) {v}) +
          hookImmanant k (principalSubmatrix (aAlphaMatrix G α) {v})) +
      (1 - α) ^ 2 * ∑ u ∈ G.neighborFinset v,
        (hookImmanant (k - 2) (principalSubmatrix (aAlphaMatrix G α) {u, v}) -
          hookImmanant k (principalSubmatrix (aAlphaMatrix G α) {u, v})) +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C), (1 - α) ^ C.length *
        (hookImmanant (k - C.length) (principalSubmatrix (aAlphaMatrix G α) (simpleCycleVerts C)) -
          (-1 : R) ^ C.length *
            hookImmanant k (principalSubmatrix (aAlphaMatrix G α) (simpleCycleVerts C))) :=
  (aAlphaMatrix_def G α).symm ▸ hookImmanant_linearCombMatrix_expand_vertex G α (1 - α) v k

/-- **Repaired $A_\alpha$ edge-deletion equality for hook immanants**: expresses
`hookImmanant k (aAlphaMatrix G α)` along `huv : G.Adj u v`, with the corrected
`(2 * α ^ 2 - 2 * α + 1)` coefficient on the `k - 2` minor. -/
theorem hookImmanant_aAlphaMatrix_deleteEdge {G : SimpleGraph V} [DecidableRel G.Adj] (α : R)
    {u v : V} (huv : G.Adj u v) (k : ℤ) :
    hookImmanant k (aAlphaMatrix G α) = hookImmanant k (aAlphaMatrix (G.deleteEdges {s(u, v)}) α) +
      α * (hookImmanant k (principalSubmatrix (aAlphaMatrix (G.deleteEdges {s(u, v)}) α) {v}) +
        hookImmanant (k - 1)
          (principalSubmatrix (aAlphaMatrix (G.deleteEdges {s(u, v)}) α) {v})) +
      α * (hookImmanant k (principalSubmatrix (aAlphaMatrix (G.deleteEdges {s(u, v)}) α) {u}) +
        hookImmanant (k - 1)
          (principalSubmatrix (aAlphaMatrix (G.deleteEdges {s(u, v)}) α) {u})) +
      ((2 * α - 1) * hookImmanant k (principalSubmatrix (aAlphaMatrix G α) {u, v}) +
        (2 * α ^ 2) * hookImmanant (k - 1) (principalSubmatrix (aAlphaMatrix G α) {u, v}) +
        (2 * α ^ 2 - 2 * α + 1) *
          hookImmanant (k - 2) (principalSubmatrix (aAlphaMatrix G α) {u, v})) +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges), (1 - α) ^ C.length *
        (hookImmanant (k - C.length) (principalSubmatrix (aAlphaMatrix G α) (simpleCycleVerts C)) -
          (-1 : R) ^ C.length *
            hookImmanant k (principalSubmatrix (aAlphaMatrix G α) (simpleCycleVerts C))) := by
  have h := hookImmanant_linearCombMatrix_deleteEdge G α (1 - α) huv k
  simp only [← aAlphaMatrix_def] at h
  rw [show α ^ 2 - (1 - α) ^ 2 = 2 * α - 1 by ring,
    show α ^ 2 + (1 - α) ^ 2 = 2 * α ^ 2 - 2 * α + 1 by ring] at h
  exact h

/-- Counterexample over $\mathbb{R}$ refuting the printed $+2\alpha$ sign in the $A_\alpha$
edge-deletion hook-immanant formula: on the connected 3-vertex path `pathGraph 3` at $\alpha = 1/2$
($0 \le \alpha \le 1$) and $k = 3$ ($1 \le k \le 3$) along edge $0\text{--}1$, replacing
`2 * α ^ 2 - 2 * α + 1` by `2 * α ^ 2 + 2 * α + 1` fails. -/
theorem not_the4_7_printed_pathGraph_three :
    (pathGraph 3).Connected ∧ (pathGraph 3).Adj 0 1 ∧
      (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧ (1 : ℤ) ≤ 3 ∧ (3 : ℤ) ≤ Fintype.card (Fin 3) ∧
      hookImmanant 3 (aAlphaMatrix (pathGraph 3) (1 / 2 : ℝ)) ≠
        hookImmanant 3 (aAlphaMatrix ((pathGraph 3).deleteEdges {s((0 : Fin 3), 1)}) (1 / 2 : ℝ)) +
        (1 / 2 : ℝ) * (hookImmanant 3
            (principalSubmatrix
              (aAlphaMatrix ((pathGraph 3).deleteEdges {s((0 : Fin 3), 1)}) (1 / 2 : ℝ)) {1}) +
          hookImmanant (3 - 1) (principalSubmatrix
            (aAlphaMatrix ((pathGraph 3).deleteEdges {s((0 : Fin 3), 1)}) (1 / 2 : ℝ)) {1})) +
        (1 / 2 : ℝ) * (hookImmanant 3
            (principalSubmatrix
              (aAlphaMatrix ((pathGraph 3).deleteEdges {s((0 : Fin 3), 1)}) (1 / 2 : ℝ)) {0}) +
          hookImmanant (3 - 1) (principalSubmatrix
            (aAlphaMatrix ((pathGraph 3).deleteEdges {s((0 : Fin 3), 1)}) (1 / 2 : ℝ)) {0})) +
        ((2 * (1 / 2 : ℝ) - 1) *
            hookImmanant 3 (principalSubmatrix (aAlphaMatrix (pathGraph 3) (1 / 2 : ℝ)) {0, 1}) +
          (2 * (1 / 2 : ℝ) ^ 2) * hookImmanant (3 - 1)
            (principalSubmatrix (aAlphaMatrix (pathGraph 3) (1 / 2 : ℝ)) {0, 1}) +
          (2 * (1 / 2 : ℝ) ^ 2 + 2 * (1 / 2 : ℝ) + 1) * hookImmanant (3 - 2)
            (principalSubmatrix (aAlphaMatrix (pathGraph 3) (1 / 2 : ℝ)) {0, 1})) +
        2 * ∑ C ∈ (pathGraph 3).allSimpleCycles.filter (fun C ↦ s((0 : Fin 3), 1) ∈ C.edges),
          (1 - (1 / 2 : ℝ)) ^ C.length * (hookImmanant (3 - C.length)
              (principalSubmatrix (aAlphaMatrix (pathGraph 3) (1 / 2 : ℝ)) (simpleCycleVerts C)) -
            (-1 : ℝ) ^ C.length * hookImmanant 3 (principalSubmatrix
              (aAlphaMatrix (pathGraph 3) (1 / 2 : ℝ)) (simpleCycleVerts C))) := by
  have hadj : (pathGraph 3).Adj (0 : Fin 3) 1 := by decide
  refine ⟨connected_pathGraph_add_one 2, hadj, by norm_num, by norm_num, by norm_num, by decide,
    fun heq ↦ ?_⟩
  have htrue := hookImmanant_aAlphaMatrix_deleteEdge (1 / 2 : ℝ) hadj 3
  have hdiff :
      2 * hookImmanant 1 (principalSubmatrix (aAlphaMatrix (pathGraph 3) (1 / 2 : ℝ)) {0, 1}) =
        0 := by
    rw [show (1 : ℤ) = 3 - 2 from rfl]; linear_combination htrue - heq
  let instUniq : Unique {w : Fin 3 // w ∉ ({0, 1} : Finset (Fin 3))} :=
    { default := ⟨2, by decide⟩
      uniq := fun ⟨w, hw⟩ ↦ Subtype.ext (by
        fin_cases w
        · exact absurd (by decide : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))) hw
        · exact absurd (by decide : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))) hw
        · rfl) }
  have hdet :
      hookImmanant 1 (principalSubmatrix (aAlphaMatrix (pathGraph 3) (1 / 2 : ℝ)) {0, 1}) =
        1 / 2 := by
    rw [hookImmanant_one_eq_det, @Matrix.det_unique _ _ _ instUniq _ _, principalSubmatrix_apply,
      aAlphaMatrix_apply_eq]
    have hdef : (@default _ instUniq.toInhabited).1 = (2 : Fin 3) := rfl
    have hdeg : (pathGraph 3).degree (2 : Fin 3) = 1 := by decide
    rw [hdef, hdeg]; norm_num
  rw [hdet] at hdiff; norm_num at hdiff

end HookImmanantMatrixSpecializations

section DeterminantAndPermanentSpecializations

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]

/-- **Laplacian determinant vertex-expansion equality**: expresses `(G.lapMatrix R).det` along
vertex `v`. -/
theorem det_lapMatrix_expand_vertex (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.lapMatrix R).det = (G.degree v : R) * (principalSubmatrix (G.lapMatrix R) {v}).det -
      ∑ u ∈ G.neighborFinset v, (principalSubmatrix (G.lapMatrix R) {u, v}).det -
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        (principalSubmatrix (G.lapMatrix R) (simpleCycleVerts C)).det := by
  rw [← linearCombMatrix_one_neg_one G R, det_linearCombMatrix_expand_vertex G (1 : R) (-1) v,
    one_mul, neg_one_sq, one_mul]; congr 1; congr 1
  exact Finset.sum_congr rfl fun C _ ↦ by rw [neg_one_pow_mul_self_appl, one_mul]

/-- **Laplacian determinant edge-deletion equality**: expresses `(G.lapMatrix R).det` along an
edge `huv : G.Adj u v`. -/
theorem det_lapMatrix_deleteEdge {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) :
    (G.lapMatrix R).det = ((G.deleteEdges {s(u, v)}).lapMatrix R).det +
      (principalSubmatrix ((G.deleteEdges {s(u, v)}).lapMatrix R) {v}).det +
      (principalSubmatrix ((G.deleteEdges {s(u, v)}).lapMatrix R) {u}).det -
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
        (principalSubmatrix (G.lapMatrix R) (simpleCycleVerts C)).det := by
  have h := det_linearCombMatrix_deleteEdge (R := R) (1 : R) (-1) huv
  rw [linearCombMatrix_one_neg_one G R, linearCombMatrix_one_neg_one _ R, one_mul, one_mul] at h
  rw [h, show ((1 : R) ^ 2 - (-1 : R) ^ 2) * (principalSubmatrix (G.lapMatrix R) {u, v}).det = 0
    by ring, add_zero]; congr 1; congr 1
  exact Finset.sum_congr rfl fun C _ ↦ by rw [neg_one_pow_mul_self_appl, one_mul]

/-- **Signless Laplacian determinant vertex-expansion equality**: expresses
`(G.signlessLapMatrix R).det` along vertex `v`. -/
theorem det_signlessLapMatrix_expand_vertex (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.signlessLapMatrix R).det =
      (G.degree v : R) * (principalSubmatrix (G.signlessLapMatrix R) {v}).det -
      ∑ u ∈ G.neighborFinset v, (principalSubmatrix (G.signlessLapMatrix R) {u, v}).det -
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C), (-1 : R) ^ C.length *
        (principalSubmatrix (G.signlessLapMatrix R) (simpleCycleVerts C)).det := by
  rw [← linearCombMatrix_one_one G R, det_linearCombMatrix_expand_vertex G (1 : R) 1 v]
  simp only [one_mul, one_pow, mul_one]

/-- **Signless Laplacian determinant edge-deletion equality**: expresses
`(G.signlessLapMatrix R).det` along an edge `huv : G.Adj u v`. -/
theorem det_signlessLapMatrix_deleteEdge {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) :
    (G.signlessLapMatrix R).det = ((G.deleteEdges {s(u, v)}).signlessLapMatrix R).det +
      (principalSubmatrix ((G.deleteEdges {s(u, v)}).signlessLapMatrix R) {v}).det +
      (principalSubmatrix ((G.deleteEdges {s(u, v)}).signlessLapMatrix R) {u}).det -
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges), (-1 : R) ^ C.length *
        (principalSubmatrix (G.signlessLapMatrix R) (simpleCycleVerts C)).det := by
  have h := det_linearCombMatrix_deleteEdge (R := R) (1 : R) 1 huv
  rw [linearCombMatrix_one_one G R, linearCombMatrix_one_one _ R, one_mul, one_mul] at h
  rw [h]; norm_num

/-- **Adjacency determinant vertex-expansion equality**: expresses `(G.adjMatrix R).det` along
vertex `v` via induced subgraphs `G.induce {w : V | w ∉ S}`. -/
theorem det_adjMatrix_expand_vertex (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.adjMatrix R).det = -∑ u ∈ G.neighborFinset v,
        ((G.induce {w : V | w ∉ ({u, v} : Finset V)}).adjMatrix R).det -
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C), (-1 : R) ^ C.length *
        ((G.induce {w : V | w ∉ simpleCycleVerts C}).adjMatrix R).det := by
  have h := det_linearCombMatrix_expand_vertex G (0 : R) 1 v
  rw [linearCombMatrix_zero_one G R] at h; rw [h]
  simp only [zero_mul, one_pow, mul_one, one_mul, zero_sub, det_principalSubmatrix_adjMatrix]

/-- **Adjacency determinant edge-deletion equality**: expresses `(G.adjMatrix R).det` along an
edge `huv : G.Adj u v` via `G.deleteEdges {s(u, v)}` and induced subgraphs. -/
theorem det_adjMatrix_deleteEdge {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) :
    (G.adjMatrix R).det = ((G.deleteEdges {s(u, v)}).adjMatrix R).det -
      ((G.induce {w : V | w ∉ ({u, v} : Finset V)}).adjMatrix R).det -
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges), (-1 : R) ^ C.length *
        ((G.induce {w : V | w ∉ simpleCycleVerts C}).adjMatrix R).det := by
  have h := det_linearCombMatrix_deleteEdge (R := R) (0 : R) 1 huv
  rw [linearCombMatrix_zero_one G R, linearCombMatrix_zero_one _ R] at h; rw [h]
  simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    one_pow, zero_sub, neg_mul, mul_one, one_mul, ← sub_eq_add_neg,
    det_principalSubmatrix_adjMatrix]

/-- **$A_\alpha$ determinant vertex-expansion equality**: expresses `(aAlphaMatrix G α).det`
along vertex `v`. -/
theorem det_aAlphaMatrix_expand_vertex (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) (v : V) :
    (aAlphaMatrix G α).det = (α * G.degree v) * (principalSubmatrix (aAlphaMatrix G α) {v}).det -
      (1 - α) ^ 2 * ∑ u ∈ G.neighborFinset v, (principalSubmatrix (aAlphaMatrix G α) {u, v}).det -
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        (-1 : R) ^ C.length * (1 - α) ^ C.length *
          (principalSubmatrix (aAlphaMatrix G α) (simpleCycleVerts C)).det :=
  (aAlphaMatrix_def G α).symm ▸ det_linearCombMatrix_expand_vertex G α (1 - α) v

/-- **$A_\alpha$ determinant edge-deletion equality**: expresses `(aAlphaMatrix G α).det` along
an edge `huv : G.Adj u v`. -/
theorem det_aAlphaMatrix_deleteEdge {G : SimpleGraph V} [DecidableRel G.Adj] (α : R) {u v : V}
    (huv : G.Adj u v) :
    (aAlphaMatrix G α).det = (aAlphaMatrix (G.deleteEdges {s(u, v)}) α).det +
      α * (principalSubmatrix (aAlphaMatrix (G.deleteEdges {s(u, v)}) α) {v}).det +
      α * (principalSubmatrix (aAlphaMatrix (G.deleteEdges {s(u, v)}) α) {u}).det +
      (2 * α - 1) * (principalSubmatrix (aAlphaMatrix G α) {u, v}).det -
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
        (-1 : R) ^ C.length * (1 - α) ^ C.length *
          (principalSubmatrix (aAlphaMatrix G α) (simpleCycleVerts C)).det := by
  have h := det_linearCombMatrix_deleteEdge (R := R) α (1 - α) huv
  simp only [← aAlphaMatrix_def] at h
  rwa [show α ^ 2 - (1 - α) ^ 2 = 2 * α - 1 by ring] at h

/-- **Signless Laplacian permanent vertex-expansion equality**: expresses
`(G.signlessLapMatrix R).permanent` along vertex `v`. -/
theorem permanent_signlessLapMatrix_expand_vertex (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    (G.signlessLapMatrix R).permanent =
      (G.degree v : R) * (principalSubmatrix (G.signlessLapMatrix R) {v}).permanent +
      ∑ u ∈ G.neighborFinset v, (principalSubmatrix (G.signlessLapMatrix R) {u, v}).permanent +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        (principalSubmatrix (G.signlessLapMatrix R) (simpleCycleVerts C)).permanent := by
  rw [← linearCombMatrix_one_one G R, permanent_linearCombMatrix_expand_vertex G (1 : R) 1 v]
  simp only [one_mul, one_pow]

/-- **Signless Laplacian permanent edge-deletion equality**: expresses
`(G.signlessLapMatrix R).permanent` along an edge `huv : G.Adj u v`. -/
theorem permanent_signlessLapMatrix_deleteEdge {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) :
    (G.signlessLapMatrix R).permanent = ((G.deleteEdges {s(u, v)}).signlessLapMatrix R).permanent +
      (principalSubmatrix ((G.deleteEdges {s(u, v)}).signlessLapMatrix R) {v}).permanent +
      (principalSubmatrix ((G.deleteEdges {s(u, v)}).signlessLapMatrix R) {u}).permanent +
      2 * (principalSubmatrix (G.signlessLapMatrix R) {u, v}).permanent +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
        (principalSubmatrix (G.signlessLapMatrix R) (simpleCycleVerts C)).permanent := by
  have h := permanent_linearCombMatrix_deleteEdge (R := R) (1 : R) 1 huv
  rw [linearCombMatrix_one_one G R, linearCombMatrix_one_one _ R, one_mul, one_mul] at h
  rw [h]; norm_num

/-- **Adjacency permanent vertex-expansion equality**: expresses `(G.adjMatrix R).permanent`
along vertex `v` via induced subgraphs `G.induce {w : V | w ∉ S}`. -/
theorem permanent_adjMatrix_expand_vertex (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.adjMatrix R).permanent = ∑ u ∈ G.neighborFinset v,
        ((G.induce {w : V | w ∉ ({u, v} : Finset V)}).adjMatrix R).permanent +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        ((G.induce {w : V | w ∉ simpleCycleVerts C}).adjMatrix R).permanent := by
  have h := permanent_linearCombMatrix_expand_vertex G (0 : R) 1 v
  rw [linearCombMatrix_zero_one G R] at h; rw [h]
  simp only [zero_mul, one_pow, one_mul, zero_add, permanent_principalSubmatrix_adjMatrix]

/-- **Adjacency permanent edge-deletion equality**: expresses `(G.adjMatrix R).permanent` along
an edge `huv : G.Adj u v` via `G.deleteEdges {s(u, v)}` and induced subgraphs. -/
theorem permanent_adjMatrix_deleteEdge {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) :
    (G.adjMatrix R).permanent = ((G.deleteEdges {s(u, v)}).adjMatrix R).permanent +
      ((G.induce {w : V | w ∉ ({u, v} : Finset V)}).adjMatrix R).permanent +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
        ((G.induce {w : V | w ∉ simpleCycleVerts C}).adjMatrix R).permanent := by
  have h := permanent_linearCombMatrix_deleteEdge (R := R) (0 : R) 1 huv
  rw [linearCombMatrix_zero_one G R, linearCombMatrix_zero_one _ R] at h; rw [h]
  simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    one_pow, one_mul, zero_add, permanent_principalSubmatrix_adjMatrix]

/-- **$A_\alpha$ permanent vertex-expansion equality**: expresses `(aAlphaMatrix G α).permanent`
along vertex `v`. -/
theorem permanent_aAlphaMatrix_expand_vertex (G : SimpleGraph V) [DecidableRel G.Adj] (α : R)
    (v : V) :
    (aAlphaMatrix G α).permanent =
      (α * G.degree v) * (principalSubmatrix (aAlphaMatrix G α) {v}).permanent +
      (1 - α) ^ 2 * ∑ u ∈ G.neighborFinset v,
        (principalSubmatrix (aAlphaMatrix G α) {u, v}).permanent +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C), (1 - α) ^ C.length *
        (principalSubmatrix (aAlphaMatrix G α) (simpleCycleVerts C)).permanent :=
  (aAlphaMatrix_def G α).symm ▸ permanent_linearCombMatrix_expand_vertex G α (1 - α) v

/-- **$A_\alpha$ permanent edge-deletion equality**: expresses `(aAlphaMatrix G α).permanent`
along an edge `huv : G.Adj u v`, with the corrected `(2 * α ^ 2 - 2 * α + 1)` coefficient. -/
theorem permanent_aAlphaMatrix_deleteEdge {G : SimpleGraph V} [DecidableRel G.Adj] (α : R)
    {u v : V} (huv : G.Adj u v) :
    (aAlphaMatrix G α).permanent = (aAlphaMatrix (G.deleteEdges {s(u, v)}) α).permanent +
      α * (principalSubmatrix (aAlphaMatrix (G.deleteEdges {s(u, v)}) α) {v}).permanent +
      α * (principalSubmatrix (aAlphaMatrix (G.deleteEdges {s(u, v)}) α) {u}).permanent +
      (2 * α ^ 2 - 2 * α + 1) * (principalSubmatrix (aAlphaMatrix G α) {u, v}).permanent +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges), (1 - α) ^ C.length *
        (principalSubmatrix (aAlphaMatrix G α) (simpleCycleVerts C)).permanent := by
  have h := permanent_linearCombMatrix_deleteEdge (R := R) α (1 - α) huv
  simp only [← aAlphaMatrix_def] at h
  rwa [show α ^ 2 + (1 - α) ^ 2 = 2 * α ^ 2 - 2 * α + 1 by ring] at h

end DeterminantAndPermanentSpecializations

section SecondImmanantAndTreeWitness

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]

/-- **Laplacian second-immanant vertex-expansion equality**: expresses
`hookImmanant 2 (G.lapMatrix R)` along vertex `v` in terms of principal determinants. -/
theorem hookImmanant_two_lapMatrix_expand_vertex (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    hookImmanant 2 (G.lapMatrix R) = ∑ w ∈ Finset.univ.erase v,
        (G.degree w : R) * (principalSubmatrix (G.lapMatrix R) {w}).det +
      ∑ u ∈ G.neighborFinset v, (principalSubmatrix (G.lapMatrix R) {u, v}).det +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        (principalSubmatrix (G.lapMatrix R) (simpleCycleVerts C)).det := by
  rw [← linearCombMatrix_one_neg_one G R,
    hookImmanant_two_linearCombMatrix_expand_vertex G (1 : R) (-1) v]
  simp only [one_mul, neg_one_sq]; congr 1; congr 1
  exact Finset.sum_congr rfl fun C _ ↦ by rw [neg_one_pow_mul_self_appl, one_mul]

/-- **Signless Laplacian second-immanant vertex-expansion equality**: expresses
`hookImmanant 2 (G.signlessLapMatrix R)` along vertex `v` in terms of principal determinants. -/
theorem hookImmanant_two_signlessLapMatrix_expand_vertex (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    hookImmanant 2 (G.signlessLapMatrix R) = ∑ w ∈ Finset.univ.erase v,
        (G.degree w : R) * (principalSubmatrix (G.signlessLapMatrix R) {w}).det +
      ∑ u ∈ G.neighborFinset v, (principalSubmatrix (G.signlessLapMatrix R) {u, v}).det +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C), (-1 : R) ^ C.length *
        (principalSubmatrix (G.signlessLapMatrix R) (simpleCycleVerts C)).det := by
  rw [← linearCombMatrix_one_one G R,
    hookImmanant_two_linearCombMatrix_expand_vertex G (1 : R) 1 v]
  simp only [one_mul, one_pow, mul_one]

/-- **Adjacency second-immanant vertex-expansion equality**: expresses
`hookImmanant 2 (G.adjMatrix R)` along vertex `v` via induced subgraphs. -/
theorem hookImmanant_two_adjMatrix_expand_vertex (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    hookImmanant 2 (G.adjMatrix R) = ∑ u ∈ G.neighborFinset v,
        ((G.induce {w : V | w ∉ ({u, v} : Finset V)}).adjMatrix R).det +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C), (-1 : R) ^ C.length *
        ((G.induce {w : V | w ∉ simpleCycleVerts C}).adjMatrix R).det := by
  have h := hookImmanant_two_linearCombMatrix_expand_vertex G (0 : R) 1 v
  rw [linearCombMatrix_zero_one G R] at h; rw [h]
  simp only [zero_mul, Finset.sum_const_zero, one_pow, mul_one, one_mul, zero_add,
    det_principalSubmatrix_adjMatrix]

/-- **$A_\alpha$ second-immanant vertex-expansion equality**: expresses
`hookImmanant 2 (aAlphaMatrix G α)` along vertex `v` in terms of principal determinants. -/
theorem hookImmanant_two_aAlphaMatrix_expand_vertex (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : R) (v : V) :
    hookImmanant 2 (aAlphaMatrix G α) = ∑ w ∈ Finset.univ.erase v,
        (α * G.degree w) * (principalSubmatrix (aAlphaMatrix G α) {w}).det +
      (1 - α) ^ 2 * ∑ u ∈ G.neighborFinset v, (principalSubmatrix (aAlphaMatrix G α) {u, v}).det +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        (-1 : R) ^ C.length * (1 - α) ^ C.length *
          (principalSubmatrix (aAlphaMatrix G α) (simpleCycleVerts C)).det :=
  (aAlphaMatrix_def G α).symm ▸ hookImmanant_two_linearCombMatrix_expand_vertex G α (1 - α) v

/-- Concrete tree non-vacuity witness on `pathGraph 3`: `pathGraph 3` is a tree containing the
edge `0–1`, simultaneously instantiating both the tree hook-immanantal polynomial and tree
hook-immanant edge-deletion recursions over arbitrary commutative rings. -/
theorem exists_pathGraph_three_tree_witness :
    ∃ u v : Fin 3, (pathGraph 3).IsTree ∧ (pathGraph 3).Adj u v ∧
      (∀ {R : Type*} [CommRing R] (β γ : R) (k : ℤ),
        hookImmanantPoly k (linearCombMatrix (pathGraph 3) β γ) =
          hookImmanantPoly k (linearCombMatrix ((pathGraph 3).deleteEdges {s(u, v)}) β γ) -
          Polynomial.C β * (hookImmanantPoly k (principalSubmatrix
              (linearCombMatrix ((pathGraph 3).deleteEdges {s(u, v)}) β γ) {v}) +
            hookImmanantPoly (k - 1) (principalSubmatrix
              (linearCombMatrix ((pathGraph 3).deleteEdges {s(u, v)}) β γ) {v})) -
          Polynomial.C β * (hookImmanantPoly k (principalSubmatrix
              (linearCombMatrix ((pathGraph 3).deleteEdges {s(u, v)}) β γ) {u}) +
            hookImmanantPoly (k - 1) (principalSubmatrix
              (linearCombMatrix ((pathGraph 3).deleteEdges {s(u, v)}) β γ) {u})) +
          (Polynomial.C (β ^ 2 - γ ^ 2) * hookImmanantPoly k
              (principalSubmatrix (linearCombMatrix (pathGraph 3) β γ) {u, v}) +
            Polynomial.C (2 * β ^ 2) * hookImmanantPoly (k - 1)
              (principalSubmatrix (linearCombMatrix (pathGraph 3) β γ) {u, v}) +
            Polynomial.C (β ^ 2 + γ ^ 2) * hookImmanantPoly (k - 2)
              (principalSubmatrix (linearCombMatrix (pathGraph 3) β γ) {u, v}))) ∧
      (∀ {R : Type*} [CommRing R] (β γ : R) (k : ℤ),
        hookImmanant k (linearCombMatrix (pathGraph 3) β γ) =
          hookImmanant k (linearCombMatrix ((pathGraph 3).deleteEdges {s(u, v)}) β γ) +
          β * (hookImmanant k (principalSubmatrix
              (linearCombMatrix ((pathGraph 3).deleteEdges {s(u, v)}) β γ) {v}) +
            hookImmanant (k - 1) (principalSubmatrix
              (linearCombMatrix ((pathGraph 3).deleteEdges {s(u, v)}) β γ) {v})) +
          β * (hookImmanant k (principalSubmatrix
              (linearCombMatrix ((pathGraph 3).deleteEdges {s(u, v)}) β γ) {u}) +
            hookImmanant (k - 1) (principalSubmatrix
              (linearCombMatrix ((pathGraph 3).deleteEdges {s(u, v)}) β γ) {u})) +
          ((β ^ 2 - γ ^ 2) * hookImmanant k
              (principalSubmatrix (linearCombMatrix (pathGraph 3) β γ) {u, v}) +
            (2 * β ^ 2) * hookImmanant (k - 1)
              (principalSubmatrix (linearCombMatrix (pathGraph 3) β γ) {u, v}) +
            (β ^ 2 + γ ^ 2) * hookImmanant (k - 2)
              (principalSubmatrix (linearCombMatrix (pathGraph 3) β γ) {u, v}))) := by
  have htree : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by decide)
  have hadj : (pathGraph 3).Adj (0 : Fin 3) 1 := by decide
  refine ⟨0, 1, htree, hadj,
    fun β γ k ↦ hookImmanantPoly_linearCombMatrix_tree_deleteEdge (pathGraph 3) htree β γ hadj k,
    fun β γ k ↦ hookImmanant_linearCombMatrix_tree_deleteEdge (pathGraph 3) htree β γ hadj k⟩

end SecondImmanantAndTreeWitness

end Papers.arxiv_2508_17743
