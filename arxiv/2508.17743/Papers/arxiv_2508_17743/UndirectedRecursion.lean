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

public import Papers.arxiv_2508_17743.PermExpansion
public import Papers.arxiv_2508_17743.UndirectedCycles

import Mathlib.Tactic.Ring

/-!
# Undirected Graph Hook Immanantal Polynomial Recursions

This module establishes the principal-submatrix vertex expansion, full-graph vertex expansion, and
single-edge-deletion recursive equalities for hook immanantal polynomials `hookImmanantPoly` of
the linear combination matrix $H(G) = \beta D(G) + \gamma A(G)$ of a finite simple graph $G$ over
an arbitrary commutative ring $R$, together with their specializations to trees.

## Main declarations

- **Principal-submatrix vertex expansion**:
  `hookImmanantPoly_principalSubmatrix_linearCombMatrix_eq` and
  `hookImmanantPoly_principalSubmatrix_subgraph_linearCombMatrix`.
- **Full-graph vertex and single-edge-deletion polynomial recursions**:
  `hookImmanantPoly_linearCombMatrix_expand_vertex` and
  `hookImmanantPoly_linearCombMatrix_deleteEdge`.
- **Tree specializations**:
  `hookImmanantPoly_linearCombMatrix_tree_expand_vertex` and
  `hookImmanantPoly_linearCombMatrix_tree_deleteEdge`.

## Source correspondence

Corresponds to the undirected polynomial recursions of `arXiv:2508.17743v1` under standard Lean
axioms:
- Section 2 (`\label{cla3.1}`, lines 563–572, proof lines 574–595):
  `hookImmanantPoly_principalSubmatrix_linearCombMatrix_eq` and
  `hookImmanantPoly_principalSubmatrix_subgraph_linearCombMatrix`.
- Section 1 & Section 2 (`\label{thm1.1}`, lines 267–284, proof lines 446–621):
  `hookImmanantPoly_linearCombMatrix_expand_vertex` and
  `hookImmanantPoly_linearCombMatrix_deleteEdge`.
- Section 1 (unlabeled tree corollary, lines 286–301):
  `hookImmanantPoly_linearCombMatrix_tree_expand_vertex` and
  `hookImmanantPoly_linearCombMatrix_tree_deleteEdge`.

## Formalization Notes

In `arXiv:2508.17743v1` Section 2 (`\label{cla3.1}`, lines 568–569), the summation subscripts
print $u \notin V(H)$ and $V(C) \cap V(H) = \emptyset$ as typographical slips for $u \notin V(R)$
and $V(C) \cap V(R) = \emptyset$ (as confirmed by the proof in `\label{equ3.1}` and its
application to $V(R) = \{u\}$ in `\label{equ3.9}`–`\label{equ3.10}`). Note also that
$v \notin V(R)$ automatically implies that $R$ is a proper subgraph of $G$. For the $0 \times 0$
Hamiltonian-cycle principal-submatrix boundary behavior of the literal zero-extension stipulation
in Section 1 (line 233), see `Papers.arxiv_2508_17743.UndirectedImmanant`.
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2508_17743

open SimpleGraph

section Helpers

private theorem neg_one_pow_mul_sub_one {R : Type*} [CommRing R] {l : ℕ} (hl : 1 ≤ l) :
    (-1 : R) ^ l * (-1 : R) ^ (l - 1) = -1 := by
  rw [← pow_add, show l + (l - 1) = 2 * (l - 1) + 1 by omega, pow_succ, pow_mul]
  simp

private theorem prod_neg_C_linearCombMatrix_cycle {V R : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [CommRing R] (β γ : R) (c : Equiv.Perm V)
    (hadj : ∀ i ∈ c.support, G.Adj i (c i)) :
    ∏ i ∈ c.support, (-Polynomial.C ((linearCombMatrix G β γ) i (c i))) =
      (-1 : R[X]) ^ c.support.card * Polynomial.C (γ ^ c.support.card) := by
  have hterm : ∀ i ∈ c.support,
      -Polynomial.C ((linearCombMatrix G β γ) i (c i)) = (-1 : R[X]) * Polynomial.C γ := by
    intro i hi
    have hne : i ≠ c i := (Equiv.Perm.mem_support.mp hi).symm
    have hi_adj : G.Adj i (c i) := hadj i hi
    rw [linearCombMatrix_apply_ne G β γ hne, ite_eq_left_iff.mpr fun h ↦ (h hi_adj).elim]
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, mul_pow, ← map_pow]

private theorem hookImmanantPoly_principalSubmatrix_linearCombMatrix_sub_single
    {V R : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [CommRing R] (β γ : R) {S : Finset V} {u v : V} (hv : v ∈ S) (hu : u ∉ S)
    (huv : G.Adj u v) (m : ℤ) :
    hookImmanantPoly m (principalSubmatrix (linearCombMatrix G β γ) S) =
      hookImmanantPoly m
          (principalSubmatrix (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ) S) -
        Polynomial.C β *
          (hookImmanantPoly (m - 1)
              (principalSubmatrix (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ)
                (insert u S)) +
            hookImmanantPoly m
              (principalSubmatrix (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ)
                (insert u S))) := by
  rw [principalSubmatrix_linearCombMatrix_eq_deleteEdges_add_single β γ hv hu huv,
    hookImmanantPoly_add_single,
    hookImmanantPoly_principalSubmatrix_insert,
    hookImmanantPoly_principalSubmatrix_insert]

private theorem hookImmanantPoly_principalSubmatrix_linearCombMatrix_sub_single_orig
    {V R : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [CommRing R] (β γ : R) {S : Finset V} {u v : V} (hv : v ∈ S) (hu : u ∉ S)
    (huv : G.Adj u v) (m : ℤ) :
    hookImmanantPoly m (principalSubmatrix (linearCombMatrix G β γ) S) =
      hookImmanantPoly m
          (principalSubmatrix (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ) S) -
        Polynomial.C β *
          (hookImmanantPoly (m - 1)
              (principalSubmatrix (linearCombMatrix G β γ) (insert u S)) +
            hookImmanantPoly m
              (principalSubmatrix (linearCombMatrix G β γ) (insert u S))) := by
  rw [hookImmanantPoly_principalSubmatrix_linearCombMatrix_sub_single β γ hv hu huv m,
    principalSubmatrix_linearCombMatrix_deleteEdges_of_subset G β γ
      (Finset.mem_insert_self u S) (Finset.mem_insert_of_mem hv)]

private theorem neighborFinset_deleteEdges_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    u ∉ (G.deleteEdges {s(u, v)}).neighborFinset v ∧
      G.neighborFinset v = insert u ((G.deleteEdges {s(u, v)}).neighborFinset v) := by
  have hnot : u ∉ (G.deleteEdges {s(u, v)}).neighborFinset v := by
    rw [mem_neighborFinset, deleteEdges_adj]
    intro ⟨_, hne⟩
    exact hne (by simp [Sym2.eq_swap])
  refine ⟨hnot, ?_⟩
  ext w
  simp only [mem_neighborFinset, Finset.mem_insert, deleteEdges_adj, Set.mem_singleton_iff]
  constructor
  · intro hvw
    by_cases hwu : w = u
    · exact Or.inl hwu
    · refine Or.inr ⟨hvw, fun heq ↦ ?_⟩
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact huv.ne h1.symm
      · exact hwu h2
  · rintro (rfl | ⟨hvw, _⟩)
    · exact huv.symm
    · exact hvw

private theorem degree_eq_deleteEdges_singleton_add_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : Type*} [CommRing R] {u v : V}
    (huv : G.Adj u v) :
    (G.degree v : R) = ((G.deleteEdges {s(u, v)}).degree v : R) + 1 := by
  rw [← degree_deleteEdges_singleton_right huv, Nat.cast_add, Nat.cast_one]

end Helpers

section Claim31

/-- **Principal-submatrix vertex expansion** for `linearCombMatrix G β γ`: expands
`hookImmanantPoly k (principalSubmatrix (linearCombMatrix G β γ) S)` at any vertex `v ∉ S` into
the deleted-vertex minor `insert v S`, adjacent `2`-cycle minors `insert u (insert v S)` for
`u ∈ G.neighborFinset v` with `u ∉ S`, and simple-cycle minors `S ∪ simpleCycleVerts C` for
unoriented simple cycles `C` of `G` through `v` disjoint from `S`. -/
theorem hookImmanantPoly_principalSubmatrix_linearCombMatrix_eq
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {R : Type*} [CommRing R] (β γ : R) (S : Finset V) {v : V} (hv : v ∉ S) (k : ℤ) :
    hookImmanantPoly k (principalSubmatrix (linearCombMatrix G β γ) S) =
      (Polynomial.X - Polynomial.C (β * G.degree v)) *
        (hookImmanantPoly (k - 1)
            (principalSubmatrix (linearCombMatrix G β γ) (insert v S)) +
          hookImmanantPoly k
            (principalSubmatrix (linearCombMatrix G β γ) (insert v S))) +
      Polynomial.C (γ ^ 2) * ∑ u ∈ (G.neighborFinset v).filter (fun u ↦ u ∉ S),
        (hookImmanantPoly (k - 2)
            (principalSubmatrix (linearCombMatrix G β γ) (insert u (insert v S))) -
          hookImmanantPoly k
            (principalSubmatrix (linearCombMatrix G β γ) (insert u (insert v S)))) +
      2 * ∑ C ∈ G.allSimpleCycles.filter
          (fun C ↦ v ∈ simpleCycleVerts C ∧ Disjoint (simpleCycleVerts C) S),
        Polynomial.C (γ ^ C.length) *
          ((-1 : R[X]) ^ C.length *
              hookImmanantPoly (k - C.length)
                (principalSubmatrix (linearCombMatrix G β γ) (S ∪ simpleCycleVerts C)) -
            hookImmanantPoly k
              (principalSubmatrix (linearCombMatrix G β γ) (S ∪ simpleCycleVerts C))) := by
  let H := linearCombMatrix G β γ
  have hdiag : H v v = β * G.degree v := linearCombMatrix_apply_eq G β γ v
  rw [hookImmanantPoly_principalSubmatrix_expand_vertex_split_two H S hv k, hdiag]
  congr 1
  · congr 1
    have hnb_sub : (G.neighborFinset v).filter (fun u ↦ u ∉ S) ⊆
        Finset.univ.filter (fun u : V ↦ u ≠ v ∧ u ∉ S) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hu_nb, huS⟩
      have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu_nb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.ne.symm, huS⟩
    rw [← Finset.sum_subset hnb_sub, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      rcases Finset.mem_filter.mp hu with ⟨hu_nb, _⟩
      have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu_nb
      have hadj' : G.Adj u v := hadj.symm
      dsimp only [H]
      rw [linearCombMatrix_apply_ne G β γ hadj.ne,
        linearCombMatrix_apply_ne G β γ hadj'.ne,
        ite_eq_left_iff.mpr fun h ↦ (h hadj).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hadj').elim, ← sq]
    · intro u hu hnot
      rcases (Finset.mem_filter.mp hu).2 with ⟨huv, huS⟩
      have hnadj : ¬ G.Adj v u := fun hadj ↦
        hnot (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v u).mpr hadj, huS⟩)
      dsimp only [H]
      rw [linearCombMatrix_apply_ne G β γ huv.symm,
        ite_eq_right_iff.mpr fun h ↦ (hnadj h).elim, zero_mul, map_zero, zero_mul]
  · classical
    rw [Finset.filter_congr_decidable]
    have hcyc_sub : permCyclesThrough G v S ⊆
        Finset.univ.filter (fun c : Equiv.Perm V ↦
          c.IsCycle ∧ 3 ≤ c.support.card ∧ v ∈ c.support ∧ Disjoint c.support S) := by
      intro c hc
      rcases (mem_permCyclesThrough_iff G v S c).mp hc with ⟨hcyc, hcard, hv_c, hS_c, _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcyc, hcard, hv_c, hS_c⟩
    rw [← Finset.sum_subset hcyc_sub]
    · let f : Finset V → ℕ → R[X] := fun T l ↦
        Polynomial.C (γ ^ l) *
          ((-1 : R[X]) ^ l *
              hookImmanantPoly (k - l) (principalSubmatrix H (S ∪ T)) -
            hookImmanantPoly k (principalSubmatrix H (S ∪ T)))
      have hcongr :
          ∑ c ∈ permCyclesThrough G v S,
              (∏ i ∈ c.support, (-Polynomial.C (H i (c i)))) *
                (hookImmanantPoly (k - c.support.card)
                    (principalSubmatrix H (S ∪ c.support)) +
                  (-1 : R[X]) ^ (c.support.card - 1) *
                    hookImmanantPoly k (principalSubmatrix H (S ∪ c.support))) =
            ∑ c ∈ permCyclesThrough G v S, f c.support c.support.card := by
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        rcases (mem_permCyclesThrough_iff G v S c).mp hc with ⟨_, hcard, _, _, hadj⟩
        dsimp only [H]
        rw [prod_neg_C_linearCombMatrix_cycle G β γ c hadj]
        have hsign : (-1 : R[X]) ^ c.support.card * (-1 : R[X]) ^ (c.support.card - 1) = -1 :=
          neg_one_pow_mul_sub_one (by omega)
        dsimp only [f]
        calc ((-1 : R[X]) ^ c.support.card * Polynomial.C (γ ^ c.support.card)) *
              (hookImmanantPoly (k - c.support.card)
                  (principalSubmatrix H (S ∪ c.support)) +
                (-1 : R[X]) ^ (c.support.card - 1) *
                  hookImmanantPoly k (principalSubmatrix H (S ∪ c.support)))
            = Polynomial.C (γ ^ c.support.card) *
                ((-1 : R[X]) ^ c.support.card *
                    hookImmanantPoly (k - c.support.card)
                      (principalSubmatrix H (S ∪ c.support)) +
                  ((-1 : R[X]) ^ c.support.card * (-1 : R[X]) ^ (c.support.card - 1)) *
                    hookImmanantPoly k (principalSubmatrix H (S ∪ c.support))) := by
              ring
          _ = Polynomial.C (γ ^ c.support.card) *
                ((-1 : R[X]) ^ c.support.card *
                    hookImmanantPoly (k - c.support.card)
                      (principalSubmatrix H (S ∪ c.support)) -
                  hookImmanantPoly k (principalSubmatrix H (S ∪ c.support))) := by
              rw [hsign]; ring
      rw [hcongr, sum_permCyclesThrough_eq_two_mul_sum_simpleCycles G v S f, nsmul_eq_mul,
        Nat.cast_ofNat]
    · intro c hc hnot
      rcases (Finset.mem_filter.mp hc).2 with ⟨hcyc, hcard, hv_c, hS_c⟩
      have hnadj : ¬ ∀ x ∈ c.support, G.Adj x (c x) := fun hadj ↦
        hnot ((mem_permCyclesThrough_iff G v S c).mpr ⟨hcyc, hcard, hv_c, hS_c, hadj⟩)
      push Not at hnadj
      obtain ⟨i, hi_mem, hi_nadj⟩ := hnadj
      have hne : i ≠ c i := (Equiv.Perm.mem_support.mp hi_mem).symm
      have hi_zero : -Polynomial.C (H i (c i)) = 0 := by
        simp [H, linearCombMatrix_apply_ne G β γ hne, hi_nadj]
      rw [Finset.prod_eq_zero hi_mem hi_zero, zero_mul]

/-- Subgraph formulation of `hookImmanantPoly_principalSubmatrix_linearCombMatrix_eq` for the
finite vertex set `R.verts.toFinset` of any subgraph `R : G.Subgraph` omitting `v` (which in
particular forces `R` to be a proper subgraph of `G`). -/
theorem hookImmanantPoly_principalSubmatrix_subgraph_linearCombMatrix
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {K : Type*} [CommRing K] (β γ : K) (R : G.Subgraph) [Fintype R.verts]
    {v : V} (hv : v ∉ R.verts) (k : ℤ) :
    hookImmanantPoly k (principalSubmatrix (linearCombMatrix G β γ) R.verts.toFinset) =
      (Polynomial.X - Polynomial.C (β * G.degree v)) *
        (hookImmanantPoly (k - 1)
            (principalSubmatrix (linearCombMatrix G β γ) (insert v R.verts.toFinset)) +
          hookImmanantPoly k
            (principalSubmatrix (linearCombMatrix G β γ) (insert v R.verts.toFinset))) +
      Polynomial.C (γ ^ 2) * ∑ u ∈ (G.neighborFinset v).filter (fun u ↦ u ∉ R.verts.toFinset),
        (hookImmanantPoly (k - 2)
            (principalSubmatrix (linearCombMatrix G β γ)
              (insert u (insert v R.verts.toFinset))) -
          hookImmanantPoly k
            (principalSubmatrix (linearCombMatrix G β γ)
              (insert u (insert v R.verts.toFinset)))) +
      2 * ∑ C ∈ G.allSimpleCycles.filter
          (fun C ↦ v ∈ simpleCycleVerts C ∧ Disjoint (simpleCycleVerts C) R.verts.toFinset),
        Polynomial.C (γ ^ C.length) *
          ((-1 : K[X]) ^ C.length *
              hookImmanantPoly (k - C.length)
                (principalSubmatrix (linearCombMatrix G β γ)
                  (R.verts.toFinset ∪ simpleCycleVerts C)) -
            hookImmanantPoly k
              (principalSubmatrix (linearCombMatrix G β γ)
                (R.verts.toFinset ∪ simpleCycleVerts C))) :=
  hookImmanantPoly_principalSubmatrix_linearCombMatrix_eq G β γ R.verts.toFinset
    (fun h ↦ hv (Set.mem_toFinset.mp h)) k

end Claim31

section PolynomialRecursions

/-- **Vertex expansion for hook immanantal polynomials** of `linearCombMatrix G β γ`: expresses
`hookImmanantPoly k (linearCombMatrix G β γ)` in terms of the vertex-deleted minors at `v`, the
edge-endpoint minors `{u, v}` for `u ∈ G.neighborFinset v`, and unoriented simple cycles passing
through `v`. -/
theorem hookImmanantPoly_linearCombMatrix_expand_vertex
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {R : Type*} [CommRing R] (β γ : R) (v : V) (k : ℤ) :
    hookImmanantPoly k (linearCombMatrix G β γ) =
      (Polynomial.X - Polynomial.C (β * G.degree v)) *
        (hookImmanantPoly (k - 1) (principalSubmatrix (linearCombMatrix G β γ) {v}) +
          hookImmanantPoly k (principalSubmatrix (linearCombMatrix G β γ) {v})) +
      Polynomial.C (γ ^ 2) * ∑ u ∈ G.neighborFinset v,
        (hookImmanantPoly (k - 2) (principalSubmatrix (linearCombMatrix G β γ) {u, v}) -
          hookImmanantPoly k (principalSubmatrix (linearCombMatrix G β γ) {u, v})) +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
        Polynomial.C (γ ^ C.length) *
          ((-1 : R[X]) ^ C.length *
              hookImmanantPoly (k - C.length)
                (principalSubmatrix (linearCombMatrix G β γ) (simpleCycleVerts C)) -
            hookImmanantPoly k
              (principalSubmatrix (linearCombMatrix G β γ) (simpleCycleVerts C))) := by
  have h := hookImmanantPoly_principalSubmatrix_linearCombMatrix_eq G β γ ∅
    (Finset.notMem_empty v) k
  rw [hookImmanantPoly_principalSubmatrix_empty,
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

/-- **Single-edge-deletion equality for hook immanantal polynomials** of `linearCombMatrix G β γ`:
relates `hookImmanantPoly k (linearCombMatrix G β γ)` along an edge `huv : G.Adj u v` to
`G.deleteEdges {s(u, v)}`, vertex-deleted minors at `u` and `v`, the `{u, v}` minor, and
unoriented simple cycles of `G` containing `s(u, v)`. -/
theorem hookImmanantPoly_linearCombMatrix_deleteEdge
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {R : Type*} [CommRing R] (β γ : R) {u v : V} (huv : G.Adj u v) (k : ℤ) :
    hookImmanantPoly k (linearCombMatrix G β γ) =
      hookImmanantPoly k (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ) -
      Polynomial.C β *
        (hookImmanantPoly k
            (principalSubmatrix (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ) {v}) +
          hookImmanantPoly (k - 1)
            (principalSubmatrix (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ) {v})) -
      Polynomial.C β *
        (hookImmanantPoly k
            (principalSubmatrix (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ) {u}) +
          hookImmanantPoly (k - 1)
            (principalSubmatrix (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ) {u})) +
      (Polynomial.C (β ^ 2 - γ ^ 2) *
          hookImmanantPoly k (principalSubmatrix (linearCombMatrix G β γ) {u, v}) +
        Polynomial.C (2 * β ^ 2) *
          hookImmanantPoly (k - 1) (principalSubmatrix (linearCombMatrix G β γ) {u, v}) +
        Polynomial.C (β ^ 2 + γ ^ 2) *
          hookImmanantPoly (k - 2) (principalSubmatrix (linearCombMatrix G β γ) {u, v})) +
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
        Polynomial.C (γ ^ C.length) *
          ((-1 : R[X]) ^ C.length *
              hookImmanantPoly (k - C.length)
                (principalSubmatrix (linearCombMatrix G β γ) (simpleCycleVerts C)) -
            hookImmanantPoly k
              (principalSubmatrix (linearCombMatrix G β γ) (simpleCycleVerts C))) := by
  let G' := G.deleteEdges {s(u, v)}
  let H := linearCombMatrix G β γ
  let H' := linearCombMatrix G' β γ
  have hne : u ≠ v := huv.ne
  have hne' : v ≠ u := hne.symm
  have hu_not_v : u ∉ ({v} : Finset V) := Finset.notMem_singleton.mpr hne
  have hv_not_u : v ∉ ({u} : Finset V) := Finset.notMem_singleton.mpr hne'
  have hv_mem_v : v ∈ ({v} : Finset V) := Finset.mem_singleton_self v
  have hG := hookImmanantPoly_linearCombMatrix_expand_vertex G β γ v k
  have hG' := hookImmanantPoly_linearCombMatrix_expand_vertex G' β γ v k
  have hG'_u_k := hookImmanantPoly_principalSubmatrix_linearCombMatrix_eq G' β γ {u} hv_not_u k
  have hG'_u_k1 :=
    hookImmanantPoly_principalSubmatrix_linearCombMatrix_eq G' β γ {u} hv_not_u (k - 1)
  have hdeg : (Polynomial.X : R[X]) - Polynomial.C (β * G.degree v) =
      ((Polynomial.X : R[X]) - Polynomial.C (β * G'.degree v)) - Polynomial.C β := by
    rw [degree_eq_deleteEdges_singleton_add_one (R := R) huv, mul_add, mul_one, map_add]
    ring
  have hv_k := hookImmanantPoly_principalSubmatrix_linearCombMatrix_sub_single_orig β γ
    hv_mem_v hu_not_v huv k
  have hv_k1 := hookImmanantPoly_principalSubmatrix_linearCombMatrix_sub_single_orig β γ
    hv_mem_v hu_not_v huv (k - 1)
  have hv_k_uv : insert u ({v} : Finset V) = {u, v} := rfl
  rw [hv_k_uv] at hv_k hv_k1
  have huv_eq : ∀ m : ℤ,
      hookImmanantPoly m (principalSubmatrix H' {u, v}) =
        hookImmanantPoly m (principalSubmatrix H {u, v}) := fun m ↦ by
    congr 1
    exact principalSubmatrix_linearCombMatrix_deleteEdges_of_subset G β γ
      (Finset.mem_insert_self u {v}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  have h_ins_vu : insert v ({u} : Finset V) = {u, v} := Finset.pair_comm v u
  have h_term1 :
      (Polynomial.X - Polynomial.C (β * G.degree v)) *
          (hookImmanantPoly (k - 1) (principalSubmatrix H {v}) +
            hookImmanantPoly k (principalSubmatrix H {v})) -
        (Polynomial.X - Polynomial.C (β * G'.degree v)) *
          (hookImmanantPoly (k - 1) (principalSubmatrix H' {v}) +
            hookImmanantPoly k (principalSubmatrix H' {v})) =
        -Polynomial.C β *
            (hookImmanantPoly k (principalSubmatrix H' {v}) +
              hookImmanantPoly (k - 1) (principalSubmatrix H' {v})) -
          Polynomial.C β *
            ((Polynomial.X - Polynomial.C (β * G'.degree v)) *
                (hookImmanantPoly (k - 1) (principalSubmatrix H' (insert v {u})) +
                  hookImmanantPoly k (principalSubmatrix H' (insert v {u}))) +
              (Polynomial.X - Polynomial.C (β * G'.degree v)) *
                (hookImmanantPoly (k - 1 - 1) (principalSubmatrix H' (insert v {u})) +
                  hookImmanantPoly (k - 1) (principalSubmatrix H' (insert v {u})))) +
          (Polynomial.C (β ^ 2) * hookImmanantPoly k (principalSubmatrix H {u, v}) +
            Polynomial.C (2 * β ^ 2) *
              hookImmanantPoly (k - 1) (principalSubmatrix H {u, v}) +
            Polynomial.C (β ^ 2) *
              hookImmanantPoly (k - 2) (principalSubmatrix H {u, v})) := by
    rw [show (k - 1 - 1 : ℤ) = k - 2 by ring] at hv_k1 ⊢
    rw [hdeg, hv_k, hv_k1, h_ins_vu, huv_eq k, huv_eq (k - 1), huv_eq (k - 2),
      show (Polynomial.C (β ^ 2) : R[X]) = Polynomial.C β ^ 2 from map_pow _ _ 2,
      show (Polynomial.C (2 * β ^ 2) : R[X]) = 2 * Polynomial.C β ^ 2 by
        rw [map_mul, map_pow, map_ofNat]]
    dsimp only [H, H', G']
    ring
  obtain ⟨hu_not_nb', hnb_eq⟩ := neighborFinset_deleteEdges_singleton huv
  have hnb_filt : (G'.neighborFinset v).filter (fun w ↦ w ∉ ({u} : Finset V)) =
      G'.neighborFinset v := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
    intro hw heq
    subst heq
    exact hu_not_nb' hw
  have hnb_diff :
      Polynomial.C (γ ^ 2) * ∑ w ∈ G.neighborFinset v,
          (hookImmanantPoly (k - 2) (principalSubmatrix H {w, v}) -
            hookImmanantPoly k (principalSubmatrix H {w, v})) -
        Polynomial.C (γ ^ 2) * ∑ w ∈ G'.neighborFinset v,
          (hookImmanantPoly (k - 2) (principalSubmatrix H' {w, v}) -
            hookImmanantPoly k (principalSubmatrix H' {w, v})) =
        (-Polynomial.C (γ ^ 2) * hookImmanantPoly k (principalSubmatrix H {u, v}) +
            Polynomial.C (γ ^ 2) * hookImmanantPoly (k - 2) (principalSubmatrix H {u, v})) -
          Polynomial.C β *
            (Polynomial.C (γ ^ 2) *
                ∑ w ∈ (G'.neighborFinset v).filter (fun w ↦ w ∉ ({u} : Finset V)),
                  (hookImmanantPoly (k - 2)
                      (principalSubmatrix H' (insert w (insert v {u}))) -
                    hookImmanantPoly k
                      (principalSubmatrix H' (insert w (insert v {u})))) +
              Polynomial.C (γ ^ 2) *
                ∑ w ∈ (G'.neighborFinset v).filter (fun w ↦ w ∉ ({u} : Finset V)),
                  (hookImmanantPoly (k - 1 - 2)
                      (principalSubmatrix H' (insert w (insert v {u}))) -
                    hookImmanantPoly (k - 1)
                      (principalSubmatrix H' (insert w (insert v {u}))))) := by
    rw [hnb_eq, Finset.sum_insert hu_not_nb', hnb_filt]
    have hsub_sum :
        ∑ w ∈ G'.neighborFinset v,
            (hookImmanantPoly (k - 2) (principalSubmatrix H {w, v}) -
              hookImmanantPoly k (principalSubmatrix H {w, v})) -
          ∑ w ∈ G'.neighborFinset v,
            (hookImmanantPoly (k - 2) (principalSubmatrix H' {w, v}) -
              hookImmanantPoly k (principalSubmatrix H' {w, v})) =
          -Polynomial.C β *
            (∑ w ∈ G'.neighborFinset v,
                (hookImmanantPoly (k - 2)
                    (principalSubmatrix H' (insert w (insert v {u}))) -
                  hookImmanantPoly k
                    (principalSubmatrix H' (insert w (insert v {u})))) +
              ∑ w ∈ G'.neighborFinset v,
                (hookImmanantPoly (k - 1 - 2)
                    (principalSubmatrix H' (insert w (insert v {u}))) -
                  hookImmanantPoly (k - 1)
                    (principalSubmatrix H' (insert w (insert v {u}))))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hwu : w ≠ u := fun heq ↦ hu_not_nb' (by simpa only [G', heq] using hw)
      have hv_mem : v ∈ ({w, v} : Finset V) :=
        Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
      have hu_not : u ∉ ({w, v} : Finset V) := by simp [hwu.symm, hne]
      have h1 := hookImmanantPoly_principalSubmatrix_linearCombMatrix_sub_single β γ
        hv_mem hu_not huv (k - 2)
      have h2 := hookImmanantPoly_principalSubmatrix_linearCombMatrix_sub_single β γ
        hv_mem hu_not huv k
      have hset : insert u ({w, v} : Finset V) = insert w (insert v {u}) := by
        ext z; simp [or_comm, or_left_comm]
      rw [hset] at h1 h2
      dsimp only [H, H', G']
      rw [h1, h2, show (k - 2 - 1 : ℤ) = k - 1 - 2 by ring]
      ring
    calc Polynomial.C (γ ^ 2) *
            ((hookImmanantPoly (k - 2) (principalSubmatrix H {u, v}) -
                hookImmanantPoly k (principalSubmatrix H {u, v})) +
              ∑ w ∈ G'.neighborFinset v,
                (hookImmanantPoly (k - 2) (principalSubmatrix H {w, v}) -
                  hookImmanantPoly k (principalSubmatrix H {w, v}))) -
          Polynomial.C (γ ^ 2) * ∑ w ∈ G'.neighborFinset v,
            (hookImmanantPoly (k - 2) (principalSubmatrix H' {w, v}) -
              hookImmanantPoly k (principalSubmatrix H' {w, v}))
        = (-Polynomial.C (γ ^ 2) * hookImmanantPoly k (principalSubmatrix H {u, v}) +
              Polynomial.C (γ ^ 2) * hookImmanantPoly (k - 2) (principalSubmatrix H {u, v})) +
            Polynomial.C (γ ^ 2) *
              (∑ w ∈ G'.neighborFinset v,
                  (hookImmanantPoly (k - 2) (principalSubmatrix H {w, v}) -
                    hookImmanantPoly k (principalSubmatrix H {w, v})) -
                ∑ w ∈ G'.neighborFinset v,
                  (hookImmanantPoly (k - 2) (principalSubmatrix H' {w, v}) -
                    hookImmanantPoly k (principalSubmatrix H' {w, v}))) := by ring
      _ = _ := by rw [hsub_sum]; ring
  let fG : Finset (Sym2 V) → Finset V → ℕ → R[X] := fun _ verts len ↦
    Polynomial.C (γ ^ len) *
      ((-1 : R[X]) ^ len * hookImmanantPoly (k - len) (principalSubmatrix H verts) -
        hookImmanantPoly k (principalSubmatrix H verts))
  let fG' : Finset (Sym2 V) → Finset V → ℕ → R[X] := fun _ verts len ↦
    Polynomial.C (γ ^ len) *
      ((-1 : R[X]) ^ len * hookImmanantPoly (k - len) (principalSubmatrix H' verts) -
        hookImmanantPoly k (principalSubmatrix H' verts))
  have hcyc_split := sum_allSimpleCycles_through_eq_deleteEdges_add G u v fG
  have hcyc_diff :
      (2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
          fG C.edges (simpleCycleVerts C) C.length) -
        (2 * ∑ C ∈ G'.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
          fG' C.edges (simpleCycleVerts C) C.length) =
        (2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
            fG C.edges (simpleCycleVerts C) C.length) -
          Polynomial.C β *
            (2 * ∑ C ∈ G'.allSimpleCycles.filter
                (fun C ↦ v ∈ simpleCycleVerts C ∧ Disjoint (simpleCycleVerts C) {u}),
                Polynomial.C (γ ^ C.length) *
                  ((-1 : R[X]) ^ C.length *
                      hookImmanantPoly (k - C.length)
                        (principalSubmatrix H' ({u} ∪ simpleCycleVerts C)) -
                    hookImmanantPoly k
                      (principalSubmatrix H' ({u} ∪ simpleCycleVerts C))) +
              2 * ∑ C ∈ G'.allSimpleCycles.filter
                  (fun C ↦ v ∈ simpleCycleVerts C ∧ Disjoint (simpleCycleVerts C) {u}),
                  Polynomial.C (γ ^ C.length) *
                    ((-1 : R[X]) ^ C.length *
                        hookImmanantPoly (k - 1 - C.length)
                          (principalSubmatrix H' ({u} ∪ simpleCycleVerts C)) -
                      hookImmanantPoly (k - 1)
                        (principalSubmatrix H' ({u} ∪ simpleCycleVerts C)))) := by
    rw [hcyc_split, mul_add]
    set F' := G'.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C)
    have hpart_G : ∑ C ∈ F', fG C.edges (simpleCycleVerts C) C.length =
        (∑ C ∈ F'.filter (fun C ↦ u ∈ simpleCycleVerts C),
            fG C.edges (simpleCycleVerts C) C.length) +
          ∑ C ∈ F'.filter (fun C ↦ u ∉ simpleCycleVerts C),
            fG C.edges (simpleCycleVerts C) C.length :=
      (Finset.sum_filter_add_sum_filter_not F' (fun C ↦ u ∈ simpleCycleVerts C) _).symm
    have hpart_G' : ∑ C ∈ F', fG' C.edges (simpleCycleVerts C) C.length =
        (∑ C ∈ F'.filter (fun C ↦ u ∈ simpleCycleVerts C),
            fG' C.edges (simpleCycleVerts C) C.length) +
          ∑ C ∈ F'.filter (fun C ↦ u ∉ simpleCycleVerts C),
            fG' C.edges (simpleCycleVerts C) C.length :=
      (Finset.sum_filter_add_sum_filter_not F' (fun C ↦ u ∈ simpleCycleVerts C) _).symm
    have hcancel :
        ∑ C ∈ F'.filter (fun C ↦ u ∈ simpleCycleVerts C),
            fG C.edges (simpleCycleVerts C) C.length =
          ∑ C ∈ F'.filter (fun C ↦ u ∈ simpleCycleVerts C),
            fG' C.edges (simpleCycleVerts C) C.length := by
      refine Finset.sum_congr rfl fun C hC ↦ ?_
      rcases Finset.mem_filter.mp hC with ⟨hC', huC⟩
      have hvC : v ∈ simpleCycleVerts C := (Finset.mem_filter.mp hC').2
      have hsub := principalSubmatrix_linearCombMatrix_deleteEdges_of_subset G β γ huC hvC
      dsimp only [fG, fG']
      rw [show principalSubmatrix H' (simpleCycleVerts C) =
        principalSubmatrix H (simpleCycleVerts C) from hsub]
    have hfilt_eq : F'.filter (fun C ↦ u ∉ simpleCycleVerts C) =
        G'.allSimpleCycles.filter
          (fun C ↦ v ∈ simpleCycleVerts C ∧ Disjoint (simpleCycleVerts C) {u}) := by
      ext C
      simp only [F', Finset.mem_filter, mem_allSimpleCycles, true_and,
        Finset.disjoint_singleton_right]
    have hrem :
        2 * (∑ C ∈ F'.filter (fun C ↦ u ∉ simpleCycleVerts C),
              fG C.edges (simpleCycleVerts C) C.length -
            ∑ C ∈ F'.filter (fun C ↦ u ∉ simpleCycleVerts C),
              fG' C.edges (simpleCycleVerts C) C.length) =
          -Polynomial.C β *
            (2 * ∑ C ∈ F'.filter (fun C ↦ u ∉ simpleCycleVerts C),
                Polynomial.C (γ ^ C.length) *
                  ((-1 : R[X]) ^ C.length *
                      hookImmanantPoly (k - C.length)
                        (principalSubmatrix H' ({u} ∪ simpleCycleVerts C)) -
                    hookImmanantPoly k
                      (principalSubmatrix H' ({u} ∪ simpleCycleVerts C))) +
              2 * ∑ C ∈ F'.filter (fun C ↦ u ∉ simpleCycleVerts C),
                  Polynomial.C (γ ^ C.length) *
                    ((-1 : R[X]) ^ C.length *
                        hookImmanantPoly (k - 1 - C.length)
                          (principalSubmatrix H' ({u} ∪ simpleCycleVerts C)) -
                      hookImmanantPoly (k - 1)
                        (principalSubmatrix H' ({u} ∪ simpleCycleVerts C)))) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun C hC ↦ ?_
      rcases Finset.mem_filter.mp hC with ⟨hC', huC⟩
      have hvC : v ∈ simpleCycleVerts C := (Finset.mem_filter.mp hC').2
      have h1 := hookImmanantPoly_principalSubmatrix_linearCombMatrix_sub_single β γ
        hvC huC huv (k - C.length)
      have h2 := hookImmanantPoly_principalSubmatrix_linearCombMatrix_sub_single β γ
        hvC huC huv k
      rw [← Finset.singleton_union] at h1 h2
      dsimp only [fG, fG', H, H', G']
      rw [h1, h2, show (k - C.length - 1 : ℤ) = k - 1 - C.length by ring]
      ring
    rw [hpart_G, hpart_G', hcancel]
    calc (2 * (∑ C ∈ F'.filter (fun C ↦ u ∈ simpleCycleVerts C),
                fG' C.edges (simpleCycleVerts C) C.length +
              ∑ C ∈ F'.filter (fun C ↦ u ∉ simpleCycleVerts C),
                fG C.edges (simpleCycleVerts C) C.length) +
            2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
              fG C.edges (simpleCycleVerts C) C.length) -
          2 * (∑ C ∈ F'.filter (fun C ↦ u ∈ simpleCycleVerts C),
                fG' C.edges (simpleCycleVerts C) C.length +
            ∑ C ∈ F'.filter (fun C ↦ u ∉ simpleCycleVerts C),
              fG' C.edges (simpleCycleVerts C) C.length)
        = 2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
              fG C.edges (simpleCycleVerts C) C.length +
            2 * (∑ C ∈ F'.filter (fun C ↦ u ∉ simpleCycleVerts C),
                  fG C.edges (simpleCycleVerts C) C.length -
              ∑ C ∈ F'.filter (fun C ↦ u ∉ simpleCycleVerts C),
                fG' C.edges (simpleCycleVerts C) C.length) := by ring
      _ = _ := by rw [hrem, hfilt_eq]; ring
  have hdiff :
      hookImmanantPoly k H - hookImmanantPoly k H' =
        -Polynomial.C β *
            (hookImmanantPoly k (principalSubmatrix H' {v}) +
              hookImmanantPoly (k - 1) (principalSubmatrix H' {v})) -
          Polynomial.C β *
            (hookImmanantPoly k (principalSubmatrix H' {u}) +
              hookImmanantPoly (k - 1) (principalSubmatrix H' {u})) +
          (Polynomial.C (β ^ 2 - γ ^ 2) * hookImmanantPoly k (principalSubmatrix H {u, v}) +
            Polynomial.C (2 * β ^ 2) *
              hookImmanantPoly (k - 1) (principalSubmatrix H {u, v}) +
            Polynomial.C (β ^ 2 + γ ^ 2) *
              hookImmanantPoly (k - 2) (principalSubmatrix H {u, v})) +
          2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ s(u, v) ∈ C.edges),
            fG C.edges (simpleCycleVerts C) C.length := by
    have hsplit_diff :
        hookImmanantPoly k H - hookImmanantPoly k H' =
          ((Polynomial.X - Polynomial.C (β * G.degree v)) *
              (hookImmanantPoly (k - 1) (principalSubmatrix H {v}) +
                hookImmanantPoly k (principalSubmatrix H {v})) -
            (Polynomial.X - Polynomial.C (β * G'.degree v)) *
              (hookImmanantPoly (k - 1) (principalSubmatrix H' {v}) +
                hookImmanantPoly k (principalSubmatrix H' {v}))) +
          (Polynomial.C (γ ^ 2) * ∑ w ∈ G.neighborFinset v,
              (hookImmanantPoly (k - 2) (principalSubmatrix H {w, v}) -
                hookImmanantPoly k (principalSubmatrix H {w, v})) -
            Polynomial.C (γ ^ 2) * ∑ w ∈ G'.neighborFinset v,
              (hookImmanantPoly (k - 2) (principalSubmatrix H' {w, v}) -
                hookImmanantPoly k (principalSubmatrix H' {w, v}))) +
          ((2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
              fG C.edges (simpleCycleVerts C) C.length) -
            (2 * ∑ C ∈ G'.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVerts C),
              fG' C.edges (simpleCycleVerts C) C.length)) := by
      rw [hG, hG']
      dsimp only [H, H', fG, fG']
      ring
    rw [hsplit_diff, h_term1, hnb_diff, hcyc_diff, hG'_u_k, hG'_u_k1, map_sub, map_add]
    dsimp only [H, H', fG]
    ring
  calc hookImmanantPoly k (linearCombMatrix G β γ)
      = hookImmanantPoly k H' + (hookImmanantPoly k H - hookImmanantPoly k H') := by ring
    _ = _ := by rw [hdiff]; dsimp only [H, H', fG]; ring

/-- **Tree vertex expansion for hook immanantal polynomials**: specialization of
`hookImmanantPoly_linearCombMatrix_expand_vertex` to an arbitrary tree `G`. -/
theorem hookImmanantPoly_linearCombMatrix_tree_expand_vertex
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) {R : Type*} [CommRing R] (β γ : R) (v : V) (k : ℤ) :
    hookImmanantPoly k (linearCombMatrix G β γ) =
      (Polynomial.X - Polynomial.C (β * G.degree v)) *
        (hookImmanantPoly (k - 1) (principalSubmatrix (linearCombMatrix G β γ) {v}) +
          hookImmanantPoly k (principalSubmatrix (linearCombMatrix G β γ) {v})) +
      Polynomial.C (γ ^ 2) * ∑ u ∈ G.neighborFinset v,
        (hookImmanantPoly (k - 2) (principalSubmatrix (linearCombMatrix G β γ) {u, v}) -
          hookImmanantPoly k (principalSubmatrix (linearCombMatrix G β γ) {u, v})) := by
  rw [hookImmanantPoly_linearCombMatrix_expand_vertex G β γ v k,
    hT.isAcyclic.allSimpleCycles_eq_empty]
  simp

/-- **Tree single-edge-deletion equality for hook immanantal polynomials**: specialization of
`hookImmanantPoly_linearCombMatrix_deleteEdge` to an arbitrary tree `G`. -/
theorem hookImmanantPoly_linearCombMatrix_tree_deleteEdge
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) {R : Type*} [CommRing R] (β γ : R) {u v : V} (huv : G.Adj u v) (k : ℤ) :
    hookImmanantPoly k (linearCombMatrix G β γ) =
      hookImmanantPoly k (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ) -
      Polynomial.C β *
        (hookImmanantPoly k
            (principalSubmatrix (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ) {v}) +
          hookImmanantPoly (k - 1)
            (principalSubmatrix (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ) {v})) -
      Polynomial.C β *
        (hookImmanantPoly k
            (principalSubmatrix (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ) {u}) +
          hookImmanantPoly (k - 1)
            (principalSubmatrix (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ) {u})) +
      (Polynomial.C (β ^ 2 - γ ^ 2) *
          hookImmanantPoly k (principalSubmatrix (linearCombMatrix G β γ) {u, v}) +
        Polynomial.C (2 * β ^ 2) *
          hookImmanantPoly (k - 1) (principalSubmatrix (linearCombMatrix G β γ) {u, v}) +
        Polynomial.C (β ^ 2 + γ ^ 2) *
          hookImmanantPoly (k - 2) (principalSubmatrix (linearCombMatrix G β γ) {u, v})) := by
  rw [hookImmanantPoly_linearCombMatrix_deleteEdge G β γ huv k,
    hT.isAcyclic.allSimpleCycles_eq_empty]
  simp

end PolynomialRecursions

end Papers.arxiv_2508_17743
