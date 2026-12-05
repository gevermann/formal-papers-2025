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

public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.Digraph.RootedForest
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import Papers.arxiv_2508_17743.PrincipalSubmatrix

import Mathlib.Tactic.Ring

/-!
# Graph and Digraph Linear Combination Matrices, Deletions, and Bipartite Similarity

This module develops linear combination matrices $H(G) = \beta D(G) + \gamma A(G)$ for finite
simple graphs and $H(\overrightarrow{G}) = \beta D^+(\overrightarrow{G}) +
\gamma A(\overrightarrow{G})$ for finite digraphs over arbitrary commutative rings $R$, induced
adjacency submatrix bridges, single-edge and single-arc deletion identities, and diagonal
similarity between Laplacian and signless Laplacian matrices of bipartite graphs.

## Main declarations

- **Undirected graph matrices and induced subgraphs**: `linearCombMatrix`, `aAlphaMatrix`,
  `induce_adjMatrix_eq_principalSubmatrix`, `hookImmanantPoly_principalSubmatrix_adjMatrix`,
  `hookImmanant_principalSubmatrix_adjMatrix`, `charpoly_principalSubmatrix_adjMatrix`,
  `permanentPoly_principalSubmatrix_adjMatrix`, `det_principalSubmatrix_adjMatrix`, and
  `permanent_principalSubmatrix_adjMatrix`.
- **Single-edge deletion identities**: `degree_deleteEdges_singleton_left`,
  `degree_deleteEdges_singleton_right`, `degree_deleteEdges_singleton_of_ne`,
  `principalSubmatrix_linearCombMatrix_deleteEdges_of_subset`, and
  `principalSubmatrix_linearCombMatrix_eq_deleteEdges_add_single` (together with Laplacian,
  signless Laplacian, and $A_\alpha$ specializations).
- **Bipartite diagonal similarity**: `exists_diag_conj_lapMatrix_eq_signlessLapMatrix`,
  `exists_diag_conj_principalSubmatrix_lapMatrix_eq_signlessLapMatrix`,
  `hookImmanantPoly_principalSubmatrix_lapMatrix_eq_signlessLapMatrix`,
  `hookImmanant_principalSubmatrix_lapMatrix_eq_signlessLapMatrix`,
  `hookImmanantPoly_lapMatrix_eq_signlessLapMatrix`,
  `hookImmanant_lapMatrix_eq_signlessLapMatrix`, `permanentPoly_lapMatrix_eq_signlessLapMatrix`,
  and `permanent_lapMatrix_eq_signlessLapMatrix`.
- **Directed graph matrices and arc deletions**: `digraphOutDegMatrix`,
  `digraphLinearCombMatrix`, `digraphLapMatrix`, `digraphSignlessLapMatrix`,
  `digraphAAlphaMatrix`, `isLoopless_deleteArc`, and
  `principalSubmatrix_digraphLinearCombMatrix_deleteArc`.

## Source correspondence

Corresponds to the graph-matrix and deletion preliminaries of `arXiv:2508.17743v1`:
- Section 1, Section 2 (`\label{equ3.3}`–`\label{equ3.4}`), and Section 4 (`\label{coro4.5}`,
  `\label{equ4.3}`–`\label{equ4.5}`): `linearCombMatrix`, `aAlphaMatrix`,
  `induce_adjMatrix_eq_principalSubmatrix`,
  `principalSubmatrix_linearCombMatrix_eq_deleteEdges_add_single`, and
  `hookImmanantPoly_lapMatrix_eq_signlessLapMatrix`.
- Section 1 & Section 3: `digraphOutDegMatrix`, `digraphLinearCombMatrix`,
  `digraphLapMatrix`, `digraphSignlessLapMatrix`, `digraphAAlphaMatrix`, `Digraph.deleteArc`, and
  `principalSubmatrix_digraphLinearCombMatrix_deleteArc` under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2508_17743

section UndirectedMatrices

variable {V : Type*}

/-- Linear combination matrix `H(G) = β • D(G) + γ • A(G)` of a finite simple graph `G` over a
commutative ring `R`. -/
def linearCombMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {R : Type*} [CommRing R] (β γ : R) : Matrix V V R :=
  β • G.degMatrix R + γ • G.adjMatrix R

/-- Definitional unfolding of `linearCombMatrix`. -/
theorem linearCombMatrix_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {R : Type*} [CommRing R] (β γ : R) :
    linearCombMatrix G β γ = β • G.degMatrix R + γ • G.adjMatrix R := by
  rfl

/-- Diagonal entry evaluation for `linearCombMatrix`. -/
@[simp, grind =]
theorem linearCombMatrix_apply_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {R : Type*} [CommRing R] (β γ : R) (v : V) :
    linearCombMatrix G β γ v v = β * G.degree v := by
  simp [linearCombMatrix_def, SimpleGraph.degMatrix]

/-- Off-diagonal entry evaluation for `linearCombMatrix`. -/
@[simp, grind =]
theorem linearCombMatrix_apply_ne [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {R : Type*} [CommRing R] (β γ : R) {u v : V} (h : u ≠ v) :
    linearCombMatrix G β γ u v = if G.Adj u v then γ else 0 := by
  simp [linearCombMatrix_def, SimpleGraph.degMatrix, h]

/-- `linearCombMatrix G 0 1` equals the adjacency matrix `G.adjMatrix R`. -/
theorem linearCombMatrix_zero_one [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Type*) [CommRing R] :
    linearCombMatrix G (0 : R) 1 = G.adjMatrix R := by
  simp [linearCombMatrix_def]

/-- `linearCombMatrix G 1 (-1)` equals the Laplacian matrix `G.lapMatrix R`. -/
theorem linearCombMatrix_one_neg_one [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Type*) [CommRing R] :
    linearCombMatrix G (1 : R) (-1) = G.lapMatrix R := by
  ext i j; simp [linearCombMatrix_def, SimpleGraph.lapMatrix, sub_eq_add_neg]

/-- `linearCombMatrix G 1 1` equals the signless Laplacian matrix `G.signlessLapMatrix R`. -/
theorem linearCombMatrix_one_one [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Type*) [CommRing R] :
    linearCombMatrix G (1 : R) 1 = G.signlessLapMatrix R := by
  simp [linearCombMatrix_def, SimpleGraph.signlessLapMatrix_def]

/-- Nikiforov's `A_α(G) = α • D(G) + (1 - α) • A(G)` matrix of a finite simple graph `G`. -/
def aAlphaMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {R : Type*} [CommRing R] (α : R) : Matrix V V R :=
  linearCombMatrix G α (1 - α)

/-- Definitional unfolding of `aAlphaMatrix`. -/
theorem aAlphaMatrix_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {R : Type*} [CommRing R] (α : R) :
    aAlphaMatrix G α = linearCombMatrix G α (1 - α) := by
  rfl

/-- `linearCombMatrix G α (1 - α)` equals `aAlphaMatrix G α`. -/
theorem linearCombMatrix_aAlpha [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {R : Type*} [CommRing R] (α : R) :
    linearCombMatrix G α (1 - α) = aAlphaMatrix G α :=
  (aAlphaMatrix_def G α).symm

/-- Diagonal entry evaluation for `aAlphaMatrix`. -/
@[simp, grind =]
theorem aAlphaMatrix_apply_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {R : Type*} [CommRing R] (α : R) (v : V) :
    aAlphaMatrix G α v v = α * G.degree v := by
  rw [aAlphaMatrix_def, linearCombMatrix_apply_eq]

/-- Off-diagonal entry evaluation for `aAlphaMatrix`. -/
@[simp, grind =]
theorem aAlphaMatrix_apply_ne [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {R : Type*} [CommRing R] (α : R) {u v : V} (h : u ≠ v) :
    aAlphaMatrix G α u v = if G.Adj u v then 1 - α else 0 := by
  rw [aAlphaMatrix_def, linearCombMatrix_apply_ne G α (1 - α) h]

/-- Deleting the vertex subset `S` from `G.adjMatrix R` equals the adjacency matrix of the
induced subgraph `G.induce {w : V | w ∉ S}`. -/
theorem induce_adjMatrix_eq_principalSubmatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Type*) [Zero R] [One R] (S : Finset V) :
    (G.induce {w : V | w ∉ S}).adjMatrix R = principalSubmatrix (G.adjMatrix R) S := by
  ext i j; simp [SimpleGraph.adjMatrix_apply, principalSubmatrix_apply]

private def induceComplEquiv (S : Finset V) :
    {w : V // w ∉ S} ≃ {w : V // w ∈ ({w : V | w ∉ S} : Set V)} :=
  Equiv.subtypeEquivRight fun _ ↦ Iff.rfl

private theorem principalSubmatrix_adjMatrix_eq_submatrix_induce (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Type*) [Zero R] [One R] (S : Finset V) :
    principalSubmatrix (G.adjMatrix R) S =
      ((G.induce {w : V | w ∉ S}).adjMatrix R).submatrix (induceComplEquiv S)
        (induceComplEquiv S) := by
  rw [induce_adjMatrix_eq_principalSubmatrix]; ext i j; simp [induceComplEquiv]

/-- Hook immanantal polynomial of `principalSubmatrix (G.adjMatrix R) S` equals that of
`(G.induce {w : V | w ∉ S}).adjMatrix R`. -/
theorem hookImmanantPoly_principalSubmatrix_adjMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R] (S : Finset V) (k : ℤ) :
    hookImmanantPoly k (principalSubmatrix (G.adjMatrix R) S) =
      hookImmanantPoly k ((G.induce {w : V | w ∉ S}).adjMatrix R) := by
  rw [principalSubmatrix_adjMatrix_eq_submatrix_induce]
  exact hookImmanantPoly_submatrix_equiv (induceComplEquiv S) k _

/-- Hook immanant of `principalSubmatrix (G.adjMatrix R) S` equals that of
`(G.induce {w : V | w ∉ S}).adjMatrix R`. -/
theorem hookImmanant_principalSubmatrix_adjMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R] (S : Finset V) (k : ℤ) :
    hookImmanant k (principalSubmatrix (G.adjMatrix R) S) =
      hookImmanant k ((G.induce {w : V | w ∉ S}).adjMatrix R) := by
  rw [principalSubmatrix_adjMatrix_eq_submatrix_induce]
  exact hookImmanant_submatrix_equiv (induceComplEquiv S) k _

/-- Characteristic polynomial of `principalSubmatrix (G.adjMatrix R) S` equals that of
`(G.induce {w : V | w ∉ S}).adjMatrix R`. -/
theorem charpoly_principalSubmatrix_adjMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R] (S : Finset V) :
    (principalSubmatrix (G.adjMatrix R) S).charpoly =
      ((G.induce {w : V | w ∉ S}).adjMatrix R).charpoly := by
  rw [principalSubmatrix_adjMatrix_eq_submatrix_induce]
  exact charpoly_submatrix_equiv (induceComplEquiv S) _

/-- Permanental polynomial of `principalSubmatrix (G.adjMatrix R) S` equals that of
`(G.induce {w : V | w ∉ S}).adjMatrix R`. -/
theorem permanentPoly_principalSubmatrix_adjMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R] (S : Finset V) :
    permanentPoly (principalSubmatrix (G.adjMatrix R) S) =
      permanentPoly ((G.induce {w : V | w ∉ S}).adjMatrix R) := by
  rw [principalSubmatrix_adjMatrix_eq_submatrix_induce]
  exact permanentPoly_submatrix_equiv (induceComplEquiv S) _

/-- Determinant of `principalSubmatrix (G.adjMatrix R) S` equals that of
`(G.induce {w : V | w ∉ S}).adjMatrix R`. -/
theorem det_principalSubmatrix_adjMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R] (S : Finset V) :
    (principalSubmatrix (G.adjMatrix R) S).det =
      ((G.induce {w : V | w ∉ S}).adjMatrix R).det := by
  rw [principalSubmatrix_adjMatrix_eq_submatrix_induce, Matrix.det_submatrix_equiv_self]

/-- Permanent of `principalSubmatrix (G.adjMatrix R) S` equals that of
`(G.induce {w : V | w ∉ S}).adjMatrix R`. -/
theorem permanent_principalSubmatrix_adjMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R] (S : Finset V) :
    (principalSubmatrix (G.adjMatrix R) S).permanent =
      ((G.induce {w : V | w ∉ S}).adjMatrix R).permanent := by
  rw [principalSubmatrix_adjMatrix_eq_submatrix_induce]
  exact permanent_submatrix_equiv (induceComplEquiv S) _

end UndirectedMatrices

section DeleteEdges

variable {V : Type*}

private theorem deleteEdges_singleton_adj_iff (G : SimpleGraph V) (u v a b : V) :
    (G.deleteEdges {s(u, v)}).Adj a b ↔ G.Adj a b ∧ ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]

private theorem deleteEdges_singleton_adj_of_ne_right (G : SimpleGraph V) {u v a b : V}
    (hav : a ≠ v) (hbv : b ≠ v) :
    (G.deleteEdges {s(u, v)}).Adj a b ↔ G.Adj a b := by
  rw [deleteEdges_singleton_adj_iff]
  exact ⟨And.left, fun h ↦ ⟨h, by rintro (⟨_, rfl⟩ | ⟨rfl, _⟩) <;> contradiction⟩⟩

/-- Deleting an edge `s(u, v)` present in `G` decreases the degree of `u` by `1`. -/
theorem degree_deleteEdges_singleton_left [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).degree u + 1 = G.degree u := by
  classical
  have hmem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
  have hnb : (G.deleteEdges {s(u, v)}).neighborFinset u = (G.neighborFinset u).erase v := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, SimpleGraph.mem_neighborFinset,
      deleteEdges_singleton_adj_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun hwu ↦ h2 (Or.inl ⟨rfl, hwu⟩), h1⟩,
      fun ⟨hwv, h1⟩ ↦ ⟨h1, by rintro (⟨_, rfl⟩ | ⟨huv', _⟩); exacts [hwv rfl, huv.ne huv']⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    hnb, Finset.card_erase_add_one hmem]

/-- Deleting an edge `s(u, v)` present in `G` decreases the degree of `v` by `1`. -/
theorem degree_deleteEdges_singleton_right [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).degree v + 1 = G.degree v := by
  classical
  have hdeg : (G.deleteEdges {s(u, v)}).degree v = (G.deleteEdges {s(v, u)}).degree v := by
    simp only [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w; simp [SimpleGraph.mem_neighborFinset, Sym2.eq_swap]
  rw [hdeg]; exact degree_deleteEdges_singleton_left huv.symm

/-- Deleting an edge `s(u, v)` leaves the degree of every vertex `w ∉ {u, v}` unchanged. -/
theorem degree_deleteEdges_singleton_of_ne [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v w : V} (hwu : w ≠ u) (hwv : w ≠ v) :
    (G.deleteEdges {s(u, v)}).degree w = G.degree w := by
  classical
  have hnb : (G.deleteEdges {s(u, v)}).neighborFinset w = G.neighborFinset w := by
    ext z
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
      deleteEdges_singleton_adj_iff]
    exact ⟨And.left, fun hwz ↦ ⟨hwz, by rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> contradiction⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    hnb]

/-- If both endpoints of `s(u, v)` lie in `S`, then deleting `s(u, v)` leaves the principal
submatrix `principalSubmatrix (linearCombMatrix G β γ) S` unchanged. -/
theorem principalSubmatrix_linearCombMatrix_deleteEdges_of_subset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : Type*} [CommRing R] (β γ : R)
    {S : Finset V} {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    principalSubmatrix (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ) S =
      principalSubmatrix (linearCombMatrix G β γ) S := by
  ext i j
  have hiu : i.1 ≠ u := fun h ↦ i.2 (h ▸ hu)
  have hiv : i.1 ≠ v := fun h ↦ i.2 (h ▸ hv)
  by_cases hij : i = j
  · subst hij
    simp only [principalSubmatrix_apply, linearCombMatrix_apply_eq]
    rw [degree_deleteEdges_singleton_of_ne G hiu hiv]
  · have hij' : i.1 ≠ j.1 := Subtype.coe_ne_coe.mpr hij
    have hjv : j.1 ≠ v := fun h ↦ j.2 (h ▸ hv)
    simp only [principalSubmatrix_apply, linearCombMatrix_apply_ne _ _ _ hij']
    exact if_congr (deleteEdges_singleton_adj_of_ne_right G hiv hjv) rfl rfl

/-- If `v ∈ S`, `u ∉ S`, and `G.Adj u v`, then deleting `s(u, v)` perturbs the `(u, u)` diagonal
entry of `principalSubmatrix (linearCombMatrix G β γ) S` by `β`. -/
theorem principalSubmatrix_linearCombMatrix_eq_deleteEdges_add_single [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : Type*} [CommRing R] (β γ : R)
    {S : Finset V} {u v : V} (hv : v ∈ S) (hu : u ∉ S) (huv : G.Adj u v) :
    principalSubmatrix (linearCombMatrix G β γ) S =
      principalSubmatrix (linearCombMatrix (G.deleteEdges {s(u, v)}) β γ) S +
        Matrix.single ⟨u, hu⟩ ⟨u, hu⟩ β := by
  ext i j
  have hiv : i.1 ≠ v := fun h ↦ i.2 (h ▸ hv)
  by_cases hij : i = j
  · subst hij
    by_cases hiu : i = ⟨u, hu⟩
    · subst hiu
      simp only [principalSubmatrix_apply, Matrix.add_apply, linearCombMatrix_apply_eq,
        Matrix.single_apply, and_self, ↓reduceIte]
      rw [← degree_deleteEdges_singleton_left huv, Nat.cast_add, Nat.cast_one]; ring
    · have hiu' : i.1 ≠ u := fun h ↦ hiu (Subtype.ext h)
      simp only [principalSubmatrix_apply, Matrix.add_apply, linearCombMatrix_apply_eq,
        Matrix.single_apply, Ne.symm hiu, false_and, ↓reduceIte, add_zero]
      rw [degree_deleteEdges_singleton_of_ne G hiu' hiv]
  · have hij' : i.1 ≠ j.1 := Subtype.coe_ne_coe.mpr hij
    have hjv : j.1 ≠ v := fun h ↦ j.2 (h ▸ hv)
    simp only [principalSubmatrix_apply, Matrix.add_apply,
      linearCombMatrix_apply_ne _ _ _ hij', Matrix.single_apply]
    have hnot : ¬ (⟨u, hu⟩ = i ∧ ⟨u, hu⟩ = j) := fun h ↦ hij (h.1.symm.trans h.2)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), add_zero]
    exact if_congr (deleteEdges_singleton_adj_of_ne_right G hiv hjv).symm rfl rfl

/-- Deleting an edge `s(u, v)` with `u, v ∈ S` leaves `principalSubmatrix (G.lapMatrix R) S`
unchanged. -/
theorem principalSubmatrix_lapMatrix_deleteEdges_of_subset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R]
    {S : Finset V} {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    principalSubmatrix ((G.deleteEdges {s(u, v)}).lapMatrix R) S =
      principalSubmatrix (G.lapMatrix R) S := by
  rw [← linearCombMatrix_one_neg_one (G.deleteEdges {s(u, v)}) R,
    ← linearCombMatrix_one_neg_one G R,
    principalSubmatrix_linearCombMatrix_deleteEdges_of_subset G (1 : R) (-1) hu hv]

/-- Deleting an edge `s(u, v)` with `v ∈ S`, `u ∉ S`, and `G.Adj u v` perturbs entry `(u, u)` of
`principalSubmatrix (G.lapMatrix R) S` by `1`. -/
theorem principalSubmatrix_lapMatrix_eq_deleteEdges_add_single [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : Type*) [CommRing R]
    {S : Finset V} {u v : V} (hv : v ∈ S) (hu : u ∉ S) (huv : G.Adj u v) :
    principalSubmatrix (G.lapMatrix R) S =
      principalSubmatrix ((G.deleteEdges {s(u, v)}).lapMatrix R) S +
        Matrix.single ⟨u, hu⟩ ⟨u, hu⟩ (1 : R) := by
  rw [← linearCombMatrix_one_neg_one G R,
    ← linearCombMatrix_one_neg_one (G.deleteEdges {s(u, v)}) R]
  exact principalSubmatrix_linearCombMatrix_eq_deleteEdges_add_single (1 : R) (-1) hv hu huv

/-- Deleting an edge `s(u, v)` with `u, v ∈ S` leaves
`principalSubmatrix (G.signlessLapMatrix R) S` unchanged. -/
theorem principalSubmatrix_signlessLapMatrix_deleteEdges_of_subset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R]
    {S : Finset V} {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    principalSubmatrix ((G.deleteEdges {s(u, v)}).signlessLapMatrix R) S =
      principalSubmatrix (G.signlessLapMatrix R) S := by
  rw [← linearCombMatrix_one_one (G.deleteEdges {s(u, v)}) R,
    ← linearCombMatrix_one_one G R,
    principalSubmatrix_linearCombMatrix_deleteEdges_of_subset G (1 : R) 1 hu hv]

/-- Deleting an edge `s(u, v)` with `v ∈ S`, `u ∉ S`, and `G.Adj u v` perturbs entry `(u, u)` of
`principalSubmatrix (G.signlessLapMatrix R) S` by `1`. -/
theorem principalSubmatrix_signlessLapMatrix_eq_deleteEdges_add_single [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (R : Type*) [CommRing R]
    {S : Finset V} {u v : V} (hv : v ∈ S) (hu : u ∉ S) (huv : G.Adj u v) :
    principalSubmatrix (G.signlessLapMatrix R) S =
      principalSubmatrix ((G.deleteEdges {s(u, v)}).signlessLapMatrix R) S +
        Matrix.single ⟨u, hu⟩ ⟨u, hu⟩ (1 : R) := by
  rw [← linearCombMatrix_one_one G R, ← linearCombMatrix_one_one (G.deleteEdges {s(u, v)}) R]
  exact principalSubmatrix_linearCombMatrix_eq_deleteEdges_add_single (1 : R) 1 hv hu huv

/-- Deleting an edge `s(u, v)` with `u, v ∈ S` leaves `principalSubmatrix (aAlphaMatrix G α) S`
unchanged. -/
theorem principalSubmatrix_aAlphaMatrix_deleteEdges_of_subset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : Type*} [CommRing R] (α : R)
    {S : Finset V} {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    principalSubmatrix (aAlphaMatrix (G.deleteEdges {s(u, v)}) α) S =
      principalSubmatrix (aAlphaMatrix G α) S := by
  rw [aAlphaMatrix_def, aAlphaMatrix_def]
  exact principalSubmatrix_linearCombMatrix_deleteEdges_of_subset G α (1 - α) hu hv

/-- Deleting an edge `s(u, v)` with `v ∈ S`, `u ∉ S`, and `G.Adj u v` perturbs entry `(u, u)` of
`principalSubmatrix (aAlphaMatrix G α) S` by `α`. -/
theorem principalSubmatrix_aAlphaMatrix_eq_deleteEdges_add_single [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : Type*} [CommRing R] (α : R)
    {S : Finset V} {u v : V} (hv : v ∈ S) (hu : u ∉ S) (huv : G.Adj u v) :
    principalSubmatrix (aAlphaMatrix G α) S =
      principalSubmatrix (aAlphaMatrix (G.deleteEdges {s(u, v)}) α) S +
        Matrix.single ⟨u, hu⟩ ⟨u, hu⟩ α := by
  rw [aAlphaMatrix_def, aAlphaMatrix_def]
  exact principalSubmatrix_linearCombMatrix_eq_deleteEdges_add_single α (1 - α) hv hu huv

end DeleteEdges

section BipartiteConjugation

variable {V : Type*}

/-- Any bipartite finite simple graph admits a `±1` diagonal similarity conjugating its Laplacian
matrix `G.lapMatrix R` to its signless Laplacian matrix `G.signlessLapMatrix R`. -/
theorem exists_diag_conj_lapMatrix_eq_signlessLapMatrix [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite) (R : Type*) [Ring R] :
    ∃ s : V → Rˣ,
      Matrix.of (fun i j ↦ (s i : R) * G.lapMatrix R i j * ((s j)⁻¹ : Rˣ)) =
        G.signlessLapMatrix R := by
  obtain ⟨c⟩ := hbip
  let s : V → Rˣ := fun v ↦ if c v = 0 then 1 else -1
  refine ⟨s, Matrix.ext fun i j ↦ ?_⟩
  rw [Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    have hdiag : G.lapMatrix R i i = (G.degree i : R) := by
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
    rw [hdiag, SimpleGraph.signlessLapMatrix_apply_eq]
    by_cases hci : c i = 0 <;> simp [s, hci]
  · have hlap : G.lapMatrix R i j = if G.Adj i j then -1 else 0 := by
      by_cases hadj : G.Adj i j <;>
        simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hij, hadj]
    rw [hlap, SimpleGraph.signlessLapMatrix_apply_ne G R hij]
    by_cases hadj : G.Adj i j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hadj), ite_eq_left_of_eq_true _ _ (eq_true hadj)]
      have hne : c i ≠ c j := c.valid hadj
      rcases (by omega : c i = 0 ∨ c i = 1) with hci | hci <;>
        rcases (by omega : c j = 0 ∨ c j = 1) with hcj | hcj
      · exact absurd (hci.trans hcj.symm) hne
      · simp [s, hci, hcj]
      · simp [s, hci, hcj]
      · exact absurd (hci.trans hcj.symm) hne
    · simp [hadj]

/-- Any principal submatrix of `G.lapMatrix R` of a bipartite graph `G` is diagonally similar via
`±1` units to the corresponding principal submatrix of `G.signlessLapMatrix R`. -/
theorem exists_diag_conj_principalSubmatrix_lapMatrix_eq_signlessLapMatrix [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite)
    (R : Type*) [Ring R] (S : Finset V) :
    ∃ s : {w : V // w ∉ S} → Rˣ,
      Matrix.of
          (fun i j ↦ (s i : R) * principalSubmatrix (G.lapMatrix R) S i j * ((s j)⁻¹ : Rˣ)) =
        principalSubmatrix (G.signlessLapMatrix R) S := by
  obtain ⟨s₀, hs₀⟩ := exists_diag_conj_lapMatrix_eq_signlessLapMatrix hbip R
  refine ⟨fun i ↦ s₀ i.1, Matrix.ext fun i j ↦ ?_⟩
  simpa [principalSubmatrix_apply] using congr_fun (congr_fun hs₀ i.1) j.1

/-- For any bipartite graph `G` and deleted vertex set `S`, the hook immanantal polynomial of
`principalSubmatrix (G.lapMatrix R) S` equals that of
`principalSubmatrix (G.signlessLapMatrix R) S`. -/
theorem hookImmanantPoly_principalSubmatrix_lapMatrix_eq_signlessLapMatrix [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite)
    {R : Type*} [CommRing R] (S : Finset V) (k : ℤ) :
    hookImmanantPoly k (principalSubmatrix (G.lapMatrix R) S) =
      hookImmanantPoly k (principalSubmatrix (G.signlessLapMatrix R) S) := by
  obtain ⟨s, hs⟩ := exists_diag_conj_principalSubmatrix_lapMatrix_eq_signlessLapMatrix hbip R S
  rw [← hs, hookImmanantPoly_diag_conj]

/-- For any bipartite graph `G` and deleted vertex set `S`, the hook immanant of
`principalSubmatrix (G.lapMatrix R) S` equals that of
`principalSubmatrix (G.signlessLapMatrix R) S`. -/
theorem hookImmanant_principalSubmatrix_lapMatrix_eq_signlessLapMatrix [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite)
    {R : Type*} [CommRing R] (S : Finset V) (k : ℤ) :
    hookImmanant k (principalSubmatrix (G.lapMatrix R) S) =
      hookImmanant k (principalSubmatrix (G.signlessLapMatrix R) S) := by
  obtain ⟨s, hs⟩ := exists_diag_conj_principalSubmatrix_lapMatrix_eq_signlessLapMatrix hbip R S
  rw [← hs, hookImmanant_diag_conj]

/-- For every bipartite finite simple graph `G`, the hook immanantal polynomial of `G.lapMatrix R`
equals that of `G.signlessLapMatrix R`. -/
theorem hookImmanantPoly_lapMatrix_eq_signlessLapMatrix [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite) {R : Type*} [CommRing R]
    (k : ℤ) :
    hookImmanantPoly k (G.lapMatrix R) = hookImmanantPoly k (G.signlessLapMatrix R) := by
  obtain ⟨s, hs⟩ := exists_diag_conj_lapMatrix_eq_signlessLapMatrix hbip R
  rw [← hs, hookImmanantPoly_diag_conj]

/-- For every bipartite finite simple graph `G`, the hook immanant of `G.lapMatrix R` equals that
of `G.signlessLapMatrix R`. -/
theorem hookImmanant_lapMatrix_eq_signlessLapMatrix [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite) {R : Type*} [CommRing R]
    (k : ℤ) :
    hookImmanant k (G.lapMatrix R) = hookImmanant k (G.signlessLapMatrix R) := by
  obtain ⟨s, hs⟩ := exists_diag_conj_lapMatrix_eq_signlessLapMatrix hbip R
  rw [← hs, hookImmanant_diag_conj]

/-- For every bipartite finite simple graph `G`, the characteristic polynomial of `G.lapMatrix R`
equals that of `G.signlessLapMatrix R`. -/
theorem charpoly_lapMatrix_eq_signlessLapMatrix [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite) (R : Type*) [CommRing R] :
    (G.lapMatrix R).charpoly = (G.signlessLapMatrix R).charpoly := by
  obtain ⟨s, hs⟩ := exists_diag_conj_lapMatrix_eq_signlessLapMatrix hbip R
  rw [← hs, charpoly_diag_conj]

/-- For every bipartite finite simple graph `G`, the permanental polynomial of `G.lapMatrix R`
equals that of `G.signlessLapMatrix R`. -/
theorem permanentPoly_lapMatrix_eq_signlessLapMatrix [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite) (R : Type*) [CommRing R] :
    permanentPoly (G.lapMatrix R) = permanentPoly (G.signlessLapMatrix R) := by
  obtain ⟨s, hs⟩ := exists_diag_conj_lapMatrix_eq_signlessLapMatrix hbip R
  rw [← hs, permanentPoly_diag_conj]

/-- For every bipartite finite simple graph `G`, the permanent of `G.lapMatrix R` equals that of
`G.signlessLapMatrix R`. -/
theorem permanent_lapMatrix_eq_signlessLapMatrix [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite) (R : Type*) [CommRing R] :
    (G.lapMatrix R).permanent = (G.signlessLapMatrix R).permanent := by
  obtain ⟨s, hs⟩ := exists_diag_conj_lapMatrix_eq_signlessLapMatrix hbip R
  rw [← hs, permanent_diag_conj]

end BipartiteConjugation

section DirectedMatrices

variable {V : Type*}

/-- Out-degree diagonal matrix `D^+(D)` of a finite digraph `D` over `R`. -/
noncomputable def digraphOutDegMatrix (D : Digraph V) (R : Type*) [AddMonoidWithOne R] [Fintype V]
    [DecidableEq V] : Matrix V V R :=
  Matrix.diagonal fun v ↦ (D.outDegree v : R)

/-- Definitional unfolding of `digraphOutDegMatrix`. -/
theorem digraphOutDegMatrix_def (D : Digraph V) (R : Type*) [AddMonoidWithOne R] [Fintype V]
    [DecidableEq V] :
    digraphOutDegMatrix D R = Matrix.diagonal fun v ↦ (D.outDegree v : R) := by
  rfl

/-- Diagonal entry evaluation for `digraphOutDegMatrix`. -/
@[simp, grind =]
theorem digraphOutDegMatrix_apply_eq (D : Digraph V) (R : Type*) [AddMonoidWithOne R] [Fintype V]
    [DecidableEq V] (v : V) : digraphOutDegMatrix D R v v = D.outDegree v := by
  simp [digraphOutDegMatrix_def]

/-- Off-diagonal entry evaluation for `digraphOutDegMatrix`. -/
@[simp, grind =]
theorem digraphOutDegMatrix_apply_ne (D : Digraph V) (R : Type*) [AddMonoidWithOne R] [Fintype V]
    [DecidableEq V] {u v : V} (h : u ≠ v) : digraphOutDegMatrix D R u v = 0 := by
  simp [digraphOutDegMatrix_def, h]

/-- Linear combination matrix `H(D) = β • D^+(D) + γ • A(D)` of a finite digraph `D` over a
commutative ring `R`. -/
noncomputable def digraphLinearCombMatrix (D : Digraph V) {R : Type*} [CommRing R] [Fintype V]
    [DecidableEq V] (β γ : R) : Matrix V V R :=
  β • digraphOutDegMatrix D R + γ • D.adjMatrix R

/-- Definitional unfolding of `digraphLinearCombMatrix`. -/
theorem digraphLinearCombMatrix_def (D : Digraph V) {R : Type*} [CommRing R] [Fintype V]
    [DecidableEq V] (β γ : R) :
    digraphLinearCombMatrix D β γ = β • digraphOutDegMatrix D R + γ • D.adjMatrix R := by
  rfl

/-- Diagonal entry evaluation for `digraphLinearCombMatrix` of a loopless digraph. -/
@[simp, grind =]
theorem digraphLinearCombMatrix_apply_eq {D : Digraph V} (hloop : D.IsLoopless) {R : Type*}
    [CommRing R] [Fintype V] [DecidableEq V] (β γ : R) (v : V) :
    digraphLinearCombMatrix D β γ v v = β * D.outDegree v := by
  rw [digraphLinearCombMatrix_def]
  simp [Digraph.adjMatrix_apply_of_not_adj (hloop.not_adj_self v)]

/-- Off-diagonal entry evaluation for `digraphLinearCombMatrix`. -/
@[simp, grind =]
theorem digraphLinearCombMatrix_apply_ne (D : Digraph V) [DecidableRel D.Adj] {R : Type*}
    [CommRing R] [Fintype V] [DecidableEq V] (β γ : R) {u v : V} (h : u ≠ v) :
    digraphLinearCombMatrix D β γ u v = if D.Adj u v then γ else 0 := by
  rw [digraphLinearCombMatrix_def]; simp [h]

/-- Directed Laplacian matrix `L(D) = D^+(D) - A(D)` of a finite digraph `D`. -/
noncomputable def digraphLapMatrix (D : Digraph V) (R : Type*) [AddGroupWithOne R] [Fintype V]
    [DecidableEq V] : Matrix V V R :=
  digraphOutDegMatrix D R - D.adjMatrix R

/-- Definitional unfolding of `digraphLapMatrix`. -/
theorem digraphLapMatrix_def (D : Digraph V) (R : Type*) [AddGroupWithOne R] [Fintype V]
    [DecidableEq V] : digraphLapMatrix D R = digraphOutDegMatrix D R - D.adjMatrix R := by
  rfl

/-- Diagonal entry evaluation for `digraphLapMatrix` of a loopless digraph. -/
@[simp, grind =]
theorem digraphLapMatrix_apply_eq {D : Digraph V} (hloop : D.IsLoopless) (R : Type*)
    [AddGroupWithOne R] [Fintype V] [DecidableEq V] (v : V) :
    digraphLapMatrix D R v v = D.outDegree v := by
  rw [digraphLapMatrix_def]; simp [Digraph.adjMatrix_apply_of_not_adj (hloop.not_adj_self v)]

/-- Off-diagonal entry evaluation for `digraphLapMatrix`. -/
@[simp, grind =]
theorem digraphLapMatrix_apply_ne (D : Digraph V) [DecidableRel D.Adj] (R : Type*)
    [AddGroupWithOne R] [Fintype V] [DecidableEq V] {u v : V} (h : u ≠ v) :
    digraphLapMatrix D R u v = if D.Adj u v then -1 else 0 := by
  rw [digraphLapMatrix_def]; by_cases hadj : D.Adj u v <;> simp [h, hadj]

/-- Directed signless Laplacian matrix `Q(D) = D^+(D) + A(D)` of a finite digraph `D`. -/
noncomputable def digraphSignlessLapMatrix (D : Digraph V) (R : Type*) [AddMonoidWithOne R]
    [Fintype V] [DecidableEq V] : Matrix V V R :=
  digraphOutDegMatrix D R + D.adjMatrix R

/-- Definitional unfolding of `digraphSignlessLapMatrix`. -/
theorem digraphSignlessLapMatrix_def (D : Digraph V) (R : Type*) [AddMonoidWithOne R] [Fintype V]
    [DecidableEq V] : digraphSignlessLapMatrix D R = digraphOutDegMatrix D R + D.adjMatrix R := by
  rfl

/-- Diagonal entry evaluation for `digraphSignlessLapMatrix` of a loopless digraph. -/
@[simp, grind =]
theorem digraphSignlessLapMatrix_apply_eq {D : Digraph V} (hloop : D.IsLoopless) (R : Type*)
    [AddMonoidWithOne R] [Fintype V] [DecidableEq V] (v : V) :
    digraphSignlessLapMatrix D R v v = D.outDegree v := by
  rw [digraphSignlessLapMatrix_def]
  simp [Digraph.adjMatrix_apply_of_not_adj (hloop.not_adj_self v)]

/-- Off-diagonal entry evaluation for `digraphSignlessLapMatrix`. -/
@[simp, grind =]
theorem digraphSignlessLapMatrix_apply_ne (D : Digraph V) [DecidableRel D.Adj] (R : Type*)
    [AddMonoidWithOne R] [Fintype V] [DecidableEq V] {u v : V} (h : u ≠ v) :
    digraphSignlessLapMatrix D R u v = if D.Adj u v then 1 else 0 := by
  rw [digraphSignlessLapMatrix_def]; by_cases hadj : D.Adj u v <;> simp [h, hadj]

/-- Directed `A_α(D) = α • D^+(D) + (1 - α) • A(D)` matrix of a finite digraph `D`. -/
noncomputable def digraphAAlphaMatrix (D : Digraph V) {R : Type*} [CommRing R] [Fintype V]
    [DecidableEq V] (α : R) : Matrix V V R :=
  digraphLinearCombMatrix D α (1 - α)

/-- Definitional unfolding of `digraphAAlphaMatrix`. -/
theorem digraphAAlphaMatrix_def (D : Digraph V) {R : Type*} [CommRing R] [Fintype V]
    [DecidableEq V] (α : R) :
    digraphAAlphaMatrix D α = digraphLinearCombMatrix D α (1 - α) := by
  rfl

/-- Diagonal entry evaluation for `digraphAAlphaMatrix` of a loopless digraph. -/
@[simp, grind =]
theorem digraphAAlphaMatrix_apply_eq {D : Digraph V} (hloop : D.IsLoopless) {R : Type*}
    [CommRing R] [Fintype V] [DecidableEq V] (α : R) (v : V) :
    digraphAAlphaMatrix D α v v = α * D.outDegree v := by
  rw [digraphAAlphaMatrix_def, digraphLinearCombMatrix_apply_eq hloop]

/-- Off-diagonal entry evaluation for `digraphAAlphaMatrix`. -/
@[simp, grind =]
theorem digraphAAlphaMatrix_apply_ne (D : Digraph V) [DecidableRel D.Adj] {R : Type*}
    [CommRing R] [Fintype V] [DecidableEq V] (α : R) {u v : V} (h : u ≠ v) :
    digraphAAlphaMatrix D α u v = if D.Adj u v then 1 - α else 0 := by
  rw [digraphAAlphaMatrix_def, digraphLinearCombMatrix_apply_ne D α (1 - α) h]

/-- `digraphLinearCombMatrix D 0 1` equals `D.adjMatrix R`. -/
theorem digraphLinearCombMatrix_zero_one (D : Digraph V) (R : Type*) [CommRing R] [Fintype V]
    [DecidableEq V] : digraphLinearCombMatrix D (0 : R) 1 = D.adjMatrix R := by
  simp [digraphLinearCombMatrix_def]

/-- `digraphLinearCombMatrix D 1 (-1)` equals `digraphLapMatrix D R`. -/
theorem digraphLinearCombMatrix_one_neg_one (D : Digraph V) (R : Type*) [CommRing R] [Fintype V]
    [DecidableEq V] : digraphLinearCombMatrix D (1 : R) (-1) = digraphLapMatrix D R := by
  ext i j; simp [digraphLinearCombMatrix_def, digraphLapMatrix_def, sub_eq_add_neg]

/-- `digraphLinearCombMatrix D 1 1` equals `digraphSignlessLapMatrix D R`. -/
theorem digraphLinearCombMatrix_one_one (D : Digraph V) (R : Type*) [CommRing R] [Fintype V]
    [DecidableEq V] : digraphLinearCombMatrix D (1 : R) 1 = digraphSignlessLapMatrix D R := by
  simp [digraphLinearCombMatrix_def, digraphSignlessLapMatrix_def]

/-- `digraphLinearCombMatrix D α (1 - α)` equals `digraphAAlphaMatrix D α`. -/
theorem digraphLinearCombMatrix_aAlpha (D : Digraph V) {R : Type*} [CommRing R] [Fintype V]
    [DecidableEq V] (α : R) :
    digraphLinearCombMatrix D α (1 - α) = digraphAAlphaMatrix D α :=
  (digraphAAlphaMatrix_def D α).symm

end DirectedMatrices

section DeleteArc

variable {V : Type*}

/-- Deleting an arc preserves looplessness. -/
theorem isLoopless_deleteArc {D : Digraph V} (h : D.IsLoopless) (u v : V) :
    (D.deleteArc u v).IsLoopless :=
  h.anti (Digraph.deleteArc_le D u v)

/-- Deleting an arc `(v, u)` whose tail `v` lies in `S` leaves
`principalSubmatrix (digraphLinearCombMatrix D β γ) S` unchanged. -/
theorem principalSubmatrix_digraphLinearCombMatrix_deleteArc [Fintype V] [DecidableEq V]
    (D : Digraph V) {R : Type*} [CommRing R] (β γ : R) {S : Finset V} {v u : V} (hv : v ∈ S) :
    principalSubmatrix (digraphLinearCombMatrix (D.deleteArc v u) β γ) S =
      principalSubmatrix (digraphLinearCombMatrix D β γ) S := by
  classical
  ext i j
  have hiv : i.1 ≠ v := fun h ↦ i.2 (h ▸ hv)
  have hadj : (D.deleteArc v u).Adj i.1 j.1 ↔ D.Adj i.1 j.1 := by
    rw [Digraph.deleteArc_adj]; simp [hiv]
  have hA : (D.deleteArc v u).adjMatrix R i.1 j.1 = D.adjMatrix R i.1 j.1 := by
    simp only [Digraph.adjMatrix_apply, hadj]
  simp only [principalSubmatrix_apply, digraphLinearCombMatrix_def, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, hA]
  by_cases hij : i = j
  · subst hij; simp [Digraph.outDegree_deleteArc_of_ne hiv]
  · have hij' : i.1 ≠ j.1 := Subtype.coe_ne_coe.mpr hij; simp [hij']

end DeleteArc

end Papers.arxiv_2508_17743
