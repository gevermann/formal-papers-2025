module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingzeng Wu, Wenwei Zhang, and Hong-Jian Lai
   (arXiv metadata lists Tingzeng Wu), "Two identities of hook immanantal polynomials of (di)graphs
   and their applications" (arXiv metadata title: "On the edge reconstruction of the second
   immanantal polynomials of undirected graph and digraph"), arXiv:2507.14607v1,
   https://arxiv.org/abs/2507.14607. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Laplacian
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import PaperLib.RepresentationTheory.SymmetricGroup.HookImmanant
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Definitions for Hook Immanantal Polynomial Identities of Graphs and Digraphs

This module defines the paper-specific matrix zeroing/keeping operations, principal and deleted
submatrix extractors, combinatorial graph and digraph hook immanantal polynomials, rim-hook
endpoint-deleted polynomials, and polynomial reconstruction decks inside
`namespace Papers.arxiv_2507_14607`, using only standard Lean axioms.

## Main definitions

- **Matrix operations**: `zeroEntry`, `zeroSymEntry`, `keepEntry`, `principalSubmatrix`,
  `complPrincipalSubmatrix`, `deleteRowCol`, `deleteTwoRowCol`.
- **Combinatorial matrices and hook polynomials**: `CombMatrixKind`, `digraphCombMatrix`,
  `graphCombMatrix`, `digraphHookPoly`, `graphHookPoly`, `deleteTwoVertices`, `graphHorizRimPoly`,
  `graphVertRimPoly`, `graphHorizRimPolySym2`, `graphVertRimPolySym2`.
- **Reconstruction decks**: `digraphPolyDeck`, `graphEdgePolyDeck`, `graphHorizRimDeck`,
  `graphVertRimDeck`.
-/

namespace Papers.arxiv_2507_14607

open Polynomial
open scoped Matrix

public section

/-! ### Matrix Zeroing, Keeping, and Principal Submatrix Operations -/

section MatrixOps

variable {ι R : Type*}

/-- The matrix obtained from `B` by replacing entry `(i, j)` with `0` and leaving all other
entries unchanged. -/
def zeroEntry [DecidableEq ι] [Zero R] (B : Matrix ι ι R) (i j : ι) : Matrix ι ι R :=
  Matrix.of fun s t ↦ if s = i ∧ t = j then 0 else B s t

/-- Definitional unfolding of `zeroEntry`. -/
theorem zeroEntry_def [DecidableEq ι] [Zero R] (B : Matrix ι ι R) (i j : ι) :
    zeroEntry B i j = Matrix.of fun s t ↦ if s = i ∧ t = j then 0 else B s t := by
  rfl

/-- Entrywise evaluation of `zeroEntry`. -/
@[simp, grind =]
theorem zeroEntry_apply [DecidableEq ι] [Zero R] (B : Matrix ι ι R) (i j s t : ι) :
    zeroEntry B i j s t = if s = i ∧ t = j then 0 else B s t := by
  rfl

/-- The `(i, j)` entry of `zeroEntry B i j` is `0`. -/
theorem zeroEntry_apply_same [DecidableEq ι] [Zero R] (B : Matrix ι ι R) (i j : ι) :
    zeroEntry B i j i j = 0 := by
  simp

/-- Away from `(i, j)`, `zeroEntry B i j` agrees with `B`. -/
theorem zeroEntry_apply_ne [DecidableEq ι] [Zero R] (B : Matrix ι ι R) {i j s t : ι}
    (h : s ≠ i ∨ t ≠ j) : zeroEntry B i j s t = B s t := by
  rw [zeroEntry_apply, ite_eq_right]
  rintro ⟨rfl, rfl⟩
  exact h.elim (fun hs ↦ hs rfl) (fun ht ↦ ht rfl)

/-- Zeroing an entry that is already `0` leaves `B` unchanged. -/
theorem zeroEntry_eq_self_of_eq_zero [DecidableEq ι] [Zero R] {B : Matrix ι ι R} {i j : ι}
    (h : B i j = 0) : zeroEntry B i j = B := by
  ext s t
  rw [zeroEntry_apply]
  split_ifs with hst
  · rcases hst with ⟨rfl, rfl⟩; exact h.symm
  · rfl

/-- Zeroing entry `(i, j)` is subtracting the single-entry matrix `Matrix.single i j (B i j)`. -/
theorem zeroEntry_eq_sub_single [DecidableEq ι] [AddGroup R] (B : Matrix ι ι R) (i j : ι) :
    zeroEntry B i j = B - Matrix.single i j (B i j) := by
  ext s t
  rw [zeroEntry_apply, Matrix.sub_apply, Matrix.single]
  split_ifs with hst
  · rcases hst with ⟨rfl, rfl⟩; simp
  · have hst' : ¬(i = s ∧ j = t) := fun ⟨h1, h2⟩ ↦ hst ⟨h1.symm, h2.symm⟩
    simp [hst']

/-- Zeroing entry `(i, j)` is adding `Matrix.single i j (-B i j)`. -/
theorem zeroEntry_eq_add_single_neg [DecidableEq ι] [AddGroup R] (B : Matrix ι ι R) (i j : ι) :
    zeroEntry B i j = B + Matrix.single i j (-B i j) := by
  ext s t
  rw [zeroEntry_apply, Matrix.add_apply, Matrix.single]
  split_ifs with hst
  · rcases hst with ⟨rfl, rfl⟩; simp
  · have hst' : ¬(i = s ∧ j = t) := fun ⟨h1, h2⟩ ↦ hst ⟨h1.symm, h2.symm⟩
    simp [hst']

/-- Adding back `Matrix.single i j (B i j)` recovers `B` from `zeroEntry B i j`. -/
theorem zeroEntry_add_single [DecidableEq ι] [AddGroup R] (B : Matrix ι ι R) (i j : ι) :
    zeroEntry B i j + Matrix.single i j (B i j) = B := by
  rw [zeroEntry_eq_sub_single, sub_add_cancel]

/-- The matrix obtained from `B` by replacing entries `(i, j)` and `(j, i)` with `0` and leaving
all other entries unchanged. -/
def zeroSymEntry [DecidableEq ι] [Zero R] (B : Matrix ι ι R) (i j : ι) : Matrix ι ι R :=
  Matrix.of fun s t ↦ if (s = i ∧ t = j) ∨ (s = j ∧ t = i) then 0 else B s t

/-- Definitional unfolding of `zeroSymEntry`. -/
theorem zeroSymEntry_def [DecidableEq ι] [Zero R] (B : Matrix ι ι R) (i j : ι) :
    zeroSymEntry B i j =
      Matrix.of fun s t ↦ if (s = i ∧ t = j) ∨ (s = j ∧ t = i) then 0 else B s t := by
  rfl

/-- Entrywise evaluation of `zeroSymEntry`. -/
@[simp, grind =]
theorem zeroSymEntry_apply [DecidableEq ι] [Zero R] (B : Matrix ι ι R) (i j s t : ι) :
    zeroSymEntry B i j s t =
      if (s = i ∧ t = j) ∨ (s = j ∧ t = i) then 0 else B s t := by
  rfl

/-- On the diagonal `i = j`, `zeroSymEntry B i i` agrees with `zeroEntry B i i`. -/
@[simp]
theorem zeroSymEntry_self [DecidableEq ι] [Zero R] (B : Matrix ι ι R) (i : ι) :
    zeroSymEntry B i i = zeroEntry B i i := by
  ext s t
  simp [zeroSymEntry_apply, zeroEntry_apply]

/-- `zeroSymEntry` is symmetric in its index pair `(i, j)`. -/
theorem zeroSymEntry_comm [DecidableEq ι] [Zero R] (B : Matrix ι ι R) (i j : ι) :
    zeroSymEntry B i j = zeroSymEntry B j i := by
  ext s t
  simp only [zeroSymEntry_apply, or_comm]

/-- Zeroing both `(i, j)` and `(j, i)` leaves `B` unchanged when both entries are `0`. -/
theorem zeroSymEntry_eq_self_of_eq_zero [DecidableEq ι] [Zero R] {B : Matrix ι ι R} {i j : ι}
    (h₁ : B i j = 0) (h₂ : B j i = 0) : zeroSymEntry B i j = B := by
  ext s t
  rw [zeroSymEntry_apply]
  split_ifs with hst
  · rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h₁.symm
    · exact h₂.symm
  · rfl

/-- `zeroSymEntry B i j` equals applying `zeroEntry` at `(i, j)` and then at `(j, i)`. -/
theorem zeroSymEntry_eq_zeroEntry_zeroEntry [DecidableEq ι] [Zero R] (B : Matrix ι ι R)
    (i j : ι) : zeroSymEntry B i j = zeroEntry (zeroEntry B i j) j i := by
  ext s t
  simp only [zeroSymEntry_apply, zeroEntry_apply]
  split_ifs <;> tauto

/-- The matrix obtained from `B` by keeping entry `(i, j)` and all entries outside row `i` and
column `j`, and setting all remaining entries in row `i` or column `j` to `0`. -/
def keepEntry [DecidableEq ι] [Zero R] (B : Matrix ι ι R) (i j : ι) : Matrix ι ι R :=
  Matrix.of fun s t ↦ if (s = i ∧ t = j) ∨ (s ≠ i ∧ t ≠ j) then B s t else 0

/-- Definitional unfolding of `keepEntry`. -/
theorem keepEntry_def [DecidableEq ι] [Zero R] (B : Matrix ι ι R) (i j : ι) :
    keepEntry B i j =
      Matrix.of fun s t ↦ if (s = i ∧ t = j) ∨ (s ≠ i ∧ t ≠ j) then B s t else 0 := by
  rfl

/-- Entrywise evaluation of `keepEntry`. -/
@[simp, grind =]
theorem keepEntry_apply [DecidableEq ι] [Zero R] (B : Matrix ι ι R) (i j s t : ι) :
    keepEntry B i j s t =
      if (s = i ∧ t = j) ∨ (s ≠ i ∧ t ≠ j) then B s t else 0 := by
  rfl

/-- The `(i, j)` entry of `keepEntry B i j` equals `B i j`. -/
theorem keepEntry_apply_same [DecidableEq ι] [Zero R] (B : Matrix ι ι R) (i j : ι) :
    keepEntry B i j i j = B i j := by
  simp

/-- Entries outside row `i` and column `j` are preserved by `keepEntry B i j`. -/
theorem keepEntry_apply_ne_ne [DecidableEq ι] [Zero R] (B : Matrix ι ι R) {i j s t : ι}
    (hs : s ≠ i) (ht : t ≠ j) : keepEntry B i j s t = B s t := by
  simp [keepEntry_apply, hs, ht]

/-- Every entry in row `i` other than column `j` vanishes in `keepEntry B i j`. -/
theorem keepEntry_apply_row_ne [DecidableEq ι] [Zero R] (B : Matrix ι ι R) {i j t : ι}
    (ht : t ≠ j) : keepEntry B i j i t = 0 := by
  simp [keepEntry_apply, ht]

/-- Every entry in column `j` other than row `i` vanishes in `keepEntry B i j`. -/
theorem keepEntry_apply_col_ne [DecidableEq ι] [Zero R] (B : Matrix ι ι R) {i j s : ι}
    (hs : s ≠ i) : keepEntry B i j s j = 0 := by
  simp [keepEntry_apply, hs]

/-- Transposing `keepEntry B i j` swaps the distinguished indices `(i, j)`. -/
theorem keepEntry_transpose [DecidableEq ι] [Zero R] (B : Matrix ι ι R) (i j : ι) :
    (keepEntry B i j)ᵀ = keepEntry Bᵀ j i := by
  ext s t
  simp only [Matrix.transpose_apply, keepEntry_apply]
  congr 1
  exact propext (by tauto)

/-- The principal submatrix of `B` indexed by rows and columns in `s`. -/
def principalSubmatrix (B : Matrix ι ι R) (s : Finset ι) : Matrix s s R :=
  B.submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `principalSubmatrix`. -/
theorem principalSubmatrix_def (B : Matrix ι ι R) (s : Finset ι) :
    principalSubmatrix B s = B.submatrix Subtype.val Subtype.val := by
  rfl

/-- Entrywise evaluation of `principalSubmatrix`. -/
@[simp, grind =]
theorem principalSubmatrix_apply (B : Matrix ι ι R) (s : Finset ι) (x y : s) :
    principalSubmatrix B s x y = B x.1 y.1 := by
  rfl

/-- The complementary principal submatrix of `B` obtained by deleting all rows and columns in `s`.
-/
def complPrincipalSubmatrix (B : Matrix ι ι R) (s : Finset ι) :
    Matrix {x : ι // x ∉ s} {x : ι // x ∉ s} R :=
  B.submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `complPrincipalSubmatrix`. -/
theorem complPrincipalSubmatrix_def (B : Matrix ι ι R) (s : Finset ι) :
    complPrincipalSubmatrix B s = B.submatrix Subtype.val Subtype.val := by
  rfl

/-- Entrywise evaluation of `complPrincipalSubmatrix`. -/
@[simp, grind =]
theorem complPrincipalSubmatrix_apply (B : Matrix ι ι R) (s : Finset ι)
    (x y : {x : ι // x ∉ s}) : complPrincipalSubmatrix B s x y = B x.1 y.1 := by
  rfl

/-- The principal submatrix of `B` obtained by deleting row `i` and column `i`. -/
def deleteRowCol (B : Matrix ι ι R) (i : ι) : Matrix {x : ι // x ≠ i} {x : ι // x ≠ i} R :=
  B.submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `deleteRowCol`. -/
theorem deleteRowCol_def (B : Matrix ι ι R) (i : ι) :
    deleteRowCol B i = B.submatrix Subtype.val Subtype.val := by
  rfl

/-- Entrywise evaluation of `deleteRowCol`. -/
@[simp, grind =]
theorem deleteRowCol_apply (B : Matrix ι ι R) (i : ι) (x y : {x : ι // x ≠ i}) :
    deleteRowCol B i x y = B x.1 y.1 := by
  rfl

/-- The principal submatrix of `B` obtained by deleting rows and columns `i` and `j`. -/
def deleteTwoRowCol (B : Matrix ι ι R) (i j : ι) :
    Matrix {x : ι // x ≠ i ∧ x ≠ j} {x : ι // x ≠ i ∧ x ≠ j} R :=
  B.submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `deleteTwoRowCol`. -/
theorem deleteTwoRowCol_def (B : Matrix ι ι R) (i j : ι) :
    deleteTwoRowCol B i j = B.submatrix Subtype.val Subtype.val := by
  rfl

/-- Entrywise evaluation of `deleteTwoRowCol`. -/
@[simp, grind =]
theorem deleteTwoRowCol_apply (B : Matrix ι ι R) (i j : ι) (x y : {x : ι // x ≠ i ∧ x ≠ j}) :
    deleteTwoRowCol B i j x y = B x.1 y.1 := by
  rfl

/-- Deleting rows and columns `i` and `j` commutes with forming the characteristic matrix
`xI - B`. -/
theorem deleteTwoRowCol_charmatrix [Fintype ι] [DecidableEq ι] [CommRing R] (B : Matrix ι ι R)
    (i j : ι) : deleteTwoRowCol B.charmatrix i j = (deleteTwoRowCol B i j).charmatrix := by
  ext x y
  simp only [deleteTwoRowCol_apply, Matrix.charmatrix_apply]
  by_cases h : x = y
  · subst h; simp
  · have hval : x.1 ≠ y.1 := fun hv ↦ h (Subtype.ext hv)
    simp [h, hval]

end MatrixOps

/-! ### Combinatorial Graph and Digraph Matrices and Hook Immanantal Polynomials -/

section CombMatrices

variable {V W R : Type*}

/-- Selector for the three combinatorial graph/digraph matrices: adjacency `A`, Laplacian `L`,
and signless Laplacian `Q`. -/
inductive CombMatrixKind where
  /-- Adjacency matrix `A`. -/
  | adj
  /-- Laplacian matrix `L = D - A`. -/
  | lap
  /-- Signless Laplacian matrix `Q = D + A`. -/
  | signlessLap
  deriving DecidableEq, Repr

/-- The combinatorial matrix (`A`, `L`, or `Q`) of a finite digraph `D` over `R`. -/
noncomputable def digraphCombMatrix (kind : CombMatrixKind) (D : Digraph V) (R : Type*)
    [AddGroupWithOne R] [Fintype V] [DecidableEq V] : Matrix V V R :=
  match kind with
  | .adj => D.adjMatrix R
  | .lap => D.lapMatrix R
  | .signlessLap => D.signlessLapMatrix R

/-- The `.adj` combinatorial matrix of `D` is `D.adjMatrix R`. -/
@[simp]
theorem digraphCombMatrix_adj (D : Digraph V) (R : Type*)
    [AddGroupWithOne R] [Fintype V] [DecidableEq V] :
    digraphCombMatrix .adj D R = D.adjMatrix R := by
  rfl

/-- The `.lap` combinatorial matrix of `D` is `D.lapMatrix R`. -/
@[simp]
theorem digraphCombMatrix_lap (D : Digraph V) (R : Type*)
    [AddGroupWithOne R] [Fintype V] [DecidableEq V] :
    digraphCombMatrix .lap D R = D.lapMatrix R := by
  rfl

/-- The `.signlessLap` combinatorial matrix of `D` is `D.signlessLapMatrix R`. -/
@[simp]
theorem digraphCombMatrix_signlessLap (D : Digraph V) (R : Type*)
    [AddGroupWithOne R] [Fintype V] [DecidableEq V] :
    digraphCombMatrix .signlessLap D R = D.signlessLapMatrix R := by
  rfl

/-- A digraph isomorphism reindexes every combinatorial matrix `A`, `L`, `Q`. -/
theorem digraphCombMatrix_reindex [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [AddGroupWithOne R] {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (kind : CombMatrixKind) :
    (digraphCombMatrix kind D R).reindex φ.toEquiv φ.toEquiv = digraphCombMatrix kind E R := by
  cases kind with
  | adj => exact D.adjMatrix_reindex φ R
  | lap => exact D.lapMatrix_reindex φ R
  | signlessLap => exact D.signlessLapMatrix_reindex φ R

/-- The combinatorial matrix (`A`, `L`, or `Q`) of a finite simple graph `G` over `R`. -/
def graphCombMatrix (kind : CombMatrixKind) (G : SimpleGraph V) (R : Type*)
    [AddGroupWithOne R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : Matrix V V R :=
  match kind with
  | .adj => G.adjMatrix R
  | .lap => G.lapMatrix R
  | .signlessLap => G.signlessLapMatrix R

/-- The `.adj` combinatorial matrix of `G` is `G.adjMatrix R`. -/
@[simp]
theorem graphCombMatrix_adj (G : SimpleGraph V) (R : Type*)
    [AddGroupWithOne R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    graphCombMatrix .adj G R = G.adjMatrix R := by
  rfl

/-- The `.lap` combinatorial matrix of `G` is `G.lapMatrix R`. -/
@[simp]
theorem graphCombMatrix_lap (G : SimpleGraph V) (R : Type*)
    [AddGroupWithOne R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    graphCombMatrix .lap G R = G.lapMatrix R := by
  rfl

/-- The `.signlessLap` combinatorial matrix of `G` is `G.signlessLapMatrix R`. -/
@[simp]
theorem graphCombMatrix_signlessLap (G : SimpleGraph V) (R : Type*)
    [AddGroupWithOne R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    graphCombMatrix .signlessLap G R = G.signlessLapMatrix R := by
  rfl

private theorem simpleGraph_adjMatrix_reindex [AddGroupWithOne R]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : (G.adjMatrix R).reindex e.toEquiv e.toEquiv = H.adjMatrix R := by
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply]
  have h : G.Adj (e.symm u) (e.symm v) ↔ H.Adj u v := by
    simpa using (e.map_rel_iff (a := e.symm u) (b := e.symm v)).symm
  split_ifs with h1 h2
  · rfl
  · exact (h2 (h.mp h1)).elim
  · exfalso; exact h1 (h.mpr ‹_›)
  · rfl

private theorem simpleGraph_degMatrix_reindex [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] [AddGroupWithOne R] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    (G.degMatrix R).reindex e.toEquiv e.toEquiv = H.degMatrix R := by
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    exact congrArg (Nat.cast : ℕ → R) (e.symm.degree_eq u)
  · simp [huv]

/-- A simple graph isomorphism reindexes every combinatorial matrix `A`, `L`, `Q`. -/
theorem graphCombMatrix_reindex [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [AddGroupWithOne R] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (kind : CombMatrixKind) :
    (graphCombMatrix kind G R).reindex e.toEquiv e.toEquiv = graphCombMatrix kind H R := by
  cases kind with
  | adj => exact simpleGraph_adjMatrix_reindex e
  | lap =>
    change (G.lapMatrix R).reindex e.toEquiv e.toEquiv = H.lapMatrix R
    rw [SimpleGraph.lapMatrix, SimpleGraph.lapMatrix]
    ext u v
    have hadj := congr_fun (congr_fun (simpleGraph_adjMatrix_reindex (R := R) e) u) v
    have hdeg := congr_fun (congr_fun (simpleGraph_degMatrix_reindex (R := R) e) u) v
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply] using
      congrArg₂ (· - ·) hdeg hadj
  | signlessLap => exact e.reindex_signlessLapMatrix R

/-- The `k`-th hook immanantal polynomial `d_k(xI - M)` of a digraph combinatorial matrix `M`. -/
noncomputable def digraphHookPoly (kind : CombMatrixKind) (k : ℕ) (D : Digraph V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] : Polynomial R :=
  (digraphCombMatrix kind D R).hookImmanantPoly k

/-- Definitional unfolding of `digraphHookPoly`. -/
theorem digraphHookPoly_def (kind : CombMatrixKind) (k : ℕ) (D : Digraph V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] :
    digraphHookPoly kind k D R = (digraphCombMatrix kind D R).hookImmanantPoly k := by
  rfl

/-- The adjacency hook immanantal polynomial of `D`. -/
@[simp]
theorem digraphHookPoly_adj (k : ℕ) (D : Digraph V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] :
    digraphHookPoly .adj k D R = (D.adjMatrix R).hookImmanantPoly k := by
  rfl

/-- The Laplacian hook immanantal polynomial of `D`. -/
@[simp]
theorem digraphHookPoly_lap (k : ℕ) (D : Digraph V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] :
    digraphHookPoly .lap k D R = (D.lapMatrix R).hookImmanantPoly k := by
  rfl

/-- The signless Laplacian hook immanantal polynomial of `D`. -/
@[simp]
theorem digraphHookPoly_signlessLap (k : ℕ) (D : Digraph V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] :
    digraphHookPoly .signlessLap k D R = (D.signlessLapMatrix R).hookImmanantPoly k := by
  rfl

/-- Isomorphic digraphs have equal hook immanantal polynomials for every `kind` and `k`. -/
theorem digraphHookPoly_iso [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [CommRing R]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (kind : CombMatrixKind) (k : ℕ) :
    digraphHookPoly kind k D R = digraphHookPoly kind k E R := by
  rw [digraphHookPoly_def, digraphHookPoly_def, ← digraphCombMatrix_reindex φ kind,
    Matrix.hookImmanantPoly_reindex]

/-- The `k`-th hook immanantal polynomial `d_k(xI - M)` of a simple graph combinatorial matrix `M`.
-/
noncomputable def graphHookPoly (kind : CombMatrixKind) (k : ℕ) (G : SimpleGraph V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : Polynomial R :=
  (graphCombMatrix kind G R).hookImmanantPoly k

/-- Definitional unfolding of `graphHookPoly`. -/
theorem graphHookPoly_def (kind : CombMatrixKind) (k : ℕ) (G : SimpleGraph V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    graphHookPoly kind k G R = (graphCombMatrix kind G R).hookImmanantPoly k := by
  rfl

/-- The adjacency hook immanantal polynomial of `G`. -/
@[simp]
theorem graphHookPoly_adj (k : ℕ) (G : SimpleGraph V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    graphHookPoly .adj k G R = (G.adjMatrix R).hookImmanantPoly k := by
  rfl

/-- The Laplacian hook immanantal polynomial of `G`. -/
@[simp]
theorem graphHookPoly_lap (k : ℕ) (G : SimpleGraph V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    graphHookPoly .lap k G R = (G.lapMatrix R).hookImmanantPoly k := by
  rfl

/-- The signless Laplacian hook immanantal polynomial of `G`. -/
@[simp]
theorem graphHookPoly_signlessLap (k : ℕ) (G : SimpleGraph V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    graphHookPoly .signlessLap k G R = (G.signlessLapMatrix R).hookImmanantPoly k := by
  rfl

/-- `graphHookPoly` is independent of the choice of `DecidableRel G.Adj` instance. -/
theorem graphHookPoly_congr [CommRing R] [Fintype V] [DecidableEq V]
    (kind : CombMatrixKind) (k : ℕ) (G : SimpleGraph V) (d₁ d₂ : DecidableRel G.Adj) :
    @graphHookPoly V kind k G R _ _ _ d₁ = @graphHookPoly V kind k G R _ _ _ d₂ := by
  congr!

/-- Isomorphic simple graphs have equal hook immanantal polynomials for every `kind` and `k`. -/
theorem graphHookPoly_iso [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [CommRing R]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (kind : CombMatrixKind) (k : ℕ) :
    graphHookPoly kind k G R = graphHookPoly kind k H R := by
  rw [graphHookPoly_def, graphHookPoly_def, ← graphCombMatrix_reindex e kind,
    Matrix.hookImmanantPoly_reindex]

/-- The induced subgraph `G - u - v` obtained from `G` by deleting vertices `u` and `v`. -/
def deleteTwoVertices (G : SimpleGraph V) (u v : V) : SimpleGraph {x : V // x ≠ u ∧ x ≠ v} :=
  G.induce {x : V | x ≠ u ∧ x ≠ v}

/-- Definitional unfolding of `deleteTwoVertices`. -/
theorem deleteTwoVertices_def (G : SimpleGraph V) (u v : V) :
    deleteTwoVertices G u v = G.induce {x : V | x ≠ u ∧ x ≠ v} := by
  rfl

/-- Adjacency in `deleteTwoVertices G u v` is inherited directly from `G`. -/
@[simp, grind =]
theorem deleteTwoVertices_adj (G : SimpleGraph V) (u v : V) (x y : {x : V // x ≠ u ∧ x ≠ v}) :
    (deleteTwoVertices G u v).Adj x y ↔ G.Adj x.1 y.1 := by
  rfl

/-- Decidability of adjacency in `deleteTwoVertices G u v` inherited from `G`. -/
instance instDecidableRelDeleteTwoVertices (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    DecidableRel (deleteTwoVertices G u v).Adj :=
  fun x y ↦ decidable_of_iff (G.Adj x.1 y.1) (deleteTwoVertices_adj G u v x y).symm

/-- Deleting rows and columns `u, v` from `G.adjMatrix R` gives the adjacency matrix of
`deleteTwoVertices G u v`. -/
theorem deleteTwoRowCol_adjMatrix [Zero R] [One R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : deleteTwoRowCol (G.adjMatrix R) u v = (deleteTwoVertices G u v).adjMatrix R := by
  ext x y
  simp [deleteTwoRowCol_apply, SimpleGraph.adjMatrix_apply]

/-- Deleting rows and columns `u, v` from `(G.adjMatrix R).charmatrix` gives the characteristic
matrix of `(deleteTwoVertices G u v).adjMatrix R`. -/
theorem deleteTwoRowCol_charmatrix_adjMatrix [Fintype V] [DecidableEq V] [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    deleteTwoRowCol (G.adjMatrix R).charmatrix u v =
      ((deleteTwoVertices G u v).adjMatrix R).charmatrix := by
  rw [deleteTwoRowCol_charmatrix, deleteTwoRowCol_adjMatrix]

/-- The horizontal 2-rim-hook endpoint-deleted polynomial of `G` at `(u, v)`, obtained by removing
a horizontal domino from the hook partition `(k, 1^{n-k})` (`0` when `k < 2`). -/
noncomputable def graphHorizRimPoly (k : ℕ) (G : SimpleGraph V) (u v : V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : Polynomial R :=
  if 2 ≤ k then ((deleteTwoVertices G u v).adjMatrix R).hookImmanantPoly (k - 2) else 0

/-- Definitional unfolding of `graphHorizRimPoly`. -/
theorem graphHorizRimPoly_def (k : ℕ) (G : SimpleGraph V) (u v : V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    graphHorizRimPoly k G u v R =
      if 2 ≤ k then ((deleteTwoVertices G u v).adjMatrix R).hookImmanantPoly (k - 2) else 0 := by
  rfl

/-- The vertical 2-rim-hook endpoint-deleted polynomial of `G` at `(u, v)`, obtained by removing a
vertical domino from the hook partition `(k, 1^{n-k})` (yielding `1` for the empty partition when
`n = 2` and `k = 1`). -/
noncomputable def graphVertRimPoly (k : ℕ) (G : SimpleGraph V) (u v : V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : Polynomial R :=
  if Fintype.card {x : V // x ≠ u ∧ x ≠ v} = 0 ∧ k = 1 then 1
  else ((deleteTwoVertices G u v).adjMatrix R).hookImmanantPoly k

/-- Definitional unfolding of `graphVertRimPoly`. -/
theorem graphVertRimPoly_def (k : ℕ) (G : SimpleGraph V) (u v : V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    graphVertRimPoly k G u v R =
      if Fintype.card {x : V // x ≠ u ∧ x ≠ v} = 0 ∧ k = 1 then 1
      else ((deleteTwoVertices G u v).adjMatrix R).hookImmanantPoly k := by
  rfl

private def deleteTwoEquivSwap (u v : V) :
    {x : V // x ≠ u ∧ x ≠ v} ≃ {x : V // x ≠ v ∧ x ≠ u} where
  toFun x := ⟨x.1, x.2.2, x.2.1⟩
  invFun x := ⟨x.1, x.2.2, x.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem deleteTwoVertices_adjMatrix_reindex_swap [Zero R] [One R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    ((deleteTwoVertices G u v).adjMatrix R).reindex
        (deleteTwoEquivSwap u v) (deleteTwoEquivSwap u v) =
      (deleteTwoVertices G v u).adjMatrix R := by
  ext x y
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply,
    deleteTwoEquivSwap]

/-- `graphHorizRimPoly` is symmetric in the endpoint pair `(u, v)`. -/
theorem graphHorizRimPoly_comm (k : ℕ) (G : SimpleGraph V) (u v : V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    graphHorizRimPoly k G u v R = graphHorizRimPoly k G v u R := by
  simp only [graphHorizRimPoly_def]
  split_ifs
  · rw [← deleteTwoVertices_adjMatrix_reindex_swap (R := R) G u v,
      Matrix.hookImmanantPoly_reindex]
  · rfl

/-- `graphVertRimPoly` is symmetric in the endpoint pair `(u, v)`. -/
theorem graphVertRimPoly_comm (k : ℕ) (G : SimpleGraph V) (u v : V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    graphVertRimPoly k G u v R = graphVertRimPoly k G v u R := by
  have hcard :
      Fintype.card {x : V // x ≠ u ∧ x ≠ v} = Fintype.card {x : V // x ≠ v ∧ x ≠ u} :=
    Fintype.card_congr (deleteTwoEquivSwap u v)
  simp only [graphVertRimPoly_def, hcard]
  split_ifs
  · rfl
  · rw [← deleteTwoVertices_adjMatrix_reindex_swap (R := R) G u v,
      Matrix.hookImmanantPoly_reindex]

/-- The horizontal 2-rim-hook endpoint-deleted polynomial lifted to unordered pairs `e : Sym2 V`.
-/
noncomputable def graphHorizRimPolySym2 (k : ℕ) (G : SimpleGraph V) (e : Sym2 V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : Polynomial R :=
  Sym2.lift ⟨fun u v ↦ graphHorizRimPoly k G u v R, fun u v ↦ graphHorizRimPoly_comm k G u v R⟩ e

/-- Definitional unfolding of `graphHorizRimPolySym2`. -/
theorem graphHorizRimPolySym2_def (k : ℕ) (G : SimpleGraph V) (e : Sym2 V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    graphHorizRimPolySym2 k G e R =
      Sym2.lift
        ⟨fun u v ↦ graphHorizRimPoly k G u v R, fun u v ↦ graphHorizRimPoly_comm k G u v R⟩ e := by
  rfl

/-- Evaluation of `graphHorizRimPolySym2` on `s(u, v)`. -/
@[simp, grind =]
theorem graphHorizRimPolySym2_mk (k : ℕ) (G : SimpleGraph V) (u v : V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    graphHorizRimPolySym2 k G s(u, v) R = graphHorizRimPoly k G u v R := by
  rfl

/-- The vertical 2-rim-hook endpoint-deleted polynomial lifted to unordered pairs `e : Sym2 V`. -/
noncomputable def graphVertRimPolySym2 (k : ℕ) (G : SimpleGraph V) (e : Sym2 V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : Polynomial R :=
  Sym2.lift ⟨fun u v ↦ graphVertRimPoly k G u v R, fun u v ↦ graphVertRimPoly_comm k G u v R⟩ e

/-- Definitional unfolding of `graphVertRimPolySym2`. -/
theorem graphVertRimPolySym2_def (k : ℕ) (G : SimpleGraph V) (e : Sym2 V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    graphVertRimPolySym2 k G e R =
      Sym2.lift
        ⟨fun u v ↦ graphVertRimPoly k G u v R, fun u v ↦ graphVertRimPoly_comm k G u v R⟩ e := by
  rfl

/-- Evaluation of `graphVertRimPolySym2` on `s(u, v)`. -/
@[simp, grind =]
theorem graphVertRimPolySym2_mk (k : ℕ) (G : SimpleGraph V) (u v : V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    graphVertRimPolySym2 k G s(u, v) R = graphVertRimPoly k G u v R := by
  rfl

private def deleteTwoEquivIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u v : V) :
    {x : V // x ≠ u ∧ x ≠ v} ≃ {y : W // y ≠ e u ∧ y ≠ e v} where
  toFun x := ⟨e x.1, fun h ↦ x.2.1 (e.injective h), fun h ↦ x.2.2 (e.injective h)⟩
  invFun y := ⟨e.symm y.1,
    fun h ↦ y.2.1 (by simpa [h] using (e.apply_symm_apply y.1).symm),
    fun h ↦ y.2.2 (by simpa [h] using (e.apply_symm_apply y.1).symm)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

private theorem deleteTwoVertices_adjMatrix_reindex_iso [Zero R] [One R]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (u v : V) :
    ((deleteTwoVertices G u v).adjMatrix R).reindex
        (deleteTwoEquivIso e u v) (deleteTwoEquivIso e u v) =
      (deleteTwoVertices H (e u) (e v)).adjMatrix R := by
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply,
    deleteTwoVertices_adj, deleteTwoEquivIso, Equiv.coe_fn_symm_mk]
  have h : G.Adj (e.symm x.1) (e.symm y.1) ↔ H.Adj x.1 y.1 := by
    simpa using (e.map_rel_iff (a := e.symm x.1) (b := e.symm y.1)).symm
  simp [h]

/-- A graph isomorphism preserves horizontal 2-rim-hook endpoint-deleted polynomials. -/
theorem graphHorizRimPolySym2_iso [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [CommRing R] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (k : ℕ) (e : Sym2 V) :
    graphHorizRimPolySym2 k H (Sym2.map φ e) R = graphHorizRimPolySym2 k G e R := by
  induction e using Sym2.ind with
  | _ u v =>
    change graphHorizRimPolySym2 k H s(φ u, φ v) R = graphHorizRimPolySym2 k G s(u, v) R
    simp only [graphHorizRimPolySym2_mk, graphHorizRimPoly_def]
    split_ifs
    · rw [← deleteTwoVertices_adjMatrix_reindex_iso (R := R) φ u v,
        Matrix.hookImmanantPoly_reindex]
    · rfl

/-- A graph isomorphism preserves vertical 2-rim-hook endpoint-deleted polynomials. -/
theorem graphVertRimPolySym2_iso [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [CommRing R] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (k : ℕ) (e : Sym2 V) :
    graphVertRimPolySym2 k H (Sym2.map φ e) R = graphVertRimPolySym2 k G e R := by
  induction e using Sym2.ind with
  | _ u v =>
    have hcard : Fintype.card {x : V // x ≠ u ∧ x ≠ v} =
        Fintype.card {y : W // y ≠ φ u ∧ y ≠ φ v} :=
      Fintype.card_congr (deleteTwoEquivIso φ u v)
    change graphVertRimPolySym2 k H s(φ u, φ v) R = graphVertRimPolySym2 k G s(u, v) R
    simp only [graphVertRimPolySym2_mk, graphVertRimPoly_def, ← hcard]
    split_ifs
    · rfl
    · rw [← deleteTwoVertices_adjMatrix_reindex_iso (R := R) φ u v,
        Matrix.hookImmanantPoly_reindex]

end CombMatrices

/-! ### Reconstruction Decks -/

section Decks

variable {V W R : Type*}

/-- The multiset (deck) of `k`-th hook immanantal polynomials of all single-arc-deleted
subdigraphs `D - e` for arcs `e` of `D`. -/
noncomputable def digraphPolyDeck (kind : CombMatrixKind) (k : ℕ) (D : Digraph V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] : Multiset (Polynomial R) :=
  (D.interedges Finset.univ Finset.univ).val.map fun e ↦
    digraphHookPoly kind k (D.deleteArc e.1 e.2) R

/-- Definitional unfolding of `digraphPolyDeck`. -/
theorem digraphPolyDeck_def (kind : CombMatrixKind) (k : ℕ) (D : Digraph V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] :
    digraphPolyDeck kind k D R =
      (D.interedges Finset.univ Finset.univ).val.map fun e ↦
        digraphHookPoly kind k (D.deleteArc e.1 e.2) R := by
  rfl

/-- The cardinality of `digraphPolyDeck` equals the arc count of `D`. -/
@[simp]
theorem digraphPolyDeck_card (kind : CombMatrixKind) (k : ℕ) (D : Digraph V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] :
    (digraphPolyDeck kind k D R).card = D.arcCount := by
  rw [digraphPolyDeck_def, Multiset.card_map]
  exact D.card_interedges_univ

/-- The sum of the polynomials in `digraphPolyDeck` equals the sum over all arcs of `D`. -/
theorem digraphPolyDeck_sum (kind : CombMatrixKind) (k : ℕ) (D : Digraph V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] :
    (digraphPolyDeck kind k D R).sum =
      ∑ e ∈ D.interedges Finset.univ Finset.univ,
        digraphHookPoly kind k (D.deleteArc e.1 e.2) R := by
  rfl

/-- The sum of `digraphPolyDeck` written as a double sum over vertex pairs. -/
theorem digraphPolyDeck_sum_ite (kind : CombMatrixKind) (k : ℕ) (D : Digraph V)
    [DecidableRel D.Adj] (R : Type*) [CommRing R] [Fintype V] [DecidableEq V] :
    (digraphPolyDeck kind k D R).sum =
      ∑ u : V, ∑ v : V, if D.Adj u v then digraphHookPoly kind k (D.deleteArc u v) R else 0 := by
  rw [digraphPolyDeck_sum, ← Finset.sum_product']
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext ⟨u, v⟩
  simp

private def digraphDeleteArcIso {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (u v : V) :
    (D.deleteArc u v).Iso (E.deleteArc (φ u) (φ v)) where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro a b
    simp only [Digraph.deleteArc_adj, RelIso.coe_fn_toEquiv]
    have hadj : E.Adj (φ a) (φ b) ↔ D.Adj a b := φ.map_rel_iff
    have heq : (φ a = φ u ∧ φ b = φ v) ↔ (a = u ∧ b = v) := by
      simp [φ.injective.eq_iff]
    rw [hadj, heq]

/-- Isomorphic digraphs have equal arc-deleted hook immanantal polynomial decks. -/
theorem digraphPolyDeck_iso [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [CommRing R]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (kind : CombMatrixKind) (k : ℕ) :
    digraphPolyDeck kind k D R = digraphPolyDeck kind k E R := by
  rw [digraphPolyDeck_def, digraphPolyDeck_def]
  let f : V × V ↪ W × W :=
    ⟨Prod.map φ φ, φ.injective.prodMap φ.injective⟩
  have hmap : (D.interedges Finset.univ Finset.univ).map f =
      E.interedges Finset.univ Finset.univ := by
    ext ⟨x, y⟩
    simp only [Finset.mem_map, Digraph.mem_interedges_iff, Finset.mem_univ, true_and,
      Prod.exists, f, Function.Embedding.coeFn_mk, Prod.map_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩
      exact φ.map_rel_iff.mpr hab
    · intro hxy
      refine ⟨φ.symm x, φ.symm y, ?_, φ.apply_symm_apply x, φ.apply_symm_apply y⟩
      simpa using φ.map_rel_iff.mp (by simpa using hxy)
  rw [← hmap, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun e _ ↦ ?_
  exact digraphHookPoly_iso (digraphDeleteArcIso φ e.1 e.2) kind k

/-- The multiset (deck) of `k`-th adjacency hook immanantal polynomials of all single-edge-deleted
subgraphs `G - e` for edges `e` of `G`. -/
noncomputable def graphEdgePolyDeck (k : ℕ) (G : SimpleGraph V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : Multiset (Polynomial R) :=
  G.edgeFinset.val.map fun e ↦
    @graphHookPoly V .adj k (G.deleteEdges {e}) R _ _ _ (Classical.decRel _)

/-- Definitional unfolding of `graphEdgePolyDeck`. -/
theorem graphEdgePolyDeck_def (k : ℕ) (G : SimpleGraph V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    graphEdgePolyDeck k G R =
      G.edgeFinset.val.map fun e ↦
        @graphHookPoly V .adj k (G.deleteEdges {e}) R _ _ _ (Classical.decRel _) := by
  rfl

/-- The cardinality of `graphEdgePolyDeck` equals the edge count of `G`. -/
@[simp]
theorem graphEdgePolyDeck_card (k : ℕ) (G : SimpleGraph V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    (graphEdgePolyDeck k G R).card = G.edgeFinset.card := by
  rw [graphEdgePolyDeck_def, Multiset.card_map]
  rfl

/-- The sum of the polynomials in `graphEdgePolyDeck` equals the sum over all edges of `G`. -/
theorem graphEdgePolyDeck_sum (k : ℕ) (G : SimpleGraph V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    (graphEdgePolyDeck k G R).sum =
      ∑ e ∈ G.edgeFinset,
        @graphHookPoly V .adj k (G.deleteEdges {e}) R _ _ _ (Classical.decRel _) := by
  rfl

/-- The multiset (deck) of horizontal 2-rim-hook endpoint-deleted polynomials over all edges of
`G`. -/
noncomputable def graphHorizRimDeck (k : ℕ) (G : SimpleGraph V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : Multiset (Polynomial R) :=
  G.edgeFinset.val.map fun e ↦ graphHorizRimPolySym2 k G e R

/-- Definitional unfolding of `graphHorizRimDeck`. -/
theorem graphHorizRimDeck_def (k : ℕ) (G : SimpleGraph V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    graphHorizRimDeck k G R =
      G.edgeFinset.val.map fun e ↦ graphHorizRimPolySym2 k G e R := by
  rfl

/-- The cardinality of `graphHorizRimDeck` equals the edge count of `G`. -/
@[simp]
theorem graphHorizRimDeck_card (k : ℕ) (G : SimpleGraph V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    (graphHorizRimDeck k G R).card = G.edgeFinset.card := by
  rw [graphHorizRimDeck_def, Multiset.card_map]
  rfl

/-- The sum of the polynomials in `graphHorizRimDeck` equals the sum over all edges of `G`. -/
theorem graphHorizRimDeck_sum (k : ℕ) (G : SimpleGraph V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    (graphHorizRimDeck k G R).sum =
      ∑ e ∈ G.edgeFinset, graphHorizRimPolySym2 k G e R := by
  rfl

/-- The multiset (deck) of vertical 2-rim-hook endpoint-deleted polynomials over all edges of `G`.
-/
noncomputable def graphVertRimDeck (k : ℕ) (G : SimpleGraph V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : Multiset (Polynomial R) :=
  G.edgeFinset.val.map fun e ↦ graphVertRimPolySym2 k G e R

/-- Definitional unfolding of `graphVertRimDeck`. -/
theorem graphVertRimDeck_def (k : ℕ) (G : SimpleGraph V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    graphVertRimDeck k G R =
      G.edgeFinset.val.map fun e ↦ graphVertRimPolySym2 k G e R := by
  rfl

/-- The cardinality of `graphVertRimDeck` equals the edge count of `G`. -/
@[simp]
theorem graphVertRimDeck_card (k : ℕ) (G : SimpleGraph V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    (graphVertRimDeck k G R).card = G.edgeFinset.card := by
  rw [graphVertRimDeck_def, Multiset.card_map]
  rfl

/-- The sum of the polynomials in `graphVertRimDeck` equals the sum over all edges of `G`. -/
theorem graphVertRimDeck_sum (k : ℕ) (G : SimpleGraph V) (R : Type*)
    [CommRing R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    (graphVertRimDeck k G R).sum =
      ∑ e ∈ G.edgeFinset, graphVertRimPolySym2 k G e R := by
  rfl

private theorem simpleGraph_edgeFinset_map_iso [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (φ : G ≃g H) :
    G.edgeFinset.map ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩ = H.edgeFinset := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Finset.mem_map, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨e', he', hmap⟩
      induction e' using Sym2.ind with
      | _ a b =>
        change s(φ a, φ b) = s(x, y) at hmap
        change s(x, y) ∈ H.edgeSet
        rw [← hmap]
        exact φ.map_rel_iff.mpr he'
    · intro hxy
      refine ⟨s(φ.symm x, φ.symm y), ?_, ?_⟩
      · simpa using φ.map_rel_iff.mp (by simpa using hxy)
      · change s(φ (φ.symm x), φ (φ.symm y)) = s(x, y)
        simp

private def simpleGraphDeleteEdgeIso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (e : Sym2 V) : (G.deleteEdges {e}) ≃g (H.deleteEdges {Sym2.map φ e}) where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro a b
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, RelIso.coe_fn_toEquiv]
    have hadj : H.Adj (φ a) (φ b) ↔ G.Adj a b := φ.map_rel_iff
    have heq : s(φ a, φ b) = Sym2.map φ e ↔ s(a, b) = e := by
      change Sym2.map φ s(a, b) = Sym2.map φ e ↔ s(a, b) = e
      exact (Sym2.map.injective φ.injective).eq_iff
    rw [hadj, heq]

/-- Isomorphic simple graphs have equal edge-deleted hook immanantal polynomial decks. -/
theorem graphEdgePolyDeck_iso [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [CommRing R]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (k : ℕ) : graphEdgePolyDeck k G R = graphEdgePolyDeck k H R := by
  rw [graphEdgePolyDeck_def, graphEdgePolyDeck_def, ← simpleGraph_edgeFinset_map_iso φ,
    Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun e _ ↦ ?_
  classical
  exact @graphHookPoly_iso V W R _ _ _ _ _ (G.deleteEdges {e}) (H.deleteEdges {Sym2.map φ e})
    (Classical.decRel _) (Classical.decRel _) (simpleGraphDeleteEdgeIso φ e) .adj k

/-- Isomorphic simple graphs have equal horizontal 2-rim-hook decks. -/
theorem graphHorizRimDeck_iso [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [CommRing R]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (k : ℕ) : graphHorizRimDeck k G R = graphHorizRimDeck k H R := by
  rw [graphHorizRimDeck_def, graphHorizRimDeck_def, ← simpleGraph_edgeFinset_map_iso φ,
    Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun e _ ↦ ?_
  exact (graphHorizRimPolySym2_iso φ k e).symm

/-- Isomorphic simple graphs have equal vertical 2-rim-hook decks. -/
theorem graphVertRimDeck_iso [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [CommRing R]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (k : ℕ) : graphVertRimDeck k G R = graphVertRimDeck k H R := by
  rw [graphVertRimDeck_def, graphVertRimDeck_def, ← simpleGraph_edgeFinset_map_iso φ,
    Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun e _ ↦ ?_
  exact (graphVertRimPolySym2_iso φ k e).symm

end Decks

end

end Papers.arxiv_2507_14607
