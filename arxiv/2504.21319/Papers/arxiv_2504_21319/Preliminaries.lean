/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nayana Shibu Deepthi, Chanchal Kumar,
   "Combinatorial Identities Using the Matrix Tree Theorem", arXiv:2504.21319,
   https://arxiv.org/abs/2504.21319. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
module

public import PaperLib.Combinatorics.MatrixTree.SpectralKirchhoff
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Preliminaries: Matrix-Tree Theorems, Edge-Weighted Laplacians, and Uprooted Spanning Trees

Establishes the foundational definitions and theorems from Section 1 of
Deepthi–Kumar (`arXiv:2504.21319`):
1. The reduced Laplacian matrix $\widetilde{L}(G)$ and Kirchhoff's Matrix-Tree Theorem
   (`det_reducedLapMatrix_eq_spanningTreeCount`).
2. The edge-deletion decomposition $|\mathrm{SPT}(G)| = |\mathrm{SPT}(G \setminus \{e\})| +
   |\mathrm{SPT}(G; e)|$ (`spanningTreeCount_eq_deleteEdges_add_withEdge`) and
   the Modified Matrix-Tree Theorem expressing $|\mathrm{SPT}(G; e)|$ as the linear coefficient
   of $\det(\widetilde{L}_X(G; e))$ (`coeff_one_det_reducedEdgeWeightedLapMatrix`).
3. Uprooted spanning trees $\mathcal{U}_G$, fixed-root slices $\mathcal{T}_r$, and highest-child
   slices $\mathcal{T}_r^{c_0}$, together with their canonical bijections to spanning trees of
   edge-deleted subgraphs (`uprootedSpanningTreeAtEquivDeleteEdges`,
   `uprootedSpanningTreeWithMaxChildEquivWithEdge`).
4. Determinant formulas for rank-one perturbations of diagonal matrices
   (`det_diagonal_add_vecMulVec`, `coeff_one_det_diagonal_add_single_X_sub_const`).

## Main declarations

- `reducedLapMatrix`, `det_reducedLapMatrix_eq_spanningTreeCount`
- `spanningTreesWithEdge`, `spanningTreesWithoutEdgeEquiv`,
  `spanningTreeCount_eq_deleteEdges_add_withEdge`
- `edgeWeightedLapMatrix`, `reducedEdgeWeightedLapMatrix`,
  `coeff_one_det_reducedEdgeWeightedLapMatrix`
- `IsUprootedAt`, `UprootedSpanningTree`, `UprootedSpanningTreeAt`,
  `UprootedSpanningTreeWithMaxChild`, `uprootedSpanningTreeEquivSigma`,
  `uprootedSpanningTreeAtEquivSigmaMaxChild`, `uprootedSpanningTreeAtEquivDeleteEdges`,
  `uprootedSpanningTreeWithMaxChildEquivWithEdge`
- `det_diagonal_add_vecMulVec`, `coeff_one_det_diagonal_add_single_X_sub_const`

## Source correspondence

Corresponds to Section 1 of `main.tex`:
- Theorem 1.1: `reducedLapMatrix`, `det_reducedLapMatrix_eq_spanningTreeCount`.
- Equation (1.1): `spanningTreesWithEdge`, `spanningTreesWithoutEdgeEquiv`,
  `spanningTreeCount_eq_deleteEdges_add_withEdge`.
- Theorem 1.2: `edgeWeightedLapMatrix`, `reducedEdgeWeightedLapMatrix`,
  `coeff_one_det_reducedEdgeWeightedLapMatrix`.
- Uprooted tree definitions ($\mathcal{U}_G$): `IsUprootedAt`, `UprootedSpanningTree`,
  `UprootedSpanningTreeAt`, `UprootedSpanningTreeWithMaxChild`.

## Formalization Notes

None.
-/

public section

open Finset Matrix Polynomial SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2504_21319

/-! ### 1. Reduced Laplacian and Kirchhoff's Matrix-Tree Theorem -/

section MatrixTree

variable {V : Type*} (R : Type*) [Fintype V] [LinearOrder V]

/-- The reduced Laplacian matrix $\widetilde{L}(G)$ obtained from `G.lapMatrix R` by deleting the
row and column indexed by `r : V` in order-preserving fashion. -/
@[expose]
def reducedLapMatrix [AddGroupWithOne R] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    Matrix (Fin (Fintype.card V - 1)) (Fin (Fintype.card V - 1)) R :=
  (G.lapMatrix R).submatrix (SimpleGraph.eraseOrderEmb r) (SimpleGraph.eraseOrderEmb r)

theorem reducedLapMatrix_def [AddGroupWithOne R] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    reducedLapMatrix R G r =
      (G.lapMatrix R).submatrix (SimpleGraph.eraseOrderEmb r) (SimpleGraph.eraseOrderEmb r) :=
  rfl

/-- **The Matrix-Tree Theorem**: for any finite simple graph `G` on a linearly
ordered vertex type `V` and any vertex `r : V`, the determinant of the reduced Laplacian matrix
$\widetilde{L}(G)$ equals the number of spanning trees $|\mathrm{SPT}(G)|$. -/
theorem det_reducedLapMatrix_eq_spanningTreeCount [CommRing R] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : V) :
    (reducedLapMatrix R G r).det = (G.spanningTreeCount : R) := by
  rw [reducedLapMatrix, SimpleGraph.det_submatrix_eraseOrderEmb_eq_sign_mul_adjugate,
    SimpleGraph.adjugate_lapMatrix_eq_spanningTreeCount, ← two_mul, pow_mul]
  simp

end MatrixTree

/-! ### 2. Edge-Deletion Decomposition and Modified Matrix-Tree Theorem -/

section ModifiedMatrixTree

variable {V : Type*}

/-- The set $\mathrm{SPT}(G; e)$ of spanning trees of `G` that contain the edge `e`. -/
@[expose]
def spanningTreesWithEdge (G : SimpleGraph V) (e : Sym2 V) : Set G.SpanningTree :=
  {T | e ∈ T.toSimpleGraph.edgeSet}

/-- Bijection between spanning trees of `G` avoiding `e` and spanning trees of `G \ {e}`. -/
def spanningTreesWithoutEdgeEquiv (G : SimpleGraph V) (e : Sym2 V) :
    {T : G.SpanningTree // e ∉ T.toSimpleGraph.edgeSet} ≃ (G.deleteEdges {e}).SpanningTree where
  toFun T :=
    { toSimpleGraph := T.1.toSimpleGraph
      le := fun u v huv ↦ by
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨T.1.le huv, fun heq ↦ ?_⟩
        rw [Set.mem_singleton_iff] at heq
        exact T.2 (heq ▸ huv)
      isTree := T.1.isTree }
  invFun T :=
    ⟨{ toSimpleGraph := T.toSimpleGraph
       le := T.le.trans (SimpleGraph.deleteEdges_le {e})
       isTree := T.isTree },
     fun he ↦ by
      induction e using Sym2.ind with
      | _ u v =>
        have hle : (G.deleteEdges {s(u, v)}).Adj u v := T.le he
        rw [SimpleGraph.deleteEdges_adj] at hle
        exact hle.2 rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Edge-inclusion decomposition**: on a finite vertex type,
$|\mathrm{SPT}(G)| = |\mathrm{SPT}(G \setminus \{e\})| + |\mathrm{SPT}(G; e)|$. -/
theorem spanningTreeCount_eq_deleteEdges_add_withEdge [Finite V] (G : SimpleGraph V)
    (e : Sym2 V) :
    G.spanningTreeCount =
      (G.deleteEdges {e}).spanningTreeCount + Nat.card (spanningTreesWithEdge G e) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hcomp := Fintype.card_subtype_compl (fun T : G.SpanningTree ↦ e ∈ T.toSimpleGraph.edgeSet)
  have hle : Fintype.card {T : G.SpanningTree // e ∈ T.toSimpleGraph.edgeSet} ≤
      Fintype.card G.SpanningTree := Fintype.card_subtype_le _
  have hsub_eq : Fintype.card (spanningTreesWithEdge G e) =
      Fintype.card {T : G.SpanningTree // e ∈ T.toSimpleGraph.edgeSet} :=
    Fintype.card_congr (Equiv.refl _)
  rw [SimpleGraph.spanningTreeCount_eq_fintype_card,
    SimpleGraph.spanningTreeCount_eq_fintype_card,
    Nat.card_eq_fintype_card,
    ← Fintype.card_congr (spanningTreesWithoutEdgeEquiv G e)]
  omega

/-- The weighted Laplacian matrix $L_x(G; \{i_0, j_0\})$ obtained by giving the edge $\{i_0, j_0\}$
weight `x : R` and all other edges of `G` weight `1`. -/
@[expose]
noncomputable def edgeWeightedLapMatrix (R : Type*) [Fintype V] [DecidableEq V] [CommRing R]
    (G : SimpleGraph V) (i₀ j₀ : V) (x : R) : Matrix V V R := by
  classical
  exact (G.deleteEdges {s(i₀, j₀)}).lapMatrix R +
    x • (SimpleGraph.fromEdgeSet {s(i₀, j₀)}).lapMatrix R

theorem edgeWeightedLapMatrix_def (R : Type*) [Fintype V] [DecidableEq V] [CommRing R]
    (G : SimpleGraph V) (i₀ j₀ : V) (x : R) :
    edgeWeightedLapMatrix R G i₀ j₀ x = by
      classical
      exact (G.deleteEdges {s(i₀, j₀)}).lapMatrix R +
        x • (SimpleGraph.fromEdgeSet {s(i₀, j₀)}).lapMatrix R :=
  rfl

/-- The reduced weighted Laplacian matrix $\widetilde{L}_x(G; \{i_0, j_0\})$ obtained by deleting
row and column `r` from $L_x(G; \{i_0, j_0\})$. -/
@[expose]
noncomputable def reducedEdgeWeightedLapMatrix
    (R : Type*) [Fintype V] [DecidableEq V] [LinearOrder V] [CommRing R]
    (G : SimpleGraph V) (i₀ j₀ : V) (x : R) (r : V) :
    Matrix (Fin (Fintype.card V - 1)) (Fin (Fintype.card V - 1)) R :=
  (edgeWeightedLapMatrix R G i₀ j₀ x).submatrix
    (SimpleGraph.eraseOrderEmb r) (SimpleGraph.eraseOrderEmb r)

theorem reducedEdgeWeightedLapMatrix_def
    (R : Type*) [Fintype V] [DecidableEq V] [LinearOrder V] [CommRing R]
    (G : SimpleGraph V) (i₀ j₀ : V) (x : R) (r : V) :
    reducedEdgeWeightedLapMatrix R G i₀ j₀ x r =
      (edgeWeightedLapMatrix R G i₀ j₀ x).submatrix
        (SimpleGraph.eraseOrderEmb r) (SimpleGraph.eraseOrderEmb r) :=
  rfl

theorem edgeWeightedLapMatrix_zero (R : Type*) [Fintype V] [DecidableEq V] [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i₀ j₀ : V) :
    edgeWeightedLapMatrix R G i₀ j₀ 0 = (G.deleteEdges {s(i₀, j₀)}).lapMatrix R := by
  classical
  simp only [edgeWeightedLapMatrix, zero_smul, add_zero]
  congr

theorem edgeWeightedLapMatrix_one (R : Type*) [Fintype V] [DecidableEq V] [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] {i₀ j₀ : V} (hadj : G.Adj i₀ j₀) :
    edgeWeightedLapMatrix R G i₀ j₀ 1 = G.lapMatrix R := by
  classical
  simp only [edgeWeightedLapMatrix, one_smul]
  have hne : i₀ ≠ j₀ := hadj.ne
  ext a b
  simp only [Matrix.add_apply, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, SimpleGraph.irrefl, sub_zero]
    have hdisj : Disjoint (G.deleteEdges {s(i₀, j₀)}).edgeSet
        (SimpleGraph.fromEdgeSet {s(i₀, j₀)}).edgeSet := by
      rw [Set.disjoint_left]
      intro e he1 he2
      simp only [SimpleGraph.deleteEdges, SimpleGraph.edgeSet_sdiff, Set.mem_sdiff] at he1
      exact he1.2 he2
    have hunion : (G.deleteEdges {s(i₀, j₀)}).edgeSet ∪
        (SimpleGraph.fromEdgeSet {s(i₀, j₀)}).edgeSet = G.edgeSet := by
      ext e
      simp only [SimpleGraph.deleteEdges, SimpleGraph.edgeSet_sdiff, Set.mem_union,
        Set.mem_sdiff, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_singleton_iff]
      constructor
      · rintro (⟨he, _⟩ | ⟨rfl, _⟩)
        · exact he
        · exact hadj
      · intro he
        by_cases h : e = s(i₀, j₀)
        · subst h
          exact Or.inr ⟨rfl, by simp [hne]⟩
        · exact Or.inl ⟨he, fun hmem ↦ h hmem.1⟩
    have hsup : (G.deleteEdges {s(i₀, j₀)}) ⊔ (SimpleGraph.fromEdgeSet {s(i₀, j₀)}) = G := by
      rw [← SimpleGraph.edgeSet_inj, SimpleGraph.edgeSet_sup, hunion]
    have hnb_disj : Disjoint ((G.deleteEdges {s(i₀, j₀)}).neighborFinset a)
        ((SimpleGraph.fromEdgeSet {s(i₀, j₀)}).neighborFinset a) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [SimpleGraph.mem_neighborFinset, ← SimpleGraph.mem_edgeSet] at hw1 hw2
      exact Set.disjoint_left.mp hdisj hw1 hw2
    have hnb_union : (G.deleteEdges {s(i₀, j₀)}).neighborFinset a ∪
        (SimpleGraph.fromEdgeSet {s(i₀, j₀)}).neighborFinset a = G.neighborFinset a := by
      ext w
      simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset]
      rw [← SimpleGraph.sup_adj, hsup]
    have hcard_union := Finset.card_union_of_disjoint hnb_disj
    rw [hnb_union] at hcard_union
    simp only [SimpleGraph.card_neighborFinset_eq_degree] at hcard_union
    have hdeg_cast : (((G.deleteEdges {s(i₀, j₀)}).degree a : ℕ) : R) +
        ((SimpleGraph.fromEdgeSet {s(i₀, j₀)}).degree a : R) = (G.degree a : R) := by
      rw [← Nat.cast_add]
      exact congrArg (Nat.cast : ℕ → R) hcard_union.symm
    convert hdeg_cast using 2;
      exact congrArg Nat.cast (congrArg _ (Subsingleton.elim _ _))
  · simp only [hab, ↓reduceIte, zero_sub]
    have hdisj : Disjoint (G.deleteEdges {s(i₀, j₀)}).edgeSet
        (SimpleGraph.fromEdgeSet {s(i₀, j₀)}).edgeSet := by
      rw [Set.disjoint_left]
      intro e he1 he2
      simp only [SimpleGraph.deleteEdges, SimpleGraph.edgeSet_sdiff, Set.mem_sdiff] at he1
      exact he1.2 he2
    have hsup : (G.deleteEdges {s(i₀, j₀)}) ⊔ (SimpleGraph.fromEdgeSet {s(i₀, j₀)}) = G := by
      rw [← SimpleGraph.edgeSet_inj, SimpleGraph.edgeSet_sup]
      ext e
      simp only [SimpleGraph.deleteEdges, SimpleGraph.edgeSet_sdiff, Set.mem_union,
        Set.mem_sdiff, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_singleton_iff]
      constructor
      · rintro (⟨he, _⟩ | ⟨rfl, _⟩)
        · exact he
        · exact hadj
      · intro he
        by_cases h : e = s(i₀, j₀)
        · subst h
          exact Or.inr ⟨rfl, by simp [hne]⟩
        · exact Or.inl ⟨he, fun hmem ↦ h hmem.1⟩
    by_cases h1 : (G.deleteEdges {s(i₀, j₀)}).Adj a b
    · have h2 : ¬(SimpleGraph.fromEdgeSet {s(i₀, j₀)}).Adj a b := fun h2 ↦
        Set.disjoint_left.mp hdisj
          ((SimpleGraph.mem_edgeSet _).mpr h1) ((SimpleGraph.mem_edgeSet _).mpr h2)
      have h3 : G.Adj a b := by
        rw [← hsup, SimpleGraph.sup_adj]
        exact Or.inl h1
      simp only [h1, h2, h3, ↓reduceIte, neg_zero, add_zero]
    · by_cases h2 : (SimpleGraph.fromEdgeSet {s(i₀, j₀)}).Adj a b
      · have h3 : G.Adj a b := by
          rw [← hsup, SimpleGraph.sup_adj]
          exact Or.inr h2
        simp only [h1, h2, h3, ↓reduceIte, neg_zero, zero_add]
      · have h3 : ¬G.Adj a b := by
          rw [← hsup, SimpleGraph.sup_adj]
          exact not_or.mpr ⟨h1, h2⟩
        simp only [h1, h2, h3, ↓reduceIte, neg_zero, add_zero]

private lemma lapMatrix_fromEdgeSet_singleton {R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {i₀ j₀ : V} (hne : i₀ ≠ j₀) :
    let u : V → R := Pi.single i₀ 1 - Pi.single j₀ 1
    (SimpleGraph.fromEdgeSet {s(i₀, j₀)}).lapMatrix R = Matrix.vecMulVec u u := by
  classical
  intro u
  refine Matrix.ext fun a b ↦ ?_
  have hadj : ∀ x y : V, (SimpleGraph.fromEdgeSet {s(i₀, j₀)}).Adj x y ↔
      (x = i₀ ∧ y = j₀) ∨ (x = j₀ ∧ y = i₀) := by
    intro x y
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff, ne_eq]
    constructor
    · exact fun h ↦ h.1
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩) <;> simp [hx, hy, hne, hne.symm]
  have hdeg : ∀ x : V, ((SimpleGraph.fromEdgeSet {s(i₀, j₀)}).degree x : R) =
      if x = i₀ ∨ x = j₀ then 1 else 0 := by
    intro x
    rw [SimpleGraph.degree_eq_sum_if_adj]
    simp only [hadj]
    by_cases hx0 : x = i₀
    · subst hx0
      simp [hne]
    · by_cases hx1 : x = j₀
      · subst hx1
        simp [hne.symm]
      · simp [hx0, hx1]
  simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, Matrix.vecMulVec_apply, u,
    Pi.sub_apply, Pi.single_apply, hadj, hdeg]
  by_cases ha0 : a = i₀
  · subst ha0
    by_cases hb0 : b = a
    · subst hb0; simp [hne]
    · by_cases hb1 : b = j₀
      · subst hb1; simp [hne.symm]
      · simp [hb0, hb1, Ne.symm hb0]
  · by_cases ha1 : a = j₀
    · subst ha1
      by_cases hb0 : b = i₀
      · subst hb0; simp [hne]
      · by_cases hb1 : b = a
        · subst hb1; simp [hne.symm]
        · simp [hb0, hb1, Ne.symm hb1]
    · simp [ha0, ha1]

private lemma det_add_X_smul_vecMulVec {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (u v : ι → R) :
    (A.map Polynomial.C +
      (Polynomial.X : R[X]) • Matrix.vecMulVec (Polynomial.C ∘ u) (Polynomial.C ∘ v)).det =
      Polynomial.C A.det +
        Polynomial.X * Polynomial.C (∑ i : ι, u i * ∑ j : ι, A.adjugate j i * v j) := by
  let F : Finset ι → Matrix ι ι R[X] := fun s ↦
    Matrix.of fun i j ↦ Polynomial.C (A i j) +
      if i ∈ s then Polynomial.X * Polynomial.C (u i * v j) else (0 : R[X])
  suffices ∀ s : Finset ι,
      (F s).det = Polynomial.C A.det +
        Polynomial.X * Polynomial.C (∑ i ∈ s, u i * ∑ j : ι, A.adjugate j i * v j) by
    have hF : F Finset.univ =
        A.map Polynomial.C +
          (Polynomial.X : R[X]) • Matrix.vecMulVec (Polynomial.C ∘ u) (Polynomial.C ∘ v) := by
      refine Matrix.ext fun i j ↦ ?_
      simp [F, Matrix.vecMulVec_apply]
    simpa [hF] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have hF0 : F ∅ = RingHom.mapMatrix Polynomial.C A := by
      refine Matrix.ext fun i j ↦ ?_
      simp [F]
    rw [hF0, ← RingHom.map_det Polynomial.C]
    simp
  | insert i₀ s hi₀ ih =>
    let w : ι → R[X] := (Polynomial.X * Polynomial.C (u i₀)) • (Polynomial.C ∘ v)
    have hrow : F (insert i₀ s) = (F s).updateRow i₀ (F s i₀ + w) := by
      refine Matrix.ext fun i j ↦ ?_
      by_cases hi : i = i₀
      · subst hi
        simp only [F, Matrix.of_apply, Finset.mem_insert, true_or, ↓reduceIte, hi₀,
          Matrix.updateRow_self, Pi.add_apply, w, Pi.smul_apply, Function.comp_apply,
          smul_eq_mul, map_mul]
        ring
      · simp [F, hi]
    have hdet_eq : ((F s).updateRow i₀ (Polynomial.C ∘ v)).det =
        ((A.map Polynomial.C).updateRow i₀ (Polynomial.C ∘ v)).det := by
      refine Matrix.det_eq_of_forall_row_eq_smul_add_const
        (fun i ↦ if i ∈ s then Polynomial.X * Polynomial.C (u i) else (0 : R[X])) i₀
        (by simp [hi₀]) fun i j ↦ ?_
      by_cases hi : i = i₀
      · subst hi
        simp [hi₀]
      · simp only [Matrix.updateRow_ne hi, Matrix.updateRow_self, F, Matrix.of_apply,
          Matrix.map_apply, Function.comp_apply, map_mul]
        split_ifs <;> ring
    have htr : ((A.map Polynomial.C).updateRow i₀ (Polynomial.C ∘ v))ᵀ =
        RingHom.mapMatrix Polynomial.C (Aᵀ.updateCol i₀ v) := by
      refine Matrix.ext fun a b ↦ ?_
      simp [Matrix.updateRow_apply, Matrix.updateCol_apply, apply_ite Polynomial.C]
    have hcramer : ((A.map Polynomial.C).updateRow i₀ (Polynomial.C ∘ v)).det =
        Polynomial.C (∑ j : ι, A.adjugate j i₀ * v j) := by
      calc
        ((A.map Polynomial.C).updateRow i₀ (Polynomial.C ∘ v)).det
            = ((A.map Polynomial.C).updateRow i₀ (Polynomial.C ∘ v))ᵀ.det :=
              (Matrix.det_transpose _).symm
        _ = (RingHom.mapMatrix Polynomial.C (Aᵀ.updateCol i₀ v)).det := by rw [htr]
        _ = Polynomial.C (Aᵀ.updateCol i₀ v).det := by rw [← RingHom.map_det Polynomial.C]
        _ = Polynomial.C (Matrix.cramer Aᵀ v i₀) := by rw [Matrix.cramer_apply]
        _ = Polynomial.C ((Aᵀ.adjugate *ᵥ v) i₀) := by rw [Matrix.cramer_eq_adjugate_mulVec]
        _ = Polynomial.C (∑ j : ι, A.adjugate j i₀ * v j) := by
          simp [Matrix.mulVec, dotProduct, ← Matrix.adjugate_transpose]
    rw [hrow, Matrix.det_updateRow_add, Matrix.updateRow_eq_self,
      show w = (Polynomial.X * Polynomial.C (u i₀)) • (Polynomial.C ∘ v) from rfl,
      Matrix.det_updateRow_smul, hdet_eq, hcramer, ih, Finset.sum_insert hi₀, map_add, map_mul]
    ring

/-- **Modified Matrix-Tree Theorem**: for a finite simple graph `G` on a
linearly ordered vertex type `V`, an edge `e = s(i₀, j₀) ∈ E(G)`, and any `r : V`, the number of
spanning trees of `G` containing `e` equals the coefficient of `X` in the determinant of the
reduced weighted Laplacian $\widetilde{L}_X(G; e)$ over `ℤ[X]`. -/
theorem coeff_one_det_reducedEdgeWeightedLapMatrix [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) {i₀ j₀ : V} (hadj : G.Adj i₀ j₀) (r : V) :
    (reducedEdgeWeightedLapMatrix ℤ[X] G i₀ j₀ Polynomial.X r).det.coeff 1 =
      (Nat.card (spanningTreesWithEdge G s(i₀, j₀)) : ℤ) := by
  classical
  let A : Matrix (Fin (Fintype.card V - 1)) (Fin (Fintype.card V - 1)) ℤ :=
    reducedLapMatrix ℤ (G.deleteEdges {s(i₀, j₀)}) r
  let u₀ : V → ℤ := Pi.single i₀ 1 - Pi.single j₀ 1
  let u : Fin (Fintype.card V - 1) → ℤ := fun k ↦ u₀ (SimpleGraph.eraseOrderEmb r k)
  have hmat : reducedEdgeWeightedLapMatrix ℤ[X] G i₀ j₀ Polynomial.X r =
      A.map Polynomial.C +
        (Polynomial.X : ℤ[X]) • Matrix.vecMulVec (Polynomial.C ∘ u) (Polynomial.C ∘ u) := by
    refine Matrix.ext fun a b ↦ ?_
    have hC_ite : ∀ (p : Prop) [Decidable p],
        Polynomial.C (if p then (1 : ℤ) else 0) = if p then (1 : ℤ[X]) else 0 := by
      intro p _
      split_ifs <;> simp
    simp only [reducedEdgeWeightedLapMatrix, edgeWeightedLapMatrix, Matrix.submatrix_apply,
      Matrix.add_apply, Matrix.smul_apply, lapMatrix_fromEdgeSet_singleton hadj.ne,
      Matrix.vecMulVec_apply, A, reducedLapMatrix, Matrix.map_apply, u, u₀, Function.comp_apply,
      smul_eq_mul, Pi.sub_apply, Pi.single_apply, map_sub, hC_ite]
    have hdeg_cast : (((G.deleteEdges {s(i₀, j₀)}).lapMatrix ℤ[X])
        (SimpleGraph.eraseOrderEmb r a) (SimpleGraph.eraseOrderEmb r b)) =
        Polynomial.C (((G.deleteEdges {s(i₀, j₀)}).lapMatrix ℤ)
          (SimpleGraph.eraseOrderEmb r a) (SimpleGraph.eraseOrderEmb r b)) := by
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
        Matrix.diagonal_apply]
    rw [hdeg_cast]
  rw [hmat, det_add_X_smul_vecMulVec]
  set β : ℤ := ∑ i, u i * ∑ j, A.adjugate j i * u j
  have hcoeff : (Polynomial.C A.det + Polynomial.X * Polynomial.C β).coeff 1 = β := by
    rw [Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero (by decide : 1 ≠ 0), zero_add,
      Polynomial.coeff_X_mul, Polynomial.coeff_C_zero]
  rw [hcoeff]
  have hG_mat : RingHom.mapMatrix (Polynomial.evalRingHom (1 : ℤ))
      (A.map Polynomial.C +
        (Polynomial.X : ℤ[X]) • Matrix.vecMulVec (Polynomial.C ∘ u) (Polynomial.C ∘ u)) =
      reducedLapMatrix ℤ G r := by
    have heval1 := edgeWeightedLapMatrix_one ℤ G hadj
    refine Matrix.ext fun a b ↦ ?_
    have hentry := congrFun (congrFun heval1 (SimpleGraph.eraseOrderEmb r a))
      (SimpleGraph.eraseOrderEmb r b)
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Function.comp_apply, smul_eq_mul, map_add,
      Polynomial.coe_evalRingHom, Polynomial.eval_C]
    simpa [reducedLapMatrix, edgeWeightedLapMatrix, lapMatrix_fromEdgeSet_singleton hadj.ne,
      Matrix.vecMulVec_apply, A, u, u₀] using hentry
  have hG_det := congrArg Matrix.det hG_mat
  rw [← RingHom.map_det (Polynomial.evalRingHom (1 : ℤ)), det_add_X_smul_vecMulVec] at hG_det
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_X, one_mul] at hG_det
  have hA : A.det = ((G.deleteEdges {s(i₀, j₀)}).spanningTreeCount : ℤ) :=
    det_reducedLapMatrix_eq_spanningTreeCount ℤ (G.deleteEdges {s(i₀, j₀)}) r
  have hG : (reducedLapMatrix ℤ G r).det = (G.spanningTreeCount : ℤ) :=
    det_reducedLapMatrix_eq_spanningTreeCount ℤ G r
  have hsum := spanningTreeCount_eq_deleteEdges_add_withEdge G s(i₀, j₀)
  have hsum_int : (G.spanningTreeCount : ℤ) =
      ((G.deleteEdges {s(i₀, j₀)}).spanningTreeCount : ℤ) +
        (Nat.card (spanningTreesWithEdge G s(i₀, j₀)) : ℤ) := by
    exact_mod_cast hsum
  linarith

end ModifiedMatrixTree

/-! ### 3. Uprooted Spanning Trees ($\mathcal{U}_G$) and Subgraph Equivalences -/

section UprootedTrees

variable {V : Type*}

/-- A spanning tree `T` rooted at `r` is *uprooted* if `r` is strictly greater than every child
(neighbor in `T`) of `r`. -/
@[expose]
def IsUprootedAt [Preorder V] {G : SimpleGraph V} (T : G.SpanningTree) (r : V) : Prop :=
  ∀ c : V, T.toSimpleGraph.Adj r c → c < r

/-- The type $\mathcal{U}_G$ of all uprooted spanning trees `(T, r)` of `G`. -/
@[expose]
def UprootedSpanningTree [Preorder V] (G : SimpleGraph V) : Type _ :=
  {p : G.SpanningTree × V // IsUprootedAt p.1 p.2}

/-- The type $\mathcal{T}_r$ of uprooted spanning trees of `G` with fixed root `r`. -/
@[expose]
def UprootedSpanningTreeAt [Preorder V] (G : SimpleGraph V) (r : V) : Type _ :=
  {T : G.SpanningTree // IsUprootedAt T r}

/-- The type $\mathcal{T}_r^{c_0}$ of uprooted spanning trees of `G` with root `r` whose highest
child is `c₀`. -/
@[expose]
def UprootedSpanningTreeWithMaxChild [Preorder V] (G : SimpleGraph V) (r c₀ : V) : Type _ :=
  {T : G.SpanningTree //
    IsUprootedAt T r ∧ T.toSimpleGraph.Adj r c₀ ∧ ∀ c : V, T.toSimpleGraph.Adj r c → c ≤ c₀}

/-- Partition $\mathcal{U}_G \simeq \coprod_{r \in V} \mathcal{T}_r$ by root vertex. -/
def uprootedSpanningTreeEquivSigma [Preorder V] (G : SimpleGraph V) :
    UprootedSpanningTree G ≃ Σ r : V, UprootedSpanningTreeAt G r where
  toFun p := ⟨p.1.2, ⟨p.1.1, p.2⟩⟩
  invFun q := ⟨(q.2.1, q.1), q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The unique highest child of the root `r` in a nontrivial finite uprooted spanning tree `T`. -/
noncomputable def maxChildOfUprooted [Fintype V] [LinearOrder V] [Nontrivial V]
    (G : SimpleGraph V) (r : V) (T : UprootedSpanningTreeAt G r) : {c : V // c < r} := by
  classical
  have hex : ∃ w : V, w ≠ r := exists_ne r
  let p := (T.1.isTree.connected.preconnected r hex.choose).some
  have hnotnil : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne hex.choose_spec.symm
  let s : Finset V := Finset.univ.filter fun c ↦ T.1.toSimpleGraph.Adj r c
  have hs : s.Nonempty := ⟨p.snd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.adj_snd hnotnil⟩⟩
  exact ⟨s.max' hs, T.2 _ (Finset.mem_filter.mp (Finset.max'_mem s hs)).2⟩

theorem maxChildOfUprooted_spec [Fintype V] [LinearOrder V] [Nontrivial V]
    (G : SimpleGraph V) (r : V) (T : UprootedSpanningTreeAt G r) :
    T.1.toSimpleGraph.Adj r (maxChildOfUprooted G r T).1 ∧
      ∀ c : V, T.1.toSimpleGraph.Adj r c → c ≤ (maxChildOfUprooted G r T).1 := by
  classical
  dsimp only [maxChildOfUprooted]
  set hex := exists_ne r
  set p := (T.1.isTree.connected.preconnected r hex.choose).some
  set s : Finset V := Finset.univ.filter fun c ↦ T.1.toSimpleGraph.Adj r c
  refine ⟨(Finset.mem_filter.mp (Finset.max'_mem s _)).2, fun c hc ↦ ?_⟩
  exact Finset.le_max' s c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)

/-- On a nontrivial finite linearly ordered vertex type, every uprooted spanning tree rooted at `r`
has a unique highest child `c₀ < r`, partitioning $\mathcal{T}_r \simeq \coprod_{c_0 < r}
\mathcal{T}_r^{c_0}$. -/
noncomputable def uprootedSpanningTreeAtEquivSigmaMaxChild [Fintype V] [LinearOrder V]
    [Nontrivial V] (G : SimpleGraph V) (r : V) :
    UprootedSpanningTreeAt G r ≃
      Σ c₀ : {c : V // c < r}, UprootedSpanningTreeWithMaxChild G r c₀.1 where
  toFun T :=
    ⟨maxChildOfUprooted G r T,
      ⟨T.1, T.2, (maxChildOfUprooted_spec G r T).1, (maxChildOfUprooted_spec G r T).2⟩⟩
  invFun q := ⟨q.2.1, q.2.2.1⟩
  left_inv _ := Subtype.ext rfl
  right_inv q := by
    rcases q with ⟨⟨c₀, hc₀⟩, ⟨T, hu, hadj, hmax⟩⟩
    have hfst : maxChildOfUprooted G r ⟨T, hu⟩ = ⟨c₀, hc₀⟩ := by
      apply Subtype.ext
      apply le_antisymm
      · exact hmax _ (maxChildOfUprooted_spec G r ⟨T, hu⟩).1
      · exact (maxChildOfUprooted_spec G r ⟨T, hu⟩).2 c₀ hadj
    have hheq : ∀ (c₁ c₂ : {c : V // c < r}), c₁ = c₂ →
        ∀ (x₁ : UprootedSpanningTreeWithMaxChild G r c₁.1)
          (x₂ : UprootedSpanningTreeWithMaxChild G r c₂.1), x₁.1 = x₂.1 → HEq x₁ x₂ := by
      rintro c₁ c₂ rfl ⟨T₁, _⟩ ⟨T₂, _⟩ rfl
      rfl
    exact Sigma.ext hfst (hheq _ _ hfst _ _ rfl)

/-- Uprooted spanning trees of `G` with root `r` correspond bijectively to spanning trees of
`G \ {s(r, v) | r < v}`. -/
def uprootedSpanningTreeAtEquivDeleteEdges [LinearOrder V] (G : SimpleGraph V) (r : V) :
    UprootedSpanningTreeAt G r ≃
      (G.deleteEdges {e : Sym2 V | ∃ v : V, r < v ∧ e = s(r, v)}).SpanningTree where
  toFun T :=
    { toSimpleGraph := T.1.toSimpleGraph
      le := fun u v huv ↦ by
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨T.1.le huv, ?_⟩
        rintro ⟨w, hlt, heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rw [hu] at huv; rw [← hv] at hlt; exact lt_asymm hlt (T.2 v huv)
        · rw [hv] at huv; rw [← hu] at hlt; exact lt_asymm hlt (T.2 u huv.symm)
      isTree := T.1.isTree }
  invFun T :=
    ⟨{ toSimpleGraph := T.toSimpleGraph
       le := T.le.trans (SimpleGraph.deleteEdges_le _)
       isTree := T.isTree },
     fun d hd ↦ by
      have hle := T.le hd
      rw [SimpleGraph.deleteEdges_adj] at hle
      by_contra hnotlt
      rw [not_lt] at hnotlt
      rcases eq_or_lt_of_le hnotlt with hrd | hgt
      · subst hrd; exact T.toSimpleGraph.loopless.irrefl r hd
      · exact hle.2 ⟨d, hgt, rfl⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Uprooted spanning trees of `G` with root `r` and highest child `c₀ < r` correspond bijectively
to spanning trees of `G \ {s(r, v) | c₀ < v ∧ v ≠ r}` that contain the edge `s(r, c₀)`. -/
def uprootedSpanningTreeWithMaxChildEquivWithEdge [LinearOrder V] (G : SimpleGraph V)
    {r c₀ : V} (hc₀ : c₀ < r) :
    UprootedSpanningTreeWithMaxChild G r c₀ ≃
      spanningTreesWithEdge
        (G.deleteEdges {e : Sym2 V | ∃ v : V, c₀ < v ∧ v ≠ r ∧ e = s(r, v)}) s(r, c₀) where
  toFun T :=
    ⟨{ toSimpleGraph := T.1.toSimpleGraph
       le := fun u v huv ↦ by
         rw [SimpleGraph.deleteEdges_adj]
         refine ⟨T.1.le huv, ?_⟩
         rintro ⟨w, hgt, _, heq⟩
         rw [Sym2.eq_iff] at heq
         rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
         · rw [hu] at huv; rw [← hv] at hgt; exact not_le_of_gt hgt (T.2.2.2 v huv)
         · rw [hv] at huv; rw [← hu] at hgt; exact not_le_of_gt hgt (T.2.2.2 u huv.symm)
       isTree := T.1.isTree },
     T.2.2.1⟩
  invFun T :=
    ⟨{ toSimpleGraph := T.1.toSimpleGraph
       le := T.1.le.trans (SimpleGraph.deleteEdges_le _)
       isTree := T.1.isTree },
     ⟨fun d hd ↦ by
       have hle := T.1.le hd
       rw [SimpleGraph.deleteEdges_adj] at hle
       by_contra hnotlt
       rw [not_lt] at hnotlt
       rcases eq_or_lt_of_le hnotlt with hrd | hgt
       · subst hrd; exact T.1.toSimpleGraph.loopless.irrefl r hd
       · exact hle.2 ⟨d, hc₀.trans hgt, hgt.ne', rfl⟩,
      T.2,
      fun d hd ↦ by
       have hle := T.1.le hd
       rw [SimpleGraph.deleteEdges_adj] at hle
       by_contra hnotle
       rw [not_le] at hnotle
       have hne : d ≠ r := fun h ↦ by subst h; exact T.1.toSimpleGraph.loopless.irrefl d hd
       exact hle.2 ⟨d, hnotle, hne, rfl⟩⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

end UprootedTrees

/-! ### 4. Determinant Identities for Rank-One Perturbed Diagonal Matrices -/

section DiagonalRankOneDet

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

private lemma det_updateRow_diagonal_eq (d v : ι → R) (i₀ : ι) :
    ((Matrix.diagonal d).updateRow i₀ v).det =
      v i₀ * ∏ j ∈ Finset.univ.erase i₀, d j := by
  let M : Matrix ι ι R := (Matrix.diagonal d).updateRow i₀ v
  change M.det = v i₀ * ∏ j ∈ Finset.univ.erase i₀, d j
  rw [Matrix.det_apply]
  have hsingle : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm ι)), σ ≠ 1 →
      Equiv.Perm.sign σ • ∏ i : ι, M (σ i) i = 0 := by
    intro σ _ hne
    suffices hprod : ∏ i : ι, M (σ i) i = 0 by simp [hprod]
    have hex : ∃ i : ι, i ≠ σ⁻¹ i₀ ∧ σ i ≠ i := by
      by_contra hall
      push Not at hall
      apply hne
      ext i
      by_cases hi : i = σ⁻¹ i₀
      · subst hi
        have hfix : ∀ j : ι, j ≠ σ⁻¹ i₀ → σ j = j := hall
        by_contra hne'
        exact hne' (σ.injective (hfix (σ (σ⁻¹ i₀)) hne'))
      · exact hall i hi
    obtain ⟨i, hi_inv, hi_fix⟩ := hex
    have hσi : σ i ≠ i₀ := fun h ↦ hi_inv (σ.injective (h.trans (Equiv.apply_symm_apply σ i₀).symm))
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [M, Matrix.updateRow_ne hσi, hi_fix]
  rw [Finset.sum_eq_single 1 hsingle (fun h ↦ absurd (Finset.mem_univ 1) h), Equiv.Perm.sign_one,
    one_smul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
  simp only [Equiv.Perm.coe_one, id_eq, M, Matrix.updateRow_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by
    simp [Matrix.updateRow_ne (Finset.mem_erase.mp hj).1]

/-- **Matrix Determinant Lemma over any commutative ring**:
$\det(\mathrm{diag}(d) + u v^\top) = \prod_i d_i + \sum_i u_i v_i \prod_{j \ne i} d_j$. -/
theorem det_diagonal_add_vecMulVec (d u v : ι → R) :
    (Matrix.diagonal d + Matrix.vecMulVec u v).det =
      (∏ i : ι, d i) + ∑ i : ι, u i * v i * ∏ j ∈ Finset.univ.erase i, d j := by
  let F : Finset ι → Matrix ι ι R := fun s ↦
    Matrix.of fun i j ↦ show R from (if i = j then d i else 0) + if i ∈ s then u i * v j else 0
  suffices ∀ s : Finset ι,
      (F s).det = (∏ i : ι, d i) + ∑ i ∈ s, u i * v i * ∏ j ∈ Finset.univ.erase i, d j by
    have hF : F Finset.univ = Matrix.diagonal d + Matrix.vecMulVec u v := by
      ext i j
      simp [F, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
    simpa [hF] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have hF0 : F ∅ = Matrix.diagonal d := by ext i j; simp [F, Matrix.diagonal_apply]
    simp [hF0]
  | insert i₀ s hi₀ ih =>
    have hrow : F (insert i₀ s) = (F s).updateRow i₀ (F s i₀ + u i₀ • v) := by
      ext i j
      by_cases hi : i = i₀
      · subst hi
        simp [F, hi₀]
      · simp [F, hi]
    have hdet_eq : ((F s).updateRow i₀ v).det = ((Matrix.diagonal d).updateRow i₀ v).det := by
      refine Matrix.det_eq_of_forall_row_eq_smul_add_const
        (fun i ↦ if i ∈ s then u i else (0 : R)) i₀ (by simp [hi₀]) fun i j ↦ ?_
      by_cases hi : i = i₀
      · subst hi
        simp [hi₀]
      · simp only [Matrix.updateRow_ne hi, Matrix.updateRow_self, F, Matrix.of_apply,
          Matrix.diagonal_apply]
        split_ifs <;> ring
    rw [hrow, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul,
      hdet_eq, det_updateRow_diagonal_eq, ih, Finset.sum_insert hi₀]
    ring

/-- Linear coefficient in `X` of $\det(\mathrm{diag}(d_X) - c J)$, where $d_X(i_0) = a + X$ and
$d_X(i) = d(i)$ for $i \ne i_0$ ($d(i) \in R$, $c \in R$). -/
theorem coeff_one_det_diagonal_add_single_X_sub_const (d : ι → R) (i₀ : ι) (c : R) :
    let dX : ι → R[X] := fun i ↦ Polynomial.C (d i) + if i = i₀ then Polynomial.X else 0
    (Matrix.diagonal dX -
      Matrix.vecMulVec (fun _ ↦ Polynomial.C c) (fun _ ↦ (1 : R[X]))).det.coeff 1 =
      (∏ j ∈ Finset.univ.erase i₀, d j) -
        c * ∑ i ∈ Finset.univ.erase i₀, ∏ j ∈ (Finset.univ.erase i₀).erase i, d j := by
  intro dX
  have hsub : Matrix.diagonal dX -
      Matrix.vecMulVec (fun _ ↦ Polynomial.C c) (fun _ ↦ (1 : R[X])) =
      Matrix.diagonal dX +
        Matrix.vecMulVec (fun _ ↦ -Polynomial.C c) (fun _ ↦ (1 : R[X])) := by
    ext i j
    simp [Matrix.vecMulVec_apply, sub_eq_add_neg]
  rw [hsub, det_diagonal_add_vecMulVec]
  set P₀ : R := ∏ j ∈ Finset.univ.erase i₀, d j
  set S₀ : R := ∑ i ∈ Finset.univ.erase i₀, ∏ j ∈ (Finset.univ.erase i₀).erase i, d j
  have hprod_i0 : (∏ i : ι, dX i) =
      (Polynomial.C (d i₀) + Polynomial.X) * Polynomial.C P₀ := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    have hrest : (∏ j ∈ Finset.univ.erase i₀, dX j) = Polynomial.C P₀ := by
      dsimp only [P₀]
      rw [map_prod]
      exact Finset.prod_congr rfl fun j hj ↦ by simp [dX, (Finset.mem_erase.mp hj).1]
    simp [dX, hrest]
  have herase_i0 : (∏ j ∈ Finset.univ.erase i₀, dX j) = Polynomial.C P₀ := by
    dsimp only [P₀]
    rw [map_prod]
    exact Finset.prod_congr rfl fun j hj ↦ by simp [dX, (Finset.mem_erase.mp hj).1]
  have herase_ne : ∀ i ∈ Finset.univ.erase i₀,
      (∏ j ∈ Finset.univ.erase i, dX j) =
        (Polynomial.C (d i₀) + Polynomial.X) *
          Polynomial.C (∏ j ∈ (Finset.univ.erase i₀).erase i, d j) := by
    intro i hi
    have hi_ne : i₀ ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hi_ne]
    have hcomm : (Finset.univ.erase i).erase i₀ = (Finset.univ.erase i₀).erase i := by
      ext j
      simp only [Finset.mem_erase]
      tauto
    rw [hcomm, map_prod]
    have hrest : (∏ j ∈ (Finset.univ.erase i₀).erase i, dX j) =
        ∏ j ∈ (Finset.univ.erase i₀).erase i, Polynomial.C (d j) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [dX, (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1]
    simp [dX, hrest]
  have hsum : (∑ i : ι, (-Polynomial.C c) * 1 * ∏ j ∈ Finset.univ.erase i, dX j) =
      (-Polynomial.C c) * Polynomial.C P₀ +
        (-Polynomial.C c) * (Polynomial.C (d i₀) + Polynomial.X) * Polynomial.C S₀ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    simp only [mul_one, herase_i0]
    congr 1
    dsimp only [S₀]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [herase_ne i hi]
    ring
  rw [hprod_i0, hsum]
  have hlin : (Polynomial.C (d i₀) + Polynomial.X) * Polynomial.C P₀ +
      ((-Polynomial.C c) * Polynomial.C P₀ +
        (-Polynomial.C c) * (Polynomial.C (d i₀) + Polynomial.X) * Polynomial.C S₀) =
      Polynomial.C ((d i₀ - c) * P₀ - c * d i₀ * S₀) +
        Polynomial.X * Polynomial.C (P₀ - c * S₀) := by
    simp only [map_sub, map_mul]
    ring
  rw [hlin]
  simp [Polynomial.coeff_C_succ, Polynomial.coeff_X_mul]

end DiagonalRankOneDet

end Papers.arxiv_2504_21319
