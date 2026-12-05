module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Barranca, Michael D. Barrus, "A
   characterization of all graphs cospectral to the double star $P_2(1,n)$", arXiv:2506.06934,
   https://arxiv.org/abs/2506.06934v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import PaperLib.Combinatorics.SimpleGraph.ChainGraph
public import PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Eigenvalue Interlacing and Forbidden Induced Subgraphs for Double-Star Cospectrality

This module formalizes the spectral-interlacing and forbidden-induced-subgraph foundations used to
characterize all simple graphs cospectral to the double star $P_2(1, n)$ under standard Lean
axioms:

1. **Cospectral sorted eigenvalues and Cauchy interlacing**: equality of sorted adjacency
   eigenvalues `SimpleGraph.adjEigenvalues` for cospectral finite simple graphs, upper and lower
   Cauchy eigenvalue interlacing inequalities along induced graph embeddings `B ↪g A` and vertex
   subset restrictions `A.induce S`, and contrapositive eigenvalue-obstruction criteria for
   induced-subgraph freeness.
2. **The `6`-vertex graph $R$ and forbidden-subgraph spectra**: explicit construction of the
   `6`-vertex bipartite graph `graphR` ($C_4$ with pendant leaves at two adjacent cycle vertices),
   twin-free general and bipartite induced-embedding constructors into host graphs, exact
   characteristic polynomials over arbitrary commutative rings (including `ℤ` and `ℝ`), and strict
   / non-strict sorted-eigenvalue lower bounds for `graphR`, `twoK2Graph`, and `doubleStar 2 2`.
3. **Elimination of $P_4 + K_1$ in connected bipartite $\{2K_2, R\}$-free graphs**: every
   connected bipartite graph on an arbitrary vertex type that is induced-free of `twoK2Graph` and
   `graphR` is also induced-free of `pathGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))`.
4. **Induced embeddings into double nested graphs**: explicit embeddings showing that every double
   nested graph `doubleNestedGraph s t` of height `h ≥ 3` with nonempty cells contains `graphR` as
   an induced subgraph, and every `doubleNestedGraph ![c, a] ![b, d]` with `a ≥ 2`, `b ≥ 1`,
   `c ≥ 1`, `d ≥ 2` contains `doubleStar 2 2` as an induced subgraph.

## Main declarations

- **Cospectrality & Cauchy interlacing**:
  `Papers.arxiv_2506_06934.adjEigenvalues_eq_of_areCospectral`,
  `Papers.arxiv_2506_06934.adjEigenvalues_le_of_embedding`,
  `Papers.arxiv_2506_06934.le_adjEigenvalues_of_embedding`,
  `Papers.arxiv_2506_06934.adjEigenvalues_interlace_of_embedding`,
  `Papers.arxiv_2506_06934.adjEigenvalues_interlace_induce`,
  `Papers.arxiv_2506_06934.isInducedSubgraphFree_of_adjEigenvalues_lt`.
- **The graph $R$ & spectral bounds**:
  `Papers.arxiv_2506_06934.graphREdges`,
  `Papers.arxiv_2506_06934.graphR`,
  `Papers.arxiv_2506_06934.graphR_adj`,
  `Papers.arxiv_2506_06934.isBipartite_graphR`,
  `Papers.arxiv_2506_06934.graphREmbedding`,
  `Papers.arxiv_2506_06934.graphREmbeddingOfBipartite`,
  `Papers.arxiv_2506_06934.charpoly_adjMatrix_graphR`,
  `Papers.arxiv_2506_06934.charpoly_adjMatrix_graphR_int`,
  `Papers.arxiv_2506_06934.charpoly_adjMatrix_graphR_real`,
  `Papers.arxiv_2506_06934.adjEigenvalues_graphR_two_pos`,
  `Papers.arxiv_2506_06934.charpoly_adjMatrix_twoK2Graph`,
  `Papers.arxiv_2506_06934.one_le_adjEigenvalues_twoK2Graph_one`,
  `Papers.arxiv_2506_06934.charpoly_adjMatrix_doubleStar_two_two`,
  `Papers.arxiv_2506_06934.one_le_adjEigenvalues_doubleStar_two_two_one`.
- **Forbidden-subgraph consequences**:
  `Papers.arxiv_2506_06934.isInducedSubgraphFree_twoK2Graph_of_adjEigenvalues_one_lt_one`,
  `Papers.arxiv_2506_06934.isInducedSubgraphFree_doubleStar_two_two_of_adjEigenvalues_one_lt_one`,
  `Papers.arxiv_2506_06934.isInducedSubgraphFree_graphR_of_adjEigenvalues_two_nonpos`,
  `Papers.arxiv_2506_06934.isInducedSubgraphFree_pathGraph_four_sum_bot`.
- **Double nested graph obstructions**:
  `Papers.arxiv_2506_06934.graphREmbeddingDoubleNestedGraphOfThreeLe`,
  `Papers.arxiv_2506_06934.not_isInducedSubgraphFree_graphR_doubleNestedGraph_of_three_le`,
  `Papers.arxiv_2506_06934.doubleStarTwoTwoEmbeddingDoubleNestedGraphTwo`,
  `Papers.arxiv_2506_06934.not_isInducedSubgraphFree_doubleStar_two_two_doubleNestedGraph_two`.

## Source correspondence

Corresponds to `double_star_DS.tex`
(`arXiv:2506.06934v1`, Section 3, first part):
- `\label{thm: interlacing}` (Theorem 3.2): `adjEigenvalues_eq_of_areCospectral`,
  `adjEigenvalues_le_of_embedding`, `le_adjEigenvalues_of_embedding`,
  `adjEigenvalues_interlace_of_embedding`, `adjEigenvalues_le_induce`, `le_adjEigenvalues_induce`,
  `adjEigenvalues_interlace_induce`, `isInducedSubgraphFree_of_adjEigenvalues_lt`.
- `\label{fig: C4(0,0,1,1)}` & `\label{cor: forbidden subgraphs}` (Figure 3.1 and spectral inputs to
  Corollary 3.4): `graphREdges`, `graphR`, `graphR_adj`, `graphREmbedding`,
  `graphREmbeddingOfBipartite`, `charpoly_adjMatrix_graphR`, `charpoly_adjMatrix_graphR_int`,
  `charpoly_adjMatrix_graphR_real`, `adjEigenvalues_graphR_two_pos`,
  `charpoly_adjMatrix_twoK2Graph`, `one_le_adjEigenvalues_twoK2Graph_one`,
  `charpoly_adjMatrix_doubleStar_two_two`, `one_le_adjEigenvalues_doubleStar_two_two_one`,
  `isInducedSubgraphFree_twoK2Graph_of_adjEigenvalues_one_lt_one`,
  `isInducedSubgraphFree_doubleStar_two_two_of_adjEigenvalues_one_lt_one`,
  `isInducedSubgraphFree_graphR_of_adjEigenvalues_two_nonpos`.
- `\label{2K2, R free}` & `\label{fig: K22-1,1 contradiction}` (Lemma 3.5 and Figure 3.2):
  `isInducedSubgraphFree_pathGraph_four_sum_bot`.
- `\label{thm: structure}` & `\label{thm: restructure}` (forbidden induced subgraphs inside double
  nested graphs used in Theorems 3.6 and 3.9): `graphREmbeddingDoubleNestedGraphOfThreeLe`,
  `not_isInducedSubgraphFree_graphR_doubleNestedGraph_of_three_le`,
  `doubleStarTwoTwoEmbeddingDoubleNestedGraphTwo`,
  `not_isInducedSubgraphFree_doubleStar_two_two_doubleNestedGraph_two`.

## Formalization Notes

None in the scope of this module.
-/

public section

namespace Papers.arxiv_2506_06934

open SimpleGraph
open scoped Matrix Polynomial

/-! ### 1. Cospectral Sorted Eigenvalues and Cauchy Eigenvalue Interlacing -/

section Interlacing

private lemma adjMatrix_eq_submatrix_of_embedding {V W R : Type*} [Semiring R]
    {A : SimpleGraph V} {B : SimpleGraph W} [DecidableRel A.Adj] [DecidableRel B.Adj]
    (f : B ↪g A) :
    B.adjMatrix R = (A.adjMatrix R).submatrix f.toEmbedding f.toEmbedding := by
  ext u v
  simp [adjMatrix_apply, f.map_rel_iff]

private lemma eigenvalues₀_congr {U : Type*} [Fintype U] [DecidableEq U]
    {M₁ M₂ : Matrix U U ℝ} (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian) (h : M₁ = M₂) :
    h₁.eigenvalues₀ = h₂.eigenvalues₀ := by
  subst h
  rfl

/-- Cospectral finite simple graphs have identical nonincreasingly ordered real adjacency
eigenvalues at every index. -/
theorem adjEigenvalues_eq_of_areCospectral {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.AreCospectral H)
    (i : Fin (Fintype.card V)) :
    G.adjEigenvalues i = H.adjEigenvalues (i.cast h.card_eq) := by
  have hlist : List.ofFn G.adjEigenvalues = List.ofFn H.adjEigenvalues := by
    rw [adjEigenvalues_def, adjEigenvalues_def,
      ← G.isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀,
      ← H.isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀,
      (areCospectral_def G H).mp h]
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hiW : i.val < Fintype.card W := h.card_eq ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hiW, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans (congrArg H.adjEigenvalues (Fin.ext rfl))

/-- **Cauchy eigenvalue interlacing, upper bound**: along any induced graph embedding `f : B ↪g A`,
each sorted adjacency eigenvalue of `B` is bounded above by the corresponding sorted adjacency
eigenvalue of `A`. -/
theorem adjEigenvalues_le_of_embedding {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {A : SimpleGraph V} {B : SimpleGraph W}
    [DecidableRel A.Adj] [DecidableRel B.Adj] (f : B ↪g A) (i : Fin (Fintype.card W)) :
    B.adjEigenvalues i ≤
      A.adjEigenvalues (Fin.castLE (Fintype.card_le_of_embedding f.toEmbedding) i) := by
  rw [adjEigenvalues_def, adjEigenvalues_def,
    eigenvalues₀_congr B.isHermitian_adjMatrix_real
      (A.isHermitian_adjMatrix_real.submatrix f.toEmbedding)
      (adjMatrix_eq_submatrix_of_embedding f)]
  exact A.isHermitian_adjMatrix_real.eigenvalues₀_submatrix_le f.toEmbedding i

/-- **Cauchy eigenvalue interlacing, lower bound**: along any induced graph embedding `f : B ↪g A`,
each sorted adjacency eigenvalue of `B` is bounded below by the shifted sorted adjacency eigenvalue
of index `i + (|V| - |W|)` of `A`. -/
theorem le_adjEigenvalues_of_embedding {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {A : SimpleGraph V} {B : SimpleGraph W}
    [DecidableRel A.Adj] [DecidableRel B.Adj] (f : B ↪g A) (i : Fin (Fintype.card W)) :
    A.adjEigenvalues (Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding f.toEmbedding))
        (i.addNat (Fintype.card V - Fintype.card W))) ≤ B.adjEigenvalues i := by
  rw [adjEigenvalues_def, adjEigenvalues_def,
    eigenvalues₀_congr B.isHermitian_adjMatrix_real
      (A.isHermitian_adjMatrix_real.submatrix f.toEmbedding)
      (adjMatrix_eq_submatrix_of_embedding f)]
  exact A.isHermitian_adjMatrix_real.eigenvalues₀_le_eigenvalues₀_submatrix f.toEmbedding i

/-- **Cauchy eigenvalue interlacing for induced graph embeddings**: for any induced embedding
`f : B ↪g A`, the sorted real adjacency eigenvalues of `B` interlace those of `A`. -/
theorem adjEigenvalues_interlace_of_embedding {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {A : SimpleGraph V} {B : SimpleGraph W}
    [DecidableRel A.Adj] [DecidableRel B.Adj] (f : B ↪g A) (i : Fin (Fintype.card W)) :
    A.adjEigenvalues (Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding f.toEmbedding))
        (i.addNat (Fintype.card V - Fintype.card W))) ≤ B.adjEigenvalues i ∧
      B.adjEigenvalues i ≤
        A.adjEigenvalues (Fin.castLE (Fintype.card_le_of_embedding f.toEmbedding) i) :=
  ⟨le_adjEigenvalues_of_embedding f i, adjEigenvalues_le_of_embedding f i⟩

/-- Upper Cauchy eigenvalue interlacing bound for the induced subgraph `A.induce S` on `S : Set V`.
-/
theorem adjEigenvalues_le_induce {V : Type*} [Fintype V] [DecidableEq V]
    {A : SimpleGraph V} [DecidableRel A.Adj] (S : Set V) [Fintype S]
    [DecidableRel (A.induce S).Adj] (i : Fin (Fintype.card S)) :
    (A.induce S).adjEigenvalues i ≤
      A.adjEigenvalues
        (Fin.castLE (Fintype.card_le_of_embedding (Embedding.induce (G := A) S).toEmbedding) i) :=
  adjEigenvalues_le_of_embedding (Embedding.induce S) i

/-- Lower Cauchy eigenvalue interlacing bound for the induced subgraph `A.induce S` on `S : Set V`.
-/
theorem le_adjEigenvalues_induce {V : Type*} [Fintype V] [DecidableEq V]
    {A : SimpleGraph V} [DecidableRel A.Adj] (S : Set V) [Fintype S]
    [DecidableRel (A.induce S).Adj] (i : Fin (Fintype.card S)) :
    A.adjEigenvalues
        (Fin.cast (Nat.add_sub_of_le
          (Fintype.card_le_of_embedding (Embedding.induce (G := A) S).toEmbedding))
          (i.addNat (Fintype.card V - Fintype.card S))) ≤
      (A.induce S).adjEigenvalues i :=
  le_adjEigenvalues_of_embedding (Embedding.induce S) i

/-- **Cauchy eigenvalue interlacing for induced subgraphs**: for every vertex subset `S : Set V`,
the sorted real adjacency eigenvalues of `A.induce S` interlace those of `A`. -/
theorem adjEigenvalues_interlace_induce {V : Type*} [Fintype V] [DecidableEq V]
    {A : SimpleGraph V} [DecidableRel A.Adj] (S : Set V) [Fintype S]
    [DecidableRel (A.induce S).Adj] (i : Fin (Fintype.card S)) :
    A.adjEigenvalues
        (Fin.cast (Nat.add_sub_of_le
          (Fintype.card_le_of_embedding (Embedding.induce (G := A) S).toEmbedding))
          (i.addNat (Fintype.card V - Fintype.card S))) ≤
      (A.induce S).adjEigenvalues i ∧
      (A.induce S).adjEigenvalues i ≤
        A.adjEigenvalues
          (Fin.castLE (Fintype.card_le_of_embedding (Embedding.induce (G := A) S).toEmbedding) i) :=
  adjEigenvalues_interlace_of_embedding (Embedding.induce S) i

/-- Contrapositive interlacing obstruction: if at some index `i` of `B`, every matching index `j`
of `A` satisfies `A.adjEigenvalues j < B.adjEigenvalues i`, then `A` is induced-`B`-free. -/
theorem isInducedSubgraphFree_of_adjEigenvalues_lt {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {A : SimpleGraph V} {B : SimpleGraph W}
    [DecidableRel A.Adj] [DecidableRel B.Adj] (i : Fin (Fintype.card W))
    (hlt : ∀ j : Fin (Fintype.card V), j.val = i.val → A.adjEigenvalues j < B.adjEigenvalues i) :
    A.IsInducedSubgraphFree B := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  have hle := adjEigenvalues_le_of_embedding f i
  exact (hlt (Fin.castLE (Fintype.card_le_of_embedding f.toEmbedding) i) rfl).not_ge hle

end Interlacing

/-! ### 2. The `6`-Vertex Graph $R$ and Forbidden Subgraph Eigenvalue Bounds -/

section GraphRAndSpectra

/-- Edge finset of the `6`-vertex graph consisting of a `4`-cycle `0 - 1 - 2 - 3 - 0` together
with pendant leaves `5` attached to `2` and `4` attached to `3`. -/
def graphREdges : Finset (Sym2 (Fin 6)) :=
  {s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(2, 5), s(3, 4)}

/-- Definitional expansion of `graphREdges`. -/
theorem graphREdges_def :
    graphREdges = {s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(2, 5), s(3, 4)} := by
  rfl

/-- The `6`-vertex bipartite graph formed from the `4`-cycle `0 - 1 - 2 - 3 - 0` by attaching a
pendant leaf `5` at `2` and a pendant leaf `4` at `3`. -/
def graphR : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet (graphREdges : Set (Sym2 (Fin 6)))

/-- Definitional expansion of `graphR`. -/
theorem graphR_def : graphR = SimpleGraph.fromEdgeSet (graphREdges : Set (Sym2 (Fin 6))) := by
  rfl

/-- Adjacency characterization of `graphR` in terms of membership in `graphREdges`. -/
@[simp, grind =]
theorem graphR_adj {u v : Fin 6} : graphR.Adj u v ↔ s(u, v) ∈ graphREdges := by
  rw [graphR_def, fromEdgeSet_adj, Finset.mem_coe]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rintro rfl
  fin_cases u <;> simp [graphREdges_def] at h

/-- Decidable adjacency instance for `graphR`. -/
instance instDecidableRelGraphRAdj : DecidableRel graphR.Adj :=
  fun u v ↦ decidable_of_iff (s(u, v) ∈ graphREdges) graphR_adj.symm

/-- The `6`-vertex graph `graphR` is bipartite (`2`-colorable), with color classes `{0, 2, 4}` and
`{1, 3, 5}`. -/
theorem isBipartite_graphR : graphR.IsBipartite :=
  ⟨Coloring.mk (fun | 0 | 2 | 4 => (0 : Fin 2) | 1 | 3 | 5 => 1)
    (by intro u v huv; fin_cases u <;> fin_cases v <;> simp_all [graphREdges_def])⟩

private lemma twin_free_graphR :
    ∀ i j : Fin 6, (∀ k : Fin 6, graphR.Adj i k ↔ graphR.Adj j k) → i = j := by
  decide

/-- Construct an induced graph embedding `graphR ↪g H` from `6` vertices `(a, b, c, d, e, f)`
satisfying the `6` edges `ab, bc, cd, da, de, cf` and `9` non-edges of `graphR` (vertex
distinctness is automatic because `graphR` is twin-free). -/
def graphREmbedding {V : Type*} {H : SimpleGraph V} {a b c d e f : V}
    (hab : H.Adj a b) (hbc : H.Adj b c) (hcd : H.Adj c d) (hda : H.Adj d a)
    (hde : H.Adj d e) (hcf : H.Adj c f)
    (hac : ¬ H.Adj a c) (hae : ¬ H.Adj a e) (haf : ¬ H.Adj a f)
    (hbd : ¬ H.Adj b d) (hbe : ¬ H.Adj b e) (hbf : ¬ H.Adj b f)
    (hce : ¬ H.Adj c e) (hdf : ¬ H.Adj d f) (hef : ¬ H.Adj e f) :
    graphR ↪g H :=
  let fn : Fin 6 → V | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f
  have hadj : ∀ i j : Fin 6, H.Adj (fn i) (fn j) ↔ graphR.Adj i j := by
    have hba := hab.symm; have hcb := hbc.symm; have hdc := hcd.symm; have had := hda.symm
    have hed := hde.symm; have hfc := hcf.symm
    have hca : ¬ H.Adj c a := fun h ↦ hac h.symm
    have hea : ¬ H.Adj e a := fun h ↦ hae h.symm
    have hfa : ¬ H.Adj f a := fun h ↦ haf h.symm
    have hdb : ¬ H.Adj d b := fun h ↦ hbd h.symm
    have heb : ¬ H.Adj e b := fun h ↦ hbe h.symm
    have hfb : ¬ H.Adj f b := fun h ↦ hbf h.symm
    have hec : ¬ H.Adj e c := fun h ↦ hce h.symm
    have hfd : ¬ H.Adj f d := fun h ↦ hdf h.symm
    have hfe : ¬ H.Adj f e := fun h ↦ hef h.symm
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [fn, SimpleGraph.irrefl, hab, hba, hbc, hcb, hcd, hdc, hda, had, hde, hed, hcf,
        hfc, hac, hca, hae, hea, haf, hfa, hbd, hdb, hbe, heb, hbf, hfb, hce, hec, hdf, hfd, hef,
        hfe, true_iff, false_iff] <;> decide
  { toFun := fn
    inj' := fun i j hij ↦ twin_free_graphR i j fun k ↦ by rw [← hadj i k, ← hadj j k, hij]
    map_rel_iff' := hadj _ _ }

private lemma fin2_eq_of_ne_of_ne {x y z : Fin 2} (hxy : x ≠ y) (hzy : z ≠ y) : x = z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all

/-- Construct an induced embedding `graphR ↪g H` into a bipartite graph `H` from the `6` edges
`ab, bc, cd, da, de, cf` and only the `3` cross-part non-edges `af, be, ef`: any `2`-coloring of
`H` forces `{a, c, e}` and `{b, d, f}` to lie in monochromatic parts, eliminating all `6` same-part
edges automatically, and twin-freeness of `graphR` gives distinctness automatically. -/
noncomputable def graphREmbeddingOfBipartite {V : Type*} {H : SimpleGraph V} (hbip : H.IsBipartite)
    {a b c d e f : V}
    (hab : H.Adj a b) (hbc : H.Adj b c) (hcd : H.Adj c d) (hda : H.Adj d a)
    (hde : H.Adj d e) (hcf : H.Adj c f)
    (haf : ¬ H.Adj a f) (hbe : ¬ H.Adj b e) (hef : ¬ H.Adj e f) :
    graphR ↪g H :=
  let col : H.Coloring (Fin 2) := Classical.choice hbip
  have hca : col c = col a := fin2_eq_of_ne_of_ne (col.valid hbc).symm (col.valid hab)
  have hdb : col d = col b := fin2_eq_of_ne_of_ne (col.valid hcd).symm (col.valid hbc)
  have hec : col e = col c := fin2_eq_of_ne_of_ne (col.valid hde).symm (col.valid hcd)
  have hfd : col f = col d := fin2_eq_of_ne_of_ne (col.valid hcf).symm (col.valid hcd).symm
  graphREmbedding hab hbc hcd hda hde hcf
    (fun h ↦ col.valid h hca.symm)
    (fun h ↦ col.valid h (hec.trans hca).symm)
    haf
    (fun h ↦ col.valid h hdb.symm)
    hbe
    (fun h ↦ col.valid h (hfd.trans hdb).symm)
    (fun h ↦ col.valid h hec.symm)
    (fun h ↦ col.valid h hfd.symm)
    hef

/-! #### Characteristic polynomials and sorted-eigenvalue bounds -/

private lemma map_adjMatrix_ringHom {V R S : Type*} [Semiring R] [Semiring S] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : R →+* S) :
    (G.adjMatrix R).map f = G.adjMatrix S := by
  ext i j
  simp only [Matrix.map_apply, adjMatrix_apply]
  split_ifs <;> simp

private lemma charpoly_adjMatrix_map {V R S : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    [CommRing S] (G : SimpleGraph V) [DecidableRel G.Adj] (f : R →+* S) :
    (G.adjMatrix R).charpoly.map f = (G.adjMatrix S).charpoly := by
  rw [← Matrix.charpoly_map, map_adjMatrix_ringHom]

private lemma not_forall_ge_of_multiset_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : Fin (Fintype.card V)) (p : ℝ → Prop)
    (S : Multiset ℝ) (hSle : S ≤ G.spectrumMultiset) (hcard : k.val + 1 ≤ S.card)
    (hall : ∀ x ∈ S, p x) (hnot : ∀ j : Fin (Fintype.card V), k ≤ j → ¬ p (G.adjEigenvalues j)) :
    False := by
  classical
  have hfle : S.card ≤ (G.spectrumMultiset.filter p).card := by
    have hself : S.filter p = S := Multiset.filter_eq_self.mpr hall
    rw [← hself]
    exact Multiset.card_le_card (Multiset.filter_le_filter p hSle)
  have hmap : (G.spectrumMultiset.filter p).card =
      (Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ p (G.adjEigenvalues j))).card := by
    rw [G.spectrumMultiset_eq_map_adjEigenvalues, Multiset.filter_map, Multiset.card_map,
      Finset.card_def, Finset.filter_val]
    exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ Iff.rfl)
  have hsub : (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ p (G.adjEigenvalues j)) ⊆
      Finset.Iio k := fun j hj ↦
    Finset.mem_Iio.mpr (lt_of_not_ge fun hkj ↦ hnot j hkj (Finset.mem_filter.mp hj).2)
  have hub :
      (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ p (G.adjEigenvalues j)).card ≤ k.val :=
    (Finset.card_le_card hsub).trans_eq (by simp)
  omega

private lemma le_adjEigenvalues_of_multiset_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : Fin (Fintype.card V)) (c : ℝ)
    (S : Multiset ℝ) (hSle : S ≤ G.spectrumMultiset) (hcard : k.val + 1 ≤ S.card)
    (hall : ∀ x ∈ S, c ≤ x) :
    c ≤ G.adjEigenvalues k := by
  by_contra! hlt
  exact not_forall_ge_of_multiset_le G k (fun x ↦ c ≤ x) S hSle hcard hall fun j hkj ↦
    not_le_of_gt ((G.adjEigenvalues_antitone hkj).trans_lt hlt)

private lemma lt_adjEigenvalues_of_multiset_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : Fin (Fintype.card V)) (c : ℝ)
    (S : Multiset ℝ) (hSle : S ≤ G.spectrumMultiset) (hcard : k.val + 1 ≤ S.card)
    (hall : ∀ x ∈ S, c < x) :
    c < G.adjEigenvalues k := by
  by_contra! hle
  exact not_forall_ge_of_multiset_le G k (fun x ↦ c < x) S hSle hcard hall fun j hkj ↦
    not_lt_of_ge ((G.adjEigenvalues_antitone hkj).trans hle)

private def graphR5Edges : Finset (Sym2 (Fin 5)) :=
  {s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(3, 4)}

private def graphR5 : SimpleGraph (Fin 5) :=
  SimpleGraph.fromEdgeSet (graphR5Edges : Set (Sym2 (Fin 5)))

private lemma graphR5_adj {u v : Fin 5} : graphR5.Adj u v ↔ s(u, v) ∈ graphR5Edges := by
  change (SimpleGraph.fromEdgeSet (graphR5Edges : Set (Sym2 (Fin 5)))).Adj u v ↔ _
  rw [fromEdgeSet_adj, Finset.mem_coe]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rintro rfl
  fin_cases u <;> simp [graphR5Edges] at h

private instance instDecidableRelGraphR5Adj : DecidableRel graphR5.Adj :=
  fun u v ↦ decidable_of_iff (s(u, v) ∈ graphR5Edges) graphR5_adj.symm

private def cycleFourIsoK22 : cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2) where
  toEquiv :=
    { toFun := fun | 0 => .inl 0 | 1 => .inr 0 | 2 => .inl 1 | 3 => .inr 1
      invFun := fun | .inl 0 => 0 | .inr 0 => 1 | .inl 1 => 2 | .inr 1 => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := by rintro (i | i) <;> fin_cases i <;> rfl }
  map_rel_iff' := by intro a b; fin_cases a <;> fin_cases b <;> decide

private def pathThreeIsoCycleFourNeThree :
    pathGraph 3 ≃g (cycleGraph 4).induce {v : Fin 4 | v ≠ 3} where
  toEquiv :=
    { toFun := fun | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩
      invFun := fun v ↦ if v.1 = 0 then 0 else if v.1 = 1 then 1 else 2
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := by
        rintro ⟨v, hv⟩
        fin_cases v <;> first | rfl | exact False.elim (hv rfl) }
  map_rel_iff' := by intro i j; fin_cases i <;> fin_cases j <;> decide

private def graphR5IsoBridgeJoin :
    graphR5 ≃g bridgeJoin (cycleGraph 4) (⊥ : SimpleGraph Unit) 3 () where
  toEquiv :=
    { toFun := fun | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inr ()
      invFun := fun | .inl 0 => 0 | .inl 1 => 1 | .inl 2 => 2 | .inl 3 => 3 | .inr () => 4
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := by rintro (i | ⟨⟩) <;> [fin_cases i; skip] <;> rfl }
  map_rel_iff' {x y} := by
    fin_cases x <;> fin_cases y <;>
      simp only [Equiv.coe_fn_mk, bridgeJoin_adj_inl_inl, bridgeJoin_adj_inl_inr,
        bridgeJoin_adj_inr_inl, bridgeJoin_adj_inr_inr, graphR5_adj, graphR5Edges, bot_adj] <;>
      decide

private def pathFourIsoGraphR5NeTwo :
    pathGraph 4 ≃g graphR5.induce {v : Fin 5 | v ≠ 2} where
  toEquiv :=
    { toFun := fun
        | 0 => ⟨1, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨3, by decide⟩ | 3 => ⟨4, by decide⟩
      invFun := fun v ↦
        if v.1 = 1 then 0 else if v.1 = 0 then 1 else if v.1 = 3 then 2 else 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := by
        rintro ⟨v, hv⟩
        fin_cases v <;> first | rfl | exact False.elim (hv rfl) }
  map_rel_iff' {i j} := by
    fin_cases i <;> fin_cases j <;> simp [graphR5_adj, graphR5Edges, pathGraph_adj]

private def graphRIsoBridgeJoin :
    graphR ≃g bridgeJoin graphR5 (⊥ : SimpleGraph Unit) 2 () where
  toEquiv :=
    { toFun := fun
        | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inr ()
      invFun := fun
        | .inl 0 => 0 | .inl 1 => 1 | .inl 2 => 2 | .inl 3 => 3 | .inl 4 => 4 | .inr () => 5
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := by rintro (i | ⟨⟩) <;> [fin_cases i; skip] <;> rfl }
  map_rel_iff' {x y} := by
    fin_cases x <;> fin_cases y <;> simp [graphR5_adj, graphR5Edges, graphREdges_def]

/-- Over `ℤ`, the monic adjacency characteristic polynomial of `graphR` equals
`X ^ 6 - 6 * X ^ 4 + 5 * X ^ 2 - 1`. -/
theorem charpoly_adjMatrix_graphR_int :
    (graphR.adjMatrix ℤ).charpoly =
      Polynomial.X ^ 6 - 6 * Polynomial.X ^ 4 + 5 * Polynomial.X ^ 2 - 1 := by
  have hunit : IsEmpty ↑({w : Unit | w ≠ ()} : Set Unit) :=
    ⟨fun ⟨w, hw⟩ ↦ hw (Subsingleton.elim w ())⟩
  have hc4 : ((cycleGraph 4).adjMatrix ℤ).charpoly = Polynomial.X ^ 4 - 4 * Polynomial.X ^ 2 := by
    rw [cycleFourIsoK22.charpoly_adjMatrix_eq ℤ,
      charpoly_adjMatrix_completeBipartiteGraph_int (by decide) (by decide)]
    norm_num
    ring
  have hp3 : ((pathGraph 3).adjMatrix ℤ).charpoly = Polynomial.X ^ 3 - 2 * Polynomial.X := by
    rw [charpoly_adjMatrix_pathGraph_add_two ℤ 1, charpoly_adjMatrix_pathGraph_two,
      charpoly_adjMatrix_pathGraph_one]
    ring
  have hp4 : ((pathGraph 4).adjMatrix ℤ).charpoly =
      Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 + 1 := by
    rw [charpoly_adjMatrix_pathGraph_add_two ℤ 2, hp3, charpoly_adjMatrix_pathGraph_two]
    ring
  have hr5 : (graphR5.adjMatrix ℤ).charpoly =
      Polynomial.X ^ 5 - 5 * Polynomial.X ^ 3 + 2 * Polynomial.X := by
    rw [graphR5IsoBridgeJoin.charpoly_adjMatrix_eq ℤ, charpoly_adjMatrix_bridgeJoin, hc4,
      charpoly_adjMatrix_of_unique, ← pathThreeIsoCycleFourNeThree.charpoly_adjMatrix_eq ℤ, hp3,
      charpoly_adjMatrix_of_isEmpty]
    ring
  rw [graphRIsoBridgeJoin.charpoly_adjMatrix_eq ℤ, charpoly_adjMatrix_bridgeJoin, hr5,
    charpoly_adjMatrix_of_unique, ← pathFourIsoGraphR5NeTwo.charpoly_adjMatrix_eq ℤ, hp4,
    charpoly_adjMatrix_of_isEmpty]
  ring

/-- Over any commutative ring `R`, the monic adjacency characteristic polynomial of `graphR` equals
`X ^ 6 - 6 * X ^ 4 + 5 * X ^ 2 - 1`. -/
theorem charpoly_adjMatrix_graphR (R : Type*) [CommRing R] :
    (graphR.adjMatrix R).charpoly =
      Polynomial.X ^ 6 - 6 * Polynomial.X ^ 4 + 5 * Polynomial.X ^ 2 - 1 := by
  rw [← charpoly_adjMatrix_map graphR (Int.castRingHom R), charpoly_adjMatrix_graphR_int]
  simp

/-- Over `ℝ`, the monic adjacency characteristic polynomial of `graphR` equals
`X ^ 6 - 6 * X ^ 4 + 5 * X ^ 2 - 1`. -/
theorem charpoly_adjMatrix_graphR_real :
    (graphR.adjMatrix ℝ).charpoly =
      Polynomial.X ^ 6 - 6 * Polynomial.X ^ 4 + 5 * Polynomial.X ^ 2 - 1 :=
  charpoly_adjMatrix_graphR ℝ

/-- The third largest real adjacency eigenvalue (index `2`) of `graphR` is strictly positive:
`graphR` has three distinct positive roots in `(0, 7/10)`, `(7/10, 1)`, and `(1, 3)`. -/
theorem adjEigenvalues_graphR_two_pos : 0 < graphR.adjEigenvalues ⟨2, by decide⟩ := by
  classical
  let f : ℝ → ℝ := fun x ↦ x ^ 6 - 6 * x ^ 4 + 5 * x ^ 2 - 1
  have hf_eval : ∀ x : ℝ, ((graphR.adjMatrix ℝ).charpoly).eval x = f x := fun x ↦ by
    rw [charpoly_adjMatrix_graphR_real]
    simp [f]
  have hcont : Continuous f :=
    (((continuous_pow 6).sub (continuous_const.mul (continuous_pow 4))).add
      (continuous_const.mul (continuous_pow 2))).sub continuous_const
  have hf0 : f 0 = -1 := by norm_num [f]
  have hf07 : f (7 / 10 : ℝ) = 127049 / 1000000 := by norm_num [f]
  have hf1 : f 1 = -1 := by norm_num [f]
  have hf3 : f 3 = 287 := by norm_num [f]
  obtain ⟨r₃, hr₃_mem, hr₃_eq⟩ : ∃ r₃ ∈ Set.Icc (0 : ℝ) (7 / 10), f r₃ = 0 :=
    intermediate_value_Icc (by norm_num) hcont.continuousOn
      (by rw [hf0, hf07]; constructor <;> norm_num)
  obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ : ∃ r₂ ∈ Set.Icc (7 / 10 : ℝ) 1, f r₂ = 0 :=
    intermediate_value_Icc' (by norm_num) hcont.continuousOn
      (by rw [hf1, hf07]; constructor <;> norm_num)
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ : ∃ r₁ ∈ Set.Icc (1 : ℝ) 3, f r₁ = 0 :=
    intermediate_value_Icc (by norm_num) hcont.continuousOn
      (by rw [hf1, hf3]; constructor <;> norm_num)
  have hr₃_pos : 0 < r₃ := lt_of_le_of_ne hr₃_mem.1 fun h ↦ by
    rw [← h, hf0] at hr₃_eq; norm_num at hr₃_eq
  have hr₃_lt : r₃ < 7 / 10 := lt_of_le_of_ne hr₃_mem.2 fun h ↦ by
    rw [h, hf07] at hr₃_eq; norm_num at hr₃_eq
  have hr₂_gt : 7 / 10 < r₂ := lt_of_le_of_ne hr₂_mem.1 fun h ↦ by
    rw [← h, hf07] at hr₂_eq; norm_num at hr₂_eq
  have hr₂_lt : r₂ < 1 := lt_of_le_of_ne hr₂_mem.2 fun h ↦ by
    rw [h, hf1] at hr₂_eq; norm_num at hr₂_eq
  have hr₁_gt : 1 < r₁ := lt_of_le_of_ne hr₁_mem.1 fun h ↦ by
    rw [← h, hf1] at hr₁_eq; norm_num at hr₁_eq
  let S : Finset ℝ := {r₁, r₂, r₃}
  have hScard : S.val.card = 3 := by
    rw [← Finset.card_def]
    dsimp [S]
    rw [Finset.card_insert_of_notMem
        (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨by linarith, by linarith⟩),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; linarith),
      Finset.card_singleton]
  have hSmem : ∀ x ∈ S, x ∈ graphR.spectrumMultiset := by
    intro x hx
    rw [mem_spectrumMultiset_iff_eval_charpoly_eq_zero, hf_eval]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hr₁_eq
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hr₂_eq
      · rw [Finset.mem_singleton.mp hx]; exact hr₃_eq
  have hSle : S.val ≤ graphR.spectrumMultiset := by
    rw [Multiset.le_iff_count]
    intro a
    by_cases ha : a ∈ S
    · have hc1 : S.val.count a ≤ 1 := Multiset.nodup_iff_count_le_one.mp S.nodup a
      have hcpos : 0 < graphR.spectrumMultiset.count a := Multiset.count_pos.mpr (hSmem a ha)
      omega
    · have hc0 : S.val.count a = 0 := Multiset.count_eq_zero.mpr (by rwa [Finset.mem_val])
      omega
  have hSpos : ∀ x ∈ S.val, (0 : ℝ) < x := by
    intro x hx
    rw [← Finset.mem_def] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · linarith
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · linarith
      · rw [Finset.mem_singleton.mp hx]; exact hr₃_pos
  exact lt_adjEigenvalues_of_multiset_le graphR ⟨2, by decide⟩ 0 S.val hSle (by rw [hScard]) hSpos

private def topFinTwoIsoPathGraphTwo : (⊤ : SimpleGraph (Fin 2)) ≃g pathGraph 2 where
  toEquiv := Equiv.refl (Fin 2)
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

/-- Over any commutative ring `R`, the monic adjacency characteristic polynomial of `twoK2Graph`
equals `(X ^ 2 - 1) ^ 2`. -/
theorem charpoly_adjMatrix_twoK2Graph (R : Type*) [CommRing R] :
    (twoK2Graph.adjMatrix R).charpoly = (Polynomial.X ^ 2 - 1) ^ 2 := by
  have hmat : twoK2Graph.adjMatrix R =
      ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).adjMatrix R := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [adjMatrix_apply]
  rw [hmat, charpoly_adjMatrix_sum, topFinTwoIsoPathGraphTwo.charpoly_adjMatrix_eq R,
    charpoly_adjMatrix_pathGraph_two]
  ring

/-- The second largest real adjacency eigenvalue (index `1`) of `twoK2Graph` is at least `1`. -/
theorem one_le_adjEigenvalues_twoK2Graph_one :
    1 ≤ twoK2Graph.adjEigenvalues ⟨1, by decide⟩ := by
  have hspec : twoK2Graph.spectrumMultiset = ({1, 1} : Multiset ℝ) + {-1, -1} := by
    have hpoly : (twoK2Graph.adjMatrix ℝ).charpoly =
        ((Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (1 : ℝ))) *
          ((Polynomial.X - Polynomial.C (-1 : ℝ)) * (Polynomial.X - Polynomial.C (-1 : ℝ))) := by
      rw [charpoly_adjMatrix_twoK2Graph]; simp only [map_one, map_neg]; ring
    rw [spectrumMultiset_def, hpoly,
      Polynomial.roots_mul (mul_ne_zero
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))),
      Polynomial.roots_mul
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_mul
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  exact le_adjEigenvalues_of_multiset_le twoK2Graph ⟨1, by decide⟩ 1 ({1, 1} : Multiset ℝ)
    (Multiset.le_iff_exists_add.mpr ⟨{-1, -1}, hspec⟩) (by decide) (by simp)

private def doubleStarTwoTwoIsoBridgeJoin :
    doubleStar 2 2 ≃g
      bridgeJoin (completeBipartiteGraph (Fin 1) (Fin 2))
        (completeBipartiteGraph (Fin 1) (Fin 2)) (.inl 0) (.inl 0) where
  toEquiv :=
    { toFun := fun
        | .inl none => .inl (.inl 0)
        | .inl (some i) => .inl (.inr i)
        | .inr none => .inr (.inl 0)
        | .inr (some j) => .inr (.inr j)
      invFun := fun
        | .inl (.inl _) => .inl none
        | .inl (.inr i) => .inl (some i)
        | .inr (.inl _) => .inr none
        | .inr (.inr j) => .inr (some j)
      left_inv := by rintro ((_ | _) | (_ | _)) <;> rfl
      right_inv := by
        rintro ((u | _) | (v | _))
        · fin_cases u; rfl
        · rfl
        · fin_cases v; rfl
        · rfl }
  map_rel_iff' {x y} := by
    rcases x with (_ | i) | (_ | j) <;> rcases y with (_ | i') | (_ | j') <;> simp

private def botFinTwoIsoK12NeCenter :
    (⊥ : SimpleGraph (Fin 2)) ≃g
      (completeBipartiteGraph (Fin 1) (Fin 2)).induce {v | v ≠ .inl 0} where
  toEquiv :=
    { toFun := fun i ↦ ⟨.inr i, Sum.inr_ne_inl⟩
      invFun := fun v ↦ match hv : v.1 with
        | .inr i => i
        | .inl u => False.elim (v.2 (by fin_cases u; exact hv))
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨u | i, hne⟩
        · fin_cases u; exact False.elim (hne rfl)
        · rfl }
  map_rel_iff' {i j} := by simp

/-- Over any commutative ring `R`, the monic adjacency characteristic polynomial of
`doubleStar 2 2` equals `X ^ 6 - 5 * X ^ 4 + 4 * X ^ 2`. -/
theorem charpoly_adjMatrix_doubleStar_two_two (R : Type*) [CommRing R] :
    ((doubleStar 2 2).adjMatrix R).charpoly =
      Polynomial.X ^ 6 - 5 * Polynomial.X ^ 4 + 4 * Polynomial.X ^ 2 := by
  have hint : ((doubleStar 2 2).adjMatrix ℤ).charpoly =
      Polynomial.X ^ 6 - 5 * Polynomial.X ^ 4 + 4 * Polynomial.X ^ 2 := by
    have hbot : ((⊥ : SimpleGraph (Fin 2)).adjMatrix ℤ).charpoly = Polynomial.X ^ 2 := by
      have hz : (⊥ : SimpleGraph (Fin 2)).adjMatrix ℤ = 0 := by ext i j; simp [adjMatrix_apply]
      rw [hz, Matrix.charpoly_zero, Fintype.card_fin]
    rw [doubleStarTwoTwoIsoBridgeJoin.charpoly_adjMatrix_eq ℤ, charpoly_adjMatrix_bridgeJoin,
      charpoly_adjMatrix_completeBipartiteGraph_int (by decide) (by decide),
      ← botFinTwoIsoK12NeCenter.charpoly_adjMatrix_eq ℤ, hbot]
    norm_num
    ring
  rw [← charpoly_adjMatrix_map (doubleStar 2 2) (Int.castRingHom R), hint]
  simp

/-- The second largest real adjacency eigenvalue (index `1`) of `doubleStar 2 2` is at least `1`. -/
theorem one_le_adjEigenvalues_doubleStar_two_two_one :
    1 ≤ (doubleStar 2 2).adjEigenvalues ⟨1, by decide⟩ := by
  have hspec : (doubleStar 2 2).spectrumMultiset =
      ({2, 1} : Multiset ℝ) + (({0} + {0}) + ({-1} + {-2})) := by
    have hpoly : ((doubleStar 2 2).adjMatrix ℝ).charpoly =
        ((Polynomial.X - Polynomial.C (2 : ℝ)) * (Polynomial.X - Polynomial.C (1 : ℝ))) *
          (((Polynomial.X - Polynomial.C (0 : ℝ)) * (Polynomial.X - Polynomial.C (0 : ℝ))) *
            ((Polynomial.X - Polynomial.C (-1 : ℝ)) * (Polynomial.X - Polynomial.C (-2 : ℝ)))) := by
      rw [charpoly_adjMatrix_doubleStar_two_two]
      simp only [map_ofNat, map_one, map_zero, map_neg]
      ring
    have hne (a b : ℝ) :
        (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero a) (Polynomial.X_sub_C_ne_zero b)
    rw [spectrumMultiset_def, hpoly,
      Polynomial.roots_mul (mul_ne_zero (hne 2 1) (mul_ne_zero (hne 0 0) (hne (-1) (-2)))),
      Polynomial.roots_mul (mul_ne_zero (hne 0 0) (hne (-1) (-2))),
      Polynomial.roots_mul (hne 2 1), Polynomial.roots_mul (hne 0 0),
      Polynomial.roots_mul (hne (-1) (-2)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  exact le_adjEigenvalues_of_multiset_le (doubleStar 2 2) ⟨1, by decide⟩ 1 ({2, 1} : Multiset ℝ)
    (Multiset.le_iff_exists_add.mpr ⟨({0} + {0}) + ({-1} + {-2}), hspec⟩) (by decide)
    (by
      intro x hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> norm_num)

/-- Every finite simple graph whose second largest eigenvalue (index `1`, when present) is strictly
less than `1` is induced-free of `twoK2Graph`. -/
theorem isInducedSubgraphFree_twoK2Graph_of_adjEigenvalues_one_lt_one {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h1 : ∀ j : Fin (Fintype.card V), j.val = 1 → G.adjEigenvalues j < 1) :
    G.IsInducedSubgraphFree twoK2Graph :=
  isInducedSubgraphFree_of_adjEigenvalues_lt ⟨1, by decide⟩ fun j hj ↦
    (h1 j hj).trans_le one_le_adjEigenvalues_twoK2Graph_one

/-- Every finite simple graph whose second largest eigenvalue (index `1`, when present) is strictly
less than `1` is induced-free of `doubleStar 2 2`. -/
theorem isInducedSubgraphFree_doubleStar_two_two_of_adjEigenvalues_one_lt_one {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h1 : ∀ j : Fin (Fintype.card V), j.val = 1 → G.adjEigenvalues j < 1) :
    G.IsInducedSubgraphFree (doubleStar 2 2) :=
  isInducedSubgraphFree_of_adjEigenvalues_lt ⟨1, by decide⟩ fun j hj ↦
    (h1 j hj).trans_le one_le_adjEigenvalues_doubleStar_two_two_one

/-- Every finite simple graph whose third largest eigenvalue (index `2`, when present) is
nonpositive is induced-free of `graphR`. -/
theorem isInducedSubgraphFree_graphR_of_adjEigenvalues_two_nonpos {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : ∀ j : Fin (Fintype.card V), j.val = 2 → G.adjEigenvalues j ≤ 0) :
    G.IsInducedSubgraphFree graphR :=
  isInducedSubgraphFree_of_adjEigenvalues_lt ⟨2, by decide⟩ fun j hj ↦
    (h2 j hj).trans_lt adjEigenvalues_graphR_two_pos

end GraphRAndSpectra

/-! ### 3. Connected Bipartite `{2K₂, R}`-Free Graphs Are `(P₄ + K₁)`-Free -/

section PathFourSumBotFree

private lemma twin_free_twoK2Graph :
    ∀ x y : Fin 2 ⊕ Fin 2,
      (∀ z : Fin 2 ⊕ Fin 2, twoK2Graph.Adj x z ↔ twoK2Graph.Adj y z) → x = y := by
  decide

private def twoK2Embedding {V : Type*} {H : SimpleGraph V} {a b c d : V}
    (hab : H.Adj a b) (hcd : H.Adj c d)
    (hac : ¬ H.Adj a c) (had : ¬ H.Adj a d) (hbc : ¬ H.Adj b c) (hbd : ¬ H.Adj b d) :
    twoK2Graph ↪g H :=
  let fn : Fin 2 ⊕ Fin 2 → V
    | .inl 0 => a | .inl 1 => b | .inr 0 => c | .inr 1 => d
  have hadj : ∀ x y : Fin 2 ⊕ Fin 2, H.Adj (fn x) (fn y) ↔ twoK2Graph.Adj x y := by
    have hba := hab.symm; have hdc := hcd.symm
    have hca : ¬ H.Adj c a := fun h ↦ hac h.symm
    have hda : ¬ H.Adj d a := fun h ↦ had h.symm
    have hcb : ¬ H.Adj c b := fun h ↦ hbc h.symm
    have hdb : ¬ H.Adj d b := fun h ↦ hbd h.symm
    rintro (u | u) (v | v) <;> fin_cases u <;> fin_cases v <;>
      simp only [fn, SimpleGraph.irrefl, hab, hba, hcd, hdc, hac, hca, had, hda, hbc, hcb, hbd,
        hdb, true_iff, false_iff] <;> decide
  { toFun := fn
    inj' := fun x y hxy ↦ twin_free_twoK2Graph x y fun z ↦ by rw [← hadj x z, ← hadj y z, hxy]
    map_rel_iff' := hadj _ _ }

private lemma exists_adj_of_connected_of_ne {V : Type*} {H : SimpleGraph V}
    (hconn : H.Connected) {u v : V} (huv : u ≠ v) : ∃ t : V, H.Adj u t := by
  obtain ⟨p⟩ := hconn.preconnected u v
  cases p with
  | nil => exact False.elim (huv rfl)
  | @cons _ t _ hut _ => exact ⟨t, hut⟩

/-- Every connected bipartite graph `H` that is induced-free of both `twoK2Graph` and `graphR` is
induced-free of `pathGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))`. -/
theorem isInducedSubgraphFree_pathGraph_four_sum_bot {V : Type*} (H : SimpleGraph V)
    (hconn : H.Connected) (hbip : H.IsBipartite)
    (h2K2 : H.IsInducedSubgraphFree twoK2Graph)
    (hR : H.IsInducedSubgraphFree graphR) :
    H.IsInducedSubgraphFree (pathGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))) := by
  rw [isInducedSubgraphFree_iff] at h2K2 hR ⊢
  refine ⟨fun emb ↦ ?_⟩
  let z₁ : V := emb (.inl 0)
  let z₂ : V := emb (.inl 1)
  let z₃ : V := emb (.inl 2)
  let z₄ : V := emb (.inl 3)
  let w : V := emb (.inr 0)
  have hz12 : H.Adj z₁ z₂ := emb.map_adj_iff.mpr (by simp [pathGraph_adj])
  have hz23 : H.Adj z₂ z₃ := emb.map_adj_iff.mpr (by simp [pathGraph_adj])
  have hz34 : H.Adj z₃ z₄ := emb.map_adj_iff.mpr (by simp [pathGraph_adj])
  have hn14 : ¬ H.Adj z₁ z₄ := mt emb.map_adj_iff.mp (by simp [pathGraph_adj])
  have hnw1 : ¬ H.Adj w z₁ := mt emb.map_adj_iff.mp (by simp)
  have hnw2 : ¬ H.Adj w z₂ := mt emb.map_adj_iff.mp (by simp)
  have hnw3 : ¬ H.Adj w z₃ := mt emb.map_adj_iff.mp (by simp)
  have hnw4 : ¬ H.Adj w z₄ := mt emb.map_adj_iff.mp (by simp)
  obtain ⟨t, hwt⟩ := exists_adj_of_connected_of_ne hconn (emb.injective.ne (by simp) : w ≠ z₁)
  have ht12 : H.Adj t z₁ ∨ H.Adj t z₂ := by
    by_contra! hn
    exact h2K2.false (twoK2Embedding hwt hz12 hnw1 hnw2 hn.1 hn.2)
  have ht34 : H.Adj t z₃ ∨ H.Adj t z₄ := by
    by_contra! hn
    exact h2K2.false (twoK2Embedding hwt hz34 hnw3 hnw4 hn.1 hn.2)
  obtain ⟨col⟩ := hbip
  have hc13 : col z₁ = col z₃ :=
    fin2_eq_of_ne_of_ne (col.valid hz12) (col.valid hz23).symm
  have hc24 : col z₂ = col z₄ :=
    fin2_eq_of_ne_of_ne (col.valid hz23) (col.valid hz34).symm
  rcases ht12 with ht1 | ht2
  · have hct : col t = col z₄ :=
      (fin2_eq_of_ne_of_ne (col.valid ht1) (col.valid hz12).symm).trans hc24
    have ht3 : H.Adj t z₃ := ht34.resolve_right fun ht4 ↦ col.valid ht4 hct
    exact hR.false (graphREmbeddingOfBipartite ⟨col⟩
      hz12.symm ht1.symm ht3 hz23.symm hz34 hwt.symm
      (fun h ↦ hnw2 h.symm) hn14 (fun h ↦ hnw4 h.symm))
  · have hct : col t = col z₃ :=
      (fin2_eq_of_ne_of_ne (col.valid ht2) (col.valid hz12)).trans hc13
    have ht4 : H.Adj t z₄ := ht34.resolve_left fun ht3 ↦ col.valid ht3 hct
    exact hR.false (graphREmbeddingOfBipartite ⟨col⟩
      hz34 ht4.symm ht2 hz23 hz12.symm hwt.symm
      (fun h ↦ hnw3 h.symm) (fun h ↦ hn14 h.symm) (fun h ↦ hnw1 h.symm))

end PathFourSumBotFree

/-! ### 4. Induced Embeddings into Double Nested Graphs -/

section DoubleNestedObstructions

/-- Explicit induced embedding `graphR ↪g doubleNestedGraph s t` whenever the height satisfies
`3 ≤ h` and all cells are nonempty (`s i ≥ 1`, `t j ≥ 1`), using left indices `1, 0, h - 1` and
right indices `h - 2, 0, h - 1`. -/
noncomputable def graphREmbeddingDoubleNestedGraphOfThreeLe {h : ℕ} {s t : Fin h → ℕ}
    (hh : 3 ≤ h) (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) :
    graphR ↪g doubleNestedGraph s t :=
  let a : DoubleNestedVert s t := .inl ⟨⟨1, by omega⟩, ⟨0, hs _⟩⟩
  let b : DoubleNestedVert s t := .inr ⟨⟨h - 2, by omega⟩, ⟨0, ht _⟩⟩
  let c : DoubleNestedVert s t := .inl ⟨⟨0, by omega⟩, ⟨0, hs _⟩⟩
  let d : DoubleNestedVert s t := .inr ⟨⟨0, by omega⟩, ⟨0, ht _⟩⟩
  let e : DoubleNestedVert s t := .inl ⟨⟨h - 1, by omega⟩, ⟨0, hs _⟩⟩
  let f : DoubleNestedVert s t := .inr ⟨⟨h - 1, by omega⟩, ⟨0, ht _⟩⟩
  graphREmbeddingOfBipartite (isBipartite_doubleNestedGraph s t)
    (a := a) (b := b) (c := c) (d := d) (e := e) (f := f)
    (by simp only [a, b, doubleNestedGraph_adj_inl_inr]; omega)
    (by simp only [b, c, doubleNestedGraph_adj_inr_inl]; omega)
    (by simp only [c, d, doubleNestedGraph_adj_inl_inr]; omega)
    (by simp only [d, a, doubleNestedGraph_adj_inr_inl]; omega)
    (by simp only [d, e, doubleNestedGraph_adj_inr_inl]; omega)
    (by simp only [c, f, doubleNestedGraph_adj_inl_inr]; omega)
    (by simp only [a, f, doubleNestedGraph_adj_inl_inr]; omega)
    (by simp only [b, e, doubleNestedGraph_adj_inr_inl]; omega)
    (by simp only [e, f, doubleNestedGraph_adj_inl_inr]; omega)

/-- No double nested graph `doubleNestedGraph s t` of height `3 ≤ h` with positive cell sizes is
induced-`graphR`-free. -/
theorem not_isInducedSubgraphFree_graphR_doubleNestedGraph_of_three_le {h : ℕ}
    {s t : Fin h → ℕ} (hh : 3 ≤ h) (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) :
    ¬ (doubleNestedGraph s t).IsInducedSubgraphFree graphR := by
  rw [isInducedSubgraphFree_iff, not_isEmpty_iff]
  exact ⟨graphREmbeddingDoubleNestedGraphOfThreeLe hh hs ht⟩

/-- Constructive induced embedding `doubleStar 2 2 ↪g doubleNestedGraph ![c, a] ![b, d]` when
`2 ≤ a`, `1 ≤ b`, `1 ≤ c`, and `2 ≤ d`. -/
def doubleStarTwoTwoEmbeddingDoubleNestedGraphTwo {a b c d : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 2 ≤ d) :
    doubleStar 2 2 ↪g doubleNestedGraph ![c, a] ![b, d] where
  toFun
    | .inl none => .inr ⟨0, ⟨0, hb⟩⟩
    | .inl (some i) => .inl ⟨1, ⟨i.val, i.isLt.trans_le ha⟩⟩
    | .inr none => .inl ⟨0, ⟨0, hc⟩⟩
    | .inr (some j) => .inr ⟨1, ⟨j.val, j.isLt.trans_le hd⟩⟩
  inj' := by
    rintro ((_ | i) | (_ | j)) ((_ | i') | (_ | j')) h <;>
      simp only [reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq,
        Fin.mk.injEq, Fin.one_eq_zero_iff, Fin.zero_eq_one_iff, Nat.succ_ne_self, Option.some.injEq,
        false_and, true_and] at h ⊢ <;>
      exact Fin.ext h
  map_rel_iff' {x y} := by
    rcases x with (_ | i) | (_ | j) <;> rcases y with (_ | i') | (_ | j') <;> simp

/-- No height-`2` double nested graph `doubleNestedGraph ![c, a] ![b, d]` with `2 ≤ a`, `1 ≤ b`,
`1 ≤ c`, and `2 ≤ d` is induced-free of `doubleStar 2 2`. -/
theorem not_isInducedSubgraphFree_doubleStar_two_two_doubleNestedGraph_two {a b c d : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 2 ≤ d) :
    ¬ (doubleNestedGraph ![c, a] ![b, d]).IsInducedSubgraphFree (doubleStar 2 2) := by
  rw [isInducedSubgraphFree_iff, not_isEmpty_iff]
  exact ⟨doubleStarTwoTwoEmbeddingDoubleNestedGraphTwo ha hb hc hd⟩

end DoubleNestedObstructions

end Papers.arxiv_2506_06934
