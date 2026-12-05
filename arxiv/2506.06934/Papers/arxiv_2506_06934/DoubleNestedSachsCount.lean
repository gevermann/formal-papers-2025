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

public import Papers.arxiv_2506_06934.BipartiteFourthCoeff
public import Papers.arxiv_2506_06934.DoubleStarStructure

/-!
# Induced-$P_4$ Neighborhood Partition and Combinatorial Sachs $2$-Matching Derivation

This module formalizes two direct combinatorial arguments in the characterization of graphs
cospectral to the double star $P_2(1, n)$ under standard Lean axioms:

1. **Induced-$P_4$ neighborhood partition on connected bipartite $\{2K_2, R\}$-free graphs**:
   transfer of `(P₄ + K₁)`-freeness to `G.induce G.support` for graphs cospectral to
   `doubleStar 1 n`, induced-$P_5$-freeness of $2K_2$-free graphs, definition of the four
   neighborhood cells `pathCellA`, `pathCellB`, `pathCellC`, `pathCellD` along an induced $P_4$,
   nonemptiness, pairwise disjointness, exhaustiveness over `Set.univ`, complete bipartite
   adjacency across $(A, B)$, $(B, C)$, and $(C, D)$ with no other edges, and the resulting
   isomorphism with a height-$2$ double nested graph.
2. **Combinatorial $2$-matching and Sachs derivation of the characteristic polynomial of $G'$**:
   exact edge count $ab + bc + cd$ of `doubleNestedGraph ![c, a] ![b, d]`, explicit bijection
   counting the $a b c d$ non-$C_4$-inducing $2$-matchings (and $2K_2$ subgraphs), evaluation of
   the first five Sachs coefficients via `SachsCoefficients` and `BipartiteFourthCoeff`, and
   derivation of the Diophantine parameter equations and characteristic polynomial over any
   commutative ring $R$ from cospectrality with $P_2(1, n)$.

## Main declarations

- **Induced-$P_4$ neighborhood partition**:
  `isInducedSubgraphFree_pathGraph_five_of_twoK2Graph`,
  `isInducedSubgraphFree_pathGraph_four_sum_bot_induce_support`,
  `pathCellA`, `pathCellB`, `pathCellC`, `pathCellD`,
  `apply_zero_mem_pathCellA`, `apply_one_mem_pathCellB`,
  `apply_two_mem_pathCellC`, `apply_three_mem_pathCellD`,
  `pathCell_union_eq_univ`, `adj_of_mem_pathCellA_of_mem_pathCellB`,
  `adj_of_mem_pathCellB_of_mem_pathCellC`, `adj_of_mem_pathCellC_of_mem_pathCellD`,
  `not_adj_of_mem_pathCellA_union_pathCellC`, `not_adj_of_mem_pathCellB_union_pathCellD`,
  `not_adj_of_mem_pathCellA_of_mem_pathCellD`, `pathFour_neighborhood_partition`,
  `isoDoubleNestedGraphOfPathFour`,
  `nonempty_pathFour_embedding_induce_support_of_areCospectral_doubleStar_one`.
- **Combinatorial $2$-matching count and Sachs characteristic polynomial**:
  `card_edgeFinset_doubleNestedGraph_two`,
  `card_nonC4TwoMatchings_doubleNestedGraph_two`,
  `card_nonC4TwoK2Subgraphs_doubleNestedGraph_two`,
  `coeff_charpoly_doubleNestedGraph_two_sub_four`,
  `coeff_relations_and_charpoly_via_sachs`.

## Source correspondence

Corresponds to `double_star_DS.tex` (`arXiv:2506.06934v1`,
Section 3):
- `\label{thm: structure}` & `\label{fig: structure}` (Theorem 3.6 and Figure 3.3, lines 380–476):
  `isInducedSubgraphFree_pathGraph_five_of_twoK2Graph`,
  `isInducedSubgraphFree_pathGraph_four_sum_bot_induce_support`,
  `pathCellA`, `pathCellB`, `pathCellC`, `pathCellD`, `pathCell_union_eq_univ`,
  `pathFour_neighborhood_partition`, `isoDoubleNestedGraphOfPathFour`,
  `nonempty_pathFour_embedding_induce_support_of_areCospectral_doubleStar_one`.
- `\label{lem: char poly complete minus edge}` (Lemma 3.8, lines 490–505, proved directly from
  Theorem 3.1 and Lemma 3.7): `card_edgeFinset_doubleNestedGraph_two`,
  `card_nonC4TwoMatchings_doubleNestedGraph_two`,
  `card_nonC4TwoK2Subgraphs_doubleNestedGraph_two`,
  `coeff_charpoly_doubleNestedGraph_two_sub_four`,
  `coeff_relations_and_charpoly_via_sachs`.

## Formalization Notes

None in the scope of this module.
-/

public section

namespace Papers.arxiv_2506_06934

open SimpleGraph
open scoped Matrix Polynomial Finset

/-! ### 1. Induced-$P_4$ Neighborhood Partition via `{2K₂, R}`-Freeness -/

section PathFourPartition

private lemma fin2_eq_of_ne_of_ne_local {x y z : Fin 2} (hxy : x ≠ y) (hzy : z ≠ y) : x = z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all

private def twoK2Embedding_local {W : Type*} {H : SimpleGraph W} {a b c d : W}
    (hab : H.Adj a b) (hcd : H.Adj c d)
    (hac : ¬ H.Adj a c) (had : ¬ H.Adj a d) (hbc : ¬ H.Adj b c) (hbd : ¬ H.Adj b d) :
    twoK2Graph ↪g H :=
  let fn : Fin 2 ⊕ Fin 2 → W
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
  have htwin : ∀ x y : Fin 2 ⊕ Fin 2,
      (∀ z : Fin 2 ⊕ Fin 2, twoK2Graph.Adj x z ↔ twoK2Graph.Adj y z) → x = y := by decide
  { toFun := fn
    inj' := fun x y hxy ↦ htwin x y fun z ↦ by rw [← hadj x z, ← hadj y z, hxy]
    map_rel_iff' := hadj _ _ }

private noncomputable def induceUnionIsoCompleteBipartite_local {W : Type*} (H : SimpleGraph W)
    {X Y : Set W} (hdisj : Disjoint X Y)
    (hXX : ∀ u ∈ X, ∀ v ∈ X, ¬ H.Adj u v) (hYY : ∀ u ∈ Y, ∀ v ∈ Y, ¬ H.Adj u v)
    (hXY : ∀ u ∈ X, ∀ v ∈ Y, H.Adj u v) :
    H.induce (X ∪ Y) ≃g completeBipartiteGraph X Y := by
  classical
  refine ({
    toEquiv :=
      { toFun := fun | .inl x => ⟨x.1, Or.inl x.2⟩ | .inr y => ⟨y.1, Or.inr y.2⟩
        invFun := fun v ↦ if hv : v.1 ∈ X then .inl ⟨v.1, hv⟩ else .inr ⟨v.1, v.2.resolve_left hv⟩
        left_inv := by
          rintro (⟨v, hv⟩ | ⟨v, hv⟩)
          · simp [hv]
          · simp [Set.disjoint_right.mp hdisj hv]
        right_inv := fun ⟨v, _⟩ ↦ by by_cases hvX : v ∈ X <;> simp [hvX] }
    map_rel_iff' := fun {x y} ↦ ?_ } : completeBipartiteGraph X Y ≃g H.induce (X ∪ Y)).symm
  rcases x with ⟨u, hu⟩ | ⟨u, hu⟩ <;> rcases y with ⟨v, hv⟩ | ⟨v, hv⟩
  · simpa [completeBipartiteGraph_adj] using hXX u hu v hv
  · simpa [completeBipartiteGraph_adj] using hXY u hu v hv
  · simpa [completeBipartiteGraph_adj] using (hXY v hv u hu).symm
  · simpa [completeBipartiteGraph_adj] using hYY u hu v hv

/-- Every $2K_2$-free simple graph is induced-free of $P_5$ (`pathGraph 5`). -/
theorem isInducedSubgraphFree_pathGraph_five_of_twoK2Graph {W : Type*} {H : SimpleGraph W}
    (h2K2 : H.IsInducedSubgraphFree twoK2Graph) : H.IsInducedSubgraphFree (pathGraph 5) := by
  rw [isInducedSubgraphFree_iff] at h2K2 ⊢
  exact ⟨fun p ↦ h2K2.false (twoK2Embedding_local (a := p 0) (b := p 1) (c := p 3) (d := p 4)
    (p.map_adj_iff.mpr (by simp [pathGraph_adj])) (p.map_adj_iff.mpr (by simp [pathGraph_adj]))
    (mt p.map_adj_iff.mp (by simp [pathGraph_adj])) (mt p.map_adj_iff.mp (by simp [pathGraph_adj]))
    (mt p.map_adj_iff.mp (by simp [pathGraph_adj]))
    (mt p.map_adj_iff.mp (by simp [pathGraph_adj])))⟩

/-- The nontrivial component `G.induce G.support` of any finite simple graph cospectral to
$P_2(1, n)$ is induced-free of $P_4 + K_1$ (`pathGraph 4 ⊕g ⊥`). -/
theorem isInducedSubgraphFree_pathGraph_four_sum_bot_induce_support
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (h : G.AreCospectral (doubleStar 1 n)) :
    (G.induce G.support).IsInducedSubgraphFree (pathGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))) := by
  have h2K2G := isInducedSubgraphFree_twoK2Graph_of_areCospectral_doubleStar_one h
  have hRG := isInducedSubgraphFree_graphR_of_areCospectral_doubleStar_one h
  refine isInducedSubgraphFree_pathGraph_four_sum_bot (G.induce G.support)
    (connected_induce_support_of_areCospectral_doubleStar_one h)
    ((isChainGraph_of_areCospectral_doubleStar_one h).induce G.support).isBipartite ?_ ?_
  · rw [isInducedSubgraphFree_iff] at h2K2G ⊢
    exact ⟨fun f ↦ h2K2G.false ((Embedding.induce G.support).comp f)⟩
  · rw [isInducedSubgraphFree_iff] at hRG ⊢
    exact ⟨fun f ↦ hRG.false ((Embedding.induce G.support).comp f)⟩

/-- First neighborhood cell along an induced $4$-vertex path `p : pathGraph 4 ↪g H`: vertices
whose unique neighbor among `{p 0, p 1, p 2, p 3}` is `p 1`. -/
def pathCellA {W : Type*} {H : SimpleGraph W} (p : pathGraph 4 ↪g H) : Set W :=
  {w | ¬ H.Adj w (p 0) ∧ H.Adj w (p 1) ∧ ¬ H.Adj w (p 2) ∧ ¬ H.Adj w (p 3)}

/-- Definitional expansion of `pathCellA`. -/
lemma pathCellA_def {W : Type*} {H : SimpleGraph W} (p : pathGraph 4 ↪g H) :
    pathCellA p =
      {w | ¬ H.Adj w (p 0) ∧ H.Adj w (p 1) ∧ ¬ H.Adj w (p 2) ∧ ¬ H.Adj w (p 3)} := by rfl

/-- Membership characterization for `pathCellA`. -/
@[simp, grind =]
theorem mem_pathCellA_iff {W : Type*} {H : SimpleGraph W} {p : pathGraph 4 ↪g H} {w : W} :
    w ∈ pathCellA p ↔
      ¬ H.Adj w (p 0) ∧ H.Adj w (p 1) ∧ ¬ H.Adj w (p 2) ∧ ¬ H.Adj w (p 3) := by
  rw [pathCellA_def]; rfl

/-- Second neighborhood cell along an induced $4$-vertex path `p : pathGraph 4 ↪g H`: vertices
whose neighbors among `{p 0, p 1, p 2, p 3}` are `p 0` and `p 2`. -/
def pathCellB {W : Type*} {H : SimpleGraph W} (p : pathGraph 4 ↪g H) : Set W :=
  {w | H.Adj w (p 0) ∧ ¬ H.Adj w (p 1) ∧ H.Adj w (p 2) ∧ ¬ H.Adj w (p 3)}

/-- Definitional expansion of `pathCellB`. -/
lemma pathCellB_def {W : Type*} {H : SimpleGraph W} (p : pathGraph 4 ↪g H) :
    pathCellB p =
      {w | H.Adj w (p 0) ∧ ¬ H.Adj w (p 1) ∧ H.Adj w (p 2) ∧ ¬ H.Adj w (p 3)} := by rfl

/-- Membership characterization for `pathCellB`. -/
@[simp, grind =]
theorem mem_pathCellB_iff {W : Type*} {H : SimpleGraph W} {p : pathGraph 4 ↪g H} {w : W} :
    w ∈ pathCellB p ↔
      H.Adj w (p 0) ∧ ¬ H.Adj w (p 1) ∧ H.Adj w (p 2) ∧ ¬ H.Adj w (p 3) := by
  rw [pathCellB_def]; rfl

/-- Third neighborhood cell along an induced $4$-vertex path `p : pathGraph 4 ↪g H`: vertices
whose neighbors among `{p 0, p 1, p 2, p 3}` are `p 1` and `p 3`. -/
def pathCellC {W : Type*} {H : SimpleGraph W} (p : pathGraph 4 ↪g H) : Set W :=
  {w | ¬ H.Adj w (p 0) ∧ H.Adj w (p 1) ∧ ¬ H.Adj w (p 2) ∧ H.Adj w (p 3)}

/-- Definitional expansion of `pathCellC`. -/
lemma pathCellC_def {W : Type*} {H : SimpleGraph W} (p : pathGraph 4 ↪g H) :
    pathCellC p =
      {w | ¬ H.Adj w (p 0) ∧ H.Adj w (p 1) ∧ ¬ H.Adj w (p 2) ∧ H.Adj w (p 3)} := by rfl

/-- Membership characterization for `pathCellC`. -/
@[simp, grind =]
theorem mem_pathCellC_iff {W : Type*} {H : SimpleGraph W} {p : pathGraph 4 ↪g H} {w : W} :
    w ∈ pathCellC p ↔
      ¬ H.Adj w (p 0) ∧ H.Adj w (p 1) ∧ ¬ H.Adj w (p 2) ∧ H.Adj w (p 3) := by
  rw [pathCellC_def]; rfl

/-- Fourth neighborhood cell along an induced $4$-vertex path `p : pathGraph 4 ↪g H`: vertices
whose unique neighbor among `{p 0, p 1, p 2, p 3}` is `p 2`. -/
def pathCellD {W : Type*} {H : SimpleGraph W} (p : pathGraph 4 ↪g H) : Set W :=
  {w | ¬ H.Adj w (p 0) ∧ ¬ H.Adj w (p 1) ∧ H.Adj w (p 2) ∧ ¬ H.Adj w (p 3)}

/-- Definitional expansion of `pathCellD`. -/
lemma pathCellD_def {W : Type*} {H : SimpleGraph W} (p : pathGraph 4 ↪g H) :
    pathCellD p =
      {w | ¬ H.Adj w (p 0) ∧ ¬ H.Adj w (p 1) ∧ H.Adj w (p 2) ∧ ¬ H.Adj w (p 3)} := by rfl

/-- Membership characterization for `pathCellD`. -/
@[simp, grind =]
theorem mem_pathCellD_iff {W : Type*} {H : SimpleGraph W} {p : pathGraph 4 ↪g H} {w : W} :
    w ∈ pathCellD p ↔
      ¬ H.Adj w (p 0) ∧ ¬ H.Adj w (p 1) ∧ H.Adj w (p 2) ∧ ¬ H.Adj w (p 3) := by
  rw [pathCellD_def]; rfl

/-- The initial endpoint `p 0` belongs to `pathCellA p`. -/
theorem apply_zero_mem_pathCellA {W : Type*} {H : SimpleGraph W} (p : pathGraph 4 ↪g H) :
    p 0 ∈ pathCellA p :=
  mem_pathCellA_iff.mpr ⟨H.loopless.irrefl _, p.map_adj_iff.mpr (by simp [pathGraph_adj]),
    mt p.map_adj_iff.mp (by simp [pathGraph_adj]), mt p.map_adj_iff.mp (by simp [pathGraph_adj])⟩

/-- The second path vertex `p 1` belongs to `pathCellB p`. -/
theorem apply_one_mem_pathCellB {W : Type*} {H : SimpleGraph W} (p : pathGraph 4 ↪g H) :
    p 1 ∈ pathCellB p :=
  mem_pathCellB_iff.mpr ⟨p.map_adj_iff.mpr (by simp [pathGraph_adj]), H.loopless.irrefl _,
    p.map_adj_iff.mpr (by simp [pathGraph_adj]), mt p.map_adj_iff.mp (by simp [pathGraph_adj])⟩

/-- The third path vertex `p 2` belongs to `pathCellC p`. -/
theorem apply_two_mem_pathCellC {W : Type*} {H : SimpleGraph W} (p : pathGraph 4 ↪g H) :
    p 2 ∈ pathCellC p :=
  mem_pathCellC_iff.mpr ⟨mt p.map_adj_iff.mp (by simp [pathGraph_adj]),
    p.map_adj_iff.mpr (by simp [pathGraph_adj]), H.loopless.irrefl _,
    p.map_adj_iff.mpr (by simp [pathGraph_adj])⟩

/-- The terminal endpoint `p 3` belongs to `pathCellD p`. -/
theorem apply_three_mem_pathCellD {W : Type*} {H : SimpleGraph W} (p : pathGraph 4 ↪g H) :
    p 3 ∈ pathCellD p :=
  mem_pathCellD_iff.mpr ⟨mt p.map_adj_iff.mp (by simp [pathGraph_adj]),
    mt p.map_adj_iff.mp (by simp [pathGraph_adj]),
    p.map_adj_iff.mpr (by simp [pathGraph_adj]), H.loopless.irrefl _⟩

/-- Every `pathCellA p` is nonempty (`p 0 ∈ pathCellA p`). -/
theorem pathCellA_nonempty {W : Type*} {H : SimpleGraph W} (p : pathGraph 4 ↪g H) :
    (pathCellA p).Nonempty := ⟨p 0, apply_zero_mem_pathCellA p⟩

/-- Every `pathCellB p` is nonempty (`p 1 ∈ pathCellB p`). -/
theorem pathCellB_nonempty {W : Type*} {H : SimpleGraph W} (p : pathGraph 4 ↪g H) :
    (pathCellB p).Nonempty := ⟨p 1, apply_one_mem_pathCellB p⟩

/-- Every `pathCellC p` is nonempty (`p 2 ∈ pathCellC p`). -/
theorem pathCellC_nonempty {W : Type*} {H : SimpleGraph W} (p : pathGraph 4 ↪g H) :
    (pathCellC p).Nonempty := ⟨p 2, apply_two_mem_pathCellC p⟩

/-- Every `pathCellD p` is nonempty (`p 3 ∈ pathCellD p`). -/
theorem pathCellD_nonempty {W : Type*} {H : SimpleGraph W} (p : pathGraph 4 ↪g H) :
    (pathCellD p).Nonempty := ⟨p 3, apply_three_mem_pathCellD p⟩

/-- `pathCellA p` and `pathCellB p` are disjoint. -/
theorem disjoint_pathCellA_pathCellB {W : Type*} {H : SimpleGraph W} (p : pathGraph 4 ↪g H) :
    Disjoint (pathCellA p) (pathCellB p) :=
  Set.disjoint_left.mpr fun _ ha hb ↦ (mem_pathCellA_iff.mp ha).1 (mem_pathCellB_iff.mp hb).1

/-- `pathCellA p` and `pathCellC p` are disjoint. -/
theorem disjoint_pathCellA_pathCellC {W : Type*} {H : SimpleGraph W} (p : pathGraph 4 ↪g H) :
    Disjoint (pathCellA p) (pathCellC p) :=
  Set.disjoint_left.mpr fun _ ha hc ↦
    (mem_pathCellA_iff.mp ha).2.2.2 (mem_pathCellC_iff.mp hc).2.2.2

/-- `pathCellA p` and `pathCellD p` are disjoint. -/
theorem disjoint_pathCellA_pathCellD {W : Type*} {H : SimpleGraph W} (p : pathGraph 4 ↪g H) :
    Disjoint (pathCellA p) (pathCellD p) :=
  Set.disjoint_left.mpr fun _ ha hd ↦ (mem_pathCellD_iff.mp hd).2.1 (mem_pathCellA_iff.mp ha).2.1

/-- `pathCellB p` and `pathCellC p` are disjoint. -/
theorem disjoint_pathCellB_pathCellC {W : Type*} {H : SimpleGraph W} (p : pathGraph 4 ↪g H) :
    Disjoint (pathCellB p) (pathCellC p) :=
  Set.disjoint_left.mpr fun _ hb hc ↦ (mem_pathCellB_iff.mp hb).2.1 (mem_pathCellC_iff.mp hc).2.1

/-- `pathCellB p` and `pathCellD p` are disjoint. -/
theorem disjoint_pathCellB_pathCellD {W : Type*} {H : SimpleGraph W} (p : pathGraph 4 ↪g H) :
    Disjoint (pathCellB p) (pathCellD p) :=
  Set.disjoint_left.mpr fun _ hb hd ↦ (mem_pathCellD_iff.mp hd).1 (mem_pathCellB_iff.mp hb).1

/-- `pathCellC p` and `pathCellD p` are disjoint. -/
theorem disjoint_pathCellC_pathCellD {W : Type*} {H : SimpleGraph W} (p : pathGraph 4 ↪g H) :
    Disjoint (pathCellC p) (pathCellD p) :=
  Set.disjoint_left.mpr fun _ hc hd ↦ (mem_pathCellD_iff.mp hd).2.1 (mem_pathCellC_iff.mp hc).2.1

/-- In any connected bipartite graph `H` that is induced-free of `twoK2Graph` and `graphR`, the
four neighborhood cells along any induced $P_4$ exhaust the entire vertex set. -/
theorem pathCell_union_eq_univ {W : Type*} {H : SimpleGraph W}
    (hconn : H.Connected) (hbip : H.IsBipartite)
    (h2K2 : H.IsInducedSubgraphFree twoK2Graph) (hR : H.IsInducedSubgraphFree graphR)
    (p : pathGraph 4 ↪g H) :
    pathCellA p ∪ pathCellB p ∪ pathCellC p ∪ pathCellD p = Set.univ := by
  have hP4K1 := isInducedSubgraphFree_pathGraph_four_sum_bot H hconn hbip h2K2 hR
  rw [isInducedSubgraphFree_iff] at h2K2 hP4K1
  obtain ⟨col⟩ := hbip
  have h01 : H.Adj (p 0) (p 1) := p.map_adj_iff.mpr (by simp [pathGraph_adj])
  have h12 : H.Adj (p 1) (p 2) := p.map_adj_iff.mpr (by simp [pathGraph_adj])
  have h23 : H.Adj (p 2) (p 3) := p.map_adj_iff.mpr (by simp [pathGraph_adj])
  have hn02 : ¬ H.Adj (p 0) (p 2) := mt p.map_adj_iff.mp (by simp [pathGraph_adj])
  have hn03 : ¬ H.Adj (p 0) (p 3) := mt p.map_adj_iff.mp (by simp [pathGraph_adj])
  have hn13 : ¬ H.Adj (p 1) (p 3) := mt p.map_adj_iff.mp (by simp [pathGraph_adj])
  have hc02 : col (p 0) = col (p 2) :=
    fin2_eq_of_ne_of_ne_local (col.valid h01) (col.valid h12).symm
  have hc13 : col (p 1) = col (p 3) :=
    fin2_eq_of_ne_of_ne_local (col.valid h12) (col.valid h23).symm
  ext w; simp only [Set.mem_univ, iff_true]
  have hsome : H.Adj w (p 0) ∨ H.Adj w (p 1) ∨ H.Adj w (p 2) ∨ H.Adj w (p 3) := by
    by_contra! hnone
    rcases hnone with ⟨hnw0, hnw1, hnw2, hnw3⟩
    have hw_ne : ∀ i : Fin 4, p i ≠ w := fun i hpi ↦ by
      fin_cases i
      · exact hnw1 (hpi ▸ h01)
      · exact hnw0 (hpi ▸ h01.symm)
      · exact hnw3 (hpi ▸ h23)
      · exact hnw2 (hpi ▸ h23.symm)
    let fn : Fin 4 ⊕ Fin 1 → W | .inl i => p i | .inr _ => w
    refine hP4K1.false
      { toFun := fn
        inj' := by
          rintro (i | i) (j | j) h
          · exact congrArg Sum.inl (p.injective h)
          · exact (hw_ne i h).elim
          · exact (hw_ne j h.symm).elim
          · exact congrArg Sum.inr (Subsingleton.elim i j)
        map_rel_iff' := fun {a b} ↦ ?_ }
    change H.Adj (fn a) (fn b) ↔ (pathGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))).Adj a b
    rcases a with i | _ <;> rcases b with j | _
    · exact p.map_adj_iff
    · refine iff_of_false (fun hadj ↦ ?_) (by simp)
      fin_cases i <;> [exact hnw0 hadj.symm; exact hnw1 hadj.symm;
        exact hnw2 hadj.symm; exact hnw3 hadj.symm]
    · refine iff_of_false (fun hadj ↦ ?_) (by simp)
      fin_cases j <;> [exact hnw0 hadj; exact hnw1 hadj; exact hnw2 hadj; exact hnw3 hadj]
    · exact iff_of_false (H.loopless.irrefl w) (by simp)
  by_cases hcw : col w = col (p 0)
  · have hnw0 : ¬ H.Adj w (p 0) := fun h ↦ col.valid h hcw
    have hnw2 : ¬ H.Adj w (p 2) := fun h ↦ col.valid h (hcw.trans hc02)
    have hw1 : H.Adj w (p 1) := by
      by_contra hnw1
      have hw3 : H.Adj w (p 3) := by tauto
      exact h2K2.false (twoK2Embedding_local h01 hw3.symm
        hn03 (fun h ↦ hnw0 h.symm) hn13 (fun h ↦ hnw1 h.symm))
    by_cases hw3 : H.Adj w (p 3)
    · exact .inl (.inr (mem_pathCellC_iff.mpr ⟨hnw0, hw1, hnw2, hw3⟩))
    · exact .inl (.inl (.inl (mem_pathCellA_iff.mpr ⟨hnw0, hw1, hnw2, hw3⟩)))
  · have hcw1 : col w = col (p 1) := fin2_eq_of_ne_of_ne_local hcw (col.valid h01).symm
    have hnw1 : ¬ H.Adj w (p 1) := fun h ↦ col.valid h hcw1
    have hnw3 : ¬ H.Adj w (p 3) := fun h ↦ col.valid h (hcw1.trans hc13)
    have hw2 : H.Adj w (p 2) := by
      by_contra hnw2
      have hw0 : H.Adj w (p 0) := by tauto
      exact h2K2.false (twoK2Embedding_local hw0 h23 hnw2 hnw3 hn02 hn03)
    by_cases hw0 : H.Adj w (p 0)
    · exact .inl (.inl (.inr (mem_pathCellB_iff.mpr ⟨hw0, hnw1, hw2, hnw3⟩)))
    · exact .inr (mem_pathCellD_iff.mpr ⟨hw0, hnw1, hw2, hnw3⟩)

/-- In a bipartite graph `H`, `pathCellA p ∪ pathCellC p` is an independent set. -/
theorem not_adj_of_mem_pathCellA_union_pathCellC {W : Type*} {H : SimpleGraph W}
    (hbip : H.IsBipartite) {p : pathGraph 4 ↪g H}
    {u v : W} (hu : u ∈ pathCellA p ∪ pathCellC p) (hv : v ∈ pathCellA p ∪ pathCellC p) :
    ¬ H.Adj u v := by
  obtain ⟨col⟩ := hbip
  have hu1 : H.Adj u (p 1) :=
    hu.elim (fun h ↦ (mem_pathCellA_iff.mp h).2.1) (fun h ↦ (mem_pathCellC_iff.mp h).2.1)
  have hv1 : H.Adj v (p 1) :=
    hv.elim (fun h ↦ (mem_pathCellA_iff.mp h).2.1) (fun h ↦ (mem_pathCellC_iff.mp h).2.1)
  exact fun huv ↦ col.valid huv (fin2_eq_of_ne_of_ne_local (col.valid hu1) (col.valid hv1))

/-- In a bipartite graph `H`, `pathCellB p ∪ pathCellD p` is an independent set. -/
theorem not_adj_of_mem_pathCellB_union_pathCellD {W : Type*} {H : SimpleGraph W}
    (hbip : H.IsBipartite) {p : pathGraph 4 ↪g H}
    {u v : W} (hu : u ∈ pathCellB p ∪ pathCellD p) (hv : v ∈ pathCellB p ∪ pathCellD p) :
    ¬ H.Adj u v := by
  obtain ⟨col⟩ := hbip
  have hu2 : H.Adj u (p 2) :=
    hu.elim (fun h ↦ (mem_pathCellB_iff.mp h).2.2.1) (fun h ↦ (mem_pathCellD_iff.mp h).2.2.1)
  have hv2 : H.Adj v (p 2) :=
    hv.elim (fun h ↦ (mem_pathCellB_iff.mp h).2.2.1) (fun h ↦ (mem_pathCellD_iff.mp h).2.2.1)
  exact fun huv ↦ col.valid huv (fin2_eq_of_ne_of_ne_local (col.valid hu2) (col.valid hv2))

/-- In any $2K_2$-free graph `H`, every vertex in `pathCellB p` is adjacent to every vertex in
`pathCellC p`. -/
theorem adj_of_mem_pathCellB_of_mem_pathCellC {W : Type*} {H : SimpleGraph W}
    (h2K2 : H.IsInducedSubgraphFree twoK2Graph) {p : pathGraph 4 ↪g H}
    {b₀ c₀ : W} (hb₀ : b₀ ∈ pathCellB p) (hc₀ : c₀ ∈ pathCellC p) : H.Adj b₀ c₀ := by
  rw [isInducedSubgraphFree_iff] at h2K2
  rw [mem_pathCellB_iff] at hb₀; rw [mem_pathCellC_iff] at hc₀
  by_contra hnbc
  exact h2K2.false (twoK2Embedding_local hb₀.1.symm hc₀.2.2.2 (fun h ↦ hc₀.1 h.symm)
    (mt p.map_adj_iff.mp (by simp [pathGraph_adj])) hnbc hb₀.2.2.2)

/-- In any bipartite `graphR`-free graph `H`, no edge joins `pathCellA p` to `pathCellD p`. -/
theorem not_adj_of_mem_pathCellA_of_mem_pathCellD {W : Type*} {H : SimpleGraph W}
    (hbip : H.IsBipartite) (hR : H.IsInducedSubgraphFree graphR) {p : pathGraph 4 ↪g H}
    {a₀ d₀ : W} (ha₀ : a₀ ∈ pathCellA p) (hd₀ : d₀ ∈ pathCellD p) : ¬ H.Adj a₀ d₀ := by
  rw [isInducedSubgraphFree_iff] at hR
  rw [mem_pathCellA_iff] at ha₀; rw [mem_pathCellD_iff] at hd₀
  exact fun had ↦ hR.false (graphREmbeddingOfBipartite hbip had hd₀.2.2.1
    (p.map_adj_iff.mpr (by simp [pathGraph_adj])) ha₀.2.1.symm
    (p.map_adj_iff.mpr (by simp [pathGraph_adj])) (p.map_adj_iff.mpr (by simp [pathGraph_adj]))
    ha₀.2.2.2 hd₀.1 (mt p.map_adj_iff.mp (by simp [pathGraph_adj])))

/-- In any bipartite `graphR`-free graph `H`, every vertex in `pathCellA p` is adjacent to every
vertex in `pathCellB p`. -/
theorem adj_of_mem_pathCellA_of_mem_pathCellB {W : Type*} {H : SimpleGraph W}
    (hbip : H.IsBipartite) (hR : H.IsInducedSubgraphFree graphR) {p : pathGraph 4 ↪g H}
    {a₀ b₀ : W} (ha₀ : a₀ ∈ pathCellA p) (hb₀ : b₀ ∈ pathCellB p) : H.Adj a₀ b₀ := by
  rw [isInducedSubgraphFree_iff] at hR
  rw [mem_pathCellA_iff] at ha₀; rw [mem_pathCellB_iff] at hb₀
  by_contra hnab
  exact hR.false (graphREmbeddingOfBipartite hbip hb₀.1.symm hb₀.2.2.1
    (p.map_adj_iff.mpr (by simp [pathGraph_adj])) (p.map_adj_iff.mpr (by simp [pathGraph_adj]))
    ha₀.2.1.symm (p.map_adj_iff.mpr (by simp [pathGraph_adj]))
    (mt p.map_adj_iff.mp (by simp [pathGraph_adj])) (fun h ↦ hnab h.symm) ha₀.2.2.2)

/-- In any bipartite `graphR`-free graph `H`, every vertex in `pathCellC p` is adjacent to every
vertex in `pathCellD p`. -/
theorem adj_of_mem_pathCellC_of_mem_pathCellD {W : Type*} {H : SimpleGraph W}
    (hbip : H.IsBipartite) (hR : H.IsInducedSubgraphFree graphR) {p : pathGraph 4 ↪g H}
    {c₀ d₀ : W} (hc₀ : c₀ ∈ pathCellC p) (hd₀ : d₀ ∈ pathCellD p) : H.Adj c₀ d₀ := by
  rw [isInducedSubgraphFree_iff] at hR
  rw [mem_pathCellC_iff] at hc₀; rw [mem_pathCellD_iff] at hd₀
  by_contra hncd
  exact hR.false (graphREmbeddingOfBipartite hbip hc₀.2.2.2.symm hc₀.2.1
    (p.map_adj_iff.mpr (by simp [pathGraph_adj])) (p.map_adj_iff.mpr (by simp [pathGraph_adj]))
    hd₀.2.2.1.symm (p.map_adj_iff.mpr (by simp [pathGraph_adj]))
    (mt p.map_adj_iff.mp (by simp [pathGraph_adj])) hncd hd₀.1)

/-- Complete induced-$P_4$ neighborhood partition theorem on connected bipartite `{2K₂, R}`-free
graphs: `pathCellA p`, `pathCellB p`, `pathCellC p`, and `pathCellD p` are nonempty, pairwise
disjoint, cover `Set.univ`, induce complete bipartite subgraphs on `A ∪ B`, `B ∪ C`, and `C ∪ D`,
and span no edges inside `A ∪ C`, inside `B ∪ D`, or between `A` and `D`. -/
theorem pathFour_neighborhood_partition {W : Type*} {H : SimpleGraph W}
    (hconn : H.Connected) (hbip : H.IsBipartite)
    (h2K2 : H.IsInducedSubgraphFree twoK2Graph) (hR : H.IsInducedSubgraphFree graphR)
    (p : pathGraph 4 ↪g H) :
    (pathCellA p).Nonempty ∧ (pathCellB p).Nonempty ∧
    (pathCellC p).Nonempty ∧ (pathCellD p).Nonempty ∧
    Disjoint (pathCellA p) (pathCellB p) ∧ Disjoint (pathCellA p) (pathCellC p) ∧
    Disjoint (pathCellA p) (pathCellD p) ∧ Disjoint (pathCellB p) (pathCellC p) ∧
    Disjoint (pathCellB p) (pathCellD p) ∧ Disjoint (pathCellC p) (pathCellD p) ∧
    pathCellA p ∪ pathCellB p ∪ pathCellC p ∪ pathCellD p = Set.univ ∧
    (∀ u ∈ pathCellA p, ∀ v ∈ pathCellB p, H.Adj u v) ∧
    (∀ u ∈ pathCellB p, ∀ v ∈ pathCellC p, H.Adj u v) ∧
    (∀ u ∈ pathCellC p, ∀ v ∈ pathCellD p, H.Adj u v) ∧
    (∀ u ∈ pathCellA p ∪ pathCellC p, ∀ v ∈ pathCellA p ∪ pathCellC p, ¬ H.Adj u v) ∧
    (∀ u ∈ pathCellB p ∪ pathCellD p, ∀ v ∈ pathCellB p ∪ pathCellD p, ¬ H.Adj u v) ∧
    (∀ u ∈ pathCellA p, ∀ v ∈ pathCellD p, ¬ H.Adj u v) ∧
    Nonempty (H.induce (pathCellA p ∪ pathCellB p) ≃g
      completeBipartiteGraph (pathCellA p) (pathCellB p)) ∧
    Nonempty (H.induce (pathCellB p ∪ pathCellC p) ≃g
      completeBipartiteGraph (pathCellB p) (pathCellC p)) ∧
    Nonempty (H.induce (pathCellC p ∪ pathCellD p) ≃g
      completeBipartiteGraph (pathCellC p) (pathCellD p)) :=
  ⟨pathCellA_nonempty p, pathCellB_nonempty p, pathCellC_nonempty p, pathCellD_nonempty p,
    disjoint_pathCellA_pathCellB p, disjoint_pathCellA_pathCellC p,
    disjoint_pathCellA_pathCellD p, disjoint_pathCellB_pathCellC p,
    disjoint_pathCellB_pathCellD p, disjoint_pathCellC_pathCellD p,
    pathCell_union_eq_univ hconn hbip h2K2 hR p,
    fun _ hu _ hv ↦ adj_of_mem_pathCellA_of_mem_pathCellB hbip hR hu hv,
    fun _ hu _ hv ↦ adj_of_mem_pathCellB_of_mem_pathCellC h2K2 hu hv,
    fun _ hu _ hv ↦ adj_of_mem_pathCellC_of_mem_pathCellD hbip hR hu hv,
    fun _ hu _ hv ↦ not_adj_of_mem_pathCellA_union_pathCellC hbip hu hv,
    fun _ hu _ hv ↦ not_adj_of_mem_pathCellB_union_pathCellD hbip hu hv,
    fun _ hu _ hv ↦ not_adj_of_mem_pathCellA_of_mem_pathCellD hbip hR hu hv,
    ⟨induceUnionIsoCompleteBipartite_local H (disjoint_pathCellA_pathCellB p)
      (fun _ hu _ hv ↦ not_adj_of_mem_pathCellA_union_pathCellC hbip (.inl hu) (.inl hv))
      (fun _ hu _ hv ↦ not_adj_of_mem_pathCellB_union_pathCellD hbip (.inl hu) (.inl hv))
      (fun _ hu _ hv ↦ adj_of_mem_pathCellA_of_mem_pathCellB hbip hR hu hv)⟩,
    ⟨induceUnionIsoCompleteBipartite_local H (disjoint_pathCellB_pathCellC p)
      (fun _ hu _ hv ↦ not_adj_of_mem_pathCellB_union_pathCellD hbip (.inl hu) (.inl hv))
      (fun _ hu _ hv ↦ not_adj_of_mem_pathCellA_union_pathCellC hbip (.inr hu) (.inr hv))
      (fun _ hu _ hv ↦ adj_of_mem_pathCellB_of_mem_pathCellC h2K2 hu hv)⟩,
    ⟨induceUnionIsoCompleteBipartite_local H (disjoint_pathCellC_pathCellD p)
      (fun _ hu _ hv ↦ not_adj_of_mem_pathCellA_union_pathCellC hbip (.inr hu) (.inr hv))
      (fun _ hu _ hv ↦ not_adj_of_mem_pathCellB_union_pathCellD hbip (.inr hu) (.inr hv))
      (fun _ hu _ hv ↦ adj_of_mem_pathCellC_of_mem_pathCellD hbip hR hu hv)⟩⟩

/-- Every finite connected bipartite `{2K₂, R}`-free graph `H` containing an induced $4$-vertex
path `p : pathGraph 4 ↪g H` is isomorphic to the height-`2` double nested graph with cell sizes
`ncard (pathCellC p)`, `ncard (pathCellA p)`, `ncard (pathCellB p)`, and `ncard (pathCellD p)`. -/
noncomputable def isoDoubleNestedGraphOfPathFour {W : Type*} [Finite W] {H : SimpleGraph W}
    (hconn : H.Connected) (hbip : H.IsBipartite)
    (h2K2 : H.IsInducedSubgraphFree twoK2Graph) (hR : H.IsInducedSubgraphFree graphR)
    (p : pathGraph 4 ↪g H) :
    H ≃g doubleNestedGraph ![(pathCellC p).ncard, (pathCellA p).ncard]
      ![(pathCellB p).ncard, (pathCellD p).ncard] := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  have eqFin : ∀ S : Set W, S ≃ Fin S.ncard := fun S ↦
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; exact Nat.card_coe_set_eq S)
  let eA := eqFin (pathCellA p); let eB := eqFin (pathCellB p)
  let eC := eqFin (pathCellC p); let eD := eqFin (pathCellD p)
  have huniv := pathCell_union_eq_univ hconn hbip h2K2 hR p
  have hmem : ∀ w : W, w ∈ pathCellA p ∨ w ∈ pathCellB p ∨ w ∈ pathCellC p ∨ w ∈ pathCellD p := by
    intro w
    rcases (huniv ▸ Set.mem_univ w : w ∈ pathCellA p ∪ pathCellB p ∪ pathCellC p ∪ pathCellD p)
      with ((hA | hB) | hC) | hD
    · exact .inl hA
    · exact .inr (.inl hB)
    · exact .inr (.inr (.inl hC))
    · exact .inr (.inr (.inr hD))
  let fwd : DoubleNestedVert ![(pathCellC p).ncard, (pathCellA p).ncard]
      ![(pathCellB p).ncard, (pathCellD p).ncard] → W
    | .inl ⟨0, i⟩ => (eC.symm i).1 | .inl ⟨1, i⟩ => (eA.symm i).1
    | .inr ⟨0, j⟩ => (eB.symm j).1 | .inr ⟨1, j⟩ => (eD.symm j).1
  let bwd : W → DoubleNestedVert ![(pathCellC p).ncard, (pathCellA p).ncard]
      ![(pathCellB p).ncard, (pathCellD p).ncard] := fun w ↦
    if hA : w ∈ pathCellA p then .inl ⟨1, eA ⟨w, hA⟩⟩
    else if hB : w ∈ pathCellB p then .inr ⟨0, eB ⟨w, hB⟩⟩
    else if hC : w ∈ pathCellC p then .inl ⟨0, eC ⟨w, hC⟩⟩
    else .inr ⟨1, eD ⟨w, (hmem w).resolve_left hA |>.resolve_left hB |>.resolve_left hC⟩⟩
  refine ({
    toEquiv :=
      { toFun := fwd
        invFun := bwd
        left_inv := fun
          | .inl ⟨0, idx⟩ => by
            have hw : (eC.symm idx).1 ∈ pathCellC p := (eC.symm idx).2
            have hnA := Set.disjoint_right.mp (disjoint_pathCellA_pathCellC p) hw
            have hnB := Set.disjoint_right.mp (disjoint_pathCellB_pathCellC p) hw
            simp only [fwd, bwd, hnA, hnB, hw, ↓reduceDIte, Subtype.coe_eta]
            rw [eC.apply_symm_apply idx]
          | .inl ⟨1, idx⟩ => by
            have hw : (eA.symm idx).1 ∈ pathCellA p := (eA.symm idx).2
            simp only [fwd, bwd, hw, ↓reduceDIte, Subtype.coe_eta]
            rw [eA.apply_symm_apply idx]
          | .inr ⟨0, idx⟩ => by
            have hw : (eB.symm idx).1 ∈ pathCellB p := (eB.symm idx).2
            have hnA := Set.disjoint_right.mp (disjoint_pathCellA_pathCellB p) hw
            simp only [fwd, bwd, hnA, hw, ↓reduceDIte, Subtype.coe_eta]
            rw [eB.apply_symm_apply idx]
          | .inr ⟨1, idx⟩ => by
            have hw : (eD.symm idx).1 ∈ pathCellD p := (eD.symm idx).2
            have hnA := Set.disjoint_right.mp (disjoint_pathCellA_pathCellD p) hw
            have hnB := Set.disjoint_right.mp (disjoint_pathCellB_pathCellD p) hw
            have hnC := Set.disjoint_right.mp (disjoint_pathCellC_pathCellD p) hw
            simp only [fwd, bwd, hnA, hnB, hnC, ↓reduceDIte, Subtype.coe_eta]
            rw [eD.apply_symm_apply idx]
        right_inv := fun w ↦ by dsimp only [bwd]; split_ifs <;> simp [fwd] }
    map_rel_iff' := fun {x y} ↦ ?_ } :
      doubleNestedGraph ![(pathCellC p).ncard, (pathCellA p).ncard]
        ![(pathCellB p).ncard, (pathCellD p).ncard] ≃g H).symm
  have hAC : ∀ u : Σ i : Fin 2, Fin (![(pathCellC p).ncard, (pathCellA p).ncard] i),
      fwd (.inl u) ∈ pathCellA p ∪ pathCellC p
    | ⟨0, idx⟩ => .inr (eC.symm idx).2
    | ⟨1, idx⟩ => .inl (eA.symm idx).2
  have hBD : ∀ v : Σ j : Fin 2, Fin (![(pathCellB p).ncard, (pathCellD p).ncard] j),
      fwd (.inr v) ∈ pathCellB p ∪ pathCellD p
    | ⟨0, idx⟩ => .inl (eB.symm idx).2
    | ⟨1, idx⟩ => .inr (eD.symm idx).2
  change H.Adj (fwd x) (fwd y) ↔ _
  rcases x with u | v <;> rcases y with u' | v'
  · exact iff_of_false (not_adj_of_mem_pathCellA_union_pathCellC hbip (hAC u) (hAC u'))
      (not_doubleNestedGraph_adj_inl_inl _ _)
  · exact match u, v' with
    | ⟨0, idx⟩, ⟨0, idx'⟩ => iff_of_true (adj_of_mem_pathCellB_of_mem_pathCellC h2K2
        (eB.symm idx').2 (eC.symm idx).2).symm (by simp)
    | ⟨0, idx⟩, ⟨1, idx'⟩ => iff_of_true (adj_of_mem_pathCellC_of_mem_pathCellD hbip hR
        (eC.symm idx).2 (eD.symm idx').2) (by simp)
    | ⟨1, idx⟩, ⟨0, idx'⟩ => iff_of_true (adj_of_mem_pathCellA_of_mem_pathCellB hbip hR
        (eA.symm idx).2 (eB.symm idx').2) (by simp)
    | ⟨1, idx⟩, ⟨1, idx'⟩ => iff_of_false (not_adj_of_mem_pathCellA_of_mem_pathCellD hbip hR
        (eA.symm idx).2 (eD.symm idx').2) (by simp)
  · exact match v, u' with
    | ⟨0, idx⟩, ⟨0, idx'⟩ => iff_of_true (adj_of_mem_pathCellB_of_mem_pathCellC h2K2
        (eB.symm idx).2 (eC.symm idx').2) (by simp)
    | ⟨0, idx⟩, ⟨1, idx'⟩ => iff_of_true (adj_of_mem_pathCellA_of_mem_pathCellB hbip hR
        (eA.symm idx').2 (eB.symm idx).2).symm (by simp)
    | ⟨1, idx⟩, ⟨0, idx'⟩ => iff_of_true (adj_of_mem_pathCellC_of_mem_pathCellD hbip hR
        (eC.symm idx').2 (eD.symm idx).2).symm (by simp)
    | ⟨1, idx⟩, ⟨1, idx'⟩ => iff_of_false (fun h ↦ not_adj_of_mem_pathCellA_of_mem_pathCellD hbip hR
        (eA.symm idx').2 (eD.symm idx).2 h.symm) (by simp)
  · exact iff_of_false (not_adj_of_mem_pathCellB_union_pathCellD hbip (hBD v) (hBD v'))
      (not_doubleNestedGraph_adj_inr_inr _ _)

/-- For every $1 \le n$, the nontrivial component `G.induce G.support` of any finite simple graph
cospectral to $P_2(1, n)$ contains an induced $4$-vertex path (`pathGraph 4 ↪g G.induce G.support`).
-/
theorem nonempty_pathFour_embedding_induce_support_of_areCospectral_doubleStar_one
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (hn : 1 ≤ n) (h : G.AreCospectral (doubleStar 1 n)) :
    Nonempty (pathGraph 4 ↪g G.induce G.support) := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, ⟨eSup⟩⟩ :=
    exists_iso_doubleNestedGraph_two_induce_support_of_areCospectral_doubleStar_one hn h
  let fn : Fin 4 → DoubleNestedVert ![c, a] ![b, d]
    | 0 => .inl ⟨1, ⟨0, ha⟩⟩ | 1 => .inr ⟨0, ⟨0, hb⟩⟩
    | 2 => .inl ⟨0, ⟨0, hc⟩⟩ | 3 => .inr ⟨1, ⟨0, hd⟩⟩
  refine ⟨eSup.symm.toEmbedding.comp
    { toFun := fn
      inj' := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | rfl | cases hij
      map_rel_iff' := fun {i j} ↦ by
        change (doubleNestedGraph ![c, a] ![b, d]).Adj (fn i) (fn j) ↔ (pathGraph 4).Adj i j
        fin_cases i <;> fin_cases j <;> simp [fn, pathGraph_adj] }⟩

end PathFourPartition

/-! ### 2. Combinatorial $2$-Matching Count and Sachs Characteristic Polynomial -/

section SachsDoubleNestedTwo

/-- Exact edge count of `doubleNestedGraph ![c, a] ![b, d]`: $ab + bc + cd$. -/
theorem card_edgeFinset_doubleNestedGraph_two (a b c d : ℕ) :
    (doubleNestedGraph ![c, a] ![b, d]).edgeFinset.card = a * b + b * c + c * d := by
  rw [card_edgeFinset_doubleNestedGraph, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num; ring

private def doubleNestedTwoMatching {a b c d : ℕ} (p : Fin a × Fin b × Fin c × Fin d) :
    Finset (Sym2 (DoubleNestedVert ![c, a] ![b, d])) :=
  {s(.inl ⟨1, p.1⟩, .inr ⟨0, p.2.1⟩), s(.inl ⟨0, p.2.2.1⟩, .inr ⟨1, p.2.2.2⟩)}

private lemma exists_inl_inr_of_mem_edgeSet_doubleNested {h : ℕ} {s t : Fin h → ℕ}
    {e : Sym2 (DoubleNestedVert s t)} (he : e ∈ (doubleNestedGraph s t).edgeSet) :
    ∃ u w, e = s(.inl u, .inr w) ∧ (doubleNestedGraph s t).Adj (.inl u) (.inr w) := by
  induction e using Sym2.ind with
  | _ x y =>
    rcases x with u | w <;> rcases y with u' | w'
    · exact (not_doubleNestedGraph_adj_inl_inl (t := t) u u' he).elim
    · exact ⟨u, w', rfl, he⟩
    · exact ⟨u', w, Sym2.eq_swap, he.symm⟩
    · exact (not_doubleNestedGraph_adj_inr_inr (s := s) w w' he).elim

private noncomputable def isoCycleFourOfAllCrossEdges {a b c d : ℕ}
    {u₁ u₂ : Σ i : Fin 2, Fin (![c, a] i)} {w₁ w₂ : Σ j : Fin 2, Fin (![b, d] j)}
    (hu : u₁ ≠ u₂) (hw : w₁ ≠ w₂)
    (h11 : (doubleNestedGraph ![c, a] ![b, d]).Adj (.inl u₁) (.inr w₁))
    (h12 : (doubleNestedGraph ![c, a] ![b, d]).Adj (.inl u₁) (.inr w₂))
    (h21 : (doubleNestedGraph ![c, a] ![b, d]).Adj (.inl u₂) (.inr w₁))
    (h22 : (doubleNestedGraph ![c, a] ![b, d]).Adj (.inl u₂) (.inr w₂)) :
    (doubleNestedGraph ![c, a] ![b, d]).induce
      ((({s((Sum.inl u₁ : DoubleNestedVert ![c, a] ![b, d]), Sum.inr w₁),
          s((Sum.inl u₂ : DoubleNestedVert ![c, a] ![b, d]), Sum.inr w₂)} :
          Finset _).biUnion Sym2.toFinset : Set _)) ≃g cycleGraph 4 := by
  classical
  let V₀ := DoubleNestedVert ![c, a] ![b, d]
  let S : Set V₀ :=
    (({s((Sum.inl u₁ : V₀), Sum.inr w₁), s((Sum.inl u₂ : V₀), Sum.inr w₂)} :
      Finset _).biUnion Sym2.toFinset : Set V₀)
  have hmemS : ∀ x : V₀, x ∈ S ↔
      x = .inl u₁ ∨ x = .inr w₁ ∨ x = .inl u₂ ∨ x = .inr w₂ := fun x ↦ by simp [S, or_assoc]
  have hu' : (Sum.inl u₂ : V₀) ≠ Sum.inl u₁ := fun h ↦ hu (Sum.inl.inj h).symm
  have hw' : (Sum.inr w₂ : V₀) ≠ Sum.inr w₁ := fun h ↦ hw (Sum.inr.inj h).symm
  let f : Fin 4 → S
    | 0 => ⟨Sum.inl u₁, (hmemS _).mpr (.inl rfl)⟩
    | 1 => ⟨Sum.inr w₁, (hmemS _).mpr (.inr (.inl rfl))⟩
    | 2 => ⟨Sum.inl u₂, (hmemS _).mpr (.inr (.inr (.inl rfl)))⟩
    | 3 => ⟨Sum.inr w₂, (hmemS _).mpr (.inr (.inr (.inr rfl)))⟩
  let g : S → Fin 4 := fun x ↦
    if x.1 = Sum.inl u₁ then 0 else if x.1 = Sum.inr w₁ then 1
    else if x.1 = Sum.inl u₂ then 2 else 3
  refine ({
    toEquiv :=
      { toFun := f
        invFun := g
        left_inv := fun i ↦ by
          fin_cases i
          · simp [f, g]
          · simp [f, g]
          · simp [f, g, hu']
          · simp [f, g, hw']
        right_inv := fun x ↦ by
          apply Subtype.ext
          rcases (hmemS x.1).mp x.2 with hx | hx | hx | hx
          · simp [f, g, hx]
          · simp [f, g, hx]
          · simp [f, g, hx, hu']
          · simp [f, g, hx, hw'] }
    map_rel_iff' := fun {i j} ↦ ?_ } :
      cycleGraph 4 ≃g (doubleNestedGraph ![c, a] ![b, d]).induce S).symm
  change (doubleNestedGraph ![c, a] ![b, d]).Adj (f i).1 (f j).1 ↔ (cycleGraph 4).Adj i j
  fin_cases i <;> fin_cases j <;>
    simp only [f, not_doubleNestedGraph_adj_inl_inl, not_doubleNestedGraph_adj_inr_inr,
      h11, h11.symm, h12, h12.symm, h21, h21.symm, h22, h22.symm, true_iff, false_iff] <;> decide

/-- Combinatorial count of non-$C_4$-inducing $2$-matchings in `doubleNestedGraph ![c, a] ![b, d]`:
every such matching pairs a vertex of $A$ with a vertex of $B$ and a vertex of $C$ with a vertex
of $D$, giving $a b c d$ matchings in total. -/
theorem card_nonC4TwoMatchings_doubleNestedGraph_two (a b c d : ℕ) :
    (nonC4TwoMatchings (doubleNestedGraph ![c, a] ![b, d])).card = a * b * c * d := by
  classical
  let D := doubleNestedGraph ![c, a] ![b, d]
  let V₀ := DoubleNestedVert ![c, a] ![b, d]
  have hbi_eq : ∀ p : Fin a × Fin b × Fin c × Fin d,
      (doubleNestedTwoMatching p).biUnion Sym2.toFinset =
        {(.inl ⟨1, p.1⟩ : V₀), .inr ⟨0, p.2.1⟩, .inl ⟨0, p.2.2.1⟩, .inr ⟨1, p.2.2.2⟩} :=
    fun p ↦ by ext x; simp [doubleNestedTwoMatching, or_assoc]
  have hcard_dom : (Finset.univ : Finset (Fin a × Fin b × Fin c × Fin d)).card = a * b * c * d := by
    simp [mul_assoc]
  rw [← hcard_dom]
  refine (Finset.card_nbij doubleNestedTwoMatching
    (fun p _ ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_) (fun M hM ↦ ?_)).symm
  · rcases p with ⟨ia, jb, ic, jd⟩
    let va : V₀ := .inl ⟨1, ia⟩; let vb : V₀ := .inr ⟨0, jb⟩
    let vc : V₀ := .inl ⟨0, ic⟩; let vd : V₀ := .inr ⟨1, jd⟩
    have hadj_ab : D.Adj va vb := by simp [D, va, vb]
    have hadj_cd : D.Adj vc vd := by simp [D, vc, vd]
    have hne_ac : va ≠ vc := fun h ↦ by cases congrArg Sigma.fst (Sum.inl.inj h)
    have hne_bd : vb ≠ vd := fun h ↦ by cases congrArg Sigma.fst (Sum.inr.inj h)
    have hdisj : Disjoint (s(va, vb).toFinset) (s(vc, vd).toFinset) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact hne_ac h
      · exact Sum.inl_ne_inr h
      · exact Sum.inr_ne_inl h
      · exact hne_bd h
    have hbi : (doubleNestedTwoMatching (ia, jb, ic, jd)).biUnion Sym2.toFinset =
        {va, vb, vc, vd} := hbi_eq (ia, jb, ic, jd)
    have hkm : D.IsKMatching 4 (doubleNestedTwoMatching (ia, jb, ic, jd)) := by
      refine isKMatching_iff.mpr ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp he with rfl | he'
        · exact hadj_ab
        · rw [Finset.mem_singleton.mp he']; exact hadj_cd
      · rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
          rcases Finset.mem_insert.mp he₂ with rfl | he₂'
        · exact (hne rfl).elim
        · rw [Finset.mem_singleton.mp he₂']; exact hdisj
        · rw [Finset.mem_singleton.mp he₁']; exact hdisj.symm
        · rw [Finset.mem_singleton.mp he₁', Finset.mem_singleton.mp he₂'] at hne
          exact (hne rfl).elim
      · rw [hbi, Finset.card_insert_of_notMem (by simp [va, vb, vc, vd, hne_ac]),
          Finset.card_insert_of_notMem (by simp [vb, vc, vd, hne_bd]),
          Finset.card_insert_of_notMem (by simp [vc, vd]), Finset.card_singleton]
    refine Finset.mem_coe.mpr (mem_nonC4TwoMatchings_iff.mpr ⟨hkm, ⟨fun φ ↦ ?_⟩⟩)
    let x₀ : ((doubleNestedTwoMatching (ia, jb, ic, jd)).biUnion Sym2.toFinset : Set V₀) :=
      ⟨va, Finset.mem_coe.mpr (by rw [hbi]; simp)⟩
    have hcyc_all : ∀ i : Fin 4, (cycleGraph 4).Adj i (i + 1) ∧ (cycleGraph 4).Adj i (i + 3) ∧
        i + 1 ≠ i + 3 := fun i ↦ by fin_cases i <;> decide
    obtain ⟨hc1, hc2, hcne⟩ := hcyc_all (φ x₀)
    let y₁ := φ.symm (φ x₀ + 1); let y₂ := φ.symm (φ x₀ + 3)
    have hy_ne : y₁.1 ≠ y₂.1 := fun h ↦ hcne (φ.symm.injective (Subtype.ext h))
    have hadj₁ : D.Adj va y₁.1 := by simpa using (φ.symm.map_adj_iff.mpr hc1)
    have hadj₂ : D.Adj va y₂.1 := by simpa using (φ.symm.map_adj_iff.mpr hc2)
    have honly : ∀ y : ((doubleNestedTwoMatching (ia, jb, ic, jd)).biUnion
        Sym2.toFinset : Set V₀), D.Adj va y.1 → y.1 = vb := fun y hy ↦ by
      have hmem : y.1 ∈ ({va, vb, vc, vd} : Finset V₀) := by simpa [hbi] using Finset.mem_coe.mp y.2
      rcases Finset.mem_insert.mp hmem with h | hmem
      · exact (D.loopless.irrefl va (h ▸ hy)).elim
      · rcases Finset.mem_insert.mp hmem with h | hmem
        · exact h
        · rcases Finset.mem_insert.mp hmem with h | hmem
          · simp [D, va, vc, h] at hy
          · rw [Finset.mem_singleton] at hmem; simp [D, va, vd, hmem] at hy
    exact hy_ne ((honly y₁ hadj₁).trans (honly y₂ hadj₂).symm)
  · rcases p₁ with ⟨ia₁, jb₁, ic₁, jd₁⟩; rcases p₂ with ⟨ia₂, jb₂, ic₂, jd₂⟩
    have hbi := congrArg (fun M : Finset (Sym2 V₀) ↦ M.biUnion Sym2.toFinset) heq
    rw [hbi_eq, hbi_eq] at hbi
    have hm := Finset.ext_iff.mp hbi
    have h1 := (hm (.inl ⟨1, ia₁⟩)).mp (by simp)
    have h2 := (hm (.inr ⟨0, jb₁⟩)).mp (by simp)
    have h3 := (hm (.inl ⟨0, ic₁⟩)).mp (by simp)
    have h4 := (hm (.inr ⟨1, jd₁⟩)).mp (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4
    have hia : ia₁ = ia₂ := by
      rcases h1 with h | h | h | h
      · exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2
      · cases h
      · cases congrArg Sigma.fst (Sum.inl.inj h)
      · cases h
    have hjb : jb₁ = jb₂ := by
      rcases h2 with h | h | h | h
      · cases h
      · exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2
      · cases h
      · cases congrArg Sigma.fst (Sum.inr.inj h)
    have hic : ic₁ = ic₂ := by
      rcases h3 with h | h | h | h
      · cases congrArg Sigma.fst (Sum.inl.inj h)
      · cases h
      · exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2
      · cases h
    have hjd : jd₁ = jd₂ := by
      rcases h4 with h | h | h | h
      · cases h
      · cases congrArg Sigma.fst (Sum.inr.inj h)
      · cases h
      · exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2
    subst hia hjb hic hjd; rfl
  · obtain ⟨hkm, hnoC4⟩ := mem_nonC4TwoMatchings_iff.mp (Finset.mem_coe.mp hM)
    have hcardM : #M = 2 := by have := hkm.two_mul_card_eq; omega
    obtain ⟨e₁, e₂, hene, rfl⟩ := Finset.card_eq_two.mp hcardM
    obtain ⟨u₁, w₁, rfl, hadj₁⟩ := exists_inl_inr_of_mem_edgeSet_doubleNested
      (hkm.mem_edgeSet (Finset.mem_insert_self _ _))
    obtain ⟨u₂, w₂, rfl, hadj₂⟩ := exists_inl_inr_of_mem_edgeSet_doubleNested
      (hkm.mem_edgeSet (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hdisj := hkm.disjoint (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hene
    have hu_ne : u₁ ≠ u₂ := fun h ↦ Finset.disjoint_left.mp hdisj
      (by simp : (.inl u₁ : V₀) ∈ _) (by simp [h])
    have hw_ne : w₁ ≠ w₂ := fun h ↦ Finset.disjoint_left.mp hdisj
      (by simp : (.inr w₁ : V₀) ∈ _) (by simp [h])
    have hnot_u00 : ¬ (u₁.1 = 0 ∧ u₂.1 = 0) := fun ⟨hu10, hu20⟩ ↦
      hnoC4.false (isoCycleFourOfAllCrossEdges hu_ne hw_ne hadj₁
        (by rw [doubleNestedGraph_adj_inl_inr, hu10]; simpa using w₂.1.isLt)
        (by rw [doubleNestedGraph_adj_inl_inr, hu20]; simpa using w₁.1.isLt) hadj₂)
    have hnot_w00 : ¬ (w₁.1 = 0 ∧ w₂.1 = 0) := fun ⟨hw10, hw20⟩ ↦
      hnoC4.false (isoCycleFourOfAllCrossEdges hu_ne hw_ne hadj₁
        (by rw [doubleNestedGraph_adj_inl_inr, hw20]; simpa using u₁.1.isLt)
        (by rw [doubleNestedGraph_adj_inl_inr, hw10]; simpa using u₂.1.isLt) hadj₂)
    rcases u₁ with ⟨i₁, idx₁⟩; rcases u₂ with ⟨i₂, idx₂⟩
    rcases w₁ with ⟨j₁, jdx₁⟩; rcases w₂ with ⟨j₂, jdx₂⟩
    fin_cases i₁ <;> fin_cases i₂
    · exact (hnot_u00 ⟨rfl, rfl⟩).elim
    · fin_cases j₂
      · fin_cases j₁
        · exact (hnot_w00 ⟨rfl, rfl⟩).elim
        · exact ⟨(idx₂, jdx₂, idx₁, jdx₁), Finset.mem_coe.mpr (Finset.mem_univ _),
            Finset.pair_comm _ _⟩
      · simp at hadj₂
    · fin_cases j₁
      · fin_cases j₂
        · exact (hnot_w00 ⟨rfl, rfl⟩).elim
        · exact ⟨(idx₁, jdx₁, idx₂, jdx₂), Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
      · simp at hadj₁
    · fin_cases j₁ <;> fin_cases j₂
      · exact (hnot_w00 ⟨rfl, rfl⟩).elim
      · simp at hadj₂
      · simp at hadj₁
      · simp at hadj₁

/-- Combinatorial count of non-$C_4$-inducing $2K_2$ subgraphs in
`doubleNestedGraph ![c, a] ![b, d]`: $a b c d$. -/
theorem card_nonC4TwoK2Subgraphs_doubleNestedGraph_two (a b c d : ℕ) :
    (nonC4TwoK2Subgraphs (doubleNestedGraph ![c, a] ![b, d])).card = a * b * c * d := by
  rw [← card_nonC4TwoMatchings_eq_card_nonC4TwoK2Subgraphs,
    card_nonC4TwoMatchings_doubleNestedGraph_two]

private lemma card_doubleNestedVert_two (a b c d : ℕ) :
    Fintype.card (DoubleNestedVert ![c, a] ![b, d]) = a + b + c + d := by
  rw [card_doubleNestedVert]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; omega

/-- Fourth Sachs coefficient (`a + b + c + d - 4`) of `doubleNestedGraph ![c, a] ![b, d]` over
any commutative ring $R$ whenever $1 \le a, b, c, d$: equals $a b c d$. -/
theorem coeff_charpoly_doubleNestedGraph_two_sub_four (R : Type*) [CommRing R] {a b c d : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    ((doubleNestedGraph ![c, a] ![b, d]).adjMatrix R).charpoly.coeff (a + b + c + d - 4) =
      ((a * b * c * d : ℕ) : R) := by
  have hN := card_doubleNestedVert_two a b c d
  rw [← hN, coeff_charpoly_card_sub_four_of_isBipartite _ R
    (isBipartite_doubleNestedGraph ![c, a] ![b, d]) (by omega),
    card_nonC4TwoMatchings_doubleNestedGraph_two]

private lemma charpoly_bot_fin_sachs (k : ℕ) :
    ((⊥ : SimpleGraph (Fin k)).adjMatrix ℤ).charpoly = Polynomial.X ^ k := by
  have h0 : (⊥ : SimpleGraph (Fin k)).adjMatrix ℤ = 0 := by ext i j; simp [adjMatrix_apply]
  rw [h0, Matrix.charpoly_zero, Fintype.card_fin]

private lemma charpoly_int_map_sachs {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((G.adjMatrix ℤ).charpoly).map (Int.castRingHom R) = (G.adjMatrix R).charpoly := by
  rw [← Matrix.charpoly_map]; congr 1; ext i j
  simp only [Matrix.map_apply, adjMatrix_apply]; split_ifs <;> simp

/-- Combinatorial Sachs and $2$-matching derivation of the parameter equations and monic
characteristic polynomial of `doubleNestedGraph ![c, a] ![b, d]` over any commutative ring $R$
whenever $1 \le a, b, c, d$ and $P_2(1, n)$ is cospectral to
`doubleNestedGraph ![c, a] ![b, d] ⊕g ⊥`. -/
theorem coeff_relations_and_charpoly_via_sachs {R : Type*} [CommRing R] {n a b c d k : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hcos : (doubleStar 1 n).AreCospectral
      (doubleNestedGraph ![c, a] ![b, d] ⊕g (⊥ : SimpleGraph (Fin k)))) :
    a + b + c + d + k = n + 3 ∧
      a * b + b * c + c * d = n + 2 ∧
      a * b * c * d = n ∧
      ((doubleNestedGraph ![c, a] ![b, d]).adjMatrix R).charpoly =
        Polynomial.X ^ (a + b + c + d) -
          Polynomial.C ((a * b + b * c + c * d : ℕ) : R) * Polynomial.X ^ (a + b + c + d - 2) +
          Polynomial.C ((a * b * c * d : ℕ) : R) * Polynomial.X ^ (a + b + c + d - 4) := by
  let D := doubleNestedGraph ![c, a] ![b, d]
  set N := a + b + c + d
  have hN_card : Fintype.card (DoubleNestedVert ![c, a] ![b, d]) = N :=
    card_doubleNestedVert_two a b c d
  have hcard : N + k = n + 3 := by
    have hc0 := hcos.card_eq
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin, hN_card] at hc0; omega
  have hpoly : ((doubleStar 1 n).adjMatrix ℤ).charpoly =
      (D.adjMatrix ℤ).charpoly * Polynomial.X ^ k := by
    rw [(areCospectral_iff_charpoly_int _ _).mp hcos, charpoly_adjMatrix_sum,
      charpoly_bot_fin_sachs]
  have hshift : ∀ m : ℕ, (D.adjMatrix ℤ).charpoly.coeff m =
      ((doubleStar 1 n).adjMatrix ℤ).charpoly.coeff (m + k) := fun m ↦ by
    rw [hpoly, Polynomial.coeff_mul_X_pow]
  have hds_poly : ((doubleStar 1 n).adjMatrix ℤ).charpoly =
      Polynomial.X ^ (n + 3) - Polynomial.C ((n + 2 : ℕ) : ℤ) * Polynomial.X ^ (n + 1) +
        Polynomial.C ((n : ℕ) : ℤ) * Polynomial.X ^ (n - 1) := by
    rw [charpoly_doubleStar, show 1 + n + 2 = n + 3 by omega, show 1 + n + 1 = n + 2 by omega,
      show 1 + n = n + 1 by omega, show 1 * n = n by omega, show n + 1 - 2 = n - 1 by omega]
  have hc_N : (D.adjMatrix ℤ).charpoly.coeff N = 1 := hN_card ▸ coeff_charpoly_adjMatrix_card D ℤ
  have hc_N1 : (D.adjMatrix ℤ).charpoly.coeff (N - 1) = 0 := hN_card ▸
    coeff_charpoly_adjMatrix_odd_of_isBipartite D ℤ (isBipartite_doubleNestedGraph _ _)
      ⟨0, rfl⟩ (by omega)
  have hc_N2 : (D.adjMatrix ℤ).charpoly.coeff (N - 2) = -((a * b + b * c + c * d : ℕ) : ℤ) := by
    rw [← hN_card, coeff_charpoly_adjMatrix_card_sub_two D ℤ (by omega),
      card_edgeFinset_doubleNestedGraph_two]
  have hc_N3 : (D.adjMatrix ℤ).charpoly.coeff (N - 3) = 0 := hN_card ▸
    coeff_charpoly_adjMatrix_odd_of_isBipartite D ℤ (isBipartite_doubleNestedGraph _ _)
      ⟨1, rfl⟩ (by omega)
  have hc_N4 : (D.adjMatrix ℤ).charpoly.coeff (N - 4) = ((a * b * c * d : ℕ) : ℤ) :=
    coeff_charpoly_doubleNestedGraph_two_sub_four ℤ ha hb hc hd
  have hedges_eq : a * b + b * c + c * d = n + 2 := by
    have h2 := hshift (N - 2)
    rw [hc_N2, show N - 2 + k = n + 1 by omega, hds_poly] at h2
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, show n + 1 ≠ n + 3 by omega, show n + 1 ≠ n - 1 by omega,
      ↓reduceIte, mul_zero, mul_one, zero_sub, add_zero] at h2; omega
  have hmatch_eq : a * b * c * d = n := by
    have h4 := hshift (N - 4)
    rw [hc_N4, show N - 4 + k = n - 1 by omega, hds_poly] at h4
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, show n - 1 ≠ n + 3 by omega, show n - 1 ≠ n + 1 by omega,
      ↓reduceIte, mul_zero, mul_one, sub_zero, zero_add] at h4; omega
  have hchar_int : (D.adjMatrix ℤ).charpoly =
      Polynomial.X ^ N - Polynomial.C ((a * b + b * c + c * d : ℕ) : ℤ) * Polynomial.X ^ (N - 2) +
        Polynomial.C ((a * b * c * d : ℕ) : ℤ) * Polynomial.X ^ (N - 4) := by
    ext m
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    by_cases hm_lt : m < N - 4
    · have hlow := hshift m; rw [hds_poly] at hlow
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, show m + k ≠ n + 3 by omega, show m + k ≠ n + 1 by omega,
        show m + k ≠ n - 1 by omega, ↓reduceIte, mul_zero, sub_zero, add_zero] at hlow
      simp [hlow, show m ≠ N by omega, show m ≠ N - 2 by omega, show m ≠ N - 4 by omega]
    · by_cases hm_gt : N < m
      · have hdeg : (D.adjMatrix ℤ).charpoly.natDegree = N :=
          hN_card ▸ (D.adjMatrix ℤ).charpoly_natDegree_eq_dim
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hm_gt),
          show m ≠ N by omega, show m ≠ N - 2 by omega, show m ≠ N - 4 by omega]
      · rcases (by omega : m = N - 4 ∨ m = N - 3 ∨ m = N - 2 ∨ m = N - 1 ∨ m = N) with
          rfl | rfl | rfl | rfl | rfl
        · simp [hc_N4, show N - 4 ≠ N by omega, show N - 4 ≠ N - 2 by omega]
        · simp [hc_N3, show N - 3 ≠ N by omega, show N - 3 ≠ N - 2 by omega,
            show N - 3 ≠ N - 4 by omega]
        · simp [hc_N2, show N - 2 ≠ N by omega, show N - 2 ≠ N - 4 by omega]
        · simp [hc_N1, show N - 1 ≠ N by omega, show N - 1 ≠ N - 2 by omega,
            show N - 1 ≠ N - 4 by omega]
        · simp [hc_N, show N ≠ N - 2 by omega, show N ≠ N - 4 by omega]
  refine ⟨hcard, hedges_eq, hmatch_eq, ?_⟩
  rw [← charpoly_int_map_sachs D, hchar_int]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast]

end SachsDoubleNestedTwo

end Papers.arxiv_2506_06934
