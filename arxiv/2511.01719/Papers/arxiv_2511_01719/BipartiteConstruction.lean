module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Garrison Koch and Darren Narayan,
"Maximal bipartite graphs with a unique minimum dominating set", arXiv:2511.01719 (v1),
https://arxiv.org/abs/2511.01719v1. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2511_01719.Bound
public import PaperLib.Combinatorics.Domination.Unique

/-!
# Bipartite Extremal Constructions Attaining the Bipartite Unique-Domination Bound

Formalization of the Koch–Narayan bipartite extremal graph family across all three order regimes
($n = 3\gamma$,
$3\gamma < n \le 3\gamma + 2\lceil \gamma / 2 \rceil - \lfloor \gamma / 2 \rfloor + 1$,
and $n > 3\gamma + 2\lceil \gamma / 2 \rceil - \lfloor \gamma / 2 \rfloor + 1$) from Garrison Koch
and Darren Narayan, *Maximal bipartite graphs with a unique minimum dominating set*
(`arXiv:2511.01719v1`, `PaperDraft.tex`, Section 2.1).

For every $\gamma \ge 2$ and $n \ge 3\gamma$, the construction produces a finite bipartite graph on
`Fin n` without isolated vertices, with domination number $\gamma$, a unique minimum dominating set
that is also a perfect dominating set, and exact edge count $m(n, \gamma)$
(`bipartiteDomBound n g`).
All results are proved under standard Lean axioms.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2511_01719`:

- **Vertex partition and equivalence**: `BipartiteExtremalPartA`, `BipartiteExtremalPartB`,
  `BipartiteExtremalVert`, `card_bipartiteExtremalVert`, `bipartiteExtremalVertEquiv`.
- **Extremal bipartite graph and canonical dominating set**: `bipartiteExtremalAdjAB`,
  `bipartiteExtremalGraph`, `bipartiteExtremalGraph_adj`, `bipartiteExtremalDomSet`,
  `mem_bipartiteExtremalDomSet`, `card_bipartiteExtremalDomSet`.
- **Structural, domination, and uniqueness properties**: `bipartiteExtremalGraph_isBipartiteWith`,
  `bipartiteExtremalGraph_isBipartite`, `bipartiteExtremalGraph_no_isolated`,
  `bipartiteExtremalGraph_pairwiseDisjoint_closedNeighborSet`,
  `bipartiteExtremalGraph_isPerfectDominatingSet`, `bipartiteExtremalGraph_isPerfectlyDominated`,
  `bipartiteExtremalGraph_dominationNumber`, `bipartiteExtremalGraph_isUniqueMinDominatingSet`,
  `bipartiteExtremalGraph_hasUniqueMinDominatingSet`.
- **Exact edge count**: `bipartiteExtremalGraph_ncard_edgeSet`.
- **Main tightness theorems and $(10, 3)$ witness**:
  `exists_isBipartite_hasUniqueMinDominatingSet_bipartiteDomBound`,
  `exists_isPerfectlyDominated_isBipartite_hasUniqueMinDominatingSet_bipartiteDomBound`,
  `bipartiteExtremalTenThreeGraph`, `bipartiteExtremalTenThreeGraph_properties`.

## Source correspondence

Corresponds to `PaperDraft.tex`, Section 2.1
(`\label{sect:Tightness}`, lines 176–518):
- Observation 5 (`\label{obs:NoCommonNeighbs}`, lines 306–308):
  `bipartiteExtremalGraph_pairwiseDisjoint_closedNeighborSet`.
- Theorem 4 (`\label{thm:Constructions}`, lines 177–475):
  `bipartiteExtremalGraph`, `bipartiteExtremalGraph_isBipartite`,
  `bipartiteExtremalGraph_no_isolated`, `bipartiteExtremalGraph_dominationNumber`,
  `bipartiteExtremalGraph_isUniqueMinDominatingSet`, `bipartiteExtremalGraph_ncard_edgeSet`, and
  `exists_isBipartite_hasUniqueMinDominatingSet_bipartiteDomBound`.
- Corollary 7 (`\label{cor:PerfectDomConstruction}`, lines 483–489):
  `bipartiteExtremalGraph_isPerfectDominatingSet`, `bipartiteExtremalGraph_isPerfectlyDominated`,
  and `exists_isPerfectlyDominated_isBipartite_hasUniqueMinDominatingSet_bipartiteDomBound`.
- Figure 1 (`\label{fig:10-3ExGraph}`, lines 492–518):
  `bipartiteExtremalTenThreeGraph` and `bipartiteExtremalTenThreeGraph_properties`.

## Formalization Notes

None (uses `bipartiteCaseTwoCap` and `bipartiteExcess` from `Bound.lean` matching the Case 2 /
Case 3 cutoff in the proof of Theorem 4).
-/

@[expose] public section

namespace Papers.arxiv_2511_01719

open SimpleGraph

/-! ### 1. Bipartite Vertex Partition and Equivalence -/

section Vertices

/-- Left partite set $A = D_X \sqcup Y_1 \sqcup Y_2 \sqcup R'$ of the Koch–Narayan bipartite
extremal graph, of size $\lfloor g / 2 \rfloor + 2 \lceil g / 2 \rceil + \lceil r / 2 \rceil$:
- `.inl i` represents $x_i \in D_X$ ($i \in \mathrm{Fin}\; (g / 2)$),
- `.inr (.inl j)` represents $a_{j,1} \in Y_1$ ($j \in \mathrm{Fin}\; ((g + 1) / 2)$),
- `.inr (.inr (.inl j))` represents $a_{j,2} \in Y_2$ ($j \in \mathrm{Fin}\; ((g + 1) / 2)$),
- `.inr (.inr (.inr k))` represents $r_{2k+1} \in R'$ ($k \in \mathrm{Fin}\; ((r + 1) / 2)$). -/
abbrev BipartiteExtremalPartA (g r : ℕ) : Type :=
  Fin (g / 2) ⊕ Fin ((g + 1) / 2) ⊕ Fin ((g + 1) / 2) ⊕ Fin ((r + 1) / 2)

/-- Right partite set $B = D_Y \sqcup X_1 \sqcup X_2 \sqcup C \sqcup R''$ of the Koch–Narayan
bipartite extremal graph, of size
$\lceil g / 2 \rceil + 2 \lfloor g / 2 \rfloor + c + \lfloor r / 2 \rfloor$:
- `.inl j` represents $y_j \in D_Y$ ($j \in \mathrm{Fin}\; ((g + 1) / 2)$),
- `.inr (.inl i)` represents $b_{i,1} \in X_1$ ($i \in \mathrm{Fin}\; (g / 2)$),
- `.inr (.inr (.inl i))` represents $b_{i,2} \in X_2$ ($i \in \mathrm{Fin}\; (g / 2)$),
- `.inr (.inr (.inr (.inl m)))` represents $c_m \in C$ ($m \in \mathrm{Fin}\; c$),
- `.inr (.inr (.inr (.inr m)))` represents $r_{2m+2} \in R''$ ($m \in \mathrm{Fin}\; (r / 2)$). -/
abbrev BipartiteExtremalPartB (g c r : ℕ) : Type :=
  Fin ((g + 1) / 2) ⊕ Fin (g / 2) ⊕ Fin (g / 2) ⊕ Fin c ⊕ Fin (r / 2)

/-- Unified vertex type $A \sqcup B$ of the Koch–Narayan bipartite extremal graph parameterized by
domination number `g`, auxiliary Case-2 count `c`, and Case-3 excess `r`. -/
abbrev BipartiteExtremalVert (g c r : ℕ) : Type :=
  BipartiteExtremalPartA g r ⊕ BipartiteExtremalPartB g c r

/-- The total number of vertices in `BipartiteExtremalVert g c r` equals `3 * g + c + r`. -/
theorem card_bipartiteExtremalVert (g c r : ℕ) :
    Fintype.card (BipartiteExtremalVert g c r) = 3 * g + c + r := by
  simp only [BipartiteExtremalVert, BipartiteExtremalPartA, BipartiteExtremalPartB,
    Fintype.card_sum, Fintype.card_fin]
  omega

/-- Canonical equivalence between `BipartiteExtremalVert g c r` (with
`c = min (n - 3 * g) (bipartiteCaseTwoCap g)` and `r = bipartiteExcess n g`) and `Fin n` whenever
$3g \le n$. -/
noncomputable def bipartiteExtremalVertEquiv (n g : ℕ) (hn : 3 * g ≤ n) :
    BipartiteExtremalVert g (min (n - 3 * g) (bipartiteCaseTwoCap g)) (bipartiteExcess n g) ≃
      Fin n :=
  Fintype.equivFinOfCardEq <| by
    rw [card_bipartiteExtremalVert, bipartiteCaseTwoCap_def, bipartiteExcess_def]
    omega

end Vertices

/-! ### 2. Extremal Bipartite Graph Construction and Adjacency API -/

section GraphDef

/-- Cross-part adjacency relation between $A = D_X \sqcup Y_1 \sqcup Y_2 \sqcup R'$ and
$B = D_Y \sqcup X_1 \sqcup X_2 \sqcup C \sqcup R''$ in the Koch–Narayan extremal graph. -/
def bipartiteExtremalAdjAB (g c r : ℕ) :
    BipartiteExtremalPartA g r → BipartiteExtremalPartB g c r → Prop
  | .inl _, .inl _ => False
  | .inl i, .inr (.inl i') => i = i'
  | .inl i, .inr (.inr (.inl i')) => i = i'
  | .inl i, .inr (.inr (.inr (.inl _))) => i.val = 0
  | .inl i, .inr (.inr (.inr (.inr _))) => i.val = 0
  | .inr (.inl j'), .inl j => j' = j
  | .inr (.inl _), .inr (.inl _) => True
  | .inr (.inl _), .inr (.inr (.inl _)) => False
  | .inr (.inl _), .inr (.inr (.inr (.inl _))) => True
  | .inr (.inl _), .inr (.inr (.inr (.inr _))) => True
  | .inr (.inr (.inl j')), .inl j => j' = j
  | .inr (.inr (.inl _)), .inr (.inl _) => True
  | .inr (.inr (.inl _)), .inr (.inr (.inl _)) => False
  | .inr (.inr (.inl _)), .inr (.inr (.inr (.inl _))) => True
  | .inr (.inr (.inl _)), .inr (.inr (.inr (.inr _))) => True
  | .inr (.inr (.inr _)), .inl j => j.val = 0
  | .inr (.inr (.inr _)), .inr (.inl _) => True
  | .inr (.inr (.inr _)), .inr (.inr (.inl _)) => False
  | .inr (.inr (.inr _)), .inr (.inr (.inr (.inl _))) => True
  | .inr (.inr (.inr _)), .inr (.inr (.inr (.inr _))) => True

@[simp]
lemma bipartiteExtremalAdjAB_dx_dy (g c r : ℕ) (i : Fin (g / 2)) (j : Fin ((g + 1) / 2)) :
    bipartiteExtremalAdjAB g c r (.inl i) (.inl j) ↔ False := Iff.rfl

@[simp]
lemma bipartiteExtremalAdjAB_dx_x1 (g c r : ℕ) (i i' : Fin (g / 2)) :
    bipartiteExtremalAdjAB g c r (.inl i) (.inr (.inl i')) ↔ i = i' := Iff.rfl

@[simp]
lemma bipartiteExtremalAdjAB_dx_x2 (g c r : ℕ) (i i' : Fin (g / 2)) :
    bipartiteExtremalAdjAB g c r (.inl i) (.inr (.inr (.inl i'))) ↔ i = i' := Iff.rfl

@[simp]
lemma bipartiteExtremalAdjAB_dx_c (g c r : ℕ) (i : Fin (g / 2)) (m : Fin c) :
    bipartiteExtremalAdjAB g c r (.inl i) (.inr (.inr (.inr (.inl m)))) ↔ i.val = 0 := Iff.rfl

@[simp]
lemma bipartiteExtremalAdjAB_dx_r2 (g c r : ℕ) (i : Fin (g / 2)) (m : Fin (r / 2)) :
    bipartiteExtremalAdjAB g c r (.inl i) (.inr (.inr (.inr (.inr m)))) ↔ i.val = 0 := Iff.rfl

@[simp]
lemma bipartiteExtremalAdjAB_y1_dy (g c r : ℕ) (j' j : Fin ((g + 1) / 2)) :
    bipartiteExtremalAdjAB g c r (.inr (.inl j')) (.inl j) ↔ j' = j := Iff.rfl

@[simp]
lemma bipartiteExtremalAdjAB_y1_x1 (g c r : ℕ) (j' : Fin ((g + 1) / 2)) (i' : Fin (g / 2)) :
    bipartiteExtremalAdjAB g c r (.inr (.inl j')) (.inr (.inl i')) ↔ True := Iff.rfl

@[simp]
lemma bipartiteExtremalAdjAB_y1_x2 (g c r : ℕ) (j' : Fin ((g + 1) / 2)) (i' : Fin (g / 2)) :
    bipartiteExtremalAdjAB g c r (.inr (.inl j')) (.inr (.inr (.inl i'))) ↔ False := Iff.rfl

@[simp]
lemma bipartiteExtremalAdjAB_y1_c (g c r : ℕ) (j' : Fin ((g + 1) / 2)) (m : Fin c) :
    bipartiteExtremalAdjAB g c r (.inr (.inl j')) (.inr (.inr (.inr (.inl m)))) ↔ True := Iff.rfl

@[simp]
lemma bipartiteExtremalAdjAB_y1_r2 (g c r : ℕ) (j' : Fin ((g + 1) / 2)) (m : Fin (r / 2)) :
    bipartiteExtremalAdjAB g c r (.inr (.inl j')) (.inr (.inr (.inr (.inr m)))) ↔ True := Iff.rfl

@[simp]
lemma bipartiteExtremalAdjAB_y2_dy (g c r : ℕ) (j' j : Fin ((g + 1) / 2)) :
    bipartiteExtremalAdjAB g c r (.inr (.inr (.inl j'))) (.inl j) ↔ j' = j := Iff.rfl

@[simp]
lemma bipartiteExtremalAdjAB_y2_x1 (g c r : ℕ) (j' : Fin ((g + 1) / 2)) (i' : Fin (g / 2)) :
    bipartiteExtremalAdjAB g c r (.inr (.inr (.inl j'))) (.inr (.inl i')) ↔ True := Iff.rfl

@[simp]
lemma bipartiteExtremalAdjAB_y2_x2 (g c r : ℕ) (j' : Fin ((g + 1) / 2)) (i' : Fin (g / 2)) :
    bipartiteExtremalAdjAB g c r (.inr (.inr (.inl j'))) (.inr (.inr (.inl i'))) ↔ False :=
  Iff.rfl

@[simp]
lemma bipartiteExtremalAdjAB_y2_c (g c r : ℕ) (j' : Fin ((g + 1) / 2)) (m : Fin c) :
    bipartiteExtremalAdjAB g c r (.inr (.inr (.inl j'))) (.inr (.inr (.inr (.inl m)))) ↔ True :=
  Iff.rfl

@[simp]
lemma bipartiteExtremalAdjAB_y2_r2 (g c r : ℕ) (j' : Fin ((g + 1) / 2)) (m : Fin (r / 2)) :
    bipartiteExtremalAdjAB g c r (.inr (.inr (.inl j'))) (.inr (.inr (.inr (.inr m)))) ↔ True :=
  Iff.rfl

@[simp]
lemma bipartiteExtremalAdjAB_r1_dy (g c r : ℕ) (k : Fin ((r + 1) / 2)) (j : Fin ((g + 1) / 2)) :
    bipartiteExtremalAdjAB g c r (.inr (.inr (.inr k))) (.inl j) ↔ j.val = 0 := Iff.rfl

@[simp]
lemma bipartiteExtremalAdjAB_r1_x1 (g c r : ℕ) (k : Fin ((r + 1) / 2)) (i' : Fin (g / 2)) :
    bipartiteExtremalAdjAB g c r (.inr (.inr (.inr k))) (.inr (.inl i')) ↔ True := Iff.rfl

@[simp]
lemma bipartiteExtremalAdjAB_r1_x2 (g c r : ℕ) (k : Fin ((r + 1) / 2)) (i' : Fin (g / 2)) :
    bipartiteExtremalAdjAB g c r (.inr (.inr (.inr k))) (.inr (.inr (.inl i'))) ↔ False :=
  Iff.rfl

@[simp]
lemma bipartiteExtremalAdjAB_r1_c (g c r : ℕ) (k : Fin ((r + 1) / 2)) (m : Fin c) :
    bipartiteExtremalAdjAB g c r (.inr (.inr (.inr k))) (.inr (.inr (.inr (.inl m)))) ↔ True :=
  Iff.rfl

@[simp]
lemma bipartiteExtremalAdjAB_r1_r2 (g c r : ℕ) (k : Fin ((r + 1) / 2)) (m : Fin (r / 2)) :
    bipartiteExtremalAdjAB g c r (.inr (.inr (.inr k))) (.inr (.inr (.inr (.inr m)))) ↔ True :=
  Iff.rfl

/-- The Koch–Narayan bipartite extremal simple graph on $A \sqcup B$ of order $3g + c + r$. -/
def bipartiteExtremalGraph (g c r : ℕ) : SimpleGraph (BipartiteExtremalVert g c r) where
  Adj
    | .inl a, .inr b => bipartiteExtremalAdjAB g c r a b
    | .inr b, .inl a => bipartiteExtremalAdjAB g c r a b
    | _, _ => False
  symm.symm u v h := by
    rcases u with a | b <;> rcases v with a' | b' <;> exact h
  loopless.irrefl u h := by
    rcases u with a | b <;> exact h

/-- Adjacency characterization for `bipartiteExtremalGraph g c r`. -/
lemma bipartiteExtremalGraph_adj (g c r : ℕ) (u v : BipartiteExtremalVert g c r) :
    (bipartiteExtremalGraph g c r).Adj u v ↔
      match u, v with
      | .inl a, .inr b => bipartiteExtremalAdjAB g c r a b
      | .inr b, .inl a => bipartiteExtremalAdjAB g c r a b
      | _, _ => False := Iff.rfl

@[simp]
lemma bipartiteExtremalGraph_adj_inl_inl (g c r : ℕ) (a a' : BipartiteExtremalPartA g r) :
    (bipartiteExtremalGraph g c r).Adj (.inl a) (.inl a') ↔ False := Iff.rfl

@[simp]
lemma bipartiteExtremalGraph_adj_inl_inr (g c r : ℕ) (a : BipartiteExtremalPartA g r)
    (b : BipartiteExtremalPartB g c r) :
    (bipartiteExtremalGraph g c r).Adj (.inl a) (.inr b) ↔ bipartiteExtremalAdjAB g c r a b :=
  Iff.rfl

@[simp]
lemma bipartiteExtremalGraph_adj_inr_inl (g c r : ℕ) (b : BipartiteExtremalPartB g c r)
    (a : BipartiteExtremalPartA g r) :
    (bipartiteExtremalGraph g c r).Adj (.inr b) (.inl a) ↔ bipartiteExtremalAdjAB g c r a b :=
  Iff.rfl

@[simp]
lemma bipartiteExtremalGraph_adj_inr_inr (g c r : ℕ) (b b' : BipartiteExtremalPartB g c r) :
    (bipartiteExtremalGraph g c r).Adj (.inr b) (.inr b') ↔ False := Iff.rfl

/-- The canonical dominating set $D = D_X \cup D_Y$ of cardinality $g$ in
`bipartiteExtremalGraph g c r`. -/
def bipartiteExtremalDomSet (g c r : ℕ) : Finset (BipartiteExtremalVert g c r) :=
  (Finset.univ.map ⟨fun i : Fin (g / 2) ↦ .inl (.inl i),
      fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj h)⟩).disjUnion
    (Finset.univ.map ⟨fun j : Fin ((g + 1) / 2) ↦ .inr (.inl j),
      fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)⟩)
    (Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦ by
      simp only [Finset.mem_map, Finset.mem_univ, true_and] at hv₁ hv₂
      rcases hv₁ with ⟨i, rfl⟩
      rcases hv₂ with ⟨j, h⟩
      cases h)

@[simp]
lemma mem_bipartiteExtremalDomSet {g c r : ℕ} (v : BipartiteExtremalVert g c r) :
    v ∈ bipartiteExtremalDomSet g c r ↔
      (∃ i : Fin (g / 2), v = .inl (.inl i)) ∨
        (∃ j : Fin ((g + 1) / 2), v = .inr (.inl j)) := by
  simp only [bipartiteExtremalDomSet, Finset.mem_disjUnion, Finset.mem_map, Finset.mem_univ,
    true_and]
  exact or_congr (exists_congr fun _ ↦ eq_comm) (exists_congr fun _ ↦ eq_comm)

@[simp]
lemma card_bipartiteExtremalDomSet (g c r : ℕ) :
    (bipartiteExtremalDomSet g c r).card = g := by
  rw [bipartiteExtremalDomSet, Finset.card_disjUnion, Finset.card_map, Finset.card_map,
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  omega

end GraphDef

/-! ### 3. Bipartiteness, 2-Packing, Perfect Domination, and Uniqueness -/

section DominationProperties

/-- `bipartiteExtremalGraph g c r` admits the explicit bipartition `(Set.range Sum.inl,
Set.range Sum.inr)`. -/
theorem bipartiteExtremalGraph_isBipartiteWith (g c r : ℕ) :
    (bipartiteExtremalGraph g c r).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, h⟩
    cases h
  mem_of_adj u v h := by
    rcases u with a | b <;> rcases v with a' | b'
    · simp at h
    · exact Or.inl ⟨⟨a, rfl⟩, ⟨b', rfl⟩⟩
    · exact Or.inr ⟨⟨b, rfl⟩, ⟨a', rfl⟩⟩
    · simp at h

/-- `bipartiteExtremalGraph g c r` is bipartite. -/
theorem bipartiteExtremalGraph_isBipartite (g c r : ℕ) :
    (bipartiteExtremalGraph g c r).IsBipartite :=
  (bipartiteExtremalGraph_isBipartiteWith g c r).isBipartite

/-- `bipartiteExtremalGraph g c r` has no isolated vertices whenever $g \ge 2$. -/
theorem bipartiteExtremalGraph_no_isolated {g : ℕ} (hg : 2 ≤ g) (c r : ℕ)
    (v : BipartiteExtremalVert g c r) :
    ∃ u, (bipartiteExtremalGraph g c r).Adj v u := by
  rcases v with (i | j | j | _) | (j | i | i | _ | _)
  · exact ⟨.inr (.inr (.inl i)), by simp⟩
  · exact ⟨.inr (.inl j), by simp⟩
  · exact ⟨.inr (.inl j), by simp⟩
  · exact ⟨.inr (.inl ⟨0, by omega⟩), by simp⟩
  · exact ⟨.inl (.inr (.inl j)), by simp⟩
  · exact ⟨.inl (.inl i), by simp⟩
  · exact ⟨.inl (.inl i), by simp⟩
  · exact ⟨.inl (.inl ⟨0, by omega⟩), by simp⟩
  · exact ⟨.inl (.inl ⟨0, by omega⟩), by simp⟩

/-- **Observation 5**: the closed neighborhoods $N_G[d]$ for
$d \in D = D_X \cup D_Y$ are pairwise disjoint in `bipartiteExtremalGraph g c r`. -/
theorem bipartiteExtremalGraph_pairwiseDisjoint_closedNeighborSet (g c r : ℕ) :
    ((bipartiteExtremalDomSet g c r : Set (BipartiteExtremalVert g c r))).PairwiseDisjoint
      (bipartiteExtremalGraph g c r).closedNeighborSet := by
  intro d₁ hd₁ d₂ hd₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro u hu₁ hu₂
  rw [Finset.mem_coe, mem_bipartiteExtremalDomSet] at hd₁ hd₂
  rw [mem_closedNeighborSet] at hu₁ hu₂
  rcases hd₁ with ⟨i₁, rfl⟩ | ⟨j₁, rfl⟩ <;> rcases hd₂ with ⟨i₂, rfl⟩ | ⟨j₂, rfl⟩
  · have hi : i₁ ≠ i₂ := fun h ↦ hne (h ▸ rfl)
    rcases hu₁ with rfl | h₁
    · rcases hu₂ with h₂ | h₂
      · exact hi (Sum.inl.inj (Sum.inl.inj h₂))
      · simp at h₂
    · rcases hu₂ with rfl | h₂
      · simp at h₁
      · rcases u with (i | j | j | k) | (j | i | i | m | m) <;>
          simp only [bipartiteExtremalGraph_adj_inl_inl, bipartiteExtremalGraph_adj_inl_inr,
            bipartiteExtremalAdjAB_dx_dy, bipartiteExtremalAdjAB_dx_x1,
            bipartiteExtremalAdjAB_dx_x2, bipartiteExtremalAdjAB_dx_c,
            bipartiteExtremalAdjAB_dx_r2] at h₁ h₂
        · exact hi (h₁.trans h₂.symm)
        · exact hi (h₁.trans h₂.symm)
        · exact hi (Fin.ext (h₁.trans h₂.symm))
        · exact hi (Fin.ext (h₁.trans h₂.symm))
  · rcases hu₁ with rfl | h₁
    · rcases hu₂ with h₂ | h₂
      · cases h₂
      · simp at h₂
    · rcases hu₂ with rfl | h₂
      · simp at h₁
      · rcases u with (i | j | j | k) | (j | i | i | m | m) <;> simp at h₁ h₂
  · rcases hu₁ with rfl | h₁
    · rcases hu₂ with h₂ | h₂
      · cases h₂
      · simp at h₂
    · rcases hu₂ with rfl | h₂
      · simp at h₁
      · rcases u with (i | j | j | k) | (j | i | i | m | m) <;> simp at h₁ h₂
  · have hj : j₁ ≠ j₂ := fun h ↦ hne (h ▸ rfl)
    rcases hu₁ with rfl | h₁
    · rcases hu₂ with h₂ | h₂
      · exact hj (Sum.inl.inj (Sum.inr.inj h₂))
      · simp at h₂
    · rcases hu₂ with rfl | h₂
      · simp at h₁
      · rcases u with (i | j | j | k) | (j | i | i | m | m) <;>
          simp only [bipartiteExtremalGraph_adj_inr_inl, bipartiteExtremalGraph_adj_inr_inr,
            bipartiteExtremalAdjAB_y1_dy, bipartiteExtremalAdjAB_y2_dy,
            bipartiteExtremalAdjAB_r1_dy] at h₁ h₂
        all_goals try cases h₁
        · exact hj h₂
        · exact hj h₂
        · exact hj (Fin.ext (h₁.trans h₂.symm))

/-- For $g \ge 2$, the canonical dominating set $D = D_X \cup D_Y$ is a perfect dominating set of
`bipartiteExtremalGraph g c r`. -/
theorem bipartiteExtremalGraph_isPerfectDominatingSet {g : ℕ} (hg : 2 ≤ g) (c r : ℕ) :
    (bipartiteExtremalGraph g c r).IsPerfectDominatingSet (bipartiteExtremalDomSet g c r) := by
  rw [isPerfectDominatingSet_iff_pairwiseDisjoint_closedNeighborSet]
  refine ⟨fun u hu ↦ ?_, bipartiteExtremalGraph_pairwiseDisjoint_closedNeighborSet g c r⟩
  rcases u with (i | j | j | _) | (j | i | i | _ | _)
  · exact absurd (by simp) hu
  · exact ⟨.inr (.inl j), by simp, by simp⟩
  · exact ⟨.inr (.inl j), by simp, by simp⟩
  · exact ⟨.inr (.inl ⟨0, by omega⟩), by simp, by simp⟩
  · exact absurd (by simp) hu
  · exact ⟨.inl (.inl i), by simp, by simp⟩
  · exact ⟨.inl (.inl i), by simp, by simp⟩
  · exact ⟨.inl (.inl ⟨0, by omega⟩), by simp, by simp⟩
  · exact ⟨.inl (.inl ⟨0, by omega⟩), by simp, by simp⟩

/-- For $g \ge 2$, `bipartiteExtremalGraph g c r` is perfectly dominated. -/
theorem bipartiteExtremalGraph_isPerfectlyDominated {g : ℕ} (hg : 2 ≤ g) (c r : ℕ) :
    (bipartiteExtremalGraph g c r).IsPerfectlyDominated :=
  ⟨bipartiteExtremalDomSet g c r, bipartiteExtremalGraph_isPerfectDominatingSet hg c r⟩

/-- For $g \ge 2$, the domination number of `bipartiteExtremalGraph g c r` equals $g$. -/
theorem bipartiteExtremalGraph_dominationNumber {g : ℕ} (hg : 2 ≤ g) (c r : ℕ) :
    (bipartiteExtremalGraph g c r).dominationNumber = g :=
  (bipartiteExtremalGraph_isPerfectDominatingSet hg c r).isMinDominatingSet.card_eq.symm.trans
    (card_bipartiteExtremalDomSet g c r)

private lemma mem_closedNeighborSet_x2 (g c r : ℕ) (i : Fin (g / 2))
    (u : BipartiteExtremalVert g c r) :
    u ∈ (bipartiteExtremalGraph g c r).closedNeighborSet (.inr (.inr (.inr (.inl i)))) ↔
      u = .inr (.inr (.inr (.inl i))) ∨ u = .inl (.inl i) := by
  rw [mem_closedNeighborSet]
  rcases u with (i' | j | j | k) | (j | i' | i' | m | m) <;> simp

private lemma mem_closedNeighborSet_dx (g c r : ℕ) (i : Fin (g / 2))
    (u : BipartiteExtremalVert g c r) :
    u ∈ (bipartiteExtremalGraph g c r).closedNeighborSet (.inl (.inl i)) ↔
      u = .inl (.inl i) ∨ u = .inr (.inr (.inl i)) ∨ u = .inr (.inr (.inr (.inl i))) ∨
        (i.val = 0 ∧ ((∃ m, u = .inr (.inr (.inr (.inr (.inl m))))) ∨
          (∃ m, u = .inr (.inr (.inr (.inr (.inr m))))))) := by
  rw [mem_closedNeighborSet]
  rcases u with (i' | j | j | k) | (j | i' | i' | m | m) <;> simp [eq_comm (a := i)]

private lemma mem_closedNeighborSet_dy (g c r : ℕ) (j : Fin ((g + 1) / 2))
    (u : BipartiteExtremalVert g c r) :
    u ∈ (bipartiteExtremalGraph g c r).closedNeighborSet (.inr (.inl j)) ↔
      u = .inr (.inl j) ∨ u = .inl (.inr (.inl j)) ∨ u = .inl (.inr (.inr (.inl j))) ∨
        (j.val = 0 ∧ ∃ k, u = .inl (.inr (.inr (.inr k)))) := by
  rw [mem_closedNeighborSet]
  rcases u with (i | j' | j' | k) | (j' | i | i | m | m) <;> simp

private lemma mem_closedNeighborSet_y1 (g c r : ℕ) (j : Fin ((g + 1) / 2))
    (u : BipartiteExtremalVert g c r) :
    u ∈ (bipartiteExtremalGraph g c r).closedNeighborSet (.inl (.inr (.inl j))) ↔
      u = .inl (.inr (.inl j)) ∨ u = .inr (.inl j) ∨
        (∃ i, u = .inr (.inr (.inl i))) ∨
        (∃ m, u = .inr (.inr (.inr (.inr (.inl m))))) ∨
        (∃ m, u = .inr (.inr (.inr (.inr (.inr m))))) := by
  rw [mem_closedNeighborSet]
  rcases u with (i | j' | j' | k) | (j' | i | i | m | m) <;> simp [eq_comm (a := j)]

private lemma mem_closedNeighborSet_y2 (g c r : ℕ) (j : Fin ((g + 1) / 2))
    (u : BipartiteExtremalVert g c r) :
    u ∈ (bipartiteExtremalGraph g c r).closedNeighborSet (.inl (.inr (.inr (.inl j)))) ↔
      u = .inl (.inr (.inr (.inl j))) ∨ u = .inr (.inl j) ∨
        (∃ i, u = .inr (.inr (.inl i))) ∨
        (∃ m, u = .inr (.inr (.inr (.inr (.inl m))))) ∨
        (∃ m, u = .inr (.inr (.inr (.inr (.inr m))))) := by
  rw [mem_closedNeighborSet]
  rcases u with (i | j' | j' | k) | (j' | i | i | m | m) <;> simp [eq_comm (a := j)]

/-- For $g \ge 2$, $D = D_X \cup D_Y$ is the unique minimum dominating set of
`bipartiteExtremalGraph g c r`. -/
theorem bipartiteExtremalGraph_isUniqueMinDominatingSet {g : ℕ} (hg : 2 ≤ g) (c r : ℕ) :
    (bipartiteExtremalGraph g c r).IsUniqueMinDominatingSet (bipartiteExtremalDomSet g c r) := by
  rw [isUniqueMinDominatingSet_iff]
  refine ⟨(bipartiteExtremalGraph_isPerfectDominatingSet hg c r).isMinDominatingSet, fun K hK ↦ ?_⟩
  let G := bipartiteExtremalGraph g c r
  let D := bipartiteExtremalDomSet g c r
  have hKdom : G.IsDominatingSet (K : Set (BipartiteExtremalVert g c r)) := hK.isDominatingSet
  have hKcard : K.card = D.card := by
    rw [hK.card_eq, bipartiteExtremalGraph_dominationNumber hg c r, card_bipartiteExtremalDomSet]
  have hdisj := bipartiteExtremalGraph_pairwiseDisjoint_closedNeighborSet g c r
  have huniq_x : ∀ i : Fin (g / 2),
      ∃! k, k ∈ K ∧ k ∈ G.closedNeighborSet (.inl (.inl i)) := fun i ↦
    existsUnique_mem_closedNeighborSet_of_isDominatingSet_of_card_eq
      hdisj hKdom hKcard (by simp)
  have huniq_y : ∀ j : Fin ((g + 1) / 2),
      ∃! k, k ∈ K ∧ k ∈ G.closedNeighborSet (.inr (.inl j)) := fun j ↦
    existsUnique_mem_closedNeighborSet_of_isDominatingSet_of_card_eq
      hdisj hKdom hKcard (by simp)
  choose kx hkx_spec hkx_uniq using huniq_x
  choose ky hky_spec hky_uniq using huniq_y
  have hK_eq : ∀ v ∈ K,
      (∃ i : Fin (g / 2), v = kx i) ∨ (∃ j : Fin ((g + 1) / 2), v = ky j) := fun v hv ↦ by
    obtain ⟨d, ⟨hdD, hvd⟩, _⟩ :=
      existsUnique_mem_of_mem_isDominatingSet_of_card_eq hdisj hKdom hKcard hv
    rw [mem_bipartiteExtremalDomSet] at hdD
    rcases hdD with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl ⟨i, hkx_uniq i v ⟨hv, hvd⟩⟩
    · exact Or.inr ⟨j, hky_uniq j v ⟨hv, hvd⟩⟩
  have hdom_k : ∀ u : BipartiteExtremalVert g c r,
      (∃ i : Fin (g / 2), kx i ∈ G.closedNeighborSet u) ∨
        (∃ j : Fin ((g + 1) / 2), ky j ∈ G.closedNeighborSet u) := fun u ↦ by
    by_cases hu : u ∈ K
    · rcases hK_eq u hu with ⟨i, hi⟩ | ⟨j, hj⟩
      · exact Or.inl ⟨i, hi ▸ G.self_mem_closedNeighborSet u⟩
      · exact Or.inr ⟨j, hj ▸ G.self_mem_closedNeighborSet u⟩
    · obtain ⟨v, hvK, huv⟩ := hKdom u hu
      rcases hK_eq v hvK with ⟨i, hi⟩ | ⟨j, hj⟩
      · exact Or.inl ⟨i, hi ▸ Or.inr huv⟩
      · exact Or.inr ⟨j, hj ▸ Or.inr huv⟩
  -- Step 1: Every $b_{i,2} \in X_2$ has closed neighborhood $\{b_{i,2}, x_i\}$, forcing
  -- $kx(i) \in \{x_i, b_{i,2}\}$ and eliminating $X_1, C, R''$ from $K$.
  have hkx_xb2 : ∀ i : Fin (g / 2),
      kx i = .inl (.inl i) ∨ kx i = .inr (.inr (.inr (.inl i))) := by
    intro i
    rcases hdom_k (.inr (.inr (.inr (.inl i)))) with ⟨i', hi'⟩ | ⟨j', hj'⟩
    · rw [mem_closedNeighborSet_x2] at hi'
      have hclosed := (hkx_spec i').2
      rw [mem_closedNeighborSet_dx] at hclosed
      rcases hi' with hi' | hi'
      · rcases hclosed with h | h | h | ⟨_, ⟨m, h⟩ | ⟨m, h⟩⟩ <;> rw [hi'] at h <;> cases h
        exact Or.inr hi'
      · rcases hclosed with h | h | h | ⟨_, ⟨m, h⟩ | ⟨m, h⟩⟩ <;> rw [hi'] at h <;> cases h
        exact Or.inl hi'
    · exfalso
      rw [mem_closedNeighborSet_x2] at hj'
      have hclosed := (hky_spec j').2
      rw [mem_closedNeighborSet_dy] at hclosed
      rcases hj' with hj' | hj' <;>
        (rcases hclosed with h | h | h | ⟨_, k, h⟩ <;> rw [hj'] at h <;> cases h)
  -- Step 2: Since $K \cap (X_1 \cup C \cup R'') = \emptyset$, dominating $a_{j,1}$ and $a_{j,2}$
  -- forces $ky(j) = y_j$ for all $j$, eliminating $Y_1, Y_2, R'$ from $K$.
  have hky_y : ∀ j : Fin ((g + 1) / 2), ky j = .inr (.inl j) := by
    intro j
    have ha1 : ky j = .inr (.inl j) ∨ ky j = .inl (.inr (.inl j)) := by
      rcases hdom_k (.inl (.inr (.inl j))) with ⟨i', hi'⟩ | ⟨j', hj'⟩
      · exfalso
        rw [mem_closedNeighborSet_y1] at hi'
        rcases hkx_xb2 i' with hkx | hkx <;> rw [hkx] at hi' <;>
          rcases hi' with h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
      · rw [mem_closedNeighborSet_y1] at hj'
        have hclosed := (hky_spec j').2
        rw [mem_closedNeighborSet_dy] at hclosed
        rcases hj' with hj' | hj' | ⟨_, hj'⟩ | ⟨_, hj'⟩ | ⟨_, hj'⟩
        · rcases hclosed with h | h | h | ⟨_, _, h⟩ <;> rw [hj'] at h <;> cases h
          exact Or.inr hj'
        · rcases hclosed with h | h | h | ⟨_, _, h⟩ <;> rw [hj'] at h <;> cases h
          exact Or.inl hj'
        · rcases hclosed with h | h | h | ⟨_, _, h⟩ <;> rw [hj'] at h <;> cases h
        · rcases hclosed with h | h | h | ⟨_, _, h⟩ <;> rw [hj'] at h <;> cases h
        · rcases hclosed with h | h | h | ⟨_, _, h⟩ <;> rw [hj'] at h <;> cases h
    have ha2 : ky j = .inr (.inl j) ∨ ky j = .inl (.inr (.inr (.inl j))) := by
      rcases hdom_k (.inl (.inr (.inr (.inl j)))) with ⟨i', hi'⟩ | ⟨j', hj'⟩
      · exfalso
        rw [mem_closedNeighborSet_y2] at hi'
        rcases hkx_xb2 i' with hkx | hkx <;> rw [hkx] at hi' <;>
          rcases hi' with h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
      · rw [mem_closedNeighborSet_y2] at hj'
        have hclosed := (hky_spec j').2
        rw [mem_closedNeighborSet_dy] at hclosed
        rcases hj' with hj' | hj' | ⟨_, hj'⟩ | ⟨_, hj'⟩ | ⟨_, hj'⟩
        · rcases hclosed with h | h | h | ⟨_, _, h⟩ <;> rw [hj'] at h <;> cases h
          exact Or.inr hj'
        · rcases hclosed with h | h | h | ⟨_, _, h⟩ <;> rw [hj'] at h <;> cases h
          exact Or.inl hj'
        · rcases hclosed with h | h | h | ⟨_, _, h⟩ <;> rw [hj'] at h <;> cases h
        · rcases hclosed with h | h | h | ⟨_, _, h⟩ <;> rw [hj'] at h <;> cases h
        · rcases hclosed with h | h | h | ⟨_, _, h⟩ <;> rw [hj'] at h <;> cases h
    rcases ha1 with h1 | h1
    · exact h1
    · rcases ha2 with h2 | h2
      · exact h2
      · rw [h1] at h2
        cases h2
  -- Step 3: Since $K \cap (Y_1 \cup Y_2 \cup R') = \emptyset$, dominating $b_{i,1}$ forces
  -- $kx(i) = x_i$ for all $i$.
  have hkx_x : ∀ i : Fin (g / 2), kx i = .inl (.inl i) := by
    intro i
    rcases hdom_k (.inr (.inr (.inl i))) with ⟨i', hi'⟩ | ⟨j', hj'⟩
    · rcases hkx_xb2 i' with hkx | hkx
      · rw [hkx, mem_closedNeighborSet] at hi'
        rcases hi' with hi' | hi'
        · cases hi'
        · simp only [G, bipartiteExtremalGraph_adj_inr_inl,
            bipartiteExtremalAdjAB_dx_x1] at hi'
          subst hi'
          exact hkx
      · exfalso
        rw [hkx, mem_closedNeighborSet] at hi'
        rcases hi' with hi' | hi' <;> simp [G] at hi'
    · exfalso
      rw [hky_y j', mem_closedNeighborSet] at hj'
      rcases hj' with hj' | hj' <;> simp [G] at hj'
  have hsub : K ⊆ D := by
    intro v hv
    rcases hK_eq v hv with ⟨i, hi⟩ | ⟨j, hj⟩
    · rw [hi, hkx_x i]
      simp [D]
    · rw [hj, hky_y j]
      simp [D]
  exact Finset.eq_of_subset_of_card_le hsub hKcard.symm.le

/-- For $g \ge 2$, `bipartiteExtremalGraph g c r` is uniquely dominatable. -/
theorem bipartiteExtremalGraph_hasUniqueMinDominatingSet {g : ℕ} (hg : 2 ≤ g) (c r : ℕ) :
    (bipartiteExtremalGraph g c r).HasUniqueMinDominatingSet :=
  ((bipartiteExtremalGraph g c r).hasUniqueMinDominatingSet_iff_exists_isUniqueMinDominatingSet).mpr
    ⟨bipartiteExtremalDomSet g c r, bipartiteExtremalGraph_isUniqueMinDominatingSet hg c r⟩

end DominationProperties

/-! ### 4. Exact Edge Count -/

section EdgeCount

private lemma sum_ite_eq_one_fin {m : ℕ} (a : Fin m) [DecidablePred (· = a)] :
    (∑ x : Fin m, if x = a then 1 else 0) = 1 := by
  rw [Finset.sum_eq_single a (fun x _ hne ↦ by simp [hne])
    (fun h ↦ absurd (Finset.mem_univ a) h)]
  simp

private lemma sum_ite_eq'_one_fin {m : ℕ} (a : Fin m) [DecidablePred (a = ·)] :
    (∑ x : Fin m, if a = x then 1 else 0) = 1 := by
  rw [Finset.sum_eq_single a (fun x _ hne ↦ by simp [hne.symm])
    (fun h ↦ absurd (Finset.mem_univ a) h)]
  simp

private lemma sum_ite_val_zero_fin {m : ℕ} (hm : 0 < m) [DecidablePred fun x : Fin m ↦ x.val = 0] :
    (∑ x : Fin m, if x.val = 0 then 1 else 0) = 1 := by
  have hiff : ∀ x : Fin m, (x.val = 0 ↔ x = ⟨0, hm⟩) := fun x ↦
    ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
  rw [Finset.sum_congr rfl fun x _ ↦ if_congr (hiff x) rfl rfl]
  exact sum_ite_eq_one_fin ⟨0, hm⟩

private lemma sum_ite_const_fin (m : ℕ) (p : Prop) [Decidable p] (v : ℕ) :
    (∑ _x : Fin m, if p then v else 0) = if p then m * v else 0 := by
  by_cases hp : p <;> simp [hp]

private lemma degree_bipartiteExtremal_dx (g c r : ℕ)
    [DecidableRel (bipartiteExtremalGraph g c r).Adj] (i : Fin (g / 2)) :
    (bipartiteExtremalGraph g c r).degree (.inl (.inl i)) =
      2 + (if i.val = 0 then c else 0) + (if i.val = 0 then r / 2 else 0) := by
  classical
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]
  simp only [Fintype.sum_sum_type, bipartiteExtremalGraph_adj_inl_inl,
    bipartiteExtremalGraph_adj_inl_inr, bipartiteExtremalAdjAB_dx_dy,
    bipartiteExtremalAdjAB_dx_x1, bipartiteExtremalAdjAB_dx_x2,
    bipartiteExtremalAdjAB_dx_c, bipartiteExtremalAdjAB_dx_r2,
    ite_false, Finset.sum_const_zero, zero_add]
  rw [sum_ite_const_fin c (i.val = 0) 1, sum_ite_const_fin (r / 2) (i.val = 0) 1]
  simp only [mul_one]
  by_cases hi : i.val = 0 <;> simp [hi]; omega

private lemma degree_bipartiteExtremal_y1 (g c r : ℕ)
    [DecidableRel (bipartiteExtremalGraph g c r).Adj] (j : Fin ((g + 1) / 2)) :
    (bipartiteExtremalGraph g c r).degree (.inl (.inr (.inl j))) =
      1 + g / 2 + c + r / 2 := by
  classical
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]
  simp only [Fintype.sum_sum_type, bipartiteExtremalGraph_adj_inl_inl,
    bipartiteExtremalGraph_adj_inl_inr, bipartiteExtremalAdjAB_y1_dy,
    bipartiteExtremalAdjAB_y1_x1, bipartiteExtremalAdjAB_y1_x2,
    bipartiteExtremalAdjAB_y1_c, bipartiteExtremalAdjAB_y1_r2,
    ite_true, ite_false, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  rw [sum_ite_eq'_one_fin j]
  omega

private lemma degree_bipartiteExtremal_y2 (g c r : ℕ)
    [DecidableRel (bipartiteExtremalGraph g c r).Adj] (j : Fin ((g + 1) / 2)) :
    (bipartiteExtremalGraph g c r).degree (.inl (.inr (.inr (.inl j)))) =
      1 + g / 2 + c + r / 2 := by
  classical
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]
  simp only [Fintype.sum_sum_type, bipartiteExtremalGraph_adj_inl_inl,
    bipartiteExtremalGraph_adj_inl_inr, bipartiteExtremalAdjAB_y2_dy,
    bipartiteExtremalAdjAB_y2_x1, bipartiteExtremalAdjAB_y2_x2,
    bipartiteExtremalAdjAB_y2_c, bipartiteExtremalAdjAB_y2_r2,
    ite_true, ite_false, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  rw [sum_ite_eq'_one_fin j]
  omega

private lemma degree_bipartiteExtremal_r1 {g : ℕ} (hg : 2 ≤ g) (c r : ℕ)
    [DecidableRel (bipartiteExtremalGraph g c r).Adj] (k : Fin ((r + 1) / 2)) :
    (bipartiteExtremalGraph g c r).degree (.inl (.inr (.inr (.inr k)))) =
      1 + g / 2 + c + r / 2 := by
  classical
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]
  simp only [Fintype.sum_sum_type, bipartiteExtremalGraph_adj_inl_inl,
    bipartiteExtremalGraph_adj_inl_inr, bipartiteExtremalAdjAB_r1_dy,
    bipartiteExtremalAdjAB_r1_x1, bipartiteExtremalAdjAB_r1_x2,
    bipartiteExtremalAdjAB_r1_c, bipartiteExtremalAdjAB_r1_r2,
    ite_true, ite_false, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  rw [sum_ite_val_zero_fin (by omega : 0 < (g + 1) / 2)]
  omega

private lemma sum_Icc_ceilHalf_bound (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, (i + 1) / 2 = ((m + 1) / 2) * (m / 2 + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot, ih]
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have h1 : (t + t + 1) / 2 = t := by omega
      have h2 : (t + t) / 2 = t := by omega
      have h3 : (t + t + 1 + 1) / 2 = t + 1 := by omega
      rw [h1, h2, h3]
      ring
    · have h1 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
      have h2 : (2 * t + 1) / 2 = t := by omega
      have h3 : (2 * t + 1 + 1 + 1) / 2 = t + 1 := by omega
      rw [h1, h2, h3]
      ring

/-- Exact edge count of `bipartiteExtremalGraph g c r` in the three-regime parameterization
`c = min (n - 3 * g) (bipartiteCaseTwoCap g)` and `r = bipartiteExcess n g`, matching
`bipartiteDomBound n g` for all $g \ge 2$ and $n \ge 3g$. -/
theorem bipartiteExtremalGraph_ncard_edgeSet {n g : ℕ} (hg : 2 ≤ g) (hn : 3 * g ≤ n) :
    (bipartiteExtremalGraph g (min (n - 3 * g) (bipartiteCaseTwoCap g))
      (bipartiteExcess n g)).edgeSet.ncard = bipartiteDomBound n g := by
  classical
  let c := min (n - 3 * g) (bipartiteCaseTwoCap g)
  let r := bipartiteExcess n g
  let G := bipartiteExtremalGraph g c r
  have hncard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  let partA : Finset (BipartiteExtremalVert g c r) :=
    Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let partB : Finset (BipartiteExtremalVert g c r) :=
    Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hbip : G.IsBipartiteWith (partA : Set (BipartiteExtremalVert g c r))
      (partB : Set (BipartiteExtremalVert g c r)) := by
    simpa [partA, partB] using bipartiteExtremalGraph_isBipartiteWith g c r
  have hcardA : G.edgeFinset.card = ∑ a : BipartiteExtremalPartA g r, G.degree (.inl a) := by
    rw [← isBipartiteWith_sum_degrees_eq_card_edges hbip, Finset.sum_map]
    rfl
  have hsumDX : ∑ i : Fin (g / 2), G.degree (.inl (.inl i)) = 2 * (g / 2) + c + r / 2 := by
    rw [Finset.sum_congr rfl fun i _ ↦ degree_bipartiteExtremal_dx g c r i,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hiff : ∀ i : Fin (g / 2), (i.val = 0 ↔ i = ⟨0, by omega⟩) := fun i ↦
      ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
    have hc : (∑ i : Fin (g / 2), if i.val = 0 then c else 0) = c := by
      rw [Finset.sum_congr rfl fun i _ ↦ if_congr (hiff i) rfl rfl]
      simp
    have hr : (∑ i : Fin (g / 2), if i.val = 0 then r / 2 else 0) = r / 2 := by
      rw [Finset.sum_congr rfl fun i _ ↦ if_congr (hiff i) rfl rfl]
      simp
    rw [hc, hr]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hsumY1 : ∑ j : Fin ((g + 1) / 2), G.degree (.inl (.inr (.inl j))) =
      ((g + 1) / 2) * (1 + g / 2 + c + r / 2) := by
    rw [Finset.sum_congr rfl fun j _ ↦ degree_bipartiteExtremal_y1 g c r j]
    simp
  have hsumY2 : ∑ j : Fin ((g + 1) / 2), G.degree (.inl (.inr (.inr (.inl j)))) =
      ((g + 1) / 2) * (1 + g / 2 + c + r / 2) := by
    rw [Finset.sum_congr rfl fun j _ ↦ degree_bipartiteExtremal_y2 g c r j]
    simp
  have hsumR1 : ∑ k : Fin ((r + 1) / 2), G.degree (.inl (.inr (.inr (.inr k)))) =
      ((r + 1) / 2) * (1 + g / 2 + c + r / 2) := by
    rw [Finset.sum_congr rfl fun k _ ↦ degree_bipartiteExtremal_r1 hg c r k]
    simp
  have hsum_all : G.edgeFinset.card =
      2 * (g / 2) + c + r / 2 +
        2 * ((g + 1) / 2) * (1 + g / 2 + c + r / 2) +
        ((r + 1) / 2) * (1 + g / 2 + c + r / 2) := by
    rw [hcardA]
    simp only [Fintype.sum_sum_type]
    rw [hsumDX, hsumY1, hsumY2, hsumR1]
    ring
  have hbound : bipartiteDomBound n g =
      2 * g + 2 * ((g + 1) / 2) * (g / 2) + c * (2 * ((g + 1) / 2) + 1) +
        r * (2 * ((g + 1) / 2) + 1) + ((r + 1) / 2) * (r / 2 + 1) := by
    have hcap_eq : min (n - 3 * g) (2 * ((g + 1) / 2) - g / 2 + 1) = c := by
      simp only [c, bipartiteCaseTwoCap_def]
      congr 1
      omega
    rw [bipartiteDomBound_def, hcap_eq]
    change 2 * g + 2 * ((g + 1) / 2) * (g / 2) + c * (2 * ((g + 1) / 2) + 1) +
      ∑ i ∈ Finset.Icc 1 r, (2 * ((g + 1) / 2) + 1 + (i + 1) / 2) = _
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul,
      sum_Icc_ceilHalf_bound]
    have hr1 : r + 1 - 1 = r := by omega
    rw [hr1]
    ring
  have hg_split : g = g / 2 + (g + 1) / 2 := by omega
  have hr_split : r = r / 2 + (r + 1) / 2 := by omega
  have hcap_excess : ((r + 1) / 2) * (g / 2 + c) = ((r + 1) / 2) * (2 * ((g + 1) / 2) + 1) := by
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · simp [hr0]
    · have hc_eq : g / 2 + c = 2 * ((g + 1) / 2) + 1 := by
        simp only [c, bipartiteCaseTwoCap_def]
        have hr_def : 0 < n - (3 * g + (2 * ((g + 1) / 2) - g / 2 + 1)) := hrpos
        omega
      rw [hc_eq]
  change G.edgeSet.ncard = bipartiteDomBound n g
  rw [hncard, hsum_all, hbound]
  calc
    2 * (g / 2) + c + r / 2 +
        2 * ((g + 1) / 2) * (1 + g / 2 + c + r / 2) +
        ((r + 1) / 2) * (1 + g / 2 + c + r / 2)
      = 2 * (g / 2 + (g + 1) / 2) + 2 * ((g + 1) / 2) * (g / 2) +
          c * (2 * ((g + 1) / 2) + 1) + (r / 2) * (2 * ((g + 1) / 2) + 1) +
          ((r + 1) / 2) * (g / 2 + c) + ((r + 1) / 2) * (r / 2 + 1) := by ring
    _ = 2 * (g / 2 + (g + 1) / 2) + 2 * ((g + 1) / 2) * (g / 2) +
          c * (2 * ((g + 1) / 2) + 1) + (r / 2 + (r + 1) / 2) * (2 * ((g + 1) / 2) + 1) +
          ((r + 1) / 2) * (r / 2 + 1) := by
        rw [hcap_excess]
        ring
    _ = 2 * g + 2 * ((g + 1) / 2) * (g / 2) + c * (2 * ((g + 1) / 2) + 1) +
          r * (2 * ((g + 1) / 2) + 1) + ((r + 1) / 2) * (r / 2 + 1) := by
        rw [← hg_split, ← hr_split]

end EdgeCount

/-! ### 5. Main Tightness Theorems and $(n = 10, \gamma = 3)$ Witness -/

section MainTheorems

/-- **Corollary 7**: for every $g \ge 2$ and $n \ge 3g$,
there exists a perfectly dominated, uniquely dominatable bipartite graph $G$ on `Fin n` without
isolated vertices, with domination number $g$ and edge count $m(n, g)$ (`bipartiteDomBound n g`). -/
theorem exists_isPerfectlyDominated_isBipartite_hasUniqueMinDominatingSet_bipartiteDomBound
    {n g : ℕ} (hg : 2 ≤ g) (hn : 3 * g ≤ n) :
    ∃ G : SimpleGraph (Fin n),
      G.IsBipartite ∧
      (∀ v, ∃ u, G.Adj v u) ∧
      G.dominationNumber = g ∧
      G.HasUniqueMinDominatingSet ∧
      G.IsPerfectlyDominated ∧
      G.edgeSet.ncard = bipartiteDomBound n g := by
  let c := min (n - 3 * g) (bipartiteCaseTwoCap g)
  let r := bipartiteExcess n g
  let eEquiv := bipartiteExtremalVertEquiv n g hn
  let G₀ := bipartiteExtremalGraph g c r
  let e : G₀ ≃g G₀.map eEquiv := Iso.map eEquiv G₀
  refine ⟨G₀.map eEquiv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (bipartiteExtremalGraph_isBipartite g c r).of_hom e.symm.toHom
  · intro v
    obtain ⟨u₀, hu₀⟩ := bipartiteExtremalGraph_no_isolated hg c r (e.symm v)
    refine ⟨e u₀, ?_⟩
    simpa [e.apply_symm_apply v] using e.map_adj_iff.mpr hu₀
  · exact e.dominationNumber_eq.symm.trans (bipartiteExtremalGraph_dominationNumber hg c r)
  · exact e.hasUniqueMinDominatingSet_iff.mp
      (bipartiteExtremalGraph_hasUniqueMinDominatingSet hg c r)
  · exact e.isPerfectlyDominated_iff.mp
      (bipartiteExtremalGraph_isPerfectlyDominated hg c r)
  · have hcard_eq : (G₀.map eEquiv).edgeSet.ncard = G₀.edgeSet.ncard := by
      simp only [Set.ncard_def]
      exact Nat.card_congr e.mapEdgeSet.symm
    rw [hcard_eq]
    exact bipartiteExtremalGraph_ncard_edgeSet hg hn

/-- **Theorem 4**: for every $g \ge 2$ and $n \ge 3g$, there
exists a uniquely dominatable bipartite graph $G$ on `Fin n` without isolated vertices, with
domination number $g$ and edge count $m(n, g)$ (`bipartiteDomBound n g`). -/
theorem exists_isBipartite_hasUniqueMinDominatingSet_bipartiteDomBound
    {n g : ℕ} (hg : 2 ≤ g) (hn : 3 * g ≤ n) :
    ∃ G : SimpleGraph (Fin n),
      G.IsBipartite ∧
      (∀ v, ∃ u, G.Adj v u) ∧
      G.dominationNumber = g ∧
      G.HasUniqueMinDominatingSet ∧
      G.edgeSet.ncard = bipartiteDomBound n g := by
  obtain ⟨G, hbip, hnoiso, hdom, hU, _, hedge⟩ :=
    exists_isPerfectlyDominated_isBipartite_hasUniqueMinDominatingSet_bipartiteDomBound hg hn
  exact ⟨G, hbip, hnoiso, hdom, hU, hedge⟩

/-- Explicit $(n = 10, \gamma = 3)$ bipartite extremal graph from Figure 1 on `Fin 10`,
realizing $m(10, 3) = 15$ edges. -/
noncomputable def bipartiteExtremalTenThreeGraph : SimpleGraph (Fin 10) :=
  (bipartiteExtremalGraph 3 1 0).map (bipartiteExtremalVertEquiv 10 3 (by decide))

/-- Properties of the $(n = 10, \gamma = 3)$ extremal graph from Figure 1: it is bipartite
without isolated vertices, has domination number `3`,
admits a unique minimum dominating set and a perfect dominating set, and has `15` edges. -/
theorem bipartiteExtremalTenThreeGraph_properties :
    bipartiteExtremalTenThreeGraph.IsBipartite ∧
      (∀ v, ∃ u, bipartiteExtremalTenThreeGraph.Adj v u) ∧
      bipartiteExtremalTenThreeGraph.dominationNumber = 3 ∧
      bipartiteExtremalTenThreeGraph.HasUniqueMinDominatingSet ∧
      bipartiteExtremalTenThreeGraph.IsPerfectlyDominated ∧
      bipartiteExtremalTenThreeGraph.edgeSet.ncard = 15 := by
  let G₀ := bipartiteExtremalGraph 3 (min (10 - 3 * 3) (bipartiteCaseTwoCap 3))
    (bipartiteExcess 10 3)
  let e : G₀ ≃g bipartiteExtremalTenThreeGraph :=
    Iso.map (bipartiteExtremalVertEquiv 10 3 (by decide)) G₀
  have hg : (2 : ℕ) ≤ 3 := by decide
  have hn : 3 * 3 ≤ 10 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (bipartiteExtremalGraph_isBipartite 3 _ _).of_hom e.symm.toHom
  · intro v
    obtain ⟨u₀, hu₀⟩ := bipartiteExtremalGraph_no_isolated hg _ _ (e.symm v)
    refine ⟨e u₀, ?_⟩
    simpa [e.apply_symm_apply v] using e.map_adj_iff.mpr hu₀
  · exact e.dominationNumber_eq.symm.trans (bipartiteExtremalGraph_dominationNumber hg _ _)
  · exact e.hasUniqueMinDominatingSet_iff.mp
      (bipartiteExtremalGraph_hasUniqueMinDominatingSet hg _ _)
  · exact e.isPerfectlyDominated_iff.mp
      (bipartiteExtremalGraph_isPerfectlyDominated hg _ _)
  · have hcard_eq : bipartiteExtremalTenThreeGraph.edgeSet.ncard = G₀.edgeSet.ncard := by
      simp only [Set.ncard_def]
      exact Nat.card_congr e.mapEdgeSet.symm
    rw [hcard_eq, bipartiteExtremalGraph_ncard_edgeSet hg hn, bipartiteDomBound_ten_three]

end MainTheorems

end Papers.arxiv_2511_01719
