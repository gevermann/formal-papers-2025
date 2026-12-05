module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pitchayut Saengrungkongka, "On
   $t$-intersecting Families of Spanning Trees", arXiv:2507.18629 (v1),
   https://arxiv.org/abs/2507.18629v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.LovaszLocalLemma

/-!
# Restricted Graph Neighborhoods and Negative Dependency Graphs

This module formalizes classically filtered restricted simple-graph neighborhoods and Erdős and
Spencer's negative dependency graphs for Section 5.1 of Pitchayut Saengrungkongka, *On
$t$-intersecting Families of Spanning Trees* (arXiv:2507.18629v1):

1. **Restricted simple-graph neighborhoods**: `Papers.arxiv_2507_18629.neighborIn` for
   classically filtered neighborhoods inside a finite index set $J$, along with membership,
   filter, monotonicity, and digraph-compatibility APIs.
2. **Negative dependency graphs**: `Papers.arxiv_2507_18629.IsNegativeDependencyGraph`
   requiring $P(A_i \cap \bigcap_{j \in I} A_j^c) \le P(A_i)\,P(\bigcap_{j \in I} A_j^c)$ for
   every finite set $I$ of distinct non-neighbors of $i$ in $G$, conditional-probability
   characterization, monotonicity in $G$, pullback along injections, and the bridge from
   `ProbabilityTheory.IsEventDependencyDigraph`.

## Main declarations

- `Papers.arxiv_2507_18629.neighborIn`,
  `Papers.arxiv_2507_18629.outNeighborFinsetIn_toDigraph`,
  `Papers.arxiv_2507_18629.neighborIn_univ_eq_neighborFinset`: classically filtered
  neighborhood of a vertex inside a finite subset $J$.
- `Papers.arxiv_2507_18629.IsNegativeDependencyGraph`,
  `Papers.arxiv_2507_18629.IsNegativeDependencyGraph.measureReal_inter_biInter_compl_le`,
  `Papers.arxiv_2507_18629.IsNegativeDependencyGraph.cond_measureReal_le`,
  `Papers.arxiv_2507_18629.isNegativeDependencyGraph_iff_cond_measureReal_le`,
  `Papers.arxiv_2507_18629.IsNegativeDependencyGraph.mono`,
  `Papers.arxiv_2507_18629.IsNegativeDependencyGraph.comap`,
  `Papers.arxiv_2507_18629.isNegativeDependencyGraph_top`,
  `Papers.arxiv_2507_18629.isNegativeDependencyGraph_of_isEventDependencyDigraph`,
  `Papers.arxiv_2507_18629.isNegativeDependencyGraph_bot_of_iIndepSet`: negative dependency
  graphs and calculus.

## Source correspondence

- `tree_paper_O_n_.tex` (arXiv:2507.18629v1):
  - `\label{subsec:llll}` (lines 670–684):
    `Papers.arxiv_2507_18629.IsNegativeDependencyGraph`,
    `Papers.arxiv_2507_18629.IsNegativeDependencyGraph.cond_measureReal_le`,
    `Papers.arxiv_2507_18629.isNegativeDependencyGraph_iff_cond_measureReal_le`.

## Formalization Notes

Section 5.1 of arXiv:2507.18629v1 (`\label{subsec:llll}`, lines 677–684) defines a negative
dependency graph by conditioning $A_i$ only on the single conjunction
$\bigwedge_{j,\,(j, i) \in E(G)} \overline{A_j}$ over neighbors of $i$, rather than over
arbitrary finite subsets $I$ of distinct non-neighbors $j \ne i$, $(j, i) \notin E(G)$. Here
`Papers.arxiv_2507_18629.IsNegativeDependencyGraph` formalizes the standard Erdős–Spencer
definition; a concrete counterexample to the neighbor-only condition is proved in
`Papers.arxiv_2507_18629.exists_neighborCond_counterexample_llll`
(`Papers/arxiv_2507_18629/LopsidedLocalLemma.lean`).
-/

public section

namespace Papers.arxiv_2507_18629

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

section NeighborIn

variable {ι : Type*}

/-- The finite set $\{j \in J \mid G.\mathrm{Adj}\;j\;i\}$ of neighbors of $i$ in $G$ belonging
to $J$, defined classically without requiring decidable adjacency. -/
noncomputable def neighborIn (G : SimpleGraph ι) (J : Finset ι) (i : ι) : Finset ι :=
  @Finset.filter ι (fun j ↦ G.Adj j i) (Classical.decPred _) J

/-- Definitional unfolding of `neighborIn`. -/
lemma neighborIn_def (G : SimpleGraph ι) (J : Finset ι) (i : ι) :
    neighborIn G J i = @Finset.filter ι (fun j ↦ G.Adj j i) (Classical.decPred _) J := by
  rfl

/-- Membership characterization of `neighborIn`. -/
@[simp, grind =]
theorem mem_neighborIn {G : SimpleGraph ι} {J : Finset ι} {i j : ι} :
    j ∈ neighborIn G J i ↔ j ∈ J ∧ G.Adj j i := by
  simp [neighborIn_def]

/-- Under decidable adjacency, `neighborIn G J i` coincides with
`J.filter (fun j ↦ G.Adj j i)`. -/
theorem neighborIn_eq_filter (G : SimpleGraph ι) [DecidableRel G.Adj] (J : Finset ι) (i : ι) :
    neighborIn G J i = J.filter (fun j ↦ G.Adj j i) := by
  ext j
  simp

/-- Every element of `neighborIn G J i` belongs to `J`. -/
theorem neighborIn_subset (G : SimpleGraph ι) (J : Finset ι) (i : ι) :
    neighborIn G J i ⊆ J :=
  fun _ hj ↦ (mem_neighborIn.mp hj).1

/-- A vertex $i$ never belongs to its own restricted neighborhood in a simple graph. -/
theorem notMem_neighborIn_self (G : SimpleGraph ι) (J : Finset ι) (i : ι) :
    i ∉ neighborIn G J i :=
  fun h ↦ G.loopless.irrefl i (mem_neighborIn.mp h).2

/-- The restricted neighborhood inside `∅` is empty. -/
@[simp]
theorem neighborIn_empty (G : SimpleGraph ι) (i : ι) :
    neighborIn G ∅ i = ∅ := by
  ext j
  simp

/-- The edgeless simple graph `⊥` has empty restricted neighborhoods. -/
@[simp]
theorem neighborIn_bot (J : Finset ι) (i : ι) :
    neighborIn (⊥ : SimpleGraph ι) J i = ∅ := by
  ext j
  simp

/-- `neighborIn` is monotone with respect to spanning subgraph inclusion. -/
theorem neighborIn_mono_left {G₁ G₂ : SimpleGraph ι} (h : G₁ ≤ G₂) (J : Finset ι) (i : ι) :
    neighborIn G₁ J i ⊆ neighborIn G₂ J i := by
  intro j hj
  rw [mem_neighborIn] at hj ⊢
  exact ⟨hj.1, h hj.2⟩

/-- `neighborIn` is monotone with respect to the ambient finite index set $J$. -/
theorem neighborIn_mono_right (G : SimpleGraph ι) {J₁ J₂ : Finset ι} (h : J₁ ⊆ J₂) (i : ι) :
    neighborIn G J₁ i ⊆ neighborIn G J₂ i := by
  intro j hj
  rw [mem_neighborIn] at hj ⊢
  exact ⟨h hj.1, hj.2⟩

/-- On the bidirected digraph `G.toDigraph`, `Digraph.outNeighborFinsetIn` agrees with
`neighborIn G`. -/
@[simp]
theorem outNeighborFinsetIn_toDigraph (G : SimpleGraph ι) (J : Finset ι) (i : ι) :
    G.toDigraph.outNeighborFinsetIn J i = neighborIn G J i := by
  ext j
  simp only [Digraph.mem_outNeighborFinsetIn, SimpleGraph.toDigraph_adj, mem_neighborIn]
  exact ⟨fun ⟨hj, _, hadj⟩ ↦ ⟨hj, hadj.symm⟩, fun ⟨hj, hadj⟩ ↦ ⟨hj, hadj.ne, hadj.symm⟩⟩

/-- On a finite vertex type with decidable adjacency, `neighborIn G Finset.univ i` equals
`G.neighborFinset i`. -/
theorem neighborIn_univ_eq_neighborFinset [Fintype ι] (G : SimpleGraph ι) [DecidableRel G.Adj]
    (i : ι) : neighborIn G Finset.univ i = G.neighborFinset i := by
  ext j
  simp [SimpleGraph.adj_comm]

end NeighborIn

section NegativeDependencyGraph

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- A simple graph $G$ on $\iota$ is a **negative dependency graph** for an event family
$A : \iota \to \mathrm{Set}\;\Omega$ under a measure $P$ if every $A_i$ is measurable and, for
each $i \in \iota$ and every finite set $I$ of distinct non-neighbors of $i$ in $G$,
$P.\mathrm{real}(A_i \cap \bigcap_{j \in I} A_j^c) \le
P.\mathrm{real}(A_i) \cdot P.\mathrm{real}(\bigcap_{j \in I} A_j^c)$. -/
def IsNegativeDependencyGraph (G : SimpleGraph ι) (A : ι → Set Ω) (P : Measure Ω) : Prop :=
  (∀ i, MeasurableSet (A i)) ∧
    ∀ (i : ι) (I : Finset ι), (∀ j ∈ I, j ≠ i ∧ ¬ G.Adj j i) →
      P.real (A i ∩ ⋂ j ∈ I, (A j)ᶜ) ≤ P.real (A i) * P.real (⋂ j ∈ I, (A j)ᶜ)

/-- Definitional unfolding of `IsNegativeDependencyGraph`. -/
lemma isNegativeDependencyGraph_def (G : SimpleGraph ι) (A : ι → Set Ω) (P : Measure Ω) :
    IsNegativeDependencyGraph G A P =
      ((∀ i, MeasurableSet (A i)) ∧
        ∀ (i : ι) (I : Finset ι), (∀ j ∈ I, j ≠ i ∧ ¬ G.Adj j i) →
          P.real (A i ∩ ⋂ j ∈ I, (A j)ᶜ) ≤ P.real (A i) * P.real (⋂ j ∈ I, (A j)ᶜ)) := by
  rfl

/-- Characterization of `IsNegativeDependencyGraph` via measurability and submultiplicativity
against finite intersections of non-neighbor complements. -/
@[simp, grind =]
theorem isNegativeDependencyGraph_iff {G : SimpleGraph ι} {A : ι → Set Ω} {P : Measure Ω} :
    IsNegativeDependencyGraph G A P ↔
      (∀ i, MeasurableSet (A i)) ∧
        ∀ (i : ι) (I : Finset ι), (∀ j ∈ I, j ≠ i ∧ ¬ G.Adj j i) →
          P.real (A i ∩ ⋂ j ∈ I, (A j)ᶜ) ≤ P.real (A i) * P.real (⋂ j ∈ I, (A j)ᶜ) := by
  rfl

/-- Every event in a family admitting a negative dependency graph is measurable. -/
theorem IsNegativeDependencyGraph.measurableSet {G : SimpleGraph ι} {A : ι → Set Ω}
    {P : Measure Ω} (hG : IsNegativeDependencyGraph G A P) (i : ι) :
    MeasurableSet (A i) :=
  hG.1 i

/-- Submultiplicativity of $P.\mathrm{real}$ between $A_i$ and any finite intersection of
complements $A_j^c$ over distinct non-neighbors $j$ of $i$ in $G$. -/
theorem IsNegativeDependencyGraph.measureReal_inter_biInter_compl_le {G : SimpleGraph ι}
    {A : ι → Set Ω} {P : Measure Ω} (hG : IsNegativeDependencyGraph G A P)
    (i : ι) (I : Finset ι) (hI : ∀ j ∈ I, j ≠ i ∧ ¬ G.Adj j i) :
    P.real (A i ∩ ⋂ j ∈ I, (A j)ᶜ) ≤ P.real (A i) * P.real (⋂ j ∈ I, (A j)ᶜ) :=
  hG.2 i I hI

/-- **Conditional-probability form of negative dependency**: if $G$ is a negative dependency graph
for $(A_i)$ under $P$, $I$ consists of distinct non-neighbors of $i$, and
$0 < P.\mathrm{real}(\bigcap_{j \in I} A_j^c)$, then
$(P[\cdot \mid \bigcap_{j \in I} A_j^c]).\mathrm{real}\;(A_i) \le P.\mathrm{real}(A_i)$. -/
theorem IsNegativeDependencyGraph.cond_measureReal_le {G : SimpleGraph ι} {A : ι → Set Ω}
    {P : Measure Ω} (hG : IsNegativeDependencyGraph G A P) (i : ι) (I : Finset ι)
    (hI : ∀ j ∈ I, j ≠ i ∧ ¬ G.Adj j i) (hpos : 0 < P.real (⋂ j ∈ I, (A j)ᶜ)) :
    (P[|⋂ j ∈ I, (A j)ᶜ]).real (A i) ≤ P.real (A i) := by
  have hmeas : MeasurableSet (⋂ j ∈ I, (A j)ᶜ) :=
    MeasurableSet.biInter I.countable_toSet fun j _ ↦ (hG.measurableSet j).compl
  rw [measureReal_def, cond_apply hmeas, ENNReal.toReal_mul, ENNReal.toReal_inv,
    Set.inter_comm, ← measureReal_def, ← measureReal_def, inv_mul_le_iff₀ hpos, mul_comm]
  exact hG.measureReal_inter_biInter_compl_le i I hI

/-- On a probability space, $G$ is a negative dependency graph for $(A_i)$ if and only if every
$A_i$ is measurable and $(P[\cdot \mid \bigcap_{j \in I} A_j^c]).\mathrm{real}\;(A_i) \le
P.\mathrm{real}(A_i)$ holds whenever $I$ consists of distinct non-neighbors of $i$ with
$0 < P.\mathrm{real}(\bigcap_{j \in I} A_j^c)$. -/
theorem isNegativeDependencyGraph_iff_cond_measureReal_le {G : SimpleGraph ι} {A : ι → Set Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] :
    IsNegativeDependencyGraph G A P ↔
      (∀ i, MeasurableSet (A i)) ∧
        ∀ (i : ι) (I : Finset ι), (∀ j ∈ I, j ≠ i ∧ ¬ G.Adj j i) →
          0 < P.real (⋂ j ∈ I, (A j)ᶜ) →
            (P[|⋂ j ∈ I, (A j)ᶜ]).real (A i) ≤ P.real (A i) := by
  refine ⟨fun hG ↦ ⟨hG.measurableSet, fun i I hI hpos ↦ hG.cond_measureReal_le i I hI hpos⟩, ?_⟩
  rintro ⟨hmeas, hcond⟩
  refine ⟨hmeas, fun i I hI ↦ ?_⟩
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := P) (s := ⋂ j ∈ I, (A j)ᶜ)) with hzero | hpos
  · rw [← hzero, mul_zero]
    exact (measureReal_mono Set.inter_subset_right).trans hzero.symm.le
  · have hmeasI : MeasurableSet (⋂ j ∈ I, (A j)ᶜ) :=
      MeasurableSet.biInter I.countable_toSet fun j _ ↦ (hmeas j).compl
    have hc := hcond i I hI hpos
    rwa [measureReal_def, cond_apply hmeasI, ENNReal.toReal_mul, ENNReal.toReal_inv,
      Set.inter_comm, ← measureReal_def, ← measureReal_def, inv_mul_le_iff₀ hpos,
      mul_comm] at hc

/-- Adding edges preserves negative dependency graphs (`G₁ ≤ G₂`). -/
theorem IsNegativeDependencyGraph.mono {G₁ G₂ : SimpleGraph ι} {A : ι → Set Ω} {P : Measure Ω}
    (hle : G₁ ≤ G₂) (hG : IsNegativeDependencyGraph G₁ A P) :
    IsNegativeDependencyGraph G₂ A P :=
  ⟨hG.measurableSet, fun i I hI ↦
    hG.measureReal_inter_biInter_compl_le i I fun j hj ↦
      ⟨(hI j hj).1, fun hadj ↦ (hI j hj).2 (hle hadj)⟩⟩

/-- Pulling back an event family along an injection pulls back its negative dependency graph. -/
theorem IsNegativeDependencyGraph.comap {κ : Type*} {G : SimpleGraph ι} {A : ι → Set Ω}
    {P : Measure Ω} (hG : IsNegativeDependencyGraph G A P) {f : κ → ι}
    (hf : Function.Injective f) :
    IsNegativeDependencyGraph (G.comap f) (fun k ↦ A (f k)) P := by
  classical
  refine ⟨fun k ↦ hG.measurableSet (f k), fun k I hI ↦ ?_⟩
  have hmap : ∀ j ∈ I.image f, j ≠ f k ∧ ¬ G.Adj j (f k) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
    exact ⟨hf.ne (hI m hm).1, (hI m hm).2⟩
  have hinter : (⋂ m ∈ I, (A (f m))ᶜ) = ⋂ j ∈ I.image f, (A j)ᶜ := by
    ext ω
    simp
  rw [hinter]
  exact hG.measureReal_inter_biInter_compl_le (f k) (I.image f) hmap

/-- On a probability space, the complete graph `⊤` is a negative dependency graph for any family
of measurable events. -/
theorem isNegativeDependencyGraph_top {A : ι → Set Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (hA : ∀ i, MeasurableSet (A i)) : IsNegativeDependencyGraph (⊤ : SimpleGraph ι) A P := by
  refine ⟨hA, fun i I hI ↦ ?_⟩
  have hI_empty : I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦
    (hI j hj).2 (hI j hj).1
  subst hI_empty
  simp

/-- **Bridge from event dependency digraphs**: if `G.toDigraph` is an event dependency digraph
for $(A_i)$ under $P$, then $G$ is a negative dependency graph for $(A_i)$ under $P$ (with
equality in every non-neighbor complement factorization). -/
theorem isNegativeDependencyGraph_of_isEventDependencyDigraph {G : SimpleGraph ι} {A : ι → Set Ω}
    {P : Measure Ω} (hD : IsEventDependencyDigraph G.toDigraph A P) :
    IsNegativeDependencyGraph G A P :=
  ⟨hD.measurableSet, fun i I hI ↦ le_of_eq <|
    hD.measureReal_inter_biInter_compl i I fun j hj ↦
      ⟨(hI j hj).1, fun hadj ↦ (hI j hj).2 ((G.toDigraph_adj i j).mp hadj).symm⟩⟩

/-- Any mutually independent family of measurable events admits `⊥ : SimpleGraph ι` as a
negative dependency graph. -/
theorem isNegativeDependencyGraph_bot_of_iIndepSet {A : ι → Set Ω} {P : Measure Ω}
    (hA : ∀ i, MeasurableSet (A i)) (hind : iIndepSet A P) :
    IsNegativeDependencyGraph (⊥ : SimpleGraph ι) A P := by
  have hD : IsEventDependencyDigraph (⊥ : SimpleGraph ι).toDigraph A P := by
    rw [SimpleGraph.toDigraph_bot]
    exact isEventDependencyDigraph_bot_of_iIndepSet hA hind
  exact isNegativeDependencyGraph_of_isEventDependencyDigraph hD

end NegativeDependencyGraph

end Papers.arxiv_2507_18629
